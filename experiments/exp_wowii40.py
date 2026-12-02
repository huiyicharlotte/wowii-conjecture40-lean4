"""
Exact solvers and structural experiments for Written on the Wall II - Conjecture 40:
  For nontrivial connected G:
    p(G) + b(G) + 1 <= 2 * f(G)
where:
  p(G) = pathCoverNumber (min vertex-disjoint paths covering V(G))
  b(G) = largestInducedBipartiteSubgraphSize
  f(G) = largestInducedForestSize
"""

import time
import random
import networkx as nx
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np


def adj_masks(G):
    """Convert nx.Graph to (n, list of int bitmasks) with vertices 0..n-1."""
    nodes = list(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    masks = [0] * n
    for u, v in G.edges():
        iu, iv = idx[u], idx[v]
        if iu != iv:
            masks[iu] |= (1 << iv)
            masks[iv] |= (1 << iu)
    return n, masks


def path_cover_dp(n, masks):
    """
    Exact path cover number p(G) via bitmask DP in O(2^n * n).
    dp_p[mask] = min number of vertex-disjoint paths covering 'mask'
    dp_end[mask] = bitmask of possible endpoints of the last path achieving dp_p[mask].
    Wait: a path cover is a set of vertex-disjoint paths; ordering them by adding one vertex
    at a time: either extend the current path from an endpoint in dp_end[mask] to a neighbor v,
    or start a new path at v (cost +1).
    WAIT: To avoid ordering bugs, standard exact DP:
    State = (mask, last_vertex) -> min number of paths to cover mask ending at last_vertex.
    Actually, we can store for each mask:
      best_p[mask] = min paths to cover mask
      ends_at_best[mask] = bitmask of last vertices achieving best_p[mask]
      ends_at_best_plus1[mask] = bitmask of last vertices achieving best_p[mask] + 1 (Wait: is best_p+1 needed?
      NO! Because starting a new path from ANY vertex in best_p[mask] achieves best_p[mask]+1 at ANY v not in mask!
      Wait: verify! If you cover mask with k paths ending at u, and add v:
        - if u~v, you cover mask|{v} with k paths ending at v.
        - if not u~v, you cover mask|{v} with k+1 paths ending at v.
      Wait: what if covering mask with k+1 paths ends at some w with w~v, giving k+1 paths for mask|{v} ending at v?
      That ALSO gives k+1 paths, which is no better than starting a new path from the k-path cover of mask!
      Let's double check this!
      Suppose opt(mask|{v}, end=v) = m.
      Remove v from the last path:
        Case 1: v was a singleton path. Then mask is covered by m-1 paths, so best_p[mask] <= m-1, hence m >= best_p[mask] + 1.
        Case 2: v was preceded by u in its path. Then mask is covered by m paths ending at u.
          - If m == best_p[mask], then u in ends_at_best[mask] and u~v!
          - If m >= best_p[mask] + 1, then starting a new path at v from ANY optimal cover of mask ALSO gives best_p[mask] + 1 <= m!
      THEREFORE:
        best_p[mask | (1<<v)] is:
          - best_p[mask] if (ends_at_best[mask] & masks[v]) != 0,
          - otherwise best_p[mask] + 1 (and v can be an endpoint if best_p[mask]+1 equals the min over all v'!).
      WAIT: that's O(2^n * n) time and O(2^n) memory! Let's verify it against brute-force on small graphs!
    """
    if n == 0:
        return 0
    full = 1 << n
    best_p = [n + 1] * full
    ends = [0] * full
    best_p[0] = 0
    ends[0] = 0

    for v in range(n):
        m = 1 << v
        best_p[m] = 1
        ends[m] = m

    for mask in range(1, full):
        p_cur = best_p[mask]
        e_cur = ends[mask]
        rem = ((full - 1) ^ mask)
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            nmask = mask | lsb
            cand = p_cur if (e_cur & masks[v]) else (p_cur + 1)
            if cand < best_p[nmask]:
                best_p[nmask] = cand
                ends[nmask] = lsb
            elif cand == best_p[nmask]:
                ends[nmask] |= lsb

    return best_p[full - 1]


def path_cover_dp_slow_verify(n, masks):
    """Exact (mask, last) DP for verification on small n."""
    if n == 0:
        return 0
    full = 1 << n
    INF = n + 1
    dp = [[INF] * n for _ in range(full)]
    for v in range(n):
        dp[1 << v][v] = 1
    for mask in range(1, full):
        for u in range(n):
            val = dp[mask][u]
            if val == INF:
                continue
            rem = (full - 1) ^ mask
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                nmask = mask | lsb
                nv = val if (masks[u] & lsb) else (val + 1)
                if nv < dp[nmask][v]:
                    dp[nmask][v] = nv
    return min(dp[full - 1])


def largest_induced_forest_sat(G):
    """
    Exact largest induced forest f(G) using PySAT + lazy cycle elimination.
    Variables 1..n: x_i = True iff vertex i is in the forest.
    We binary-search or step down from an upper bound.
    """
    nodes = list(G.nodes())
    n = len(nodes)
    idx = {v: i for i, v in enumerate(nodes)}
    adj = [[] for _ in range(n)]
    for u, v in G.edges():
        iu, iv = idx[u], idx[v]
        if iu != iv:
            adj[iu].append(iv)
            adj[iv].append(iu)

    if n == 0:
        return 0, []

    # Find initial triangles and 4-cycles to seed solver
    base_clauses = []
    adj_set = [set(a) for a in adj]
    for u in range(n):
        for v in adj[u]:
            if v > u:
                common = adj_set[u].intersection(adj_set[v])
                for w in common:
                    if w > v:
                        base_clauses.append([-(u + 1), -(v + 1), -(w + 1)])

    def find_cycle(chosen):
        """Find a shortest-ish cycle in G[chosen], return list of vertices or None."""
        in_set = [False] * n
        for v in chosen:
            in_set[v] = True
        visited = [0] * n  # 0=unvisited, 1=visiting, 2=done
        parent = [-1] * n
        # BFS per component to find shortest cycle (tighter SAT clause!)
        from collections import deque
        best_cyc = None
        for s in chosen:
            if visited[s]:
                continue
            # Check component for any cycle via DFS first
            comp = []
            q = deque([s])
            visited[s] = 1
            has_cyc = False
            edges_cnt = 0
            while q:
                u = q.popleft()
                comp.append(u)
                for w in adj[u]:
                    if in_set[w]:
                        edges_cnt += 1
                        if not visited[w]:
                            visited[w] = 1
                            q.append(w)
            if edges_cnt // 2 >= len(comp):
                # Find shortest cycle in this component via BFS from each vertex
                for root in comp:
                    dist = {root: 0}
                    par = {root: -1}
                    dq = deque([root])
                    while dq:
                        u = dq.popleft()
                        if best_cyc is not None and dist[u] * 2 >= len(best_cyc):
                            break
                        for w in adj[u]:
                            if not in_set[w]:
                                continue
                            if w not in dist:
                                dist[w] = dist[u] + 1
                                par[w] = u
                                dq.append(w)
                            elif par[u] != w:
                                # Found cycle! Reconstruct
                                path_u = []
                                x = u
                                while x != -1:
                                    path_u.append(x)
                                    x = par[x]
                                path_w = []
                                y = w
                                while y != -1:
                                    path_w.append(y)
                                    y = par[y]
                                set_u = set(path_u)
                                lca = None
                                for y in path_w:
                                    if y in set_u:
                                        lca = y
                                        break
                                cyc = []
                                for x in path_u:
                                    cyc.append(x)
                                    if x == lca:
                                        break
                                tail = []
                                for y in path_w:
                                    if y == lca:
                                        break
                                    tail.append(y)
                                cyc.extend(reversed(tail))
                                if best_cyc is None or len(cyc) < len(best_cyc):
                                    best_cyc = cyc
                if best_cyc is not None:
                    return best_cyc
        return None

    # Use incremental solver with assumption-based cardinality or sequential check
    # For speed, check feasibility of size >= k using binary search, reusing learned cycle clauses!
    cycle_clauses = list(base_clauses)

    def can_achieve(k):
        if k <= 0:
            return []
        if k > n:
            return None
        solver = Glucose4()
        for cl in cycle_clauses:
            solver.add_clause(cl)
        cnf = CardEnc.atleast(lits=list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.totalizer)
        for cl in cnf.clauses:
            solver.add_clause(cl)
        while True:
            if not solver.solve():
                solver.delete()
                return None
            model = solver.get_model()
            chosen = [i for i in range(n) if model[i] > 0]
            cyc = find_cycle(chosen)
            if cyc is None:
                solver.delete()
                return chosen
            cl = [-(v + 1) for v in cyc]
            cycle_clauses.append(cl)
            solver.add_clause(cl)

    # Greedy lower bound for forest
    lo = 1
    best_set = [0]
    hi = n
    # Quick check if G is already a forest
    if find_cycle(list(range(n))) is None:
        return n, list(range(n))
    hi = n - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        res = can_achieve(mid)
        if res is not None:
            lo = mid
            best_set = res
        else:
            hi = mid - 1
    return lo, best_set


def largest_induced_bipartite_sat(G):
    """
    Exact largest induced bipartite subgraph b(G) via PySAT.
    For each vertex i: two vars a_i (in side A) and b_i (in side B).
    Cannot have both a_i and b_i; if (u,v) in E, cannot have (a_u & a_v) or (b_u & b_v).
    Actually simpler: x_i (selected, 1..n) and c_i (color, n+1..2n).
    Edge (u,v): (-x_u | -x_v | c_u | c_v) and (-x_u | -x_v | -c_u | -c_v).
    Maximize sum x_i.
    """
    nodes = list(G.nodes())
    n = len(nodes)
    if n == 0:
        return 0
    if nx.is_bipartite(G):
        return n
    idx = {v: i for i, v in enumerate(nodes)}
    base_clauses = []
    for u, v in G.edges():
        iu, iv = idx[u], idx[v]
        if iu == iv:
            continue
        xu, xv = iu + 1, iv + 1
        cu, cv = n + iu + 1, n + iv + 1
        base_clauses.append([-xu, -xv, cu, cv])
        base_clauses.append([-xu, -xv, -cu, -cv])

    def can_achieve(k):
        solver = Glucose4()
        for cl in base_clauses:
            solver.add_clause(cl)
        cnf = CardEnc.atleast(lits=list(range(1, n + 1)), bound=k, top_id=2 * n, encoding=EncType.totalizer)
        for cl in cnf.clauses:
            solver.add_clause(cl)
        ok = solver.solve()
        solver.delete()
        return ok

    lo, hi = 2, n - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if can_achieve(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def independence_number_sat(G):
    """Exact independence number alpha(G) via PySAT."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n == 0:
        return 0
    idx = {v: i for i, v in enumerate(nodes)}
    base_clauses = []
    for u, v in G.edges():
        iu, iv = idx[u], idx[v]
        if iu != iv:
            base_clauses.append([-(iu + 1), -(iv + 1)])

    def can_achieve(k):
        solver = Glucose4()
        for cl in base_clauses:
            solver.add_clause(cl)
        cnf = CardEnc.atleast(lits=list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.totalizer)
        for cl in cnf.clauses:
            solver.add_clause(cl)
        ok = solver.solve()
        solver.delete()
        return ok

    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if can_achieve(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def path_cover_milp(G):
    """
    Exact path cover number p(G) = n - max edges in spanning linear forest
    via MILP with lazy cycle elimination (works for larger n, e.g. n=20..40!).
    """
    nodes = list(G.nodes())
    n = len(nodes)
    idx = {v: i for i, v in enumerate(nodes)}
    edges = []
    for u, v in G.edges():
        iu, iv = idx[u], idx[v]
        if iu < iv:
            edges.append((iu, iv))
        elif iv < iu:
            edges.append((iv, iu))
    edges = sorted(set(edges))
    m = len(edges)
    if m == 0:
        return n

    # Maximize sum x_e subject to deg_v(x) <= 2 and no cycles
    c = -np.ones(m)
    # Degree constraints
    A_rows = []
    ub_rows = []
    for v in range(n):
        row = np.zeros(m)
        for ei, (u, w) in enumerate(edges):
            if u == v or w == v:
                row[ei] = 1.0
        A_rows.append(row)
        ub_rows.append(2.0)

    while True:
        A = np.array(A_rows)
        ub = np.array(ub_rows)
        res = milp(
            c=c,
            integrality=np.ones(m),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A, -np.inf, ub),
        )
        assert res.success, f"MILP failed: {res.message}"
        chosen_edges = [edges[i] for i in range(m) if res.x[i] > 0.5]
        # Check for cycles in chosen_edges (every vertex has degree <= 2, so components are paths or cycles!)
        H = nx.Graph()
        H.add_nodes_from(range(n))
        H.add_edges_from(chosen_edges)
        cycles = nx.cycle_basis(H)
        if not cycles:
            return n - len(chosen_edges)
        for cyc in cycles:
            # Add subtour elimination: sum_{e in E(cyc)} x_e <= |cyc| - 1
            cyc_set = set(cyc)
            row = np.zeros(m)
            for ei, (u, w) in enumerate(edges):
                if u in cyc_set and w in cyc_set:
                    row[ei] = 1.0
            A_rows.append(row)
            ub_rows.append(float(len(cyc) - 1))


def evaluate_graph(G, use_milp_p=False):
    n, masks = adj_masks(G)
    p = path_cover_milp(G) if (use_milp_p or n > 19) else path_cover_dp(n, masks)
    b = largest_induced_bipartite_sat(G)
    f, _ = largest_induced_forest_sat(G)
    slack = 2 * f - p - b - 1
    return {"n": n, "m": G.number_of_edges(), "p": p, "b": b, "f": f, "slack": slack}


def verify_solvers():
    print("=== Verifying solvers against independent implementations ===")
    rng = random.Random(42)
    for trial in range(40):
        n = rng.randint(5, 11)
        prob = rng.uniform(0.2, 0.7)
        G = nx.gnp_random_graph(n, prob, seed=trial)
        if not nx.is_connected(G):
            continue
        nn, masks = adj_masks(G)
        p1 = path_cover_dp(nn, masks)
        p2 = path_cover_dp_slow_verify(nn, masks)
        p3 = path_cover_milp(G)
        assert p1 == p2 == p3, f"Mismatch p: {p1}, {p2}, {p3}"
        # Verify f and b by brute force for n <= 10
        if n <= 10:
            f_sat, _ = largest_induced_forest_sat(G)
            b_sat = largest_induced_bipartite_sat(G)
            # Brute force
            f_bf = 0
            b_bf = 0
            for mask in range(1, 1 << n):
                sz = mask.bit_count()
                if sz <= f_bf and sz <= b_bf:
                    continue
                verts = [i for i in range(n) if (mask >> i) & 1]
                sub = G.subgraph(verts)
                if sz > b_bf and nx.is_bipartite(sub):
                    b_bf = sz
                if sz > f_bf and nx.is_forest(sub):
                    f_bf = sz
            assert f_sat == f_bf, f"Mismatch f: {f_sat} vs {f_bf}"
            assert b_sat == b_bf, f"Mismatch b: {b_sat} vs {b_bf}"
    print("All solver cross-checks PASSED (0 mismatches)!")


if __name__ == "__main__":
    verify_solvers()
