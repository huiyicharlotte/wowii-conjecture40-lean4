"""
Fast diagnostic script for Route 1 and Route 2 on Conjecture 40 (WOWII-40).
"""
import time
import random
import networkx as nx
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from pysat.solvers import Glucose4
from exp_wowii40 import (
    adj_masks,
    path_cover_dp,
    path_cover_milp,
    largest_induced_forest_sat,
)


def max_matching_size(G):
    M = nx.algorithms.matching.max_weight_matching(G, maxcardinality=True)
    return len(M)


def has_ham_cycle_bip(G, A, B):
    """Exact check if balanced bipartite graph has a Hamiltonian cycle via DP (m <= 11)."""
    m = len(A)
    if len(B) != m or m < 2:
        return False
    a_idx = {v: i for i, v in enumerate(A)}
    b_idx = {v: i for i, v in enumerate(B)}
    # adjA[i] = bitmask of B neighbors of A[i]
    adjA = [0] * m
    adjB = [0] * m
    for u in A:
        iu = a_idx[u]
        for v in G.neighbors(u):
            if v in b_idx:
                iv = b_idx[v]
                adjA[iu] |= (1 << iv)
                adjB[iv] |= (1 << iu)
    # Fix start at A[0]. State: (maskA, maskB, last_in_B) or just alternate.
    # For m <= 11, standard DP over (maskA, last_a) is small? No, need maskB too!
    # Better: use MILP or SAT or backtracking for Ham cycle.
    # Let's use simple backtracking with MRV / degree pruning (very fast for m <= 16).
    adj = {v: list(G.neighbors(v)) for v in G.nodes()}
    n = 2 * m
    start = A[0]
    visited = {start}
    path = [start]

    def dfs(u, depth):
        if depth == n:
            return start in adj[u]
        # Order neighbors by fewest unvisited neighbors
        cands = [w for w in adj[u] if w not in visited]
        if not cands:
            return False
        cands.sort(key=lambda w: sum(1 for x in adj[w] if x not in visited))
        for w in cands:
            visited.add(w)
            path.append(w)
            if dfs(w, depth + 1):
                return True
            path.pop()
            visited.remove(w)
        return False

    return dfs(start, 1)


def solve_fvs_linear_forest_milp(G, X):
    """
    Given G and a minimum FVS X, check:
    1) max sum_{x in X} deg_L(x) over all spanning linear forests L of G
    2) whether there exists a spanning linear forest L with deg_L(x) == 2 for all x in X.
    Uses MILP with lazy cycle elimination.
    """
    edges = list(G.edges())
    m_e = len(edges)
    nodes = list(G.nodes())
    X_set = set(X)
    inc = {v: [] for v in nodes}
    for i, (u, v) in enumerate(edges):
        inc[u].append(i)
        inc[v].append(i)

    # Objective: maximize sum_{x in X} deg_L(x) = sum_e (|e cap X|) * y_e
    c = np.array([-((1 if u in X_set else 0) + (1 if v in X_set else 0)) for (u, v) in edges], dtype=float)
    # Also tie-break slightly for total edges
    c_tie = c - 1e-4

    # Constraints: deg_L(v) <= 2 for all v
    A_rows = []
    b_ub = []
    for v in nodes:
        row = np.zeros(m_e)
        for ei in inc[v]:
            row[ei] = 1.0
        A_rows.append(row)
        b_ub.append(2.0)

    def run_milp(extra_rows, extra_b_lb, extra_b_ub):
        rows = list(A_rows) + list(extra_rows)
        lbs = [-np.inf] * len(A_rows) + list(extra_b_lb)
        ubs = list(b_ub) + list(extra_b_ub)
        while True:
            A_mat = np.array(rows)
            res = milp(
                c=c_tie,
                integrality=np.ones(m_e),
                bounds=Bounds(0, 1),
                constraints=LinearConstraint(A_mat, lbs, ubs),
            )
            if not res.success:
                return None, None
            chosen = [i for i in range(m_e) if res.x[i] > 0.5]
            H = nx.Graph()
            H.add_nodes_from(nodes)
            H.add_edges_from([edges[i] for i in chosen])
            cycles = nx.cycle_basis(H)
            if not cycles:
                deg_X = sum(H.degree(x) for x in X_set)
                return deg_X, H
            # Add subtour elimination for each cycle
            for cyc in cycles:
                cyc_set = set(cyc)
                cyc_edges = [i for i, (u, v) in enumerate(edges) if u in cyc_set and v in cyc_set]
                row = np.zeros(m_e)
                for ei in cyc_edges:
                    row[ei] = 1.0
                rows.append(row)
                lbs.append(-np.inf)
                ubs.append(len(cyc) - 1.0)

    max_deg_X, H1 = run_milp([], [], [])
    # Check if all x in X can simultaneously have deg_L(x) == 2
    eq_rows = []
    eq_lb = []
    eq_ub = []
    for x in X_set:
        row = np.zeros(m_e)
        for ei in inc[x]:
            row[ei] = 1.0
        eq_rows.append(row)
        eq_lb.append(2.0)
        eq_ub.append(2.0)
    all2_deg, H2 = run_milp(eq_rows, eq_lb, eq_ub)
    return max_deg_X, (all2_deg is not None)


def test_route1():
    print("=" * 70)
    print("ROUTE 1 DIAGNOSTICS: Balanced Bipartite (m, m), CN2 vs f(G) = m + 1")
    print("=" * 70)

    # 1a. Explicit CN2 counterexample: 2 universal vertices on each side
    for m in [4, 5, 6]:
        G = nx.Graph()
        A = [f"a{i}" for i in range(m)]
        B = [f"b{i}" for i in range(m)]
        G.add_nodes_from(A + B)
        for i in range(2):
            for b in B:
                G.add_edge(A[i], b)
            for a in A:
                G.add_edge(B[i], a)
        # Verify CN2
        cn2 = True
        for i in range(m):
            for j in range(i + 1, m):
                if len(set(G.neighbors(A[i])) & set(G.neighbors(A[j]))) < 2:
                    cn2 = False
                if len(set(G.neighbors(B[i])) & set(G.neighbors(B[j]))) < 2:
                    cn2 = False
        n, masks = adj_masks(G)
        p = path_cover_dp(n, masks)
        f, _ = largest_induced_forest_sat(G)
        print(f"  [1a Explicit 2-univ] m={m}, n={n}, CN2={cn2}, min_deg={min(dict(G.degree()).values())}, p={p}, f={f} (m+1={m+1})")

    # 1a-ii. What if we also require NO universal vertices / min_deg >= 3?
    # Build (m, m) bipartite with CN2 and p >= 2 using 3-universal on each side? Wait:
    # Let A = U_A (size 2) + A1 (size k) + A2 (size k), B = U_B (size 2) + B1 (size k) + B2 (size k)
    # Wait: if U_A has 2 vertices adjacent to ALL B, U_B has 2 vertices adjacent to ALL A,
    # AND we put a matching between A' and B' so min_deg = 3!
    for m in [6, 7, 8]:
        G = nx.Graph()
        A = [f"a{i}" for i in range(m)]
        B = [f"b{i}" for i in range(m)]
        G.add_nodes_from(A + B)
        for i in range(2):
            for b in B:
                G.add_edge(A[i], b)
            for a in A:
                G.add_edge(B[i], a)
        # Add disjoint K_{1,1} (matching) between A[2:] and B[2:] -> min_deg = 3!
        for i in range(2, m):
            G.add_edge(A[i], B[i])
        n, masks = adj_masks(G)
        p = path_cover_dp(n, masks)
        f, _ = largest_induced_forest_sat(G)
        print(f"  [1a 2-univ+match]   m={m}, n={n}, min_deg={min(dict(G.degree()).values())}, p={p}, f={f} (m+1={m+1})")

    # 1b. Biplanes and Paley QR bipartite graphs (exact CN2 = 2!)
    print("\n  [1b Structured Designs & Paley QR Bipartite Graphs]")
    # Biplane (7, 4, 2): complement of Fano plane PG(2,2)
    fano_lines = [
        [0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]
    ]
    G_bi7 = nx.Graph()
    A7 = [f"a{i}" for i in range(7)]
    B7 = [f"b{i}" for i in range(7)]
    for j, line in enumerate(fano_lines):
        comp = set(range(7)) - set(line)
        for i in comp:
            G_bi7.add_edge(A7[i], B7[j])
    n, masks = adj_masks(G_bi7)
    p = path_cover_dp(n, masks)
    f, _ = largest_induced_forest_sat(G_bi7)
    hc = has_ham_cycle_bip(G_bi7, A7, B7)
    print(f"  Biplane (7,4,2) [m=7]:  4-reg, CN=2, f={f} (m+1=8), p={p}, HamCycle={hc}")

    # Paley QR bipartite for q = 7 (Fano? No, 3-reg), q = 11 (biplane (11,5,2), 5-reg), q = 13 (6-reg)
    for q in [11, 13]:
        qr = {(x * x) % q for x in range(1, q)}
        Gq = nx.Graph()
        Aq = [f"a{i}" for i in range(q)]
        Bq = [f"b{i}" for i in range(q)]
        for i in range(q):
            for r in qr:
                Gq.add_edge(Aq[i], Bq[(i + r) % q])
        # Check min common neighbors
        min_cn = min(
            len(set(Gq.neighbors(Aq[i])) & set(Gq.neighbors(Aq[j])))
            for i in range(q) for j in range(i + 1, q)
        )
        f, _ = largest_induced_forest_sat(Gq)
        hc = has_ham_cycle_bip(Gq, Aq, Bq)
        print(f"  Paley QR q={q} [m={q}]:  {len(qr)}-reg, min_CN={min_cn}, f={f} (m+1={q+1}), HamCycle={hc}")

    # 1b-ii. Search for ANY (m, m) bipartite graph with f(G) = m + 1 and p(G) >= 2 (or non-HamCycle)
    # Strategy: start from K_{m,m}, greedily delete edges while keeping f(G) = m + 1 (edge-minimal f=m+1 graphs!)
    print("\n  [1b Edge-minimal f(G)=m+1 balanced bipartite graphs (m=4..8)]")
    rng = random.Random(42)
    for m in [4, 5, 6, 7, 8]:
        min_deg_seen = m
        non_ham_cyc = 0
        non_traceable = 0
        min_edges = m * m
        trials = 15 if m <= 6 else (8 if m == 7 else 4)
        for t in range(trials):
            G = nx.complete_bipartite_graph(m, m)
            edges = list(G.edges())
            rng.shuffle(edges)
            for u, v in edges:
                G.remove_edge(u, v)
                # Fast pre-check: CN2 must hold!
                A = list(range(m))
                B = list(range(m, 2 * m))
                # Only need to check pairs involving u or v
                ok = True
                for w in A:
                    if w != u and len(set(G.neighbors(u)) & set(G.neighbors(w))) < 2:
                        ok = False
                        break
                if ok:
                    for w in B:
                        if w != v and len(set(G.neighbors(v)) & set(G.neighbors(w))) < 2:
                            ok = False
                            break
                if not ok:
                    G.add_edge(u, v)
                    continue
                f_val, _ = largest_induced_forest_sat(G)
                if f_val > m + 1:
                    G.add_edge(u, v)
            A = list(range(m))
            B = list(range(m, 2 * m))
            hc = has_ham_cycle_bip(G, A, B)
            if not hc:
                non_ham_cyc += 1
                n, masks = adj_masks(G)
                p = path_cover_dp(n, masks)
                if p > 1:
                    non_traceable += 1
            min_deg_seen = min(min_deg_seen, min(dict(G.degree()).values()))
            min_edges = min(min_edges, G.number_of_edges())
        print(f"  m={m} ({trials} edge-minimal trials): min_edges={min_edges}, min_deg={min_deg_seen}, non_HamCycle={non_ham_cyc}, non_traceable={non_traceable}")


def build_saturated_nontraceable_bip(m, rng, two_conn=True):
    """Build a connected (or 2-connected) edge-saturated non-traceable (m,m) bipartite graph."""
    # Start from a known non-traceable bipartite graph: e.g. 2 hubs in A connected to all B,
    # Wait: for 2-connected non-traceable (m,m), we need m >= 6? Actually at m=5:
    # Take 2-regular? No, take 2 vertices in B connected to all A? That's traceable if enough edges.
    # Let's start from a 2-connected non-traceable seed: 3 hubs in A, 3 components?
    # Simplest: start from a tree with p >= 2 (if not 2-conn) or 3 copies of K_{2,2} joined at 2 vertices?
    G = nx.Graph()
    A = list(range(m))
    B = list(range(m, 2 * m))
    G.add_nodes_from(A + B)
    # Seed: A[0], A[1] connected to all B; B[0], B[1] connected to all A (gives p >= 2 for m >= 5, and is 2-connected!)
    for i in range(2):
        for b in B:
            G.add_edge(A[i], b)
        for a in A:
            G.add_edge(B[i], a)
    # Greedily add random edges between A[2:] and B[2:] while keeping p(G) >= 2
    cand_edges = [(a, b) for a in A[2:] for b in B[2:]]
    rng.shuffle(cand_edges)
    for u, v in cand_edges:
        G.add_edge(u, v)
        n, masks = adj_masks(G)
        if path_cover_dp(n, masks) == 1:
            G.remove_edge(u, v)
    return G


def test_route2():
    print("\n" + "=" * 70)
    print("ROUTE 2 DIAGNOSTICS: FVS-based Linear Forest & Global Graph Classes")
    print("=" * 70)
    rng = random.Random(123)

    # Test suite of bipartite graphs
    graphs = []
    # 1. Crowns K_{m,m} - M
    for m in [4, 5, 6, 7]:
        G = nx.complete_bipartite_graph(m, m)
        for i in range(m):
            G.remove_edge(i, m + i)
        graphs.append((f"Crown({m},{m})", G))

    # 2. Saturated 2-connected non-traceable (m,m)
    for m in [5, 6, 7]:
        for t in range(3):
            G = build_saturated_nontraceable_bip(m, rng)
            graphs.append((f"SatNT({m},{m})#{t}", G))

    # 3. Random 2-connected bipartite graphs (n=12..16)
    for idx in range(10):
        m1 = rng.randint(5, 8)
        m2 = rng.randint(5, 8)
        prob = rng.uniform(0.25, 0.55)
        G = nx.bipartite.random_graph(m1, m2, prob, seed=1000 + idx)
        if nx.is_connected(G) and nx.node_connectivity(G) >= 2:
            graphs.append((f"Rand2ConnBip({m1},{m2})#{idx}", G))

    # 4. Random subcubic (Delta <= 3) connected bipartite graphs (n=10..18)
    subcubic_stats = []
    for idx in range(25):
        n_half = rng.randint(5, 9)
        # Generate random 3-regular bipartite graph (or delete a few edges for subcubic)
        G = nx.Graph()
        A = list(range(n_half))
        B = list(range(n_half, 2 * n_half))
        G.add_nodes_from(A + B)
        # 3 random perfect matchings
        for _ in range(3):
            perm = B[:]
            rng.shuffle(perm)
            for a, b in zip(A, perm):
                G.add_edge(a, b)
        # Optionally delete 0..3 random edges while staying connected
        del_k = rng.randint(0, 3)
        for _ in range(del_k):
            e = rng.choice(list(G.edges()))
            G.remove_edge(*e)
            if not nx.is_connected(G):
                G.add_edge(*e)
        if nx.is_connected(G):
            graphs.append((f"SubcubicBip(n={2*n_half})#{idx}", G))

    fail_sum2x = 0
    fail_all2x = 0
    fail_strong = 0
    min_slack = 999
    min_strong = 999
    subcubic_min_f_ratio = 999.0
    subcubic_max_p_ratio = 0.0
    subcubic_min_slack = 999

    print(f"  Testing {len(graphs)} bipartite graphs...")
    for name, G in graphs:
        n, masks = adj_masks(G)
        p = path_cover_dp(n, masks)
        ell = n - p
        f, forest_nodes = largest_induced_forest_sat(G)
        tau = n - f
        nu = max_matching_size(G)
        slack = ell - (2 * tau + 1)
        strong = ell - (nu + tau)
        min_slack = min(min_slack, slack)
        min_strong = min(min_strong, strong)
        if strong < 0:
            fail_strong += 1

        # Minimum FVS X
        nodes = list(G.nodes())
        forest_set = {nodes[i] for i in forest_nodes}
        X = [v for v in nodes if v not in forest_set]
        assert len(X) == tau

        max_deg_X, all2 = solve_fvs_linear_forest_milp(G, X)
        if max_deg_X < 2 * tau:
            fail_sum2x += 1
            print(f"    [FAIL sum_deg_X >= 2|X|] {name}: n={n}, tau={tau}, max_deg_X={max_deg_X}, ell={ell}, nu={nu}, slack={slack}")
        if not all2:
            fail_all2x += 1
            if fail_all2x <= 5:
                print(f"    [FAIL all deg_L(x)==2]   {name}: n={n}, tau={tau}, max_deg_X={max_deg_X}, ell={ell}, slack={slack}")

        if name.startswith("SubcubicBip"):
            subcubic_min_f_ratio = min(subcubic_min_f_ratio, f / n)
            subcubic_max_p_ratio = max(subcubic_max_p_ratio, p / n)
            subcubic_min_slack = min(subcubic_min_slack, slack)

    print(f"\n  Summary over {len(graphs)} bipartite graphs:")
    print(f"    min slack (ell - (2*tau+1)) = {min_slack}")
    print(f"    min strong (ell - (nu+tau)) = {min_strong} (failures: {fail_strong})")
    print(f"    sum_{{x in X}} deg_L(x) >= 2|X| failures: {fail_sum2x}/{len(graphs)}")
    print(f"    all x in X have deg_L(x) == 2 failures:   {fail_all2x}/{len(graphs)}")
    print(f"    Subcubic bipartite: min f/n = {subcubic_min_f_ratio:.4f}, max p/n = {subcubic_max_p_ratio:.4f}, min slack = {subcubic_min_slack}")


if __name__ == "__main__":
    t0 = time.time()
    test_route1()
    test_route2()
    print(f"\nTotal time: {time.time() - t0:.2f}s")
