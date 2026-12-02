"""
Targeted adversarial test for:
1. Finding ANY (*)-graph (|X| = 6..10) with NO endpoint-prescribed linear forest (or NO linear forest).
2. Stress-testing 1-pass alternating-path cycle breaking on ADVERSARIAL cyclic 2-matchings
   (specifically forcing maximum number of cycles AND forcing y* to be adjacent to cycle neighbors).
3. Testing whether a single fixed-start shortest alternating path from C can create a new cycle,
   and whether there ALWAYS exists a cycle-count-decreasing alternating path (and of what structure).
"""
import time
import random
import itertools
import networkx as nx
import numpy as np
from collections import deque
from scipy.optimize import milp, LinearConstraint, Bounds
from sa_break_star import check_star_fast
from test_cycle_break import count_cycles, try_break_cycle_alt_path


def check_endpoint_lf_milp(nX, nY, masks, y_star):
    """Exact check if H=(X, Y) has an acyclic (2, <=2)-subgraph with deg(y_star) <= 1."""
    edges = [(x, y) for x in range(nX) for y in range(nY) if masks[x] & (1 << y)]
    m_e = len(edges)
    inc_x = {x: [] for x in range(nX)}
    inc_y = {y: [] for y in range(nY)}
    for i, (x, y) in enumerate(edges):
        inc_x[x].append(i)
        inc_y[y].append(i)
    rows, lbs, ubs = [], [], []
    for x in range(nX):
        r = np.zeros(m_e); r[inc_x[x]] = 1.0
        rows.append(r); lbs.append(2.0); ubs.append(2.0)
    for y in range(nY):
        r = np.zeros(m_e); r[inc_y[y]] = 1.0
        rows.append(r); lbs.append(0.0); ubs.append(1.0 if y == y_star else 2.0)
    c = np.zeros(m_e)
    while True:
        res = milp(c=c, integrality=np.ones(m_e), bounds=Bounds(0, 1),
                   constraints=LinearConstraint(np.array(rows), lbs, ubs))
        if not res.success:
            return False, None
        chosen = [edges[i] for i in range(m_e) if res.x[i] > 0.5]
        G = nx.Graph()
        G.add_nodes_from(range(nX + nY))
        for x, y in chosen:
            G.add_edge(x, nX + y)
        cycles = nx.cycle_basis(G)
        if not cycles:
            return True, chosen
        for cyc in cycles:
            cs = set(cyc)
            r = np.zeros(m_e)
            for i, (x, y) in enumerate(edges):
                if x in cs and (nX + y) in cs:
                    r[i] = 1.0
            rows.append(r); lbs.append(-np.inf); ubs.append(len(cyc) - 1.0)


def find_max_cycle_2matching(nX, nY, masks, y_star, rng):
    """Try to find a valid (2, <=2)-subgraph M with deg(y_star) <= 1 that HAS cycles (preferring C4s/short cycles)."""
    edges = [(x, y) for x in range(nX) for y in range(nY) if masks[x] & (1 << y)]
    m_e = len(edges)
    inc_x = {x: [] for x in range(nX)}
    inc_y = {y: [] for y in range(nY)}
    for i, (x, y) in enumerate(edges):
        inc_x[x].append(i)
        inc_y[y].append(i)
    rows, lbs, ubs = [], [], []
    for x in range(nX):
        r = np.zeros(m_e); r[inc_x[x]] = 1.0
        rows.append(r); lbs.append(2.0); ubs.append(2.0)
    for y in range(nY):
        r = np.zeros(m_e); r[inc_y[y]] = 1.0
        rows.append(r); lbs.append(0.0); ubs.append(1.0 if y == y_star else 2.0)
    # Try several random objectives to get cyclic 2-matchings
    best_M = None
    best_c = 0
    for _ in range(5):
        c = np.array([rng.uniform(-1, 1) for _ in range(m_e)])
        res = milp(c=c, integrality=np.ones(m_e), bounds=Bounds(0, 1),
                   constraints=LinearConstraint(np.array(rows), lbs, ubs))
        if res.success:
            chosen = [edges[i] for i in range(m_e) if res.x[i] > 0.5]
            cc = count_cycles(nX, nY, chosen)
            if cc > best_c:
                best_c = cc
                best_M = chosen
    return best_M, best_c


def test_single_shortest_alt_path_trap(nX, nY, masks, chosen, y_star):
    """
    Check if taking THE VERY FIRST shortest alternating path from C_all to ANY unsaturated y
    (without checking if it creates a new cycle!) can EVER create a new cycle (keep cycle count same or higher).
    """
    G = nx.Graph()
    G.add_nodes_from(range(nX + nY))
    for x, y in chosen:
        G.add_edge(x, nX + y)
    cycles = nx.cycle_basis(G)
    if not cycles:
        return "no_cycle", 0
    cur_c = len(cycles)
    chosen_set = set(chosen)
    degY = [0] * nY
    for x, y in chosen:
        degY[y] += 1

    # Pick first cycle C and first edge (x0, y0) of C
    cyc = cycles[0]
    X_C = [v for v in cyc if v < nX]
    x0 = X_C[0]
    y0 = [y for y in range(nY) if (x0, y) in chosen_set][0]

    q = deque([("X", x0)])
    vis_x = {x0}
    vis_y = set()
    par = {}
    while q:
        kind, u = q.popleft()
        if kind == "X":
            for y in range(nY):
                if (masks[u] & (1 << y)) and (u, y) not in chosen_set and y not in vis_y:
                    vis_y.add(y)
                    par[("Y", y)] = ("X", u)
                    cap_y = 1 if y == y_star else 2
                    eff_deg_y = degY[y] - (1 if y == y0 else 0)
                    if eff_deg_y < cap_y and not (u == x0 and y == y0):
                        new_set = set(chosen_set)
                        new_set.remove((x0, y0))
                        cur_node = ("Y", y)
                        while cur_node != ("X", x0):
                            prev = par[cur_node]
                            if cur_node[0] == "Y":
                                new_set.add((prev[1], cur_node[1]))
                            else:
                                new_set.remove((cur_node[1], prev[1]))
                            cur_node = prev
                        new_c = count_cycles(nX, nY, list(new_set))
                        return ("decreased" if new_c < cur_c else "NEW_CYCLE_CREATED"), new_c - cur_c
                    for x_next in range(nX):
                        if (x_next, y) in chosen_set and (x_next, y) != (x0, y0) and x_next not in vis_x:
                            vis_x.add(x_next)
                            par[("X", x_next)] = ("Y", y)
                            q.append(("X", x_next))
    return "NO_ALT_PATH", 0


def main():
    t0 = time.time()
    rng = random.Random(202604)

    print("=" * 70)
    print("PART 1: STRESS-TEST (*)-GRAPHS AT |X| = 7, 8, 9 (ENDPOINT LF + CYCLE BREAK)")
    print("=" * 70)

    lf_fails = 0
    lf_tested = 0
    naive_new_cycle = 0
    naive_no_alt = 0
    naive_total = 0
    full_bfs_stuck = 0
    full_bfs_total = 0

    configs = [
        (6, 7, 20),
        (7, 8, 15),
        (8, 9, 8),
        (8, 10, 6),
        (9, 10, 4),
    ]
    for nX, nY, trials in configs:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            masks = [fullY] * nX
            edges = [(x, y) for x in range(nX) for y in range(nY)]
            # Bias to create dense pockets/cycles + sparse bridges
            if tr % 2 == 0:
                rng.shuffle(edges)
            else:
                edges.sort(key=lambda e: (e[0], -e[1], rng.random()))
            for x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast(nX, nY, masks):
                    masks[x] ^= (1 << y)

            # Test endpoint LF for 3 choices of y*
            for y_star in range(min(nY, 3)):
                lf_tested += 1
                ok_lf, _ = check_endpoint_lf_milp(nX, nY, masks, y_star)
                if not ok_lf:
                    lf_fails += 1
                    print(f"!!! COUNTEREXAMPLE TO (*)=>ENDPOINT LF !!! |X|={nX}, |Y|={nY}, y*={y_star}")
                    for x in range(nX):
                        print(f"  x={x}: {[y for y in range(nY) if masks[x] & (1 << y)]}")
                    return

                # Find cyclic 2-matching and test both naive 1st-BFS and full 1-pass BFS
                M, cc = find_max_cycle_2matching(nX, nY, masks, y_star, rng)
                if M is not None and cc > 0:
                    naive_total += 1
                    status, _ = test_single_shortest_alt_path_trap(nX, nY, masks, M, y_star)
                    if status == "NEW_CYCLE_CREATED":
                        naive_new_cycle += 1
                    elif status == "NO_ALT_PATH":
                        naive_no_alt += 1

                    full_bfs_total += 1
                    cur = M
                    ok_break = True
                    while count_cycles(nX, nY, cur) > 0:
                        cur, step_ok = try_break_cycle_alt_path(nX, nY, masks, cur, y_star)
                        if not step_ok:
                            ok_break = False
                            break
                    if not ok_break:
                        full_bfs_stuck += 1
                        print(f"  [FULL 1-PASS BFS STUCK!] |X|={nX}, |Y|={nY}, y*={y_star}, rem_cyc={count_cycles(nX, nY, cur)}")
        print(f"  (|X|={nX}, |Y|={nY}): done in {time.time()-t0:.1f}s | lf_fails={lf_fails}/{lf_tested} | naive_new_cyc={naive_new_cycle}/{naive_total} | naive_no_alt={naive_no_alt} | full_bfs_stuck={full_bfs_stuck}/{full_bfs_total}")

    print("\nSUMMARY:")
    print(f"  Endpoint LF failures:           {lf_fails}/{lf_tested}")
    print(f"  Naive 1st-edge BFS new-cycle:   {naive_new_cycle}/{naive_total}")
    print(f"  Naive 1st-edge BFS no-alt-path: {naive_no_alt}/{naive_total}")
    print(f"  Full 1-pass BFS stuck:          {full_bfs_stuck}/{full_bfs_total}")
    print(f"  Total elapsed:                  {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
