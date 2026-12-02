"""
Test:
1. In a (*)-graph H=(X, Y), start with a (2, <=2)-subgraph M that has cycles (forced by MILP maximizing cycles!).
2. Check whether a SINGLE shortest alternating path from a cycle C to an unsaturated y_t
   (choosing the cycle-avoiding edge at each y_i) ALWAYS strictly reduces the number of cycles!
"""
import random
import networkx as nx
import numpy as np
from collections import deque
from scipy.optimize import milp, LinearConstraint, Bounds
from sa_break_star import check_star_fast


def find_2matching_with_cycles(nX, nY, masks, y_star):
    """Find a (2, <=2)-subgraph M of H with deg(y_star) <= 1, trying to have cycles."""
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
    # Random objective to encourage varied 2-matchings (including ones with cycles!)
    rng = random.Random(nX * 100 + y_star)
    c = np.array([rng.uniform(-1, 1) for _ in range(m_e)])
    res = milp(c=c, integrality=np.ones(m_e), bounds=Bounds(0, 1),
               constraints=LinearConstraint(np.array(rows), lbs, ubs))
    if not res.success:
        return None
    chosen = [edges[i] for i in range(m_e) if res.x[i] > 0.5]
    return chosen


def count_cycles(nX, nY, chosen):
    G = nx.Graph()
    G.add_nodes_from(range(nX + nY))
    for x, y in chosen:
        G.add_edge(x, nX + y)
    return len(nx.cycle_basis(G))


def try_break_cycle_alt_path(nX, nY, masks, chosen, y_star):
    """
    Given a (2, <=2)-subgraph `chosen` with >= 1 cycle, try to break a cycle via
    a shortest alternating path from a cycle C to an unsaturated y_t.
    """
    G = nx.Graph()
    G.add_nodes_from(range(nX + nY))
    for x, y in chosen:
        G.add_edge(x, nX + y)
    cycles = nx.cycle_basis(G)
    if not cycles:
        return chosen, True

    cur_cyc_cnt = len(cycles)
    chosen_set = set(chosen)
    degY = [0] * nY
    for x, y in chosen:
        degY[y] += 1

    # Try starting from each cycle C and each edge (x0, y0) of C
    for cyc in cycles:
        X_C = [v for v in cyc if v < nX]
        for x0 in X_C:
            # Find M-neighbors of x0
            m_nbrs = [y for y in range(nY) if (x0, y) in chosen_set]
            for y0 in m_nbrs:
                # Open C by deleting (x0, y0); now x0 needs a new neighbor!
                # BFS alternating paths: from x -> non-M y -> M x' -> ...
                # parent[node] = prev_node
                q = deque()
                vis_x = {x0}
                vis_y = set()
                par = {}
                # Push x0
                q.append(("X", x0))
                while q:
                    kind, u = q.popleft()
                    if kind == "X":
                        for y in range(nY):
                            if (masks[u] & (1 << y)) and (u, y) not in chosen_set and y not in vis_y:
                                vis_y.add(y)
                                par[("Y", y)] = ("X", u)
                                # Check if y is unsaturated (note: y0 just lost 1 degree, but adding x0-y0 back is trivial)
                                cap_y = 1 if y == y_star else 2
                                eff_deg_y = degY[y] - (1 if y == y0 else 0)
                                if eff_deg_y < cap_y and not (u == x0 and y == y0):
                                    # Reconstruct swap!
                                    new_set = set(chosen_set)
                                    new_set.remove((x0, y0))
                                    cur_node = ("Y", y)
                                    while cur_node != ("X", x0):
                                        prev = par[cur_node]
                                        if cur_node[0] == "Y":
                                            # prev=("X", ux) -> cur=("Y", uy): ADD edge
                                            new_set.add((prev[1], cur_node[1]))
                                        else:
                                            # prev=("Y", uy) -> cur=("X", ux): REMOVE edge
                                            new_set.remove((cur_node[1], prev[1]))
                                        cur_node = prev
                                    if count_cycles(nX, nY, list(new_set)) < cur_cyc_cnt:
                                        return list(new_set), True
                                # Continue through M-neighbors of y (excluding (x0, y0))
                                for x_next in range(nX):
                                    if (x_next, y) in chosen_set and (x_next, y) != (x0, y0) and x_next not in vis_x:
                                        vis_x.add(x_next)
                                        par[("X", x_next)] = ("Y", y)
                                        q.append(("X", x_next))
    return chosen, False


def main():
    rng = random.Random(2026)
    total_with_cycles = 0
    broken_ok = 0
    stuck = 0
    for nX, nY, trials in [(4, 5, 30), (5, 6, 30), (6, 7, 25), (7, 8, 15)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            masks = [fullY] * nX
            edges = [(x, y) for x in range(nX) for y in range(nY)]
            rng.shuffle(edges)
            for x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast(nX, nY, masks):
                    masks[x] ^= (1 << y)
            for y_star in range(min(nY, 3)):
                M = find_2matching_with_cycles(nX, nY, masks, y_star)
                assert M is not None, "2-matching failed!"
                c0 = count_cycles(nX, nY, M)
                if c0 == 0:
                    continue
                total_with_cycles += 1
                cur = M
                ok = True
                while count_cycles(nX, nY, cur) > 0:
                    cur, step_ok = try_break_cycle_alt_path(nX, nY, masks, cur, y_star)
                    if not step_ok:
                        ok = False
                        break
                if ok:
                    broken_ok += 1
                else:
                    stuck += 1
                    if stuck <= 2:
                        print(f"  [STUCK] nX={nX}, nY={nY}, y*={y_star}, remaining cycles={count_cycles(nX, nY, cur)}")
    print(f"Total 2-matchings with cycles: {total_with_cycles}, broken to 0 cycles by 1-pass BFS alt-path: {broken_ok}, stuck: {stuck}")


if __name__ == "__main__":
    main()
