r"""
Precision diagnostics for Gap A and Gap B:

Part 1 (Gap A - Shortest Rado Chain & Existential Degree-Safe Unblocking):
  A1. When running SHORTEST Rado BFS from x0 in E_T (both pure-outside and with 1-endpoint pivots),
      does the VERY FIRST shortest Rado chain EVER produce deg_{F'}(w) > c(w) for some w in Y \ T?
      Print the exact example if it happens!
  A2. EXISTENTIAL GAP A (via MILP / exact search!):
      Given (*)-graph H, Forest Transversal F, and blocking set T (containing B0, deg_F(y) >= c(y) for y in T),
      does there ALWAYS exist SOME Forest Transversal F' such that:
        - deg_{F'}(z) <= deg_F(z) for all z in T,
        - sum_{z in T} deg_{F'}(z) < sum_{z in T} deg_F(z),
        - deg_{F'}(w) <= c(w) for all w in Y \ T  (OR even stronger: deg_{F'}(w) <= deg_F(w) + 1)?
      Note: When T = S0 = {y : deg_F(y) >= c(y)}, "deg_{F'}(w) <= c(w) for w in Y \ T" is
      EXACTLY Phi(F') <= Phi(F) (and Phi(F') < Phi(F) if z0 in B0)!
      What if we ALSO test Gap A for ARBITRARY blocking sets T with B0 <= T <= S0,
      requiring deg_{F'}(w) <= deg_F(w) + 1 for ALL w in Y \ T?

Part 2 (Gap B - Well-Founded Potential & Dissecting the 1 CYCLE_IN_NEUTRAL):
  B1. Test strict lexicographic potential descent on:
      - All 280 Planted-C4 instances (including the 1 v4 neutral-cycle instance!)
      - All 206 Edge-Minimal (*)-graphs (|X| = 6..12)
      - Biplane(7,4,2)-a0 & Paley(11,5,2)-a0
  B2. Specifically test candidate well-founded potentials:
      P1: (Phi(F), |T_min(F)|) where T_min(F) is the minimal FR blocking set?
          Wait: if Gap A holds, T_min(F) is ALWAYS empty! So what IS the FR invariant?
      P2: True FR witness-tree execution: execute a swap ONLY on a vertex z in T \ B0
          that strictly decreases the BFS layer distance dist(U0, B0) — wait: can a
          single layer-1 Rado swap INCREASE dist(U0, B0)? Let's measure!
      P3: Direct multi-step BFS / DFS in the Phi-preserving neutral graph:
          how many neutral moves are EVER needed to drop Phi(F) by 1?
          And does there ALWAYS exist a SINGLE Forest Transversal F' with Phi(F') < Phi(F)
          differing from F in how many edges?
"""
import time
import random
from collections import deque
from diag_cycle_mechanism import check_star_fast_large
from test_forest_fr import (
    is_forest_edges,
    find_forest_transversal,
    get_caps,
    get_degs,
    phi_potential,
    build_biplane_7_4_2_minus_a0,
    build_paley_11_5_2_minus_a0,
)
from test_forest_fr_v2 import find_valid_swap_for_x
from test_forest_fr_v3 import find_rado_unblock_move


def find_shortest_rado_move(nX, nY, masks, F, T, allow_pivot=True):
    """
    Find a SHORTEST (minimum number of changed edges) Rado chain starting from ANY x0 in E_T
    that drops sum_{z in T} deg(z) without raising any z in T.
    Returns (len_chain, new_F, max_delta_out, any_over_cap_out) or None.
    """
    degF = get_degs(nY, F)
    E_T = [x for x in range(nX) if F[x][0] in T or F[x][1] in T]
    best = None

    for x0 in E_T:
        F0 = {x: e for x, e in F.items() if x != x0}
        adj = [[] for _ in range(nY)]
        for x, (u, v) in F0.items():
            adj[u].append((v, x))
            adj[v].append((u, x))
        comp = [-1] * nY
        cid = 0
        for y in range(nY):
            if comp[y] == -1:
                q = deque([y])
                comp[y] = cid
                while q:
                    cur = q.popleft()
                    for nxt, _ in adj[cur]:
                        if comp[nxt] == -1:
                            comp[nxt] = cid
                            q.append(nxt)
                cid += 1

        def path_x_edges(a, b):
            par = {a: None}
            q = deque([a])
            while q:
                cur = q.popleft()
                if cur == b:
                    break
                for nxt, x_lbl in adj[cur]:
                    if nxt not in par:
                        par[nxt] = (cur, x_lbl)
                        q.append(nxt)
            res = []
            cur = b
            while par[cur] is not None:
                prev, x_lbl = par[cur]
                res.append(x_lbl)
                cur = prev
            return res

        vis_x = {x0: 0}
        par_x = {}
        q = deque([x0])
        while q:
            cur_x = q.popleft()
            d = vis_x[cur_x]
            if best is not None and d + 1 >= best[0]:
                break
            old_u, old_v = F[cur_x]
            if allow_pivot:
                nbrs = [y for y in range(nY) if (masks[cur_x] & (1 << y)) and (y not in T or y == old_u or y == old_v)]
            else:
                nbrs = [y for y in range(nY) if (masks[cur_x] & (1 << y)) and y not in T]

            for i in range(len(nbrs)):
                for j in range(i + 1, len(nbrs)):
                    w1, w2 = nbrs[i], nbrs[j]
                    if (w1 == old_u and w2 == old_v) or (w1 == old_v and w2 == old_u):
                        continue
                    if cur_x == x0 and (w1 in T and w2 in T):
                        continue
                    if comp[w1] != comp[w2]:
                        new_F = dict(F0)
                        tx, te = cur_x, (w1, w2)
                        new_F[tx] = te
                        while tx in par_x:
                            px, pe = par_x[tx]
                            new_F[px] = pe
                            tx = px
                        if not is_forest_edges(nY, new_F):
                            continue
                        degN = get_degs(nY, new_F)
                        if any(degN[z] > degF[z] for z in T):
                            continue
                        if not any(degN[z] < degF[z] for z in T):
                            continue
                        max_d = max((degN[w] - degF[w] for w in range(nY) if w not in T), default=0)
                        if best is None or d + 1 < best[0]:
                            best = (d + 1, new_F, max_d)
                    else:
                        for nxt_x in path_x_edges(w1, w2):
                            if nxt_x not in vis_x:
                                vis_x[nxt_x] = d + 1
                                par_x[nxt_x] = (cur_x, (w1, w2))
                                q.append(nxt_x)
    return best


def test_part1_gapA():
    print("=" * 72)
    print("PART 1: GAP A DIAGNOSTICS (SHORTEST RADO CHAIN DELTA_OUT)")
    print("=" * 72)
    rng = random.Random(20261202)
    tot = 0
    shortest_gt1_pivot = 0
    shortest_overcap_pivot = 0
    shortest_gt1_pure = 0
    shortest_overcap_pure = 0
    any_safe_fail_pure = 0
    any_safe_fail_pivot = 0
    sample_printed = False

    for nX, nY, trials in [(5, 6, 120), (6, 7, 150), (7, 8, 120), (8, 9, 80)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            # Random spanning tree F
            parent = list(range(nY))
            def find(a):
                while parent[a] != a:
                    parent[a] = parent[parent[a]]
                    a = parent[a]
                return a
            pairs = [(u, v) for u in range(nY) for v in range(u + 1, nY)]
            rng.shuffle(pairs)
            F = {}
            idx = 0
            for (u, v) in pairs:
                ru, rv = find(u), find(v)
                if ru != rv:
                    parent[ru] = rv
                    F[idx] = (u, v)
                    idx += 1
                    if idx == nX:
                        break
            deg = get_degs(nY, F)
            cands = [y for y in range(nY) if deg[y] >= 2]
            if not cands:
                continue
            y_star = rng.choice(cands)
            caps = get_caps(nY, y_star)
            T = {y for y in range(nY) if deg[y] >= caps[y]}

            # Adversarially prune Y \ T edges first
            masks = [fullY] * nX
            edges = []
            for x in range(nX):
                u, v = F[x]
                for y in range(nY):
                    if y == u or y == v:
                        continue
                    edges.append(((0 if y not in T else 1, rng.random()), x, y))
            edges.sort()
            for _, x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast_large(nX, nY, masks):
                    masks[x] ^= (1 << y)

            tot += 1
            # Test 1: shortest with pivots
            r1 = find_shortest_rado_move(nX, nY, masks, F, T, allow_pivot=True)
            if r1 is None:
                any_safe_fail_pivot += 1
            else:
                L, nF, md = r1
                if md >= 2:
                    shortest_gt1_pivot += 1
                    degN = get_degs(nY, nF)
                    if any(degN[w] > caps[w] for w in range(nY) if w not in T):
                        shortest_overcap_pivot += 1
                        if not sample_printed:
                            sample_printed = True
                            print(f"  [SHORTEST PIVOT OVERCAP!] |X|={nX}, |Y|={nY}, y*={y_star}, L={L}, md={md}")
                            print(f"    T={sorted(T)}, degF={deg}, degN={degN}, caps={caps}")
                            print(f"    F ={F}")
                            print(f"    nF={nF}")
                            for x in range(nX):
                                print(f"    N({x})={[y for y in range(nY) if masks[x] & (1 << y)]}")

            # Test 2: shortest pure outside (no pivots)
            r2 = find_shortest_rado_move(nX, nY, masks, F, T, allow_pivot=False)
            if r2 is None:
                any_safe_fail_pure += 1
            else:
                L2, nF2, md2 = r2
                if md2 >= 2:
                    shortest_gt1_pure += 1
                    degN2 = get_degs(nY, nF2)
                    if any(degN2[w] > caps[w] for w in range(nY) if w not in T):
                        shortest_overcap_pure += 1

    print(f"  Tested {tot} adversarial (H, F, T):")
    print(f"    Shortest (with pivot): none={any_safe_fail_pivot}, delta>=2: {shortest_gt1_pivot}, overcap(degN>c): {shortest_overcap_pivot}")
    print(f"    Shortest (pure out)  : none={any_safe_fail_pure}, delta>=2: {shortest_gt1_pure}, overcap(degN>c): {shortest_overcap_pure}")


def test_part2_gapB_potential():
    """
    Test candidate well-founded potentials on the 1 v4 neutral-cycle case and ALL 280 Planted-C4 + 206 Edge-Minimal!
    Wait: What happens if we measure:
      Potential A: Layer distance `dist(U0, B0)` (minimum number of layers to unblock some b in B0)!
      Does there ALWAYS exist a SINGLE layer-1 move (from `find_rado_unblock_move` / 1-edge swap)
      that STRICTLY DECREASES `(Phi(F), dist(U0, B0), |T_at_dist_minus_1|)`?!
      Let's check!
    """
    print("\n" + "=" * 72)
    print("PART 2: GAP B - TESTING STRICT WELL-FOUNDED POTENTIAL DESCENT")
    print("=" * 72)

    def compute_layer_vector(nX, nY, masks, F, caps):
        """
        Compute FR layers:
          L_0 = {y : deg_F(y) < caps[y]}
          L_{d+1} = vertices z in T that can be unblocked (1-edge or Rado, delta_out <= 1)
                    using only raised vertices in L_0 U ... U L_d.
        Stop as soon as some b in B0 is reached at layer d_B0!
        Return (d_B0, size_of_T_before_reaching_B0, layer_1_moves_list).
        """
        deg = get_degs(nY, F)
        B0 = {y for y in range(nY) if deg[y] > caps[y]}
        if not B0:
            return 0, 0, []
        T = {y for y in range(nY) if deg[y] >= caps[y]}
        # Also collect ALL valid layer-1 neutral moves (lowering some z in T \ B0, raising only U0 by <=1)
        layer1_moves = []
        # First check if B0 is directly reachable at layer 1!
        # Collect all 1-edge moves on B0
        for x in range(nX):
            r = find_valid_swap_for_x(nY, masks, F, x, T, B0)
            if r is not None:
                new_e, _ = r
                nF = dict(F); nF[x] = new_e
                return 1, len(T), [nF]
        rB = find_rado_unblock_move(nX, nY, masks, F, T, B0)
        if rB is not None:
            return 1, len(T), [rB[0]]

        # Collect ALL layer-1 moves (1-edge and Rado) for every z in T \ B0
        T_init = set(T)
        # 1-edge moves for each x touching T_init \ B0
        for x in range(nX):
            u, v = F[x]
            if u not in (T_init - B0) and v not in (T_init - B0):
                continue
            comp_x = None
            nbrs = [y for y in range(nY) if masks[x] & (1 << y)]
            # Find ALL valid swaps for x dropping something in T_init \ B0
            r = find_valid_swap_for_x(nY, masks, F, x, T_init, T_init - B0)
            if r is not None:
                new_e, dropped = r
                nF = dict(F); nF[x] = new_e
                layer1_moves.append((set(dropped), nF))
        # Also Rado moves targeting each z in T_init \ B0 individually
        for z in (T_init - B0):
            rz = find_rado_unblock_move(nX, nY, masks, F, T_init, {z})
            if rz is not None:
                layer1_moves.append((set(rz[1]), rz[0]))

        # Now compute full layer distance d_B0
        d = 1
        while True:
            # Find all unblockable in T \ B0 at current T
            unblocked = set()
            for x in range(nX):
                r = find_valid_swap_for_x(nY, masks, F, x, T, T - B0)
                if r is not None:
                    unblocked.update(r[1])
            rem = (T - B0) - unblocked
            while rem:
                rr = find_rado_unblock_move(nX, nY, masks, F, T, rem)
                if rr is None:
                    break
                got = set(rr[1]) & rem
                if not got:
                    break
                unblocked.update(got)
                rem -= got
            if not unblocked:
                return 999, len(T), layer1_moves
            T -= unblocked
            d += 1
            # Check B0 at new T
            for x in range(nX):
                if find_valid_swap_for_x(nY, masks, F, x, T, B0) is not None:
                    return d, len(T), [m[1] for m in layer1_moves]
            if find_rado_unblock_move(nX, nY, masks, F, T, B0) is not None:
                return d, len(T), [m[1] for m in layer1_moves]

    def solve_by_strict_potential(nX, nY, masks, y_star, F_init):
        """
        Strictly descend lexicographic potential (Phi(F), dist(U0, B0), |T_before_B0|)!
        NO visited set, NO hacks — PURE well-founded descent!
        If no single layer-1 move strictly lowers the potential, FAIL immediately!
        """
        caps = get_caps(nY, y_star)
        F = dict(F_init)
        steps = 0
        while True:
            phi = phi_potential(nY, F, caps)
            if phi == 0:
                return F, "SUCCESS", steps
            d, tsz, l1_moves = compute_layer_vector(nX, nY, masks, F, caps)
            if d == 999:
                return F, "STUCK_LAYER", steps
            if d == 1:
                F = l1_moves[0]
                assert phi_potential(nY, F, caps) < phi
                steps += 1
                continue
            # Check if ANY layer-1 move strictly decreases (phi, d, tsz)!
            cur_pot = (phi, d, tsz)
            best_F = None
            best_pot = cur_pot
            for cand_F in l1_moves:
                c_phi = phi_potential(nY, cand_F, caps)
                if c_phi < phi:
                    best_F = cand_F
                    best_pot = (c_phi, 0, 0)
                    break
                if c_phi == phi:
                    cd, ctsz, _ = compute_layer_vector(nX, nY, masks, cand_F, caps)
                    if (c_phi, cd, ctsz) < best_pot:
                        best_pot = (c_phi, cd, ctsz)
                        best_F = cand_F
            if best_F is None:
                return F, f"POTENTIAL_LOCAL_MIN(pot={cur_pot}, l1={len(l1_moves)})", steps
            F = best_F
            steps += 1

    # Test on Biplane, Paley, Planted-C4 (280), Edge-Minimal (|X|=6..10)
    t0 = time.time()
    for name, (nX, nY, masks) in [
        ("Biplane(7,4,2)-a0", build_biplane_7_4_2_minus_a0()),
        ("Paley(11,5,2)-a0", build_paley_11_5_2_minus_a0()),
    ]:
        ok = tot = 0
        fails = {}
        for y_star in range(nY):
            for hub in [None, y_star, (y_star + 1) % nY]:
                tot += 1
                F0 = find_forest_transversal(nX, nY, masks, adversarial_hub=hub)
                _, st, _ = solve_by_strict_potential(nX, nY, masks, y_star, F0)
                if st == "SUCCESS":
                    ok += 1
                else:
                    fails[st] = fails.get(st, 0) + 1
        print(f"  {name:20s}: {ok}/{tot}  fails={fails}")

    rng = random.Random(314159)
    ok = tot = 0
    fails = {}
    first_fail = None
    for nX, nY, trials in [(6, 7, 25), (7, 8, 20), (8, 9, 15), (9, 10, 10)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            masks = [fullY] * nX
            edges = [(x, y) for x in range(nX) for y in range(nY)]
            def prio(e):
                x, y = e
                if x in (0, 1) and y in (0, 1): return (2, rng.random())
                if x in (0, 1): return (0, rng.random())
                return (1, rng.random())
            edges.sort(key=prio)
            for x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast_large(nX, nY, masks):
                    masks[x] ^= (1 << y)
            for y_star in [0, 2]:
                for hub in [y_star, 0]:
                    tot += 1
                    F0 = find_forest_transversal(nX, nY, masks, adversarial_hub=hub)
                    F1, st, _ = solve_by_strict_potential(nX, nY, masks, y_star, F0)
                    if st == "SUCCESS":
                        ok += 1
                    else:
                        fails[st] = fails.get(st, 0) + 1
                        if first_fail is None:
                            first_fail = (st, nX, nY, y_star, masks, F1)
    print(f"  Planted-C4 (strict pot): {ok}/{tot}  fails={fails} ({time.time()-t0:.1f}s)")
    if first_fail is not None:
        st, nX, nY, y_star, masks, F1 = first_fail
        print(f"    First fail: {st}, |X|={nX}, |Y|={nY}, y*={y_star}")
        print(f"    deg={get_degs(nY, F1)}, F={F1}")
        for x in range(nX):
            print(f"    N({x})={[y for y in range(nY) if masks[x] & (1 << y)]}")

    rng2 = random.Random(20261202)
    em_ok = em_tot = 0
    em_fails = {}
    for nX, nY, trials in [(6, 7, 25), (7, 8, 20), (8, 9, 15), (9, 10, 10), (10, 11, 8)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            masks = [fullY] * nX
            edges = [(x, y) for x in range(nX) for y in range(nY)]
            rng2.shuffle(edges)
            for x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast_large(nX, nY, masks):
                    masks[x] ^= (1 << y)
            for y_star in [0, 1]:
                em_tot += 1
                F0 = find_forest_transversal(nX, nY, masks, adversarial_hub=y_star)
                _, st, _ = solve_by_strict_potential(nX, nY, masks, y_star, F0)
                if st == "SUCCESS":
                    em_ok += 1
                else:
                    em_fails[st] = em_fails.get(st, 0) + 1
    print(f"  Edge-Minimal (strict pot): {em_ok}/{em_tot}  fails={em_fails} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    test_part1_gapA()
    test_part2_gapB_potential()
