r"""
Targeted FALSIFICATION attempt on our two candidate theorems:
  Candidate Theorem A: In ANY (*)-graph H, Forest Transversal F, and blocking set T,
    the SHORTEST pure-outside Rado chain (or shortest cancellation-aware Rado chain)
    ALWAYS exists AND ALWAYS satisfies delta_out(w) <= 1 (or at least deg_{F'}(w) <= c(w))!
  Candidate Theorem B: Under cancellation-aware Rado moves, the lexicographic potential
    (Phi(F), dist(U0, B0), |T_before_B0|) NEVER has a local minimum when Phi(F) > 0!

Specifically:
  1. Force L >= 2 (by deleting cross-component Y\T edges from E_T FIRST!) and check
     if a shortest pure-outside Rado chain can EVER have delta_out >= 2 or none!
  2. Check if there is ANY (*)-graph where EVERY pure-outside Rado chain has delta_out >= 2!
  3. Test strict potential descent on harder / deeper-layer (d >= 3) graphs up to |X| = 12!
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
    components_without_edge,
)
from diag_gap_AB import find_shortest_rado_move
from test_gap_AB_v2 import find_cancel_rado_move


def test_force_long_chains():
    print("=" * 72)
    print("1. TARGETED FALSIFICATION OF CANDIDATE A (FORCING L >= 2 CHAINS)")
    print("=" * 72)
    t0 = time.time()
    rng = random.Random(2026120201)
    len_dist_pure = {}
    len_dist_piv = {}
    gt1_pure = over_pure = none_pure = 0
    gt1_piv = over_piv = none_piv = 0
    sample_gt1 = None

    for nX, nY, trials in [(6, 7, 300), (7, 8, 300), (8, 9, 250), (9, 10, 150)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            # Build a LONG PATH forest F (maximizes blocking and chain lengths!)
            perm = list(range(nY))
            rng.shuffle(perm)
            F = {i: (perm[i], perm[i + 1]) for i in range(nX)}
            # Put y_star in the MIDDLE of the path so deg(y_star) = 2 > 1 and T is huge!
            y_star = perm[nY // 2]
            caps = get_caps(nY, y_star)
            deg = get_degs(nY, F)
            # Pick T = contiguous middle segment containing y_star (size 2..nY-3)
            k_left = rng.randint(1, nY // 2)
            k_right = rng.randint(nY // 2, nY - 2)
            T = {perm[i] for i in range(k_left, k_right + 1)}
            E_T = {x for x in range(nX) if F[x][0] in T or F[x][1] in T}

            # Adversarially prune:
            # Prio 0: for x in E_T, delete ALL edges to Y \ T that are in DIFFERENT comp of F - e_x!
            # Prio 1: for x in E_T, delete remaining Y \ T edges
            # Prio 2: for x in E_in, delete edges
            # Prio 3: T edges
            masks = [fullY] * nX
            edges = []
            for x in range(nX):
                u, v = F[x]
                comp_x = components_without_edge(nY, F, x)
                for y in range(nY):
                    if y == u or y == v:
                        continue
                    if x in E_T:
                        if y not in T:
                            # If u or v is outside T, delete edges to OTHER comp first!
                            other_c = (u not in T and comp_x[y] != comp_x[u]) or (v not in T and comp_x[y] != comp_x[v])
                            p = 0 if other_c else 1
                        else:
                            p = 3
                    else:
                        p = 2 if y not in T else 3
                    edges.append(((p, rng.random()), x, y))
            edges.sort()
            for _, x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast_large(nX, nY, masks):
                    masks[x] ^= (1 << y)

            # Test pure outside shortest
            r_pure = find_shortest_rado_move(nX, nY, masks, F, T, allow_pivot=False)
            if r_pure is None:
                none_pure += 1
                print(f"  [PURE NONE!!] |X|={nX}, |Y|={nY}, y*={y_star}, T={sorted(T)}")
                print(f"    F={F}")
                for x in range(nX):
                    print(f"    N({x})={[y for y in range(nY) if masks[x] & (1 << y)]}")
                return
            Lp, nFp, mdp = r_pure
            len_dist_pure[Lp] = len_dist_pure.get(Lp, 0) + 1
            if mdp >= 2:
                gt1_pure += 1
                degNp = get_degs(nY, nFp)
                if any(degNp[w] > caps[w] for w in range(nY) if w not in T):
                    over_pure += 1
                if sample_gt1 is None:
                    sample_gt1 = ("PURE", nX, nY, y_star, T, F, nFp, masks, Lp, mdp)

            # Test pivot-allowed shortest
            r_piv = find_shortest_rado_move(nX, nY, masks, F, T, allow_pivot=True)
            if r_piv is None:
                none_piv += 1
                print(f"  [PIVOT NONE!!] |X|={nX}, |Y|={nY}, y*={y_star}, T={sorted(T)}")
                return
            Lv, nFv, mdv = r_piv
            len_dist_piv[Lv] = len_dist_piv.get(Lv, 0) + 1
            if mdv >= 2:
                gt1_piv += 1
                degNv = get_degs(nY, nFv)
                if any(degNv[w] > caps[w] for w in range(nY) if w not in T):
                    over_piv += 1
                if sample_gt1 is None:
                    sample_gt1 = ("PIVOT", nX, nY, y_star, T, F, nFv, masks, Lv, mdv)

    print(f"  Done 1000 forced-long-chain instances in {time.time()-t0:.1f}s:")
    print(f"    Pure out: len_dist={dict(sorted(len_dist_pure.items()))}, none={none_pure}, delta>=2={gt1_pure}, overcap={over_pure}")
    print(f"    Pivot   : len_dist={dict(sorted(len_dist_piv.items()))}, none={none_piv}, delta>=2={gt1_piv}, overcap={over_piv}")
    if sample_gt1 is not None:
        kind, nX, nY, y_star, T, F, nF, masks, L, md = sample_gt1
        print(f"\n  Sample delta>=2 ({kind}, L={L}, md={md}): |X|={nX}, |Y|={nY}, y*={y_star}, T={sorted(T)}")
        print(f"    degF={get_degs(nY, F)}, degN={get_degs(nY, nF)}, caps={get_caps(nY, y_star)}")
        print(f"    F ={F}")
        print(f"    nF={nF}")
        for x in range(nX):
            print(f"    N({x})={[y for y in range(nY) if masks[x] & (1 << y)]}")
        # Check if find_cancel_rado_move (which requires delta_out <= 1) STILL succeeds on this sample!
        rc = find_cancel_rado_move(nX, nY, masks, F, T, T)
        print(f"    Does delta<=1 cancel_rado_move exist on this sample? {rc is not None}")


def test_falsify_gapB_harder():
    print("\n" + "=" * 72)
    print("2. TARGETED FALSIFICATION OF CANDIDATE B (HARDER / LARGER |X|=6..12)")
    print("=" * 72)
    from test_forest_fr_v2 import find_valid_swap_for_x

    def compute_layer_vector(nX, nY, masks, F, caps):
        deg = get_degs(nY, F)
        B0 = {y for y in range(nY) if deg[y] > caps[y]}
        if not B0:
            return 0, 0, []
        T = {y for y in range(nY) if deg[y] >= caps[y]}
        for x in range(nX):
            r = find_valid_swap_for_x(nY, masks, F, x, T, B0)
            if r is not None:
                nF = dict(F); nF[x] = r[0]
                return 1, len(T), [nF]
        rB = find_cancel_rado_move(nX, nY, masks, F, T, B0)
        if rB is not None:
            return 1, len(T), [rB[0]]
        T_init = set(T)
        layer1_Fs = []
        for x in range(nX):
            u, v = F[x]
            if u not in (T_init - B0) and v not in (T_init - B0):
                continue
            r = find_valid_swap_for_x(nY, masks, F, x, T_init, T_init - B0)
            if r is not None:
                nF = dict(F); nF[x] = r[0]
                layer1_Fs.append(nF)
        for z in (T_init - B0):
            rz = find_cancel_rado_move(nX, nY, masks, F, T_init, {z})
            if rz is not None:
                layer1_Fs.append(rz[0])
        d = 1
        while True:
            unblocked = set()
            for x in range(nX):
                r = find_valid_swap_for_x(nY, masks, F, x, T, T - B0)
                if r is not None:
                    unblocked.update(r[1])
            rem = (T - B0) - unblocked
            while rem:
                rr = find_cancel_rado_move(nX, nY, masks, F, T, rem)
                if rr is None:
                    break
                got = set(rr[1]) & rem
                if not got:
                    break
                unblocked.update(got)
                rem -= got
            if not unblocked:
                return 999, len(T), layer1_Fs
            T -= unblocked
            d += 1
            for x in range(nX):
                if find_valid_swap_for_x(nY, masks, F, x, T, B0) is not None:
                    return d, len(T), layer1_Fs
            if find_cancel_rado_move(nX, nY, masks, F, T, B0) is not None:
                return d, len(T), layer1_Fs

    def solve_strict(nX, nY, masks, y_star, F_init):
        caps = get_caps(nY, y_star)
        F = dict(F_init)
        max_d = 0
        while True:
            phi = phi_potential(nY, F, caps)
            if phi == 0:
                return F, "SUCCESS", max_d
            d, tsz, l1_Fs = compute_layer_vector(nX, nY, masks, F, caps)
            if d > max_d:
                max_d = d
            if d == 999:
                return F, "STUCK", max_d
            if d == 1:
                F = l1_Fs[0]
                continue
            cur_pot = (phi, d, tsz)
            best_F = None
            best_pot = cur_pot
            for cand_F in l1_Fs:
                c_phi = phi_potential(nY, cand_F, caps)
                if c_phi < phi:
                    best_F = cand_F
                    break
                if c_phi == phi:
                    cd, ctsz, _ = compute_layer_vector(nX, nY, masks, cand_F, caps)
                    if (c_phi, cd, ctsz) < best_pot:
                        best_pot = (c_phi, cd, ctsz)
                        best_F = cand_F
            if best_F is None:
                return F, f"LOCAL_MIN(pot={cur_pot})", max_d
            F = best_F

    t0 = time.time()
    rng = random.Random(777777)
    tot = ok = 0
    fails = {}
    max_d_seen = 0
    first_fail = None
    # Start directly from a PATH forest with y* in the middle + adversarially pruned (*)-graph!
    for nX, nY, trials in [(6, 7, 80), (7, 8, 80), (8, 9, 60), (9, 10, 40), (10, 11, 25), (11, 12, 15)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            F0 = {i: (i, i + 1) for i in range(nX)}
            y_star = nY // 2
            masks = [fullY] * nX
            edges = []
            for x in range(nX):
                u, v = F0[x]
                for y in range(nY):
                    if y == u or y == v:
                        continue
                    # Delete far-away edges first to maximize path rigidity & layer depth!
                    dist = min(abs(y - u), abs(y - v))
                    edges.append(((-dist, rng.random()), x, y))
            edges.sort()
            for _, x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast_large(nX, nY, masks):
                    masks[x] ^= (1 << y)
            tot += 1
            F1, st, md = solve_strict(nX, nY, masks, y_star, F0)
            if md > max_d_seen:
                max_d_seen = md
            if st == "SUCCESS":
                ok += 1
            else:
                fails[st] = fails.get(st, 0) + 1
                if first_fail is None:
                    first_fail = (st, nX, nY, y_star, masks, F1)
    print(f"  Adversarial rigid-path (*)-graphs: {ok}/{tot}, max_d_seen={max_d_seen}, fails={fails} ({time.time()-t0:.1f}s)")
    if first_fail is not None:
        st, nX, nY, y_star, masks, F1 = first_fail
        print(f"    FIRST FAIL: {st}, |X|={nX}, |Y|={nY}, y*={y_star}")
        print(f"    deg={get_degs(nY, F1)}, F={F1}")
        for x in range(nX):
            print(f"    N({x})={[y for y in range(nY) if masks[x] & (1 << y)]}")


if __name__ == "__main__":
    test_force_long_chains()
    test_falsify_gapB_harder()
