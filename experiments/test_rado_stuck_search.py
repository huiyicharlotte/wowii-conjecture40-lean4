"""
Adversarial search for ANY (*)-graph H, Forest Transversal F, and blocking set T
(deg_F(y) >= c(y) for y in T, exists b in T with deg_F(b) > c(b))
where BOTH 1-edge swaps AND multi-edge Rado unblocking moves fail!

Also inspects the 1 CYCLE_IN_NEUTRAL case from v4.
"""
import time
import random
from diag_cycle_mechanism import check_star_fast_large
from test_forest_fr import (
    find_forest_transversal,
    get_caps,
    get_degs,
    phi_potential,
)
from test_forest_fr_v2 import find_valid_swap_for_x
from test_forest_fr_v3 import find_rado_unblock_move


def is_truly_blocked(nX, nY, masks, F, T):
    """Return True iff NO 1-edge swap and NO Rado move can decrease deg(z) for any z in T."""
    for x in range(nX):
        if find_valid_swap_for_x(nY, masks, F, x, T, T) is not None:
            return False
    if find_rado_unblock_move(nX, nY, masks, F, T, T) is not None:
        return False
    return True


def main():
    t0 = time.time()
    rng = random.Random(20261202)
    tested_FT = 0
    blocked_found = 0

    # Strategy: Start from a random forest F on Y with |X| edges and Phi(F) > 0,
    # pick T = {y : deg_F(y) >= c(y)} (or subsets T containing B0),
    # then generate an edge-minimal (*)-graph H that CONTAINS F and tries to keep
    # as many x as possible inside T or inside single components of F - e_x!
    for nX, nY, trials in [(4, 5, 100), (5, 6, 150), (6, 7, 200), (7, 8, 150), (8, 9, 100), (9, 10, 60)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            # 1. Build a random forest F of size nX on nY vertices
            # (with nY = nX + 1, it's a spanning tree!)
            parent = list(range(nY))
            def find(a):
                while parent[a] != a:
                    parent[a] = parent[parent[a]]
                    a = parent[a]
                return a
            all_pairs = [(u, v) for u in range(nY) for v in range(u + 1, nY)]
            rng.shuffle(all_pairs)
            F = {}
            idx = 0
            for (u, v) in all_pairs:
                ru, rv = find(u), find(v)
                if ru != rv:
                    parent[ru] = rv
                    F[idx] = (u, v)
                    idx += 1
                    if idx == nX:
                        break
            deg = get_degs(nY, F)
            y_star = rng.randrange(nY)
            caps = get_caps(nY, y_star)
            if phi_potential(nY, F, caps) == 0:
                # Pick y_star with deg >= 2 so Phi > 0!
                cands = [y for y in range(nY) if deg[y] >= 2]
                if not cands:
                    continue
                y_star = rng.choice(cands)
                caps = get_caps(nY, y_star)

            T = {y for y in range(nY) if deg[y] >= caps[y]}
            B0 = {y for y in range(nY) if deg[y] > caps[y]}

            # 2. Adversarially prune K_{nX, nY} to an edge-minimal (*)-graph H
            # containing F, deleting Y \ T edges FIRST so as many x as possible are dead-ends!
            masks = [fullY] * nX
            edges = []
            for x in range(nX):
                u, v = F[x]
                for y in range(nY):
                    if y == u or y == v:
                        continue  # protect F!
                    # Delete Y \ T edges FIRST (prio 0), then T edges (prio 1)
                    prio = (0 if y not in T else 1, rng.random())
                    edges.append((prio, x, y))
            edges.sort()
            for _, x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast_large(nX, nY, masks):
                    masks[x] ^= (1 << y)

            tested_FT += 1
            if is_truly_blocked(nX, nY, masks, F, T):
                blocked_found += 1
                print(f"!!! FOUND BLOCKED (H, F, T) !!! |X|={nX}, |Y|={nY}, y*={y_star}")
                print(f"  T = {sorted(T)}, B0 = {sorted(B0)}, deg = {deg}")
                print(f"  F = {F}")
                for x in range(nX):
                    print(f"  N_H({x}) = {[y for y in range(nY) if masks[x] & (1 << y)]}")
                if blocked_found >= 3:
                    return

            # Also shrink T randomly (keeping B0) and test!
            sub_T = set(T)
            rem_T = list(T - B0)
            rng.shuffle(rem_T)
            for z in rem_T[:2]:
                sub_T.remove(z)
                tested_FT += 1
                if is_truly_blocked(nX, nY, masks, F, sub_T):
                    blocked_found += 1
                    print(f"!!! FOUND BLOCKED (H, F, sub_T) !!! |X|={nX}, |Y|={nY}, y*={y_star}")
                    print(f"  sub_T = {sorted(sub_T)}, B0 = {sorted(B0)}, deg = {deg}")
                    print(f"  F = {F}")
                    for x in range(nX):
                        print(f"  N_H({x}) = {[y for y in range(nY) if masks[x] & (1 << y)]}")
                    if blocked_found >= 3:
                        return

        print(f"  (|X|={nX}, |Y|={nY}): tested={tested_FT}, blocked={blocked_found} ({time.time()-t0:.1f}s)")

    print(f"\nSUMMARY: tested {tested_FT} adversarial (H, F, T) tuples -> {blocked_found} blocked ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
