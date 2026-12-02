"""
Test Layered-BFS Rado-FR Degree Reduction on Forest Transversals!

Key fix over v3:
  Instead of arbitrary unblocking order (which caused 21/496 neutral oscillations),
  unblock T in BFS LAYERS by distance from U0 = {y : deg < caps}:
    - Layer 0: U0 = {y : deg_F(y) < caps[y]}
    - Layer d+1: vertices z in T that can be unblocked using ONLY raised vertices
      in Layers 0..d!
  When B0 is reached at layer L:
    - Pick a move hitting B0 at layer L, trace back to a layer-1 vertex z_1
      (whose raised vertices are ALL in Layer 0, i.e., deg < caps), and execute!
    - Also add a fallback: if a specific choice of layer-1 move cycles, try
      other layer-1 moves (or execute the chain in reverse order if acyclic).

Also tests a larger stress suite (Biplane, Paley, Planted-C4, Edge-Minimal |X|=6..12)
and checks whether STUCK ever occurs!
"""
import time
import random
from collections import deque
from diag_cycle_mechanism import check_star_fast_large
from adversarial_cycle_break import check_endpoint_lf_milp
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


def find_all_unblock_moves_layer(nX, nY, masks, F, T, target_set):
    """
    Find ALL vertices z in target_set that can be unblocked in ONE step (1-edge or Rado)
    using ONLY raised vertices outside T.
    Returns dict: z -> (new_F, raised_list).
    """
    res = {}
    # 1. Fast 1-edge swaps
    for x in range(nX):
        u, v = F[x]
        if u not in target_set and v not in target_set:
            continue
        r = find_valid_swap_for_x(nY, masks, F, x, T, target_set)
        if r is not None:
            new_e, dropped = r
            new_F = dict(F)
            new_F[x] = new_e
            raised = [w for w in new_e if w != u and w != v]
            for z in dropped:
                if z not in res:
                    res[z] = (new_F, raised)
    # 2. If any vertex in target_set still not unblocked, try Rado for remaining ones
    rem = target_set - set(res.keys())
    if rem:
        # Try Rado targeting remaining vertices one by one or as a set
        while rem:
            r = find_rado_unblock_move(nX, nY, masks, F, T, rem)
            if r is None:
                break
            new_F, dropped, raised = r
            got = False
            for z in dropped:
                if z in rem:
                    res[z] = (new_F, raised)
                    rem.remove(z)
                    got = True
            if not got:
                break
    return res


def layered_rado_fr_reduce_one_phi(nX, nY, masks, F, caps, max_inner=200):
    init_phi = phi_potential(nY, F, caps)
    if init_phi == 0:
        return F, "DONE", None

    visited_F = set()
    cur_F = dict(F)

    for _ in range(max_inner):
        sig = tuple(sorted((x, (min(u, v), max(u, v))) for x, (u, v) in cur_F.items()))
        visited_F.add(sig)

        deg = get_degs(nY, cur_F)
        B0 = {y for y in range(nY) if deg[y] > caps[y]}
        T = {y for y in range(nY) if deg[y] >= caps[y]}
        witness = {}   # z -> (new_F, raised)
        layer = {y: 0 for y in range(nY) if y not in T}

        hit_B0 = None
        cur_layer = 0
        while True:
            cur_layer += 1
            # First check if ANY vertex in B0 can be unblocked now!
            b_moves = find_all_unblock_moves_layer(nX, nY, masks, cur_F, T, B0)
            if b_moves:
                # Pick one
                z_b = next(iter(b_moves))
                hit_B0 = b_moves[z_b]
                break

            # Otherwise, find ALL vertices in T \ B0 unblockable in this layer!
            t_moves = find_all_unblock_moves_layer(nX, nY, masks, cur_F, T, T - B0)
            if not t_moves:
                return cur_F, "STUCK", T

            for z, mv in t_moves.items():
                T.remove(z)
                witness[z] = mv
                layer[z] = cur_layer

        # Walk down witness DAG from hit_B0 to a layer-1 move (whose raised all have deg < caps)
        # Prefer a move whose resulting F is not in visited_F!
        def collect_leaf_moves(mv, seen_z=None):
            if seen_z is None:
                seen_z = set()
            new_F, raised = mv
            sat = [w for w in raised if deg[w] >= caps[w]]
            if not sat:
                return [new_F]
            leaves = []
            for w in sat:
                if w not in seen_z and w in witness:
                    leaves.extend(collect_leaf_moves(witness[w], seen_z | {w}))
            return leaves

        leaf_Fs = collect_leaf_moves(hit_B0)
        chosen_F = None
        for cand_F in leaf_Fs:
            csig = tuple(sorted((x, (min(u, v), max(u, v))) for x, (u, v) in cand_F.items()))
            if csig not in visited_F:
                chosen_F = cand_F
                break
        if chosen_F is None:
            # Try ANY unvisited layer-1 witness!
            for z, (cand_F, raised) in witness.items():
                if layer.get(z) == 1:
                    csig = tuple(sorted((x, (min(u, v), max(u, v))) for x, (u, v) in cand_F.items()))
                    if csig not in visited_F:
                        chosen_F = cand_F
                        break
        if chosen_F is None:
            return cur_F, "CYCLE_IN_NEUTRAL", None

        assert is_forest_edges(nY, chosen_F), "Acyclicity broken!"
        new_phi = phi_potential(nY, chosen_F, caps)
        if new_phi < init_phi:
            return chosen_F, "PHI_DROP", None
        assert new_phi == init_phi
        cur_F = chosen_F

    return cur_F, "MAX_INNER", None


def solve_layered_rado_fr(nX, nY, masks, y_star, F_init=None):
    caps = get_caps(nY, y_star)
    F = dict(F_init) if F_init is not None else find_forest_transversal(nX, nY, masks)
    if F is None:
        return None, "NO_FT", None
    while phi_potential(nY, F, caps) > 0:
        F, st, T_block = layered_rado_fr_reduce_one_phi(nX, nY, masks, F, caps)
        if st != "PHI_DROP":
            return F, st, T_block
    return F, "SUCCESS", None


def main():
    t0 = time.time()
    rng = random.Random(314159)

    print("=" * 72)
    print("1. NAMED HARD GRAPHS: Biplane(7,4,2)-a0 & Paley(11,5,2)-a0")
    print("=" * 72)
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
                F1, st, Tb = solve_layered_rado_fr(nX, nY, masks, y_star, F_init=F0)
                if st == "SUCCESS":
                    ok += 1
                else:
                    fails[st] = fails.get(st, 0) + 1
        print(f"  {name:20s}: {ok}/{tot}  fails={fails}")

    print("\n" + "=" * 72)
    print("2. PLANTED-C4 TRAP GRAPHS (|X| = 6..9)")
    print("=" * 72)
    ok = tot = 0
    fails = {}
    for nX, nY, trials in [(6, 7, 25), (7, 8, 20), (8, 9, 15), (9, 10, 10)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            masks = [fullY] * nX
            edges = [(x, y) for x in range(nX) for y in range(nY)]
            def prio(e):
                x, y = e
                if x in (0, 1) and y in (0, 1):
                    return (2, rng.random())
                if x in (0, 1):
                    return (0, rng.random())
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
                    F1, st, Tb = solve_layered_rado_fr(nX, nY, masks, y_star, F_init=F0)
                    if st == "SUCCESS":
                        ok += 1
                    else:
                        fails[st] = fails.get(st, 0) + 1
    print(f"  Planted-C4: {ok}/{tot}  fails={fails} ({time.time()-t0:.1f}s)")

    print("\n" + "=" * 72)
    print("3. EDGE-MINIMAL (*)-GRAPHS FOR |X| = 6..12")
    print("=" * 72)
    rng2 = random.Random(20261202)
    em_ok = em_tot = 0
    em_fails = {}
    for nX, nY, trials in [(6, 7, 25), (7, 8, 20), (8, 9, 15), (9, 10, 10), (10, 11, 8), (11, 12, 5), (12, 13, 4), (8, 10, 10), (10, 12, 6)]:
        fullY = (1 << nY) - 1
        c_ok = c_tot = 0
        c_fails = {}
        for tr in range(trials):
            masks = [fullY] * nX
            edges = [(x, y) for x in range(nX) for y in range(nY)]
            rng2.shuffle(edges)
            for x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast_large(nX, nY, masks):
                    masks[x] ^= (1 << y)
            for y_star in [0, 1]:
                c_tot += 1
                em_tot += 1
                F0 = find_forest_transversal(nX, nY, masks, adversarial_hub=y_star)
                F1, st, Tb = solve_layered_rado_fr(nX, nY, masks, y_star, F_init=F0)
                if st == "SUCCESS":
                    c_ok += 1
                    em_ok += 1
                else:
                    c_fails[st] = c_fails.get(st, 0) + 1
                    em_fails[st] = em_fails.get(st, 0) + 1
        print(f"  (|X|={nX:2d}, |Y|={nY:2d}): {c_ok:2d}/{c_tot:2d}  fails={c_fails}")

    print(f"\n  TOTAL Edge-Minimal: {em_ok}/{em_tot}  fails={em_fails}")
    print(f"\nDone in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
