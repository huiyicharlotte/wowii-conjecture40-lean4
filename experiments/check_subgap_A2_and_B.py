r"""
Surgical check on the exact two remaining questions before deciding Lean strategy:
1. Sub-gap A2: When T = S0 = {y : deg_F(y) >= c(y)} (so every w in Y \ T has deg_F(w) <= 1),
   forcing L >= 2, 3 chains on non-path trees (so E_in is non-empty AND T = S0!),
   can a SHORTEST pure-outside Rado chain EVER have delta_out(w) >= 2?
2. Sub-gap B: When d(F) = 2 (using cancel_rado_move), check whether EVERY layer-1 move
   M1 can suffer Collision 1 (shared leaf in U0) or Collision 2 (shared edge in F)
   with M2, and whether a direct adversarial search finds ANY local minimum of
   (Phi(F), dist(U0, B0), |T_before_B0|)!
"""
import time
import random
from diag_cycle_mechanism import check_star_fast_large
from test_forest_fr import get_caps, get_degs, phi_potential, components_without_edge
from diag_gap_AB import find_shortest_rado_move


def test_subgap_A2_S0():
    print("=" * 72)
    print("1. SUB-GAP A2: WHEN T = S0 (ALL w IN Y\\T HAVE deg_F(w) <= 1),")
    print("   CAN A SHORTEST PURE-OUTSIDE RADO CHAIN EVER HAVE delta_out >= 2?")
    print("=" * 72)
    t0 = time.time()
    rng = random.Random(2026120255)
    len_dist = {}
    gt1 = 0
    over = 0
    none_cnt = 0
    sample = None

    # To have BOTH T = S0 AND E_in != empty (so L >= 2, 3 is possible!):
    # We MUST have isolated edges (u, v) in F where deg(u) = deg(v) = 1 (so |Y| >= |X| + 2)!
    # Wait: if F is a spanning tree (|Y| = |X| + 1), EVERY edge in E_in has both endpoints
    # of deg <= 1, which ONLY happens if the edge is an isolated K2 component!
    # WHOA!! WAIT A SECOND!!
    # IF T = S0 = {y : deg_F(y) >= c(y)}, EVERY w in Y \ T has deg_F(w) <= 1!!
    # So EVERY edge in F[Y \ T] MUST BE AN ISOLATED K2 COMPONENT (two vertices of deg 1)!!
    for nX, nY, trials in [(5, 7, 300), (6, 8, 300), (7, 9, 300), (8, 10, 200), (6, 9, 200)]:
        fullY = (1 << nY) - 1
        for tr in range(trials):
            # Build a forest F with 2 or 3 isolated K2 components (in E_in!) + a tree component with overload!
            F = {}
            # Put 2 isolated K2 edges: (nY-2, nY-1) and (nY-4, nY-3) -> all deg 1, in Y \ S0!
            n_tree_v = nY - 4
            # Tree on 0..n_tree_v-1 has n_tree_v - 1 edges, total edges needed = nX
            # If n_tree_v - 1 + 2 = nY - 3, that matches nX = nY - 2? Wait:
            # Forest on nY vertices with k components has nY - k edges.
            # With 1 main tree + 2 isolated K2s -> 3 components -> nX = nY - 3 edges!
            # Wait if nY = nX + 2 -> 2 components (1 main tree + 1 isolated K2)!
            k_iso = nY - nX - 1  # number of extra components besides main tree
            # Make each extra component an isolated K2 if enough vertices
            if 2 * k_iso + 3 > nY:
                continue
            idx = 0
            for c in range(k_iso):
                F[idx] = (nY - 1 - 2 * c, nY - 2 - 2 * c)
                idx += 1
            m_v = nY - 2 * k_iso
            # Random tree on 0..m_v-1 with vertex 0 having deg >= 3
            parent = list(range(m_v))
            def find(a):
                while parent[a] != a:
                    parent[a] = parent[parent[a]]
                    a = parent[a]
                return a
            if m_v >= 4:
                F[idx] = (0, 1); idx += 1; parent[1] = 0
                F[idx] = (0, 2); idx += 1; parent[2] = 0
                F[idx] = (0, 3); idx += 1; parent[3] = 0
            pairs = [(u, v) for u in range(m_v) for v in range(u + 1, m_v)]
            rng.shuffle(pairs)
            for (u, v) in pairs:
                if idx == nX: break
                ru, rv = find(u), find(v)
                if ru != rv:
                    parent[ru] = rv
                    F[idx] = (u, v)
                    idx += 1
            assert idx == nX
            deg = get_degs(nY, F)
            y_star = 0 if rng.random() < 0.5 else 1
            caps = get_caps(nY, y_star)
            if phi_potential(nY, F, caps) == 0:
                continue
            T = {y for y in range(nY) if deg[y] >= caps[y]}
            E_T = {x for x in range(nX) if F[x][0] in T or F[x][1] in T}
            E_TT = {x for x in range(nX) if F[x][0] in T and F[x][1] in T}

            # Prune to force L >= 2 chains (delete cross-comp Y\T edges from E_T first, and Y\T edges from E_TT first!)
            masks = [fullY] * nX
            edges = []
            for x in range(nX):
                u, v = F[x]
                comp_x = components_without_edge(nY, F, x)
                for y in range(nY):
                    if y == u or y == v: continue
                    if x in E_TT and y not in T:
                        p = 0
                    elif x in E_T and y not in T:
                        other_c = (u not in T and comp_x[y] != comp_x[u]) or (v not in T and comp_x[y] != comp_x[v])
                        p = 1 if other_c else 2
                    else:
                        p = 3
                    edges.append(((p, rng.random()), x, y))
            edges.sort()
            for _, x, y in edges:
                masks[x] ^= (1 << y)
                if not check_star_fast_large(nX, nY, masks):
                    masks[x] ^= (1 << y)

            r = find_shortest_rado_move(nX, nY, masks, F, T, allow_pivot=True)
            if r is None:
                none_cnt += 1
            else:
                L, nF, md = r
                len_dist[L] = len_dist.get(L, 0) + 1
                if md >= 2:
                    gt1 += 1
                    degN = get_degs(nY, nF)
                    if any(degN[w] > caps[w] for w in range(nY) if w not in T):
                        over += 1
                    if sample is None:
                        sample = (nX, nY, y_star, T, F, nF, masks, L, md)

    print(f"  Done in {time.time()-t0:.1f}s: len_dist={dict(sorted(len_dist.items()))}, none={none_cnt}, delta>=2={gt1}, overcap={over}")
    if sample is not None:
        nX, nY, y_star, T, F, nF, masks, L, md = sample
        print(f"  SAMPLE delta>=2 at T=S0 (L={L}, md={md}): |X|={nX}, |Y|={nY}, y*={y_star}, T={sorted(T)}")
        print(f"    degF={get_degs(nY, F)}, degN={get_degs(nY, nF)}, caps={get_caps(nY, y_star)}")
        print(f"    F ={F}")
        print(f"    nF={nF}")
        for x in range(nX):
            print(f"    N({x})={[y for y in range(nY) if masks[x] & (1 << y)]}")


if __name__ == "__main__":
    test_subgap_A2_S0()
