r"""
Fast (<5s) verification of our 3 new general forbidden-configuration theorems for R2.H1 (and R2.H2):
  1. Theorem D+ (Almost-dominated degree-2 vertex neighbors, general + bipartite):
       deg(v)=2, N(v)={a,b}, N(a)\{v} <= N(b)\{v}, |(N(b)\{v,a\})\N(a)| <= 1, G1 = G - {v, a}:
       f(G) >= f(G1) + 1, b(G) <= b(G1) + 2, p(G) <= p(G1), slack(G) >= slack(G1).
  2. Theorem F (Hamiltonian tight-Hall module contraction in bipartite graphs):
       S <= B, T = N(S) <= A, |S| = |T| = t >= 2, G[S u T] has a Hamiltonian cycle,
       G'' = (G - S) / T:
       f(G) >= f(G'') + t, p(G) <= p(G'') + 1, slack(G) >= slack(G'').
  3. Theorem A (False-twin bound |S| <= |T| under condition (A) forall v, f(G-v)=f(G)):
       Whenever |S| > |T| with all u in S having N(u) = T, every max induced forest contains all of S,
       so f(G - u) < f(G) for all u in S!
r"""

import time
import random
import networkx as nx
from exp_wowii40 import evaluate_graph, largest_induced_forest_sat


def verify_theorem_D_plus(trials=100):
    print("=== Verifying Theorem D+ (Almost-dominated neighbors of deg-2 vertex) ===")
    rng = random.Random(1001)
    tested_bip = 0
    tested_gen = 0
    for trial in range(trials):
        bip = trial < trials // 2
        if bip:
            a_sz = rng.randint(3, 5)
            b_sz = rng.randint(3, 5)
            G1 = nx.Graph()
            G1.add_nodes_from(range(a_sz + b_sz))
            for u in range(a_sz):
                for v in range(a_sz, a_sz + b_sz):
                    if rng.random() < 0.55:
                        G1.add_edge(u, v)
        else:
            n1 = rng.randint(6, 10)
            G1 = nx.gnp_random_graph(n1, rng.uniform(0.3, 0.7), seed=trial)
        if not nx.is_connected(G1):
            continue
        # Pick vertex b in G1 with deg >= 1
        b = rng.choice(list(G1.nodes()))
        b_nbrs = list(G1.neighbors(b))
        if not b_nbrs:
            continue
        # Create G by adding a and v:
        # N(a)\{v} = b_nbrs minus at most 1 vertex! (So |(N(b)\{v,a\})\N(a)| <= 1!)
        G = G1.copy()
        G.add_nodes_from(["a_new", "v_new"])
        G.add_edge("v_new", b)
        G.add_edge("v_new", "a_new")
        drop = rng.choice([None] + b_nbrs)
        for nb in b_nbrs:
            if nb != drop:
                G.add_edge("a_new", nb)
        if not bip and rng.random() < 0.3:
            # Even allow edge a_new ~ b in non-bipartite case!
            G.add_edge("a_new", b)
        r1 = evaluate_graph(G1)
        rg = evaluate_graph(G)
        assert rg["f"] >= r1["f"] + 1, f"f fail: {rg} vs {r1}"
        assert rg["b"] <= r1["b"] + 2, f"b fail: {rg} vs {r1}"
        assert rg["p"] <= r1["p"], f"p fail: {rg} vs {r1}"
        assert rg["slack"] >= r1["slack"], f"slack fail: {rg} vs {r1}"
        if bip:
            tested_bip += 1
        else:
            tested_gen += 1
    print(f"  Theorem D+: PASSED {tested_bip} bipartite + {tested_gen} general = {tested_bip+tested_gen} trials!")


def verify_theorem_F(trials=100):
    print("\n=== Verifying Theorem F (Hamiltonian tight-Hall module contraction) ===")
    rng = random.Random(2002)
    tested = 0
    for trial in range(trials):
        t = rng.choice([2, 3, 4, 5])
        a_sz = rng.randint(2, 4)
        b_sz = rng.randint(2, 4)
        if a_sz + b_sz + 2 * t - 1 > 15:
            continue
        Gpp = nx.Graph()
        Gpp.add_nodes_from(range(a_sz + b_sz))
        for u in range(a_sz):
            for v in range(a_sz, a_sz + b_sz):
                if rng.random() < 0.55:
                    Gpp.add_edge(u, v)
        if not nx.is_connected(Gpp):
            continue
        w = 0  # side A
        w_nbrs = list(Gpp.neighbors(w))
        if not w_nbrs:
            continue
        # Expand w into T = [T0..T_{t-1}], add S = [S0..S_{t-1}], put Hamiltonian cycle T0-S0-T1-S1-...-T_{t-1}-S_{t-1}-T0
        # PLUS random extra chords inside S x T!
        G = nx.Graph()
        for u in range(1, a_sz + b_sz):
            G.add_node(u)
        T = [f"T{i}" for i in range(t)]
        S = [f"S{i}" for i in range(t)]
        G.add_nodes_from(T + S)
        for u, v in Gpp.edges():
            if u != w and v != w:
                G.add_edge(u, v)
        for nb in w_nbrs:
            for tv in rng.sample(T, rng.randint(1, t)):
                G.add_edge(tv, nb)
        # Hamiltonian cycle on S u T
        for i in range(t):
            G.add_edge(T[i], S[i])
            G.add_edge(S[i], T[(i + 1) % t])
        # Random extra edges inside S x T (covers pure C_{2t}, crowns, K_{t,t}, random Hamiltonian!)
        extra_p = rng.choice([0.0, 0.3, 0.7, 1.0])
        for tv in T:
            for sv in S:
                if rng.random() < extra_p:
                    G.add_edge(tv, sv)
        assert nx.is_connected(G) and nx.is_bipartite(G)
        rpp = evaluate_graph(Gpp)
        rg = evaluate_graph(G)
        assert rg["f"] >= rpp["f"] + t, f"f fail (t={t}): {rg} vs {rpp}"
        assert rg["p"] <= rpp["p"] + 1, f"p fail (t={t}): {rg} vs {rpp}"
        assert rg["slack"] >= rpp["slack"], f"slack fail (t={t}): {rg} vs {rpp}"
        tested += 1
    print(f"  Theorem F: PASSED {tested}/{tested} trials across t=2,3,4,5 (C_{{2t}}, crowns, K_{{t,t}}, random)!")


def verify_theorem_A(trials=60):
    print("\n=== Verifying Theorem A (False-twin |S| > |T| forces f(G-u) < f(G)) ===")
    rng = random.Random(3003)
    tested = 0
    for trial in range(trials):
        t = rng.choice([1, 2, 3])
        s = t + rng.choice([1, 2])
        n_base = rng.randint(t + 2, 8)
        G = nx.gnp_random_graph(n_base, 0.5, seed=trial)
        T = list(range(t))
        S = [f"S{i}" for i in range(s)]
        for sv in S:
            for tv in T:
                G.add_edge(sv, tv)
        fg, _ = largest_induced_forest_sat(G)
        G_no_u = G.copy()
        G_no_u.remove_node(S[0])
        fu, _ = largest_induced_forest_sat(G_no_u)
        assert fu < fg, f"Theorem A failed! fg={fg}, fu={fu}"
        tested += 1
    print(f"  Theorem A: PASSED {tested}/{tested} trials (every u in S strictly drops f(G))!")


if __name__ == "__main__":
    t0 = time.time()
    verify_theorem_D_plus()
    verify_theorem_F()
    verify_theorem_A()
    print(f"\nTotal time: {time.time() - t0:.2f}s")
