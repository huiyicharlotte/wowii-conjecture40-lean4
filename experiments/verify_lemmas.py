"""
Verify candidate structural lemmas for WOWII Conjecture 40:
  Lemma 1 (Adjacent degree-2 vertices with non-adjacent neighbors):
    If u~v, deg(u)=deg(v)=2, N(u)={a,v}, N(v)={u,b}, a!=b, a!~b,
    let G' = (G - {u,v}) + ab.
    Check: f(G) >= f(G') + 2, b(G) <= b(G') + 2, p(G) <= p(G') + 1,
    and hence slack(G) >= slack(G') + 1!
  Lemma 2 (True twins in H2):
    If u~v and N[u] = N[v], check relationship between (p, b, f) of G and G - v.
"""

import random
import networkx as nx
from exp_wowii40 import evaluate_graph


def test_adj_deg2_lemma(trials=100):
    rng = random.Random(2026)
    tested = 0
    for t in range(trials):
        n = rng.randint(5, 11)
        prob = rng.uniform(0.25, 0.7)
        G_prime = nx.gnp_random_graph(n, prob, seed=t)
        if not nx.is_connected(G_prime) or G_prime.number_of_edges() == 0:
            continue
        # Pick an edge (a, b) of G_prime, subdivide it twice to form G!
        a, b = rng.choice(list(G_prime.edges()))
        G = G_prime.copy()
        G.remove_edge(a, b)
        u, v = n, n + 1
        G.add_edge(a, u)
        G.add_edge(u, v)
        G.add_edge(v, b)

        r_p = evaluate_graph(G_prime)
        r_g = evaluate_graph(G)
        assert r_g["f"] >= r_p["f"] + 2, f"f failed: {r_g} vs {r_p}"
        assert r_g["b"] <= r_p["b"] + 2, f"b failed: {r_g} vs {r_p}"
        assert r_g["p"] <= r_p["p"] + 1, f"p failed: {r_g} vs {r_p}"
        assert r_g["slack"] >= r_p["slack"] + 1, f"slack failed: {r_g} vs {r_p}"
        tested += 1
    print(f"Lemma 1 (Adj deg-2 with a!~b): PASSED {tested}/{tested} trials! (f>=f'+2, b<=b'+2, p<=p'+1, slack>=slack'+1)")


def test_true_twins(trials=100):
    rng = random.Random(2027)
    tested = 0
    p_fail = 0
    slack_drop = 0
    for t in range(trials):
        n = rng.randint(5, 11)
        prob = rng.uniform(0.25, 0.7)
        Gp = nx.gnp_random_graph(n, prob, seed=1000 + t)
        if not nx.is_connected(Gp):
            continue
        u = rng.randrange(n)
        v = n
        G = Gp.copy()
        G.add_node(v)
        G.add_edge(u, v)
        for w in list(Gp.neighbors(u)):
            G.add_edge(v, w)
        r_p = evaluate_graph(Gp)
        r_g = evaluate_graph(G)
        if r_g["p"] > r_p["p"]:
            p_fail += 1
        if r_g["slack"] < r_p["slack"]:
            slack_drop += 1
            print(f"  True twin slack drop: G'={r_p} -> G={r_g}")
        tested += 1
    print(f"Lemma 2 (True twins): tested={tested}, p(G)>p(G')={p_fail}, slack(G)<slack(G')={slack_drop}")


if __name__ == "__main__":
    test_adj_deg2_lemma(100)
    test_true_twins(100)
