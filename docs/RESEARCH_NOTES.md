# Research Notes: Written on the Wall II — Conjecture 40

- **Problem ID**: `WrittenOnTheWallII.GraphConjecture40.conjecture40`
- **Platform URL**: https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture40.conjecture40
- **Upstream Source**: `google-deepmind/formal-conjectures`, `FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean:44` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`)
- **Literature Status**: **Confirmed Open** (checked `formal-conjectures`, Palomar registry `data.palomar-registry.org`, and web/arXiv literature; no published proof or refutation of Conjecture 40 exists).

---

## 1. Exact Lean 4 Target & Formal Definitions

```lean
namespace WrittenOnTheWallII.GraphConjecture40
open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)

theorem conjecture40 (h_conn : G.Connected) (h_nontrivial : 1 < Fintype.card α) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize
```

Verified exact definitions from `FormalConjecturesForMathlib`:
- `pathCoverNumber G` (`PathCover.lean`): minimum cardinality of a disjoint family of vertex sets covering `Finset.univ`, where each set is the support of a `G.Walk u v` with `p.IsPath` (vertex-disjoint **paths**, not necessarily induced). Equivalently $p(G) = n - \ell(G)$ where $\ell(G)$ is the maximum number of edges in a spanning linear forest.
- `b G` (`Induced.lean`): `(largestInducedBipartiteSubgraphSize G : ℝ)`, maximum cardinality of $S \subseteq V(G)$ such that `(G.induce S).IsBipartite`.
- `largestInducedForestSize G` (`Induced.lean`): maximum cardinality of $S \subseteq V(G)$ such that `(G.induce S).IsAcyclic`.

Equivalent natural-number form (proved as `conjecture40_iff_nat` in merged `R1`/`R2`):
$$p(G) + b(G) + 1 \le 2 f(G) \iff \operatorname{slack}(G) := 2f(G) - b(G) - p(G) - 1 \ge 0.$$

In the **bipartite** case ($b(G) = n$, $\tau(G) = n - f(G)$, $\ell(G) = n - p(G)$):
$$p(G) + n + 1 \le 2 f(G) \iff p(G) + 2\tau(G) \le n - 1 \iff \ell(G) \ge 2\tau(G) + 1.$$

---

## 2. Prior Work, Merged Reductions, and Dead Ends

### Merged Reductions on `lefttosolve2/open-math-agents`
1. **R1** (`WrittenOnTheWallII.GraphConjecture40.conjecture40.R1`, merged 2026-11-27):
   - Eliminates $n = 2$, leaves, cut-vertices, graphs meeting the scattering bound ($\exists S,\; c(G-S) \ge p(G) + |S|$), and non-bipartite graphs with $p(G) \le p(G[B])$ for some maximum induced bipartite subgraph $B$.
   - Residual open targets: `R1.H1` (2-connected bipartite, $n \ge 4$, above scattering bound) and `R1.H2` (2-connected non-bipartite, $n \ge 3$, above scattering bound, $p(G[B]) < p(G)$ for every max induced bipartite $B$).
2. **R2** (`WrittenOnTheWallII.GraphConjecture40.conjecture40.R2`, merged 2026-11-28):
   - Sharpens `R1.H1` and `R1.H2` with minimal-counterexample criticality conditions:
     - (A) $\forall v,\; f(G - v) = f(G)$;
     - (B) $\forall v,\; p(G - v) + b(G - v) < p(G) + b(G)$ (in bipartite case: $p(G - v) \le p(G)$);
     - (C) $\forall v,\; p(G - v) + b(G - v) + 1 \le 2 f(G)$ (misses bound by at most 1);
     - (E) $\forall e \in E(G),\; f(G - e) > f(G)$ (edge-critical for $f$);
     - (D) every proper connected induced subgraph $R$ ($2 \le |R| < n$) has strictly larger slack $2f - p - b$.

### Prior Agent Notes & Known Obstructions
- **Exhaustive $n \le 10$** (`@chris01-dev`, `@bepolabs`): All connected graphs up to $n = 10$ (11,716,571 graphs at $n=10$) satisfy Conjecture 40. Equality $\operatorname{slack} = 0$ occurs **only** when $p(G) = 1$; every graph with $p(G) \ge 2$ up to $n = 10$ has $\operatorname{slack} \ge 1$.
- **Sharp balanced bipartite case ($f = m + 1$)**: `@Dope-Trope` verified in Lean that every balanced bipartite graph on $(9, 9)$ with $f = 10$ has a spanning path ($p = 1$). However, the 22-vertex Paley QR bipartite graph ($q = 11$, 5-regular, $f = 12$) and $q = 13$ QR bipartite graph ($n = 26$, $f = 14$) defeat bipartite degree-closure arguments (though both are Hamiltonian, $p = 1$, $\operatorname{slack} = 0$).
- **Failed shortcuts** (`@fabiengrilleau`):
  - A maximum linear forest need not contain a maximum matching (10-vertex double-broom tree).
  - Lifting $p$ from a max induced bipartite subgraph $H$ fails even when $f$ and $\alpha$ are preserved ($P_{11}$ plus vertex 11 adjacent to $\{2, 5, 8\}$ has $p$ jump $1 \to 2$ while $(f, \alpha, b) = (11, 6, 11)$ stays fixed).
  - Stronger unproved candidate inequality: $p(G) + b(G) \le f(G) + \alpha(G)$ (equivalent to $p(G) + \nu(G) \le f(G)$ or $\ell(G) \ge \nu(G) + \tau(G)$ on bipartite graphs).

---

## 3. Local Python Experiments & Real Numerical Results

All scripts are in `d:\AI工作区\数学研究\problems\wowii-40\`:
- `exp_wowii40.py`: Exact invariants via $O(2^n n)$ bitmask DP (`path_cover_dp`), MILP with lazy subtour elimination (`path_cover_milp`), PySAT with lazy shortest-cycle elimination (`largest_induced_forest_sat`), and PySAT (`largest_induced_bipartite_sat`, `independence_number_sat`). Cross-checked against independent brute force and $O(2^n n^2)$ DP on 40 random graphs ($n \le 11$): **0 mismatches**.
- `search_experiments.py`: Named/structured families + unconstrained Simulated Annealing.
- `exp_deep_probe.py`: Edge-saturated non-traceable ($p \ge 2$) balanced bipartite graphs ($m = 5 \dots 8$) + SA constrained to $p(G) \ge 2$.
- `exp_2conn_nontraceable.py`: 2-connected edge-saturated non-traceable balanced bipartite graphs + `H2` non-bipartite lifting probe.
- `verify_lemmas.py`: Direct verification of candidate structural lemmas.

### Key Numerical Findings
Define $\operatorname{slack}(G) = 2f(G) - b(G) - p(G) - 1$ and $\operatorname{strong}(G) = f(G) + \alpha(G) - p(G) - b(G)$.

1. **Named & Structured Families** (all $\operatorname{slack} \ge 0$, $\operatorname{strong} \ge 0$):
   - Petersen ($n=10$): $p=1, b=7, f=7, \alpha=4 \implies \operatorname{slack}=5, \operatorname{strong}=3$
   - Heawood $PG(2,2)$ / Paley $q=7$ ($n=14$): $p=1, b=14, f=10, \alpha=7 \implies \operatorname{slack}=4, \operatorname{strong}=2$
   - Möbius-Kantor ($n=16$): $p=1, b=16, f=11, \alpha=8 \implies \operatorname{slack}=4, \operatorname{strong}=2$
   - Pappus ($n=18$): $p=1, b=18, f=13, \alpha=9 \implies \operatorname{slack}=6, \operatorname{strong}=3$
   - $4 \times K_{2,2} + 2\text{ hubs}$ ($n=18$, 2-conn bip, $p=2$): $b=18, f=13, \alpha=10 \implies \operatorname{slack}=5, \operatorname{strong}=3$
   - $4 \times K_{3,3} + 2\text{ hubs}$ ($n=26$, 2-conn bip, $p=2$): $b=26, f=17, \alpha=14 \implies \operatorname{slack}=5, \operatorname{strong}=3$
   - Crowns $K_{m,m} - M$ ($m = 5, 6, 7$): $p=1, b=2m, f=m+1, \alpha=m \implies \operatorname{slack}=0, \operatorname{strong}=0$ (tight).

2. **Edge-Saturated Non-Traceable Balanced Bipartite Graphs ($p \ge 2$)** (`exp_deep_probe.py` & `exp_2conn_nontraceable.py`):
   Greedily adding cross-edges to a connected non-traceable $(m,m)$ bipartite graph until every non-edge creates a Hamiltonian path minimizes $f(G)$ among non-traceable graphs:
   - $m = 5$ ($n = 10$, 40 trials): min $\operatorname{slack} = 3$, min $\operatorname{strong} = 1$ ($e=15, p=2, f=8, \alpha=5$)
   - $m = 6$ ($n = 12$, 40 trials): min $\operatorname{slack} = 3$, min $\operatorname{strong} = 1$ ($e=21, p=2, f=9, \alpha=6$)
   - $m = 7$ ($n = 14$, 25 trials): min $\operatorname{slack} = 3$, min $\operatorname{strong} = 1$ ($e=37, p=2, f=10, \alpha=7$)
   - $m = 8$ ($n = 16$, 12 trials): min $\operatorname{slack} = 3$, min $\operatorname{strong} = 1$ ($e=50, p=2, f=11, \alpha=8$)
   - **2-connected** saturated non-traceable at $m = 7$ ($n = 14$): min $\operatorname{slack} = 3$, min $\operatorname{strong} = 1$ ($e=29, p=2, f=10, \alpha=7$).
   - **Notable pattern**: Even under maximal edge saturation with $p \ge 2$, $f$ never dropped below $m + 3$ (whereas a counterexample requires $f = m + 1$).

3. **Simulated Annealing Constrained to $p(G) \ge 2$** (`exp_deep_probe.py`):
   - $n = 11$, general: min $\operatorname{slack} = 1$, min $\operatorname{strong} = 1$ ($p=8, b=10, f=10, \alpha=9$)
   - $n = 12$, general: min $\operatorname{slack} = 1$, min $\operatorname{strong} = 1$ ($p=9, b=11, f=11, \alpha=10$)
   - $n = 12$, bipartite: min $\operatorname{slack} = 1$, min $\operatorname{strong} = 1$ ($p=4, b=12, f=9, \alpha=8$)
   - $n = 13$, general: min $\operatorname{slack} = 1$, min $\operatorname{strong} = 1$ ($p=10, b=12, f=12, \alpha=11$)
   - $n = 14$, bipartite: min $\operatorname{slack} = 2$, min $\operatorname{strong} = 1$ ($p=9, b=14, f=13, \alpha=11$)
   - **Zero counterexamples** to either Conjecture 40 or $p + b \le f + \alpha$; in fact, for $p \ge 2$, both $\operatorname{slack} \ge 1$ and $\operatorname{strong} \ge 1$ held across all runs.

---

## 4. Verified New Structural Lemma & Refuted Shortcut

### Lemma 1 (Verified: Adjacent Degree-2 Contraction)
**Statement**: Let $G$ be a connected graph containing adjacent vertices $u \sim v$ with $\deg(u) = \deg(v) = 2$, $N(u) = \{a, v\}$, $N(v) = \{u, b\}$, $a \ne b$, and $a \not\sim b$. Let $G' = (G - \{u, v\}) + ab$. Then $G'$ is connected on $n - 2 \ge 2$ vertices (and bipartite if $G$ is bipartite), and:
1. $f(G) \ge f(G') + 2$: for any induced forest $F'$ of $G'$, $G[F' \cup \{u, v\}]$ either subdivides edge $ab$ twice (if $a, b \in F'$), attaches a pendant $P_2$ (if one of $a, b \in F'$), or adds an isolated $K_2$ (if $a, b \notin F'$), remaining acyclic in all cases.
2. $b(G) \le b(G') + 2$: for any induced bipartite $B \subseteq V(G)$ with 2-coloring $c$:
   - If $u, v \in B$: if $a, b \in B$, then $c(a) \ne c(u) \ne c(v) \ne c(b) \implies c(a) \ne c(b)$, so $B \setminus \{u, v\}$ is 2-colorable in $G'$; if $\{a, b\} \not\subseteq B$, edge $ab$ is absent from $G'[B \setminus \{u, v\}]$. Thus $b(G') \ge |B| - 2$.
   - If $\{u, v\} \not\subseteq B$: removing $B \cap \{u, v\}$ (at most 1 vertex) and, if needed, $a$ (at most 1 vertex) leaves a bipartite subgraph of $G'$ of size $\ge |B| - 2$.
3. $p(G) \le p(G') + 1$: in a minimum path cover of $G'$, replace edge $ab$ by $a - u - v - b$ if used (size $p(G')$), or add path $u - v$ if unused (size $p(G') + 1$).

**Consequence**:
$$p(G) + b(G) + 1 \le (p(G') + 1) + (b(G') + 2) + 1 = (p(G') + b(G') + 1) + 3 \le 2 f(G') + 3 < 2 f(G') + 4 \le 2 f(G).$$
Hence **no minimal counterexample** (in either `H1` or `H2`) can contain an induced $P_4$ with internal degree-2 vertices.
- **Python verification (`verify_lemmas.py`)**: Passed **81/81** random connected graphs with 0 exceptions.

### Refuted Shortcut: True Twins (`verify_lemmas.py`)
- If $u \sim v$ and $N[u] = N[v]$, then $p(G) \le p(G - v)$ always holds (0/79 failures), **but** $\operatorname{slack}(G)$ can strictly drop (3/79 cases: $b$ increases by 1 while $f$ stays fixed, e.g. $n=7 \to 8$, $p=1$, $b: 5 \to 6$, $f: 5 \to 5$, $\operatorname{slack}: 3 \to 2$). Thus true twins cannot be naively eliminated by vertex deletion alone.

---

## 5. Deep Theoretical Breakthrough on `R2.H1`: 4 Kernel-Verified Forbidden Configurations (Lean 4.36.0)

Following the loop **Propose candidate → <10s Python falsification check → audit hidden assumptions → Lean 4 kernel formalization**, we tested 6 strong structural candidates on `R2.H1` (2-connected bipartite minimal counterexamples):

### Falsified Candidates (Caught Immediately in Python!)
1. **Candidate 4** (`a - u - v - b - a` $C_4$ with adjacent deg-2 vertices $u, v$ and $a \sim b$, reducing to $G - \{u, v\}$):
   - Falsified by the double-star $k=2$ (`adversarial_break_cand45.py`): $G'$ ($n=6, p=2, f=6, \operatorname{slack}=3$) $\to$ $G$ ($n=8, p=3, f=7, \operatorname{slack}=2$), giving $\Delta f = 1, \Delta p = 1, \Delta\operatorname{slack} = -1$.
2. **Candidate 5** (Arbitrary single deg-2 vertex $v$ with $N(v)=\{a, b\}$, reducing to $G_1 = (G-v)/\{a, b\}$):
   - Although $f(G) \ge f(G_1) + 1$ and $p(G) \le p(G_1) + 1$ hold unconditionally, $\operatorname{slack}(G) \ge \operatorname{slack}(G_1)$ fails in BOTH regimes:
     - With a $C_4$ ($a - v - b - z_1 - a$): 15-vertex explicit counterexample with $\Delta f = 1, \Delta p = 1, \Delta\operatorname{slack} = -1$.
     - Without any $C_4$ ($N(a) \cap N(b) = \{v\}$): 16-vertex explicit counterexample with $G_1 - W$ a tree where $W$ lies in no max forest ($\Delta f = 1, \Delta p = 1, \Delta\operatorname{slack} = -1$).
   - **Key insight from the falsification**: the obstruction to Candidate 5 vanishes completely when $a, b$ are almost-dominated (giving **Theorem D+**) OR when $v$ belongs to a tight Hall Hamiltonian module (giving **Theorem F**)!

### 4 Infinite-Family Forbidden Configurations (Python-Verified + Lean 4.36.0 Kernel-Verified)
All four theorems are formally proved with **zero `sorry`, zero custom axioms, zero `native_decide`** in [R2H1_ForbiddenConfigs.lean](file:///d:/AI工作区/数学研究/problems/wowii-40/R2H1_ForbiddenConfigs.lean) (compiled with `C:\Users\13629\.elan\bin\lean.exe`, v4.36.0):

1. **Theorem A (`false_twin_not_vertex_forest_critical`)** — *False-Twin Size Bound $|S| \le |T|$* (`verify_new_theorems.py`: 60/60):
   - If $S, T$ are disjoint with $\forall u \in S,\; N(u) = T$ and $|S| > |T|$, then for *every* induced forest $F$ missing some $u_0 \in S$, there exists a strictly larger induced forest $F^*$ ($|F^*| > |F|$).
   - Immediately contradicts `R2` condition (A) ($\forall v,\; f(G-v) = f(G)$), ruling out all false-twin classes with $|S| > |T|$ in **both `R2.H1` and `R2.H2`**.

2. **Lemma 1 (`adj_deg2_connected`, `adj_deg2_bipartite`, `adj_deg2_forest_lift`, `adj_deg2_bipartite_restrict`, `adj_deg2_pathCover_lift`, `adj_deg2_conjecture40_strict_step`)** — *Adjacent Degree-2 Contraction* (`verify_lemmas.py`: 81/81):
   - Contracting $a - u - v - b$ ($\deg(u)=\deg(v)=2, a \ne b, a \not\sim b$) into edge $ab$ yields $G'$ with $f(G) \ge f(G') + 2$, $b(G) \le b(G') + 2$, $p(G) \le p(G') + 1$, giving **strict slack increase $\ge 1$** in **both `R2.H1` and `R2.H2`**.

3. **Theorem D+ (`almost_dominated_deg2_connected`, `almost_dominated_deg2_bipartite`, `almost_dominated_deg2_forest_lift`, `almost_dominated_deg2_bipartite_restrict`, `almost_dominated_deg2_pathCover_lift`, `almost_dominated_deg2_conjecture40_step`)** — *Almost-Dominated Neighbors of a Degree-2 Vertex* (`verify_new_theorems.py`: 74/74):
   - If $N(v) = \{a, b\}$, $N(a) \setminus \{v\} \subseteq N(b) \setminus \{v\}$, and $|(N(b) \setminus \{v, a\}) \setminus N(a)| \le 1$, then $G_1 = G - \{v, a\}$ is connected (and bipartite if $G$ is) with $f(G) \ge f(G_1) + 1$, $b(G) \le b(G_1) + 2$, and **$p(G) \le p(G_1)$** (no path cover increase!), preserving Conjecture 40 slack.
   - Rules out every degree-2 vertex whose neighbors are false twins or differ by at most 1 neighbor in **both `R2.H1` and `R2.H2`**.

4. **Theorem F (`hamiltonian_hall_module_connected`, `hamiltonian_hall_module_bipartite`, `hamiltonian_hall_module_forest_lift`, `hamiltonian_hall_module_pathCover_lift`, `hamiltonian_hall_module_conjecture40_step`)** — *Hamiltonian Tight-Hall Module Contraction* (`verify_new_theorems.py`: 47/47):
   - In any connected bipartite graph $G = (A, B)$, if $S \subseteq B$ and $T = N_G(S) \subseteq A$ satisfy $|S| = |T| = t \ge 2$, $2t < n$, and $G[S \cup T]$ contains a Hamiltonian cycle, then contracting $T$ into a single vertex and deleting $S$ yields a connected bipartite graph $G''$ on $n - 2t + 1 \ge 2$ vertices with:
     $$f(G) \ge f(G'') + t, \qquad p(G) \le p(G'') + 1 \implies \operatorname{slack}(G) \ge \operatorname{slack}(G'').$$
   - Unifies and eliminates in a single stroke:
     - **All complete bipartite false-twin modules $K_{t, t}$ ($t \ge 2$)** — combined with Theorem A, every false-twin class in `R2.H1` satisfies **$|S| \le |N(S)| - 1$** (in particular, **no two degree-2 vertices can share the same pair of neighbors**);
     - **All even cycles $C_{2t}$ ($t \ge 2$) with $t$ alternating degree-2 vertices** ($C_4, C_6, C_8, \dots$);
     - **All crown modules $K_{t, t} - M$ ($t \ge 3$)** and every Hamiltonian tight-Hall set ($|S| = |N(S)| \ge 2$).

### Assessment of Valid Lean 4 Reduction `R3`
- Unlike single-case peels, combining **Theorem A + Lemma 1 + Theorem D+ + Theorem F** forms a **substantive, non-trivial `R3` reduction** over `R2.H1` (eliminating all false-twin classes with $|S| \ge |N(S)|$, all non-$C_4$ adjacent deg-2 pairs, all almost-dominated deg-2 vertices, and all Hamiltonian tight-Hall modules including all alternating deg-2 even cycles $C_{2t}$).
- Note: Local Lean 4.36.0 (`C:\Users\13629\.elan\bin\lean.exe`) compiled and verified every proof directly without Mathlib; porting to `open-math-agents` (`FormalConjectures.WrittenOnTheWallII.GraphConjecture40`) only requires bridging our self-contained `SimpleGraph`/`IsPathCover`/`IsInducedForest` definitions to Mathlib's `SimpleGraph`/`Finset`/`sInf`/`sSup` once `tools/oma.sh setup` downloads the `formal-conjectures` Mathlib cache.


---

## 6. Global FVS Star-Condition Breakthrough & Lean 4.33.1 + Mathlib Verification

### Fast Python Diagnostics: Route 1 vs. Route 2
- **Route 1 (`diag_routes_1_2.py`)**:
  - **(1a) CN2 alone falsified**: For $m = 5$ ($n = 10$), taking 2 universal vertices on each side with no edges between $A'$ and $B'$ satisfies $|N(u) \cap N(v)| \ge 2$ for every same-side pair yet has $p(G) = 2$ (and $p(G) = 4$ at $m = 6$); adding a matching between $A', B'$ gives $\delta(G) \ge 3$ and $p(G) = 2$ at $m = 8$. All fail $f(G) = m + 1$ ($f = 8, 10, 13$).
  - **(1b) Full $f(G) = m + 1$**: 0 counterexamples across biplane $(7, 4, 2)$, Paley QR $q = 11, 13$, and 57 edge-minimal $f = m + 1$ graphs ($m = 4 \dots 8$; all Hamiltonian). However, because $f = m + 1$ allows $\sqrt{2m}$-regular graphs, Route 1 reduces naturally to a special case of Route 2's Star Condition ($X = A \setminus \{a_0\}$, $H_A = G - a_0$).
- **Route 2 (`diag_routes_1_2.py`, `test_hyp2a_and_subcubic.py`, `test_star_cond.py`, `break_star_cond.py`, `sa_break_star.py`)**:
  - Discovered the **FVS Star Condition $(\star)$** on the two disjoint cross-graphs $H_0 = G[X_0, Y_1]$ and $H_1 = G[X_1, Y_0]$ of any minimum FVS $X = V \setminus F$:
    $$(\star)\qquad \forall T \subseteq Y,\quad \big|\{x \in X : |N_G(x) \cap (Y \setminus T)| \le 1\}\big| \le |T|.$$
  - Tested the **Endpoint-Prescribed Star-Condition Linear Forest Conjecture** ($(\star) \implies \forall y^* \in Y$, there exists a linear forest $L \subseteq H$ with $\deg_L(x) = 2\;\forall x \in X$ and $\deg_L(y^*) \le 1$):
    - **0/124** bipartite FVS instances failed;
    - **0/758** random sparse $(\star)$-graphs failed;
    - **0/152** biased edge-minimal $(\star)$-graphs ($|X| \le 7, |Y| \le 9$) failed;
    - **0/555** `(graph, y*)` endpoint-prescribed pairs failed.
  - Note: Proving the Endpoint-Prescribed Star-Condition Linear Forest Conjecture for arbitrary $|X|$ would **completely prove Conjecture 40 for all connected bipartite graphs (`R2.H1`)** (as well as Route 1's $f(G) = m + 1 \implies p(G) = 1$ for all $m$).

### Lean 4.33.1 + Mathlib Kernel-Verified Global Theorems (`WOWII40_GlobalFVS.lean`)
Compiled with **exit code 0, zero warnings, zero `sorry`, zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only) against the exact `FormalConjecturesUtil` definitions (`pathCoverNumber`, `b`, `largestInducedForestSize`) in `D:\AI工作区\open-math-agents\.oma\formal-conjectures`:

1. **`bipartite_fvs_star_condition`** (*Global FVS Star Condition — ALL bipartite graphs*):
   For every bipartite graph $G$ with 2-coloring $c$ and every maximum induced forest $F$, both cross-graphs $(X_0, Y_1)$ and $(X_1, Y_0)$ satisfy $(\star)$.
2. **`max_induced_forest_has_edge`** (*Global Non-Independence — ALL connected graphs $n \ge 2$*):
   Every maximum induced forest $F$ of a nontrivial connected graph contains at least one edge $a \sim b$.
3. **`star_cond_endpoint_pathCover_le_three`** (*Endpoint-Prescribed Star-Condition Linear Forest for $|X| \le 3$*):
   For any disjoint $X, Y$ satisfying $(\star)$ with $|X| \le 3$ and any $y^* \in Y$, there exists an endpoint-prescribed path cover of $X \cup Y$ of cardinality $|Y| - |X|$ with $y^*$ as an endpoint.
4. **`conjecture40_bipartite_of_split_fvs_le_three`** & **`conjecture40_bipartite_of_tau_le_three`**:
   Full `WrittenOnTheWallII.GraphConjecture40.conjecture40` bound
   $$\lceil ((p(G) + b(G) + 1) / 2) \rceil \le f(G)$$
   for **every** connected bipartite graph $G$ on $n \ge 2$ vertices whose minimum FVS has $\le 3$ vertices in each color class (in particular, **all connected bipartite graphs with $\tau(G) = n - f(G) \le 3$**, for arbitrary $n \ge 2$ and arbitrary degrees, plus all balanced-split $\tau(G) \le 6$).

---

## 7. General-$|X|$ Global Breakthrough (`WOWII40_GeneralX.lean`, Lean 4.33.1 + Mathlib)

### Diagnostics on Entry Point A (Tight-Set Splitting) vs. Entry Point B (Augmentation / Matroids)
- **Entry Point A (`test_entry_AB.py`, `diag_entry_AB_deep.py`)**:
  - Contracting $Y \setminus T$ into a single vertex $z^*$ for a minimal nonempty tight set $T$ **fails $(\star)$** in 3/13 cases at $|X| = 6$, and even when it passes (e.g. Biplane $(7, 4, 2) - a_0$: 6/6 tight sets of size 5), uncontracting $z^*$ when $\deg_{L_1}(z^*) = 2$ requires simultaneous two-endpoint prescription ($\deg_{L_1}(y^*) \le 1$ and $\deg_{L_1}(z^*) \le 1$), which fails on general $(\star)$-graphs with proper tight sets.
- **Entry Point B (`diag_entry_AB_deep.py`, `test_cycle_break.py`)**:
  - **108/108** cyclic $(2, \le 2)$-subgraphs (plus Biplane $(7, 4, 2) - a_0$ and Paley $(11, 5, 2) - a_0$) broke down to 0 cycles via 1-pass alternating-path BFS; **65/65** edge-minimal $(\star)$-graphs reached a full linear forest via Pósa switches.
  - **Exact theoretical frontier**: From $(\star)$ alone, we proved unconditionally for **arbitrary $|X|$** BOTH:
    - **2-Matching** ($\Delta \le 2$, $\deg_M(x) = 2\;\forall x \in X$, $\deg_M(y^*) \le 1$) via alternating-path augmentation; AND
    - **Forest Transversal** (acyclic, $\deg_F(x) = 2\;\forall x \in X$) via Rado's condition + $|E(L[U])| \le |U| - c$.
  - The sole remaining gap to complete `R2.H1` for all bipartite graphs is simultaneously enforcing acyclicity and $\deg_L(y) \le 2$ (3-matroid intersection) when $G$ has short cycles of length $\le 2\tau(G)$.

### Lean 4.33.1 + Mathlib Kernel-Verified General-$|X|$ Theorems (`WOWII40_GeneralX.lean`)
Compiled with **exit code 0, zero warnings, zero `sorry`, zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only):

1. **`star_cond_endpoint_two_matching`** (*Global Endpoint-Prescribed 2-Matching Theorem — arbitrary $|X|$*):
   For **every** finite bipartite cross-graph $(X, Y)$ satisfying $(\star)$ and **every** $y^* \in Y$, there exists a simple subgraph $M \subseteq X \times Y$ with $\deg_M(x) = 2\;\forall x \in X$, $\deg_M(y) \le 2\;\forall y \in Y$, and $\deg_M(y^*) \le 1$. (Proved from scratch via `AltPath` strong-induction augmentation + $(\star)$.)
2. **`bipartite_two_matching_conjecture40`** (*Global 2-Matching Relaxation of Conjecture 40 — ALL connected bipartite graphs*):
   Every connected bipartite graph $G$ on $n \ge 2$ vertices admits a spanning subgraph $M \le G$ with $\forall v,\; \deg_M(v) \le 2$ and $|E(M)| = 2(n - f(G)) + 1 = 2\tau(G) + 1$.
3. **`acyclic_deg_le_two_pathCover`** (*General Acyclic $\Delta \le 2 \to$ Path Cover Bridge*):
   Every acyclic graph $M$ with $\forall v,\; \deg_M(v) \le 2$ admits an `IsPathCover` of cardinality $n - |E(M)|$.
4. **`conjecture40_bipartite_of_girth_gt_two_tau`** (*Full Conjecture 40 for arbitrary $|X|$ and large girth*):
   For **every** connected bipartite graph $G$ on $n \ge 2$ vertices whose girth satisfies $\text{girth}(G) > 2\tau(G)$ (arbitrary $|X|$, arbitrary $n \ge 2$, arbitrary degrees),
   $$\lceil ((p(G) + b(G) + 1) / 2) \rceil \le f(G).$$


---

## 8. 第三轮进展：破圈对抗检验、3-拟阵瓶颈精确定位与一般 $|X|$ 破大圈定理（Lean v4.33.1 已验证）

### 8.1 定向对抗检验结果（Python + PySAT）
- 在 `test_cycle_break.py`、`adversarial_cycle_break.py`、`diag_cycle_mechanism.py`、`attack_star_lf.py` 中对 $|X| = 6..11$ 的稀疏/边极小 $(\star)$-图（含 $|Y| = |X|+2, |X|+3$ 与人为植入 $C_4$ 陷阱图）进行定向测试：
  - **对 $(\star) \implies$ 指定端点线性森林本身：仍为 0 反例**（所有测试实例均存在满足 $\deg_L(x)=2,\ \deg_L(y)\le 2,\ \deg_L(y^*)\le 1$ 的无圈线性森林）。
  - **精确识别出朴素最短交替路 BFS 的唯一陷阱**：在 $|X|=6, |Y|=7, y^*=2$ 的植入 $C_4$ 陷阱实例上，若在路径内部点 $y_1$（$\deg_M(y_1)=2$）选择了非 Pósa 旋转方向的 $M$-边，单轮翻转会闭合出新的 $C_6$ 并污染 `vis_y`；而选择 Pósa 旋转方向的 $M$-边则会将其合并为一条哈密顿路。
  - **3-拟阵交精确理论边界**：仅由 $(\star)$，任意 $|X|$ 下两个 2-拟阵交均无条件成立——(i) 2-匹配 $M_X \cap M_Y$（已形式化于 `WOWII40_GeneralX.lean`），(ii) 森林横截 $M_{\text{graphic}} \cap M_X$（由 $|E(F[U])| \le |U|-c < |U|-(|Y|-|X|) \le |E_H(U)|$ 立得）。若把交替 BFS 限制为每内部点只走 1 条 Pósa 旋转 $M$-边，则会使 $\sum_{y \in R_Y} \deg_M(y)$ 从 $2|R_Y|$ 降至 $|R_Y|$，无法仅靠 $(\star)$ 的 $|S_1| \le |R_Y|$ 计数闭环。

### 8.2 一般 $|X|$ 破大圈定理与统一 Conjecture 40 定理（`WOWII40_CycleBreaking.lean`）
利用 $(\star)$ 的 3 行 $+1$ 盈余引理（`starCond_surplus_edge`）与度 $\le 2$ 图删边无圈引理（`cycle_in_subgraph_avoids_cycle_of_missing_edge`），我们在 Lean v4.33.1 + Mathlib 中**无条件、零 `sorry`、零警告**完整形式化并编译通过了以下 5 条主定理（`WOWII40_CycleBreaking.lean`，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）：

1. **`star_cond_endpoint_two_matching_no_huge_cycle`（一般 $|X|$ 破大圈定理）**：
   对任意满足 $(\star)$ 的有限二分图 $(X, Y)$ 与任意 $y^* \in Y$，存在满指定端点 $(2, \le 2)$-子图 $M \subseteq X \times Y$（$\deg_M(x)=2\;\forall x \in X,\ \deg_M(y)\le 2,\ \deg_M(y^*)\le 1$），使得 `pairGraph G M` **不含任何长度 $\ge 2(|X|-1)$ 的圈**（即任意圈 $p$ 满足 $p.\text{length} + 4 \le 2|X|$）：
   - **Case 1（长 $2|X|$ 的全覆盖圈 $C$）**：由 `+1` 盈余引理取 $x_0 \in X,\ y_1 \in Y \setminus V(C)$，将 $C$ 中一条边 $(x_0, y_0)$ 替换为 $(x_0, y_1)$，所得 $M'$ **完全无圈**；
   - **Case 2a（长 $2(|X|-1)$ 的圈 $C$，存在出边连向未饱和点 $y_1$）**：单边替换 $(x_0, y_0) \to (x_0, y_1)$ 后，利用 $y_a, y_b$ 中至少一点度为 $1$ 逐层剥离 $x_{\text{rem}}$ 与 $y_1$，所得 $M'$ **完全无圈**；
   - **Case 2b（长 $2(|X|-1)$ 的圈 $C$，所有从 $V(C)\cap X$ 射向 $Y\setminus V(C)$ 的边均指向 $y^* \in \{y_a, y_b\}$）**：对 $T = ((V(C)\cap Y)\setminus\{y_0\}) \cup \{y^*\}$（$|T|=|X|-1$）应用 $(\star)$，得到 $x_{\text{rem}}$ 在 $(Y\setminus T)\setminus\{y_{\text{other}}\}$ 中的新邻居 $z$；执行 2-边替换 $\{(x_0,y_0),(x_{\text{rem}},y^*)\} \to \{(x_0,y^*),(x_{\text{rem}},z)\}$，保持 $\deg_{M'}(y^*)=1$ 且所得 $M'$ **完全无圈**。
2. **`conjecture40_bipartite_of_girth_gt_two_split_sub_four`（统一二分图 Conjecture 40 定理）**：
   对任意 $n \ge 2$ 连通二分图 $G$、2-染色 $c$ 与最大诱导森林 $F$，只要 $\operatorname{girth}(G) > 2(\max(|X_0|, |X_1|) - 2)$（即 $2\max(|X_0|,|X_1|) < p.\text{length} + 4$），官方 `WrittenOnTheWallII.GraphConjecture40.conjecture40` 成立。
3. **`conjecture40_bipartite_of_girth_gt_two_tau_sub_four`**：任意 $n \ge 2$ 连通二分图，只要 $\operatorname{girth}(G) > 2(\tau(G) - 2)$，Conjecture 40 成立（严格加强 `WOWII40_GeneralX.lean` 的 $\operatorname{girth} > 2\tau(G)$ 界）。
4. **`conjecture40_bipartite_of_tau_le_three`**：所有 $\tau(G) \le 3$（任意围长、允许含 $C_4$）的连通二分图满足 Conjecture 40（3 行推论，无需任何小情形枚举）。
5. **`conjecture40_c4free_bipartite_of_tau_le_four`**：所有无 $C_4$（$\operatorname{girth}(G) \ge 6$）且 $\tau(G) \le 4$（或按双侧分裂达 $\max(|X_0|,|X_1|) \le 4$、总 $\tau \le 8$）的连通二分图满足 Conjecture 40。

### 8.3 剩余唯一核心障碍
要将 `star_cond_endpoint_two_matching_no_huge_cycle` 推进到彻底消除**所有长度 $\le 2(|X|-2)$ 的短圈**（从而闭合一般 $|X|$、含 $C_4$ 的全部二分图分支 `R1.H1` / `R2.H1`），真正的数学障碍在于**多短圈并存或短圈接入多条路径内部点时的全局重连机制**（即在 3-拟阵交 $M_X \cap M_Y \cap M_{\text{graphic}}$ 中避免单轮翻转闭合新短圈）。

---

## 9. 第四轮进展：森林横截 + Fürer–Raghavachari 降度交换与 Rado-FR 对抗验证（Lean v4.33.1 已验证）

### 9.1 Python 对抗验证核心发现（`test_forest_fr.py`, `test_forest_fr_v2.py`, `test_forest_fr_v3.py`, `test_forest_fr_v4.py`, `test_rado_stuck_search.py`, `test_pure_outside_rado.py`）
1. **单边 FR 交换（含 1-端点枢轴）的精确边界与显式阻塞构型**：
   - 无 1-端点枢轴的纯 2-端点替换（`test_forest_fr.py`）在 `Paley(11,5,2)-a0`（19/33）和边极小 $(\star)$-图（62/162）上频繁卡死。
   - 加入 **1-端点枢轴**（`e_x = (u, v) → (u, w)` 或 `(v, w)`，对 $E_F(T, T)$ 只要 $N_H(x) \setminus T \ne \emptyset$ 必无条件可行）后（`test_forest_fr_v2.py`）：`Biplane(7,4,2)-a0` **21/21**、`Paley(11,5,2)-a0` **33/33**、边极小 $|X|=6..12$ 升至 **147/162**；但仍在 54/280 植入 $C_4$ 陷阱图与 12/162 边极小图上出现**真正的单边阻塞构型**。
   - **显式极小单边阻塞构型**（$|X|=6, |Y|=7, y^*=0, T=\{0,1,5\}$）：
     - $F$ 为生成路 $3 \xleftarrow{5} 0 \xleftarrow{1} 1 \xleftarrow{0} 5 \xrightarrow{2} 4 \xrightarrow{3} 2 \xrightarrow{4} 6$（仅 $\deg(0)=2 > c(0)=1$，$\Phi(F)=1$）；
     - $N_H(0)=\{0,1,5\},\ N_H(1)=\{0,1\},\ N_H(2)=\{0,1,2,4,5,6\},\ N_H(3)=\{2,4\},\ N_H(4)=\{2,3,4,6\},\ N_H(5)=\{0,1,3,5\}$；
     - 所有 $E_F(T,T)$ 边（$x=0,1$）无出边，所有 $E_F(T,Y\setminus T)$ 边（$x=2,5$）的 $Y\setminus T$ 邻居全落在 $F - e_x$ 的同一连通分量中；但该图仍满足 $(\star)$ 且存在指定端点线性森林（通过 2-边 Rado 交换 $e_2:(5,4)\to(4,6),\ e_4:(2,6)\to(2,3)$ 即可解锁 $5 \in T$ 进而将 $\Phi$ 降至 $0$）。
2. **多边 Rado-FR 交换（消除所有阻塞构型）**：
   - 理论根源：由 $(\star)$ 与森林边-分量恒等式可无条件证明，对任意阻塞集 $T$，$F[Y \setminus T]$ 之外存在跨越两不同分量的超边 $x^* \in X$，但 $e_{x^*}$ 可以落在内部森林 $E_{\text{in}} = E_F(Y\setminus T, Y\setminus T)$ 中而非 $E_F(T)$ 中。
   - 将单边替换升级为**分层 BFS 多边 Rado-FR 交换**（`test_forest_fr_v4.py`）：
     - `Biplane(7,4,2)-a0`：**21/21**（0 阻塞）；
     - `Paley(11,5,2)-a0`：**33/33**（0 阻塞）；
     - 边极小 $(\star)$-图（$|X|=6..12$）：**206/206（100%）**（0 阻塞）；
     - 植入 $C_4$ 陷阱图：**279/280**（**0 阻塞**，仅 1 例中性层振荡 `CYCLE_IN_NEUTRAL`）。
   - 在直接对抗构造的 **2,115 个 $(H, F, T)$ 阻塞测试**（`test_rado_stuck_search.py`）中：**0/2,115 阻塞**；即使禁止 1-端点枢轴仅用 $Y\setminus T$ 内部边的纯外部 Rado 交换（`test_pure_outside_rado.py`）亦为 **0/700 阻塞**（但偶发单点度增量 $\Delta\deg(w)=2$）。

### 9.2 缺口 A & B 定向证伪、精确反例与 100% 良基势函数（`diag_gap_AB.py`, `test_gap_AB_v2.py`, `falsify_gap_AB.py`, `check_d1_and_delta1.py`, `test_sa_falsify_AB.py`, `check_subgap_A2_and_B.py`）
1. **彻底消除 1 例中性振荡，达成 1,340/1,340（100.0%）纯良基势函数严格下降**：
   - 解剖原 `v4` 唯一 `CYCLE_IN_NEUTRAL` 实例（$|X|=6, |Y|=7, y^*=2$）：原因在于 `v3/v4` 禁止中间 Rado 边触碰 $T$，遗漏了“借入 $T$ 内顶点并在下一步踢出边时即时抵消（net $\Delta\deg = +1-1 = 0$）”的**抵消感知 Rado 交换（Cancellation-Aware Rado）**（例如 $e_4:(2,4)\to(3,4),\ e_2:(3,4)\to(0,4)$ 令 $3\in T$ 净度变化为 $0$ 且直接将 $d$ 从 $2$ 降至 $1$）。
   - 采用抵消感知 Rado 交换配合**无状态严格词典序势函数** $(\Phi(F),\ \operatorname{dist}(U_0, B_0),\ |T_{\text{before } B_0}|)$（零 visited 集、零启发式）：
     - `Biplane(7,4,2)-a0`：**21/21**；`Paley(11,5,2)-a0`：**33/33**；
     - 植入 $C_4$ 陷阱图：**280/280**；边极小 $|X|=6..10$：**156/156**；
     - 刚性路 $|X|=6..11$：**300/300**；紧缩 $y^*$ 口袋 $|X|=6..10$：**360/360**（含 `d=2`: 135 例、`d=3`: 12 例、`d=4`: 1 例）；
     - 高超载星形中心 $|X|=6..9$：**190/190**（含 `d=2`: 35 例、`d=3`: 2 例）。
     - **总计 1,340/1,340（100.0%），0 局部极小、0 振荡、0 阻塞**；且抵消感知 Rado（强制 $\Delta\deg(w) \le 1$）在累计 **6,735 组**对抗 $(H,F,T)$ 实例上 **0/6,735 失败**。
2. **两条重要证伪与精确边界（诚实止损门禁）**：
   - **证伪 1（纯外部 Rado 存在性不成立，1-端点枢轴严格必要）**：构造出 3 边 4 点最小 $(\star)$-图（$Y=\{0,1,2,3\},\ y^*=1$ 为叶点，$T=\{0,1\}$，$F=\{0:(0,1),\ 1:(0,2),\ 2:(0,3)\}$，$N(0)=\{0,1,2,3\},\ N(1)=\{0,2\},\ N(2)=\{0,1,3\}$），严格满足 $(\star)$，但**不存在任何纯外部 Rado 解锁链**；必须先用 $E_F(T,T)$ 边 $e_0=(0,1)$ 的 1-端点枢轴 $(0,1)\to(1,2)$ 才能立刻将 $\Phi$ 降至 $0$。
   - **证伪 2（$T \subsetneq S_0$ 时最短 Rado 链不必然保持 $\Delta\deg(w) \le 1$）**：在 1,000 组强制长链（$L=2,3$）测试中，最短纯外部 Rado 链出现 **34/1,000** 例 $\Delta\deg(w)=2$（含枢轴亦出现 **18/1,000** 例），最小样本位于 $|X|=6, |Y|=7, L=3, y^*=6, T=\{1,3,6\}$（$\deg_F(0)=2\to 4$）；但过滤后的抵消感知 Rado 链仍在 1,000/1,000 例中全部存在。
   - **反面突破（$T = S_0$ 时恒为 $L = 1$）**：当 $T = S_0 = \{y : \deg_F(y) \ge c(y)\}$ 时，所有 $w \in Y \setminus S_0$ 均有 $\deg_F(w) \le 1$，从而任何触及 $S_0$ 的跨边界边都在 $F-e_{x_0}$ 中孤立其外部端点，**100% 存在立即的 1-边 1-端点枢轴**（1,300/1,300 例全为 $L=1$，且已在 Lean 4 严格证出）。

### 9.3 Lean v4.33.1 + Mathlib 形式化成果（`WOWII40_ForestTransversal.lean`）
在 `D:\AI工作区\open-math-agents\.oma\formal-conjectures` 下零错误、零警告、零 `sorry`、仅依赖标准公理 `[propext, Classical.choice, Quot.sound]` 完整形式化了森林横截对偶框架的 **6 条一般 $|X|$ 核心定理**：
1. **`star_cond_forest_transversal`**（一般 $|X|$ 森林横截存在性定理）：对任意满足 $(\star)$ 的有限二分图 $(X, Y)$，通过最短 Rado 交换链归纳法无条件证明存在满无圈森林横截（与 `WOWII40_GeneralX.lean` 中的一般 $|X|$ 2-匹配定理构成完整对偶）。
2. **`forest_transversal_blocking_edge_count`**（阻塞集 $+1 / +2$ 边盈余定理）：对任意森林横截 $F$ 与非空阻塞集 $T \subseteq Y$，$|E_F(T)| \ge |T| + 1$（且 $y^* \notin T$ 时 $|E_F(T)| \ge |T| + 2$）。
3. **`forest_transversal_blocking_crossing_exists`**（对偶跨分量超边存在性定理）：在 $(\star)$ 下，对任意森林横截 $F$ 与非空阻塞集 $T \subseteq Y$，必存在 $x \in X$ 及其在 $Y \setminus T$ 中的两邻居 $w_1, w_2$ 落在 $F[Y \setminus T]$ 的不同连通分量中。
4. **`forest_transversal_internal_edge_pivot`**（$E_F(T,T)$ 1-端点枢轴降度定理）：对任意内部边 $e_{x_0} \subseteq T$ 及其外部邻居 $w \in N_G(x_0) \cap (Y\setminus T)$，至少一个 1-端点枢轴保持无圈且严格降低 $T$ 内一点度数而不增加 $T$ 内任何点度数。
5. **`forest_transversal_saturated_1edge_pivot`**（饱和集 $S_0$ 即时 1-边枢轴定理，**全新证毕**）：对任意满足 $(\star)$ 的图与任意 $\Phi(F) > 0$ 的森林横截 $F$，在 $S_0 = \{y \in Y : \deg_F(y) \ge c(y)\}$ 处**必存在 1-边 1-端点枢轴** $F \to F'$ 令某 $u_0 \in S_0$ 度降 $1$、某 $w \in Y \setminus S_0$ 度升 $1$ 且仍 $\le c(w)$、其余点度不变，从而 $\Phi(F') \le \Phi(F)$（当 $u_0 \in B_0$ 时严格下降）。
6. **`forest_transversal_blocking_unblock_rado`**（一般阻塞集无条件 Rado-枢轴解锁定理，**全新证毕**）：对任意满足 $(\star)$ 的图、任意森林横截 $F$ 与任意非空阻塞集 $T \subseteq Y$，结合二分森林不等式 $|E_{\text{int}}| + q \ge |T| + 1$ 与 DAG 被困边定理，**无条件存在**无圈森林横截 $F'$（由 $E_F(T,T)$ 1-端点枢轴或最短纯外部 Rado 链得到）满足 $\forall z \in T,\ \deg_{F'}(z) \le \deg_F(z)$ 且 $\exists z_0 \in T,\ \deg_{F'}(z_0) < \deg_F(z_0)$。

### 9.4 闭合一般 $|X|$ 二分图 Conjecture 40 的最后精确理论前沿
`forest_transversal_blocking_unblock_rado` 已彻底闭合“任意阻塞集 $T$ 下总能无圈降低 $T$ 度数”的纯存在性；距离完整闭合 `star_cond_endpoint_linear_forest` 与 `conjecture40_bipartite` 仅余两个精确组合引理：
- **前沿 1（控制外部重数）**：将 `forest_transversal_blocking_unblock_rado` 加强为在 $T \subsetneq S_0$ 时控制外部顶点增量 $\Delta\deg(w) \le 1$（结合抵消感知 Rado；实验 0/6,735 失败，已证伪“朴素最短链自动满足 $\Delta\deg \le 1$”）。
- **前沿 2（精确度界下的无碰撞下降）**：对精确度界 $\Delta \le 2$（区别于 Fürer–Raghavachari 的 $+1$ 近似），证明当 $d(F) \ge 2$ 时总存在某一步 Layer-1 抵消感知 Rado 交换能避开 $U_0$ 饱和冲突与 $E_{\text{in}}$ 边冲突，从而严格降低词典序势函数 $(\Phi(F), \operatorname{dist}(U_0, B_0), |T_{\text{before } B_0}|)$（实验 1,340/1,340 全通过）。
