# Written on the Wall II — Conjecture 40: Dual FVS Star-Condition Framework & Lean 4 Formalization

[![DOI](https://zenodo.org/badge/github/1480723293.svg)](https://doi.org/10.5281/zenodo.24750204)
[![Lean 4](https://img.shields.io/badge/Lean-4.33.1-blue.svg)](https://lean-lang.org/)
[![License](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![Sorry Count](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#verified-theorems)

A kernel-verified Lean 4 + Mathlib formalization and computational study of **Written on the Wall II — Conjecture 40** (`FormalConjectures.WrittenOnTheWallII.GraphConjecture40.conjecture40`), originating from E. DeLaViña's *Graffiti.pc* conjecturing program.

> **Conjecture 40 (Open):** For every finite, nontrivial, connected simple graph $G$,
> $$\left\lceil \frac{p(G) + b(G) + 1}{2} \right\rceil \le f(G),$$
> where $p(G)$ is the path cover number, $b(G)$ is the order of a largest induced bipartite subgraph, and $f(G)$ is the order of a largest induced forest.
>
> For connected bipartite graphs ($b(G) = n$), setting $\tau(G) = n - f(G)$ (minimum feedback vertex set size) and $\ell(G) = n - p(G)$ (maximum edges in a spanning linear forest), Conjecture 40 is equivalent to
> $$\ell(G) \ge 2\tau(G) + 1.$$

---

## Key Contributions

1. **Global FVS Star Condition $(\star)$**: We prove for *every* finite bipartite graph $G$ and *every* maximum induced forest $F$ (with minimum FVS $X = V \setminus F$) that both cross-graphs $H_0 = G[X_0, Y_1]$ and $H_1 = G[X_1, Y_0]$ satisfy
   $$(\star)\qquad \forall T \subseteq Y,\quad \big|\{x \in X : |N_G(x) \cap (Y \setminus T)| \le 1\}\big| \le |T|.$$
2. **Complete Dual 2-Matroid Framework for Arbitrary $|X|$**: From $(\star)$ alone, we unconditionally prove *both* 2-matroid relaxations for arbitrary $|X|$ in Lean 4 + Mathlib:
   - **Endpoint-Prescribed 2-Matching (`WOWII40/GeneralX.lean`)**: Every connected bipartite graph $G$ ($n \ge 2$) admits a spanning subgraph $M \le G$ with $\Delta(M) \le 2$ and $|E(M)| = 2\tau(G) + 1$ (*global 2-matching relaxation of Conjecture 40*).
   - **Acyclic Forest Transversal & Blocking-Set Unblocking (`WOWII40/ForestTransversal.lean`)**: Every $(\star)$-graph admits an acyclic forest transversal $F$, every blocking set $T$ enjoys a $+1/+2$ edge surplus, every saturated set $S_0$ admits an immediate 1-edge 1-endpoint pivot, and *every* nonempty blocking set $T$ admits an unconditional acyclic Rado-pivot degree drop.
3. **General-$|X|$ Cycle-Breaking & Full Conjecture 40 Theorems (`WOWII40/CycleBreaking.lean`, `WOWII40/GlobalFVS.lean`)**:
   - Eliminates all cycles of length $\ge 2(|X|-1)$ for arbitrary $|X|$ via a 3-line $+1$ surplus lemma and 2-edge switch.
   - Proves the exact official `FormalConjectures` bound $\lceil (p(G) + b(G) + 1)/2 \rceil \le f(G)$ for:
     - **All connected bipartite graphs** with $\operatorname{girth}(G) > 2(\max(|X_0|, |X_1|) - 2)$ (and hence $\operatorname{girth}(G) > 2(\tau(G) - 2)$), for arbitrary $n \ge 2$ and arbitrary degrees;
     - **All connected bipartite graphs** with $\tau(G) \le 3$ (arbitrary $n \ge 2$, arbitrary girth, allowing $C_4$), and balanced splits up to $\tau(G) \le 6$;
     - **All $C_4$-free connected bipartite graphs** with $\tau(G) \le 4$ (and balanced splits up to $\tau(G) \le 8$).
4. **Four Infinite-Family Forbidden Configurations (`standalone/R2H1_ForbiddenConfigs.lean`)**:
   - Zero-dependency Lean 4 formalization ruling out false-twin classes with $|S| > |T|$ (**Theorem A**), non-$C_4$ adjacent degree-2 pairs (**Lemma 1**), almost-dominated degree-2 vertices (**Theorem D+**), and all Hamiltonian tight-Hall modules including all $K_{t,t}$ ($t \ge 2$), alternating degree-2 even cycles $C_{2t}$, and crown modules $K_{t,t}-M$ (**Theorem F**).
5. **Adversarial Computational Verification (`experiments/`)**:
   - 1,340/1,340 (100.0%) strict convergence to $\Phi(F) = 0$ via Cancellation-Aware Rado exchanges under a stateless lexicographic potential across Biplane, Paley, planted-$C_4$ traps, edge-minimal $(\star)$-graphs, rigid paths, and high-overload stars; 0/6,735 failures on adversarial blocking tests.
   - Explicit minimal counterexamples falsifying two naive strengthenings (pure-outside Rado without 1-endpoint pivots, and $\Delta\deg(w) \le 1$ on naive shortest chains when $T \subsetneq S_0$).

---

## Verified Theorems

All Lean 4 proofs compile with **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, and only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`)**.

| File | Toolchain & Target | Main Verified Theorems | Lines |
| :--- | :--- | :--- | ---: |
| [`WOWII40/GlobalFVS.lean`](WOWII40/GlobalFVS.lean) | Lean `v4.33.1` + `FormalConjecturesUtil` | `bipartite_fvs_star_condition`, `max_induced_forest_has_edge`, `star_cond_endpoint_pathCover_le_three`, `conjecture40_bipartite_of_split_fvs_le_three`, `conjecture40_bipartite_of_tau_le_three` | 1,861 |
| [`WOWII40/GeneralX.lean`](WOWII40/GeneralX.lean) | Lean `v4.33.1` + `FormalConjecturesUtil` | `star_cond_endpoint_two_matching`, `bipartite_two_matching_conjecture40`, `acyclic_deg_le_two_pathCover`, `conjecture40_bipartite_of_girth_gt_two_tau` | 1,387 |
| [`WOWII40/CycleBreaking.lean`](WOWII40/CycleBreaking.lean) | Lean `v4.33.1` + `FormalConjecturesUtil` | `star_cond_endpoint_two_matching_no_huge_cycle`, `conjecture40_bipartite_of_girth_gt_two_split_sub_four`, `conjecture40_bipartite_of_girth_gt_two_tau_sub_four`, `conjecture40_bipartite_of_tau_le_three`, `conjecture40_c4free_bipartite_of_tau_le_four` | 2,305 |
| [`WOWII40/ForestTransversal.lean`](WOWII40/ForestTransversal.lean) | Lean `v4.33.1` + `FormalConjecturesUtil` | `star_cond_forest_transversal`, `forest_transversal_blocking_edge_count`, `forest_transversal_blocking_crossing_exists`, `forest_transversal_internal_edge_pivot`, `forest_transversal_saturated_1edge_pivot`, `forest_transversal_blocking_unblock_rado` | 2,473 |
| [`standalone/R2H1_ForbiddenConfigs.lean`](standalone/R2H1_ForbiddenConfigs.lean) | Standalone Lean `v4.36.0` (no Mathlib) | 17 theorems proving **Theorem A**, **Lemma 1**, **Theorem D+**, and **Theorem F** | 2,933 |

---

## Repository Structure

```text
wowii-conjecture40-lean4/
├── WOWII40/                        # Lean 4 + Mathlib proofs against FormalConjecturesUtil
│   ├── GlobalFVS.lean
│   ├── GeneralX.lean
│   ├── CycleBreaking.lean
│   └── ForestTransversal.lean
├── standalone/                     # Zero-dependency Lean 4 formalization
│   └── R2H1_ForbiddenConfigs.lean
├── experiments/                    # Reproducible Python + PySAT diagnostics & counterexamples
│   ├── requirements.txt
│   ├── exp_wowii40.py              # Exact DP / MILP / PySAT invariant solvers
│   ├── verify_lemmas.py            # Verification of Lemma 1 & true-twin refutation
│   ├── verify_new_theorems.py      # Verification of Theorems A, D+, F
│   ├── diag_routes_1_2.py          # Route 1 (CN2 / f=m+1) & Route 2 (FVS Star Condition)
│   ├── test_cycle_break.py         # Alternating-path cycle-breaking benchmarks
│   ├── adversarial_cycle_break.py  # Planted C4 trap & 3-matroid diagnostics
│   ├── test_forest_fr_v4.py        # Multi-edge Rado-FR exchange experiments
│   ├── test_rado_stuck_search.py   # 2,115 adversarial (H, F, T) blocking stress tests
│   ├── diag_gap_AB.py              # Cancellation-Aware Rado & stateless potential (1,340/1,340)
│   ├── falsify_gap_AB.py           # Exact refutations of naive shortest-chain assumptions
│   └── check_subgap_A2_and_B.py    # Tight-pocket & saturated 1-edge pivot checks
├── docs/
│   └── RESEARCH_NOTES.md           # Full chronological research & verification log
├── lean-toolchain                  # leanprover/lean4:v4.33.1
├── lakefile.toml                   # Pinned to google-deepmind/formal-conjectures @ 9097e2f90e66
└── LICENSE                         # Apache-2.0
```

---

## Reproduction & Verification

### 1. Build the Mathlib-Integrated Lean 4 Library
Requires [`elan`](https://github.com/leanprover/elan) (~10 GB disk space for Mathlib `.olean` cache).

```bash
# Option A: Standalone Lake build
lake exe cache get
lake build WOWII40

# Option B: Verify directly inside an existing formal-conjectures checkout (commit 9097e2f90e66)
cd /path/to/formal-conjectures
lake env lean /path/to/wowii-conjecture40-lean4/WOWII40/GlobalFVS.lean
lake env lean /path/to/wowii-conjecture40-lean4/WOWII40/GeneralX.lean
lake env lean /path/to/wowii-conjecture40-lean4/WOWII40/CycleBreaking.lean
lake env lean /path/to/wowii-conjecture40-lean4/WOWII40/ForestTransversal.lean
```

### 2. Verify the Zero-Dependency Standalone File
```bash
lean standalone/R2H1_ForbiddenConfigs.lean
```

### 3. Run Python / PySAT Experiments
```bash
pip install -r experiments/requirements.txt
python experiments/diag_routes_1_2.py
python experiments/diag_gap_AB.py
python experiments/falsify_gap_AB.py
```

---

## Remaining Mathematical Frontier

The full bipartite case of Conjecture 40 (`R1.H1` / `R2.H1`) is reduced to closing the exact 3-matroid intersection gap between `forest_transversal_blocking_unblock_rado` (already proved unconditionally for all $|X|$) and exact degree cap $\Delta \le 2$ ($c(y^*)=1$):
1. Controlling external vertex multiplicity $\Delta\deg(w) \le 1$ via Cancellation-Aware Rado when $T \subsetneq S_0$ (0/6,735 empirical failures);
2. Proving collision-free strict decrease of the lexicographic potential $(\Phi(F), \operatorname{dist}(U_0, B_0), |T_{\text{before } B_0}|)$ when $d(F) \ge 2$ (1,340/1,340 empirical successes).

---

## Methodology & Attribution

- **Problem statement & formal definitions**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Apache-2.0) and [Left to Solve](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture40.conjecture40).
- **Human + AI workflow disclosure**: Mathematical exploration, Python/SAT counterexample testing, and Lean 4 formalization were conducted by [HuiyiCharlotte](https://github.com/huiyicharlotte) in collaboration with AI coding agents (Gemini / Antigravity). Every theorem claimed in this repository is mechanically verified by the Lean 4 kernel with zero `sorry` and no custom axioms.

### Citation

```bibtex
@software{huiyicharlotte_2026_wowii40,
  author       = {HuiyiCharlotte},
  title        = {{Written on the Wall II — Conjecture 40: Dual FVS Star-Condition Framework \& Lean 4 Formalization}},
  year         = 2026,
  publisher    = {Zenodo},
  version      = {v1.0.0},
  doi          = {10.5281/zenodo.24750204},
  url          = {https://doi.org/10.5281/zenodo.24750204}
}
```

---

## 中文简介

本项目针对图论开放猜想 **Written on the Wall II — Conjecture 40**（对任意非平凡连通图 $G$，$\lceil (p(G)+b(G)+1)/2 \rceil \le f(G)$；二分图上等价于 $\ell(G) \ge 2\tau(G)+1$）开展系统研究，全部核心定理均已通过 **Lean 4 内核零 `sorry`、仅标准公理** 机器验证：

- **全局 FVS 星条件 $(\star)$ 与双对偶框架**：证明任意二分图最小反馈点集的双侧交叉图均满足星条件 $(\star)$，并在此基础上对**任意 $|X|$** 同时证出两条对偶 2-拟阵定理——① 全二分图成立 Conjecture 40 的 **2-匹配松弛版**（`WOWII40/GeneralX.lean`）；② 任意 $|X|$ 的**无圈森林横截存在性**、阻塞集 $+1/+2$ 盈余、饱和集即时 1-边枢轴与**任意阻塞集无条件 Rado-枢轴解锁定理**（`WOWII40/ForestTransversal.lean`）。
- **破大圈定理与完整 Conjecture 40 定理**：在官方 `FormalConjecturesUtil` 精确定义下，证明了任意满足 $\operatorname{girth}(G) > 2(\max(|X_0|,|X_1|)-2)$ 的连通二分图均成立 Conjecture 40（直接推出**所有 $\tau(G) \le 3$ 的连通二分图**以及**所有无 $C_4$ 且 $\tau(G) \le 4$ / 均衡 $\tau(G) \le 8$ 的连通二分图**，`WOWII40/CycleBreaking.lean`）。
- **4 条无限族强禁止构型**：在无 Mathlib 依赖的 `standalone/R2H1_ForbiddenConfigs.lean` 中证明了伪孪生界（Theorem A）、相邻 2 度点收缩（Lemma 1）、近支配 2 度点（Theorem D+）及哈密顿紧 Hall 模块收缩（Theorem F，统一排除 $K_{t,t}$、交替 2 度偶环 $C_{2t}$ 与冠图模块）。
- **可复现计算实验**：`experiments/` 包含全部 Python/PySAT 验证与对抗测试脚本，记录了抵消感知 Rado 在 1,340 组势函数下降测试中 100% 收敛（6,735 组对抗测试 0 阻塞）以及两条朴素加强假设的精确反例。
