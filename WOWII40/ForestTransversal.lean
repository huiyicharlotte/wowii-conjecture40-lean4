import FormalConjecturesUtil

/-!
# Forest Transversal & Fürer–Raghavachari Dual Surplus Theorems for Conjecture 40

Reversing the direction from 2-matchings to **acyclic Forest Transversals**, we prove for
**arbitrary `|X|`** (with zero `sorry`, zero warnings, and only standard axioms):

1. `star_cond_forest_transversal` (**General-|X| Forest Transversal Existence**):
   For ANY finite bipartite cross-graph `(X, Y)` satisfying the Star Condition `(*)`
   (`∀ T ⊆ Y, |{x ∈ X : |N_G(x) ∩ (Y \ T)| ≤ 1}| ≤ |T|`), there exists an acyclic
   Forest Transversal `F = {e_x = {u x, v x} ⊆ N_G(x) ∩ Y : x ∈ X}` (proved from scratch
   via shortest-path Rado augmenting-path induction + `(*)`).

2. `forest_transversal_blocking_edge_count` (**Dual +1 / +2 Edge Surplus on Blocking Sets**):
   For ANY Forest Transversal `F`, designated endpoint `yStar ∈ Y` (`cap yStar = 1`,
   `cap y = 2` for `y ≠ yStar`), and nonempty blocking set `T ⊆ Y`
   (`∀ y ∈ T, deg_F(y) ≥ cap y` and `∃ b ∈ T, deg_F(b) > cap b`):
   - `|E_F(T)| ≥ |T| + 1`, and
   - if `yStar ∉ T`, then `|E_F(T)| ≥ |T| + 2`.

3. `forest_transversal_blocking_crossing_exists` (**Dual Crossing-Hyperedge Theorem**):
   Under `(*)`, for ANY Forest Transversal `F` and ANY nonempty blocking set `T ⊆ Y`,
   there ALWAYS exists `x ∈ X` and `w₁, w₂ ∈ N_G(x) ∩ (Y \ T)` lying in **two distinct
   connected components** of `F[Y \ T]`.

4. `forest_transversal_internal_edge_pivot` (**Acyclic 1-Endpoint Pivot on `E_F(T, T)`**):
   For ANY internal edge `e_{x₀} = {u x₀, v x₀} ⊆ T` with a neighbor `w ∈ N_G(x₀) ∩ (Y \ T)`,
   at least one of the 1-endpoint pivots `{u x₀, w}` or `{v x₀, w}` yields a new Forest
   Transversal `F'` with `deg_{F'}(z) ≤ deg_F(z)` for all `z ∈ T`, strict drop on one
   endpoint in `T`, and `deg_{F'}(w) = deg_F(w) + 1`.
-/

open SimpleGraph Finset

namespace WOWII40ForestTransversal

section ForestHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Graph on `α` formed by edges `s(u x, v x)` for `x ∈ S`. -/
def forestGraph (S : Finset α) (u v : α → α) : SimpleGraph α where
  Adj a b := a ≠ b ∧ ∃ x ∈ S, s(a, b) = s(u x, v x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨x, hx, he⟩ := h.2; ⟨x, hx, by rwa [Sym2.eq_swap]⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelForestGraph (S : Finset α) (u v : α → α) :
    DecidableRel (forestGraph S u v).Adj := by
  intro a b; unfold forestGraph; infer_instance

/-- A partial Forest Transversal on `S ⊆ X`: each `x ∈ S` picks a distinct pair
    `{u x, v x} ⊆ N_G(x) ∩ Y` such that `forestGraph S u v` is acyclic. -/
structure IsForestTransversal (G : SimpleGraph α) (X Y S : Finset α) (u v : α → α) : Prop where
  sub : S ⊆ X
  u_mem : ∀ x ∈ S, u x ∈ Y
  v_mem : ∀ x ∈ S, v x ∈ Y
  uv_ne : ∀ x ∈ S, u x ≠ v x
  adj_u : ∀ x ∈ S, G.Adj x (u x)
  adj_v : ∀ x ∈ S, G.Adj x (v x)
  edge_inj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, s(u x₁, v x₁) = s(u x₂, v x₂) → x₁ = x₂
  acyc : (forestGraph S u v).IsAcyclic

omit [Fintype α] [DecidableEq α] in
lemma forestGraph_adj_iff (S : Finset α) (u v : α → α) (a b : α) :
    (forestGraph S u v).Adj a b ↔ a ≠ b ∧ ∃ x ∈ S, s(a, b) = s(u x, v x) := Iff.rfl

omit [Fintype α] [DecidableEq α] in
lemma forestGraph_mono {S₁ S₂ : Finset α} (hsub : S₁ ⊆ S₂) (u v : α → α) :
    forestGraph S₁ u v ≤ forestGraph S₂ u v := by
  intro a b ⟨hne, x, hx, he⟩
  exact ⟨hne, x, hsub hx, he⟩

omit [Fintype α] [DecidableEq α] in
lemma forestGraph_edge_mem {S : Finset α} {u v : α → α} {x : α} (hx : x ∈ S)
    (hne : u x ≠ v x) : (forestGraph S u v).Adj (u x) (v x) :=
  ⟨hne, x, hx, rfl⟩

omit [Fintype α] [DecidableEq α] in
lemma isAcyclic_mono {H₁ H₂ : SimpleGraph α} (hle : H₁ ≤ H₂) (hH₂ : H₂.IsAcyclic) :
    H₁.IsAcyclic := by
  intro a p hp
  have h3 := hp.three_le_length
  exact hH₂ (p.map (Hom.ofLE hle)) (by
    rw [Walk.isCycle_def] at hp ⊢
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · rw [Walk.edges_map]; exact hp.1.1.map (Sym2.map.injective Function.injective_id)
    · intro hnil
      have hlen : (p.map (Hom.ofLE hle)).length = 0 := by rw [hnil]; rfl
      rw [Walk.length_map] at hlen; omega
    · rw [Walk.support_map]; simpa using hp.2.2)

omit [Fintype α] [DecidableEq α] in
lemma isAcyclic_erase_edge {H : SimpleGraph α} (hH : H.IsAcyclic) (e : Sym2 α) :
    (H.deleteEdges {e}).IsAcyclic :=
  isAcyclic_mono (SimpleGraph.deleteEdges_le _) hH

omit [Fintype α] in
/-- Adding a single edge `s(a, b)` between two unreachable vertices of an acyclic graph
    preserves acyclicity. -/
lemma isAcyclic_add_edge {H : SimpleGraph α} (hH : H.IsAcyclic) {a b : α}
    (hnot : ¬ H.Reachable a b) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsAcyclic := by
  set H' := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  intro v p hp
  by_cases hmem : s(a, b) ∈ p.edges
  · have walk_in_H : ∀ {x y : α} (w : H'.Walk x y), s(a, b) ∉ w.edges → H.Reachable x y := by
      intro x y w hw
      induction w with
      | nil => exact Reachable.refl _
      | @cons x z y hadj rest ih =>
        have h1 : s(x, z) ≠ s(a, b) := fun heq => hw (by simp [Walk.edges_cons, heq])
        have h2 : s(a, b) ∉ rest.edges := fun h => hw (by simp [Walk.edges_cons, h])
        have hadjH : H.Adj x z := by
          rcases hadj with hHadj | hfrom
          · exact hHadj
          · exfalso
            simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hfrom
            exact h1 hfrom.1
        exact (Adj.reachable hadjH).trans (ih h2)
    have hsplit : ∀ {x y : α} (w : H'.Walk x y), w.edges.Nodup → s(a, b) ∈ w.edges →
        (H.Reachable x a ∧ H.Reachable b y) ∨ (H.Reachable x b ∧ H.Reachable a y) := by
      intro x y w hnd_w hmem_w
      induction w with
      | nil => simp at hmem_w
      | @cons x z y hadj rest ih =>
        rw [Walk.edges_cons, List.nodup_cons] at hnd_w
        rw [Walk.edges_cons, List.mem_cons] at hmem_w
        rcases hmem_w with heq | hrest
        · have hzy : H.Reachable z y := walk_in_H rest (heq ▸ hnd_w.1)
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨Reachable.refl _, hzy⟩
          · exact Or.inr ⟨Reachable.refl _, hzy⟩
        · have hnot_head : s(x, z) ≠ s(a, b) := fun h => hnd_w.1 (h ▸ hrest)
          have hxz : H.Adj x z := by
            rcases hadj with hHadj | hfrom
            · exact hHadj
            · exfalso
              simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hfrom
              exact hnot_head hfrom.1
          rcases ih hnd_w.2 hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(Adj.reachable hxz).trans h1, h2⟩
          · exact Or.inr ⟨(Adj.reachable hxz).trans h1, h2⟩
    rcases hsplit p hp.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h2.trans h1).symm
    · exact hnot (h2.trans h1)
  · have liftWalk : ∀ {x y : α} (w : H'.Walk x y), s(a, b) ∉ w.edges →
        ∃ wH : H.Walk x y, wH.map (Hom.ofLE (le_sup_left : H ≤ H')) = w := by
      intro x y w hw
      induction w with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x z y hadj rest ih =>
        have h1 : s(x, z) ≠ s(a, b) := fun heq => hw (by simp [Walk.edges_cons, heq])
        have h2 : s(a, b) ∉ rest.edges := fun h => hw (by simp [Walk.edges_cons, h])
        have hadjH : H.Adj x z := by
          rcases hadj with hHadj | hfrom
          · exact hHadj
          · exfalso
            simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hfrom
            exact h1 hfrom.1
        obtain ⟨wH, hwH⟩ := ih h2
        exact ⟨.cons hadjH wH, by simp [Walk.map_cons, hwH]⟩
    obtain ⟨pH, hpH⟩ := liftWalk p hmem
    exact hH pH (Walk.IsCycle.of_map (hpH ▸ hp))

omit [Fintype α] in
/-- Forest edge-component identity on a Finset `Y`:
    if `H` is acyclic and every edge of `H` has both endpoints in `Y`,
    then `|E(H)| + #components(H[Y]) = |Y|`. -/
lemma acyclic_card_edges_add_components {Y : Finset α} (S : Finset α) (u v : α → α)
    (hu : ∀ x ∈ S, u x ∈ Y) (hv : ∀ x ∈ S, v x ∈ Y)
    (hne : ∀ x ∈ S, u x ≠ v x)
    (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, s(u x₁, v x₁) = s(u x₂, v x₂) → x₁ = x₂)
    (hacyc : (forestGraph S u v).IsAcyclic) :
    S.card + Fintype.card ((forestGraph S u v).induce (Y : Set α)).ConnectedComponent = Y.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_add]
    set H0 := (forestGraph (∅ : Finset α) u v).induce (Y : Set α)
    have hbij0 : Function.Bijective (H0.connectedComponentMk) := by
      constructor
      · intro a b h
        obtain ⟨w⟩ := ConnectedComponent.exact h
        cases w with
        | nil => rfl
        | cons hadj _ =>
          obtain ⟨_, x, hx, _⟩ := hadj
          exact False.elim (Finset.notMem_empty _ hx)
      · intro c
        exact ConnectedComponent.ind (fun y => ⟨y, rfl⟩) c
    rw [← Fintype.card_of_bijective hbij0]
    exact Fintype.card_coe Y
  | @insert x₀ S' hx₀ ih =>
    have hu' : ∀ x ∈ S', u x ∈ Y := fun x hx => hu x (Finset.mem_insert_of_mem hx)
    have hv' : ∀ x ∈ S', v x ∈ Y := fun x hx => hv x (Finset.mem_insert_of_mem hx)
    have hne' : ∀ x ∈ S', u x ≠ v x := fun x hx => hne x (Finset.mem_insert_of_mem hx)
    have hinj' : ∀ x₁ ∈ S', ∀ x₂ ∈ S', s(u x₁, v x₁) = s(u x₂, v x₂) → x₁ = x₂ :=
      fun x₁ h1 x₂ h2 => hinj x₁ (Finset.mem_insert_of_mem h1) x₂ (Finset.mem_insert_of_mem h2)
    have hle : forestGraph S' u v ≤ forestGraph (insert x₀ S') u v :=
      forestGraph_mono (Finset.subset_insert x₀ S') u v
    have hacyc' : (forestGraph S' u v).IsAcyclic := isAcyclic_mono hle hacyc
    have h_ih := ih hu' hv' hne' hinj' hacyc'
    rw [Finset.card_insert_of_notMem hx₀]
    set H' := (forestGraph S' u v).induce (Y : Set α)
    set H := (forestGraph (insert x₀ S') u v).induce (Y : Set α)
    set a : { y // y ∈ (Y : Set α) } := ⟨u x₀, hu x₀ (Finset.mem_insert_self _ _)⟩
    set b : { y // y ∈ (Y : Set α) } := ⟨v x₀, hv x₀ (Finset.mem_insert_self _ _)⟩
    have hnot_reach : ¬ H'.Reachable a b := by
      intro ⟨w⟩
      let w0 : (forestGraph S' u v).Walk (u x₀) (v x₀) := w.map (Embedding.induce (Y : Set α)).toHom
      let w1 : (forestGraph (insert x₀ S') u v).Walk (u x₀) (v x₀) := w0.map (Hom.ofLE hle)
      have hnot_e : s(u x₀, v x₀) ∉ w1.edges := by
        intro hmem
        rw [Walk.edges_map, List.mem_map] at hmem
        obtain ⟨e, he, heq⟩ := hmem
        have he_eq : e = s(u x₀, v x₀) := by simpa using heq
        rw [he_eq] at he
        have hadj : (forestGraph S' u v).Adj (u x₀) (v x₀) := w0.adj_of_mem_edges he
        obtain ⟨_, x₁, hx₁, hseq⟩ := hadj
        have : x₀ = x₁ := hinj x₀ (Finset.mem_insert_self _ _) x₁ (Finset.mem_insert_of_mem hx₁) hseq
        exact hx₀ (this ▸ hx₁)
      let p1 := w1.toPath
      have hp1_not : s(u x₀, v x₀) ∉ p1.1.edges := fun h => hnot_e (Walk.edges_toPath_subset_edges w1 h)
      have hadj_ba : (forestGraph (insert x₀ S') u v).Adj (v x₀) (u x₀) :=
        (forestGraph_edge_mem (Finset.mem_insert_self _ _) (hne x₀ (Finset.mem_insert_self _ _))).symm
      have hcyc : (Walk.cons hadj_ba p1.1).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨p1.2, ?_⟩
        intro hmem
        exact hp1_not (by rwa [Sym2.eq_swap] at hmem)
      exact hacyc _ hcyc
    have hcomp_eq : Fintype.card H.ConnectedComponent + 1 = Fintype.card H'.ConnectedComponent := by
      have hle_ind : H' ≤ H := fun x y hxy => hle hxy
      let f : H'.ConnectedComponent → H.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hle_ind)
      have hf_surj : Function.Surjective f := fun c =>
        ConnectedComponent.ind (fun y => ⟨H'.connectedComponentMk y, rfl⟩) c
      have hca_ne_cb : H'.connectedComponentMk a ≠ H'.connectedComponentMk b := by
        intro h; exact hnot_reach (ConnectedComponent.exact h)
      have hf_eq : f (H'.connectedComponentMk a) = f (H'.connectedComponentMk b) := by
        apply ConnectedComponent.sound
        exact Adj.reachable (forestGraph_edge_mem (Finset.mem_insert_self _ _) (hne x₀ (Finset.mem_insert_self _ _)))
      have hf_fiber : ∀ c₁ c₂ : H'.ConnectedComponent, f c₁ = f c₂ ↔
          c₁ = c₂ ∨ (c₁ = H'.connectedComponentMk a ∧ c₂ = H'.connectedComponentMk b) ∨
                    (c₁ = H'.connectedComponentMk b ∧ c₂ = H'.connectedComponentMk a) := by
        intro c₁ c₂
        constructor
        · intro hfeq
          refine ConnectedComponent.ind₂ (fun x y hxy => ?_) c₁ c₂ hfeq
          have hr : H.Reachable x y := ConnectedComponent.exact hxy
          obtain ⟨w⟩ := hr
          have walk_H' : ∀ {p q : { y // y ∈ (Y : Set α) }} (ww : H.Walk p q),
              s(a, b) ∉ ww.edges → H'.Reachable p q := by
            intro p q ww hww
            induction ww with
            | nil => exact Reachable.refl _
            | @cons p z q hadj rest ihw =>
              have h1 : s(p, z) ≠ s(a, b) := fun h => hww (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inl h.symm)
              have h2 : s(a, b) ∉ rest.edges := fun h => hww (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inr h)
              have hadj' : H'.Adj p z := by
                obtain ⟨hne_pz, x₁, hx₁, hseq⟩ := hadj
                rcases Finset.mem_insert.mp hx₁ with rfl | hx₁'
                · exfalso; apply h1
                  rw [Sym2.eq_iff] at hseq ⊢
                  rcases hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                  · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
                · exact ⟨hne_pz, x₁, hx₁', hseq⟩
              exact (Adj.reachable hadj').trans (ihw h2)
          let wp := w.toPath
          by_cases huse2 : s(a, b) ∈ wp.1.edges
          · have hnd := wp.2.edges_nodup
            have hsplit : ∀ {p q : { y // y ∈ (Y : Set α) }} (ww : H.Walk p q),
                ww.edges.Nodup → s(a, b) ∈ ww.edges →
                (H'.Reachable p a ∧ H'.Reachable b q) ∨ (H'.Reachable p b ∧ H'.Reachable a q) := by
              intro p q ww hnd_w hmem_w
              induction ww with
              | nil => simp at hmem_w
              | @cons p z q hadj rest ihw =>
                rw [Walk.edges_cons, List.nodup_cons] at hnd_w
                rw [Walk.edges_cons, List.mem_cons] at hmem_w
                rcases hmem_w with heq | hrest
                · have hzq := walk_H' rest (heq ▸ hnd_w.1)
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨Reachable.refl _, hzq⟩
                  · exact Or.inr ⟨Reachable.refl _, hzq⟩
                · have hnot_head : s(p, z) ≠ s(a, b) := fun h => hnd_w.1 (h ▸ hrest)
                  have hadj' : H'.Adj p z := by
                    obtain ⟨hne_pz, x₁, hx₁, hseq⟩ := hadj
                    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁'
                    · exfalso; apply hnot_head
                      rw [Sym2.eq_iff] at hseq ⊢
                      rcases hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
                    · exact ⟨hne_pz, x₁, hx₁', hseq⟩
                  rcases ihw hnd_w.2 hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨(Adj.reachable hadj').trans h1, h2⟩
                  · exact Or.inr ⟨(Adj.reachable hadj').trans h1, h2⟩
            rcases hsplit wp.1 hnd huse2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨ConnectedComponent.sound h1, ConnectedComponent.sound h2.symm⟩)
            · exact Or.inr (Or.inr ⟨ConnectedComponent.sound h1, ConnectedComponent.sound h2.symm⟩)
          · exact Or.inl (ConnectedComponent.sound (walk_H' wp.1 huse2))
        · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact hf_eq
          · exact hf_eq.symm
      have hbij : Function.Bijective (fun c : { c : H'.ConnectedComponent // c ≠ H'.connectedComponentMk b } => f c.1) := by
        constructor
        · rintro ⟨c₁, h1⟩ ⟨c₂, h2⟩ hfeq
          apply Subtype.ext
          rcases (hf_fiber c₁ c₂).mp hfeq with heq | ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact heq
          · exact absurd rfl h2
          · exact absurd rfl h1
        · intro d
          obtain ⟨c, rfl⟩ := hf_surj d
          by_cases hcb : c = H'.connectedComponentMk b
          · exact ⟨⟨H'.connectedComponentMk a, hca_ne_cb⟩, hcb ▸ hf_eq⟩
          · exact ⟨⟨c, hcb⟩, rfl⟩
      have hcard_sub := Fintype.card_of_bijective hbij
      have hcard1 : Fintype.card { x : H'.ConnectedComponent // x = H'.connectedComponentMk b } = 1 :=
        Fintype.card_unique
      rw [Fintype.card_subtype_compl, hcard1] at hcard_sub
      have hpos : 1 ≤ Fintype.card H'.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨H'.connectedComponentMk a⟩
      omega
    dsimp only [H, H'] at hcomp_eq
    omega

omit [Fintype α] in
/-- Consequence: any acyclic forest on `Y` has at most `Y.card - 1` edges (when `Y.Nonempty`). -/
lemma acyclic_card_edges_le {Y : Finset α} (hY : Y.Nonempty) (S : Finset α) (u v : α → α)
    (hu : ∀ x ∈ S, u x ∈ Y) (hv : ∀ x ∈ S, v x ∈ Y)
    (hne : ∀ x ∈ S, u x ≠ v x)
    (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, s(u x₁, v x₁) = s(u x₂, v x₂) → x₁ = x₂)
    (hacyc : (forestGraph S u v).IsAcyclic) :
    S.card + 1 ≤ Y.card := by
  have hid := acyclic_card_edges_add_components S u v hu hv hne hinj hacyc
  obtain ⟨y₀, hy₀⟩ := hY
  have hpos : 1 ≤ Fintype.card ((forestGraph S u v).induce (Y : Set α)).ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨((forestGraph S u v).induce (Y : Set α)).connectedComponentMk ⟨y₀, hy₀⟩⟩
  omega

omit [Fintype α] in
/-- Pick one representative per connected component of `(forestGraph S u v).induce Y`. -/
lemma exists_component_reps {Y : Finset α} (S : Finset α) (u v : α → α)
    (hu : ∀ x ∈ S, u x ∈ Y) (hv : ∀ x ∈ S, v x ∈ Y)
    (hne : ∀ x ∈ S, u x ≠ v x)
    (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, s(u x₁, v x₁) = s(u x₂, v x₂) → x₁ = x₂)
    (hacyc : (forestGraph S u v).IsAcyclic) :
    ∃ reps : Finset α, reps ⊆ Y ∧ S.card + reps.card = Y.card ∧
      ∀ y₁ ∈ reps, ∀ y₂ ∈ reps, y₁ ≠ y₂ → ¬ (forestGraph S u v).Reachable y₁ y₂ := by
  classical
  set H := (forestGraph S u v).induce (Y : Set α)
  let repSub : H.ConnectedComponent → { y // y ∈ (Y : Set α) } :=
    fun c => Classical.choose c.exists_rep
  have hrepSub_spec : ∀ c : H.ConnectedComponent, H.connectedComponentMk (repSub c) = c :=
    fun c => Classical.choose_spec c.exists_rep
  let repFn : H.ConnectedComponent → α := fun c => (repSub c).1
  have hrep_inj : Function.Injective repFn := by
    intro c₁ c₂ heq
    have hsub : repSub c₁ = repSub c₂ := Subtype.ext heq
    rw [← hrepSub_spec c₁, ← hrepSub_spec c₂, hsub]
  refine ⟨Finset.univ.image repFn, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
    exact (repSub c).2
  · rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ]
    exact acyclic_card_edges_add_components S u v hu hv hne hinj hacyc
  · intro y₁ hy₁ y₂ hy₂ hne12 hreach
    rcases Finset.mem_image.mp hy₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨c₂, _, rfl⟩
    obtain ⟨w⟩ := hreach
    have hstay_gen : ∀ {a b : α} (ww : (forestGraph S u v).Walk a b),
        a ∈ Y → ∀ z ∈ ww.support, z ∈ (Y : Set α) := by
      intro a b ww haY z hz
      induction ww with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ haY
      | @cons a r b hadj rest ihw =>
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hrest
        · exact haY
        · obtain ⟨_, x, hx, hseq⟩ := hadj
          have hrY : r ∈ Y := by
            rw [Sym2.eq_iff] at hseq
            rcases hseq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hv x hx
            · exact hu x hx
          exact ihw hrY hrest
    have hstay : ∀ z ∈ w.support, z ∈ (Y : Set α) := hstay_gen w (repSub c₁).2
    let wH : H.Walk (repSub c₁) (repSub c₂) := w.induce (Y : Set α) hstay
    have heq_c : c₁ = c₂ := by
      rw [← hrepSub_spec c₁, ← hrepSub_spec c₂]
      exact ConnectedComponent.sound ⟨wH⟩
    exact hne12 (by rw [heq_c])

end ForestHelpers

section StarCondForestTransversal

variable {α : Type*} [Fintype α] [DecidableEq α]

def SatisfiesStarCond (G : SimpleGraph α) [DecidableRel G.Adj] (X Y : Finset α) : Prop :=
  ∀ T ⊆ Y, (X.filter fun x => ((Y \ T).filter fun y => G.Adj x y).card ≤ 1).card ≤ T.card

omit [Fintype α] in
/-- Helper: removing one edge `x₀ ∈ S` from `forestGraph S u v` is `deleteEdges {s(u x₀, v x₀)}`. -/
private lemma forestGraph_erase_eq_deleteEdges {S : Finset α} {u v : α → α} {x₀ : α}
    (hx₀ : x₀ ∈ S) (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, s(u x₁, v x₁) = s(u x₂, v x₂) → x₁ = x₂) :
    forestGraph (S.erase x₀) u v = (forestGraph S u v).deleteEdges {s(u x₀, v x₀)} := by
  ext a b
  simp only [forestGraph_adj_iff, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, x, hx, hseq⟩
    refine ⟨⟨hne, x, Finset.mem_of_mem_erase hx, hseq⟩, ?_⟩
    intro heq
    have := hinj x (Finset.mem_of_mem_erase hx) x₀ hx₀ (hseq.symm.trans heq)
    exact (Finset.mem_erase.mp hx).1 this
  · rintro ⟨⟨hne, x, hx, hseq⟩, hne_e⟩
    refine ⟨hne, x, Finset.mem_erase.mpr ⟨?_, hx⟩, hseq⟩
    rintro rfl
    exact hne_e hseq

omit [Fintype α] in
/-- Helper: inserting `x₀` into `forestGraph S u v` is `⊔ fromEdgeSet {s(u x₀, v x₀)}`. -/
private lemma forestGraph_insert_eq_sup {S : Finset α} {u v : α → α} {x₀ : α} :
    forestGraph (insert x₀ S) u v =
      forestGraph S u v ⊔ SimpleGraph.fromEdgeSet {s(u x₀, v x₀)} := by
  ext a b
  simp only [forestGraph_adj_iff, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, x, hx, hseq⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Or.inr ⟨hseq, hne⟩
    · exact Or.inl ⟨hne, x, hx', hseq⟩
  · rintro (⟨hne, x, hx, hseq⟩ | ⟨hseq, hne⟩)
    · exact ⟨hne, x, Finset.mem_insert_of_mem hx, hseq⟩
    · exact ⟨hne, x₀, Finset.mem_insert_self _ _, hseq⟩

omit [Fintype α] in
/-- Unique path in an acyclic graph: if `e` is on the path between `a` and `b`,
    then `a` and `b` are NOT reachable after deleting `e`. -/
private lemma not_reachable_deleteEdges_of_mem_path {H : SimpleGraph α} (hH : H.IsAcyclic)
    {a b : α} (p : H.Path a b) {e : Sym2 α} (he : e ∈ p.1.edges) :
    ¬ (H.deleteEdges {e}).Reachable a b := by
  intro ⟨w⟩
  let wH : H.Walk a b := w.map (Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hwH_not : e ∉ wH.edges := by
    intro hm
    rw [Walk.edges_map, List.mem_map] at hm
    obtain ⟨e', he', heq⟩ := hm
    have he'_eq : e' = e := by simpa using heq
    rw [he'_eq] at he'
    induction e using Sym2.ind with
    | _ p1 p2 =>
      have hadj := Walk.adj_of_mem_edges w he'
      simp [SimpleGraph.deleteEdges_adj] at hadj
  have hpath_eq : wH.toPath = p := (hH.subsingleton_path a b).elim wH.toPath p
  have he_in : e ∈ wH.toPath.1.edges := hpath_eq ▸ he
  exact hwH_not (Walk.edges_toPath_subset_edges wH he_in)

omit [Fintype α] in
/-- Swapping `e_{xk}` to `(w₁, w₂)` (where `¬ F.Reachable w₁ w₂`) keeps `F` acyclic,
    disconnects any pair `(a, b)` whose unique `F`-path used `e_{xk}`,
    and preserves any path avoiding `e_{xk}`! -/
private lemma swap_last_preserves_acyc_and_disconnects
    {G : SimpleGraph α} {X Y S : Finset α} {u v : α → α}
    (hFT : IsForestTransversal G X Y S u v)
    {xk : α} (hxk : xk ∈ S) {w₁ w₂ : α}
    (hw₁Y : w₁ ∈ Y) (hw₂Y : w₂ ∈ Y) (hwne : w₁ ≠ w₂)
    (hw₁adj : G.Adj xk w₁) (hw₂adj : G.Adj xk w₂)
    (hnot : ¬ (forestGraph S u v).Reachable w₁ w₂) :
    let u' := Function.update u xk w₁
    let v' := Function.update v xk w₂
    IsForestTransversal G X Y S u' v' ∧
      (∀ {a b : α} (p : (forestGraph S u v).Path a b),
        s(u xk, v xk) ∈ p.1.edges → ¬ (forestGraph S u' v').Reachable a b) ∧
      (∀ {a b : α} (p : (forestGraph S u v).Path a b),
        s(u xk, v xk) ∉ p.1.edges →
          ∃ p' : (forestGraph S u' v').Path a b, p'.1.edges = p.1.edges) := by
  intro u' v'
  set F := forestGraph S u v
  set Fdel := forestGraph (S.erase xk) u v
  have hFdel_eq : Fdel = F.deleteEdges {s(u xk, v xk)} :=
    forestGraph_erase_eq_deleteEdges hxk hFT.edge_inj
  have hFdel_acyc : Fdel.IsAcyclic := hFdel_eq ▸ isAcyclic_erase_edge hFT.acyc _
  have hFdel_le : Fdel ≤ F := forestGraph_mono (Finset.erase_subset _ _) u v
  have hnot_del : ¬ Fdel.Reachable w₁ w₂ := fun hr => hnot (hr.mono hFdel_le)
  have hF'_eq : forestGraph S u' v' = Fdel ⊔ SimpleGraph.fromEdgeSet {s(w₁, w₂)} := by
    have hS_eq : insert xk (S.erase xk) = S := Finset.insert_erase hxk
    have hFdel_u'v' : forestGraph (S.erase xk) u' v' = Fdel := by
      ext a b
      simp only [Fdel, forestGraph_adj_iff]
      constructor
      · rintro ⟨hne, x, hx, hseq⟩
        have hxxk : x ≠ xk := (Finset.mem_erase.mp hx).1
        exact ⟨hne, x, hx, by simpa [u', v', hxxk] using hseq⟩
      · rintro ⟨hne, x, hx, hseq⟩
        have hxxk : x ≠ xk := (Finset.mem_erase.mp hx).1
        exact ⟨hne, x, hx, by simpa [u', v', hxxk] using hseq⟩
    rw [← hS_eq, forestGraph_insert_eq_sup, hFdel_u'v']
    simp [u', v']
  have hF'_acyc : (forestGraph S u' v').IsAcyclic :=
    hF'_eq ▸ isAcyclic_add_edge hFdel_acyc hnot_del
  have hFT' : IsForestTransversal G X Y S u' v' :=
    { sub := hFT.sub
      u_mem := fun x hx => by
        by_cases h : x = xk
        · subst h; simpa [u'] using hw₁Y
        · simpa [u', h] using hFT.u_mem x hx
      v_mem := fun x hx => by
        by_cases h : x = xk
        · subst h; simpa [v'] using hw₂Y
        · simpa [v', h] using hFT.v_mem x hx
      uv_ne := fun x hx => by
        by_cases h : x = xk
        · subst h; simpa [u', v'] using hwne
        · simpa [u', v', h] using hFT.uv_ne x hx
      adj_u := fun x hx => by
        by_cases h : x = xk
        · subst h; simpa [u'] using hw₁adj
        · simpa [u', h] using hFT.adj_u x hx
      adj_v := fun x hx => by
        by_cases h : x = xk
        · subst h; simpa [v'] using hw₂adj
        · simpa [v', h] using hFT.adj_v x hx
      edge_inj := fun x₁ h1 x₂ h2 hseq => by
        by_cases h1k : x₁ = xk <;> by_cases h2k : x₂ = xk
        · exact h1k.trans h2k.symm
        · exfalso; subst h1k
          simp only [u', v', Function.update_self, Function.update_of_ne h2k] at hseq
          have hadj : F.Adj w₁ w₂ := ⟨hwne, x₂, h2, hseq⟩
          exact hnot (Adj.reachable hadj)
        · exfalso; subst h2k
          simp only [u', v', Function.update_self, Function.update_of_ne h1k] at hseq
          have hadj : F.Adj w₁ w₂ := ⟨hwne, x₁, h1, hseq.symm⟩
          exact hnot (Adj.reachable hadj)
        · simp only [u', v', Function.update_of_ne h1k, Function.update_of_ne h2k] at hseq
          exact hFT.edge_inj x₁ h1 x₂ h2 hseq
      acyc := hF'_acyc }
  refine ⟨hFT', ?_, ?_⟩
  · intro a b p hmem hr'
    have hnot_ab_del : ¬ Fdel.Reachable a b :=
      hFdel_eq ▸ not_reachable_deleteEdges_of_mem_path hFT.acyc p hmem
    rw [hF'_eq] at hr'
    obtain ⟨w⟩ := hr'
    have walk_Fdel : ∀ {p1 p2 : α} (ww : (Fdel ⊔ SimpleGraph.fromEdgeSet {s(w₁, w₂)}).Walk p1 p2),
        s(w₁, w₂) ∉ ww.edges → Fdel.Reachable p1 p2 := by
      intro p1 p2 ww hww
      induction ww with
      | nil => exact Reachable.refl _
      | @cons p1 z p2 hadj rest ihw =>
        have h1 : s(p1, z) ≠ s(w₁, w₂) := fun h => hww (by simp [Walk.edges_cons, h])
        have h2 : s(w₁, w₂) ∉ rest.edges := fun h => hww (by simp [Walk.edges_cons, h])
        have hadj_d : Fdel.Adj p1 z := by
          rcases hadj with hd | hf
          · exact hd
          · exfalso; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hf
            exact h1 hf.1
        exact (Adj.reachable hadj_d).trans (ihw h2)
    let wp := w.toPath
    by_cases huse : s(w₁, w₂) ∈ wp.1.edges
    · have hnd := wp.2.edges_nodup
      have hsplit : ∀ {p1 p2 : α} (ww : (Fdel ⊔ SimpleGraph.fromEdgeSet {s(w₁, w₂)}).Walk p1 p2),
          ww.edges.Nodup → s(w₁, w₂) ∈ ww.edges →
          (Fdel.Reachable p1 w₁ ∧ Fdel.Reachable w₂ p2) ∨
          (Fdel.Reachable p1 w₂ ∧ Fdel.Reachable w₁ p2) := by
        intro p1 p2 ww hnd_w hmem_w
        induction ww with
        | nil => simp at hmem_w
        | @cons p1 z p2 hadj rest ihw =>
          rw [Walk.edges_cons, List.nodup_cons] at hnd_w
          rw [Walk.edges_cons, List.mem_cons] at hmem_w
          rcases hmem_w with heq | hrest
          · have hzp2 := walk_Fdel rest (fun hm => hnd_w.1 (Eq.mp (congrArg (· ∈ rest.edges) heq) hm))
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨Reachable.refl _, hzp2⟩
            · exact Or.inr ⟨Reachable.refl _, hzp2⟩
          · have hnot_h : s(p1, z) ≠ s(w₁, w₂) := fun h => hnd_w.1 (by rwa [h])
            have hadj_d : Fdel.Adj p1 z := by
              rcases hadj with hd | hf
              · exact hd
              · exfalso; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hf
                exact hnot_h hf.1
            rcases ihw hnd_w.2 hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(Adj.reachable hadj_d).trans h1, h2⟩
            · exact Or.inr ⟨(Adj.reachable hadj_d).trans h1, h2⟩
      rcases hsplit wp.1 hnd huse with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot (((h1.mono hFdel_le).symm.trans ⟨p.1⟩).trans (h2.mono hFdel_le).symm)
      · exact hnot (((h2.mono hFdel_le).trans ⟨p.1.reverse⟩).trans (h1.mono hFdel_le))
    · exact hnot_ab_del (walk_Fdel wp.1 huse)
  · intro a b p hnot_mem
    have hlift : ∀ {p1 p2 : α} (ww : F.Walk p1 p2), s(u xk, v xk) ∉ ww.edges →
        ∃ ww' : Fdel.Walk p1 p2, ww'.map (Hom.ofLE hFdel_le) = ww := by
      intro p1 p2 ww hww
      induction ww with
      | nil => exact ⟨.nil, rfl⟩
      | @cons p1 z p2 hadj rest ihw =>
        have h1 : s(p1, z) ≠ s(u xk, v xk) := fun h => hww (by simp [Walk.edges_cons, h])
        have h2 : s(u xk, v xk) ∉ rest.edges := fun h => hww (by simp [Walk.edges_cons, h])
        have hadj_d : Fdel.Adj p1 z := by
          rw [hFdel_eq, SimpleGraph.deleteEdges_adj]
          exact ⟨hadj, h1⟩
        obtain ⟨ww', hww'⟩ := ihw h2
        exact ⟨.cons hadj_d ww', by simp [Walk.map_cons, hww']⟩
    obtain ⟨wdel, hwdel⟩ := hlift p.1 hnot_mem
    have hFdel_le' : Fdel ≤ forestGraph S u' v' := hF'_eq ▸ le_sup_left
    let w' : (forestGraph S u' v').Walk a b := wdel.map (Hom.ofLE hFdel_le')
    have h1 : w'.edges = wdel.edges := by simp [w', Walk.edges_map]
    have h2 : p.1.edges = wdel.edges := by rw [← hwdel]; simp [Walk.edges_map]
    have hsup : w'.support = p.1.support := by
      have hs1 : w'.support = wdel.support := by simp [w', Walk.support_map]
      have hs2 : p.1.support = wdel.support := by rw [← hwdel]; simp [Walk.support_map]
      exact hs1.trans hs2.symm
    have hw'_path : w'.IsPath :=
      ⟨⟨by rw [h1, ← h2]; exact p.2.edges_nodup⟩, by rw [hsup]; exact p.2.support_nodup⟩
    exact ⟨⟨w', hw'_path⟩, h1.trans h2.symm⟩

/-- Inductive Rado exchange chain of length `k` from `x ∈ X` to an escape edge `(w₁, w₂)`. -/
inductive RadoChain (G : SimpleGraph α) (X Y S : Finset α) (u v : α → α) :
    ℕ → α → Prop where
  | zero (x : α) (hx : x ∈ X) (w₁ w₂ : α)
      (hw₁ : w₁ ∈ Y) (hw₂ : w₂ ∈ Y) (hne : w₁ ≠ w₂)
      (h1 : G.Adj x w₁) (h2 : G.Adj x w₂)
      (hnot : ¬ (forestGraph S u v).Reachable w₁ w₂) :
      RadoChain G X Y S u v 0 x
  | step {k : ℕ} (x x' : α) (hx : x ∈ X) (hx' : x' ∈ S)
      (w₁ w₂ : α) (hw₁ : w₁ ∈ Y) (hw₂ : w₂ ∈ Y) (hne : w₁ ≠ w₂)
      (h1 : G.Adj x w₁) (h2 : G.Adj x w₂)
      (p : (forestGraph S u v).Path w₁ w₂)
      (hmem : s(u x', v x') ∈ p.1.edges)
      (tail : RadoChain G X Y S u v k x') :
      RadoChain G X Y S u v (k + 1) x

omit [Fintype α] in
/-- A minimal-length `RadoChain` starting at `x₀ ∈ X \ S` augments `S` to `insert x₀ S`! -/
private lemma augment_of_radoChain {G : SimpleGraph α} {X Y S : Finset α}
    {x₀ : α} (hx₀X : x₀ ∈ X) (hx₀S : x₀ ∉ S) :
    ∀ (k : ℕ) (u v : α → α),
      IsForestTransversal G X Y S u v →
      RadoChain G X Y S u v k x₀ →
      (∀ j < k, ¬ RadoChain G X Y S u v j x₀) →
      ∃ u' v' : α → α, IsForestTransversal G X Y (insert x₀ S) u' v' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u v hFT hchain hmin
    cases hchain with
    | zero _ _ w₁ w₂ hw₁ hw₂ hne h1 h2 hnot =>
      set u' := Function.update u x₀ w₁
      set v' := Function.update v x₀ w₂
      refine ⟨u', v', ?_⟩
      have hF_eq : forestGraph S u' v' = forestGraph S u v := by
        ext a b; simp only [forestGraph_adj_iff]
        constructor
        · rintro ⟨h, x, hx, hs⟩
          have hne_x : x ≠ x₀ := fun heq => hx₀S (heq ▸ hx)
          exact ⟨h, x, hx, by simpa [u', v', hne_x] using hs⟩
        · rintro ⟨h, x, hx, hs⟩
          have hne_x : x ≠ x₀ := fun heq => hx₀S (heq ▸ hx)
          exact ⟨h, x, hx, by simpa [u', v', hne_x] using hs⟩
      have hF'_eq : forestGraph (insert x₀ S) u' v' =
          forestGraph S u v ⊔ SimpleGraph.fromEdgeSet {s(w₁, w₂)} := by
        rw [forestGraph_insert_eq_sup, hF_eq]; simp [u', v']
      exact
        { sub := Finset.insert_subset hx₀X hFT.sub
          u_mem := fun x hx => by
            by_cases hx0 : x = x₀
            · subst hx0; simpa [u'] using hw₁
            · have hx' : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hx0
              simpa [u', hx0] using hFT.u_mem x hx'
          v_mem := fun x hx => by
            by_cases hx0 : x = x₀
            · subst hx0; simpa [v'] using hw₂
            · have hx' : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hx0
              simpa [v', hx0] using hFT.v_mem x hx'
          uv_ne := fun x hx => by
            by_cases hx0 : x = x₀
            · subst hx0; simpa [u', v'] using hne
            · have hx' : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hx0
              simpa [u', v', hx0] using hFT.uv_ne x hx'
          adj_u := fun x hx => by
            by_cases hx0 : x = x₀
            · subst hx0; simpa [u'] using h1
            · have hx' : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hx0
              simpa [u', hx0] using hFT.adj_u x hx'
          adj_v := fun x hx => by
            by_cases hx0 : x = x₀
            · subst hx0; simpa [v'] using h2
            · have hx' : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hx0
              simpa [v', hx0] using hFT.adj_v x hx'
          edge_inj := fun x₁ h1' x₂ h2' hseq => by
            by_cases h10 : x₁ = x₀ <;> by_cases h20 : x₂ = x₀
            · exact h10.trans h20.symm
            · exfalso
              have h2s : x₂ ∈ S := (Finset.mem_insert.mp h2').resolve_left h20
              rw [h10] at hseq
              simp only [u', v', Function.update_self, Function.update_of_ne h20] at hseq
              exact hnot (Adj.reachable ⟨hne, x₂, h2s, hseq⟩)
            · exfalso
              have h1s : x₁ ∈ S := (Finset.mem_insert.mp h1').resolve_left h10
              rw [h20] at hseq
              simp only [u', v', Function.update_self, Function.update_of_ne h10] at hseq
              exact hnot (Adj.reachable ⟨hne, x₁, h1s, hseq.symm⟩)
            · have h1s : x₁ ∈ S := (Finset.mem_insert.mp h1').resolve_left h10
              have h2s : x₂ ∈ S := (Finset.mem_insert.mp h2').resolve_left h20
              simp only [u', v', Function.update_of_ne h10, Function.update_of_ne h20] at hseq
              exact hFT.edge_inj x₁ h1s x₂ h2s hseq
          acyc := hF'_eq ▸ isAcyclic_add_edge hFT.acyc hnot }
    | @step m _ x₁ _ hx₁S a₀ b₀ ha₀ hb₀ hab₀ ha₀_adj hb₀_adj p₀ hmem₀ tail =>
      have peel : ∀ (n : ℕ) (x : α),
          RadoChain G X Y S u v (n + 1) x →
          (∀ j < n + 1, ¬ RadoChain G X Y S u v j x) →
          ∃ (xk : α) (hxk : xk ∈ S) (w₁ w₂ : α)
            (_ : w₁ ∈ Y) (_ : w₂ ∈ Y) (_ : w₁ ≠ w₂)
            (_ : G.Adj xk w₁) (_ : G.Adj xk w₂)
            (_ : ¬ (forestGraph S u v).Reachable w₁ w₂),
            RadoChain G X Y S (Function.update u xk w₁) (Function.update v xk w₂) n x := by
        intro n
        induction n with
        | zero =>
          intro x hc _
          cases hc with
          | step _ xk hx hxk a b ha hb hab ha1 hb1 p hmem tail0 =>
            cases tail0 with
            | zero _ _ w₁ w₂ hw₁ hw₂ hwne hw1 hw2 hnot =>
              obtain ⟨_, hdisc, _⟩ :=
                swap_last_preserves_acyc_and_disconnects hFT hxk hw₁ hw₂ hwne hw1 hw2 hnot
              exact ⟨xk, hxk, w₁, w₂, hw₁, hw₂, hwne, hw1, hw2, hnot,
                RadoChain.zero x hx a b ha hb hab ha1 hb1 (hdisc p hmem)⟩
        | succ n' ihn =>
          intro x hc hmin_x
          cases hc with
          | step _ x' hx hx' a b ha hb hab ha1 hb1 p hmem tail' =>
            have hmin_x' : ∀ j < n' + 1, ¬ RadoChain G X Y S u v j x' := by
              intro j hj hc'
              exact hmin_x (j + 1) (by omega)
                (RadoChain.step x x' hx hx' a b ha hb hab ha1 hb1 p hmem hc')
            obtain ⟨xk, hxk, w₁, w₂, hw₁, hw₂, hwne, hw1, hw2, hnot, htail_new⟩ :=
              ihn x' tail' hmin_x'
            have hnot_xk : s(u xk, v xk) ∉ p.1.edges := by
              intro hmem_xk
              have hc1 : RadoChain G X Y S u v 1 x :=
                RadoChain.step x xk hx hxk a b ha hb hab ha1 hb1 p hmem_xk
                  (RadoChain.zero xk (hFT.sub hxk) w₁ w₂ hw₁ hw₂ hwne hw1 hw2 hnot)
              exact hmin_x 1 (by omega) hc1
            obtain ⟨_, _, hlift⟩ :=
              swap_last_preserves_acyc_and_disconnects hFT hxk hw₁ hw₂ hwne hw1 hw2 hnot
            obtain ⟨p', hp'_edges⟩ := hlift p hnot_xk
            have hx'_ne : x' ≠ xk := fun heq => hnot_xk (heq ▸ hmem)
            have hmem' : s(Function.update u xk w₁ x', Function.update v xk w₂ x') ∈ p'.1.edges := by
              rw [hp'_edges, Function.update_of_ne hx'_ne, Function.update_of_ne hx'_ne]
              exact hmem
            exact ⟨xk, hxk, w₁, w₂, hw₁, hw₂, hwne, hw1, hw2, hnot,
              RadoChain.step x x' hx hx' a b ha hb hab ha1 hb1 p' hmem' htail_new⟩
      have hc_full : RadoChain G X Y S u v (m + 1) x₀ :=
        RadoChain.step x₀ x₁ hx₀X hx₁S a₀ b₀ ha₀ hb₀ hab₀ ha₀_adj hb₀_adj p₀ hmem₀ tail
      obtain ⟨xk, hxk, w₁, w₂, hw₁, hw₂, hwne, hw1, hw2, hnot, hchain_new⟩ :=
        peel m x₀ hc_full hmin
      obtain ⟨hFT', _, _⟩ :=
        swap_last_preserves_acyc_and_disconnects hFT hxk hw₁ hw₂ hwne hw1 hw2 hnot
      classical
      have hex_j : ∃ j : ℕ, RadoChain G X Y S (Function.update u xk w₁) (Function.update v xk w₂) j x₀ :=
        ⟨m, hchain_new⟩
      set j₀ := Nat.find hex_j
      have hj₀_le : j₀ ≤ m := Nat.find_min' hex_j hchain_new
      exact ih j₀ (by omega) _ _ hFT' (Nat.find_spec hex_j) (fun j hj => Nat.find_min hex_j hj)

omit [Fintype α] in
/-- **Theorem 1 (`star_cond_forest_transversal`)**:
    Under the Star Condition `(*)`, for **arbitrary `|X|`**, there exists an acyclic
    Forest Transversal covering all of `X`! -/
theorem star_cond_forest_transversal (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hStar : SatisfiesStarCond G X Y) :
    ∃ u v : α → α, IsForestTransversal G X Y X u v := by
  classical
  suffices ∀ k ≤ X.card, ∃ S ⊆ X, S.card = k ∧ ∃ u v : α → α, IsForestTransversal G X Y S u v by
    obtain ⟨S, hSX, hScard, u, v, hFT⟩ := this X.card (le_refl _)
    have hEq : S = X := Finset.eq_of_subset_of_card_le hSX (by omega)
    exact ⟨u, v, hEq ▸ hFT⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, Finset.card_empty, fun x => x, fun x => x, ?_⟩
    exact
      { sub := Finset.empty_subset _
        u_mem := fun _ h => False.elim (Finset.notMem_empty _ h)
        v_mem := fun _ h => False.elim (Finset.notMem_empty _ h)
        uv_ne := fun _ h => False.elim (Finset.notMem_empty _ h)
        adj_u := fun _ h => False.elim (Finset.notMem_empty _ h)
        adj_v := fun _ h => False.elim (Finset.notMem_empty _ h)
        edge_inj := fun _ h => False.elim (Finset.notMem_empty _ h)
        acyc := fun _ p hp => by
          cases p with
          | nil => have := hp.three_le_length; simp at this
          | cons hadj _ => exact False.elim (let ⟨_, _, hx, _⟩ := hadj; Finset.notMem_empty _ hx) }
  | succ k ih =>
    obtain ⟨S, hSX, hScard, u, v, hFT⟩ := ih (by omega)
    have hne : (X \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub; omega
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀X : x₀ ∈ X := (Finset.mem_sdiff.mp hx₀).1
    have hx₀S : x₀ ∉ S := (Finset.mem_sdiff.mp hx₀).2
    have hex_chain : ∃ m : ℕ, RadoChain G X Y S u v m x₀ := by
      let stepRel : α → α → Prop := fun x x' =>
        x' ∈ S ∧ ∃ w₁ ∈ Y, ∃ w₂ ∈ Y, w₁ ≠ w₂ ∧ G.Adj x w₁ ∧ G.Adj x w₂ ∧
          ∃ p : (forestGraph S u v).Path w₁ w₂, s(u x', v x') ∈ p.1.edges
      let reach : α → Prop := Relation.ReflTransGen stepRel x₀
      have build_chain : ∀ x, reach x →
          (∃ w₁ ∈ Y, ∃ w₂ ∈ Y, w₁ ≠ w₂ ∧ G.Adj x w₁ ∧ G.Adj x w₂ ∧
            ¬ (forestGraph S u v).Reachable w₁ w₂) →
          ∃ m : ℕ, RadoChain G X Y S u v m x₀ := by
        intro x hrx hesc
        suffices ∀ a, Relation.ReflTransGen stepRel a x → a ∈ X →
            ∃ m : ℕ, RadoChain G X Y S u v m a by
          exact this x₀ hrx hx₀X
        intro a hra
        refine Relation.ReflTransGen.head_induction_on hra ?_ ?_
        · intro hxX
          obtain ⟨w₁, hw₁, w₂, hw₂, hne12, h1, h2, hnot⟩ := hesc
          exact ⟨0, RadoChain.zero x hxX w₁ w₂ hw₁ hw₂ hne12 h1 h2 hnot⟩
        · intro a b hstep _ ih_r haX
          obtain ⟨hbS, w₁, hw₁, w₂, hw₂, hne12, h1, h2, p, hmem⟩ := hstep
          obtain ⟨m, htail⟩ := ih_r (hFT.sub hbS)
          exact ⟨m + 1, RadoChain.step a b haX hbS w₁ w₂ hw₁ hw₂ hne12 h1 h2 p hmem htail⟩
      by_contra hno_chain
      have hno_esc : ∀ x, reach x → ∀ w₁ ∈ Y, ∀ w₂ ∈ Y, w₁ ≠ w₂ → G.Adj x w₁ → G.Adj x w₂ →
          (forestGraph S u v).Reachable w₁ w₂ := by
        intro x hrx w₁ hw₁ w₂ hw₂ hne12 h1 h2
        by_contra hnot
        exact hno_chain (build_chain x hrx ⟨w₁, hw₁, w₂, hw₂, hne12, h1, h2, hnot⟩)
      set R := X.filter reach
      set RS := S.filter reach
      have hR_eq : R = insert x₀ RS := by
        ext x; simp only [R, RS, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxX, hrx⟩
          cases hrx with
          | refl => exact Or.inl rfl
          | tail _ hstep => exact Or.inr ⟨hstep.1, Relation.ReflTransGen.tail ‹_› hstep⟩
        · rintro (rfl | ⟨hxS, hrx⟩)
          · exact ⟨hx₀X, Relation.ReflTransGen.refl⟩
          · exact ⟨hFT.sub hxS, hrx⟩
      have hx₀_not_RS : x₀ ∉ RS := fun h => hx₀S (Finset.mem_filter.mp h).1
      have hR_card : R.card = RS.card + 1 := by
        rw [hR_eq, Finset.card_insert_of_notMem hx₀_not_RS]
      have hRS_sub : RS ⊆ S := Finset.filter_subset _ _
      have hF_RS_acyc : (forestGraph RS u v).IsAcyclic :=
        isAcyclic_mono (forestGraph_mono hRS_sub u v) hFT.acyc
      obtain ⟨reps, hreps_sub, hreps_card, hreps_sep⟩ :=
        exists_component_reps RS u v
          (fun x hx => hFT.u_mem x (hRS_sub hx))
          (fun x hx => hFT.v_mem x (hRS_sub hx))
          (fun x hx => hFT.uv_ne x (hRS_sub hx))
          (fun x₁ h1 x₂ h2 => hFT.edge_inj x₁ (hRS_sub h1) x₂ (hRS_sub h2))
          hF_RS_acyc
      set T := Y \ reps
      have hT_sub : T ⊆ Y := Finset.sdiff_subset
      have hT_card : T.card = RS.card := by
        have h1 : T.card = Y.card - reps.card := Finset.card_sdiff_of_subset hreps_sub
        omega
      have hY_sdiff_T : Y \ T = reps := by
        ext y; simp only [T, Finset.mem_sdiff]; tauto
      have hR_sub_filter : R ⊆ X.filter (fun x => ((Y \ T).filter fun y => G.Adj x y).card ≤ 1) := by
        intro x hxR
        have hxX : x ∈ X := (Finset.mem_filter.mp hxR).1
        have hrx : reach x := (Finset.mem_filter.mp hxR).2
        rw [Finset.mem_filter]
        refine ⟨hxX, ?_⟩
        rw [hY_sdiff_T, Finset.card_le_one]
        intro w₁ hw₁ w₂ hw₂
        by_contra hne12
        rw [Finset.mem_filter] at hw₁ hw₂
        have hreach_S : (forestGraph S u v).Reachable w₁ w₂ :=
          hno_esc x hrx w₁ (hreps_sub hw₁.1) w₂ (hreps_sub hw₂.1) hne12 hw₁.2 hw₂.2
        obtain ⟨w⟩ := hreach_S
        let p := w.toPath
        have hp_in_RS : ∀ {a b : α} (ww : (forestGraph S u v).Walk a b),
            (∀ e ∈ ww.edges, e ∈ p.1.edges) → (forestGraph RS u v).Reachable a b := by
          intro a b ww hsub_e
          induction ww with
          | nil => exact Reachable.refl _
          | @cons a z b hadj rest ihw =>
            have he_mem : s(a, z) ∈ p.1.edges := hsub_e _ (by simp [Walk.edges_cons])
            have hrest_sub : ∀ e ∈ rest.edges, e ∈ p.1.edges := fun e he => hsub_e e (by simp [Walk.edges_cons, he])
            obtain ⟨hne_az, x', hx'S, hseq⟩ := hadj
            have hrx' : reach x' :=
              Relation.ReflTransGen.tail hrx
                ⟨hx'S, w₁, hreps_sub hw₁.1, w₂, hreps_sub hw₂.1, hne12, hw₁.2, hw₂.2, p,
                  hseq ▸ he_mem⟩
            have hadj_RS : (forestGraph RS u v).Adj a z :=
              ⟨hne_az, x', Finset.mem_filter.mpr ⟨hx'S, hrx'⟩, hseq⟩
            exact (Adj.reachable hadj_RS).trans (ihw hrest_sub)
        exact hreps_sep w₁ hw₁.1 w₂ hw₂.1 hne12 (hp_in_RS p.1 (fun _ h => h))
      have hstar_T := hStar T hT_sub
      have hcard_le := Finset.card_le_card hR_sub_filter
      omega
    set m₀ := Nat.find hex_chain
    obtain ⟨u', v', hFT'⟩ :=
      augment_of_radoChain hx₀X hx₀S m₀ u v hFT (Nat.find_spec hex_chain)
        (fun j hj => Nat.find_min hex_chain hj)
    exact ⟨insert x₀ S, Finset.insert_subset hx₀X hSX,
      by rw [Finset.card_insert_of_notMem hx₀S, hScard], u', v', hFT'⟩

end StarCondForestTransversal

section FRBlockingSurplus

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Degree of vertex `y` in the Forest Transversal `(S, u, v)`. -/
def ftDeg (S : Finset α) (u v : α → α) (y : α) : ℕ :=
  (S.filter fun x => u x = y ∨ v x = y).card

/-- Capacity function for designated endpoint `yStar`: `cap yStar = 1`, `cap y = 2` otherwise. -/
def endpointCap (yStar y : α) : ℕ :=
  if y = yStar then 1 else 2

omit [Fintype α] in
/-- Double counting on `T`:
    `∑_{y ∈ T} ftDeg X u v y = |E_F(T)| + |E_F(T, T)|`. -/
lemma sum_ftDeg_eq_touch_add_internal (X T : Finset α) (u v : α → α)
    (huv_ne : ∀ x ∈ X, u x ≠ v x) :
    ∑ y ∈ T, ftDeg X u v y =
      (X.filter fun x => u x ∈ T ∨ v x ∈ T).card +
      (X.filter fun x => u x ∈ T ∧ v x ∈ T).card := by
  classical
  have hlhs : ∑ y ∈ T, ftDeg X u v y =
      ∑ x ∈ X, (T.filter fun y => u x = y ∨ v x = y).card := by
    simp only [ftDeg, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hlhs]
  have h1 : (X.filter fun x => u x ∈ T ∨ v x ∈ T).card =
      ∑ x ∈ X, if (u x ∈ T ∨ v x ∈ T) then 1 else 0 := Finset.card_filter _ _
  have h2 : (X.filter fun x => u x ∈ T ∧ v x ∈ T).card =
      ∑ x ∈ X, if (u x ∈ T ∧ v x ∈ T) then 1 else 0 := Finset.card_filter _ _
  rw [h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have hne := huv_ne x hx
  by_cases hu : u x ∈ T <;> by_cases hv : v x ∈ T
  · have hpair : (T.filter fun y => u x = y ∨ v x = y) = {u x, v x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl | rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨hu, Or.inl rfl⟩
        · exact ⟨hv, Or.inr rfl⟩
    rw [hpair, Finset.card_pair hne]; simp [hu, hv]
  · have hsing : (T.filter fun y => u x = y ∨ v x = y) = {u x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyT, rfl | rfl⟩
        · rfl
        · exact absurd hyT hv
      · rintro rfl; exact ⟨hu, Or.inl rfl⟩
    rw [hsing, Finset.card_singleton]; simp [hu, hv]
  · have hsing : (T.filter fun y => u x = y ∨ v x = y) = {v x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyT, rfl | rfl⟩
        · exact absurd hyT hu
        · rfl
      · rintro rfl; exact ⟨hv, Or.inr rfl⟩
    rw [hsing, Finset.card_singleton]; simp [hu, hv]
  · have hemp : (T.filter fun y => u x = y ∨ v x = y) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hyT, rfl | rfl⟩
      · exact hu hyT
      · exact hv hyT
    rw [hemp, Finset.card_empty]; simp [hu, hv]

omit [Fintype α] in
/-- **Theorem 2 (`forest_transversal_blocking_edge_count`)**:
    For any Forest Transversal `(X, u, v)` and any nonempty blocking set `T ⊆ Y`
    (`∀ y ∈ T, ftDeg X u v y ≥ endpointCap yStar y` and `∃ b ∈ T, ftDeg X u v b > endpointCap yStar b`),
    the number of edges touching `T` is at least `T.card + 1` (and at least `T.card + 2` if `yStar ∉ T`). -/
theorem forest_transversal_blocking_edge_count
    {G : SimpleGraph α} {X Y : Finset α} {u v : α → α}
    (hFT : IsForestTransversal G X Y X u v)
    (yStar : α) {T : Finset α} (hT_ne : T.Nonempty)
    (h_sat : ∀ y ∈ T, endpointCap yStar y ≤ ftDeg X u v y)
    (h_over : ∃ b ∈ T, endpointCap yStar b < ftDeg X u v b) :
    T.card + 1 ≤ (X.filter fun x => u x ∈ T ∨ v x ∈ T).card ∧
      (yStar ∉ T → T.card + 2 ≤ (X.filter fun x => u x ∈ T ∨ v x ∈ T).card) := by
  classical
  set E_int := X.filter fun x => u x ∈ T ∧ v x ∈ T
  have hE_int_sub : E_int ⊆ X := Finset.filter_subset _ _
  have hE_int_acyc : (forestGraph E_int u v).IsAcyclic :=
    isAcyclic_mono (forestGraph_mono hE_int_sub u v) hFT.acyc
  have hE_int_le : E_int.card + 1 ≤ T.card :=
    acyclic_card_edges_le hT_ne E_int u v
      (fun x hx => (Finset.mem_filter.mp hx).2.1)
      (fun x hx => (Finset.mem_filter.mp hx).2.2)
      (fun x hx => hFT.uv_ne x (hE_int_sub hx))
      (fun x₁ h1 x₂ h2 => hFT.edge_inj x₁ (hE_int_sub h1) x₂ (hE_int_sub h2))
      hE_int_acyc
  have hsum_eq : ∑ y ∈ T, ftDeg X u v y =
      (X.filter fun x => u x ∈ T ∨ v x ∈ T).card + E_int.card :=
    sum_ftDeg_eq_touch_add_internal X T u v hFT.uv_ne
  obtain ⟨b, hbT, hb_gt⟩ := h_over
  have hsum_cap : ∑ y ∈ T, endpointCap yStar y + 1 ≤ ∑ y ∈ T, ftDeg X u v y := by
    have hlt : ∑ y ∈ T, endpointCap yStar y < ∑ y ∈ T, ftDeg X u v y :=
      Finset.sum_lt_sum h_sat ⟨b, hbT, hb_gt⟩
    omega
  have hcap_bound : 2 * T.card ≤ ∑ y ∈ T, endpointCap yStar y + 1 := by
    by_cases hy : yStar ∈ T
    · have : ∑ y ∈ T, endpointCap yStar y = 2 * T.card - 1 := by
        rw [← Finset.add_sum_erase _ _ hy]
        have h1 : endpointCap yStar yStar = 1 := by simp [endpointCap]
        have h2 : ∑ y ∈ T.erase yStar, endpointCap yStar y = ∑ _ ∈ T.erase yStar, 2 := by
          apply Finset.sum_congr rfl
          intro y hy'
          simp [endpointCap, (Finset.mem_erase.mp hy').1]
        rw [h1, h2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy]
        have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
        omega
      omega
    · have : ∑ y ∈ T, endpointCap yStar y = 2 * T.card := by
        have h2 : ∑ y ∈ T, endpointCap yStar y = ∑ _ ∈ T, 2 := by
          apply Finset.sum_congr rfl
          intro y hyT
          have hne : y ≠ yStar := fun h => hy (h ▸ hyT)
          simp [endpointCap, hne]
        rw [h2, Finset.sum_const, smul_eq_mul]; omega
      omega
  constructor
  · omega
  · intro hy_not
    have hcap_no : ∑ y ∈ T, endpointCap yStar y = 2 * T.card := by
      have h2 : ∑ y ∈ T, endpointCap yStar y = ∑ _ ∈ T, 2 := by
        apply Finset.sum_congr rfl
        intro y hyT
        have hne : y ≠ yStar := fun h => hy_not (h ▸ hyT)
        simp [endpointCap, hne]
      rw [h2, Finset.sum_const, smul_eq_mul]; omega
    omega

omit [Fintype α] in
/-- **Theorem 3 (`forest_transversal_blocking_crossing_exists`)**:
    Under `(*)`, for any Forest Transversal `(X, u, v)` and any nonempty blocking set `T ⊆ Y`,
    letting `E_in = {x ∈ X : u x ∉ T ∧ v x ∉ T}`, there ALWAYS exists `x ∈ X` and
    `w₁, w₂ ∈ N_G(x) ∩ (Y \ T)` lying in **two distinct connected components** of `F[Y \ T]`! -/
theorem forest_transversal_blocking_crossing_exists
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hStar : SatisfiesStarCond G X Y)
    {u v : α → α} (hFT : IsForestTransversal G X Y X u v)
    (yStar : α) {T : Finset α} (hT_sub : T ⊆ Y) (hT_ne : T.Nonempty)
    (h_sat : ∀ y ∈ T, endpointCap yStar y ≤ ftDeg X u v y)
    (h_over : ∃ b ∈ T, endpointCap yStar b < ftDeg X u v b) :
    let E_in := X.filter fun x => u x ∉ T ∧ v x ∉ T
    ∃ x ∈ X, ∃ w₁ ∈ Y \ T, ∃ w₂ ∈ Y \ T,
      w₁ ≠ w₂ ∧ G.Adj x w₁ ∧ G.Adj x w₂ ∧ ¬ (forestGraph E_in u v).Reachable w₁ w₂ := by
  classical
  intro E_in
  have hE_in_sub : E_in ⊆ X := Finset.filter_subset _ _
  have hE_in_acyc : (forestGraph E_in u v).IsAcyclic :=
    isAcyclic_mono (forestGraph_mono hE_in_sub u v) hFT.acyc
  obtain ⟨reps, hreps_sub, hreps_card, hreps_sep⟩ :=
    exists_component_reps (Y := Y \ T) E_in u v
      (fun x hx => Finset.mem_sdiff.mpr ⟨hFT.u_mem x (hE_in_sub hx), (Finset.mem_filter.mp hx).2.1⟩)
      (fun x hx => Finset.mem_sdiff.mpr ⟨hFT.v_mem x (hE_in_sub hx), (Finset.mem_filter.mp hx).2.2⟩)
      (fun x hx => hFT.uv_ne x (hE_in_sub hx))
      (fun x₁ h1 x₂ h2 => hFT.edge_inj x₁ (hE_in_sub h1) x₂ (hE_in_sub h2))
      hE_in_acyc
  set T' := Y \ reps
  have hreps_sub_Y : reps ⊆ Y := hreps_sub.trans Finset.sdiff_subset
  have hT'_sub : T' ⊆ Y := Finset.sdiff_subset
  have hT'_card : T'.card = T.card + E_in.card := by
    have h1 : T'.card = Y.card - reps.card := Finset.card_sdiff_of_subset hreps_sub_Y
    have h2 : (Y \ T).card = Y.card - T.card := Finset.card_sdiff_of_subset hT_sub
    have hTleY : T.card ≤ Y.card := Finset.card_le_card hT_sub
    omega
  have htouch := (forest_transversal_blocking_edge_count hFT yStar hT_ne h_sat h_over).1
  have hpart : (X.filter fun x => u x ∈ T ∨ v x ∈ T).card + E_in.card = X.card := by
    have hdisj : Disjoint (X.filter fun x => u x ∈ T ∨ v x ∈ T) E_in := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases h1' with hu | hv
      · exact h2'.1 hu
      · exact h2'.2 hv
    have hunion : (X.filter fun x => u x ∈ T ∨ v x ∈ T) ∪ E_in = X := by
      ext x; simp only [E_in, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hT'_lt : T'.card < X.card := by omega
  have hstar_T' := hStar T' hT'_sub
  have hex_x : ∃ x ∈ X, 2 ≤ ((Y \ T').filter fun y => G.Adj x y).card := by
    by_contra hall
    push Not at hall
    have hsub : X ⊆ X.filter (fun x => ((Y \ T').filter fun y => G.Adj x y).card ≤ 1) := by
      intro x hx
      rw [Finset.mem_filter]
      exact ⟨hx, Nat.lt_succ_iff.mp (hall x hx)⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hxX, hcard2⟩ := hex_x
  have hY_sdiff_T' : Y \ T' = reps := by
    ext y; simp only [T', Finset.mem_sdiff]; tauto
  rw [hY_sdiff_T'] at hcard2
  obtain ⟨w₁, hw₁, w₂, hw₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (reps.filter fun y => G.Adj x y).card)
  rw [Finset.mem_filter] at hw₁ hw₂
  exact ⟨x, hxX, w₁, hreps_sub hw₁.1, w₂, hreps_sub hw₂.1, hne12, hw₁.2, hw₂.2,
    hreps_sep w₁ hw₁.1 w₂ hw₂.1 hne12⟩

omit [Fintype α] in
/-- **Theorem 4 (`forest_transversal_internal_edge_pivot`)**:
    For ANY internal edge `e_{x₀} = {u x₀, v x₀} ⊆ T` with an outside neighbor `w ∈ N_G(x₀) ∩ (Y \ T)`,
    at least one of the 1-endpoint pivots `{u x₀, w}` or `{v x₀, w}` yields a new Forest Transversal
    `F'` with `ftDeg X u' v' z ≤ ftDeg X u v z` for all `z ∈ T`, a strict decrease on one endpoint
    of `e_{x₀}` in `T`, and `ftDeg X u' v' w = ftDeg X u v w + 1`. -/
theorem forest_transversal_internal_edge_pivot
    {G : SimpleGraph α} {X Y : Finset α} {u v : α → α}
    (hFT : IsForestTransversal G X Y X u v)
    {T : Finset α} {x₀ : α} (hx₀ : x₀ ∈ X)
    (hu₀ : u x₀ ∈ T) (hv₀ : v x₀ ∈ T)
    {w : α} (hwY : w ∈ Y) (hwT : w ∉ T) (hwAdj : G.Adj x₀ w) :
    ∃ u' v' : α → α, IsForestTransversal G X Y X u' v' ∧
      (∀ z ∈ T, ftDeg X u' v' z ≤ ftDeg X u v z) ∧
      (∃ z₀ ∈ T, ftDeg X u' v' z₀ < ftDeg X u v z₀) ∧
      (ftDeg X u' v' w = ftDeg X u v w + 1) := by
  classical
  set Fdel := forestGraph (X.erase x₀) u v
  have hFdel_eq : Fdel = (forestGraph X u v).deleteEdges {s(u x₀, v x₀)} :=
    forestGraph_erase_eq_deleteEdges hx₀ hFT.edge_inj
  have hFdel_acyc : Fdel.IsAcyclic := hFdel_eq ▸ isAcyclic_erase_edge hFT.acyc _
  have hnot_uv : ¬ Fdel.Reachable (u x₀) (v x₀) := by
    have hadj : (forestGraph X u v).Adj (u x₀) (v x₀) := forestGraph_edge_mem hx₀ (hFT.uv_ne x₀ hx₀)
    let p : (forestGraph X u v).Path (u x₀) (v x₀) :=
      ⟨Walk.cons hadj .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hFT.uv_ne x₀ hx₀])⟩
    exact hFdel_eq ▸ not_reachable_deleteEdges_of_mem_path hFT.acyc p (by simp [p, Walk.edges_cons])
  have hdisj_reach : ¬ Fdel.Reachable (u x₀) w ∨ ¬ Fdel.Reachable (v x₀) w := by
    by_contra hboth
    push Not at hboth
    exact hnot_uv (hboth.1.trans hboth.2.symm)
  have pivot_helper : ∀ (keep drop : α) (hpair : (keep = u x₀ ∧ drop = v x₀) ∨ (keep = v x₀ ∧ drop = u x₀)),
      ¬ Fdel.Reachable keep w →
      ∃ u' v' : α → α, IsForestTransversal G X Y X u' v' ∧
        (∀ z ∈ T, ftDeg X u' v' z ≤ ftDeg X u v z) ∧
        (∃ z₀ ∈ T, ftDeg X u' v' z₀ < ftDeg X u v z₀) ∧
        (ftDeg X u' v' w = ftDeg X u v w + 1) := by
    intro keep drop hpair hnot_kw
    have hkeepT : keep ∈ T := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hdropT : drop ∈ T := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hkeepY : keep ∈ Y := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFT.u_mem x₀ hx₀
      · exact hFT.v_mem x₀ hx₀
    have hkeepAdj : G.Adj x₀ keep := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFT.adj_u x₀ hx₀
      · exact hFT.adj_v x₀ hx₀
    have hkw_ne : keep ≠ w := fun h => hwT (h ▸ hkeepT)
    have hdw_ne : drop ≠ w := fun h => hwT (h ▸ hdropT)
    have hkd_ne : keep ≠ drop := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFT.uv_ne x₀ hx₀
      · exact (hFT.uv_ne x₀ hx₀).symm
    set u' := Function.update u x₀ keep
    set v' := Function.update v x₀ w
    have hFdel_u'v' : forestGraph (X.erase x₀) u' v' = Fdel := by
      ext a b; simp only [Fdel, forestGraph_adj_iff]
      constructor
      · rintro ⟨hne, x, hx, hs⟩
        have hnx : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        exact ⟨hne, x, hx, by simpa [u', v', hnx] using hs⟩
      · rintro ⟨hne, x, hx, hs⟩
        have hnx : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        exact ⟨hne, x, hx, by simpa [u', v', hnx] using hs⟩
    have hF'_eq : forestGraph X u' v' = Fdel ⊔ SimpleGraph.fromEdgeSet {s(keep, w)} := by
      rw [← Finset.insert_erase hx₀, forestGraph_insert_eq_sup, hFdel_u'v']
      simp [u', v']
    have hFT' : IsForestTransversal G X Y X u' v' :=
      { sub := Subset.refl _
        u_mem := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [u'] using hkeepY
          · simpa [u', h] using hFT.u_mem x hx
        v_mem := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [v'] using hwY
          · simpa [v', h] using hFT.v_mem x hx
        uv_ne := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [u', v'] using hkw_ne
          · simpa [u', v', h] using hFT.uv_ne x hx
        adj_u := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [u'] using hkeepAdj
          · simpa [u', h] using hFT.adj_u x hx
        adj_v := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [v'] using hwAdj
          · simpa [v', h] using hFT.adj_v x hx
        edge_inj := fun x₁ h1 x₂ h2 hseq => by
          by_cases h10 : x₁ = x₀ <;> by_cases h20 : x₂ = x₀
          · exact h10.trans h20.symm
          · exfalso; subst h10
            simp only [u', v', Function.update_self, Function.update_of_ne h20] at hseq
            exact hnot_kw (Adj.reachable ⟨hkw_ne, x₂, Finset.mem_erase.mpr ⟨h20, h2⟩, hseq⟩)
          · exfalso; subst h20
            simp only [u', v', Function.update_self, Function.update_of_ne h10] at hseq
            exact hnot_kw (Adj.reachable ⟨hkw_ne, x₁, Finset.mem_erase.mpr ⟨h10, h1⟩, hseq.symm⟩)
          · simp only [u', v', Function.update_of_ne h10, Function.update_of_ne h20] at hseq
            exact hFT.edge_inj x₁ h1 x₂ h2 hseq
        acyc := hF'_eq ▸ isAcyclic_add_edge hFdel_acyc hnot_kw }
    refine ⟨u', v', hFT', ?_, ⟨drop, hdropT, ?_⟩, ?_⟩
    · intro z hzT
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      by_cases hx0 : x = x₀
      · subst hx0
        simp only [u', v', Function.update_self] at hx
        rcases hx.2 with rfl | rfl
        · rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact absurd hzT hwT
      · simpa [u', v', hx0] using hx.2
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        by_cases hx0 : x = x₀
        · subst hx0
          simp only [u', v', Function.update_self] at hx
          rcases hx.2 with h1 | h2
          · exact absurd h1 hkd_ne
          · exact absurd h2.symm hdw_ne
        · simpa [u', v', hx0] using hx.2
      · intro heq
        have hmem_old : x₀ ∈ X.filter (fun x => u x = drop ∨ v x = drop) := by
          rw [Finset.mem_filter]
          refine ⟨hx₀, ?_⟩
          rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
        rw [← heq, Finset.mem_filter] at hmem_old
        simp only [u', v', Function.update_self] at hmem_old
        rcases hmem_old.2 with h1 | h2
        · exact hkd_ne h1
        · exact hdw_ne h2.symm
    · have hset : (X.filter fun x => u' x = w ∨ v' x = w) =
          insert x₀ (X.filter fun x => u x = w ∨ v x = w) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hx0 : x = x₀
        · subst hx0; simp [u', v', hx₀]
        · simp [u', v', hx0]
      have hnot_old : x₀ ∉ X.filter (fun x => u x = w ∨ v x = w) := by
        rw [Finset.mem_filter]; rintro ⟨_, huw | hvw⟩
        · exact hwT (huw ▸ hu₀)
        · exact hwT (hvw ▸ hv₀)
      rw [ftDeg, hset, Finset.card_insert_of_notMem hnot_old, ftDeg]
  rcases hdisj_reach with h1 | h2
  · exact pivot_helper (u x₀) (v x₀) (Or.inl ⟨rfl, rfl⟩) h1
  · exact pivot_helper (v x₀) (u x₀) (Or.inr ⟨rfl, rfl⟩) h2

/-- Overload potential `Φ(F) = ∑_{y ∈ Y} (ftDeg X u v y - endpointCap yStar y)` (Nat truncated subtraction). -/
def phiPotential (Y : Finset α) (yStar : α) (X : Finset α) (u v : α → α) : ℕ :=
  ∑ y ∈ Y, (ftDeg X u v y - endpointCap yStar y)

omit [Fintype α] in
/-- **Theorem 5 (`forest_transversal_saturated_1edge_pivot`)**:
    Under `(*)`, for ANY Forest Transversal `F` with `Φ(F) > 0` (i.e. some `b ∈ Y` has
    `ftDeg X u v b > endpointCap yStar b`), letting `S₀ = {y ∈ Y : ftDeg X u v y ≥ endpointCap yStar y}`,
    there ALWAYS exists an immediate **1-edge 1-endpoint pivot** `F → F'` such that:
    - `F'` is a Forest Transversal,
    - `∃ u₀ ∈ S₀, ∃ w ∈ Y \ S₀`:
      `ftDeg X u' v' u₀ + 1 = ftDeg X u v u₀`,
      `ftDeg X u' v' w = ftDeg X u v w + 1 ≤ endpointCap yStar w`,
      `∀ y ∉ ({u₀, w} : Finset α), ftDeg X u' v' y = ftDeg X u v y`,
    - hence `Φ(F') ≤ Φ(F)` (and `Φ(F') < Φ(F)` whenever `u₀` is overloaded)! -/
theorem forest_transversal_saturated_1edge_pivot
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hStar : SatisfiesStarCond G X Y)
    {u v : α → α} (hFT : IsForestTransversal G X Y X u v)
    (yStar : α) (h_over : ∃ b ∈ Y, endpointCap yStar b < ftDeg X u v b) :
    let S₀ := Y.filter fun y => endpointCap yStar y ≤ ftDeg X u v y
    ∃ u' v' : α → α, IsForestTransversal G X Y X u' v' ∧
      ∃ u₀ ∈ S₀, ∃ w ∈ Y \ S₀,
        ftDeg X u' v' u₀ + 1 = ftDeg X u v u₀ ∧
        ftDeg X u' v' w = ftDeg X u v w + 1 ∧
        ftDeg X u' v' w ≤ endpointCap yStar w ∧
        (∀ y, y ≠ u₀ → y ≠ w → ftDeg X u' v' y = ftDeg X u v y) ∧
        phiPotential Y yStar X u' v' ≤ phiPotential Y yStar X u v := by
  classical
  intro S₀
  obtain ⟨b, hbY, hb_gt⟩ := h_over
  have hbS₀ : b ∈ S₀ := Finset.mem_filter.mpr ⟨hbY, Nat.le_of_lt hb_gt⟩
  have hS₀_sub : S₀ ⊆ Y := Finset.filter_subset _ _
  have hS₀_ne : S₀.Nonempty := ⟨b, hbS₀⟩
  have hS₀_sat : ∀ y ∈ S₀, endpointCap yStar y ≤ ftDeg X u v y :=
    fun y hy => (Finset.mem_filter.mp hy).2
  have htouch := (forest_transversal_blocking_edge_count hFT yStar hS₀_ne hS₀_sat ⟨b, hbS₀, hb_gt⟩).1
  have hstar_S₀ := hStar S₀ hS₀_sub
  -- Hence there exists `x₀ ∈ X` touching `S₀` with `((Y \ S₀).filter (G.Adj x₀ ·)).card ≥ 2`!
  have hex_x₀ : ∃ x₀ ∈ X, (u x₀ ∈ S₀ ∨ v x₀ ∈ S₀) ∧ 2 ≤ ((Y \ S₀).filter fun y => G.Adj x₀ y).card := by
    by_contra hall
    push Not at hall
    have hsub : (X.filter fun x => u x ∈ S₀ ∨ v x ∈ S₀) ⊆
        X.filter (fun x => ((Y \ S₀).filter fun y => G.Adj x y).card ≤ 1) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, Nat.lt_succ_iff.mp (hall x hx.1 hx.2)⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x₀, hx₀X, htouch₀, hcard2⟩ := hex_x₀
  set Fdel := forestGraph (X.erase x₀) u v
  have hFdel_eq : Fdel = (forestGraph X u v).deleteEdges {s(u x₀, v x₀)} :=
    forestGraph_erase_eq_deleteEdges hx₀X hFT.edge_inj
  have hFdel_acyc : Fdel.IsAcyclic := hFdel_eq ▸ isAcyclic_erase_edge hFT.acyc _
  -- General 1-endpoint pivot builder: replace `(u x₀, v x₀)` by `(keep, w)` dropping `drop ∈ S₀`
  have make_pivot : ∀ (keep drop w : α),
      ((keep = u x₀ ∧ drop = v x₀) ∨ (keep = v x₀ ∧ drop = u x₀)) →
      drop ∈ S₀ → w ∈ Y \ S₀ → G.Adj x₀ w → w ≠ keep → ¬ Fdel.Reachable keep w →
      ∃ u' v' : α → α, IsForestTransversal G X Y X u' v' ∧
        ∃ u₀ ∈ S₀, ∃ w₀ ∈ Y \ S₀,
          ftDeg X u' v' u₀ + 1 = ftDeg X u v u₀ ∧
          ftDeg X u' v' w₀ = ftDeg X u v w₀ + 1 ∧
          ftDeg X u' v' w₀ ≤ endpointCap yStar w₀ ∧
          (∀ y, y ≠ u₀ → y ≠ w₀ → ftDeg X u' v' y = ftDeg X u v y) ∧
          phiPotential Y yStar X u' v' ≤ phiPotential Y yStar X u v := by
    intro keep drop w hpair hdropS hwYS hwAdj hwk_ne hnot_kw
    have hwY : w ∈ Y := (Finset.mem_sdiff.mp hwYS).1
    have hwS : w ∉ S₀ := (Finset.mem_sdiff.mp hwYS).2
    have hdrop_ne_w : drop ≠ w := fun h => hwS (h ▸ hdropS)
    have hkd_ne : keep ≠ drop := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFT.uv_ne x₀ hx₀X
      · exact (hFT.uv_ne x₀ hx₀X).symm
    have hkeepY : keep ∈ Y := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFT.u_mem x₀ hx₀X
      · exact hFT.v_mem x₀ hx₀X
    have hkeepAdj : G.Adj x₀ keep := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hFT.adj_u x₀ hx₀X
      · exact hFT.adj_v x₀ hx₀X
    set u' := Function.update u x₀ keep
    set v' := Function.update v x₀ w
    have hFdel_u'v' : forestGraph (X.erase x₀) u' v' = Fdel := by
      ext a b; simp only [Fdel, forestGraph_adj_iff]
      constructor
      · rintro ⟨hne, x, hx, hs⟩
        have hnx : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        exact ⟨hne, x, hx, by simpa [u', v', hnx] using hs⟩
      · rintro ⟨hne, x, hx, hs⟩
        have hnx : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        exact ⟨hne, x, hx, by simpa [u', v', hnx] using hs⟩
    have hF'_eq : forestGraph X u' v' = Fdel ⊔ SimpleGraph.fromEdgeSet {s(keep, w)} := by
      rw [← Finset.insert_erase hx₀X, forestGraph_insert_eq_sup, hFdel_u'v']
      simp [u', v']
    have hFT' : IsForestTransversal G X Y X u' v' :=
      { sub := Subset.refl _
        u_mem := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [u'] using hkeepY
          · simpa [u', h] using hFT.u_mem x hx
        v_mem := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [v'] using hwY
          · simpa [v', h] using hFT.v_mem x hx
        uv_ne := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [u', v'] using hwk_ne.symm
          · simpa [u', v', h] using hFT.uv_ne x hx
        adj_u := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [u'] using hkeepAdj
          · simpa [u', h] using hFT.adj_u x hx
        adj_v := fun x hx => by
          by_cases h : x = x₀
          · subst h; simpa [v'] using hwAdj
          · simpa [v', h] using hFT.adj_v x hx
        edge_inj := fun x₁ h1 x₂ h2 hseq => by
          by_cases h10 : x₁ = x₀ <;> by_cases h20 : x₂ = x₀
          · exact h10.trans h20.symm
          · exfalso; subst h10
            simp only [u', v', Function.update_self, Function.update_of_ne h20] at hseq
            exact hnot_kw (Adj.reachable ⟨hwk_ne.symm, x₂, Finset.mem_erase.mpr ⟨h20, h2⟩, hseq⟩)
          · exfalso; subst h20
            simp only [u', v', Function.update_self, Function.update_of_ne h10] at hseq
            exact hnot_kw (Adj.reachable ⟨hwk_ne.symm, x₁, Finset.mem_erase.mpr ⟨h10, h1⟩, hseq.symm⟩)
          · simp only [u', v', Function.update_of_ne h10, Function.update_of_ne h20] at hseq
            exact hFT.edge_inj x₁ h1 x₂ h2 hseq
        acyc := hF'_eq ▸ isAcyclic_add_edge hFdel_acyc hnot_kw }
    have hdeg_drop : ftDeg X u' v' drop + 1 = ftDeg X u v drop := by
      have hset : (X.filter fun x => u x = drop ∨ v x = drop) =
          insert x₀ (X.filter fun x => u' x = drop ∨ v' x = drop) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hx0 : x = x₀
        · subst hx0
          have hmem : u x = drop ∨ v x = drop := by
            rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr rfl
            · exact Or.inl rfl
          simp [u', v', hx₀X, hmem]
        · simp [u', v', hx0]
      have hnot_new : x₀ ∉ X.filter (fun x => u' x = drop ∨ v' x = drop) := by
        rw [Finset.mem_filter]; simp only [u', v', Function.update_self]
        rintro ⟨_, h1 | h2⟩
        · exact hkd_ne h1
        · exact hdrop_ne_w h2.symm
      rw [ftDeg, ftDeg, hset, Finset.card_insert_of_notMem hnot_new]
    have hdeg_w : ftDeg X u' v' w = ftDeg X u v w + 1 := by
      have hset : (X.filter fun x => u' x = w ∨ v' x = w) =
          insert x₀ (X.filter fun x => u x = w ∨ v x = w) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hx0 : x = x₀
        · subst hx0; simp only [u', v', Function.update_self]; simp [hx₀X]
        · simp [u', v', hx0]
      have hnot_old : x₀ ∉ X.filter (fun x => u x = w ∨ v x = w) := by
        rw [Finset.mem_filter]; rintro ⟨_, huw | hvw⟩
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hwk_ne huw.symm
          · exact hdrop_ne_w huw
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdrop_ne_w hvw
          · exact hwk_ne hvw.symm
      rw [ftDeg, hset, Finset.card_insert_of_notMem hnot_old, ftDeg]
    have hdeg_w_le : ftDeg X u' v' w ≤ endpointCap yStar w := by
      have hlt : ftDeg X u v w < endpointCap yStar w := by
        by_contra hge; exact hwS (Finset.mem_filter.mpr ⟨hwY, Nat.le_of_not_lt hge⟩)
      omega
    have hdeg_other : ∀ y, y ≠ drop → y ≠ w → ftDeg X u' v' y = ftDeg X u v y := by
      intro y hyd hyw
      unfold ftDeg; congr 1; ext x; simp only [Finset.mem_filter]
      by_cases hx0 : x = x₀
      · subst hx0; simp only [u', v', Function.update_self]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · exact ⟨hx, by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl⟩
          · exact absurd rfl hyw
        · rintro ⟨hx, h1 | h2⟩
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hx, Or.inl h1⟩
            · exact absurd h1.symm hyd
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd h2.symm hyd
            · exact ⟨hx, Or.inl h2⟩
      · simp [u', v', hx0]
    have hphi_le : phiPotential Y yStar X u' v' ≤ phiPotential Y yStar X u v := by
      unfold phiPotential
      apply Finset.sum_le_sum
      intro y _
      by_cases hyd : y = drop
      · subst hyd; omega
      · by_cases hyw : y = w
        · subst hyw; omega
        · rw [hdeg_other y hyd hyw]
    exact ⟨u', v', hFT', drop, hdropS, w, hwYS, hdeg_drop, hdeg_w, hdeg_w_le, hdeg_other, hphi_le⟩
  -- Split into Case 1 (`u x₀ ∈ S₀ ∧ v x₀ ∈ S₀`) and Case 2 (exactly one endpoint in `S₀`)
  by_cases huS : u x₀ ∈ S₀ <;> by_cases hvS : v x₀ ∈ S₀
  · -- Case 1: internal edge in `S₀`; pick any `w ∈ (Y \ S₀).filter (G.Adj x₀ ·)`
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((Y \ S₀).filter fun y => G.Adj x₀ y).card)
    rw [Finset.mem_filter] at hw
    have hnot_uv : ¬ Fdel.Reachable (u x₀) (v x₀) := by
      have hadj : (forestGraph X u v).Adj (u x₀) (v x₀) := forestGraph_edge_mem hx₀X (hFT.uv_ne x₀ hx₀X)
      let p : (forestGraph X u v).Path (u x₀) (v x₀) :=
        ⟨Walk.cons hadj .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hFT.uv_ne x₀ hx₀X])⟩
      exact hFdel_eq ▸ not_reachable_deleteEdges_of_mem_path hFT.acyc p (by simp [p, Walk.edges_cons])
    have hdisj : ¬ Fdel.Reachable (u x₀) w ∨ ¬ Fdel.Reachable (v x₀) w := by
      by_contra hboth; push Not at hboth; exact hnot_uv (hboth.1.trans hboth.2.symm)
    rcases hdisj with h1 | h2
    · exact make_pivot (u x₀) (v x₀) w (Or.inl ⟨rfl, rfl⟩) hvS hw.1 hw.2
        (fun h => (Finset.mem_sdiff.mp hw.1).2 (h ▸ huS)) h1
    · exact make_pivot (v x₀) (u x₀) w (Or.inr ⟨rfl, rfl⟩) huS hw.1 hw.2
        (fun h => (Finset.mem_sdiff.mp hw.1).2 (h ▸ hvS)) h2
  · -- Case 2a: `u x₀ ∈ S₀`, `v x₀ ∉ S₀` -> `v x₀` has `ftDeg ≤ 1`, hence isolated in `Fdel`!
    obtain ⟨w₁, hw₁, w₂, hw₂, hne12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((Y \ S₀).filter fun y => G.Adj x₀ y).card)
    have hex_w : ∃ w ∈ Y \ S₀, G.Adj x₀ w ∧ w ≠ v x₀ := by
      by_cases h1 : w₁ = v x₀
      · rw [Finset.mem_filter] at hw₂; exact ⟨w₂, hw₂.1, hw₂.2, fun h => hne12 (h1.trans h.symm)⟩
      · rw [Finset.mem_filter] at hw₁; exact ⟨w₁, hw₁.1, hw₁.2, h1⟩
    obtain ⟨w, hwYS, hwAdj, hwne⟩ := hex_w
    have hdeg_v : ftDeg X u v (v x₀) ≤ 1 := by
      have hlt : ftDeg X u v (v x₀) < endpointCap yStar (v x₀) := by
        by_contra hge; exact hvS (Finset.mem_filter.mpr ⟨hFT.v_mem x₀ hx₀X, Nat.le_of_not_lt hge⟩)
      have hcap : endpointCap yStar (v x₀) ≤ 2 := by unfold endpointCap; split <;> omega
      omega
    have hnot_vw : ¬ Fdel.Reachable (v x₀) w := by
      intro ⟨ww⟩
      cases ww with
      | nil => exact hwne rfl
      | @cons _ z _ hadj _ =>
        obtain ⟨_, x₁, hx₁, hseq⟩ := hadj
        have hx₁_ne : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁).1
        have hx₁X : x₁ ∈ X := Finset.mem_of_mem_erase hx₁
        have hv_inc : u x₁ = v x₀ ∨ v x₁ = v x₀ := by
          rw [Sym2.eq_iff] at hseq
          rcases hseq with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        have hpair_sub : ({x₀, x₁} : Finset α) ⊆ X.filter (fun x => u x = v x₀ ∨ v x = v x₀) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hx₀X, Or.inr rfl⟩
          · exact Finset.mem_filter.mpr ⟨hx₁X, hv_inc⟩
        have h2le : 2 ≤ ftDeg X u v (v x₀) := by
          rw [ftDeg, ← Finset.card_pair hx₁_ne.symm]; exact Finset.card_le_card hpair_sub
        omega
    exact make_pivot (v x₀) (u x₀) w (Or.inr ⟨rfl, rfl⟩) huS hwYS hwAdj hwne hnot_vw
  · -- Case 2b: `v x₀ ∈ S₀`, `u x₀ ∉ S₀` -> `u x₀` has `ftDeg ≤ 1`, hence isolated in `Fdel`!
    obtain ⟨w₁, hw₁, w₂, hw₂, hne12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((Y \ S₀).filter fun y => G.Adj x₀ y).card)
    have hex_w : ∃ w ∈ Y \ S₀, G.Adj x₀ w ∧ w ≠ u x₀ := by
      by_cases h1 : w₁ = u x₀
      · rw [Finset.mem_filter] at hw₂; exact ⟨w₂, hw₂.1, hw₂.2, fun h => hne12 (h1.trans h.symm)⟩
      · rw [Finset.mem_filter] at hw₁; exact ⟨w₁, hw₁.1, hw₁.2, h1⟩
    obtain ⟨w, hwYS, hwAdj, hwne⟩ := hex_w
    have hdeg_u : ftDeg X u v (u x₀) ≤ 1 := by
      have hlt : ftDeg X u v (u x₀) < endpointCap yStar (u x₀) := by
        by_contra hge; exact huS (Finset.mem_filter.mpr ⟨hFT.u_mem x₀ hx₀X, Nat.le_of_not_lt hge⟩)
      have hcap : endpointCap yStar (u x₀) ≤ 2 := by unfold endpointCap; split <;> omega
      omega
    have hnot_uw : ¬ Fdel.Reachable (u x₀) w := by
      intro ⟨ww⟩
      cases ww with
      | nil => exact hwne rfl
      | @cons _ z _ hadj _ =>
        obtain ⟨_, x₁, hx₁, hseq⟩ := hadj
        have hx₁_ne : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁).1
        have hx₁X : x₁ ∈ X := Finset.mem_of_mem_erase hx₁
        have hu_inc : u x₁ = u x₀ ∨ v x₁ = u x₀ := by
          rw [Sym2.eq_iff] at hseq
          rcases hseq with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        have hpair_sub : ({x₀, x₁} : Finset α) ⊆ X.filter (fun x => u x = u x₀ ∨ v x = u x₀) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hx₀X, Or.inl rfl⟩
          · exact Finset.mem_filter.mpr ⟨hx₁X, hu_inc⟩
        have h2le : 2 ≤ ftDeg X u v (u x₀) := by
          rw [ftDeg, ← Finset.card_pair hx₁_ne.symm]; exact Finset.card_le_card hpair_sub
        omega
    exact make_pivot (u x₀) (v x₀) w (Or.inl ⟨rfl, rfl⟩) hvS hwYS hwAdj hwne hnot_uw
  · -- Impossible: `u x₀ ∉ S₀ ∧ v x₀ ∉ S₀` contradicts `htouch₀`
    rcases htouch₀ with h | h
    · exact absurd h huS
    · exact absurd h hvS

omit [Fintype α] in
/-- Helper: a minimal `RadoChain` with new edges in `Y \ T` augmenting `S = X.erase x₀`
    to `X` strictly reduces `ftDeg` on at least one endpoint of `e_{x₀}` in `T`
    and never increases `ftDeg` on any vertex of `T`! -/
private lemma augment_outside_radoChain {G : SimpleGraph α} {X Y T : Finset α}
    {x₀ : α} (hx₀X : x₀ ∈ X) :
    ∀ (k : ℕ) (u v : α → α),
      IsForestTransversal G X Y (X.erase x₀) u v →
      RadoChain G X (Y \ T) (X.erase x₀) u v k x₀ →
      (∀ j < k, ¬ RadoChain G X (Y \ T) (X.erase x₀) u v j x₀) →
      ∃ u' v' : α → α, IsForestTransversal G X Y X u' v' ∧
        (∀ x ∈ X.erase x₀, (u' x = u x ∧ v' x = v x) ∨ (u' x ∈ Y \ T ∧ v' x ∈ Y \ T)) ∧
        (u' x₀ ∈ Y \ T ∧ v' x₀ ∈ Y \ T) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u v hFT hchain hmin
    have hx₀_not : x₀ ∉ X.erase x₀ := Finset.notMem_erase x₀ X
    have hins : insert x₀ (X.erase x₀) = X := Finset.insert_erase hx₀X
    cases hchain with
    | zero _ _ w₁ w₂ hw₁ hw₂ hne h1 h2 hnot =>
      set u' := Function.update u x₀ w₁
      set v' := Function.update v x₀ w₂
      have hw₁Y : w₁ ∈ Y := (Finset.mem_sdiff.mp hw₁).1
      have hw₂Y : w₂ ∈ Y := (Finset.mem_sdiff.mp hw₂).1
      have hF_eq : forestGraph (X.erase x₀) u' v' = forestGraph (X.erase x₀) u v := by
        ext a b; simp only [forestGraph_adj_iff]
        constructor
        · rintro ⟨h, x, hx, hs⟩
          have hne_x : x ≠ x₀ := (Finset.mem_erase.mp hx).1
          exact ⟨h, x, hx, by simpa [u', v', hne_x] using hs⟩
        · rintro ⟨h, x, hx, hs⟩
          have hne_x : x ≠ x₀ := (Finset.mem_erase.mp hx).1
          exact ⟨h, x, hx, by simpa [u', v', hne_x] using hs⟩
      have hF'_eq : forestGraph X u' v' =
          forestGraph (X.erase x₀) u v ⊔ SimpleGraph.fromEdgeSet {s(w₁, w₂)} := by
        rw [← hins, forestGraph_insert_eq_sup, hF_eq]; simp [u', v']
      refine ⟨u', v', ?_, ?_, by simp [u', v', hw₁, hw₂]⟩
      · exact
          { sub := Subset.refl _
            u_mem := fun x hx => by
              by_cases hx0 : x = x₀
              · subst hx0; simpa [u'] using hw₁Y
              · simpa [u', hx0] using hFT.u_mem x (Finset.mem_erase.mpr ⟨hx0, hx⟩)
            v_mem := fun x hx => by
              by_cases hx0 : x = x₀
              · subst hx0; simpa [v'] using hw₂Y
              · simpa [v', hx0] using hFT.v_mem x (Finset.mem_erase.mpr ⟨hx0, hx⟩)
            uv_ne := fun x hx => by
              by_cases hx0 : x = x₀
              · subst hx0; simpa [u', v'] using hne
              · simpa [u', v', hx0] using hFT.uv_ne x (Finset.mem_erase.mpr ⟨hx0, hx⟩)
            adj_u := fun x hx => by
              by_cases hx0 : x = x₀
              · subst hx0; simpa [u'] using h1
              · simpa [u', hx0] using hFT.adj_u x (Finset.mem_erase.mpr ⟨hx0, hx⟩)
            adj_v := fun x hx => by
              by_cases hx0 : x = x₀
              · subst hx0; simpa [v'] using h2
              · simpa [v', hx0] using hFT.adj_v x (Finset.mem_erase.mpr ⟨hx0, hx⟩)
            edge_inj := fun x₁ h1' x₂ h2' hseq => by
              by_cases h10 : x₁ = x₀ <;> by_cases h20 : x₂ = x₀
              · exact h10.trans h20.symm
              · exfalso; rw [h10] at hseq
                simp only [u', v', Function.update_self, Function.update_of_ne h20] at hseq
                exact hnot (Adj.reachable ⟨hne, x₂, Finset.mem_erase.mpr ⟨h20, h2'⟩, hseq⟩)
              · exfalso; rw [h20] at hseq
                simp only [u', v', Function.update_self, Function.update_of_ne h10] at hseq
                exact hnot (Adj.reachable ⟨hne, x₁, Finset.mem_erase.mpr ⟨h10, h1'⟩, hseq.symm⟩)
              · simp only [u', v', Function.update_of_ne h10, Function.update_of_ne h20] at hseq
                exact hFT.edge_inj x₁ (Finset.mem_erase.mpr ⟨h10, h1'⟩) x₂ (Finset.mem_erase.mpr ⟨h20, h2'⟩) hseq
            acyc := hF'_eq ▸ isAcyclic_add_edge hFT.acyc hnot }
      · intro x hx
        have hnx : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        exact Or.inl ⟨Function.update_of_ne hnx _ _, Function.update_of_ne hnx _ _⟩
    | @step m _ x₁ _ hx₁S a₀ b₀ ha₀ hb₀ hab₀ ha₀_adj hb₀_adj p₀ hmem₀ tail =>
      have peel : ∀ (n : ℕ) (x : α),
          RadoChain G X (Y \ T) (X.erase x₀) u v (n + 1) x →
          (∀ j < n + 1, ¬ RadoChain G X (Y \ T) (X.erase x₀) u v j x) →
          ∃ (xk : α) (hxk : xk ∈ X.erase x₀) (w₁ w₂ : α)
            (_ : w₁ ∈ Y \ T) (_ : w₂ ∈ Y \ T) (_ : w₁ ≠ w₂)
            (_ : G.Adj xk w₁) (_ : G.Adj xk w₂)
            (_ : ¬ (forestGraph (X.erase x₀) u v).Reachable w₁ w₂),
            RadoChain G X (Y \ T) (X.erase x₀) (Function.update u xk w₁) (Function.update v xk w₂) n x := by
        intro n
        induction n with
        | zero =>
          intro x hc _
          cases hc with
          | step _ xk hx hxk a b ha hb hab ha1 hb1 p hmem tail0 =>
            cases tail0 with
            | zero _ _ w₁ w₂ hw₁ hw₂ hwne hw1 hw2 hnot =>
              obtain ⟨_, hdisc, _⟩ :=
                swap_last_preserves_acyc_and_disconnects hFT hxk
                  (Finset.mem_sdiff.mp hw₁).1 (Finset.mem_sdiff.mp hw₂).1 hwne hw1 hw2 hnot
              exact ⟨xk, hxk, w₁, w₂, hw₁, hw₂, hwne, hw1, hw2, hnot,
                RadoChain.zero x hx a b ha hb hab ha1 hb1 (hdisc p hmem)⟩
        | succ n' ihn =>
          intro x hc hmin_x
          cases hc with
          | step _ x' hx hx' a b ha hb hab ha1 hb1 p hmem tail' =>
            have hmin_x' : ∀ j < n' + 1, ¬ RadoChain G X (Y \ T) (X.erase x₀) u v j x' := by
              intro j hj hc'
              exact hmin_x (j + 1) (by omega)
                (RadoChain.step x x' hx hx' a b ha hb hab ha1 hb1 p hmem hc')
            obtain ⟨xk, hxk, w₁, w₂, hw₁, hw₂, hwne, hw1, hw2, hnot, htail_new⟩ :=
              ihn x' tail' hmin_x'
            have hnot_xk : s(u xk, v xk) ∉ p.1.edges := by
              intro hmem_xk
              have hc1 : RadoChain G X (Y \ T) (X.erase x₀) u v 1 x :=
                RadoChain.step x xk hx hxk a b ha hb hab ha1 hb1 p hmem_xk
                  (RadoChain.zero xk (hFT.sub hxk) w₁ w₂ hw₁ hw₂ hwne hw1 hw2 hnot)
              exact hmin_x 1 (by omega) hc1
            obtain ⟨_, _, hlift⟩ :=
              swap_last_preserves_acyc_and_disconnects hFT hxk
                (Finset.mem_sdiff.mp hw₁).1 (Finset.mem_sdiff.mp hw₂).1 hwne hw1 hw2 hnot
            obtain ⟨p', hp'_edges⟩ := hlift p hnot_xk
            have hx'_ne : x' ≠ xk := fun heq => hnot_xk (heq ▸ hmem)
            have hmem' : s(Function.update u xk w₁ x', Function.update v xk w₂ x') ∈ p'.1.edges := by
              rw [hp'_edges, Function.update_of_ne hx'_ne, Function.update_of_ne hx'_ne]
              exact hmem
            exact ⟨xk, hxk, w₁, w₂, hw₁, hw₂, hwne, hw1, hw2, hnot,
              RadoChain.step x x' hx hx' a b ha hb hab ha1 hb1 p' hmem' htail_new⟩
      have hc_full : RadoChain G X (Y \ T) (X.erase x₀) u v (m + 1) x₀ :=
        RadoChain.step x₀ x₁ hx₀X hx₁S a₀ b₀ ha₀ hb₀ hab₀ ha₀_adj hb₀_adj p₀ hmem₀ tail
      obtain ⟨xk, hxk, w₁, w₂, hw₁, hw₂, hwne, hw1, hw2, hnot, hchain_new⟩ :=
        peel m x₀ hc_full hmin
      obtain ⟨hFT', _, _⟩ :=
        swap_last_preserves_acyc_and_disconnects hFT hxk
          (Finset.mem_sdiff.mp hw₁).1 (Finset.mem_sdiff.mp hw₂).1 hwne hw1 hw2 hnot
      classical
      have hex_j : ∃ j : ℕ, RadoChain G X (Y \ T) (X.erase x₀)
          (Function.update u xk w₁) (Function.update v xk w₂) j x₀ := ⟨m, hchain_new⟩
      set j₀ := Nat.find hex_j
      have hj₀_le : j₀ ≤ m := Nat.find_min' hex_j hchain_new
      obtain ⟨u', v', hFT_final, hpres, hx₀_out⟩ :=
        ih j₀ (by omega) _ _ hFT' (Nat.find_spec hex_j) (fun j hj => Nat.find_min hex_j hj)
      refine ⟨u', v', hFT_final, ?_, hx₀_out⟩
      intro x hx
      rcases hpres x hx with ⟨hu', hv'⟩ | hout
      · by_cases hxk_eq : x = xk
        · subst hxk_eq
          exact Or.inr ⟨by simpa [hu'] using hw₁, by simpa [hv'] using hw₂⟩
        · exact Or.inl ⟨by simpa [Function.update_of_ne hxk_eq] using hu',
                        by simpa [Function.update_of_ne hxk_eq] using hv'⟩
      · exact Or.inr hout

omit [Fintype α] in
/-- Walks in `F_in = forestGraph E_in u v` starting in `Y \ T` stay inside `Y \ T`. -/
private lemma walk_in_sdiff_stays {G : SimpleGraph α} {X Y T : Finset α} {u v : α → α}
    (hFT : IsForestTransversal G X Y X u v)
    {q₁ q₂ : α} (wq : (forestGraph (X.filter fun x => u x ∉ T ∧ v x ∉ T) u v).Walk q₁ q₂)
    (hq₁ : q₁ ∈ Y \ T) : ∀ z ∈ wq.support, z ∈ Y \ T := by
  induction wq with
  | nil =>
    intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hq₁
  | @cons q₁ r q₂ hadj _ ihw =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · exact hq₁
    · obtain ⟨_, xi, hxi, hsq⟩ := hadj
      have hxiX : xi ∈ X := (Finset.mem_filter.mp hxi).1
      have hxi_nt := (Finset.mem_filter.mp hxi).2
      have hrYT : r ∈ Y \ T := by
        rw [Sym2.eq_iff] at hsq
        rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hFT.v_mem xi hxiX, hxi_nt.2⟩
        · exact Finset.mem_sdiff.mpr ⟨hFT.u_mem xi hxiX, hxi_nt.1⟩
      exact ihw hrYT z hrest

open scoped Classical in
omit [Fintype α] in
/-- Bipartite Forest Inequality: for a Forest Transversal `F` and nonempty blocking set `T ⊆ Y`,
    letting `Q` be the set of connected components of `F[Y \ T]` touched by `E_out`,
    we have `T.card + 1 ≤ E_int.card + Q.card`! -/
private lemma bipartite_forest_inequality
    {G : SimpleGraph α} {X Y : Finset α} {u v : α → α}
    (hFT : IsForestTransversal G X Y X u v)
    (yStar : α) {T : Finset α} (hT_ne : T.Nonempty)
    (h_sat : ∀ y ∈ T, endpointCap yStar y ≤ ftDeg X u v y)
    (h_over : ∃ b ∈ T, endpointCap yStar b < ftDeg X u v b) :
    let E_int := X.filter fun x => u x ∈ T ∧ v x ∈ T
    let E_out := X.filter fun x => (u x ∈ T ∧ v x ∉ T) ∨ (v x ∈ T ∧ u x ∉ T)
    let E_in := X.filter fun x => u x ∉ T ∧ v x ∉ T
    let H_in := (forestGraph E_in u v).induce ((Y \ T : Finset α) : Set α)
    let outEnd : α → α := fun x => if u x ∈ T then v x else u x
    ∀ (hout : ∀ x ∈ E_out, outEnd x ∈ Y \ T),
    let Q : Finset H_in.ConnectedComponent :=
      E_out.attach.image (fun x => H_in.connectedComponentMk ⟨outEnd x.1, hout x.1 x.2⟩)
    T.card + 1 ≤ E_int.card + Q.card := by
  classical
  intro E_int E_out E_in H_in outEnd hout Q
  set E_T := X.filter fun x => u x ∈ T ∨ v x ∈ T
  set Y_Q : Finset α := (Y \ T).filter (fun y => ∃ hy : y ∈ Y \ T, H_in.connectedComponentMk ⟨y, hy⟩ ∈ Q)
  set E_in_Q : Finset α := E_in.filter (fun x => u x ∈ Y_Q ∧ v x ∈ Y_Q)
  have hY_Q_sub : Y_Q ⊆ Y \ T := Finset.filter_subset _ _
  have hE_in_sub : E_in ⊆ X := Finset.filter_subset _ _
  have hE_in_Q_sub : E_in_Q ⊆ E_in := Finset.filter_subset _ _
  have hE_in_Q_acyc : (forestGraph E_in_Q u v).IsAcyclic :=
    isAcyclic_mono (forestGraph_mono (hE_in_Q_sub.trans hE_in_sub) u v) hFT.acyc
  have hE_in_Q_comp : E_in_Q.card + Q.card = Y_Q.card := by
    have hid := acyclic_card_edges_add_components (Y := Y_Q) E_in_Q u v
      (fun x hx => (Finset.mem_filter.mp hx).2.1)
      (fun x hx => (Finset.mem_filter.mp hx).2.2)
      (fun x hx => hFT.uv_ne x (hE_in_sub (hE_in_Q_sub hx)))
      (fun x₁ h1 x₂ h2 => hFT.edge_inj x₁ (hE_in_sub (hE_in_Q_sub h1)) x₂ (hE_in_sub (hE_in_Q_sub h2)))
      hE_in_Q_acyc
    set H_Q := (forestGraph E_in_Q u v).induce (Y_Q : Set α)
    have hcard_eq : Fintype.card H_Q.ConnectedComponent = Q.card := by
      let f : H_Q.ConnectedComponent → { c : H_in.ConnectedComponent // c ∈ Q } :=
        fun c => ConnectedComponent.lift
          (fun y => ⟨H_in.connectedComponentMk ⟨y.1, hY_Q_sub y.2⟩, by
            obtain ⟨_, hmemQ⟩ := (Finset.mem_filter.mp y.2).2; exact hmemQ⟩)
          (by
            intro a b w _
            apply Subtype.ext; apply ConnectedComponent.sound
            have lift_in : ∀ {p1 p2 : { y // y ∈ (Y_Q : Set α) }} (ww : H_Q.Walk p1 p2),
                H_in.Reachable ⟨p1.1, hY_Q_sub p1.2⟩ ⟨p2.1, hY_Q_sub p2.2⟩ := by
              intro p1 p2 ww
              induction ww with
              | nil => exact Reachable.refl _
              | @cons p1 z p2 hadj _ ihw =>
                obtain ⟨hne, xe, hxe, hsq⟩ := hadj
                have hadj_in : H_in.Adj ⟨p1.1, hY_Q_sub p1.2⟩ ⟨z.1, hY_Q_sub z.2⟩ :=
                  ⟨hne, xe, hE_in_Q_sub hxe, hsq⟩
                exact (Adj.reachable hadj_in).trans ihw
            exact lift_in w) c
      have hf_bij : Function.Bijective f := by
        constructor
        · intro c₁ c₂ hfeq
          refine ConnectedComponent.ind₂ (fun a b hab => ?_) c₁ c₂ hfeq
          apply ConnectedComponent.sound
          obtain ⟨w⟩ := ConnectedComponent.exact (congrArg Subtype.val hab)
          have lift_Q : ∀ {p1 p2 : { y // y ∈ ((Y \ T : Finset α) : Set α) }} (ww : H_in.Walk p1 p2),
              (hp1 : p1.1 ∈ Y_Q) → (hp2 : p2.1 ∈ Y_Q) → H_Q.Reachable ⟨p1.1, hp1⟩ ⟨p2.1, hp2⟩ := by
            intro p1 p2 ww hp1 hp2
            induction ww with
            | nil => exact Reachable.refl _
            | @cons p1 z p2 hadj _ ihw =>
              have hz_Q : z.1 ∈ Y_Q := by
                rw [Finset.mem_filter]; refine ⟨z.2, z.2, ?_⟩
                rw [← ConnectedComponent.sound (Adj.reachable hadj)]
                obtain ⟨_, hm⟩ := (Finset.mem_filter.mp hp1).2; exact hm
              obtain ⟨hne, xe, hxe, hsq⟩ := hadj
              have hxe_Q : xe ∈ E_in_Q := by
                rw [Finset.mem_filter]; refine ⟨hxe, ?_⟩
                rw [Sym2.eq_iff] at hsq
                rcases hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨h1 ▸ hp1, h2 ▸ hz_Q⟩
                · exact ⟨h2 ▸ hz_Q, h1 ▸ hp1⟩
              have hadj_Q : H_Q.Adj ⟨p1.1, hp1⟩ ⟨z.1, hz_Q⟩ := ⟨hne, xe, hxe_Q, hsq⟩
              exact (Adj.reachable hadj_Q).trans (ihw hz_Q hp2)
          exact lift_Q w a.2 b.2
        · rintro ⟨c, hcQ⟩
          obtain ⟨y, hy⟩ := c.exists_rep
          have hyQ : y.1 ∈ Y_Q := by
            rw [Finset.mem_filter]
            refine ⟨y.2, y.2, ?_⟩
            change Quot.mk H_in.Reachable y ∈ Q
            rw [hy]; exact hcQ
          exact ⟨H_Q.connectedComponentMk ⟨y.1, hyQ⟩, Subtype.ext hy⟩
      rw [Fintype.card_of_bijective hf_bij, Fintype.card_coe]
    dsimp only [H_Q] at hcard_eq
    omega
  set V_Q : Finset α := T ∪ Y_Q
  set S_Q : Finset α := E_int ∪ E_out ∪ E_in_Q
  have hS_Q_sub : S_Q ⊆ X :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (hE_in_Q_sub.trans hE_in_sub)
  have hS_Q_u : ∀ x ∈ S_Q, u x ∈ V_Q := by
    intro x hx
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp h1).2.1
      · by_cases hu : u x ∈ T
        · exact Finset.mem_union_left _ hu
        · apply Finset.mem_union_right
          have hmem_out : outEnd x = u x := by simp [outEnd, hu]
          have huYT : u x ∈ Y \ T := hmem_out ▸ hout x h2
          rw [Finset.mem_filter]; refine ⟨huYT, huYT, ?_⟩
          have hceq : H_in.connectedComponentMk ⟨u x, huYT⟩ = H_in.connectedComponentMk ⟨outEnd x, hout x h2⟩ := by
            congr 1; exact Subtype.ext hmem_out.symm
          rw [hceq]
          exact Finset.mem_image.mpr ⟨⟨x, h2⟩, Finset.mem_attach _ _, rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp h3).2.1
  have hS_Q_v : ∀ x ∈ S_Q, v x ∈ V_Q := by
    intro x hx
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp h1).2.2
      · by_cases hv : v x ∈ T
        · exact Finset.mem_union_left _ hv
        · apply Finset.mem_union_right
          have hu : u x ∈ T := by
            rcases (Finset.mem_filter.mp h2).2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hv
          have hmem_out : outEnd x = v x := by simp [outEnd, hu]
          have hvYT : v x ∈ Y \ T := hmem_out ▸ hout x h2
          rw [Finset.mem_filter]; refine ⟨hvYT, hvYT, ?_⟩
          have hceq : H_in.connectedComponentMk ⟨v x, hvYT⟩ = H_in.connectedComponentMk ⟨outEnd x, hout x h2⟩ := by
            congr 1; exact Subtype.ext hmem_out.symm
          rw [hceq]
          exact Finset.mem_image.mpr ⟨⟨x, h2⟩, Finset.mem_attach _ _, rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp h3).2.2
  have hS_Q_le : S_Q.card + 1 ≤ V_Q.card :=
    acyclic_card_edges_le (hT_ne.mono Finset.subset_union_left) S_Q u v hS_Q_u hS_Q_v
      (fun x hx => hFT.uv_ne x (hS_Q_sub hx))
      (fun x₁ h1 x₂ h2 => hFT.edge_inj x₁ (hS_Q_sub h1) x₂ (hS_Q_sub h2))
      (isAcyclic_mono (forestGraph_mono hS_Q_sub u v) hFT.acyc)
  have hV_Q_card : V_Q.card = T.card + Y_Q.card := by
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]; intro y hyT hyQ
    exact (Finset.mem_sdiff.mp (hY_Q_sub hyQ)).2 hyT
  have hd_int_out : Disjoint E_int E_out := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
    · exact hnv h1'.2
    · exact hnu h1'.1
  have hS_Q_card : S_Q.card = E_int.card + E_out.card + E_in_Q.card := by
    have hd2 : Disjoint (E_int ∪ E_out) E_in_Q := by
      rw [Finset.disjoint_left]; intro x h12 h3
      have h3' := (Finset.mem_filter.mp (hE_in_Q_sub h3)).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact h3'.1 (Finset.mem_filter.mp h1).2.1
      · rcases (Finset.mem_filter.mp h2).2 with ⟨hu, _⟩ | ⟨hv, _⟩
        · exact h3'.1 hu
        · exact h3'.2 hv
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd_int_out]
  have hET_part : E_T.card = E_int.card + E_out.card := by
    have hu : E_int ∪ E_out = E_T := by
      ext x; simp only [E_int, E_out, E_T, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hu, Finset.card_union_of_disjoint hd_int_out]
  have hdeg_sum_T : 2 * T.card ≤ 2 * E_int.card + E_out.card := by
    have hsum_eq : ∑ y ∈ T, ftDeg X u v y = E_T.card + E_int.card :=
      sum_ftDeg_eq_touch_add_internal X T u v hFT.uv_ne
    obtain ⟨b, hbT, hb_gt⟩ := h_over
    have hsum_cap : ∑ y ∈ T, endpointCap yStar y + 1 ≤ ∑ y ∈ T, ftDeg X u v y := by
      have hlt := Finset.sum_lt_sum h_sat ⟨b, hbT, hb_gt⟩; omega
    have hcap_bound : 2 * T.card ≤ ∑ y ∈ T, endpointCap yStar y + 1 := by
      by_cases hy : yStar ∈ T
      · have : ∑ y ∈ T, endpointCap yStar y = 2 * T.card - 1 := by
          rw [← Finset.add_sum_erase _ _ hy]
          have h1 : endpointCap yStar yStar = 1 := by simp [endpointCap]
          have h2 : ∑ y ∈ T.erase yStar, endpointCap yStar y = ∑ _ ∈ T.erase yStar, 2 := by
            apply Finset.sum_congr rfl; intro y hy'; simp [endpointCap, (Finset.mem_erase.mp hy').1]
          rw [h1, h2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy]
          have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne; omega
        omega
      · have : ∑ y ∈ T, endpointCap yStar y = 2 * T.card := by
          have h2 : ∑ y ∈ T, endpointCap yStar y = ∑ _ ∈ T, 2 := by
            apply Finset.sum_congr rfl; intro y hyT
            have hne : y ≠ yStar := fun h => hy (h ▸ hyT); simp [endpointCap, hne]
          rw [h2, Finset.sum_const, smul_eq_mul]; omega
        omega
    omega
  omega

omit [Fintype α] in
/-- Walking a path `p` in `F` starting in `outEnd x`'s `F_in`-component: either every edge
    of `ww` lies in `E_in` (so the endpoint is `F_in`-reachable), OR the FIRST edge not in `E_in`
    is an edge `xe ∈ E_out` with `outEnd xe` in `outEnd x`'s `F_in`-component and `s(u xe, v xe) ∈ ww.edges`! -/
private lemma walk_first_exit_edge {G : SimpleGraph α} {X Y T : Finset α} {u v : α → α}
    (hFT : IsForestTransversal G X Y X u v)
    {start : α} (hstart : start ∈ Y \ T)
    {p1 p2 : α} (ww : (forestGraph X u v).Walk p1 p2)
    (hr1 : (forestGraph (X.filter fun x => u x ∉ T ∧ v x ∉ T) u v).Reachable start p1) :
    (forestGraph (X.filter fun x => u x ∉ T ∧ v x ∉ T) u v).Reachable start p2 ∨
    ∃ xe ∈ X.filter (fun x => (u x ∈ T ∧ v x ∉ T) ∨ (v x ∈ T ∧ u x ∉ T)),
      s(u xe, v xe) ∈ ww.edges ∧
      (forestGraph (X.filter fun x => u x ∉ T ∧ v x ∉ T) u v).Reachable start
        (if u xe ∈ T then v xe else u xe) := by
  classical
  set E_in := X.filter fun x => u x ∉ T ∧ v x ∉ T
  induction ww with
  | nil => exact Or.inl hr1
  | @cons p1 z p2 hadj rest ihw =>
    have hcons_tail : ∀ e, e ∈ rest.edges → e ∈ (Walk.cons hadj rest).edges := by
      intro e he; rw [Walk.edges_cons, List.mem_cons]; exact Or.inr he
    have hcons_head : ∀ e, s(p1, z) = e → e ∈ (Walk.cons hadj rest).edges := by
      intro e he; rw [Walk.edges_cons, List.mem_cons]; exact Or.inl he.symm
    obtain ⟨hne_pz, xe, hxeX, hseq⟩ := hadj
    by_cases hxe_in : xe ∈ E_in
    · have hadj_in : (forestGraph E_in u v).Adj p1 z := ⟨hne_pz, xe, hxe_in, hseq⟩
      rcases ihw (hr1.trans (Adj.reachable hadj_in)) with hr2 | ⟨xe', h1, h2, h3⟩
      · exact Or.inl hr2
      · exact Or.inr ⟨xe', h1, hcons_tail _ h2, h3⟩
    · have hp1YT : p1 ∈ Y \ T := by
        obtain ⟨w1⟩ := hr1
        exact walk_in_sdiff_stays hFT w1 hstart p1 (Walk.end_mem_support w1)
      have hp1_notT : p1 ∉ T := (Finset.mem_sdiff.mp hp1YT).2
      have hnot_in : ¬ (u xe ∉ T ∧ v xe ∉ T) := fun h => hxe_in (Finset.mem_filter.mpr ⟨hxeX, h⟩)
      have hxe_out_end : xe ∈ X.filter (fun x => (u x ∈ T ∧ v x ∉ T) ∨ (v x ∈ T ∧ u x ∉ T)) ∧
          (if u xe ∈ T then v xe else u xe) = p1 := by
        rw [Sym2.eq_iff] at hseq
        rcases hseq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hu_nt : u xe ∉ T := h1 ▸ hp1_notT
          have hv_T : v xe ∈ T := by tauto
          exact ⟨Finset.mem_filter.mpr ⟨hxeX, Or.inr ⟨hv_T, hu_nt⟩⟩,
            by simp only [hu_nt, ↓reduceIte, h1]⟩
        · have hv_nt : v xe ∉ T := h1 ▸ hp1_notT
          have hu_T : u xe ∈ T := by tauto
          exact ⟨Finset.mem_filter.mpr ⟨hxeX, Or.inl ⟨hu_T, hv_nt⟩⟩,
            by simp only [hu_T, ↓reduceIte, h1]⟩
      exact Or.inr ⟨xe, hxe_out_end.1, hcons_head _ hseq, hxe_out_end.2 ▸ hr1⟩

omit [Fintype α] in
/-- Same helper stopping early if we hit a target edge `s(u c, v c) ∈ ww.edges` first. -/
private lemma walk_hit_target_or_exit {G : SimpleGraph α} {X Y T : Finset α} {u v : α → α}
    (hFT : IsForestTransversal G X Y X u v)
    {start : α} (hstart : start ∈ Y \ T) {c : α} (hcX : c ∈ X)
    {p1 p2 : α} (ww : (forestGraph X u v).Walk p1 p2)
    (hmc : s(u c, v c) ∈ ww.edges)
    (hr1 : (forestGraph (X.filter fun x => u x ∉ T ∧ v x ∉ T) u v).Reachable start p1) :
    (∃ bc ∈ Y \ T, G.Adj c bc ∧
      (forestGraph (X.filter fun x => u x ∉ T ∧ v x ∉ T) u v).Reachable start bc) ∨
    ∃ xe ∈ X.filter (fun x => (u x ∈ T ∧ v x ∉ T) ∨ (v x ∈ T ∧ u x ∉ T)),
      s(u xe, v xe) ∈ ww.edges ∧
      (forestGraph (X.filter fun x => u x ∉ T ∧ v x ∉ T) u v).Reachable start
        (if u xe ∈ T then v xe else u xe) := by
  classical
  set E_in := X.filter fun x => u x ∉ T ∧ v x ∉ T
  induction ww with
  | nil => simp at hmc
  | @cons p1 z p2 hadj rest ihw =>
    rw [Walk.edges_cons, List.mem_cons] at hmc
    have hp1YT : p1 ∈ Y \ T := by
      obtain ⟨w1⟩ := hr1
      exact walk_in_sdiff_stays hFT w1 hstart p1 (Walk.end_mem_support w1)
    rcases hmc with heq_c | hrest_c
    · have hc_adj : G.Adj c p1 := by
        rw [Sym2.eq_iff] at heq_c
        rcases heq_c with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hFT.adj_u c hcX
        · exact h2 ▸ hFT.adj_v c hcX
      exact Or.inl ⟨p1, hp1YT, hc_adj, hr1⟩
    · have hcons_tail : ∀ e, e ∈ rest.edges → e ∈ (Walk.cons hadj rest).edges := by
        intro e he; rw [Walk.edges_cons, List.mem_cons]; exact Or.inr he
      have hcons_head : ∀ e, s(p1, z) = e → e ∈ (Walk.cons hadj rest).edges := by
        intro e he; rw [Walk.edges_cons, List.mem_cons]; exact Or.inl he.symm
      obtain ⟨hne_pz, xe, hxeX, hseq⟩ := hadj
      by_cases hxe_in : xe ∈ E_in
      · have hadj_in : (forestGraph E_in u v).Adj p1 z := ⟨hne_pz, xe, hxe_in, hseq⟩
        rcases ihw hrest_c (hr1.trans (Adj.reachable hadj_in)) with h1 | ⟨xe', h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨xe', h1, hcons_tail _ h2, h3⟩
      · have hp1_notT : p1 ∉ T := (Finset.mem_sdiff.mp hp1YT).2
        have hnot_in : ¬ (u xe ∉ T ∧ v xe ∉ T) := fun h => hxe_in (Finset.mem_filter.mpr ⟨hxeX, h⟩)
        have hxe_out_end : xe ∈ X.filter (fun x => (u x ∈ T ∧ v x ∉ T) ∨ (v x ∈ T ∧ u x ∉ T)) ∧
            (if u xe ∈ T then v xe else u xe) = p1 := by
          rw [Sym2.eq_iff] at hseq
          rcases hseq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hu_nt : u xe ∉ T := h1 ▸ hp1_notT
            have hv_T : v xe ∈ T := by tauto
            exact ⟨Finset.mem_filter.mpr ⟨hxeX, Or.inr ⟨hv_T, hu_nt⟩⟩,
              by simp only [hu_nt, ↓reduceIte, h1]⟩
          · have hv_nt : v xe ∉ T := h1 ▸ hp1_notT
            have hu_T : u xe ∈ T := by tauto
            exact ⟨Finset.mem_filter.mpr ⟨hxeX, Or.inl ⟨hu_T, hv_nt⟩⟩,
              by simp only [hu_T, ↓reduceIte, h1]⟩
        exact Or.inr ⟨xe, hxe_out_end.1, hcons_head _ hseq, hxe_out_end.2 ▸ hr1⟩

omit [Fintype α] in
/-- **Theorem 6 (`forest_transversal_blocking_unblock_rado`)**:
    Under `(*)`, for **EVERY** Forest Transversal `F` and **EVERY** nonempty blocking set
    `T ⊆ Y` (`∀ y ∈ T, ftDeg X u v y ≥ endpointCap yStar y` and `∃ b ∈ T, ftDeg X u v b > endpointCap yStar b`),
    there ALWAYS exists a Forest Transversal `F'` (via either a 1-endpoint pivot on `E_F(T, T)`
    or a shortest pure-outside Rado chain from some `x₀ ∈ E_T`) such that:
    - `∀ z ∈ T, ftDeg X u' v' z ≤ ftDeg X u v z`, AND
    - `∃ z₀ ∈ T, ftDeg X u' v' z₀ < ftDeg X u v z₀`!
    (Proved unconditionally via the Bipartite Forest Inequality `|E_int| + q ≥ |T| + 1`
    and the DAG Trapped-Edge Theorem!) -/
theorem forest_transversal_blocking_unblock_rado
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hStar : SatisfiesStarCond G X Y)
    {u v : α → α} (hFT : IsForestTransversal G X Y X u v)
    (yStar : α) {T : Finset α} (hT_sub : T ⊆ Y) (hT_ne : T.Nonempty)
    (h_sat : ∀ y ∈ T, endpointCap yStar y ≤ ftDeg X u v y)
    (h_over : ∃ b ∈ T, endpointCap yStar b < ftDeg X u v b) :
    ∃ u' v' : α → α, IsForestTransversal G X Y X u' v' ∧
      (∀ z ∈ T, ftDeg X u' v' z ≤ ftDeg X u v z) ∧
      (∃ z₀ ∈ T, ftDeg X u' v' z₀ < ftDeg X u v z₀) := by
  classical
  -- Case 1: Some internal edge `e_{x₀} ∈ E_F(T, T)` has an outside neighbor `w ∈ Y \ T`
  by_cases h_int_out : ∃ x₀ ∈ X, u x₀ ∈ T ∧ v x₀ ∈ T ∧ ∃ w ∈ Y \ T, G.Adj x₀ w
  · obtain ⟨x₀, hx₀, hu₀, hv₀, w, hwYS, hwAdj⟩ := h_int_out
    obtain ⟨u', v', hFT', hle, hlt, _⟩ :=
      forest_transversal_internal_edge_pivot hFT hx₀ hu₀ hv₀
        (Finset.mem_sdiff.mp hwYS).1 (Finset.mem_sdiff.mp hwYS).2 hwAdj
    exact ⟨u', v', hFT', hle, hlt⟩
  -- Case 2: Condition `(†)` holds: every `e_x ∈ E_F(T, T)` has `N_G(x) ∩ (Y \ T) = ∅`
  push Not at h_int_out
  set E_T := X.filter fun x => u x ∈ T ∨ v x ∈ T
  set E_int := X.filter fun x => u x ∈ T ∧ v x ∈ T
  set E_out := X.filter fun x => (u x ∈ T ∧ v x ∉ T) ∨ (v x ∈ T ∧ u x ∉ T)
  set E_in := X.filter fun x => u x ∉ T ∧ v x ∉ T
  -- If ANY `x₀ ∈ E_T` admits a pure-outside `RadoChain` in `X.erase x₀`, we win!
  by_cases h_rado : ∃ x₀ ∈ E_T, ∃ k : ℕ, RadoChain G X (Y \ T) (X.erase x₀) u v k x₀
  · obtain ⟨x₀, hx₀ET, hex_k⟩ := h_rado
    have hx₀X : x₀ ∈ X := (Finset.mem_filter.mp hx₀ET).1
    have htouch₀ : u x₀ ∈ T ∨ v x₀ ∈ T := (Finset.mem_filter.mp hx₀ET).2
    have hFT_del : IsForestTransversal G X Y (X.erase x₀) u v :=
      { sub := Finset.erase_subset _ _
        u_mem := fun x hx => hFT.u_mem x (Finset.mem_of_mem_erase hx)
        v_mem := fun x hx => hFT.v_mem x (Finset.mem_of_mem_erase hx)
        uv_ne := fun x hx => hFT.uv_ne x (Finset.mem_of_mem_erase hx)
        adj_u := fun x hx => hFT.adj_u x (Finset.mem_of_mem_erase hx)
        adj_v := fun x hx => hFT.adj_v x (Finset.mem_of_mem_erase hx)
        edge_inj := fun x₁ h1 x₂ h2 =>
          hFT.edge_inj x₁ (Finset.mem_of_mem_erase h1) x₂ (Finset.mem_of_mem_erase h2)
        acyc := isAcyclic_mono (forestGraph_mono (Finset.erase_subset _ _) u v) hFT.acyc }
    set k₀ := Nat.find hex_k
    obtain ⟨u', v', hFT', hpres, hx₀_out⟩ :=
      augment_outside_radoChain hx₀X k₀ u v hFT_del
        (Nat.find_spec hex_k) (fun j hj => Nat.find_min hex_k hj)
    have hsub_T : ∀ z ∈ T, (X.filter fun x => u' x = z ∨ v' x = z) ⊆
        (X.filter fun x => u x = z ∨ v x = z) := by
      intro z hzT x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      by_cases hx0 : x = x₀
      · subst hx0
        rcases hx.2 with rfl | rfl
        · exact absurd hzT (Finset.mem_sdiff.mp hx₀_out.1).2
        · exact absurd hzT (Finset.mem_sdiff.mp hx₀_out.2).2
      · rcases hpres x (Finset.mem_erase.mpr ⟨hx0, hx.1⟩) with ⟨hu', hv'⟩ | ⟨hu_out, hv_out⟩
        · rw [← hu', ← hv']; exact hx.2
        · rcases hx.2 with rfl | rfl
          · exact absurd hzT (Finset.mem_sdiff.mp hu_out).2
          · exact absurd hzT (Finset.mem_sdiff.mp hv_out).2
    refine ⟨u', v', hFT', fun z hz => Finset.card_le_card (hsub_T z hz), ?_⟩
    obtain ⟨z₀, hz₀T, hz₀_inc⟩ : ∃ z₀ ∈ T, u x₀ = z₀ ∨ v x₀ = z₀ := by
      rcases htouch₀ with hu | hv
      · exact ⟨u x₀, hu, Or.inl rfl⟩
      · exact ⟨v x₀, hv, Or.inr rfl⟩
    refine ⟨z₀, hz₀T, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_T z₀ hz₀T, ?_⟩)⟩
    intro heq
    have hmem_old : x₀ ∈ X.filter (fun x => u x = z₀ ∨ v x = z₀) :=
      Finset.mem_filter.mpr ⟨hx₀X, hz₀_inc⟩
    rw [← heq, Finset.mem_filter] at hmem_old
    rcases hmem_old.2 with rfl | rfl
    · exact (Finset.mem_sdiff.mp hx₀_out.1).2 hz₀T
    · exact (Finset.mem_sdiff.mp hx₀_out.2).2 hz₀T
  -- Derive a CONTRADICTION assuming NO `x₀ ∈ E_T` admits a pure-outside `RadoChain`!
  exfalso
  push Not at h_rado
  let stepOut : α → α → Prop := fun x x' =>
    x' ∈ X ∧ ∃ w₁ ∈ Y \ T, ∃ w₂ ∈ Y \ T, w₁ ≠ w₂ ∧ G.Adj x w₁ ∧ G.Adj x w₂ ∧
      ∃ p : (forestGraph X u v).Path w₁ w₂, s(u x', v x') ∈ p.1.edges
  let reachOut : α → α → Prop := Relation.ReflTransGen stepOut
  let R : α → Finset α := fun x => X.filter (reachOut x)
  -- Helper: any path `p` lifted from `forestGraph (X.erase x₀) u v` avoids `s(u x₀, v x₀)`!
  have h_not_mem_erased : ∀ {x₀ : α} (hx₀X : x₀ ∈ X) {a b : α}
      (wd : (forestGraph (X.erase x₀) u v).Walk a b) {e : Sym2 α},
      e = s(u x₀, v x₀) →
      e ∉ (wd.map (Hom.ofLE (forestGraph_mono (Finset.erase_subset _ _) u v))).toPath.1.edges := by
    intro x₀ hx₀X a b wd e he hmem
    have hm1 := Walk.edges_toPath_subset_edges _ hmem
    rw [Walk.edges_map, List.mem_map] at hm1
    obtain ⟨e', he', heq'⟩ := hm1
    have he'_eq : e' = s(u x₀, v x₀) := by simpa [he] using heq'
    rw [he'_eq] at he'
    obtain ⟨_, x', hx', hsq'⟩ := Walk.adj_of_mem_edges wd he'
    have := hFT.edge_inj x₀ hx₀X x' (Finset.mem_of_mem_erase hx') hsq'
    exact (Finset.mem_erase.mp hx').1 this.symm
  -- Sublemma 6a: For any `x₀ ∈ E_T` and any `y ∈ R x₀`, every `(w₁, w₂) ⊆ N_G(y) ∩ (Y \ T)`
  -- is reachable in `forestGraph (X.erase x₀) u v`!
  have h_no_escape_del : ∀ x₀ ∈ E_T, ∀ y ∈ R x₀,
      ∀ w₁ ∈ Y \ T, ∀ w₂ ∈ Y \ T, w₁ ≠ w₂ → G.Adj y w₁ → G.Adj y w₂ →
      (forestGraph (X.erase x₀) u v).Reachable w₁ w₂ := by
    intro x₀ hx₀ET y hyR w₁ hw₁ w₂ hw₂ hne12 h1 h2
    have hx₀X : x₀ ∈ X := (Finset.mem_filter.mp hx₀ET).1
    have hdel_eq : forestGraph (X.erase x₀) u v = (forestGraph X u v).deleteEdges {s(u x₀, v x₀)} :=
      forestGraph_erase_eq_deleteEdges hx₀X hFT.edge_inj
    have hdel_le : forestGraph (X.erase x₀) u v ≤ forestGraph X u v :=
      forestGraph_mono (Finset.erase_subset _ _) u v
    by_contra hnot_del
    suffices ∀ a, Relation.ReflTransGen stepOut a y → a ∈ X →
        ∃ k : ℕ, RadoChain G X (Y \ T) (X.erase x₀) u v k a by
      obtain ⟨k, hc⟩ := this x₀ (Finset.mem_filter.mp hyR).2 hx₀X
      exact h_rado x₀ hx₀ET k hc
    intro a hra
    refine Relation.ReflTransGen.head_induction_on hra ?_ ?_
    · intro hyX
      exact ⟨0, RadoChain.zero y hyX w₁ w₂ hw₁ hw₂ hne12 h1 h2 hnot_del⟩
    · intro a b hstep _ ih_r haX
      obtain ⟨hbX, a1, ha1, a2, ha2, hne_a, hadj1, hadj2, p, hmem_b⟩ := hstep
      by_cases huse0 : s(u x₀, v x₀) ∈ p.1.edges
      · have hnot_a : ¬ (forestGraph (X.erase x₀) u v).Reachable a1 a2 :=
          hdel_eq ▸ not_reachable_deleteEdges_of_mem_path hFT.acyc p huse0
        exact ⟨0, RadoChain.zero a haX a1 a2 ha1 ha2 hne_a hadj1 hadj2 hnot_a⟩
      · have hne_b0 : b ≠ x₀ := fun heq => huse0 (heq ▸ hmem_b)
        have hlift : ∀ {p1 p2 : α} (ww : (forestGraph X u v).Walk p1 p2),
            s(u x₀, v x₀) ∉ ww.edges →
            ∃ ww' : (forestGraph (X.erase x₀) u v).Walk p1 p2,
              ww'.map (Hom.ofLE hdel_le) = ww := by
          intro p1 p2 ww hww
          induction ww with
          | nil => exact ⟨.nil, rfl⟩
          | @cons p1 z p2 hadj rest ihw =>
            have h1' : s(p1, z) ≠ s(u x₀, v x₀) := fun h => hww (by simp [Walk.edges_cons, h])
            have h2' : s(u x₀, v x₀) ∉ rest.edges := fun h => hww (by simp [Walk.edges_cons, h])
            have hadj_d : (forestGraph (X.erase x₀) u v).Adj p1 z := by
              rw [hdel_eq, SimpleGraph.deleteEdges_adj]; exact ⟨hadj, h1'⟩
            obtain ⟨ww', hww'⟩ := ihw h2'
            exact ⟨.cons hadj_d ww', by simp [Walk.map_cons, hww']⟩
        obtain ⟨wdel, hwdel⟩ := hlift p.1 huse0
        have hed_eq : wdel.edges = p.1.edges := by rw [← hwdel]; simp [Walk.edges_map]
        have hsup_eq : wdel.support = p.1.support := by rw [← hwdel]; simp [Walk.support_map]
        let pdel : (forestGraph (X.erase x₀) u v).Path a1 a2 :=
          ⟨wdel, ⟨⟨by rw [hed_eq]; exact p.2.edges_nodup⟩, by rw [hsup_eq]; exact p.2.support_nodup⟩⟩
        obtain ⟨k, htail⟩ := ih_r hbX
        exact ⟨k + 1, RadoChain.step a b haX (Finset.mem_erase.mpr ⟨hne_b0, hbX⟩)
          a1 a2 ha1 ha2 hne_a hadj1 hadj2 pdel (by rw [hed_eq]; exact hmem_b) htail⟩
  -- Strict DAG asymmetry on `E_T`
  have h_dag_asym : ∀ x₁ ∈ E_T, ∀ x₂ ∈ E_T, x₁ ≠ x₂ → x₁ ∈ R x₂ → x₂ ∉ R x₁ := by
    intro x₁ hx₁ET x₂ hx₂ET hne12 h12 h21
    have hreach12 : reachOut x₂ x₁ := (Finset.mem_filter.mp h12).2
    have hreach21 : reachOut x₁ x₂ := (Finset.mem_filter.mp h21).2
    cases hreach12 with
    | refl => exact hne12 rfl
    | @tail y _ h2y hstep_y1 =>
      obtain ⟨_, w₁, hw₁, w₂, hw₂, hne_w, hadj1, hadj2, p, hmem_x1⟩ := hstep_y1
      have hyX : y ∈ X := by
        cases h2y with
        | refl => exact (Finset.mem_filter.mp hx₂ET).1
        | tail _ hs => exact hs.1
      have hyR1 : y ∈ R x₁ := Finset.mem_filter.mpr ⟨hyX, hreach21.trans h2y⟩
      have hreach_del := h_no_escape_del x₁ hx₁ET y hyR1 w₁ hw₁ w₂ hw₂ hne_w hadj1 hadj2
      have hdel_eq : forestGraph (X.erase x₁) u v = (forestGraph X u v).deleteEdges {s(u x₁, v x₁)} :=
        forestGraph_erase_eq_deleteEdges (Finset.mem_filter.mp hx₁ET).1 hFT.edge_inj
      exact (hdel_eq ▸ not_reachable_deleteEdges_of_mem_path hFT.acyc p hmem_x1) hreach_del
  let outEnd : α → α := fun x => if u x ∈ T then v x else u x
  have houtEnd_mem : ∀ x ∈ E_out, outEnd x ∈ Y \ T := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    have hcond := (Finset.mem_filter.mp hx).2
    simp only [outEnd]
    by_cases hu : u x ∈ T
    · simp only [hu, ↓reduceIte]
      rcases hcond with ⟨_, hv⟩ | ⟨_, hnu⟩
      · exact Finset.mem_sdiff.mpr ⟨hFT.v_mem x hxX, hv⟩
      · exact absurd hu hnu
    · simp only [hu, ↓reduceIte]
      exact Finset.mem_sdiff.mpr ⟨hFT.u_mem x hxX, hu⟩
  have houtEnd_adj : ∀ x ∈ E_out, G.Adj x (outEnd x) := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    simp only [outEnd]; split
    · exact hFT.adj_v x hxX
    · exact hFT.adj_u x hxX
  have hE_in_sub : E_in ⊆ X := Finset.filter_subset _ _
  have hE_out_sub_ET : E_out ⊆ E_T := by
    intro x hx; rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by rcases hx.2 with ⟨hu, _⟩ | ⟨hv, _⟩; exact Or.inl hu; exact Or.inr hv⟩
  -- Sublemma 6b: Every `x ∈ E_out` has a trapped `xStar ∈ E_out` in the same `F_in`-component!
  have h_trapped_exists : ∀ n, ∀ x ∈ E_out, (R x ∩ E_T).card ≤ n →
      ∃ xStar ∈ E_out, (forestGraph E_in u v).Reachable (outEnd x) (outEnd xStar) ∧
        (∀ x' ∈ E_T, x' ∈ R xStar → x' = xStar) := by
    intro n
    induction n with
    | zero =>
      intro x hx hcard
      have hx_in : x ∈ R x ∩ E_T :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, Relation.ReflTransGen.refl⟩,
          hE_out_sub_ET hx⟩
      have hpos : 0 < (R x ∩ E_T).card := Finset.card_pos.mpr ⟨x, hx_in⟩
      omega
    | succ n ih =>
      intro x hx hcard
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      by_cases htrap : ∀ x' ∈ E_T, x' ∈ R x → x' = x
      · exact ⟨x, hx, Reachable.refl _, htrap⟩
      · push Not at htrap
        obtain ⟨x_bad, hx_bad_ET, hx_bad_R, hx_bad_ne⟩ := htrap
        have hex_exit : ∃ x'' ∈ E_out, x'' ≠ x ∧ x'' ∈ R x ∧
            (forestGraph E_in u v).Reachable (outEnd x) (outEnd x'') := by
          suffices ∀ a, Relation.ReflTransGen stepOut a x_bad → a ∈ R x →
              (∃ b ∈ Y \ T, G.Adj a b ∧ (forestGraph E_in u v).Reachable (outEnd x) b) →
              ∃ x'' ∈ E_out, x'' ≠ x ∧ x'' ∈ R x ∧
                (forestGraph E_in u v).Reachable (outEnd x) (outEnd x'') by
            exact this x (Finset.mem_filter.mp hx_bad_R).2
              (Finset.mem_filter.mpr ⟨hxX, Relation.ReflTransGen.refl⟩)
              ⟨outEnd x, houtEnd_mem x hx, houtEnd_adj x hx, Reachable.refl _⟩
          intro a hra
          refine Relation.ReflTransGen.head_induction_on hra ?_ ?_
          · intro hbadR ⟨b, hbYT, hbad_adj_b, hreach_xb⟩
            have hbadX : x_bad ∈ X := (Finset.mem_filter.mp hx_bad_ET).1
            have hbad_touch : u x_bad ∈ T ∨ v x_bad ∈ T := (Finset.mem_filter.mp hx_bad_ET).2
            by_cases hbad_int : u x_bad ∈ T ∧ v x_bad ∈ T
            · exact False.elim (h_int_out x_bad hbadX hbad_int.1 hbad_int.2 b hbYT hbad_adj_b)
            · have hbad_out : x_bad ∈ E_out := Finset.mem_filter.mpr ⟨hbadX, by tauto⟩
              by_cases hb_eq : b = outEnd x_bad
              · exact ⟨x_bad, hbad_out, hx_bad_ne, hbadR, hb_eq ▸ hreach_xb⟩
              · obtain ⟨wd⟩ := h_no_escape_del x (hE_out_sub_ET hx) x_bad hbadR
                  b hbYT (outEnd x_bad) (houtEnd_mem x_bad hbad_out) hb_eq hbad_adj_b (houtEnd_adj x_bad hbad_out)
                let p_ba : (forestGraph X u v).Path b (outEnd x_bad) :=
                  (wd.map (Hom.ofLE (forestGraph_mono (Finset.erase_subset _ _) u v))).toPath
                rcases walk_first_exit_edge hFT (houtEnd_mem x hx) p_ba.1 hreach_xb with hreach_end | ⟨xe, hxe_out, hxe_mem, hxe_r⟩
                · exact ⟨x_bad, hbad_out, hx_bad_ne, hbadR, hreach_end⟩
                · have hxe_ne : xe ≠ x := fun heq => h_not_mem_erased hxX wd (by rw [heq]) hxe_mem
                  have hxe_R : xe ∈ R x := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxe_out).1,
                    Relation.ReflTransGen.tail (Finset.mem_filter.mp hbadR).2
                      ⟨(Finset.mem_filter.mp hxe_out).1, b, hbYT, outEnd x_bad, houtEnd_mem x_bad hbad_out,
                        hb_eq, hbad_adj_b, houtEnd_adj x_bad hbad_out, p_ba, hxe_mem⟩⟩
                  exact ⟨xe, hxe_out, hxe_ne, hxe_R, hxe_r⟩
          · intro a c hstep _ ih_c haR ⟨b, hbYT, ha_adj_b, hreach_xb⟩
            obtain ⟨hcX, w₁, hw₁, w₂, hw₂, hne12, hadj1, hadj2, p, hmem_c⟩ := hstep
            have hcR : c ∈ R x := Finset.mem_filter.mpr ⟨hcX, Relation.ReflTransGen.tail (Finset.mem_filter.mp haR).2
              ⟨hcX, w₁, hw₁, w₂, hw₂, hne12, hadj1, hadj2, p, hmem_c⟩⟩
            have hr_w1_or_exit : (forestGraph E_in u v).Reachable (outEnd x) w₁ ∨
                ∃ x'' ∈ E_out, x'' ≠ x ∧ x'' ∈ R x ∧
                  (forestGraph E_in u v).Reachable (outEnd x) (outEnd x'') := by
              by_cases hbw : b = w₁
              · exact Or.inl (hbw ▸ hreach_xb)
              · obtain ⟨wd⟩ := h_no_escape_del x (hE_out_sub_ET hx) a haR b hbYT w₁ hw₁ hbw ha_adj_b hadj1
                let pbw : (forestGraph X u v).Path b w₁ :=
                  (wd.map (Hom.ofLE (forestGraph_mono (Finset.erase_subset _ _) u v))).toPath
                rcases walk_first_exit_edge hFT (houtEnd_mem x hx) pbw.1 hreach_xb with h1 | ⟨xe, hxe_out, hxe_mem, hxe_r⟩
                · exact Or.inl h1
                · have hxe_ne : xe ≠ x := fun heq => h_not_mem_erased hxX wd (by rw [heq]) hxe_mem
                  have hxe_R : xe ∈ R x := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxe_out).1,
                    Relation.ReflTransGen.tail (Finset.mem_filter.mp haR).2
                      ⟨(Finset.mem_filter.mp hxe_out).1, b, hbYT, w₁, hw₁, hbw, ha_adj_b, hadj1, pbw, hxe_mem⟩⟩
                  exact Or.inr ⟨xe, hxe_out, hxe_ne, hxe_R, hxe_r⟩
            rcases hr_w1_or_exit with hr_w1 | hex
            · obtain ⟨wd12⟩ := h_no_escape_del x (hE_out_sub_ET hx) a haR w₁ hw₁ w₂ hw₂ hne12 hadj1 hadj2
              let p12 : (forestGraph X u v).Path w₁ w₂ :=
                (wd12.map (Hom.ofLE (forestGraph_mono (Finset.erase_subset _ _) u v))).toPath
              have hmem_c' : s(u c, v c) ∈ p12.1.edges :=
                ((hFT.acyc.subsingleton_path w₁ w₂).elim p12 p) ▸ hmem_c
              rcases walk_hit_target_or_exit hFT (houtEnd_mem x hx) hcX p12.1 hmem_c' hr_w1 with hc_ep | ⟨xe, hxe_out, hxe_mem, hxe_r⟩
              · exact ih_c hcR hc_ep
              · have hxe_ne : xe ≠ x := fun heq => h_not_mem_erased hxX wd12 (by rw [heq]) hxe_mem
                have hxe_R : xe ∈ R x := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxe_out).1,
                  Relation.ReflTransGen.tail (Finset.mem_filter.mp haR).2
                    ⟨(Finset.mem_filter.mp hxe_out).1, w₁, hw₁, w₂, hw₂, hne12, hadj1, hadj2, p12, hxe_mem⟩⟩
                exact ⟨xe, hxe_out, hxe_ne, hxe_R, hxe_r⟩
            · exact hex
        obtain ⟨x'', hx''_out, hx''_ne, hx''_R, hreach_xx''⟩ := hex_exit
        have hlt_card : (R x'' ∩ E_T).card < (R x ∩ E_T).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro z hz
            rw [Finset.mem_inter, Finset.mem_filter] at hz ⊢
            exact ⟨⟨hz.1.1, (Finset.mem_filter.mp hx''_R).2.trans hz.1.2⟩, hz.2⟩
          · intro heq
            have hx_mem : x ∈ R x ∩ E_T :=
              Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hxX, Relation.ReflTransGen.refl⟩, hE_out_sub_ET hx⟩
            rw [← heq, Finset.mem_inter] at hx_mem
            exact h_dag_asym x'' (hE_out_sub_ET hx''_out) x (hE_out_sub_ET hx) hx''_ne hx''_R hx_mem.1
        obtain ⟨xStar, hxStar_out, hreach_x''s, htrap_s⟩ := ih x'' hx''_out (by omega)
        exact ⟨xStar, hxStar_out, hreach_xx''.trans hreach_x''s, htrap_s⟩
  -- Sublemma 6c: Bipartite Forest Inequality `T.card + 1 ≤ E_int.card + Q.card`
  set H_in := (forestGraph E_in u v).induce ((Y \ T : Finset α) : Set α)
  let compOf : (x : α) → x ∈ E_out → H_in.ConnectedComponent :=
    fun x hx => H_in.connectedComponentMk ⟨outEnd x, houtEnd_mem x hx⟩
  set Q : Finset H_in.ConnectedComponent := E_out.attach.image (fun x => compOf x.1 x.2)
  have hbip_ineq : T.card + 1 ≤ E_int.card + Q.card :=
    bipartite_forest_inequality hFT yStar hT_ne h_sat h_over houtEnd_mem
  -- Sublemma 6d: Pick one trapped `xStar` per component `c ∈ Q` and contradict `(*)`!
  have hex_trap_for_c : ∀ c ∈ Q, ∃ (xStar : α) (hxStar : xStar ∈ E_out),
      compOf xStar hxStar = c ∧ (∀ x' ∈ E_T, x' ∈ R xStar → x' = xStar) := by
    intro c hcQ
    rcases Finset.mem_image.mp hcQ with ⟨⟨x, hx_out⟩, _, rfl⟩
    obtain ⟨xStar, hxStar_out, hreach_s, htrap_s⟩ :=
      h_trapped_exists (R x ∩ E_T).card x hx_out (le_refl _)
    refine ⟨xStar, hxStar_out, ?_, htrap_s⟩
    apply ConnectedComponent.sound
    obtain ⟨w⟩ := hreach_s
    exact ⟨(w.induce ((Y \ T : Finset α) : Set α) (walk_in_sdiff_stays hFT w (houtEnd_mem x hx_out))).reverse⟩
  let trapChoice : { c : H_in.ConnectedComponent // c ∈ Q } → α :=
    fun c => Classical.choose (hex_trap_for_c c.1 c.2)
  have htrap_out : ∀ c : { c // c ∈ Q }, trapChoice c ∈ E_out :=
    fun c => (Classical.choose_spec (hex_trap_for_c c.1 c.2)).1
  have htrap_comp : ∀ c : { c // c ∈ Q }, compOf (trapChoice c) (htrap_out c) = c.1 :=
    fun c => (Classical.choose_spec (hex_trap_for_c c.1 c.2)).2.1
  have htrap_pure : ∀ c : { c // c ∈ Q }, ∀ x' ∈ E_T, x' ∈ R (trapChoice c) → x' = trapChoice c :=
    fun c => (Classical.choose_spec (hex_trap_for_c c.1 c.2)).2.2
  have htrap_inj : Function.Injective trapChoice := by
    intro c₁ c₂ heq
    apply Subtype.ext
    rw [← htrap_comp c₁, ← htrap_comp c₂]
    simp only [compOf, heq]
  set X_trap : Finset α := Finset.univ.image trapChoice
  have hX_trap_card : X_trap.card = Q.card := by
    rw [Finset.card_image_of_injective _ htrap_inj, Finset.card_univ, Fintype.card_coe]
  have hX_trap_sub_out : X_trap ⊆ E_out := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩; exact htrap_out c
  set R_all : Finset α := E_int ∪ Q.attach.biUnion (fun c => R (trapChoice c))
  set F_in_star : Finset α := R_all ∩ E_in
  have hR_all_ET : R_all ∩ E_T = E_int ∪ X_trap := by
    ext x
    simp only [R_all, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
      true_and, X_trap, Finset.mem_image, Finset.mem_univ]
    constructor
    · rintro ⟨h1 | ⟨c, hxRc⟩, hxET⟩
      · exact Or.inl h1
      · exact Or.inr ⟨c, (htrap_pure c x hxET hxRc).symm⟩
    · rintro (h1 | ⟨c, rfl⟩)
      · refine ⟨Or.inl h1, ?_⟩
        rw [Finset.mem_filter] at h1 ⊢; exact ⟨h1.1, Or.inl h1.2.1⟩
      · refine ⟨Or.inr ⟨c, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (htrap_out c)).1,
          Relation.ReflTransGen.refl⟩⟩, hE_out_sub_ET (htrap_out c)⟩
  have hR_all_sub_X : R_all ⊆ X := by
    intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · rcases Finset.mem_biUnion.mp h2 with ⟨c, _, hxc⟩
      exact (Finset.mem_filter.mp hxc).1
  have hR_all_card : R_all.card = E_int.card + Q.card + F_in_star.card := by
    have hdisj_ET_in : Disjoint (R_all ∩ E_T) F_in_star := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rcases h1' with hu | hv
      · exact h2'.1 hu
      · exact h2'.2 hv
    have hunion_ET_in : (R_all ∩ E_T) ∪ F_in_star = R_all := by
      ext x; simp only [F_in_star, E_T, E_in, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hxR
        have hxX := hR_all_sub_X hxR
        by_cases ht : u x ∈ T ∨ v x ∈ T
        · exact Or.inl ⟨hxR, hxX, ht⟩
        · push Not at ht; exact Or.inr ⟨hxR, hxX, ht⟩
    have hdisj_int_trap : Disjoint E_int X_trap := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp (hX_trap_sub_out h2)).2
      rcases h2' with ⟨_, hnv⟩ | ⟨_, hnu⟩
      · exact hnv h1'.2
      · exact hnu h1'.1
    rw [← hunion_ET_in, Finset.card_union_of_disjoint hdisj_ET_in, hR_all_ET,
      Finset.card_union_of_disjoint hdisj_int_trap, hX_trap_card]
  have hF_in_star_sub : F_in_star ⊆ E_in := Finset.inter_subset_right
  have hF_in_star_acyc : (forestGraph F_in_star u v).IsAcyclic :=
    isAcyclic_mono (forestGraph_mono (hF_in_star_sub.trans hE_in_sub) u v) hFT.acyc
  obtain ⟨reps, hreps_sub, hreps_card, hreps_sep⟩ :=
    exists_component_reps (Y := Y \ T) F_in_star u v
      (fun x hx => Finset.mem_sdiff.mpr ⟨hFT.u_mem x (hE_in_sub (hF_in_star_sub hx)),
        (Finset.mem_filter.mp (hF_in_star_sub hx)).2.1⟩)
      (fun x hx => Finset.mem_sdiff.mpr ⟨hFT.v_mem x (hE_in_sub (hF_in_star_sub hx)),
        (Finset.mem_filter.mp (hF_in_star_sub hx)).2.2⟩)
      (fun x hx => hFT.uv_ne x (hE_in_sub (hF_in_star_sub hx)))
      (fun x₁ h1 x₂ h2 => hFT.edge_inj x₁ (hE_in_sub (hF_in_star_sub h1)) x₂ (hE_in_sub (hF_in_star_sub h2)))
      hF_in_star_acyc
  set T_star := Y \ reps
  have hreps_sub_Y : reps ⊆ Y := hreps_sub.trans Finset.sdiff_subset
  have hT_star_sub : T_star ⊆ Y := Finset.sdiff_subset
  have hT_star_card : T_star.card = T.card + F_in_star.card := by
    have h1 : T_star.card = Y.card - reps.card := Finset.card_sdiff_of_subset hreps_sub_Y
    have h2 : (Y \ T).card = Y.card - T.card := Finset.card_sdiff_of_subset hT_sub
    have hTleY : T.card ≤ Y.card := Finset.card_le_card hT_sub
    omega
  have hY_sdiff_Tstar : Y \ T_star = reps := by
    ext y; simp only [T_star, Finset.mem_sdiff]; tauto
  have hR_all_sub_filter : R_all ⊆ X.filter (fun x => ((Y \ T_star).filter fun y => G.Adj x y).card ≤ 1) := by
    intro x hxR
    rw [Finset.mem_filter]
    refine ⟨hR_all_sub_X hxR, ?_⟩
    rw [hY_sdiff_Tstar, Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    by_contra hne12
    rw [Finset.mem_filter] at hw₁ hw₂
    have hw₁YT : w₁ ∈ Y \ T := hreps_sub hw₁.1
    have hw₂YT : w₂ ∈ Y \ T := hreps_sub hw₂.1
    rcases Finset.mem_union.mp hxR with hx_int | hx_bi
    · have hx' := Finset.mem_filter.mp hx_int
      exact h_int_out x hx'.1 hx'.2.1 hx'.2.2 w₁ hw₁YT hw₁.2
    · rcases Finset.mem_biUnion.mp hx_bi with ⟨c, _, hxRc⟩
      obtain ⟨wd⟩ := h_no_escape_del (trapChoice c) (hE_out_sub_ET (htrap_out c)) x hxRc
        w₁ hw₁YT w₂ hw₂YT hne12 hw₁.2 hw₂.2
      let p : (forestGraph X u v).Path w₁ w₂ :=
        (wd.map (Hom.ofLE (forestGraph_mono (Finset.erase_subset _ _) u v))).toPath
      have hp_in_Fstar : ∀ {a b : α} (ww : (forestGraph X u v).Walk a b),
          (∀ e ∈ ww.edges, e ∈ p.1.edges) → (forestGraph F_in_star u v).Reachable a b := by
        intro a b ww hsub
        induction ww with
        | nil => exact Reachable.refl _
        | @cons a z b hadj rest ihw =>
          have he_in_p : s(a, z) ∈ p.1.edges := hsub _ (by simp [Walk.edges_cons])
          have hrest_sub : ∀ e ∈ rest.edges, e ∈ p.1.edges :=
            fun e he => hsub e (by simp [Walk.edges_cons, he])
          obtain ⟨hne_az, xe, hxeX, hseq⟩ := hadj
          have hxe_ne_tc : xe ≠ trapChoice c := fun heq =>
            h_not_mem_erased (Finset.mem_filter.mp (htrap_out c)).1 wd (by rw [hseq, heq]) he_in_p
          have hxe_Rc : xe ∈ R (trapChoice c) :=
            Finset.mem_filter.mpr ⟨hxeX,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hxRc).2
                ⟨hxeX, w₁, hw₁YT, w₂, hw₂YT, hne12, hw₁.2, hw₂.2, p, hseq ▸ he_in_p⟩⟩
          have hxe_in : xe ∈ E_in := by
            rw [Finset.mem_filter]; refine ⟨hxeX, ?_⟩
            by_contra htouch
            exact hxe_ne_tc (htrap_pure c xe (Finset.mem_filter.mpr ⟨hxeX, by tauto⟩) hxe_Rc)
          have hxe_Fstar : xe ∈ F_in_star :=
            Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_attach _ _, hxe_Rc⟩), hxe_in⟩
          have hadj_Fs : (forestGraph F_in_star u v).Adj a z := ⟨hne_az, xe, hxe_Fstar, hseq⟩
          exact (Adj.reachable hadj_Fs).trans (ihw hrest_sub)
      exact hreps_sep w₁ hw₁.1 w₂ hw₂.1 hne12 (hp_in_Fstar p.1 (fun _ h => h))
  have hstar_Tstar := hStar T_star hT_star_sub
  have hcard_le := Finset.card_le_card hR_all_sub_filter
  omega

end FRBlockingSurplus

end WOWII40ForestTransversal

#print axioms WOWII40ForestTransversal.star_cond_forest_transversal
#print axioms WOWII40ForestTransversal.forest_transversal_blocking_edge_count
#print axioms WOWII40ForestTransversal.forest_transversal_blocking_crossing_exists
#print axioms WOWII40ForestTransversal.forest_transversal_internal_edge_pivot
#print axioms WOWII40ForestTransversal.forest_transversal_saturated_1edge_pivot
#print axioms WOWII40ForestTransversal.forest_transversal_blocking_unblock_rado

