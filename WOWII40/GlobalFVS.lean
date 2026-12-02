import FormalConjecturesUtil

/-!
# Global FVS Star-Condition & Conjecture 40 for Bipartite Graphs

We prove (with zero `sorry` and zero custom axioms, against the exact
`FormalConjecturesUtil` definitions of `pathCoverNumber`, `b`, and
`largestInducedForestSize`):

1. `bipartite_fvs_star_condition`: For EVERY finite bipartite graph `G` with 2-coloring `c`
   and EVERY maximum induced forest `F`, both bipartite cross-graphs
   `H₀ = G[X₀, Y₁]` and `H₁ = G[X₁, Y₀]` (where `X = Fᶜ`) satisfy the Star Condition `(*)`:
     `∀ T ⊆ Y, |{x ∈ X : |N_G(x) ∩ (Y \ T)| ≤ 1}| ≤ |T|`.
2. `max_induced_forest_has_edge`: For EVERY connected graph `G` on `n ≥ 2` vertices,
   every maximum induced forest `F` contains an edge `G.Adj a b`.
3. `star_cond_endpoint_pathCover_le_three`: For ANY disjoint `X, Y` satisfying `(*)`,
   any `yStar ∈ Y`, and `X.card ≤ 3`, there exists an endpoint-prescribed path cover of
   `X ∪ Y` of cardinality `Y.card - X.card` in which `yStar` is an endpoint of its path.
4. `conjecture40_bipartite_of_split_fvs_le_three` & `conjecture40_bipartite_of_tau_le_three`:
   Exact `WrittenOnTheWallII.GraphConjecture40.conjecture40` bound
     `⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize`
   for EVERY connected bipartite graph `G` on `n ≥ 2` vertices whose minimum FVS has
   `≤ 3` vertices in each color class (in particular, all connected bipartite graphs with
   `τ(G) = n - f(G) ≤ 3`, for arbitrary `n ≥ 2`).
-/

open SimpleGraph Finset

namespace WOWII40GlobalFVS

section Basics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Natural-number sufficient condition for `conjecture40`. -/
theorem conjecture40_of_nat_bound (G : SimpleGraph α)
    (h : pathCoverNumber G + largestInducedBipartiteSubgraphSize G + 1 ≤
      2 * G.largestInducedForestSize) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  unfold b
  rw [Int.ceil_le]
  have hR : ((pathCoverNumber G : ℝ) + (largestInducedBipartiteSubgraphSize G : ℝ) + 1) ≤
      2 * (G.largestInducedForestSize : ℝ) := by
    exact_mod_cast h
  simp only [Int.cast_natCast]
  linarith

/-- For any graph, `largestInducedBipartiteSubgraphSize G ≤ Fintype.card α`. -/
lemma largestInducedBipartiteSubgraphSize_le_card (G : SimpleGraph α) :
    largestInducedBipartiteSubgraphSize G ≤ Fintype.card α := by
  unfold largestInducedBipartiteSubgraphSize
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    rw [induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  · rintro n ⟨s, _, rfl⟩
    exact s.card_le_univ

omit [DecidableEq α] in
/-- There exists a Finset `F` achieving `G.largestInducedForestSize`. -/
lemma exists_max_induced_forest (G : SimpleGraph α) :
    ∃ F : Finset α, (G.induce F).IsAcyclic ∧ F.card = G.largestInducedForestSize := by
  unfold largestInducedForestSize
  have hne : { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }.Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    intro v p hp
    exact Finset.notMem_empty v.1 v.2
  have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n } :=
    ⟨Fintype.card α, fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

omit [DecidableEq α] in
/-- Every induced forest `F'` has cardinality at most `G.largestInducedForestSize`. -/
lemma card_le_largestInducedForestSize (G : SimpleGraph α) {F' : Finset α}
    (hacyc : (G.induce F').IsAcyclic) :
    F'.card ≤ G.largestInducedForestSize := by
  unfold largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  · exact ⟨F', hacyc, rfl⟩

/-- Any vertex on a cycle in `H` has at least two distinct neighbors in `H`. -/
lemma cycle_vertex_two_neighbors {β : Type*} {H : SimpleGraph β} {v : β}
    {p : H.Walk v v} (hp : p.IsCycle) :
    ∃ u w : β, u ≠ w ∧ H.Adj v u ∧ H.Adj v w := by
  cases p with
  | nil =>
    have := hp.three_le_length
    simp at this
  | cons h1 p1 =>
    rename_i u
    cases p1 with
    | nil => exact absurd h1 (H.loopless.irrefl v)
    | cons h2 p2 =>
      have hrev := hp.reverse
      generalize hq : (Walk.cons h1 (Walk.cons h2 p2)).reverse = q at hrev
      cases q with
      | nil =>
        have := hrev.three_le_length
        simp at this
      | cons hw q1 =>
        rename_i w
        refine ⟨u, w, ?_, h1, hw⟩
        intro huw
        subst huw
        have hed : (Walk.cons h1 (Walk.cons h2 p2)).edges.Nodup := hp.edges_nodup
        have hrev_edges : (Walk.cons h1 (Walk.cons h2 p2)).edges.reverse =
            (Walk.cons hw q1).edges := by
          rw [← Walk.edges_reverse, hq]
        have htail_ne : (Walk.cons h2 p2).edges.reverse ≠ [] := by
          simp [Walk.edges_cons]
        have hlast : s(v, u) ∈ (Walk.cons h2 p2).edges := by
          have hcons : (Walk.cons h1 (Walk.cons h2 p2)).edges.reverse =
              (Walk.cons h2 p2).edges.reverse ++ [s(v, u)] := by
            rw [Walk.edges_cons, List.reverse_cons]
          rw [hcons] at hrev_edges
          cases hrl : (Walk.cons h2 p2).edges.reverse with
          | nil => exact absurd hrl htail_ne
          | cons e es =>
            rw [hrl, Walk.edges_cons] at hrev_edges
            simp only [List.cons_append, List.cons.injEq] at hrev_edges
            have he : e ∈ (Walk.cons h2 p2).edges.reverse := by rw [hrl]; exact List.mem_cons_self
            rw [List.mem_reverse, hrev_edges.1] at he
            exact he
        rw [Walk.edges_cons] at hed
        exact (List.nodup_cons.mp hed).1 hlast

/-- Any vertex `z` in the support of a cycle `p` has two distinct neighbors in `H`. -/
lemma cycle_mem_support_two_neighbors {β : Type*} [DecidableEq β] {H : SimpleGraph β} {v z : β}
    {p : H.Walk v v} (hp : p.IsCycle) (hz : z ∈ p.support) :
    ∃ u w : β, u ≠ w ∧ H.Adj z u ∧ H.Adj z w :=
  cycle_vertex_two_neighbors (hp.rotate hz)

/-- **Theorem 2 (`max_induced_forest_has_edge`)**:
Every maximum induced forest of a nontrivial connected graph contains at least one edge. -/
theorem max_induced_forest_has_edge (G : SimpleGraph α)
    (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α)
    {F : Finset α} (_hF_acyc : (G.induce F).IsAcyclic)
    (hF_max : F.card = G.largestInducedForestSize) :
    ∃ a ∈ F, ∃ b ∈ F, G.Adj a b := by
  by_contra h_no_edge
  push Not at h_no_edge
  by_cases hFull : F = Finset.univ
  · have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp h_nontriv
    obtain ⟨u, v, huv⟩ := exists_pair_ne α
    obtain ⟨p⟩ := h_conn u v
    cases p with
    | nil => exact huv rfl
    | cons hadj _ =>
      exact h_no_edge u (hFull ▸ Finset.mem_univ u) _ (hFull ▸ Finset.mem_univ _) hadj
  · have hne : (Finset.univ \ F).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hFull (Finset.Subset.antisymm (Finset.subset_univ F) hsub)
    obtain ⟨x, hx⟩ := hne
    have hxF : x ∉ F := (Finset.mem_sdiff.mp hx).2
    have hF'_acyc : (G.induce (insert x F : Finset α)).IsAcyclic := by
      intro v p hp
      have hlen : 3 ≤ p.length := hp.three_le_length
      have hcard : 2 ≤ p.support.tail.length := by
        have := p.length_support
        cases hsup : p.support with
        | nil => simp [hsup] at this
        | cons a l =>
          simp only [hsup, List.length_cons, List.tail_cons] at this ⊢
          omega
      have hnodup : p.support.tail.Nodup := hp.support_nodup
      have hz_ex : ∃ z ∈ p.support.tail, z.1 ≠ x := by
        cases htl : p.support.tail with
        | nil => simp [htl] at hcard
        | cons z1 rest =>
          cases rest with
          | nil => simp [htl] at hcard
          | cons z2 rest2 =>
            by_cases h1 : z1.1 = x
            · refine ⟨z2, by simp, ?_⟩
              intro h2
              rw [htl] at hnodup
              have hne12 : z1 ≠ z2 := fun heq =>
                (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self)
              exact hne12 (Subtype.ext (h1.trans h2.symm))
            · exact ⟨z1, by simp, h1⟩
      obtain ⟨z, hz_tl, hzx⟩ := hz_ex
      have hz_sup : z ∈ p.support := List.mem_of_mem_tail hz_tl
      have hzF : z.1 ∈ F := (Finset.mem_insert.mp z.2).resolve_left hzx
      obtain ⟨u, w, huw, hzu, hzw⟩ := cycle_mem_support_two_neighbors hp hz_sup
      by_cases hux : u.1 = x
      · have hwx : w.1 ≠ x := fun hwx => huw (Subtype.ext (hux.trans hwx.symm))
        have hwF : w.1 ∈ F := (Finset.mem_insert.mp w.2).resolve_left hwx
        exact h_no_edge z.1 hzF w.1 hwF hzw
      · have huF : u.1 ∈ F := (Finset.mem_insert.mp u.2).resolve_left hux
        exact h_no_edge z.1 hzF u.1 huF hzu
    have hle := card_le_largestInducedForestSize G hF'_acyc
    rw [Finset.card_insert_of_notMem hxF, hF_max] at hle
    omega

/-- Mapping a cycle by an injective graph homomorphism produces a cycle. -/
private lemma isCycle_map_of_injective {β γ : Type*} {H : SimpleGraph β} {G : SimpleGraph γ}
    (f : H →g G) (hf : Function.Injective f) {v : β} {p : H.Walk v v} (hp : p.IsCycle) :
    (p.map f).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [Walk.edges_map]
    exact hp.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    have hlen : (p.map f).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_map] at hlen
    have := hp.three_le_length
    omega
  · rw [Walk.support_map]
    cases hsup : p.support with
    | nil => simp
    | cons a l =>
      have hnd : l.Nodup := by simpa [hsup] using hp.support_nodup
      simpa using hnd.map hf

/-- The Star Condition `(*)` for a bipartite cross-graph between disjoint sets `X` and `Y`. -/
def SatisfiesStarCond (G : SimpleGraph α) [DecidableRel G.Adj] (X Y : Finset α) : Prop :=
  ∀ T ⊆ Y, (X.filter fun x => ((Y \ T).filter fun y => G.Adj x y).card ≤ 1).card ≤ T.card

/-- **Theorem 1 (`bipartite_fvs_star_condition`)**:
For EVERY bipartite graph `G` with 2-coloring `c : α → Fin 2` and EVERY maximum induced forest `F`,
for either color `k : Fin 2`, the cross-graph between `X_k = Fᶜ ∩ c⁻¹(k)` and `Y_{1-k} = F ∩ c⁻¹(1-k)`
satisfies the Star Condition `(*)`. -/
theorem bipartite_fvs_star_condition (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Fin 2) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {F : Finset α} (hF_acyc : (G.induce F).IsAcyclic)
    (hF_max : F.card = G.largestInducedForestSize) (k : Fin 2) :
    SatisfiesStarCond G
      ((Finset.univ \ F).filter fun v => c v = k)
      (F.filter fun v => c v ≠ k) := by
  intro T hT
  set X := (Finset.univ \ F).filter fun v => c v = k
  set Y := F.filter fun v => c v ≠ k
  set S := X.filter fun x => ((Y \ T).filter fun y => G.Adj x y).card ≤ 1
  set F' := (F \ T) ∪ S
  have hT_sub_F : T ⊆ F := hT.trans (Finset.filter_subset _ _)
  have hS_disj : Disjoint (F \ T) S := by
    rw [Finset.disjoint_left]
    intro v hvF hvS
    have hvX : v ∈ X := (Finset.mem_filter.mp hvS).1
    have hvnotF : v ∉ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvX).1).2
    exact hvnotF (Finset.mem_sdiff.mp hvF).1
  have hF'_acyc : (G.induce F').IsAcyclic := by
    intro v p hp
    have hnoS : ∀ z ∈ p.support, z.1 ∉ S := by
      intro z hz hzS
      obtain ⟨u, w, huw, hzu, hzw⟩ := cycle_mem_support_two_neighbors hp hz
      have hzk : c z.1 = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hzS).1).2
      have hmem_rem : ∀ a : { x // x ∈ (F' : Set α) }, G.Adj z.1 a.1 →
          a.1 ∈ (Y \ T).filter fun y => G.Adj z.1 y := by
        intro a hza
        have hak : c a.1 ≠ k := fun h => hc z.1 a.1 hza (hzk.trans h.symm)
        have ha_not_S : a.1 ∉ S := fun haS =>
          hak (Finset.mem_filter.mp (Finset.mem_filter.mp haS).1).2
        have ha_FT : a.1 ∈ F \ T := (Finset.mem_union.mp a.2).resolve_right ha_not_S
        rw [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha_FT).1, hak⟩,
                (Finset.mem_sdiff.mp ha_FT).2⟩, hza⟩
      have hu_mem := hmem_rem u hzu
      have hw_mem := hmem_rem w hzw
      have htwo : 2 ≤ ((Y \ T).filter fun y => G.Adj z.1 y).card := by
        have hsub : ({u.1, w.1} : Finset α) ⊆ (Y \ T).filter fun y => G.Adj z.1 y := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        have hcard2 : ({u.1, w.1} : Finset α).card = 2 :=
          Finset.card_pair (fun h => huw (Subtype.ext h))
        exact hcard2 ▸ Finset.card_le_card hsub
      have hle1 : ((Y \ T).filter fun y => G.Adj z.1 y).card ≤ 1 :=
        (Finset.mem_filter.mp hzS).2
      omega
    have hallF : ∀ z ∈ p.support, z.1 ∈ F := by
      intro z hz
      have hz_not_S := hnoS z hz
      have hz_FT := (Finset.mem_union.mp z.2).resolve_right hz_not_S
      exact (Finset.mem_sdiff.mp hz_FT).1
    set pG : G.Walk v.1 v.1 := p.map (Embedding.induce (F' : Set α)).toHom
    have hpG_cyc : pG.IsCycle := isCycle_map_of_injective _ Subtype.val_injective hp
    have hpG_sub : ∀ z ∈ pG.support, z ∈ (F : Set α) := by
      intro z hz
      rw [show pG.support = p.support.map Subtype.val from Walk.support_map _ _, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hallF w hw
    have hvF : v.1 ∈ F := hallF v (Walk.start_mem_support p)
    let pF : (G.induce F).Walk ⟨v.1, hvF⟩ ⟨v.1, hvF⟩ := pG.induce (F : Set α) hpG_sub
    have hpF_cyc : pF.IsCycle := by
      have hmap : pF.map (Embedding.induce (F : Set α)).toHom = pG := Walk.map_induce pG hpG_sub
      exact Walk.IsCycle.of_map (hmap ▸ hpG_cyc)
    exact hF_acyc pF hpF_cyc
  have hle := card_le_largestInducedForestSize G hF'_acyc
  rw [Finset.card_union_of_disjoint hS_disj, Finset.card_sdiff_of_subset hT_sub_F, hF_max] at hle
  have hT_le : T.card ≤ F.card := Finset.card_le_card hT_sub_F
  omega

end Basics

/- ### Endpoint-Prescribed Path Covers & Star-Condition Linear Forests for `|X| ≤ 3` -/

section EndpointPathCover

variable {α : Type*} [DecidableEq α]

/-- A disjoint family `P` of `G`-path supports that partitions `S` exactly,
and has `yStar` as an endpoint of its containing path. -/
def IsEndpointPathCover (G : SimpleGraph α) (S : Finset α) (yStar : α)
    (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (P.biUnion id = S) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset) ∧
  (∃ s ∈ P, ∃ (u : α) (p : G.Walk u yStar), p.IsPath ∧ s = p.support.toFinset)

/-- Merging two disjoint endpoint-prescribed path covers via an edge `y0 ~ y1`
reduces the total path count by 1. -/
lemma merge_endpoint_pathCovers [Fintype α] (G : SimpleGraph α)
    {S0 S1 : Finset α} {y0 y1 : α} {P0 P1 : Finset (Finset α)}
    (hdisj : Disjoint S0 S1) (hcover : S0 ∪ S1 = Finset.univ)
    (hadj : G.Adj y0 y1)
    (hP0 : IsEndpointPathCover G S0 y0 P0)
    (hP1 : IsEndpointPathCover G S1 y1 P1) :
    ∃ P : Finset (Finset α), IsPathCover G P ∧ P.card = P0.card + P1.card - 1 := by
  obtain ⟨hd0, hb0, hp0, s0, hs0P, u0, w0, hw0, rfl⟩ := hP0
  obtain ⟨hd1, hb1, hp1, s1, hs1P, u1, w1, hw1, rfl⟩ := hP1
  set s0 := w0.support.toFinset
  set s1 := w1.support.toFinset
  have hs0_sub : s0 ⊆ S0 := by
    rw [← hb0]; exact Finset.subset_biUnion_of_mem id hs0P
  have hs1_sub : s1 ⊆ S1 := by
    rw [← hb1]; exact Finset.subset_biUnion_of_mem id hs1P
  have hs01_disj : Disjoint s0 s1 := hdisj.mono hs0_sub hs1_sub
  let w : G.Walk u0 u1 := w0.append (Walk.cons hadj w1.reverse)
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def]
    have hsup : w.support = w0.support ++ w1.reverse.support := by
      simp [w, Walk.support_append]
    rw [hsup, List.nodup_append]
    refine ⟨hw0.support_nodup, hw1.reverse.support_nodup, ?_⟩
    intro a ha0 b hb1 hab
    subst hab
    have haS0 : a ∈ s0 := List.mem_toFinset.mpr ha0
    have haS1 : a ∈ s1 := List.mem_toFinset.mpr (by rwa [Walk.support_reverse, List.mem_reverse] at hb1)
    exact Finset.disjoint_left.mp hs01_disj haS0 haS1
  have hw_sup : w.support.toFinset = s0 ∪ s1 := by
    ext z
    simp [w, s0, s1, Walk.support_append, Walk.support_reverse]
  let P0' := P0.erase s0
  let P1' := P1.erase s1
  let sNew := s0 ∪ s1
  let P := insert sNew (P0' ∪ P1')
  have hP0'_sub : ∀ t ∈ P0', t ⊆ S0 := fun t ht => by
    rw [← hb0]; exact Finset.subset_biUnion_of_mem id (Finset.mem_of_mem_erase ht)
  have hP1'_sub : ∀ t ∈ P1', t ⊆ S1 := fun t ht => by
    rw [← hb1]; exact Finset.subset_biUnion_of_mem id (Finset.mem_of_mem_erase ht)
  have hP0'_ne_empty : ∀ t ∈ P0', t.Nonempty := fun t ht => by
    obtain ⟨u, v, p, _, rfl⟩ := hp0 t (Finset.mem_of_mem_erase ht)
    exact ⟨u, List.mem_toFinset.mpr (Walk.start_mem_support p)⟩
  have hP0'P1'_disj : Disjoint P0' P1' := by
    rw [Finset.disjoint_left]
    intro t ht0 ht1
    obtain ⟨z, hz⟩ := hP0'_ne_empty t ht0
    exact Finset.disjoint_left.mp hdisj (hP0'_sub t ht0 hz) (hP1'_sub t ht1 hz)
  have hsNew_not_mem : sNew ∉ P0' ∪ P1' := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h0 | h1
    · have hy1_in : y1 ∈ sNew := Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.end_mem_support w1))
      exact Finset.disjoint_left.mp hdisj (hP0'_sub sNew h0 hy1_in) (hs1_sub (List.mem_toFinset.mpr (Walk.end_mem_support w1)))
    · have hy0_in : y0 ∈ sNew := Finset.mem_union_left _ (List.mem_toFinset.mpr (Walk.end_mem_support w0))
      exact Finset.disjoint_left.mp hdisj (hs0_sub (List.mem_toFinset.mpr (Walk.end_mem_support w0))) (hP1'_sub sNew h1 hy0_in)
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · rcases Finset.mem_union.mp hb' with hb0 | hb1
      · exact Finset.disjoint_union_left.mpr
          ⟨hd0 s0 hs0P b (Finset.mem_of_mem_erase hb0) (Finset.ne_of_mem_erase hb0).symm,
           (hdisj.mono (hP0'_sub b hb0) hs1_sub).symm⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨hdisj.mono hs0_sub (hP1'_sub b hb1),
           hd1 s1 hs1P b (Finset.mem_of_mem_erase hb1) (Finset.ne_of_mem_erase hb1).symm⟩
    · rcases Finset.mem_union.mp ha' with ha0 | ha1
      · exact (Finset.disjoint_union_left.mpr
          ⟨hd0 s0 hs0P a (Finset.mem_of_mem_erase ha0) (Finset.ne_of_mem_erase ha0).symm,
           (hdisj.mono (hP0'_sub a ha0) hs1_sub).symm⟩).symm
      · exact (Finset.disjoint_union_left.mpr
          ⟨hdisj.mono hs0_sub (hP1'_sub a ha1),
           hd1 s1 hs1P a (Finset.mem_of_mem_erase ha1) (Finset.ne_of_mem_erase ha1).symm⟩).symm
    · rcases Finset.mem_union.mp ha' with ha0 | ha1 <;>
      rcases Finset.mem_union.mp hb' with hb0 | hb1
      · exact hd0 a (Finset.mem_of_mem_erase ha0) b (Finset.mem_of_mem_erase hb0) hab
      · exact hdisj.mono (hP0'_sub a ha0) (hP1'_sub b hb1)
      · exact (hdisj.mono (hP0'_sub b hb0) (hP1'_sub a ha1)).symm
      · exact hd1 a (Finset.mem_of_mem_erase ha1) b (Finset.mem_of_mem_erase hb1) hab
  · intro z _
    have hz : z ∈ S0 ∪ S1 := hcover.symm ▸ Finset.mem_univ z
    rcases Finset.mem_union.mp hz with hz0 | hz1
    · rw [← hb0, Finset.mem_biUnion] at hz0
      obtain ⟨t, htP0, hzt⟩ := hz0
      rw [Finset.mem_biUnion]
      by_cases hts : t = s0
      · exact ⟨sNew, Finset.mem_insert_self _ _, Finset.mem_union_left _ (hts ▸ hzt)⟩
      · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hts, htP0⟩)), hzt⟩
    · rw [← hb1, Finset.mem_biUnion] at hz1
      obtain ⟨t, htP1, hzt⟩ := hz1
      rw [Finset.mem_biUnion]
      by_cases hts : t = s1
      · exact ⟨sNew, Finset.mem_insert_self _ _, Finset.mem_union_right _ (hts ▸ hzt)⟩
      · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hts, htP1⟩)), hzt⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨u0, u1, w, hw_path, hw_sup.symm⟩
    · rcases Finset.mem_union.mp ht' with ht0 | ht1
      · exact hp0 t (Finset.mem_of_mem_erase ht0)
      · exact hp1 t (Finset.mem_of_mem_erase ht1)
  · rw [Finset.card_insert_of_notMem hsNew_not_mem, Finset.card_union_of_disjoint hP0'P1'_disj,
        Finset.card_erase_of_mem hs0P, Finset.card_erase_of_mem hs1P]
    have h1 : 1 ≤ P0.card := Finset.card_pos.mpr ⟨s0, hs0P⟩
    have h2 : 1 ≤ P1.card := Finset.card_pos.mpr ⟨s1, hs1P⟩
    omega

/-- Extending an endpoint path cover of `S` at endpoint `y1` by a 2-edge path `y1 - x - yStar`. -/
lemma extend_endpoint_pathCover (G : SimpleGraph α)
    {S : Finset α} {y1 x yStar : α} {P' : Finset (Finset α)}
    (hxS : x ∉ S) (hyS : yStar ∉ S) (hxy : x ≠ yStar)
    (h1 : G.Adj y1 x) (h2 : G.Adj x yStar)
    (hP' : IsEndpointPathCover G S y1 P') :
    ∃ P : Finset (Finset α), IsEndpointPathCover G (insert yStar (insert x S)) yStar P ∧
      P.card = P'.card := by
  obtain ⟨hd, hbi, hp, s0, hs0P, u, w0, hw0, rfl⟩ := hP'
  set s0 := w0.support.toFinset
  have hs0_sub : s0 ⊆ S := by rw [← hbi]; exact Finset.subset_biUnion_of_mem id hs0P
  let w : G.Walk u yStar := w0.append (Walk.cons h1 (Walk.cons h2 Walk.nil))
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def]
    have hsup : w.support = w0.support ++ [x, yStar] := by
      simp [w, Walk.support_append]
    rw [hsup, List.nodup_append]
    refine ⟨hw0.support_nodup, ?_, ?_⟩
    · simp [hxy]
    · intro a ha b hb hab
      subst hab
      have haS : a ∈ S := hs0_sub (List.mem_toFinset.mpr ha)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hxS haS
      · exact hyS haS
  have hw_sup : w.support.toFinset = insert yStar (insert x s0) := by
    ext z
    simp only [w, s0, Walk.support_append, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert]
    tauto
  let sNew := insert yStar (insert x s0)
  let P := insert sNew (P'.erase s0)
  have hsNew_not_mem : sNew ∉ P'.erase s0 := by
    intro hm
    have hsub : sNew ⊆ S := by
      rw [← hbi]; exact Finset.subset_biUnion_of_mem id (Finset.mem_of_mem_erase hm)
    exact hyS (hsub (Finset.mem_insert_self _ _))
  refine ⟨P, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · have hb_sub : b ⊆ S := by
        rw [← hbi]; exact Finset.subset_biUnion_of_mem id (Finset.mem_of_mem_erase hb')
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · exact hyS (hb_sub hz2)
      · rcases Finset.mem_insert.mp hz1' with rfl | hz1''
        · exact hxS (hb_sub hz2)
        · exact Finset.disjoint_left.mp
            (hd s0 hs0P b (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb').symm) hz1'' hz2
    · have ha_sub : a ⊆ S := by
        rw [← hbi]; exact Finset.subset_biUnion_of_mem id (Finset.mem_of_mem_erase ha')
      rw [Finset.disjoint_right]
      intro z hz1 hz2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · exact hyS (ha_sub hz2)
      · rcases Finset.mem_insert.mp hz1' with rfl | hz1''
        · exact hxS (ha_sub hz2)
        · exact Finset.disjoint_left.mp
            (hd s0 hs0P a (Finset.mem_of_mem_erase ha') (Finset.ne_of_mem_erase ha').symm) hz1'' hz2
    · exact hd a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hab
  · ext z
    simp only [P, Finset.mem_biUnion, Finset.mem_insert, id_eq]
    constructor
    · rintro ⟨t, rfl | ht', hzt⟩
      · rcases Finset.mem_insert.mp hzt with rfl | hzt'
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hzt' with rfl | hzt''
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (hs0_sub hzt''))
      · have hsub : t ⊆ S := by
          rw [← hbi]; exact Finset.subset_biUnion_of_mem id (Finset.mem_of_mem_erase ht')
        exact Or.inr (Or.inr (hsub hzt))
    · rintro (rfl | rfl | hzS)
      · exact ⟨sNew, Or.inl rfl, Finset.mem_insert_self _ _⟩
      · exact ⟨sNew, Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · rw [← hbi, Finset.mem_biUnion] at hzS
        obtain ⟨t, htP, hzt⟩ := hzS
        by_cases hts : t = s0
        · exact ⟨sNew, Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hts ▸ hzt))⟩
        · exact ⟨t, Or.inr (Finset.mem_erase.mpr ⟨hts, htP⟩), hzt⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨u, yStar, w, hw_path, hw_sup.symm⟩
    · exact hp t (Finset.mem_of_mem_erase ht')
  · exact ⟨sNew, Finset.mem_insert_self _ _, u, w, hw_path, hw_sup.symm⟩
  · rw [Finset.card_insert_of_notMem hsNew_not_mem, Finset.card_erase_of_mem hs0P]
    have h1 : 1 ≤ P'.card := Finset.card_pos.mpr ⟨s0, hs0P⟩
    omega

/-- Adding a singleton path `{yStar}` (where `yStar ∉ S`) increases cardinality by 1
and makes `yStar` an endpoint. -/
lemma add_singleton_endpoint_pathCover (G : SimpleGraph α)
    {S : Finset α} {y0 yStar : α} {P' : Finset (Finset α)}
    (hyS : yStar ∉ S) (hP' : IsEndpointPathCover G S y0 P') :
    ∃ P : Finset (Finset α), IsEndpointPathCover G (insert yStar S) yStar P ∧
      P.card = P'.card + 1 := by
  obtain ⟨hd, hbi, hp, _⟩ := hP'
  let P := insert ({yStar} : Finset α) P'
  have hnot : ({yStar} : Finset α) ∉ P' := fun hm => by
    have hsub : ({yStar} : Finset α) ⊆ S := by rw [← hbi]; exact Finset.subset_biUnion_of_mem id hm
    exact hyS (hsub (Finset.mem_singleton_self _))
  refine ⟨P, ⟨?_, ?_, ?_, ?_⟩, Finset.card_insert_of_notMem hnot⟩
  · intro a ha b hb' hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb' with rfl | hb''
    · exact absurd rfl hab
    · have hb_sub : b ⊆ S := by rw [← hbi]; exact Finset.subset_biUnion_of_mem id hb''
      exact Finset.disjoint_singleton_left.mpr (fun hy => hyS (hb_sub hy))
    · have ha_sub : a ⊆ S := by rw [← hbi]; exact Finset.subset_biUnion_of_mem id ha'
      exact Finset.disjoint_singleton_right.mpr (fun hy => hyS (ha_sub hy))
    · exact hd a ha' b hb'' hab
  · simp [P, hbi]
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨yStar, yStar, Walk.nil, Walk.IsPath.nil, by simp⟩
    · exact hp t ht'
  · exact ⟨{yStar}, Finset.mem_insert_self _ _, yStar, Walk.nil, Walk.IsPath.nil, by simp⟩

/-- Base case: `X = ∅`, singleton path cover of `Y`. -/
lemma endpoint_pathCover_singletons (G : SimpleGraph α) {Y : Finset α} {yStar : α} (hy : yStar ∈ Y) :
    ∃ P : Finset (Finset α), IsEndpointPathCover G Y yStar P ∧ P.card = Y.card := by
  let P := Y.image (fun y => ({y} : Finset α))
  refine ⟨P, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.disjoint_singleton.mpr (fun huv => hab (by rw [huv]))
  · ext z; simp [P]
  · intro s hs
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨y, y, Walk.nil, Walk.IsPath.nil, by simp⟩
  · exact ⟨{yStar}, Finset.mem_image.mpr ⟨yStar, hy, rfl⟩, yStar, Walk.nil, Walk.IsPath.nil, by simp⟩
  · exact Finset.card_image_of_injective Y (fun _ _ h => Finset.singleton_injective h)

/-- Helper: Build an endpoint path cover of `X ∪ Y` from ONE path `p : G.Walk u v` covering
`X ∪ Y0` (with `Y0 ⊆ Y`) plus singletons for `Y \ Y0`, when `yStar ∈ {u, v} ∪ (Y \ Y0)`. -/
lemma endpoint_pathCover_one_path (G : SimpleGraph α)
    {X Y Y0 : Finset α} {u v yStar : α} (p : G.Walk u v) (hp : p.IsPath)
    (hdisj : Disjoint X Y) (hY0 : Y0 ⊆ Y)
    (hsup : p.support.toFinset = X ∪ Y0)
    (hyStar : yStar ∈ Y) (hy_end : yStar = u ∨ yStar = v ∨ yStar ∉ Y0) :
    ∃ P : Finset (Finset α), IsEndpointPathCover G (X ∪ Y) yStar P ∧
      P.card = Y.card - Y0.card + 1 := by
  set s0 := X ∪ Y0
  let R := Y \ Y0
  let P := insert s0 (R.image fun y => ({y} : Finset α))
  have hs0_not : s0 ∉ R.image (fun y => ({y} : Finset α)) := by
    intro hm
    obtain ⟨y, hyR, heq⟩ := Finset.mem_image.mp hm
    have hy_in_s0 : y ∈ s0 := by rw [← heq]; exact Finset.mem_singleton_self y
    rcases Finset.mem_union.mp hy_in_s0 with hyX | hyY0
    · exact Finset.disjoint_left.mp hdisj hyX (Finset.mem_sdiff.mp hyR).1
    · exact (Finset.mem_sdiff.mp hyR).2 hyY0
  refine ⟨P, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp hb'
      rw [Finset.disjoint_singleton_right]
      intro hys0
      rcases Finset.mem_union.mp hys0 with hyX | hyY0
      · exact Finset.disjoint_left.mp hdisj hyX (Finset.mem_sdiff.mp hyR).1
      · exact (Finset.mem_sdiff.mp hyR).2 hyY0
    · obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp ha'
      rw [Finset.disjoint_singleton_left]
      intro hys0
      rcases Finset.mem_union.mp hys0 with hyX | hyY0
      · exact Finset.disjoint_left.mp hdisj hyX (Finset.mem_sdiff.mp hyR).1
      · exact (Finset.mem_sdiff.mp hyR).2 hyY0
    · obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨y2, _, rfl⟩ := Finset.mem_image.mp hb'
      exact Finset.disjoint_singleton.mpr (fun h => hab (by rw [h]))
  · ext z
    simp only [P, s0, R, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_union, id_eq]
    constructor
    · rintro ⟨t, rfl | ⟨y, ⟨hyY, _⟩, rfl⟩, hzt⟩
      · rcases Finset.mem_union.mp hzt with hX | hzY0
        · exact Or.inl hX
        · exact Or.inr (hY0 hzY0)
      · rw [Finset.mem_singleton] at hzt; exact Or.inr (hzt ▸ hyY)
    · rintro (hX | hY)
      · exact ⟨X ∪ Y0, Or.inl rfl, Finset.mem_union_left _ hX⟩
      · by_cases hY0z : z ∈ Y0
        · exact ⟨X ∪ Y0, Or.inl rfl, Finset.mem_union_right _ hY0z⟩
        · exact ⟨{z}, Or.inr ⟨z, ⟨hY, hY0z⟩, rfl⟩, Finset.mem_singleton_self _⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨u, v, p, hp, hsup.symm⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht'
      exact ⟨y, y, Walk.nil, Walk.IsPath.nil, by simp⟩
  · rcases hy_end with rfl | rfl | hyNot
    · exact ⟨s0, Finset.mem_insert_self _ _, v, p.reverse, hp.reverse,
        by rw [Walk.support_reverse, List.toFinset_reverse, hsup]⟩
    · exact ⟨s0, Finset.mem_insert_self _ _, u, p, hp, hsup.symm⟩
    · exact ⟨{yStar}, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨yStar, Finset.mem_sdiff.mpr ⟨hyStar, hyNot⟩, rfl⟩),
        yStar, Walk.nil, Walk.IsPath.nil, by simp⟩
  · rw [Finset.card_insert_of_notMem hs0_not,
        Finset.card_image_of_injective R (fun _ _ h => Finset.singleton_injective h),
        Finset.card_sdiff_of_subset hY0]

/-- Helper: Build an endpoint path cover of `X ∪ Y` from TWO disjoint paths `p1, p2` covering
`S1` and `S2` (with `S1 ∪ S2 = X ∪ Y0`, `Y0 ⊆ Y`) plus singletons for `Y \ Y0`, when `yStar`
is an endpoint of `p1`, an endpoint of `p2`, or in `Y \ Y0`. -/
lemma endpoint_pathCover_two_paths (G : SimpleGraph α)
    {X Y Y0 : Finset α} {u1 v1 u2 v2 yStar : α}
    (p1 : G.Walk u1 v1) (hp1 : p1.IsPath)
    (p2 : G.Walk u2 v2) (hp2 : p2.IsPath)
    (hdisjXY : Disjoint X Y) (hY0 : Y0 ⊆ Y)
    (hdisj12 : Disjoint p1.support.toFinset p2.support.toFinset)
    (hunion : p1.support.toFinset ∪ p2.support.toFinset = X ∪ Y0)
    (hyStar : yStar ∈ Y)
    (hy_end : yStar = u1 ∨ yStar = v1 ∨ yStar = u2 ∨ yStar = v2 ∨ yStar ∉ Y0) :
    ∃ P : Finset (Finset α), IsEndpointPathCover G (X ∪ Y) yStar P ∧
      P.card = Y.card - Y0.card + 2 := by
  set s1 := p1.support.toFinset
  set s2 := p2.support.toFinset
  let R := Y \ Y0
  let singles := R.image fun y => ({y} : Finset α)
  let P := insert s1 (insert s2 singles)
  have hs1_sub : s1 ⊆ X ∪ Y0 := hunion ▸ Finset.subset_union_left
  have hs2_sub : s2 ⊆ X ∪ Y0 := hunion ▸ Finset.subset_union_right
  have hs1_ne_s2 : s1 ≠ s2 := fun heq => by
    have hu1 : u1 ∈ s1 := List.mem_toFinset.mpr (Walk.start_mem_support p1)
    have hu1' : u1 ∈ s2 := heq ▸ hu1
    exact Finset.disjoint_left.mp hdisj12 hu1 hu1'
  have hnot_singles : ∀ s, s ⊆ X ∪ Y0 → s.Nonempty → s ∉ singles := by
    intro s hs ⟨z, hz⟩ hm
    obtain ⟨y, hyR, heq⟩ := Finset.mem_image.mp hm
    have hzy : z = y := Finset.mem_singleton.mp (heq ▸ hz)
    subst hzy
    rcases Finset.mem_union.mp (hs hz) with hX | hY0'
    · exact Finset.disjoint_left.mp hdisjXY hX (Finset.mem_sdiff.mp hyR).1
    · exact (Finset.mem_sdiff.mp hyR).2 hY0'
  have hs1_not : s1 ∉ singles := hnot_singles s1 hs1_sub ⟨u1, List.mem_toFinset.mpr (Walk.start_mem_support p1)⟩
  have hs2_not : s2 ∉ singles := hnot_singles s2 hs2_sub ⟨u2, List.mem_toFinset.mpr (Walk.start_mem_support p2)⟩
  have hdisj_s_R : ∀ s, s ⊆ X ∪ Y0 → ∀ y ∈ R, Disjoint s {y} := fun s hs y hyR => by
    rw [Finset.disjoint_singleton_right]
    intro hys
    rcases Finset.mem_union.mp (hs hys) with hX | hY0'
    · exact Finset.disjoint_left.mp hdisjXY hX (Finset.mem_sdiff.mp hyR).1
    · exact (Finset.mem_sdiff.mp hyR).2 hY0'
  refine ⟨P, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · exact absurd rfl hab
    · rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · exact hdisj12
      · obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp hb2
        exact hdisj_s_R s1 hs1_sub y hyR
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · exact hdisj12.symm
      · obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp ha2
        exact (hdisj_s_R s1 hs1_sub y hyR).symm
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
      rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · exact absurd rfl hab
      · obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp hb2
        exact hdisj_s_R s2 hs2_sub y hyR
      · obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp ha2
        exact (hdisj_s_R s2 hs2_sub y hyR).symm
      · obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp ha2
        obtain ⟨y2, _, rfl⟩ := Finset.mem_image.mp hb2
        exact Finset.disjoint_singleton.mpr (fun h => hab (by rw [h]))
  · ext z
    simp only [P, singles, R, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_union, id_eq]
    constructor
    · rintro ⟨t, rfl | rfl | ⟨y, ⟨hyY, _⟩, rfl⟩, hzt⟩
      · rcases Finset.mem_union.mp (hs1_sub hzt) with hX | hY0'
        · exact Or.inl hX
        · exact Or.inr (hY0 hY0')
      · rcases Finset.mem_union.mp (hs2_sub hzt) with hX | hY0'
        · exact Or.inl hX
        · exact Or.inr (hY0 hY0')
      · rw [Finset.mem_singleton] at hzt; exact Or.inr (hzt ▸ hyY)
    · rintro (hX | hY)
      · have hz : z ∈ s1 ∪ s2 := hunion.symm ▸ Finset.mem_union_left _ hX
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact ⟨s1, Or.inl rfl, h1⟩
        · exact ⟨s2, Or.inr (Or.inl rfl), h2⟩
      · by_cases hY0z : z ∈ Y0
        · have hz : z ∈ s1 ∪ s2 := hunion.symm ▸ Finset.mem_union_right _ hY0z
          rcases Finset.mem_union.mp hz with h1 | h2
          · exact ⟨s1, Or.inl rfl, h1⟩
          · exact ⟨s2, Or.inr (Or.inl rfl), h2⟩
        · exact ⟨{z}, Or.inr (Or.inr ⟨z, ⟨hY, hY0z⟩, rfl⟩), Finset.mem_singleton_self _⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht1
    · exact ⟨u1, v1, p1, hp1, rfl⟩
    · rcases Finset.mem_insert.mp ht1 with rfl | ht2
      · exact ⟨u2, v2, p2, hp2, rfl⟩
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ⟨y, y, Walk.nil, Walk.IsPath.nil, by simp⟩
  · rcases hy_end with rfl | rfl | rfl | rfl | hyNot
    · exact ⟨s1, Finset.mem_insert_self _ _, v1, p1.reverse, hp1.reverse,
        by simp [s1, Walk.support_reverse]⟩
    · exact ⟨s1, Finset.mem_insert_self _ _, u1, p1, hp1, rfl⟩
    · exact ⟨s2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), v2, p2.reverse, hp2.reverse,
        by simp [s2, Walk.support_reverse]⟩
    · exact ⟨s2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), u2, p2, hp2, rfl⟩
    · exact ⟨{yStar}, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨yStar, Finset.mem_sdiff.mpr ⟨hyStar, hyNot⟩, rfl⟩)),
        yStar, Walk.nil, Walk.IsPath.nil, by simp⟩
  · rw [Finset.card_insert_of_notMem (by simp [hs1_ne_s2, hs1_not]),
        Finset.card_insert_of_notMem hs2_not,
        Finset.card_image_of_injective R (fun _ _ h => Finset.singleton_injective h),
        Finset.card_sdiff_of_subset hY0]

/- ### Fast `Nodup` and `P3`, `P5`, `P7` path constructors -/

omit [DecidableEq α] in
private lemma nodup_bip5 {X Y : Finset α} (hdisj : Disjoint X Y)
    {y1 y2 y3 x1 x2 : α}
    (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) (hy3 : y3 ∈ Y)
    (hx1 : x1 ∈ X) (hx2 : x2 ∈ X)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy23 : y2 ≠ y3) (hx12 : x1 ≠ x2) :
    [y1, x1, y2, x2, y3].Nodup := by
  have hxy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have hyx : ∀ y ∈ Y, ∀ x ∈ X, y ≠ x := fun y hy x hx h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hyx y1 hy1 x1 hx1, hy12, hyx y1 hy1 x2 hx2, hy13⟩,
         ⟨hxy x1 hx1 y2 hy2, hx12, hxy x1 hx1 y3 hy3⟩,
         ⟨hyx y2 hy2 x2 hx2, hy23⟩,
         hxy x2 hx2 y3 hy3⟩

omit [DecidableEq α] in
private lemma nodup_bip7 {X Y : Finset α} (hdisj : Disjoint X Y)
    {y1 y2 y3 y4 x1 x2 x3 : α}
    (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) (hy3 : y3 ∈ Y) (hy4 : y4 ∈ Y)
    (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx3 : x3 ∈ X)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy14 : y1 ≠ y4)
    (hy23 : y2 ≠ y3) (hy24 : y2 ≠ y4) (hy34 : y3 ≠ y4)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3) :
    [y1, x1, y2, x2, y3, x3, y4].Nodup := by
  have hxy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have hyx : ∀ y ∈ Y, ∀ x ∈ X, y ≠ x := fun y hy x hx h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hyx y1 hy1 x1 hx1, hy12, hyx y1 hy1 x2 hx2, hy13, hyx y1 hy1 x3 hx3, hy14⟩,
         ⟨hxy x1 hx1 y2 hy2, hx12, hxy x1 hx1 y3 hy3, hx13, hxy x1 hx1 y4 hy4⟩,
         ⟨hyx y2 hy2 x2 hx2, hy23, hyx y2 hy2 x3 hx3, hy24⟩,
         ⟨hxy x2 hx2 y3 hy3, hx23, hxy x2 hx2 y4 hy4⟩,
         ⟨hyx y3 hy3 x3 hx3, hy34⟩,
         hxy x3 hx3 y4 hy4⟩

private lemma disjoint_bip5_bip3 {X Y : Finset α} (hdisj : Disjoint X Y)
    {y1 y2 y3 y4 y5 x1 x2 x3 : α}
    (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) (hy3 : y3 ∈ Y) (hy4 : y4 ∈ Y) (hy5 : y5 ∈ Y)
    (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx3 : x3 ∈ X)
    (h14 : y1 ≠ y4) (h15 : y1 ≠ y5)
    (h24 : y2 ≠ y4) (h25 : y2 ≠ y5)
    (h34 : y3 ≠ y4) (h35 : y3 ≠ y5)
    (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3) :
    Disjoint ({y1, x1, y2, x2, y3} : Finset α) ({y4, x3, y5} : Finset α) := by
  have hxy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have hyx : ∀ y ∈ Y, ∀ x ∈ X, y ≠ x := fun y hy x hx h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl | rfl | rfl | rfl <;> rcases hz2 with h | h | h
  · exact h14 h
  · exact hyx _ hy1 _ hx3 h
  · exact h15 h
  · exact hxy _ hx1 _ hy4 h
  · exact hx13 h
  · exact hxy _ hx1 _ hy5 h
  · exact h24 h
  · exact hyx _ hy2 _ hx3 h
  · exact h25 h
  · exact hxy _ hx2 _ hy4 h
  · exact hx23 h
  · exact hxy _ hx2 _ hy5 h
  · exact h34 h
  · exact hyx _ hy3 _ hx3 h
  · exact h35 h

private lemma mkP3 (G : SimpleGraph α) {a x b : α}
    (h1 : G.Adj a x) (h2 : G.Adj x b) (hab : a ≠ b) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.support.toFinset = {a, x, b} := by
  refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, ?_⟩
  · rw [Walk.isPath_def]
    simp [hab, G.ne_of_adj h1, G.ne_of_adj h2]
  · ext z; simp

private lemma mkP5 (G : SimpleGraph α) {a x1 b x2 c : α}
    (h1 : G.Adj a x1) (h2 : G.Adj x1 b) (h3 : G.Adj b x2) (h4 : G.Adj x2 c)
    (hnd : [a, x1, b, x2, c].Nodup) :
    ∃ p : G.Walk a c, p.IsPath ∧ p.support.toFinset = {a, x1, b, x2, c} := by
  refine ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))), ?_, ?_⟩
  · rw [Walk.isPath_def]; exact hnd
  · ext z; simp

private lemma mkP7 (G : SimpleGraph α) {a x1 b x2 c x3 d : α}
    (h1 : G.Adj a x1) (h2 : G.Adj x1 b) (h3 : G.Adj b x2)
    (h4 : G.Adj x2 c) (h5 : G.Adj c x3) (h6 : G.Adj x3 d)
    (hnd : [a, x1, b, x2, c, x3, d].Nodup) :
    ∃ p : G.Walk a d, p.IsPath ∧ p.support.toFinset = {a, x1, b, x2, c, x3, d} := by
  refine ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4
    (Walk.cons h5 (Walk.cons h6 Walk.nil))))), ?_, ?_⟩
  · rw [Walk.isPath_def]; exact hnd
  · ext z; simp

/-- Under `(*)`, every `x ∈ X` has at least 2 neighbors in `Y`. -/
lemma starCond_two_nbrs [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hstar : SatisfiesStarCond G X Y) {x : α} (hx : x ∈ X) :
    2 ≤ (Y.filter fun y => G.Adj x y).card := by
  by_contra hlt
  have hle1 : ((Y \ ∅).filter fun y => G.Adj x y).card ≤ 1 := by
    rw [Finset.sdiff_empty]; omega
  have h0 := hstar ∅ (Finset.empty_subset Y)
  have hmem : x ∈ X.filter fun x => ((Y \ ∅).filter fun y => G.Adj x y).card ≤ 1 :=
    Finset.mem_filter.mpr ⟨hx, hle1⟩
  have hpos : 1 ≤ (X.filter fun x => ((Y \ ∅).filter fun y => G.Adj x y).card ≤ 1).card :=
    Finset.card_pos.mpr ⟨x, hmem⟩
  rw [Finset.card_empty] at h0
  omega

/-- Extract two distinct elements from a Finset of cardinality ≥ 2. -/
lemma exists_two_of_two_le_card {s : Finset α} (h : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hpos : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm⟩

/-- **Case `|X| = 1`**: Endpoint-prescribed linear forest under `(*)`. -/
lemma star_cond_endpoint_card_one [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hdisj : Disjoint X Y) (hstar : SatisfiesStarCond G X Y)
    (hX1 : X.card = 1) {yStar : α} (hyStar : yStar ∈ Y) :
    ∃ P : Finset (Finset α), IsEndpointPathCover G (X ∪ Y) yStar P ∧ P.card = Y.card - 1 := by
  obtain ⟨x1, rfl⟩ := Finset.card_eq_one.mp hX1
  have h2 := starCond_two_nbrs G hstar (Finset.mem_singleton_self x1)
  obtain ⟨u, hu, v, hv, huv⟩ := exists_two_of_two_le_card h2
  have huY : u ∈ Y := (Finset.mem_filter.mp hu).1
  have hvY : v ∈ Y := (Finset.mem_filter.mp hv).1
  have hux : G.Adj u x1 := (Finset.mem_filter.mp hu).2.symm
  have hxv : G.Adj x1 v := (Finset.mem_filter.mp hv).2
  obtain ⟨p, hp, hsup⟩ := mkP3 G hux hxv huv
  have hY0 : ({u, v} : Finset α) ⊆ Y := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsup' : p.support.toFinset = {x1} ∪ {u, v} := by
    rw [hsup]; ext z; simp [or_left_comm]
  have hy_end : yStar = u ∨ yStar = v ∨ yStar ∉ ({u, v} : Finset α) := by
    by_cases h1 : yStar = u
    · exact Or.inl h1
    · by_cases h2 : yStar = v
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by simp [h1, h2]))
  obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar hy_end
  have h2le : 2 ≤ Y.card := (Finset.card_pair huv) ▸ Finset.card_le_card hY0
  rw [Finset.card_pair huv] at hcard
  exact ⟨P, hP, by omega⟩

/-- **Case `|X| = 2`**: Endpoint-prescribed linear forest under `(*)`. -/
lemma star_cond_endpoint_card_two [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hdisj : Disjoint X Y) (hstar : SatisfiesStarCond G X Y)
    (hX2 : X.card = 2) {yStar : α} (hyStar : yStar ∈ Y) :
    ∃ P : Finset (Finset α), IsEndpointPathCover G (X ∪ Y) yStar P ∧ P.card = Y.card - 2 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX2
  have hT1 := hstar {yStar} (Finset.singleton_subset_iff.mpr hyStar)
  rw [Finset.card_singleton] at hT1
  have hex_good : ∃ x1 x2, ({a, b} : Finset α) = {x1, x2} ∧ x1 ≠ x2 ∧
      2 ≤ ((Y \ {yStar}).filter fun y => G.Adj x1 y).card := by
    by_cases ha2 : 2 ≤ ((Y \ {yStar}).filter fun y => G.Adj a y).card
    · exact ⟨a, b, rfl, hab, ha2⟩
    · by_cases hb2 : 2 ≤ ((Y \ {yStar}).filter fun y => G.Adj b y).card
      · exact ⟨b, a, Finset.pair_comm a b, hab.symm, hb2⟩
      · exfalso
        have hsub : ({a, b} : Finset α) ⊆ ({a, b} : Finset α).filter
            (fun x => ((Y \ {yStar}).filter fun y => G.Adj x y).card ≤ 1) := by
          intro z hz
          rw [Finset.mem_filter]
          refine ⟨hz, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> omega
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hab] at this
        omega
  obtain ⟨x1, x2, hpair, hne12, hx1_2⟩ := hex_good
  rw [hpair] at hdisj hstar ⊢
  have hx1X : x1 ∈ ({x1, x2} : Finset α) := by simp
  have hx2X : x2 ∈ ({x1, x2} : Finset α) := by simp
  obtain ⟨u1, hu1, v1, hv1, huv1⟩ := exists_two_of_two_le_card hx1_2
  have hu1Y : u1 ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu1).1).1
  have hu1_ne : u1 ≠ yStar := by
    have := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu1).1).2
    simpa using this
  have hv1Y : v1 ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv1).1).1
  have hv1_ne : v1 ≠ yStar := by
    have := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv1).1).2
    simpa using this
  have hx1u1 : G.Adj x1 u1 := (Finset.mem_filter.mp hu1).2
  have hx1v1 : G.Adj x1 v1 := (Finset.mem_filter.mp hv1).2
  have hx2_2 := starCond_two_nbrs G hstar hx2X
  by_cases hx2_out : ((Y \ {u1, v1}).filter fun y => G.Adj x2 y).Nonempty
  · obtain ⟨w, hw⟩ := hx2_out
    have hwY : w ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
    have hw_not : w ∉ ({u1, v1} : Finset α) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
    have hwu1 : w ≠ u1 := fun h => hw_not (by simp [h])
    have hwv1 : w ≠ v1 := fun h => hw_not (by simp [h])
    have hx2w : G.Adj x2 w := (Finset.mem_filter.mp hw).2
    by_cases hx2_out2 : ((Y \ {u1, v1, w}).filter fun y => G.Adj x2 y).Nonempty
    · obtain ⟨z, hz⟩ := hx2_out2
      have hzY : z ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
      have hz_not : z ∉ ({u1, v1, w} : Finset α) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
      have hzu1 : z ≠ u1 := fun h => hz_not (by simp [h])
      have hzv1 : z ≠ v1 := fun h => hz_not (by simp [h])
      have hzw : z ≠ w := fun h => hz_not (by simp [h])
      have hx2z : G.Adj x2 z := (Finset.mem_filter.mp hz).2
      obtain ⟨p1, hp1, hsup1⟩ := mkP3 G hx1u1.symm hx1v1 huv1
      obtain ⟨p2, hp2, hsup2⟩ := mkP3 G hx2w.symm hx2z hzw.symm
      have hY0 : ({u1, v1, w, z} : Finset α) ⊆ Y := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hdisj12 : Disjoint p1.support.toFinset p2.support.toFinset := by
        rw [hsup1, hsup2, Finset.disjoint_left]
        have hxy : ∀ x ∈ ({x1, x2} : Finset α), ∀ y ∈ Y, x ≠ y := fun x hx y hy h =>
          Finset.disjoint_left.mp hdisj hx (h ▸ hy)
        have hyx : ∀ y ∈ Y, ∀ x ∈ ({x1, x2} : Finset α), y ≠ x := fun y hy x hx h =>
          Finset.disjoint_left.mp hdisj hx (h ▸ hy)
        intro t ht1 ht2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h
        · exact hwu1.symm h
        · exact hyx _ hu1Y _ hx2X h
        · exact hzu1.symm h
        · exact hxy _ hx1X _ hwY h
        · exact hne12 h
        · exact hxy _ hx1X _ hzY h
        · exact hwv1.symm h
        · exact hyx _ hv1Y _ hx2X h
        · exact hzv1.symm h
      have hunion : p1.support.toFinset ∪ p2.support.toFinset = {x1, x2} ∪ {u1, v1, w, z} := by
        rw [hsup1, hsup2]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
      have hy_end : yStar = u1 ∨ yStar = v1 ∨ yStar = w ∨ yStar = z ∨ yStar ∉ ({u1, v1, w, z} : Finset α) := by
        by_cases h1 : yStar = w
        · exact Or.inr (Or.inr (Or.inl h1))
        · by_cases h2 : yStar = z
          · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [hu1_ne.symm, hv1_ne.symm, h1, h2]))))
      obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_two_paths G p1 hp1 p2 hp2 hdisj hY0 hdisj12 hunion hyStar hy_end
      have hcard4 : ({u1, v1, w, z} : Finset α).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [huv1, hwu1.symm, hzu1.symm]),
            Finset.card_insert_of_notMem (by simp [hwv1.symm, hzv1.symm]),
            Finset.card_pair hzw.symm]
      have h4le : 4 ≤ Y.card := hcard4 ▸ Finset.card_le_card hY0
      rw [hcard4] at hcard
      exact ⟨P, hP, by omega⟩
    · have hx2_uv : G.Adj x2 u1 ∨ G.Adj x2 v1 := by
        by_contra hnone
        push Not at hnone
        have hsub : (Y.filter fun y => G.Adj x2 y) ⊆ {w} := by
          intro z hz
          rw [Finset.mem_singleton]
          by_contra hzw
          have hzY := (Finset.mem_filter.mp hz).1
          have hxz := (Finset.mem_filter.mp hz).2
          have hzu1 : z ≠ u1 := fun h => hnone.1 (h ▸ hxz)
          have hzv1 : z ≠ v1 := fun h => hnone.2 (h ▸ hxz)
          exact hx2_out2 ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzY, by simp [hzu1, hzv1, hzw]⟩, hxz⟩⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        omega
      have hY0 : ({u1, v1, w} : Finset α) ⊆ Y := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u1, v1, w} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv1, hwu1.symm]), Finset.card_pair hwv1.symm]
      have h3le : 3 ≤ Y.card := hcard3 ▸ Finset.card_le_card hY0
      rcases hx2_uv with hx2u1 | hx2v1
      · have hnd := nodup_bip5 hdisj hv1Y hu1Y hwY hx1X hx2X huv1.symm hwv1.symm hwu1.symm hne12
        obtain ⟨p, hp, hsup⟩ := mkP5 G hx1v1.symm hx1u1 hx2u1.symm hx2w hnd
        have hsup' : p.support.toFinset = {x1, x2} ∪ {u1, v1, w} := by
          rw [hsup]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
        have hy_end : yStar = v1 ∨ yStar = w ∨ yStar ∉ ({u1, v1, w} : Finset α) := by
          by_cases h1 : yStar = w
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (by simp [hu1_ne.symm, hv1_ne.symm, h1]))
        obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar hy_end
        rw [hcard3] at hcard
        exact ⟨P, hP, by omega⟩
      · have hnd := nodup_bip5 hdisj hu1Y hv1Y hwY hx1X hx2X huv1 hwu1.symm hwv1.symm hne12
        obtain ⟨p, hp, hsup⟩ := mkP5 G hx1u1.symm hx1v1 hx2v1.symm hx2w hnd
        have hsup' : p.support.toFinset = {x1, x2} ∪ {u1, v1, w} := by
          rw [hsup]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
        have hy_end : yStar = u1 ∨ yStar = w ∨ yStar ∉ ({u1, v1, w} : Finset α) := by
          by_cases h1 : yStar = w
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (by simp [hu1_ne.symm, hv1_ne.symm, h1]))
        obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar hy_end
        rw [hcard3] at hcard
        exact ⟨P, hP, by omega⟩
  · have hx2_sub : (Y.filter fun y => G.Adj x2 y) ⊆ {u1, v1} := by
      intro z hz
      by_contra hnot
      exact hx2_out ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1, hnot⟩,
        (Finset.mem_filter.mp hz).2⟩⟩
    have hx2_eq : (Y.filter fun y => G.Adj x2 y) = {u1, v1} :=
      Finset.eq_of_subset_of_card_le hx2_sub (by rw [Finset.card_pair huv1]; exact hx2_2)
    have hx2u1 : G.Adj x2 u1 := (Finset.mem_filter.mp (hx2_eq ▸ Finset.mem_insert_self u1 {v1})).2
    have hx2v1 : G.Adj x2 v1 := (Finset.mem_filter.mp (hx2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v1))).2
    have hx2_kill : ((Y \ {u1}).filter fun y => G.Adj x2 y).card ≤ 1 := by
      have hsub : ((Y \ {u1}).filter fun y => G.Adj x2 y) ⊆ {v1} := by
        intro z hz
        have hzY : z ∈ Y.filter fun y => G.Adj x2 y :=
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩
        rw [hx2_eq] at hzY
        have hzu1 : z ≠ u1 := by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzY ⊢
        exact hzY.resolve_left hzu1
      exact (Finset.card_le_card hsub).trans (by simp)
    have hx1_rem : 2 ≤ ((Y \ {u1}).filter fun y => G.Adj x1 y).card := by
      by_contra hlt
      have hTu1 := hstar {u1} (Finset.singleton_subset_iff.mpr hu1Y)
      rw [Finset.card_singleton] at hTu1
      have hsub : ({x1, x2} : Finset α) ⊆ ({x1, x2} : Finset α).filter
          (fun x => ((Y \ {u1}).filter fun y => G.Adj x y).card ≤ 1) := by
        intro z hz
        rw [Finset.mem_filter]
        refine ⟨hz, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · omega
        · exact hx2_kill
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne12] at this
      omega
    have hw_ex : ∃ w ∈ (Y \ {u1}).filter (fun y => G.Adj x1 y), w ≠ v1 := by
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := exists_two_of_two_le_card hx1_rem
      by_cases h1 : w1 = v1
      · exact ⟨w2, hw2, fun h2 => hw12 (h1.trans h2.symm)⟩
      · exact ⟨w1, hw1, h1⟩
    obtain ⟨w, hw, hwv1⟩ := hw_ex
    have hwY : w ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
    have hwu1 : w ≠ u1 := by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
    have hx1w : G.Adj x1 w := (Finset.mem_filter.mp hw).2
    have hnd := nodup_bip5 hdisj hv1Y hu1Y hwY hx2X hx1X huv1.symm hwv1.symm hwu1.symm hne12.symm
    obtain ⟨p, hp, hsup⟩ := mkP5 G hx2v1.symm hx2u1 hx1u1.symm hx1w hnd
    have hY0 : ({u1, v1, w} : Finset α) ⊆ Y := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u1, v1, w} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv1, hwu1.symm]), Finset.card_pair hwv1.symm]
    have h3le : 3 ≤ Y.card := hcard3 ▸ Finset.card_le_card hY0
    have hsup' : p.support.toFinset = {x1, x2} ∪ {u1, v1, w} := by
      rw [hsup]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
    have hy_end : yStar = v1 ∨ yStar = w ∨ yStar ∉ ({u1, v1, w} : Finset α) := by
      by_cases h1 : yStar = w
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (by simp [hu1_ne.symm, hv1_ne.symm, h1]))
    obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar hy_end
    rw [hcard3] at hcard
    exact ⟨P, hP, by omega⟩

/-- Helper for Case 3: Star condition passes to `(X \ {x0}, Y \ {yStar})` when `x0` is killed by `{yStar}`. -/
private lemma starCond_erase_pair [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} {x0 yStar : α}
    (hstar : SatisfiesStarCond G X Y) (hx0 : x0 ∈ X) (hyStar : yStar ∈ Y)
    (hkill : ((Y \ {yStar}).filter fun y => G.Adj x0 y).card ≤ 1) :
    SatisfiesStarCond G (X.erase x0) (Y.erase yStar) := by
  intro T' hT'
  have hyNotT' : yStar ∉ T' := fun hm => (Finset.mem_erase.mp (hT' hm)).1 rfl
  have hT_sub : insert yStar T' ⊆ Y := Finset.insert_subset_iff.mpr ⟨hyStar, hT'.trans (Finset.erase_subset _ _)⟩
  have hSdiff : (Y.erase yStar) \ T' = Y \ insert yStar T' := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
  have hle := hstar (insert yStar T') hT_sub
  rw [Finset.card_insert_of_notMem hyNotT'] at hle
  have hx0_in : x0 ∈ X.filter fun x => ((Y \ insert yStar T').filter fun y => G.Adj x y).card ≤ 1 := by
    rw [Finset.mem_filter]
    refine ⟨hx0, ?_⟩
    have hsub : (Y \ insert yStar T').filter (fun y => G.Adj x0 y) ⊆
        (Y \ {yStar}).filter (fun y => G.Adj x0 y) := by
      intro z hz
      rw [Finset.mem_filter, Finset.mem_sdiff] at hz ⊢
      exact ⟨⟨hz.1.1, fun hm => hz.1.2 (by rw [Finset.mem_singleton] at hm; exact hm ▸ Finset.mem_insert_self yStar T')⟩, hz.2⟩
    exact (Finset.card_le_card hsub).trans hkill
  have hsub_all : insert x0 ((X.erase x0).filter fun x => (((Y.erase yStar) \ T').filter fun y => G.Adj x y).card ≤ 1) ⊆
      X.filter fun x => ((Y \ insert yStar T').filter fun y => G.Adj x y).card ≤ 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx0_in
    · rw [Finset.mem_filter] at hz' ⊢
      exact ⟨Finset.mem_of_mem_erase hz'.1, hSdiff ▸ hz'.2⟩
  have hnot_in : x0 ∉ (X.erase x0).filter fun x => (((Y.erase yStar) \ T').filter fun y => G.Adj x y).card ≤ 1 :=
    fun hm => (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
  have hc := Finset.card_le_card hsub_all
  rw [Finset.card_insert_of_notMem hnot_in] at hc
  omega

set_option maxHeartbeats 800000 in
/-- **Case `|X| = 3`**: Endpoint-prescribed linear forest under `(*)`, by strong induction on `|Y|`. -/
lemma star_cond_endpoint_card_three [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (m : ℕ) :
    ∀ {X Y : Finset α}, Y.card = m → Disjoint X Y → SatisfiesStarCond G X Y →
    X.card = 3 → ∀ {yStar : α}, yStar ∈ Y →
    ∃ P : Finset (Finset α), IsEndpointPathCover G (X ∪ Y) yStar P ∧ P.card = Y.card - 3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X Y hm hdisj hstar hX3 yStar hyStar
    let Y' := Y.erase yStar
    have hY'_eq : Y' = Y \ {yStar} := by ext z; simp [Y', and_comm]
    -- Case A: some x0 ∈ X has ≤ 1 neighbor in Y'
    by_cases hCaseA : ∃ x0 ∈ X, (Y'.filter fun y => G.Adj x0 y).card ≤ 1
    · obtain ⟨x0, hx0, hkill⟩ := hCaseA
      have h2 := starCond_two_nbrs G hstar hx0
      have hy1_ex : (Y'.filter fun y => G.Adj x0 y).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub : (Y.filter fun y => G.Adj x0 y) ⊆ {yStar} := by
          intro z hz
          rw [Finset.mem_singleton]
          by_contra hzne
          have : z ∈ Y'.filter fun y => G.Adj x0 y :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzne, (Finset.mem_filter.mp hz).1⟩, (Finset.mem_filter.mp hz).2⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this; omega
      obtain ⟨y1, hy1⟩ := hy1_ex
      have hy1Y' : y1 ∈ Y' := (Finset.mem_filter.mp hy1).1
      have hx0y1 : G.Adj x0 y1 := (Finset.mem_filter.mp hy1).2
      have hx0yStar : G.Adj x0 yStar := by
        by_contra hno
        have hsub : (Y.filter fun y => G.Adj x0 y) ⊆ Y'.filter fun y => G.Adj x0 y := by
          intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_erase.mpr ⟨fun h => hno (h ▸ hz.2), hz.1⟩, hz.2⟩
        have := (Finset.card_le_card hsub).trans hkill
        omega
      have hstar' := starCond_erase_pair G hstar hx0 hyStar (hY'_eq ▸ hkill)
      have hdisj' : Disjoint (X.erase x0) Y' := hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hX2 : (X.erase x0).card = 2 := by rw [Finset.card_erase_of_mem hx0, hX3]
      obtain ⟨P', hP', hcard'⟩ := star_cond_endpoint_card_two G hdisj' hstar' hX2 hy1Y'
      have hx0_not : x0 ∉ X.erase x0 ∪ Y' := by
        simp only [Y', Finset.mem_union, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h _ => h rfl, fun _ hY => Finset.disjoint_left.mp hdisj hx0 hY⟩
      have hyS_not : yStar ∉ X.erase x0 ∪ Y' := by
        simp only [Y', Finset.mem_union, Finset.mem_erase, not_or, not_and]
        exact ⟨fun _ hX => Finset.disjoint_left.mp hdisj hX hyStar, fun h _ => h rfl⟩
      have hxy : x0 ≠ yStar := fun h => Finset.disjoint_left.mp hdisj hx0 (h ▸ hyStar)
      obtain ⟨P, hP, hcard⟩ := extend_endpoint_pathCover G hx0_not hyS_not hxy hx0y1.symm hx0yStar hP'
      have hunion : insert yStar (insert x0 (X.erase x0 ∪ Y')) = X ∪ Y := by
        ext z
        simp only [Y', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, hX⟩ | ⟨_, hY⟩)
          · exact Or.inr hyStar
          · exact Or.inl hx0
          · exact Or.inl hX
          · exact Or.inr hY
        · rintro (hX | hY)
          · by_cases h : z = x0
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl ⟨h, hX⟩))
          · by_cases h : z = yStar
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr ⟨h, hY⟩))
      rw [hunion] at hP
      rw [hcard', Finset.card_erase_of_mem hyStar] at hcard
      exact ⟨P, hP, by omega⟩
    · -- Case B: every x ∈ X has ≥ 2 neighbors in Y'
      push Not at hCaseA
      by_cases hB1 : SatisfiesStarCond G X Y'
      · have hY'_card : Y'.card < m := by
          rw [← hm, Finset.card_erase_of_mem hyStar]
          have := Finset.card_pos.mpr ⟨yStar, hyStar⟩; omega
        have hY'_ne : Y'.Nonempty := by
          obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
          have := hCaseA x0 hx0
          obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (Y'.filter fun y => G.Adj x0 y).card)
          exact ⟨y0, (Finset.mem_filter.mp hy0).1⟩
        obtain ⟨y0, hy0⟩ := hY'_ne
        have hdisj' : Disjoint X Y' := hdisj.mono_right (Finset.erase_subset _ _)
        obtain ⟨P', hP', hcard'⟩ := ih Y'.card hY'_card rfl hdisj' hB1 hX3 hy0
        have hyS_not : yStar ∉ X ∪ Y' := by
          simp only [Y', Finset.mem_union, Finset.mem_erase, not_or, not_and]
          exact ⟨fun hX => Finset.disjoint_left.mp hdisj hX hyStar, fun h _ => h rfl⟩
        obtain ⟨P, hP, hcard⟩ := add_singleton_endpoint_pathCover G hyS_not hP'
        have hunion : insert yStar (X ∪ Y') = X ∪ Y := by
          ext z; simp only [Y', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (rfl | hX | ⟨_, hY⟩)
            · exact Or.inr hyStar
            · exact Or.inl hX
            · exact Or.inr hY
          · rintro (hX | hY)
            · exact Or.inr (Or.inl hX)
            · by_cases h : z = yStar
              · exact Or.inl h
              · exact Or.inr (Or.inr ⟨h, hY⟩)
        rw [hunion] at hP
        have h3leY' : 3 ≤ Y'.card := by
          have hT := hB1 Y' (Finset.Subset.refl Y')
          have hfilt : (X.filter fun x => ((Y' \ Y').filter fun y => G.Adj x y).card ≤ 1) = X := by
            ext x; simp
          rw [hfilt, hX3] at hT; exact hT
        rw [hcard', Finset.card_erase_of_mem hyStar] at hcard
        exact ⟨P, hP, by omega⟩
      · -- Subcase B2: (X, Y') fails (*)
        unfold SatisfiesStarCond at hB1
        push Not at hB1
        obtain ⟨T', hT'sub, hT'fail⟩ := hB1
        have hT'_le2 : T'.card ≤ 2 := by
          have hle3 : (X.filter fun x => ((Y' \ T').filter fun y => G.Adj x y).card ≤ 1).card ≤ 3 :=
            (Finset.card_filter_le _ _).trans hX3.le
          omega
        have hT'_pos : 1 ≤ T'.card := by
          by_contra h0
          have hT'e : T' = ∅ := Finset.card_eq_zero.mp (by omega)
          subst hT'e
          have hemp : (X.filter fun x => ((Y' \ ∅).filter fun y => G.Adj x y).card ≤ 1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [Finset.mem_filter, Finset.sdiff_empty] at hx
            have := hCaseA x hx.1; omega
          rw [hemp] at hT'fail; simp at hT'fail
        by_cases hB2a : ∃ u ∈ Y', 2 ≤ (X.filter fun x => ((Y' \ {u}).filter fun y => G.Adj x y).card ≤ 1).card
        · -- Subcase B2a
          obtain ⟨u, huY', hu_ge2⟩ := hB2a
          obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_of_two_le_card hu_ge2
          have ha1X : a1 ∈ X := (Finset.mem_filter.mp ha1).1
          have ha2X : a2 ∈ X := (Finset.mem_filter.mp ha2).1
          have ha1_k : ((Y' \ {u}).filter fun y => G.Adj a1 y).card ≤ 1 := (Finset.mem_filter.mp ha1).2
          have ha2_k : ((Y' \ {u}).filter fun y => G.Adj a2 y).card ≤ 1 := (Finset.mem_filter.mp ha2).2
          have huY : u ∈ Y := (Finset.mem_erase.mp huY').2
          have hu_ne : u ≠ yStar := (Finset.mem_erase.mp huY').1
          have hpair_adj : G.Adj a1 yStar ∨ G.Adj a2 yStar := by
            by_contra hno
            push Not at hno
            have hTu := hstar {u} (Finset.singleton_subset_iff.mpr huY)
            rw [Finset.card_singleton] at hTu
            have hsub_rem : ∀ a, ¬G.Adj a yStar →
                (Y \ {u}).filter (fun y => G.Adj a y) ⊆ (Y' \ {u}).filter (fun y => G.Adj a y) := by
              intro a hna y hy
              rw [Finset.mem_filter, Finset.mem_sdiff] at hy ⊢
              exact ⟨⟨Finset.mem_erase.mpr ⟨fun h => hna (h ▸ hy.2), hy.1.1⟩, hy.1.2⟩, hy.2⟩
            have hmem_k : ({a1, a2} : Finset α) ⊆
                X.filter fun x => ((Y \ {u}).filter fun y => G.Adj x y).card ≤ 1 := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨ha1X, (Finset.card_le_card (hsub_rem z hno.1)).trans ha1_k⟩
              · exact Finset.mem_filter.mpr ⟨ha2X, (Finset.card_le_card (hsub_rem z hno.2)).trans ha2_k⟩
            have hle := Finset.card_le_card hmem_k
            rw [Finset.card_pair ha12] at hle
            omega
          have hord : ∃ x1 x2, ({a1, a2} : Finset α) = {x1, x2} ∧ x1 ≠ x2 ∧
              G.Adj x1 yStar ∧ x1 ∈ X ∧ x2 ∈ X ∧
              ((Y' \ {u}).filter fun y => G.Adj x1 y).card ≤ 1 ∧
              ((Y' \ {u}).filter fun y => G.Adj x2 y).card ≤ 1 := by
            rcases hpair_adj with h1 | h2
            · exact ⟨a1, a2, rfl, ha12, h1, ha1X, ha2X, ha1_k, ha2_k⟩
            · exact ⟨a2, a1, Finset.pair_comm a1 a2, ha12.symm, h2, ha2X, ha1X, ha2_k, ha1_k⟩
          obtain ⟨x1, x2, _, hne12, hx1yS, hx1X, hx2X, hx1_k, hx2_k⟩ := hord
          have hX_rem : (X \ {x1, x2}).card = 1 := by
            rw [Finset.card_sdiff_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
                hX3, Finset.card_pair hne12]
          obtain ⟨x3, hx3_eq⟩ := Finset.card_eq_one.mp hX_rem
          have hx3_mem : x3 ∈ X \ {x1, x2} := hx3_eq ▸ Finset.mem_singleton_self x3
          have hx3X : x3 ∈ X := (Finset.mem_sdiff.mp hx3_mem).1
          have hne31 : x3 ≠ x1 := fun h => (Finset.mem_sdiff.mp hx3_mem).2 (by simp [h])
          have hne32 : x3 ≠ x2 := fun h => (Finset.mem_sdiff.mp hx3_mem).2 (by simp [h])
          have hX_eq : X = {x1, x2, x3} := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hzX
              by_cases h1 : z = x1
              · exact Or.inl h1
              · by_cases h2 : z = x2
                · exact Or.inr (Or.inl h2)
                · have : z ∈ X \ {x1, x2} := Finset.mem_sdiff.mpr ⟨hzX, by simp [h1, h2]⟩
                  rw [hx3_eq, Finset.mem_singleton] at this
                  exact Or.inr (Or.inr this)
            · rintro (rfl | rfl | rfl) <;> assumption
          have hadj_u : ∀ x ∈ X, ((Y' \ {u}).filter fun y => G.Adj x y).card ≤ 1 → G.Adj x u := by
            intro x hx hxk
            by_contra hno
            have hsub : (Y'.filter fun y => G.Adj x y) ⊆ (Y' \ {u}).filter fun y => G.Adj x y := by
              intro z hz
              rw [Finset.mem_filter] at hz
              rw [Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨⟨hz.1, by simp; intro h; exact hno (h ▸ hz.2)⟩, hz.2⟩
            have := (Finset.card_le_card hsub).trans hxk
            have := hCaseA x hx; omega
          have hx1u : G.Adj x1 u := hadj_u x1 hx1X hx1_k
          have hx2u : G.Adj x2 u := hadj_u x2 hx2X hx2_k
          have hv2_ex : ((Y' \ {u}).filter fun y => G.Adj x2 y).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hsub : (Y'.filter fun y => G.Adj x2 y) ⊆ {u} := by
              intro z hz
              rw [Finset.mem_singleton]
              by_contra hzu
              have : z ∈ (Y' \ {u}).filter fun y => G.Adj x2 y :=
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1, by simp [hzu]⟩,
                  (Finset.mem_filter.mp hz).2⟩
              rw [hemp] at this; exact Finset.notMem_empty _ this
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this
            have := hCaseA x2 hx2X; omega
          obtain ⟨v2, hv2⟩ := hv2_ex
          have hv2Y' : v2 ∈ Y' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv2).1).1
          have hv2Y : v2 ∈ Y := (Finset.mem_erase.mp hv2Y').2
          have hv2_ne_yS : v2 ≠ yStar := (Finset.mem_erase.mp hv2Y').1
          have hv2_ne_u : v2 ≠ u := by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv2).1).2
          have hx2v2 : G.Adj x2 v2 := (Finset.mem_filter.mp hv2).2
          have hrem_eq : Y \ {u, yStar} = Y' \ {u} := by
            ext z; simp only [Y', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hx3_2 : 2 ≤ ((Y' \ {u}).filter fun y => G.Adj x3 y).card := by
            by_contra hlt
            have hT2 := hstar {u, yStar} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
            rw [Finset.card_pair hu_ne] at hT2
            have hsub : X ⊆ X.filter fun x => ((Y \ {u, yStar}).filter fun y => G.Adj x y).card ≤ 1 := by
              intro z hz
              rw [Finset.mem_filter, hrem_eq]
              refine ⟨hz, ?_⟩
              rw [hX_eq] at hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hx1_k
              · exact hx2_k
              · omega
            have := Finset.card_le_card hsub
            rw [hX3] at this; omega
          obtain ⟨a, ha, b, hb, hab⟩ := exists_two_of_two_le_card hx3_2
          have haY' : a ∈ Y' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
          have haY : a ∈ Y := (Finset.mem_erase.mp haY').2
          have ha_ne_yS : a ≠ yStar := (Finset.mem_erase.mp haY').1
          have ha_ne_u : a ≠ u := by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2
          have hx3a : G.Adj x3 a := (Finset.mem_filter.mp ha).2
          have hbY' : b ∈ Y' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
          have hbY : b ∈ Y := (Finset.mem_erase.mp hbY').2
          have hb_ne_yS : b ≠ yStar := (Finset.mem_erase.mp hbY').1
          have hb_ne_u : b ≠ u := by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
          have hx3b : G.Adj x3 b := (Finset.mem_filter.mp hb).2
          by_cases hv2a : v2 = a
          · subst hv2a
            have hnd := nodup_bip7 hdisj hyStar huY hv2Y hbY hx1X hx2X hx3X
              hu_ne.symm hv2_ne_yS.symm hb_ne_yS.symm hv2_ne_u.symm hb_ne_u.symm hab
              hne12 hne31.symm hne32.symm
            obtain ⟨p, hp, hsup⟩ := mkP7 G hx1yS.symm hx1u hx2u.symm hx2v2 hx3a.symm hx3b hnd
            have hY0 : ({yStar, u, v2, b} : Finset α) ⊆ Y := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl <;> assumption
            have hcard4 : ({yStar, u, v2, b} : Finset α).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hu_ne.symm, hv2_ne_yS.symm, hb_ne_yS.symm]),
                  Finset.card_insert_of_notMem (by simp [hv2_ne_u.symm, hb_ne_u.symm]),
                  Finset.card_pair hab]
            have h4le : 4 ≤ Y.card := hcard4 ▸ Finset.card_le_card hY0
            have hsup' : p.support.toFinset = X ∪ {yStar, u, v2, b} := by
              rw [hsup, hX_eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
            obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar (Or.inl rfl)
            rw [hcard4] at hcard; exact ⟨P, hP, by omega⟩
          · by_cases hv2b : v2 = b
            · subst hv2b
              have hnd := nodup_bip7 hdisj hyStar huY hv2Y haY hx1X hx2X hx3X
                hu_ne.symm hv2_ne_yS.symm ha_ne_yS.symm hv2_ne_u.symm ha_ne_u.symm hab.symm
                hne12 hne31.symm hne32.symm
              obtain ⟨p, hp, hsup⟩ := mkP7 G hx1yS.symm hx1u hx2u.symm hx2v2 hx3b.symm hx3a hnd
              have hY0 : ({yStar, u, v2, a} : Finset α) ⊆ Y := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl <;> assumption
              have hcard4 : ({yStar, u, v2, a} : Finset α).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hu_ne.symm, hv2_ne_yS.symm, ha_ne_yS.symm]),
                    Finset.card_insert_of_notMem (by simp [hv2_ne_u.symm, ha_ne_u.symm]),
                    Finset.card_pair hab.symm]
              have h4le : 4 ≤ Y.card := hcard4 ▸ Finset.card_le_card hY0
              have hsup' : p.support.toFinset = X ∪ {yStar, u, v2, a} := by
                rw [hsup, hX_eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
              obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar (Or.inl rfl)
              rw [hcard4] at hcard; exact ⟨P, hP, by omega⟩
            · have hnd1 := nodup_bip5 hdisj hyStar huY hv2Y hx1X hx2X hu_ne.symm hv2_ne_yS.symm hv2_ne_u.symm hne12
              obtain ⟨p1, hp1, hsup1⟩ := mkP5 G hx1yS.symm hx1u hx2u.symm hx2v2 hnd1
              obtain ⟨p2, hp2, hsup2⟩ := mkP3 G hx3a.symm hx3b hab
              have hY0 : ({yStar, u, v2, a, b} : Finset α) ⊆ Y := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
              have hdisj12 : Disjoint p1.support.toFinset p2.support.toFinset := by
                rw [hsup1, hsup2]
                exact disjoint_bip5_bip3 hdisj hyStar huY hv2Y haY hbY hx1X hx2X hx3X
                  ha_ne_yS.symm hb_ne_yS.symm ha_ne_u.symm hb_ne_u.symm hv2a hv2b hne31.symm hne32.symm
              have hunion : p1.support.toFinset ∪ p2.support.toFinset = X ∪ {yStar, u, v2, a, b} := by
                rw [hsup1, hsup2, hX_eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
              have hcard5 : ({yStar, u, v2, a, b} : Finset α).card = 5 := by
                rw [Finset.card_insert_of_notMem (by simp [hu_ne.symm, hv2_ne_yS.symm, ha_ne_yS.symm, hb_ne_yS.symm]),
                    Finset.card_insert_of_notMem (by simp [hv2_ne_u.symm, ha_ne_u.symm, hb_ne_u.symm]),
                    Finset.card_insert_of_notMem (by simp [hv2a, hv2b]),
                    Finset.card_pair hab]
              have h5le : 5 ≤ Y.card := hcard5 ▸ Finset.card_le_card hY0
              obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_two_paths G p1 hp1 p2 hp2 hdisj hY0 hdisj12 hunion hyStar (Or.inl rfl)
              rw [hcard5] at hcard; exact ⟨P, hP, by omega⟩
        · -- Subcase B2b
          push Not at hB2a
          have hT'2 : T'.card = 2 := by
            by_contra hne2
            have hT'1 : T'.card = 1 := by omega
            obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hT'1
            have huY' : u ∈ Y' := hT'sub (Finset.mem_singleton_self u)
            have := hB2a u huY'
            rw [Finset.card_singleton] at hT'fail; omega
          obtain ⟨u0, v0, huv0, rfl⟩ := Finset.card_eq_two.mp hT'2
          have hu0Y' : u0 ∈ Y' := hT'sub (by simp)
          have hv0Y' : v0 ∈ Y' := hT'sub (by simp)
          have hu0Y : u0 ∈ Y := (Finset.mem_erase.mp hu0Y').2
          have hv0Y : v0 ∈ Y := (Finset.mem_erase.mp hv0Y').2
          have hall_kill : ∀ x ∈ X, ((Y' \ {u0, v0}).filter fun y => G.Adj x y).card ≤ 1 := by
            have hfilt_eq : (X.filter fun x => ((Y' \ {u0, v0}).filter fun y => G.Adj x y).card ≤ 1) = X :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_pair huv0] at hT'fail; omega)
            intro x hx
            rw [← hfilt_eq] at hx
            exact (Finset.mem_filter.mp hx).2
          have hx1_ex : ∃ x1 ∈ X, G.Adj x1 yStar := by
            by_contra hnone
            push Not at hnone
            have hT2 := hstar {u0, v0} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
            rw [Finset.card_pair huv0] at hT2
            have hsub : X ⊆ X.filter fun x => ((Y \ {u0, v0}).filter fun y => G.Adj x y).card ≤ 1 := by
              intro x hx
              rw [Finset.mem_filter]
              refine ⟨hx, ?_⟩
              have hsub_rem : (Y \ {u0, v0}).filter (fun y => G.Adj x y) ⊆
                  (Y' \ {u0, v0}).filter (fun y => G.Adj x y) := by
                intro z hz
                rw [Finset.mem_filter, Finset.mem_sdiff] at hz ⊢
                exact ⟨⟨Finset.mem_erase.mpr ⟨fun h => hnone x hx (h ▸ hz.2), hz.1.1⟩, hz.1.2⟩, hz.2⟩
              exact (Finset.card_le_card hsub_rem).trans (hall_kill x hx)
            have := Finset.card_le_card hsub
            rw [hX3] at this; omega
          obtain ⟨x1, hx1X, hx1yS⟩ := hx1_ex
          have hx1_uv : G.Adj x1 u0 ∨ G.Adj x1 v0 := by
            by_contra hno; push Not at hno
            have hsub : (Y'.filter fun y => G.Adj x1 y) ⊆ (Y' \ {u0, v0}).filter fun y => G.Adj x1 y := by
              intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨⟨hz.1, by simp; exact ⟨fun h => hno.1 (h ▸ hz.2), fun h => hno.2 (h ▸ hz.2)⟩⟩, hz.2⟩
            have := (Finset.card_le_card hsub).trans (hall_kill x1 hx1X)
            have := hCaseA x1 hx1X; omega
          have huv_ord : ∃ u v, ({u0, v0} : Finset α) = {u, v} ∧ u ≠ v ∧ u ∈ Y' ∧ v ∈ Y' ∧ G.Adj x1 u := by
            rcases hx1_uv with h1 | h2
            · exact ⟨u0, v0, rfl, huv0, hu0Y', hv0Y', h1⟩
            · exact ⟨v0, u0, Finset.pair_comm u0 v0, huv0.symm, hv0Y', hu0Y', h2⟩
          obtain ⟨u, v, huv_eq, huv, huY', hvY', hx1u⟩ := huv_ord
          rw [huv_eq] at hall_kill
          have huY : u ∈ Y := (Finset.mem_erase.mp huY').2
          have hvY : v ∈ Y := (Finset.mem_erase.mp hvY').2
          have hu_ne : u ≠ yStar := (Finset.mem_erase.mp huY').1
          have hv_ne : v ≠ yStar := (Finset.mem_erase.mp hvY').1
          have hrem2 : (X.erase x1).card = 2 := by rw [Finset.card_erase_of_mem hx1X, hX3]
          obtain ⟨b1, b2, hb12, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
          have hb1X : b1 ∈ X := Finset.mem_of_mem_erase (hrem_eq ▸ Finset.mem_insert_self b1 {b2})
          have hb2X : b2 ∈ X := Finset.mem_of_mem_erase (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))
          have hne_x1b1 : x1 ≠ b1 := (Finset.ne_of_mem_erase (hrem_eq ▸ Finset.mem_insert_self b1 {b2})).symm
          have hne_x1b2 : x1 ≠ b2 := (Finset.ne_of_mem_erase (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))).symm
          have hord23 : ∃ x2 x3, ({b1, b2} : Finset α) = {x2, x3} ∧ x2 ≠ x3 ∧
              x2 ∈ X ∧ x3 ∈ X ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧
              2 ≤ ((Y' \ {u}).filter fun y => G.Adj x2 y).card := by
            by_cases h1 : 2 ≤ ((Y' \ {u}).filter fun y => G.Adj b1 y).card
            · exact ⟨b1, b2, rfl, hb12, hb1X, hb2X, hne_x1b1, hne_x1b2, h1⟩
            · by_cases h2 : 2 ≤ ((Y' \ {u}).filter fun y => G.Adj b2 y).card
              · exact ⟨b2, b1, Finset.pair_comm b1 b2, hb12.symm, hb2X, hb1X, hne_x1b2, hne_x1b1, h2⟩
              · exfalso
                have hsub : ({b1, b2} : Finset α) ⊆ X.filter fun x => ((Y' \ {u}).filter fun y => G.Adj x y).card ≤ 1 := by
                  intro z hz; rw [Finset.mem_filter]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact ⟨hb1X, by omega⟩
                  · exact ⟨hb2X, by omega⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_pair hb12] at this
                have := hB2a u huY'; omega
          obtain ⟨x2, x3, h23_eq, hne23, hx2X, hx3X, hne12, hne13, hx2_remu⟩ := hord23
          have hX_eq : X = {x1, x2, x3} := by
            rw [← Finset.insert_erase hx1X, hrem_eq, h23_eq]
          have hget_pair : ∀ x ∈ X, ∀ a b : α, a ≠ b →
              2 ≤ ((Y' \ {a}).filter fun y => G.Adj x y).card →
              ((Y' \ {a, b}).filter fun y => G.Adj x y).card ≤ 1 →
              G.Adj x b ∧ ∃ w ∈ Y' \ {a, b}, G.Adj x w := by
            intro x _ a b _ h2 h1
            have hxb : G.Adj x b := by
              by_contra hno
              have hsub : (Y' \ {a}).filter (fun y => G.Adj x y) ⊆ (Y' \ {a, b}).filter (fun y => G.Adj x y) := by
                intro z hz; rw [Finset.mem_filter, Finset.mem_sdiff] at hz ⊢
                exact ⟨⟨hz.1.1, by
                  have hza : z ≠ a := by simpa using hz.1.2
                  have hzb : z ≠ b := fun h => hno (h ▸ hz.2)
                  simp [hza, hzb]⟩, hz.2⟩
              have := (Finset.card_le_card hsub).trans h1; omega
            have hw_ex : ((Y' \ {a, b}).filter fun y => G.Adj x y).Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hsub : (Y' \ {a}).filter (fun y => G.Adj x y) ⊆ {b} := by
                intro z hz; rw [Finset.mem_singleton]; by_contra hzb
                have hza : z ≠ a := by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
                have : z ∈ (Y' \ {a, b}).filter fun y => G.Adj x y :=
                  Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1, by simp [hza, hzb]⟩,
                    (Finset.mem_filter.mp hz).2⟩
                rw [hemp] at this; exact Finset.notMem_empty _ this
              have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
            obtain ⟨w, hw⟩ := hw_ex
            exact ⟨hxb, w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
          obtain ⟨hx2v, w2, hw2_mem, hx2w2⟩ := hget_pair x2 hx2X u v huv hx2_remu (hall_kill x2 hx2X)
          have hw2Y' : w2 ∈ Y' := (Finset.mem_sdiff.mp hw2_mem).1
          have hw2Y : w2 ∈ Y := (Finset.mem_erase.mp hw2Y').2
          have hw2_ne_yS : w2 ≠ yStar := (Finset.mem_erase.mp hw2Y').1
          have hw2_ne_u : w2 ≠ u := fun h => (Finset.mem_sdiff.mp hw2_mem).2 (by simp [h])
          have hw2_ne_v : w2 ≠ v := fun h => (Finset.mem_sdiff.mp hw2_mem).2 (by simp [h])
          by_cases hx3_remv : 2 ≤ ((Y' \ {v}).filter fun y => G.Adj x3 y).card
          · have hkill3_vu : ((Y' \ {v, u}).filter fun y => G.Adj x3 y).card ≤ 1 := by
              rw [Finset.pair_comm v u]; exact hall_kill x3 hx3X
            obtain ⟨hx3u, w3, hw3_mem, hx3w3⟩ := hget_pair x3 hx3X v u huv.symm hx3_remv hkill3_vu
            have hw3Y' : w3 ∈ Y' := (Finset.mem_sdiff.mp hw3_mem).1
            have hw3Y : w3 ∈ Y := (Finset.mem_erase.mp hw3Y').2
            have hw3_ne_yS : w3 ≠ yStar := (Finset.mem_erase.mp hw3Y').1
            have hw3_ne_u : w3 ≠ u := fun h => (Finset.mem_sdiff.mp hw3_mem).2 (by simp [h])
            have hw3_ne_v : w3 ≠ v := fun h => (Finset.mem_sdiff.mp hw3_mem).2 (by simp [h])
            by_cases hw23 : w2 = w3
            · subst hw23
              have hnd := nodup_bip7 hdisj hyStar huY hw2Y hvY hx1X hx3X hx2X
                hu_ne.symm hw2_ne_yS.symm hv_ne.symm hw2_ne_u.symm huv hw2_ne_v
                hne13 hne12 hne23.symm
              obtain ⟨p, hp, hsup⟩ := mkP7 G hx1yS.symm hx1u hx3u.symm hx3w3 hx2w2.symm hx2v hnd
              have hY0 : ({yStar, u, w2, v} : Finset α) ⊆ Y := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl <;> assumption
              have hcard4 : ({yStar, u, w2, v} : Finset α).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hu_ne.symm, hw2_ne_yS.symm, hv_ne.symm]),
                    Finset.card_insert_of_notMem (by simp [hw2_ne_u.symm, huv]),
                    Finset.card_pair hw2_ne_v]
              have h4le : 4 ≤ Y.card := hcard4 ▸ Finset.card_le_card hY0
              have hsup' : p.support.toFinset = X ∪ {yStar, u, w2, v} := by
                rw [hsup, hX_eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
              obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar (Or.inl rfl)
              rw [hcard4] at hcard; exact ⟨P, hP, by omega⟩
            · have hnd1 := nodup_bip5 hdisj hyStar huY hw3Y hx1X hx3X hu_ne.symm hw3_ne_yS.symm hw3_ne_u.symm hne13
              obtain ⟨p1, hp1, hsup1⟩ := mkP5 G hx1yS.symm hx1u hx3u.symm hx3w3 hnd1
              obtain ⟨p2, hp2, hsup2⟩ := mkP3 G hx2v.symm hx2w2 hw2_ne_v.symm
              have hY0 : ({yStar, u, w3, v, w2} : Finset α) ⊆ Y := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
              have hdisj12 : Disjoint p1.support.toFinset p2.support.toFinset := by
                rw [hsup1, hsup2]
                exact disjoint_bip5_bip3 hdisj hyStar huY hw3Y hvY hw2Y hx1X hx3X hx2X
                  hv_ne.symm hw2_ne_yS.symm huv hw2_ne_u.symm hw3_ne_v (Ne.symm hw23) hne12 hne23.symm
              have hunion : p1.support.toFinset ∪ p2.support.toFinset = X ∪ {yStar, u, w3, v, w2} := by
                rw [hsup1, hsup2, hX_eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
              have hcard5 : ({yStar, u, w3, v, w2} : Finset α).card = 5 := by
                rw [Finset.card_insert_of_notMem (by simp [hu_ne.symm, hw3_ne_yS.symm, hv_ne.symm, hw2_ne_yS.symm]),
                    Finset.card_insert_of_notMem (by simp [hw3_ne_u.symm, huv, hw2_ne_u.symm]),
                    Finset.card_insert_of_notMem (by simp [hw3_ne_v, Ne.symm hw23]),
                    Finset.card_pair hw2_ne_v.symm]
              have h5le : 5 ≤ Y.card := hcard5 ▸ Finset.card_le_card hY0
              obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_two_paths G p1 hp1 p2 hp2 hdisj hY0 hdisj12 hunion hyStar (Or.inl rfl)
              rw [hcard5] at hcard; exact ⟨P, hP, by omega⟩
          · have hx3_k : ((Y' \ {v}).filter fun y => G.Adj x3 y).card ≤ 1 := by omega
            have hx3v : G.Adj x3 v := by
              by_contra hno
              have hsub : (Y'.filter fun y => G.Adj x3 y) ⊆ (Y' \ {v}).filter fun y => G.Adj x3 y := by
                intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_filter, Finset.mem_sdiff]
                exact ⟨⟨hz.1, by simp; intro h; exact hno (h ▸ hz.2)⟩, hz.2⟩
              have := (Finset.card_le_card hsub).trans hx3_k
              have := hCaseA x3 hx3X; omega
            have hz_ex : ((Y' \ {v}).filter fun y => G.Adj x3 y).Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hsub : (Y'.filter fun y => G.Adj x3 y) ⊆ {v} := by
                intro z hz; rw [Finset.mem_singleton]; by_contra hzv
                have : z ∈ (Y' \ {v}).filter fun y => G.Adj x3 y :=
                  Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1, by simp [hzv]⟩, (Finset.mem_filter.mp hz).2⟩
                rw [hemp] at this; exact Finset.notMem_empty _ this
              have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this
              have := hCaseA x3 hx3X; omega
            obtain ⟨z, hz⟩ := hz_ex
            have hzY' : z ∈ Y' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
            have hzY : z ∈ Y := (Finset.mem_erase.mp hzY').2
            have hz_ne_yS : z ≠ yStar := (Finset.mem_erase.mp hzY').1
            have hz_ne_v : z ≠ v := by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
            have hx3z : G.Adj x3 z := (Finset.mem_filter.mp hz).2
            by_cases hzu : z = u
            · subst hzu
              have hnd := nodup_bip7 hdisj hyStar hzY hvY hw2Y hx1X hx3X hx2X
                hu_ne.symm hv_ne.symm hw2_ne_yS.symm huv hw2_ne_u.symm hw2_ne_v.symm
                hne13 hne12 hne23.symm
              obtain ⟨p, hp, hsup⟩ := mkP7 G hx1yS.symm hx1u hx3z.symm hx3v hx2v.symm hx2w2 hnd
              have hY0 : ({yStar, z, v, w2} : Finset α) ⊆ Y := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl <;> assumption
              have hcard4 : ({yStar, z, v, w2} : Finset α).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hu_ne.symm, hv_ne.symm, hw2_ne_yS.symm]),
                    Finset.card_insert_of_notMem (by simp [huv, hw2_ne_u.symm]),
                    Finset.card_pair hw2_ne_v.symm]
              have h4le : 4 ≤ Y.card := hcard4 ▸ Finset.card_le_card hY0
              have hsup' : p.support.toFinset = X ∪ {yStar, z, v, w2} := by
                rw [hsup, hX_eq]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
              obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar (Or.inl rfl)
              rw [hcard4] at hcard; exact ⟨P, hP, by omega⟩
            · have hx2_remv : 2 ≤ ((Y' \ {v}).filter fun y => G.Adj x2 y).card := by
                by_contra hlt
                have hsub : ({x2, x3} : Finset α) ⊆ X.filter fun x => ((Y' \ {v}).filter fun y => G.Adj x y).card ≤ 1 := by
                  intro t ht; rw [Finset.mem_filter]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl
                  · exact ⟨hx2X, by omega⟩
                  · exact ⟨hx3X, hx3_k⟩
                have := Finset.card_le_card hsub; rw [Finset.card_pair hne23] at this
                have := hB2a v hvY'; omega
              have hkill2_vu : ((Y' \ {v, u}).filter fun y => G.Adj x2 y).card ≤ 1 := by
                rw [Finset.pair_comm v u]; exact hall_kill x2 hx2X
              obtain ⟨hx2u, _⟩ := hget_pair x2 hx2X v u huv.symm hx2_remv hkill2_vu
              by_cases hzw2 : z = w2
              · subst hzw2
                have hnd := nodup_bip7 hdisj hyStar huY hzY hvY hx1X hx2X hx3X
                  hu_ne.symm hz_ne_yS.symm hv_ne.symm (Ne.symm hzu) huv hz_ne_v
                  hne12 hne13 hne23
                obtain ⟨p, hp, hsup⟩ := mkP7 G hx1yS.symm hx1u hx2u.symm hx2w2 hx3z.symm hx3v hnd
                have hY0 : ({yStar, u, z, v} : Finset α) ⊆ Y := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl | rfl <;> assumption
                have hcard4 : ({yStar, u, z, v} : Finset α).card = 4 := by
                  rw [Finset.card_insert_of_notMem (by simp [hu_ne.symm, hz_ne_yS.symm, hv_ne.symm]),
                      Finset.card_insert_of_notMem (by simp [Ne.symm hzu, huv]),
                      Finset.card_pair hz_ne_v]
                have h4le : 4 ≤ Y.card := hcard4 ▸ Finset.card_le_card hY0
                have hsup' : p.support.toFinset = X ∪ {yStar, u, z, v} := by
                  rw [hsup, hX_eq]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
                obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_one_path G p hp hdisj hY0 hsup' hyStar (Or.inl rfl)
                rw [hcard4] at hcard; exact ⟨P, hP, by omega⟩
              · have hnd1 := nodup_bip5 hdisj hyStar huY hw2Y hx1X hx2X hu_ne.symm hw2_ne_yS.symm hw2_ne_u.symm hne12
                obtain ⟨p1, hp1, hsup1⟩ := mkP5 G hx1yS.symm hx1u hx2u.symm hx2w2 hnd1
                obtain ⟨p2, hp2, hsup2⟩ := mkP3 G hx3v.symm hx3z hz_ne_v.symm
                have hY0 : ({yStar, u, w2, v, z} : Finset α) ⊆ Y := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
                have hdisj12 : Disjoint p1.support.toFinset p2.support.toFinset := by
                  rw [hsup1, hsup2]
                  exact disjoint_bip5_bip3 hdisj hyStar huY hw2Y hvY hzY hx1X hx2X hx3X
                    hv_ne.symm hz_ne_yS.symm huv (Ne.symm hzu) hw2_ne_v (Ne.symm hzw2) hne13 hne23
                have hunion : p1.support.toFinset ∪ p2.support.toFinset = X ∪ {yStar, u, w2, v, z} := by
                  rw [hsup1, hsup2, hX_eq]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
                have hcard5 : ({yStar, u, w2, v, z} : Finset α).card = 5 := by
                  rw [Finset.card_insert_of_notMem (by simp [hu_ne.symm, hw2_ne_yS.symm, hv_ne.symm, hz_ne_yS.symm]),
                      Finset.card_insert_of_notMem (by simp [hw2_ne_u.symm, huv, Ne.symm hzu]),
                      Finset.card_insert_of_notMem (by simp [hw2_ne_v, Ne.symm hzw2]),
                      Finset.card_pair hz_ne_v.symm]
                have h5le : 5 ≤ Y.card := hcard5 ▸ Finset.card_le_card hY0
                obtain ⟨P, hP, hcard⟩ := endpoint_pathCover_two_paths G p1 hp1 p2 hp2 hdisj hY0 hdisj12 hunion hyStar (Or.inl rfl)
                rw [hcard5] at hcard; exact ⟨P, hP, by omega⟩

/-- **Theorem 3 (`star_cond_endpoint_pathCover_le_three`)**:
Unified endpoint-prescribed linear forest theorem for `|X| ≤ 3` under `(*)`. -/
theorem star_cond_endpoint_pathCover_le_three [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hdisj : Disjoint X Y) (hstar : SatisfiesStarCond G X Y)
    (hXle : X.card ≤ 3) {yStar : α} (hyStar : yStar ∈ Y) :
    ∃ P : Finset (Finset α), IsEndpointPathCover G (X ∪ Y) yStar P ∧
      P.card = Y.card - X.card ∧ X.card < Y.card := by
  have hXltY : X.card < Y.card := by
    by_cases h0 : X.card = 0
    · have := Finset.card_pos.mpr ⟨yStar, hyStar⟩; omega
    · have hT := hstar (Y.erase yStar) (Finset.erase_subset _ _)
      have hfilt : (X.filter fun x => ((Y \ Y.erase yStar).filter fun y => G.Adj x y).card ≤ 1) = X := by
        ext x
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        have hsub : (Y \ Y.erase yStar).filter (fun y => G.Adj x y) ⊆ {yStar} := by
          intro z hz
          have := (Finset.mem_filter.mp hz).1
          rw [Finset.mem_sdiff, Finset.mem_erase] at this
          rw [Finset.mem_singleton]
          by_contra hne
          exact this.2 ⟨hne, this.1⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      rw [hfilt, Finset.card_erase_of_mem hyStar] at hT
      have := Finset.card_pos.mpr ⟨yStar, hyStar⟩
      omega
  match hXc : X.card with
  | 0 =>
    have hXe : X = ∅ := Finset.card_eq_zero.mp hXc
    subst hXe
    obtain ⟨P, hP, hc⟩ := endpoint_pathCover_singletons G hyStar
    exact ⟨P, by simpa using hP, by simpa using hc, by simpa using hXltY⟩
  | 1 =>
    obtain ⟨P, hP, hc⟩ := star_cond_endpoint_card_one G hdisj hstar hXc hyStar
    exact ⟨P, hP, hc, hXc ▸ hXltY⟩
  | 2 =>
    obtain ⟨P, hP, hc⟩ := star_cond_endpoint_card_two G hdisj hstar hXc hyStar
    exact ⟨P, hP, hc, hXc ▸ hXltY⟩
  | 3 =>
    obtain ⟨P, hP, hc⟩ := star_cond_endpoint_card_three G Y.card rfl hdisj hstar hXc hyStar
    exact ⟨P, hP, hc, hXc ▸ hXltY⟩
  | n + 4 => omega

end EndpointPathCover

/- ### Main Global Theorems for `WrittenOnTheWallII.GraphConjecture40.conjecture40` -/

section MainTheorems

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- **Theorem 4A (`conjecture40_bipartite_of_split_fvs_le_three`)**:
Conjecture 40 holds for EVERY connected bipartite graph `G` on `n ≥ 2` vertices
that admits a 2-coloring `c` and a maximum induced forest `F` whose complement `X = Fᶜ`
has at most 3 vertices in each color class (covers arbitrary `n ≥ 2`, arbitrary degrees,
and balanced splits up to `τ(G) ≤ 6`). -/
theorem conjecture40_bipartite_of_split_fvs_le_three (G : SimpleGraph α)
    (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α)
    (c : α → Fin 2) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {F : Finset α} (hF_acyc : (G.induce F).IsAcyclic)
    (hF_max : F.card = G.largestInducedForestSize)
    (hX0_le : ((Finset.univ \ F).filter fun v => c v = 0).card ≤ 3)
    (hX1_le : ((Finset.univ \ F).filter fun v => c v = 1).card ≤ 3) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  classical
  set X0 := (Finset.univ \ F).filter fun v => c v = 0
  set X1 := (Finset.univ \ F).filter fun v => c v = 1
  set Y0 := F.filter fun v => c v = 0
  set Y1 := F.filter fun v => c v = 1
  have hY1_eq : Y1 = F.filter fun v => c v ≠ 0 := by
    ext v; simp only [Y1, Finset.mem_filter]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
    · simp [h2]
    · rcases fin2_cases (c v) with h0 | h1'
      · exact absurd h0 h2
      · exact h1'
  have hY0_eq : Y0 = F.filter fun v => c v ≠ 1 := by
    ext v; simp only [Y0, Finset.mem_filter]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
    · simp [h2]
    · rcases fin2_cases (c v) with h0 | h1'
      · exact h0
      · exact absurd h1' h2
  have hstar0 : SatisfiesStarCond G X0 Y1 := by
    rw [hY1_eq]; exact bipartite_fvs_star_condition G c hc hF_acyc hF_max 0
  have hstar1 : SatisfiesStarCond G X1 Y0 := by
    rw [hY0_eq]; exact bipartite_fvs_star_condition G c hc hF_acyc hF_max 1
  obtain ⟨u, huF, v, hvF, huv⟩ := max_induced_forest_has_edge G h_conn h_nontriv hF_acyc hF_max
  have hab_ex : ∃ a ∈ Y0, ∃ b ∈ Y1, G.Adj a b := by
    have hne := hc u v huv
    rcases fin2_cases (c u) with hcu | hcu <;>
    rcases fin2_cases (c v) with hcv | hcv
    · exact absurd (hcu.trans hcv.symm) hne
    · exact ⟨u, Finset.mem_filter.mpr ⟨huF, hcu⟩, v, Finset.mem_filter.mpr ⟨hvF, hcv⟩, huv⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨hvF, hcv⟩, u, Finset.mem_filter.mpr ⟨huF, hcu⟩, huv.symm⟩
    · exact absurd (hcu.trans hcv.symm) hne
  obtain ⟨a, haY0, b, hbY1, hab⟩ := hab_ex
  have hdisj0 : Disjoint X0 Y1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz0).1).2 (Finset.mem_filter.mp hz1).1
  have hdisj1 : Disjoint X1 Y0 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).2 (Finset.mem_filter.mp hz0).1
  obtain ⟨P0, hP0, hP0_card, hX0ltY1⟩ := star_cond_endpoint_pathCover_le_three G hdisj0 hstar0 hX0_le hbY1
  obtain ⟨P1, hP1, hP1_card, hX1ltY0⟩ := star_cond_endpoint_pathCover_le_three G hdisj1 hstar1 hX1_le haY0
  have hSdisj : Disjoint (X0 ∪ Y1) (X1 ∪ Y0) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_union.mp hz0 with hX0 | hY1 <;>
    rcases Finset.mem_union.mp hz1 with hX1 | hY0
    · exact absurd ((Finset.mem_filter.mp hX0).2.symm.trans (Finset.mem_filter.mp hX1).2) (by decide)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX0).1).2 (Finset.mem_filter.mp hY0).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX1).1).2 (Finset.mem_filter.mp hY1).1
    · exact absurd ((Finset.mem_filter.mp hY1).2.symm.trans (Finset.mem_filter.mp hY0).2) (by decide)
  have hScover : (X0 ∪ Y1) ∪ (X1 ∪ Y0) = Finset.univ := by
    ext z
    simp only [X0, X1, Y0, Y1, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, iff_true]
    by_cases hzF : z ∈ F
    · rcases fin2_cases (c z) with hcz | hcz
      · exact Or.inr (Or.inr ⟨hzF, hcz⟩)
      · exact Or.inl (Or.inr ⟨hzF, hcz⟩)
    · rcases fin2_cases (c z) with hcz | hcz
      · exact Or.inl (Or.inl ⟨hzF, hcz⟩)
      · exact Or.inr (Or.inl ⟨hzF, hcz⟩)
  obtain ⟨P, hP, hP_card⟩ := merge_endpoint_pathCovers G hSdisj hScover hab.symm hP0 hP1
  have hp_le : pathCoverNumber G ≤ P.card := by
    unfold pathCoverNumber
    exact Nat.sInf_le ⟨P, rfl, hP⟩
  have hF_split : Y0.card + Y1.card = F.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [Y0, Y1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases fin2_cases (c z) with hcz | hcz
        · exact Or.inl ⟨h, hcz⟩
        · exact Or.inr ⟨h, hcz⟩
    · rw [Finset.disjoint_left]; intro z h0 h1
      exact absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide)
  have hX_split : X0.card + X1.card = (Finset.univ \ F).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [X0, X1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases fin2_cases (c z) with hcz | hcz
        · exact Or.inl ⟨h, hcz⟩
        · exact Or.inr ⟨h, hcz⟩
    · rw [Finset.disjoint_left]; intro z h0 h1
      exact absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide)
  have hFc : (Finset.univ \ F).card = Fintype.card α - F.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ]
  have hFle : F.card ≤ Fintype.card α := F.card_le_univ
  have hb_le := largestInducedBipartiteSubgraphSize_le_card G
  apply conjecture40_of_nat_bound G
  omega

/-- **Theorem 4B (`conjecture40_bipartite_of_tau_le_three`)**:
Conjecture 40 holds for EVERY connected bipartite graph `G` on `n ≥ 2` vertices
with feedback vertex number `τ(G) = n - f(G) ≤ 3` (i.e., `Fintype.card α ≤ f(G) + 3`),
for ALL `n ≥ 2` and arbitrary degrees. -/
theorem conjecture40_bipartite_of_tau_le_three (G : SimpleGraph α)
    (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α)
    (h_bip : G.IsBipartite)
    (h_tau : Fintype.card α ≤ G.largestInducedForestSize + 3) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  obtain ⟨col⟩ := h_bip
  obtain ⟨F, hF_acyc, hF_max⟩ := exists_max_induced_forest G
  have hX_le : (Finset.univ \ F).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, hF_max]
    omega
  exact conjecture40_bipartite_of_split_fvs_le_three G h_conn h_nontriv
    (fun v => col v) (fun _ _ hadj => col.valid hadj) hF_acyc hF_max
    ((Finset.card_filter_le _ _).trans hX_le)
    ((Finset.card_filter_le _ _).trans hX_le)

end MainTheorems

end WOWII40GlobalFVS

#print axioms WOWII40GlobalFVS.bipartite_fvs_star_condition
#print axioms WOWII40GlobalFVS.max_induced_forest_has_edge
#print axioms WOWII40GlobalFVS.star_cond_endpoint_pathCover_le_three
#print axioms WOWII40GlobalFVS.conjecture40_bipartite_of_split_fvs_le_three
#print axioms WOWII40GlobalFVS.conjecture40_bipartite_of_tau_le_three
