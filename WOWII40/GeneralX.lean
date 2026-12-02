import FormalConjecturesUtil

/-!
# General-|X| Global FVS 2-Matching & Girth Theorems for Conjecture 40

Moving beyond any finite `|X|` bound, we prove for **arbitrary `|X|`** (with zero `sorry`
and zero custom axioms, against the exact `FormalConjecturesUtil` definitions):

1. `star_cond_endpoint_two_matching` (**Global Endpoint-Prescribed 2-Matching Theorem**, arbitrary `|X|`):
   For ANY finite bipartite cross-graph `(X, Y)` satisfying the Star Condition `(*)` and ANY `yStar ∈ Y`,
   there exists a simple subgraph `M ⊆ X × Y` with
   `deg_M(x) = 2` for all `x ∈ X`, `deg_M(y) ≤ 2` for all `y ∈ Y`, and `deg_M(yStar) ≤ 1`.
   (Proved completely from scratch via alternating-path augmentation + `(*)`.)

2. `bipartite_two_matching_conjecture40` (**Global 2-Matching Relaxation of Conjecture 40**, ALL connected bipartite graphs):
   Every connected bipartite graph `G` on `n ≥ 2` vertices admits a spanning subgraph `M ≤ G`
   with `∀ v, M.degree v ≤ 2` and `M.edgeFinset.card = 2 * (n - f(G)) + 1`.

3. `acyclic_deg_le_two_pathCover`:
   Every acyclic subgraph `M ≤ G` with `∀ v, M.degree v ≤ 2` yields a valid `IsPathCover`
   of cardinality `n - M.edgeFinset.card`, hence `pathCoverNumber G ≤ n - M.edgeFinset.card`.

4. `conjecture40_bipartite_of_girth_gt_two_tau` (**Full Conjecture 40 for arbitrary `|X|`**):
   For EVERY connected bipartite graph `G` on `n ≥ 2` vertices whose girth exceeds `2 * τ(G)`
   (i.e. every cycle of `G` has length `> 2 * (n - f(G))`),
     `⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize`.
-/

open SimpleGraph Finset

namespace WOWII40GeneralX

section Basics

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma conjecture40_of_nat_bound (G : SimpleGraph α)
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
lemma card_le_largestInducedForestSize (G : SimpleGraph α) {F' : Finset α}
    (hacyc : (G.induce F').IsAcyclic) :
    F'.card ≤ G.largestInducedForestSize := by
  unfold largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  · exact ⟨F', hacyc, rfl⟩

lemma cycle_vertex_two_neighbors {β : Type*} {H : SimpleGraph β} {v : β}
    {p : H.Walk v v} (hp : p.IsCycle) :
    ∃ u w : β, u ≠ w ∧ H.Adj v u ∧ H.Adj v w := by
  cases p with
  | nil => have := hp.three_le_length; simp at this
  | cons h1 p1 =>
    rename_i u
    cases p1 with
    | nil => exact absurd h1 (H.loopless.irrefl v)
    | cons h2 p2 =>
      have hrev := hp.reverse
      generalize hq : (Walk.cons h1 (Walk.cons h2 p2)).reverse = q at hrev
      cases q with
      | nil => have := hrev.three_le_length; simp at this
      | cons hw q1 =>
        rename_i w
        refine ⟨u, w, ?_, h1, hw⟩
        intro huw; subst huw
        have hed : (Walk.cons h1 (Walk.cons h2 p2)).edges.Nodup := hp.edges_nodup
        have hrev_edges : (Walk.cons h1 (Walk.cons h2 p2)).edges.reverse =
            (Walk.cons hw q1).edges := by rw [← Walk.edges_reverse, hq]
        have htail_ne : (Walk.cons h2 p2).edges.reverse ≠ [] := by simp [Walk.edges_cons]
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

lemma cycle_mem_support_two_neighbors {β : Type*} [DecidableEq β] {H : SimpleGraph β} {v z : β}
    {p : H.Walk v v} (hp : p.IsCycle) (hz : z ∈ p.support) :
    ∃ u w : β, u ≠ w ∧ H.Adj z u ∧ H.Adj z w :=
  cycle_vertex_two_neighbors (hp.rotate hz)

private lemma isCycle_map_of_injective {β γ : Type*} {H : SimpleGraph β} {G : SimpleGraph γ}
    (f : H →g G) (hf : Function.Injective f) {v : β} {p : H.Walk v v} (hp : p.IsCycle) :
    (p.map f).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [Walk.edges_map]; exact hp.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    have hlen : (p.map f).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_map] at hlen; have := hp.three_le_length; omega
  · rw [Walk.support_map]
    cases hsup : p.support with
    | nil => simp
    | cons a l =>
      have hnd : l.Nodup := by simpa [hsup] using hp.support_nodup
      simpa using hnd.map hf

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
      intro hsub; exact hFull (Finset.Subset.antisymm (Finset.subset_univ F) hsub)
    obtain ⟨x, hx⟩ := hne
    have hxF : x ∉ F := (Finset.mem_sdiff.mp hx).2
    have hF'_acyc : (G.induce (insert x F : Finset α)).IsAcyclic := by
      intro v p hp
      have hlen : 3 ≤ p.length := hp.three_le_length
      have hcard : 2 ≤ p.support.tail.length := by
        have := p.length_support
        cases hsup : p.support with
        | nil => simp [hsup] at this
        | cons a l => simp only [hsup, List.length_cons, List.tail_cons] at this ⊢; omega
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
              intro h2; rw [htl] at hnodup
              have hne12 : z1 ≠ z2 := fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self)
              exact hne12 (Subtype.ext (h1.trans h2.symm))
            · exact ⟨z1, by simp, h1⟩
      obtain ⟨z, hz_tl, hzx⟩ := hz_ex
      have hz_sup : z ∈ p.support := List.mem_of_mem_tail hz_tl
      have hzF : z.1 ∈ F := (Finset.mem_insert.mp z.2).resolve_left hzx
      obtain ⟨u, w, huw, hzu, hzw⟩ := cycle_mem_support_two_neighbors hp hz_sup
      by_cases hux : u.1 = x
      · have hwx : w.1 ≠ x := fun hwx => huw (Subtype.ext (hux.trans hwx.symm))
        exact h_no_edge z.1 hzF w.1 ((Finset.mem_insert.mp w.2).resolve_left hwx) hzw
      · exact h_no_edge z.1 hzF u.1 ((Finset.mem_insert.mp u.2).resolve_left hux) hzu
    have hle := card_le_largestInducedForestSize G hF'_acyc
    rw [Finset.card_insert_of_notMem hxF, hF_max] at hle; omega

def SatisfiesStarCond (G : SimpleGraph α) [DecidableRel G.Adj] (X Y : Finset α) : Prop :=
  ∀ T ⊆ Y, (X.filter fun x => ((Y \ T).filter fun y => G.Adj x y).card ≤ 1).card ≤ T.card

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
    rw [Finset.disjoint_left]; intro v hvF hvS
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hvS).1).1).2
      (Finset.mem_sdiff.mp hvF).1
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
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        have hcard2 : ({u.1, w.1} : Finset α).card = 2 :=
          Finset.card_pair (fun h => huw (Subtype.ext h))
        exact hcard2 ▸ Finset.card_le_card hsub
      have hle1 : ((Y \ T).filter fun y => G.Adj z.1 y).card ≤ 1 := (Finset.mem_filter.mp hzS).2
      omega
    have hallF : ∀ z ∈ p.support, z.1 ∈ F := by
      intro z hz
      exact (Finset.mem_sdiff.mp ((Finset.mem_union.mp z.2).resolve_right (hnoS z hz))).1
    set pG : G.Walk v.1 v.1 := p.map (Embedding.induce (F' : Set α)).toHom
    have hpG_cyc : pG.IsCycle := isCycle_map_of_injective _ Subtype.val_injective hp
    have hpG_sub : ∀ z ∈ pG.support, z ∈ (F : Set α) := by
      intro z hz
      rw [show pG.support = p.support.map Subtype.val from Walk.support_map _ _, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz; exact hallF w hw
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

/- ### Theorem G1: Global Endpoint-Prescribed 2-Matching Theorem (Arbitrary `|X|`) -/

section TwoMatching

variable {α : Type*} [Fintype α] [DecidableEq α]

def degX (M : Finset (α × α)) (x : α) : ℕ := (M.filter fun e => e.1 = x).card
def degY (M : Finset (α × α)) (y : α) : ℕ := (M.filter fun e => e.2 = y).card
def capY (yStar y : α) : ℕ := if y = yStar then 1 else 2

/-- A valid simple `(≤ 2, ≤ capY)`-subgraph between `X` and `Y`. -/
def IsValidTwoMatching (G : SimpleGraph α) (X Y : Finset α) (yStar : α)
    (M : Finset (α × α)) : Prop :=
  (∀ e ∈ M, e.1 ∈ X ∧ e.2 ∈ Y ∧ G.Adj e.1 e.2) ∧
  (∀ x ∈ X, degX M x ≤ 2) ∧
  (∀ y ∈ Y, degY M y ≤ capY yStar y)

/-- Alternating path of length `k` from `x0` to `x` (going `X → Y` outside `M`, `Y → X` inside `M`). -/
inductive AltPath (G : SimpleGraph α) (X Y : Finset α) (M : Finset (α × α)) (x0 : α) :
    ℕ → α → Prop
  | zero : AltPath G X Y M x0 0 x0
  | succ {k : ℕ} {x y x' : α} :
      AltPath G X Y M x0 k x →
      y ∈ Y → G.Adj x y → (x, y) ∉ M →
      (x', y) ∈ M →
      AltPath G X Y M x0 (k + 1) x'

omit [Fintype α] in
/-- Augment a valid 2-matching `M` along an alternating path of length `k` from `x0` to `x`
plus a final non-`M` edge `(x, y)` to an unsaturated `y ∈ Y`. -/
lemma augment_along_altPath (G : SimpleGraph α) {X Y : Finset α} {yStar : α}
    (k : ℕ) :
    ∀ {M : Finset (α × α)} {x0 x y : α},
    IsValidTwoMatching G X Y yStar M →
    x0 ∈ X → degX M x0 < 2 →
    AltPath G X Y M x0 k x →
    y ∈ Y → G.Adj x y → (x, y) ∉ M → degY M y < capY yStar y →
    ∃ M' : Finset (α × α), IsValidTwoMatching G X Y yStar M' ∧ M'.card = M.card + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M x0 x y hM hx0 hdeg_x0 hpath hy hxy hnotM hdeg_y
    cases hpath with
    | zero =>
      refine ⟨insert (x0, y) M, ⟨?_, ?_, ?_⟩, Finset.card_insert_of_notMem hnotM⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact ⟨hx0, hy, hxy⟩
        · exact hM.1 e heM
      · intro z hz
        unfold degX
        rw [Finset.filter_insert]
        by_cases hzx : x0 = z
        · subst hzx
          rw [if_pos rfl, Finset.card_insert_of_notMem (fun hm => hnotM (Finset.mem_filter.mp hm).1)]
          exact hdeg_x0
        · rw [if_neg hzx]; exact hM.2.1 z hz
      · intro z hz
        unfold degY
        rw [Finset.filter_insert]
        by_cases hzy : y = z
        · subst hzy
          rw [if_pos rfl, Finset.card_insert_of_notMem (fun hm => hnotM (Finset.mem_filter.mp hm).1)]
          exact hdeg_y
        · rw [if_neg hzy]; exact hM.2.2 z hz
    | @succ k' x1 y1 _ hpath1 hy1 hx1y1 hnotM1 hinM1 =>
      by_cases hy1_eq_y : y1 = y
      · subst hy1_eq_y
        exact ih k' (Nat.lt_succ_self k') hM hx0 hdeg_x0 hpath1 hy hx1y1 hnotM1 hdeg_y
      · by_cases hx_eq_x0 : x = x0
        · subst hx_eq_x0
          exact ih 0 (Nat.zero_lt_succ k') hM hx0 hdeg_x0 AltPath.zero hy hxy hnotM hdeg_y
        · have hxX : x ∈ X := (hM.1 (x, y1) hinM1).1
          let M1 := insert (x, y) (M.erase (x, y1))
          have hxy_not_er : (x, y) ∉ M.erase (x, y1) :=
            fun hm => hnotM (Finset.mem_of_mem_erase hm)
          have hM1_card : M1.card = M.card := by
            rw [Finset.card_insert_of_notMem hxy_not_er, Finset.card_erase_of_mem hinM1]
            have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨(x, y1), hinM1⟩
            omega
          have hdegX_M1 : ∀ z, degX M1 z = degX M z := by
            intro z
            unfold degX
            have h1 : (M1.filter fun e => e.1 = z) =
                if x = z then insert (x, y) ((M.filter fun e => e.1 = z).erase (x, y1))
                else M.filter fun e => e.1 = z := by
              ext e
              simp only [M1, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              by_cases hxz : x = z
              · rw [if_pos hxz]
                simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter]
                constructor
                · rintro ⟨rfl | ⟨hne, heM⟩, hfz⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hne, heM, hfz⟩
                · rintro (rfl | ⟨hne, heM, hfz⟩)
                  · exact ⟨Or.inl rfl, hxz⟩
                  · exact ⟨Or.inr ⟨hne, heM⟩, hfz⟩
              · rw [if_neg hxz]
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨rfl | ⟨_, heM⟩, hfz⟩
                  · exact absurd hfz hxz
                  · exact ⟨heM, hfz⟩
                · rintro ⟨heM, hfz⟩
                  exact ⟨Or.inr ⟨fun h => hxz ((congrArg Prod.fst h).symm.trans hfz), heM⟩, hfz⟩
            rw [h1]
            split_ifs with hxz
            · subst hxz
              have hinF : (x, y1) ∈ M.filter fun e => e.1 = x := Finset.mem_filter.mpr ⟨hinM1, rfl⟩
              have hnotF : (x, y) ∉ (M.filter fun e => e.1 = x).erase (x, y1) :=
                fun hm => hnotM (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
              rw [Finset.card_insert_of_notMem hnotF, Finset.card_erase_of_mem hinF]
              have := Finset.card_pos.mpr ⟨(x, y1), hinF⟩; omega
            · rfl
          have hdegY_M1_y1 : degY M1 y1 = degY M y1 - 1 := by
            unfold degY
            have h1 : (M1.filter fun e => e.2 = y1) = (M.filter fun e => e.2 = y1).erase (x, y1) := by
              ext e; simp only [M1, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | ⟨hne, heM⟩, h2⟩
                · exact absurd h2.symm hy1_eq_y
                · exact ⟨hne, heM, h2⟩
              · rintro ⟨hne, heM, h2⟩
                exact ⟨Or.inr ⟨hne, heM⟩, h2⟩
            have hinF : (x, y1) ∈ M.filter fun e => e.2 = y1 := Finset.mem_filter.mpr ⟨hinM1, rfl⟩
            rw [h1, Finset.card_erase_of_mem hinF]
          have hM1_valid : IsValidTwoMatching G X Y yStar M1 := by
            refine ⟨?_, ?_, ?_⟩
            · intro e he
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact ⟨hxX, hy, hxy⟩
              · exact hM.1 e (Finset.mem_of_mem_erase he')
            · intro z hz; rw [hdegX_M1 z]; exact hM.2.1 z hz
            · intro z hz
              by_cases hzy1 : z = y1
              · rw [hzy1, hdegY_M1_y1]; have := hM.2.2 y1 hy1; omega
              · by_cases hzy : z = y
                · rw [hzy]
                  unfold degY
                  have h1 : (M1.filter fun e => e.2 = y) = insert (x, y) (M.filter fun e => e.2 = y) := by
                    ext e; simp only [M1, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                    constructor
                    · rintro ⟨rfl | ⟨_, heM⟩, h2⟩
                      · exact Or.inl rfl
                      · exact Or.inr ⟨heM, h2⟩
                    · rintro (rfl | ⟨heM, h2⟩)
                      · exact ⟨Or.inl rfl, rfl⟩
                      · exact ⟨Or.inr ⟨fun h => hy1_eq_y (by rw [← h2, h]), heM⟩, h2⟩
                  rw [h1, Finset.card_insert_of_notMem (fun hm => hnotM (Finset.mem_filter.mp hm).1)]
                  exact hdeg_y
                · unfold degY
                  have h1 : (M1.filter fun e => e.2 = z) = M.filter fun e => e.2 = z := by
                    ext e; simp only [M1, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                    constructor
                    · rintro ⟨rfl | ⟨_, heM⟩, h2⟩
                      · exact absurd h2.symm hzy
                      · exact ⟨heM, h2⟩
                    · rintro ⟨heM, h2⟩
                      exact ⟨Or.inr ⟨fun h => hzy1 (by rw [← h2, h]), heM⟩, h2⟩
                  rw [h1]; exact hM.2.2 z hz
          have hdegY_y1_lt : degY M1 y1 < capY yStar y1 := by
            rw [hdegY_M1_y1]
            have hpos : 1 ≤ degY M y1 := Finset.card_pos.mpr ⟨(x, y1), Finset.mem_filter.mpr ⟨hinM1, rfl⟩⟩
            have hle := hM.2.2 y1 hy1
            omega
          have htransfer : ∀ {j : ℕ} {z : α}, AltPath G X Y M x0 j z → j ≤ k' →
              (AltPath G X Y M1 x0 j z) ∨
              (∃ j' < k', ∃ z', AltPath G X Y M x0 j' z' ∧ G.Adj z' y ∧ (z', y) ∉ M) ∨
              (∃ j' < k', ∃ z', AltPath G X Y M x0 j' z' ∧ G.Adj z' y1 ∧ (z', y1) ∉ M) := by
            intro j z hp
            induction hp with
            | zero => intro _; exact Or.inl AltPath.zero
            | @succ j0 a b c hp0 hb hab hnotMa hinMc ih0 =>
              intro hj
              rcases ih0 (by omega) with h1 | h2 | h3
              · by_cases h_eq_xy : (a, b) = (x, y)
                · have hby : b = y := congrArg Prod.snd h_eq_xy
                  exact Or.inr (Or.inl ⟨j0, by omega, a, hp0, hby ▸ hab, hby ▸ hnotMa⟩)
                · by_cases h_eq_xy1 : (c, b) = (x, y1)
                  · have hby1 : b = y1 := congrArg Prod.snd h_eq_xy1
                    exact Or.inr (Or.inr ⟨j0, by omega, a, hp0, hby1 ▸ hab, hby1 ▸ hnotMa⟩)
                  · refine Or.inl (AltPath.succ h1 hb hab ?_ ?_)
                    · intro hm1
                      rcases Finset.mem_insert.mp hm1 with heq | her
                      · exact h_eq_xy heq
                      · exact hnotMa (Finset.mem_of_mem_erase her)
                    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h_eq_xy1, hinMc⟩)
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr h3)
          rcases htransfer hpath1 (le_refl k') with hpath1_M1 | ⟨j', hj', z', hp', hz'y, hnotM'⟩ | ⟨j', hj', z', hp', hz'y1, hnotM1'⟩
          · have hnotM1_new : (x1, y1) ∉ M1 := by
              intro hm1
              rcases Finset.mem_insert.mp hm1 with heq | her
              · exact hy1_eq_y (congrArg Prod.snd heq)
              · exact hnotM1 (Finset.mem_of_mem_erase her)
            obtain ⟨M', hM'_v, hM'_c⟩ := ih k' (Nat.lt_succ_self k') hM1_valid hx0
              (by rw [hdegX_M1]; exact hdeg_x0) hpath1_M1 hy1 hx1y1 hnotM1_new hdegY_y1_lt
            exact ⟨M', hM'_v, by rw [hM'_c, hM1_card]⟩
          · exact ih j' (by omega) hM hx0 hdeg_x0 hp' hy hz'y hnotM' hdeg_y
          · exact ih (j' + 1) (by omega) hM hx0 hdeg_x0
              (AltPath.succ hp' hy1 hz'y1 hnotM1' hinM1) hy hxy hnotM hdeg_y

/-- **Theorem G1 (`star_cond_endpoint_two_matching`)**:
For ANY finite bipartite cross-graph `(X, Y)` satisfying `(*)` and ANY `yStar ∈ Y` (arbitrary `|X|`),
there exists a simple `(2, ≤ 2)`-subgraph `M ⊆ X × Y` with `degX M x = 2` for all `x ∈ X`,
`degY M y ≤ 2` for all `y ∈ Y`, and `degY M yStar ≤ 1`. -/
theorem star_cond_endpoint_two_matching (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y : Finset α} (hstar : SatisfiesStarCond G X Y) {yStar : α} (_hyStar : yStar ∈ Y) :
    ∃ M : Finset (α × α), IsValidTwoMatching G X Y yStar M ∧ ∀ x ∈ X, degX M x = 2 := by
  classical
  let validSet := (X ×ˢ Y).powerset.filter (IsValidTwoMatching G X Y yStar)
  have hne : validSet.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp [degX],
           fun _ _ => by simp [degY, capY]⟩
  obtain ⟨M, hM_mem, hM_max⟩ := validSet.exists_max_image Finset.card hne
  have hM : IsValidTwoMatching G X Y yStar M := (Finset.mem_filter.mp hM_mem).2
  refine ⟨M, hM, ?_⟩
  by_contra hnot_full
  push Not at hnot_full
  obtain ⟨x0, hx0X, hne2⟩ := hnot_full
  have hdeg_x0 : degX M x0 < 2 := Nat.lt_of_le_of_ne (hM.2.1 x0 hx0X) hne2
  let RX := X.filter fun x => ∃ k, AltPath G X Y M x0 k x
  let RY := Y.filter fun y => ∃ x ∈ RX, G.Adj x y ∧ (x, y) ∉ M
  have hx0_RX : x0 ∈ RX := Finset.mem_filter.mpr ⟨hx0X, 0, AltPath.zero⟩
  have hRY_sat : ∀ y ∈ RY, degY M y = capY yStar y := by
    intro y hy
    have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
    obtain ⟨x, hxRX, hxy, hnotM⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hxRX).2
    by_contra hne_cap
    have hlt : degY M y < capY yStar y := Nat.lt_of_le_of_ne (hM.2.2 y hyY) hne_cap
    obtain ⟨M', hM', hcard'⟩ := augment_along_altPath G k hM hx0X hdeg_x0 hk hyY hxy hnotM hlt
    have hM'_mem : M' ∈ validSet := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun e he => Finset.mem_product.mpr ⟨(hM'.1 e he).1, (hM'.1 e he).2.1⟩, hM'⟩
    have := hM_max M' hM'_mem
    omega
  have hnonM_in_RY : ∀ x ∈ RX, ∀ y ∈ Y, G.Adj x y → (x, y) ∉ M → y ∈ RY :=
    fun x hx y hy hxy hnot => Finset.mem_filter.mpr ⟨hy, x, hx, hxy, hnot⟩
  have hM_in_RX : ∀ e ∈ M, e.2 ∈ RY → e.1 ∈ RX := by
    intro e heM heRY
    obtain ⟨x, hxRX, hxy, hnotM⟩ := (Finset.mem_filter.mp heRY).2
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hxRX).2
    exact Finset.mem_filter.mpr ⟨(hM.1 e heM).1, k + 1,
      AltPath.succ hk (Finset.mem_filter.mp heRY).1 hxy hnotM heM⟩
  let S1 := RX.filter fun x => ((Y \ RY).filter fun y => G.Adj x y).card ≤ 1
  have hM_in_S1 : ∀ e ∈ M, e.2 ∈ RY → e.1 ∈ S1 := by
    intro e heM heRY
    have hxRX := hM_in_RX e heM heRY
    rw [Finset.mem_filter]
    refine ⟨hxRX, ?_⟩
    by_contra hge2
    have hsub : ((Y \ RY).filter fun y => G.Adj e.1 y).image (fun y => (e.1, y)) ⊆
        (M.filter fun f => f.1 = e.1).erase e := by
      intro f hf
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
      have hyY : y ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
      have hyNot : y ∉ RY := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
      have hadj : G.Adj e.1 y := (Finset.mem_filter.mp hy).2
      have hinM : (e.1, y) ∈ M := by
        by_contra hno; exact hyNot (hnonM_in_RY e.1 hxRX y hyY hadj hno)
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun h => hyNot (by rw [show y = e.2 from congrArg Prod.snd h]; exact heRY), hinM, rfl⟩
    have hcard_img : (((Y \ RY).filter fun y => G.Adj e.1 y).image (fun y => (e.1, y))).card =
        ((Y \ RY).filter fun y => G.Adj e.1 y).card :=
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hle := Finset.card_le_card hsub
    have he_inF : e ∈ M.filter fun f => f.1 = e.1 := Finset.mem_filter.mpr ⟨heM, rfl⟩
    rw [hcard_img, Finset.card_erase_of_mem he_inF] at hle
    have := hM.2.1 e.1 (hM.1 e heM).1
    unfold degX at this
    omega
  have hx0_S1 : x0 ∈ S1 := by
    rw [Finset.mem_filter]
    refine ⟨hx0_RX, ?_⟩
    have hsub : ((Y \ RY).filter fun y => G.Adj x0 y).image (fun y => (x0, y)) ⊆
        M.filter fun f => f.1 = x0 := by
      intro f hf
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
      have hyY : y ∈ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
      have hyNot : y ∉ RY := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
      have hadj : G.Adj x0 y := (Finset.mem_filter.mp hy).2
      have hinM : (x0, y) ∈ M := by
        by_contra hno; exact hyNot (hnonM_in_RY x0 hx0_RX y hyY hadj hno)
      exact Finset.mem_filter.mpr ⟨hinM, rfl⟩
    have hcard_img : (((Y \ RY).filter fun y => G.Adj x0 y).image (fun y => (x0, y))).card =
        ((Y \ RY).filter fun y => G.Adj x0 y).card :=
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hle := Finset.card_le_card hsub
    rw [hcard_img] at hle
    unfold degX at hdeg_x0
    omega
  have hS1_le_RY : S1.card ≤ RY.card := by
    have hstar_RY := hstar RY (Finset.filter_subset _ _)
    have hsub : S1 ⊆ X.filter fun x => ((Y \ RY).filter fun y => G.Adj x y).card ≤ 1 := by
      intro x hx; rw [Finset.mem_filter] at hx ⊢
      exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
    exact (Finset.card_le_card hsub).trans hstar_RY
  let M_sub := M.filter fun e => e.2 ∈ RY
  have hMsub_eq_RY : M_sub.card = ∑ y ∈ RY, degY M y := by
    have hbi : M_sub = RY.biUnion (fun y => M.filter fun e => e.2 = y) := by
      ext e; simp only [M_sub, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨heM, heRY⟩ => ⟨e.2, heRY, heM, rfl⟩, fun ⟨y, hyRY, heM, hy⟩ => ⟨heM, hy ▸ hyRY⟩⟩
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro y1 _ y2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hS1_bi_card : (S1.biUnion fun x => M.filter fun e => e.1 = x).card = ∑ x ∈ S1, degX M x := by
    rw [Finset.card_biUnion]
    · rfl
    · intro x1 _ x2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hMsub_sub_S1 : M_sub ⊆ S1.biUnion (fun x => M.filter fun e => e.1 = x) := by
    intro e he; rw [Finset.mem_biUnion]
    exact ⟨e.1, hM_in_S1 e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2,
           Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, rfl⟩⟩
  have hMsub_le_S1 : M_sub.card ≤ ∑ x ∈ S1, degX M x :=
    hS1_bi_card ▸ Finset.card_le_card hMsub_sub_S1
  have hsum_S1_le : ∑ x ∈ S1, degX M x ≤ 2 * S1.card - 1 := by
    rw [← Finset.add_sum_erase _ _ hx0_S1]
    have hrest : ∑ x ∈ S1.erase x0, degX M x ≤ ∑ _x ∈ S1.erase x0, 2 :=
      Finset.sum_le_sum fun x hx => hM.2.1 x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).1
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx0_S1] at hrest
    have hpos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨x0, hx0_S1⟩
    omega
  by_cases hyStar_RY : yStar ∈ RY
  · have hsum_RY : ∑ y ∈ RY, degY M y = 2 * RY.card - 1 := by
      rw [Finset.sum_congr rfl hRY_sat, ← Finset.add_sum_erase _ _ hyStar_RY]
      have hrest : ∑ y ∈ RY.erase yStar, capY yStar y = ∑ _y ∈ RY.erase yStar, 2 :=
        Finset.sum_congr rfl fun y hy => by simp [capY, (Finset.mem_erase.mp hy).1]
      rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hyStar_RY]
      simp only [capY, ite_true]
      have hpos : 1 ≤ RY.card := Finset.card_pos.mpr ⟨yStar, hyStar_RY⟩
      omega
    have hS1_eq_RY : S1.card = RY.card := by omega
    have hMsub_eq_all : M_sub = S1.biUnion (fun x => M.filter fun e => e.1 = x) := by
      apply Finset.eq_of_subset_of_card_le hMsub_sub_S1
      rw [hS1_bi_card]; omega
    have hS1_nbrs_in_RY : ∀ x ∈ S1, ∀ y ∈ Y, G.Adj x y → y ∈ RY := by
      intro x hxS1 y hyY hxy
      by_cases hinM : (x, y) ∈ M
      · have hmem : (x, y) ∈ M_sub := by
          rw [hMsub_eq_all, Finset.mem_biUnion]
          exact ⟨x, hxS1, Finset.mem_filter.mpr ⟨hinM, rfl⟩⟩
        exact (Finset.mem_filter.mp hmem).2
      · exact hnonM_in_RY x (Finset.mem_filter.mp hxS1).1 y hyY hxy hinM
    have hT' := hstar (RY.erase yStar) ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
    have hsub_T' : S1 ⊆ X.filter fun x => ((Y \ RY.erase yStar).filter fun y => G.Adj x y).card ≤ 1 := by
      intro x hxS1; rw [Finset.mem_filter]
      refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hxS1).1).1, ?_⟩
      have hsub1 : (Y \ RY.erase yStar).filter (fun y => G.Adj x y) ⊆ {yStar} := by
        intro z hz; rw [Finset.mem_singleton]
        have hzY := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
        have hzNot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
        have hzRY := hS1_nbrs_in_RY x hxS1 z hzY (Finset.mem_filter.mp hz).2
        by_contra hne; exact hzNot (Finset.mem_erase.mpr ⟨hne, hzRY⟩)
      exact (Finset.card_le_card hsub1).trans (by simp)
    have hle := (Finset.card_le_card hsub_T').trans hT'
    rw [Finset.card_erase_of_mem hyStar_RY] at hle
    have hpos : 1 ≤ RY.card := Finset.card_pos.mpr ⟨yStar, hyStar_RY⟩
    omega
  · have hsum_RY : ∑ y ∈ RY, degY M y = 2 * RY.card := by
      rw [Finset.sum_congr rfl hRY_sat]
      have h2 : ∑ y ∈ RY, capY yStar y = ∑ _y ∈ RY, 2 :=
        Finset.sum_congr rfl fun y hy => by
          have hne : y ≠ yStar := fun h => hyStar_RY (h ▸ hy)
          simp [capY, hne]
      rw [h2, Finset.sum_const, smul_eq_mul]; omega
    have hpos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨x0, hx0_S1⟩
    omega

end TwoMatching

/- ### Theorem G2 & G3: Global 2-Matching Relaxation & Full Conjecture 40 for Large Girth (Arbitrary `|X|`) -/

section GlobalConjecture40

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Build a spanning SimpleGraph `M ≤ G` from two disjoint cross-matchings `M0 ⊆ X0 × Y1`,
`M1 ⊆ X1 × Y0`, and bridge edge `a ~ b` (`a ∈ Y0, b ∈ Y1`). -/
def combinedSubgraph (G : SimpleGraph α) (M0 M1 : Finset (α × α)) (a b : α) : SimpleGraph α where
  Adj u v := G.Adj u v ∧
    (((u, v) ∈ M0 ∨ (v, u) ∈ M0) ∨ ((u, v) ∈ M1 ∨ (v, u) ∈ M1) ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
  symm := ⟨fun u v ⟨hG, h⟩ => by
    refine ⟨hG.symm, ?_⟩
    rcases h with (h | h) | (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun v ⟨hG, _⟩ => G.loopless.irrefl v hG⟩

omit [Fintype α] [DecidableEq α] in
lemma combinedSubgraph_le (G : SimpleGraph α) (M0 M1 : Finset (α × α)) (a b : α) :
    combinedSubgraph G M0 M1 a b ≤ G := fun _ _ h => h.1

/-- Shared structural core for Theorems G2 and G3: constructs `M ≤ G` with `Δ(M) ≤ 2`,
`|E(M)| = 2τ(G) + 1`, unique bridge `s(a, b)` across `S0`, and bipartite `M \ {s(a, b)}` on `(Fᶜ, F)`. -/
lemma bipartite_two_matching_core (G : SimpleGraph α)
    (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α) (h_bip : G.IsBipartite) :
    ∃ (M : SimpleGraph α) (_ : DecidableRel M.Adj) (F S0 : Finset α) (a b : α),
      M ≤ G ∧
      F.card = G.largestInducedForestSize ∧
      (∀ v, M.degree v ≤ 2) ∧
      M.edgeFinset.card = 2 * (Fintype.card α - G.largestInducedForestSize) + 1 ∧
      (∀ u v, M.Adj u v → (s(u, v) = s(a, b) → ¬(u ∈ S0 ↔ v ∈ S0)) ∧
        (s(u, v) ≠ s(a, b) → (u ∈ S0 ↔ v ∈ S0))) ∧
      (∀ u v, M.Adj u v → s(u, v) ≠ s(a, b) →
        (u ∈ Finset.univ \ F ∧ v ∈ F) ∨ (u ∈ F ∧ v ∈ Finset.univ \ F)) := by
  classical
  obtain ⟨col⟩ := h_bip
  let c : α → Fin 2 := fun v => col v
  have hc : ∀ u v, G.Adj u v → c u ≠ c v := fun _ _ h => col.valid h
  obtain ⟨F, hF_acyc, hF_max⟩ := exists_max_induced_forest G
  set X0 := (Finset.univ \ F).filter fun v => c v = 0
  set X1 := (Finset.univ \ F).filter fun v => c v = 1
  set Y0 := F.filter fun v => c v = 0
  set Y1 := F.filter fun v => c v = 1
  have hY1_eq : Y1 = F.filter fun v => c v ≠ 0 := by
    ext v; simp only [Y1, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h2]⟩
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
      rcases fin2_cases (c v) with h0 | h1'
      · exact absurd h0 h2
      · exact h1'
  have hY0_eq : Y0 = F.filter fun v => c v ≠ 1 := by
    ext v; simp only [Y0, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h2]⟩
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
      rcases fin2_cases (c v) with h0 | h1'
      · exact h0
      · exact absurd h1' h2
  have hstar0 : SatisfiesStarCond G X0 Y1 := by
    rw [hY1_eq]; exact bipartite_fvs_star_condition G c hc hF_acyc hF_max 0
  have hstar1 : SatisfiesStarCond G X1 Y0 := by
    rw [hY0_eq]; exact bipartite_fvs_star_condition G c hc hF_acyc hF_max 1
  obtain ⟨u, huF, v, hvF, huv⟩ := max_induced_forest_has_edge G h_conn h_nontriv hF_acyc hF_max
  have hab_ex : ∃ a ∈ Y0, ∃ b ∈ Y1, G.Adj a b := by
    have hne := hc u v huv
    rcases fin2_cases (c u) with hcu | hcu <;> rcases fin2_cases (c v) with hcv | hcv
    · exact absurd (hcu.trans hcv.symm) hne
    · exact ⟨u, Finset.mem_filter.mpr ⟨huF, hcu⟩, v, Finset.mem_filter.mpr ⟨hvF, hcv⟩, huv⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨hvF, hcv⟩, u, Finset.mem_filter.mpr ⟨huF, hcu⟩, huv.symm⟩
    · exact absurd (hcu.trans hcv.symm) hne
  obtain ⟨a, haY0, b, hbY1, hab⟩ := hab_ex
  obtain ⟨M0, hM0_v, hM0_full⟩ := star_cond_endpoint_two_matching G hstar0 hbY1
  obtain ⟨M1, hM1_v, hM1_full⟩ := star_cond_endpoint_two_matching G hstar1 haY0
  let M := combinedSubgraph G M0 M1 a b
  set S0 := X0 ∪ Y1
  refine ⟨M, inferInstance, F, S0, a, b, combinedSubgraph_le G M0 M1 a b, hF_max, ?_, ?_, ?_, ?_⟩
  · -- Degree ≤ 2
    intro v
    by_cases hvF : v ∈ F
    · rcases fin2_cases (c v) with hcv | hcv
      · have hvY0 : v ∈ Y0 := Finset.mem_filter.mpr ⟨hvF, hcv⟩
        have hsub : M.neighborFinset v ⊆
            ((M1.filter fun e => e.2 = v).image Prod.fst) ∪ (if v = a then {b} else ∅) := by
          intro w hw; have hadj : M.Adj v w := (mem_neighborFinset M v w).mp hw
          rw [Finset.mem_union]
          rcases hadj.2 with (h | h) | (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (hM0_v.1 _ h).1 (by simp [X0, hvF])
          · exact absurd (hM0_v.1 _ h).2.1 (by simp [Y1, hcv])
          · exact absurd (hM1_v.1 _ h).1 (by simp [X1, hvF])
          · exact Or.inl (Finset.mem_image.mpr ⟨(w, v), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
          · exact Or.inr (by simp)
          · exact absurd (hcv.symm.trans (Finset.mem_filter.mp hbY1).2) (by decide)
        calc M.degree v = (M.neighborFinset v).card := rfl
          _ ≤ (((M1.filter fun e => e.2 = v).image Prod.fst) ∪ (if v = a then {b} else ∅)).card := Finset.card_le_card hsub
          _ ≤ ((M1.filter fun e => e.2 = v).image Prod.fst).card + (if v = a then ({b} : Finset α) else ∅).card := Finset.card_union_le _ _
          _ ≤ (M1.filter fun e => e.2 = v).card + (if v = a then 1 else 0) := by
            have := Finset.card_image_le (f := Prod.fst) (s := M1.filter fun e => e.2 = v)
            split_ifs <;> simp at * <;> omega
          _ ≤ 2 := by
            have hle := hM1_v.2.2 v hvY0; unfold degY capY at hle; split_ifs at hle ⊢ <;> omega
      · have hvY1 : v ∈ Y1 := Finset.mem_filter.mpr ⟨hvF, hcv⟩
        have hsub : M.neighborFinset v ⊆
            ((M0.filter fun e => e.2 = v).image Prod.fst) ∪ (if v = b then {a} else ∅) := by
          intro w hw; have hadj : M.Adj v w := (mem_neighborFinset M v w).mp hw
          rw [Finset.mem_union]
          rcases hadj.2 with (h | h) | (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (hM0_v.1 _ h).1 (by simp [X0, hvF])
          · exact Or.inl (Finset.mem_image.mpr ⟨(w, v), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
          · exact absurd (hM1_v.1 _ h).1 (by simp [X1, hvF])
          · exact absurd (hM1_v.1 _ h).2.1 (by simp [Y0, hcv])
          · exact absurd (hcv.symm.trans (Finset.mem_filter.mp haY0).2) (by decide)
          · exact Or.inr (by simp)
        calc M.degree v = (M.neighborFinset v).card := rfl
          _ ≤ (((M0.filter fun e => e.2 = v).image Prod.fst) ∪ (if v = b then {a} else ∅)).card := Finset.card_le_card hsub
          _ ≤ ((M0.filter fun e => e.2 = v).image Prod.fst).card + (if v = b then ({a} : Finset α) else ∅).card := Finset.card_union_le _ _
          _ ≤ (M0.filter fun e => e.2 = v).card + (if v = b then 1 else 0) := by
            have := Finset.card_image_le (f := Prod.fst) (s := M0.filter fun e => e.2 = v)
            split_ifs <;> simp at * <;> omega
          _ ≤ 2 := by
            have hle := hM0_v.2.2 v hvY1; unfold degY capY at hle; split_ifs at hle ⊢ <;> omega
    · rcases fin2_cases (c v) with hcv | hcv
      · have hvX0 : v ∈ X0 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvF⟩, hcv⟩
        have hsub : M.neighborFinset v ⊆ (M0.filter fun e => e.1 = v).image Prod.snd := by
          intro w hw; have hadj : M.Adj v w := (mem_neighborFinset M v w).mp hw
          rcases hadj.2 with (h | h) | (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_image.mpr ⟨(v, w), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
          · exact absurd (Finset.mem_filter.mp (hM0_v.1 _ h).2.1).1 hvF
          · exact absurd ((Finset.mem_filter.mp (hM1_v.1 _ h).1).2.symm.trans hcv) (by decide)
          · exact absurd (Finset.mem_filter.mp (hM1_v.1 _ h).2.1).1 hvF
          · exact absurd (Finset.mem_filter.mp haY0).1 hvF
          · exact absurd (Finset.mem_filter.mp hbY1).1 hvF
        calc M.degree v = (M.neighborFinset v).card := rfl
          _ ≤ ((M0.filter fun e => e.1 = v).image Prod.snd).card := Finset.card_le_card hsub
          _ ≤ (M0.filter fun e => e.1 = v).card := Finset.card_image_le
          _ = 2 := hM0_full v hvX0
      · have hvX1 : v ∈ X1 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvF⟩, hcv⟩
        have hsub : M.neighborFinset v ⊆ (M1.filter fun e => e.1 = v).image Prod.snd := by
          intro w hw; have hadj : M.Adj v w := (mem_neighborFinset M v w).mp hw
          rcases hadj.2 with (h | h) | (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd ((Finset.mem_filter.mp (hM0_v.1 _ h).1).2.symm.trans hcv) (by decide)
          · exact absurd (Finset.mem_filter.mp (hM0_v.1 _ h).2.1).1 hvF
          · exact Finset.mem_image.mpr ⟨(v, w), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
          · exact absurd (Finset.mem_filter.mp (hM1_v.1 _ h).2.1).1 hvF
          · exact absurd (Finset.mem_filter.mp haY0).1 hvF
          · exact absurd (Finset.mem_filter.mp hbY1).1 hvF
        calc M.degree v = (M.neighborFinset v).card := rfl
          _ ≤ ((M1.filter fun e => e.1 = v).image Prod.snd).card := Finset.card_le_card hsub
          _ ≤ (M1.filter fun e => e.1 = v).card := Finset.card_image_le
          _ = 2 := hM1_full v hvX1
  · -- Edge count `M.edgeFinset.card = 2 * (n - f) + 1`
    let toEdge : α × α → Sym2 α := fun e => s(e.1, e.2)
    let E0 := M0.image toEdge
    let E1 := M1.image toEdge
    have hE_eq : M.edgeFinset = insert s(a, b) (E0 ∪ E1) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet]
        simp only [M, combinedSubgraph, Finset.mem_insert,
          Finset.mem_union, E0, E1, Finset.mem_image, toEdge, Sym2.eq_iff, Prod.exists]
        constructor
        · rintro ⟨_, (h | h) | (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inr (Or.inl ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩)
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨x, y, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨x, y, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
          · exact ⟨hab, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · exact ⟨hab.symm, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
          · exact ⟨(hM0_v.1 _ h).2.2, Or.inl (Or.inl h)⟩
          · exact ⟨(hM0_v.1 _ h).2.2.symm, Or.inl (Or.inr h)⟩
          · exact ⟨(hM1_v.1 _ h).2.2, Or.inr (Or.inl (Or.inl h))⟩
          · exact ⟨(hM1_v.1 _ h).2.2.symm, Or.inr (Or.inl (Or.inr h))⟩
    have hE0_card : E0.card = M0.card := by
      apply Finset.card_image_of_injOn
      intro e1 h1 e2 h2 heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h11, h22⟩ | ⟨h12, _⟩
      · exact Prod.ext h11 h22
      · exfalso
        have hc1 : c e1.1 = 0 := (Finset.mem_filter.mp (hM0_v.1 e1 h1).1).2
        have hc2 : c e2.2 = 1 := (Finset.mem_filter.mp (hM0_v.1 e2 h2).2.1).2
        exact absurd (hc1.symm.trans (h12 ▸ hc2)) (by decide)
    have hE1_card : E1.card = M1.card := by
      apply Finset.card_image_of_injOn
      intro e1 h1 e2 h2 heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h11, h22⟩ | ⟨h12, _⟩
      · exact Prod.ext h11 h22
      · exfalso
        have hc1 : c e1.1 = 1 := (Finset.mem_filter.mp (hM1_v.1 e1 h1).1).2
        have hc2 : c e2.2 = 0 := (Finset.mem_filter.mp (hM1_v.1 e2 h2).2.1).2
        exact absurd (hc1.symm.trans (h12 ▸ hc2)) (by decide)
    have hE01_disj : Disjoint E0 E1 := by
      rw [Finset.disjoint_left]; intro e h0 h1
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨e1, he1, heq⟩ := Finset.mem_image.mp h1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h11, _⟩ | ⟨h12, _⟩
      · have c0 : c e0.1 = 0 := (Finset.mem_filter.mp (hM0_v.1 e0 he0).1).2
        have c1 : c e1.1 = 1 := (Finset.mem_filter.mp (hM1_v.1 e1 he1).1).2
        exact absurd (c1.symm.trans (h11 ▸ c0)) (by decide)
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM1_v.1 e1 he1).1).1).2
          (h12 ▸ (Finset.mem_filter.mp (hM0_v.1 e0 he0).2.1).1)
    have hab_not : s(a, b) ∉ E0 ∪ E1 := by
      intro hm; rcases Finset.mem_union.mp hm with h0 | h1
      · obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp h0; rw [Sym2.eq_iff] at heq
        have hnotF := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM0_v.1 e0 he0).1).1).2
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hnotF (h1 ▸ (Finset.mem_filter.mp haY0).1)
        · exact hnotF (h1 ▸ (Finset.mem_filter.mp hbY1).1)
      · obtain ⟨e1, he1, heq⟩ := Finset.mem_image.mp h1; rw [Sym2.eq_iff] at heq
        have hnotF := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM1_v.1 e1 he1).1).1).2
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hnotF (h1 ▸ (Finset.mem_filter.mp haY0).1)
        · exact hnotF (h1 ▸ (Finset.mem_filter.mp hbY1).1)
    have hM0_tot : M0.card = 2 * X0.card := by
      have hbi : M0 = X0.biUnion (fun x => M0.filter fun e => e.1 = x) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun he => ⟨e.1, (hM0_v.1 e he).1, he, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      · change ∑ x ∈ X0, degX M0 x = 2 * X0.card
        rw [Finset.sum_congr rfl fun x hx => hM0_full x hx, Finset.sum_const, smul_eq_mul]; omega
      · intro x1 _ x2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hM1_tot : M1.card = 2 * X1.card := by
      have hbi : M1 = X1.biUnion (fun x => M1.filter fun e => e.1 = x) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun he => ⟨e.1, (hM1_v.1 e he).1, he, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      · change ∑ x ∈ X1, degX M1 x = 2 * X1.card
        rw [Finset.sum_congr rfl fun x hx => hM1_full x hx, Finset.sum_const, smul_eq_mul]; omega
      · intro x1 _ x2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hX_split : X0.card + X1.card = (Finset.univ \ F).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext z; simp only [X0, X1, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (fin2_cases (c z)).elim (fun h0 => Or.inl ⟨h, h0⟩) (fun h1 => Or.inr ⟨h, h1⟩)⟩
      · rw [Finset.disjoint_left]; intro z h0 h1
        exact absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide)
    have hFc : (Finset.univ \ F).card = Fintype.card α - F.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ]
    rw [hE_eq, Finset.card_insert_of_notMem hab_not, Finset.card_union_of_disjoint hE01_disj,
        hE0_card, hE1_card, hM0_tot, hM1_tot, ← hF_max]; omega
  · -- Unique bridge crossing `S0` vs `S0ᶜ`
    intro x y hxy
    have haNotS0 : a ∉ S0 := fun hm => by
      rcases Finset.mem_union.mp hm with hX0 | hY1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX0).1).2 (Finset.mem_filter.mp haY0).1
      · exact absurd ((Finset.mem_filter.mp hY1).2.symm.trans (Finset.mem_filter.mp haY0).2) (by decide)
    have hbS0 : b ∈ S0 := Finset.mem_union_right _ hbY1
    constructor
    · intro heq
      rw [Sym2.eq, Sym2.rel_iff'] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro hiff
      · exact haNotS0 (hiff.mpr hbS0)
      · exact haNotS0 (hiff.mp hbS0)
    · intro hne
      rcases hxy.2 with (h | h) | (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true (Finset.mem_union_left _ (hM0_v.1 _ h).1) (Finset.mem_union_right _ (hM0_v.1 _ h).2.1)
      · exact iff_of_true (Finset.mem_union_right _ (hM0_v.1 _ h).2.1) (Finset.mem_union_left _ (hM0_v.1 _ h).1)
      · have hx0 : x ∉ S0 := fun hm => by
          rcases Finset.mem_union.mp hm with hX0 | hY1
          · exact absurd ((Finset.mem_filter.mp hX0).2.symm.trans (Finset.mem_filter.mp (hM1_v.1 _ h).1).2) (by decide)
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM1_v.1 _ h).1).1).2 (Finset.mem_filter.mp hY1).1
        have hy0 : y ∉ S0 := fun hm => by
          rcases Finset.mem_union.mp hm with hX0 | hY1
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX0).1).2 (Finset.mem_filter.mp (hM1_v.1 _ h).2.1).1
          · exact absurd ((Finset.mem_filter.mp hY1).2.symm.trans (Finset.mem_filter.mp (hM1_v.1 _ h).2.1).2) (by decide)
        exact iff_of_false hx0 hy0
      · have hx0 : x ∉ S0 := fun hm => by
          rcases Finset.mem_union.mp hm with hX0 | hY1
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX0).1).2 (Finset.mem_filter.mp (hM1_v.1 _ h).2.1).1
          · exact absurd ((Finset.mem_filter.mp hY1).2.symm.trans (Finset.mem_filter.mp (hM1_v.1 _ h).2.1).2) (by decide)
        have hy0 : y ∉ S0 := fun hm => by
          rcases Finset.mem_union.mp hm with hX0 | hY1
          · exact absurd ((Finset.mem_filter.mp hX0).2.symm.trans (Finset.mem_filter.mp (hM1_v.1 _ h).1).2) (by decide)
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM1_v.1 _ h).1).1).2 (Finset.mem_filter.mp hY1).1
        exact iff_of_false hx0 hy0
      · exact absurd rfl hne
      · exact absurd Sym2.eq_swap hne
  · -- Non-bridge edges go between `univ \ F` and `F`
    intro x y hxy hne
    rcases hxy.2 with (h | h) | (h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨(Finset.mem_filter.mp (hM0_v.1 _ h).1).1, (Finset.mem_filter.mp (hM0_v.1 _ h).2.1).1⟩
    · exact Or.inr ⟨(Finset.mem_filter.mp (hM0_v.1 _ h).2.1).1, (Finset.mem_filter.mp (hM0_v.1 _ h).1).1⟩
    · exact Or.inl ⟨(Finset.mem_filter.mp (hM1_v.1 _ h).1).1, (Finset.mem_filter.mp (hM1_v.1 _ h).2.1).1⟩
    · exact Or.inr ⟨(Finset.mem_filter.mp (hM1_v.1 _ h).2.1).1, (Finset.mem_filter.mp (hM1_v.1 _ h).1).1⟩
    · exact absurd rfl hne
    · exact absurd Sym2.eq_swap hne

/-- **Theorem G2 (`bipartite_two_matching_conjecture40`)**:
For EVERY connected bipartite graph `G` on `n ≥ 2` vertices (arbitrary `n`, arbitrary `τ(G)`),
there exists a spanning subgraph `M ≤ G` with `∀ v, M.degree v ≤ 2` and
`M.edgeFinset.card = 2 * (Fintype.card α - G.largestInducedForestSize) + 1`. -/
theorem bipartite_two_matching_conjecture40 (G : SimpleGraph α)
    (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α) (h_bip : G.IsBipartite) :
    ∃ (M : SimpleGraph α) (_ : DecidableRel M.Adj),
      M ≤ G ∧ (∀ v, M.degree v ≤ 2) ∧
      M.edgeFinset.card = 2 * (Fintype.card α - G.largestInducedForestSize) + 1 := by
  obtain ⟨M, hdec, _, _, _, _, hle, _, hdeg, hed, _, _⟩ :=
    bipartite_two_matching_core G h_conn h_nontriv h_bip
  exact ⟨M, hdec, hle, hdeg, hed⟩

/-- Any nonempty acyclic graph has a leaf (a vertex of degree 1). -/
lemma acyclic_exists_leaf (M : SimpleGraph α) [DecidableRel M.Adj]
    (hacyc : M.IsAcyclic) (hne : M.edgeFinset.Nonempty) :
    ∃ v u : α, M.Adj v u ∧ M.neighborFinset v = {u} := by
  classical
  let S : Set ℕ := { len | ∃ (a b : α) (p : M.Walk a b), p.IsPath ∧ p.length = len }
  have hS_ne : S.Nonempty := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ a b =>
      have hab : M.Adj a b := mem_edgeFinset.mp he
      exact ⟨1, a, b, Walk.cons hab Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [M.ne_of_adj hab]), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card α, ?_⟩
    rintro len ⟨a, b, p, hp, rfl⟩
    have hlen : p.length + 1 = p.support.length := p.length_support.symm
    have hcard : p.support.length ≤ Fintype.card α := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup]
      exact p.support.toFinset.card_le_univ
    omega
  obtain ⟨a, b, p, hp, hplen⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hpos : 1 ≤ p.length := by
    rw [hplen]
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : M.Adj x y := mem_edgeFinset.mp he
      exact le_csSup hS_bdd ⟨x, y, Walk.cons hxy Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [M.ne_of_adj hxy]), rfl⟩
  cases p with
  | nil => simp at hpos
  | cons h1 p1 =>
    rename_i u
    refine ⟨a, u, h1, ?_⟩
    ext w
    rw [mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro haw
      by_contra hwu
      by_cases hw_sup : w ∈ p1.support
      · let q := p1.takeUntil w hw_sup
        have hq_path : q.IsPath := hp.of_cons.takeUntil hw_sup
        have hp1_a : a ∉ p1.support := (List.nodup_cons.mp hp.support_nodup).1
        have hq_sub : ∀ z ∈ q.support, z ∈ p1.support := fun z hz => Walk.support_takeUntil_subset_support p1 hw_sup hz
        have h1q_path : (Walk.cons h1 q).IsPath :=
          Walk.IsPath.cons hq_path (fun ha => hp1_a (hq_sub a ha))
        have hcyc : (Walk.cons haw.symm (Walk.cons h1 q)).IsCycle := by
          rw [Walk.isCycle_def]
          refine ⟨⟨?_⟩, by simp, ?_⟩
          · rw [Walk.edges_cons, List.nodup_cons]
            refine ⟨?_, h1q_path.edges_nodup⟩
            intro hmem
            rw [Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hq_mem
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hwa, _⟩ | ⟨hwu', _⟩
              · exact M.ne_of_adj haw hwa.symm
              · exact hwu hwu'
            · exact hp1_a (hq_sub a (Walk.snd_mem_support_of_mem_edges q hq_mem))
          · simp only [Walk.support_cons, List.tail_cons]
            exact h1q_path.support_nodup
        exact hacyc _ hcyc
      · have hw_not_p : w ∉ (Walk.cons h1 p1).support := by
          simp [hw_sup, M.ne_of_adj haw.symm]
        have hlong : (Walk.cons haw.symm (Walk.cons h1 p1)).IsPath :=
          Walk.IsPath.cons hp hw_not_p
        have hle := le_csSup hS_bdd ⟨w, b, Walk.cons haw.symm (Walk.cons h1 p1), hlong, rfl⟩
        simp only [Walk.length_cons] at hle hplen
        omega
    · rintro rfl; exact h1

/-- **Key Bridge Lemma (`acyclic_deg_le_two_pathCover`)**:
Any acyclic subgraph `M` with `∀ v, M.degree v ≤ 2` yields a path cover of `M` of size
`Fintype.card α - M.edgeFinset.card`. -/
theorem acyclic_deg_le_two_pathCover
    (k : ℕ) :
    ∀ (M : SimpleGraph α) [DecidableRel M.Adj],
      M.edgeFinset.card = k → M.IsAcyclic → (∀ v, M.degree v ≤ 2) →
      ∃ P : Finset (Finset α),
        IsPathCover M P ∧ P.card = Fintype.card α - k ∧
        (∀ v, M.degree v ≤ 1 → ∃ s ∈ P, ∃ (u : α) (p : M.Walk u v), p.IsPath ∧ s = p.support.toFinset) := by
  induction k with
  | zero =>
    intro M _ hk _ _
    let P := (Finset.univ : Finset α).image fun v => ({v} : Finset α)
    refine ⟨P, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.disjoint_singleton.mpr (fun h => hab (by rw [h]))
    · intro z _; rw [Finset.mem_biUnion]
      exact ⟨{z}, Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩, Finset.mem_singleton_self z⟩
    · intro s hs; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
          Finset.card_univ]; omega
    · intro v _; exact ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  | succ k ih =>
    intro M _ hk hacyc hdeg
    classical
    obtain ⟨v0, u0, hv0u0, hv0_nbrs⟩ := acyclic_exists_leaf M hacyc (Finset.card_pos.mp (by omega))
    let M' := M.deleteEdges {s(v0, u0)}
    have hle : M' ≤ M := SimpleGraph.deleteEdges_le _
    have hM'_acyc : M'.IsAcyclic := fun v p hp =>
      hacyc (p.map (Hom.ofLE hle)) (isCycle_map_of_injective (Hom.ofLE hle) Function.injective_id hp)
    have hM'_deg : ∀ v, M'.degree v ≤ 2 := fun v =>
      (Finset.card_le_card (fun w hw => (mem_neighborFinset M v w).mpr (hle ((mem_neighborFinset M' v w).mp hw)))).trans (hdeg v)
    have hM'_edges : M'.edgeFinset = M.edgeFinset.erase s(v0, u0) := by
      ext e; simp [M', Finset.mem_erase, and_comm]
    have hM'_card : M'.edgeFinset.card = k := by
      rw [hM'_edges, Finset.card_erase_of_mem (mem_edgeFinset.mpr hv0u0), hk]; rfl
    obtain ⟨P', ⟨hd', hcov', hp'⟩, hP'_card, hend'⟩ := ih M' hM'_card hM'_acyc hM'_deg
    have hv0_deg0 : M'.degree v0 = 0 := by
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hM'w := (SimpleGraph.deleteEdges_adj.mp ((mem_neighborFinset M' v0 w).mp hw))
      have hMw : w ∈ M.neighborFinset v0 := (mem_neighborFinset M v0 w).mpr hM'w.1
      rw [hv0_nbrs, Finset.mem_singleton] at hMw; subst hMw
      exact hM'w.2 (Set.mem_singleton _)
    have hu0_deg1 : M'.degree u0 ≤ 1 := by
      have hsub : M'.neighborFinset u0 ⊆ (M.neighborFinset u0).erase v0 := by
        intro w hw
        have hM'w := SimpleGraph.deleteEdges_adj.mp ((mem_neighborFinset M' u0 w).mp hw)
        rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨fun h => hM'w.2 (by rw [h, Sym2.eq_swap]; exact Set.mem_singleton _), hM'w.1⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset M u0 v0).mpr hv0u0.symm)] at h1
      have := hdeg u0; unfold SimpleGraph.degree at *; omega
    obtain ⟨sv, hsvP', u_v, pv, hpv, rfl⟩ := hend' v0 (by omega)
    have hsv_eq : pv.support.toFinset = {v0} := by
      cases hrev : pv.reverse with
      | nil =>
        have hnil : pv = Walk.nil := by simpa using congrArg Walk.reverse hrev
        subst hnil; simp
      | cons hlast _ =>
        have : 0 < M'.degree v0 := Finset.card_pos.mpr ⟨_, (mem_neighborFinset M' v0 _).mpr hlast⟩
        omega
    have hv0_in_P' : ({v0} : Finset α) ∈ P' := hsv_eq ▸ hsvP'
    obtain ⟨s0, hs0P', u1, p0, hp0, hs0_eq⟩ := hend' u0 hu0_deg1
    have hs0_ne : s0 ≠ {v0} := fun heq => by
      have hu0_in : u0 ∈ s0 := hs0_eq ▸ List.mem_toFinset.mpr (Walk.end_mem_support p0)
      rw [heq, Finset.mem_singleton] at hu0_in
      exact M.ne_of_adj hv0u0 hu0_in.symm
    have hv0_not_s0 : v0 ∉ s0 := fun hm =>
      Finset.disjoint_left.mp (hd' s0 hs0P' {v0} hv0_in_P' hs0_ne) hm (Finset.mem_singleton_self v0)
    let p0M : M.Walk u1 u0 := p0.map (Hom.ofLE hle)
    have hp0M : p0M.IsPath := by
      rw [Walk.isPath_def, Walk.support_map]; simpa using hp0.support_nodup
    let pNew : M.Walk u1 v0 := p0M.append (Walk.cons hv0u0.symm Walk.nil)
    have hpNew : pNew.IsPath := by
      rw [Walk.isPath_def]
      have hsup : pNew.support = p0M.support ++ [v0] := by simp [pNew, Walk.support_append]
      rw [hsup, List.nodup_append]
      refine ⟨hp0M.support_nodup, List.nodup_singleton v0, ?_⟩
      intro z hz b hb hzb; subst hzb
      simp only [List.mem_singleton] at hb; subst hb
      have : z ∈ s0 := by
        rw [hs0_eq, List.mem_toFinset]
        simpa [p0M, Walk.support_map] using hz
      exact hv0_not_s0 this
    have hpNew_sup : pNew.support.toFinset = insert v0 s0 := by
      ext z; simp [pNew, p0M, hs0_eq, Walk.support_append, Walk.support_map]
    let sNew := insert v0 s0
    let P_rem := (P'.erase s0).erase {v0}
    let P := insert sNew P_rem
    have hsNew_not : sNew ∉ P_rem := fun hm => by
      have hP'm : sNew ∈ P' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
      have hne : sNew ≠ {v0} := Finset.ne_of_mem_erase hm
      exact Finset.disjoint_left.mp (hd' sNew hP'm {v0} hv0_in_P' hne) (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _)
    have hP_card : P.card = Fintype.card α - (k + 1) := by
      rw [Finset.card_insert_of_notMem hsNew_not,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs0_ne.symm, hv0_in_P'⟩),
          Finset.card_erase_of_mem hs0P', hP'_card]
      have h2le : 2 ≤ P'.card := by
        have hsub : ({s0, {v0}} : Finset (Finset α)) ⊆ P' := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        exact (Finset.card_pair hs0_ne) ▸ Finset.card_le_card hsub
      omega
    refine ⟨P, ⟨?_, ?_, ?_⟩, hP_card, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · have hbP' : b ∈ P' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb')
        have hb_ne_v0 : b ≠ {v0} := Finset.ne_of_mem_erase hb'
        have hb_ne_s0 : b ≠ s0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb')
        exact Finset.disjoint_insert_left.mpr
          ⟨fun hv0b => Finset.disjoint_left.mp (hd' {v0} hv0_in_P' b hbP' hb_ne_v0.symm) (Finset.mem_singleton_self _) hv0b,
           hd' s0 hs0P' b hbP' hb_ne_s0.symm⟩
      · have haP' : a ∈ P' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha')
        have ha_ne_v0 : a ≠ {v0} := Finset.ne_of_mem_erase ha'
        have ha_ne_s0 : a ≠ s0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha')
        exact Finset.disjoint_insert_right.mpr
          ⟨fun hv0a => Finset.disjoint_left.mp (hd' {v0} hv0_in_P' a haP' ha_ne_v0.symm) (Finset.mem_singleton_self _) hv0a,
           hd' a haP' s0 hs0P' ha_ne_s0⟩
      · exact hd' a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha'))
          b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb')) hab
    · intro z _
      obtain ⟨t, htP', hzt⟩ := Finset.mem_biUnion.mp (hcov' (Finset.mem_univ z))
      simp only [id_eq] at hzt
      rw [Finset.mem_biUnion]
      by_cases ht1 : t = s0
      · exact ⟨sNew, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (ht1 ▸ hzt)⟩
      · by_cases ht2 : t = {v0}
        · rw [ht2, Finset.mem_singleton] at hzt
          exact ⟨sNew, Finset.mem_insert_self _ _, hzt ▸ Finset.mem_insert_self _ _⟩
        · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ht2, Finset.mem_erase.mpr ⟨ht1, htP'⟩⟩), hzt⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ⟨u1, v0, pNew, hpNew, hpNew_sup.symm⟩
      · obtain ⟨a, b, q, hq, rfl⟩ := hp' t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht'))
        exact ⟨a, b, q.map (Hom.ofLE hle),
          by rw [Walk.isPath_def, Walk.support_map]; simpa using hq.support_nodup,
          by simp [Walk.support_map]⟩
    · intro v hvdeg
      by_cases hv_v0 : v = v0
      · subst hv_v0; exact ⟨sNew, Finset.mem_insert_self _ _, u1, pNew, hpNew, hpNew_sup.symm⟩
      · have hv_M'deg : M'.degree v ≤ 1 :=
          (Finset.card_le_card (fun w hw => (mem_neighborFinset M v w).mpr (hle ((mem_neighborFinset M' v w).mp hw)))).trans hvdeg
        obtain ⟨sv', hsv'P', uv', pv', hpv', hsv'_eq⟩ := hend' v hv_M'deg
        by_cases hsv'_s0 : sv' = s0
        · have hv_u1 : v = u1 := by
            by_contra hne_u1
            have hv_in_p0 : v ∈ p0.support := by
              rw [← List.mem_toFinset, ← hs0_eq, ← hsv'_s0, hsv'_eq, List.mem_toFinset]
              exact Walk.end_mem_support pv'
            by_cases hv_u0 : v = u0
            · have hu0_deg0 : M'.degree u0 = 0 := by
                have hsub : M'.neighborFinset u0 ⊆ (M.neighborFinset u0).erase v0 := by
                  intro w hw
                  have hM'w := SimpleGraph.deleteEdges_adj.mp ((mem_neighborFinset M' u0 w).mp hw)
                  rw [Finset.mem_erase, mem_neighborFinset]
                  exact ⟨fun h => hM'w.2 (by rw [h, Sym2.eq_swap]; exact Set.mem_singleton _), hM'w.1⟩
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem ((mem_neighborFinset M u0 v0).mpr hv0u0.symm)] at h1
                have hu0_degM : M.degree u0 ≤ 1 := hv_u0 ▸ hvdeg
                unfold SimpleGraph.degree at *; omega
              cases hrev : p0.reverse with
              | nil =>
                have hnil : p0 = Walk.nil := by simpa using congrArg Walk.reverse hrev
                cases hnil; exact hne_u1 hv_u0
              | cons hlast _ =>
                have : 0 < M'.degree u0 := Finset.card_pos.mpr ⟨_, (mem_neighborFinset M' u0 _).mpr hlast⟩
                omega
            · let q1 := p0.takeUntil v hv_in_p0
              let q2 := p0.dropUntil v hv_in_p0
              cases hq1r : q1.reverse with
              | nil =>
                cases hq1r' : q1 with
                | nil => exact hne_u1 rfl
                | cons _ _ => simp [hq1r'] at hq1r
              | @cons _ w1 _ hprev _ =>
                cases hq2c : q2 with
                | nil => exact hv_u0 rfl
                | @cons _ w2 _ hnext _ =>
                  have hw12 : w1 ≠ w2 := by
                    intro heq; subst heq
                    have hcat : p0 = q1.append q2 := (Walk.take_spec p0 hv_in_p0).symm
                    have hsup_eq : p0.support = q1.support ++ q2.support.tail := by
                      rw [hcat, Walk.support_append]
                    have hnd := hp0.support_nodup
                    rw [hsup_eq, List.nodup_append] at hnd
                    have hw1_q1 : w1 ∈ q1.support := by
                      have : w1 ∈ q1.reverse.support := by rw [hq1r]; simp
                      rwa [Walk.support_reverse, List.mem_reverse] at this
                    have hw1_q2 : w1 ∈ q2.support.tail := by rw [hq2c]; simp
                    exact hnd.2.2 w1 hw1_q1 w1 hw1_q2 rfl
                  have hsub : ({w1, w2} : Finset α) ⊆ M'.neighborFinset v := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
                  have h2 := Finset.card_le_card hsub
                  rw [Finset.card_pair hw12] at h2
                  unfold SimpleGraph.degree at hv_M'deg; omega
          subst hv_u1
          exact ⟨sNew, Finset.mem_insert_self _ _, v0, pNew.reverse, hpNew.reverse,
            by rw [Walk.support_reverse, List.toFinset_reverse, hpNew_sup]⟩
        · have hsv'_ne_v0 : sv' ≠ {v0} := fun heq => by
            have hv_in : v ∈ sv' := hsv'_eq ▸ List.mem_toFinset.mpr (Walk.end_mem_support pv')
            rw [heq, Finset.mem_singleton] at hv_in; exact hv_v0 hv_in
          refine ⟨sv', Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hsv'_ne_v0, Finset.mem_erase.mpr ⟨hsv'_s0, hsv'P'⟩⟩),
            uv', pv'.map (Hom.ofLE hle),
            by rw [Walk.isPath_def, Walk.support_map]; simpa using hpv'.support_nodup,
            by rw [hsv'_eq]; simp [Walk.support_map]⟩

omit [Fintype α] in
/-- Any cycle in a bipartite graph between `X` and `Y` has length `≤ 2 * X.card`. -/
lemma bipartite_cycle_length_le_two_card (M : SimpleGraph α) {X Y : Finset α}
    (hdisj : Disjoint X Y) (hbip : ∀ u v, M.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    {v : α} {p : M.Walk v v} (hp : p.IsCycle) :
    p.length ≤ 2 * X.card := by
  have hwalk : ∀ {a b : α} (q : M.Walk a b),
      q.length ≤ 2 * (q.support.tail.countP fun z => decide (z ∈ X)) + (if a ∈ X then 1 else 0) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a c b hac q1 ih =>
      simp only [Walk.length_cons, Walk.support_cons, List.tail_cons]
      have hc_not_both : ∀ z, z ∈ X → z ∈ Y → False := fun z hx hy => Finset.disjoint_left.mp hdisj hx hy
      have hq1_sup : q1.support = c :: q1.support.tail := by cases q1 <;> rfl
      rw [hq1_sup, List.countP_cons]
      rcases hbip a c hac with ⟨haX, hcY⟩ | ⟨haY, hcX⟩
      · have hcNotX : c ∉ X := fun h => hc_not_both c h hcY
        simp only [haX, hcNotX, decide_false, Bool.false_eq_true, ite_true, ite_false] at ih ⊢
        omega
      · have haNotX : a ∉ X := fun h => hc_not_both a h haY
        simp only [haNotX, hcX, decide_true, ite_true, ite_false] at ih ⊢
        omega
  cases p with
  | nil => have := hp.three_le_length; simp at this
  | cons h1 p1 =>
    rename_i u
    have hv_or_u : v ∈ Y ∨ u ∈ Y := by
      rcases hbip v u h1 with ⟨_, huY⟩ | ⟨hvY, _⟩
      · exact Or.inr huY
      · exact Or.inl hvY
    obtain ⟨v0, hv0NotX, q, hq_cyc, hq_len⟩ : ∃ v0, v0 ∉ X ∧ ∃ q : M.Walk v0 v0, q.IsCycle ∧ q.length = (Walk.cons h1 p1).length := by
      rcases hv_or_u with hvY | huY
      · exact ⟨v, fun hvX => Finset.disjoint_left.mp hdisj hvX hvY, Walk.cons h1 p1, hp, rfl⟩
      · have hu_mem : u ∈ (Walk.cons h1 p1).support := by simp
        exact ⟨u, fun huX => Finset.disjoint_left.mp hdisj huX huY,
          (Walk.cons h1 p1).rotate u hu_mem, hp.rotate hu_mem, Walk.length_rotate _ _ hu_mem⟩
    rw [← hq_len]
    have h1 := hwalk q
    simp only [hv0NotX, ite_false, add_zero] at h1
    have hcnt : q.support.tail.countP (fun z => decide (z ∈ X)) ≤ X.card := by
      rw [List.countP_eq_length_filter]
      have hnd : (q.support.tail.filter fun z => decide (z ∈ X)).Nodup :=
        hq_cyc.support_nodup.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      apply Finset.card_le_card
      intro z hz
      rw [List.mem_toFinset, List.mem_filter] at hz
      exact of_decide_eq_true hz.2
    omega

omit [Fintype α] in
/-- Parity lemma: in a graph where `s(a, b)` is the unique edge crossing `S0` vs `S0ᶜ`,
any walk `w : M.Walk x y` crosses `s(a, b)` an even number of times iff `x ∈ S0 ↔ y ∈ S0`. -/
lemma walk_count_bridge_even (M : SimpleGraph α) (S0 : Finset α) (a b : α)
    (hcross : ∀ u v, M.Adj u v → (s(u, v) = s(a, b) → ¬(u ∈ S0 ↔ v ∈ S0)) ∧
      (s(u, v) ≠ s(a, b) → (u ∈ S0 ↔ v ∈ S0)))
    {x y : α} (w : M.Walk x y) :
    Even (w.edges.count s(a, b)) ↔ (x ∈ S0 ↔ y ∈ S0) := by
  induction w with
  | nil => simp
  | @cons x z y hxz w1 ih =>
    rw [Walk.edges_cons, List.count_cons]
    by_cases heq : s(x, z) = s(a, b)
    · rw [beq_iff_eq.mpr heq]
      have hflip : ¬(x ∈ S0 ↔ z ∈ S0) := (hcross x z hxz).1 heq
      rw [if_pos rfl, Nat.even_add_one, ih]
      tauto
    · rw [beq_eq_false_iff_ne.mpr heq]
      have hsame : x ∈ S0 ↔ z ∈ S0 := (hcross x z hxz).2 heq
      simpa [hsame] using ih

omit [Fintype α] in
/-- Any cycle `p` in `M` cannot use a unique bridge `s(a, b)` crossing `S0` vs `S0ᶜ`. -/
lemma cycle_not_mem_bridge (M : SimpleGraph α) (S0 : Finset α) (a b : α)
    (hcross : ∀ u v, M.Adj u v → (s(u, v) = s(a, b) → ¬(u ∈ S0 ↔ v ∈ S0)) ∧
      (s(u, v) ≠ s(a, b) → (u ∈ S0 ↔ v ∈ S0)))
    {v : α} {p : M.Walk v v} (hp : p.IsCycle) :
    s(a, b) ∉ p.edges := by
  have hev : Even (p.edges.count s(a, b)) := (walk_count_bridge_even M S0 a b hcross p).mpr Iff.rfl
  intro hmem
  have h1 : p.edges.count s(a, b) = 1 := List.count_eq_one_of_mem hp.edges_nodup hmem
  rw [h1] at hev
  exact Nat.not_even_one hev

/-- **Theorem G3 (`conjecture40_bipartite_of_girth_gt_two_tau`)**:
Full `WrittenOnTheWallII.GraphConjecture40.conjecture40` for **arbitrary `|X|`** whenever
every cycle of `G` has length strictly greater than `2 * τ(G)` (i.e. `girth(G) > 2 * (n - f(G))`). -/
theorem conjecture40_bipartite_of_girth_gt_two_tau (G : SimpleGraph α)
    (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α) (h_bip : G.IsBipartite)
    (h_girth : ∀ (v : α) (p : G.Walk v v), p.IsCycle →
      2 * (Fintype.card α - G.largestInducedForestSize) < p.length) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  classical
  obtain ⟨M, _, F, S0, a, b, hMle, hF_max, hM_deg, hM_edges, hcross, hbip_rest⟩ :=
    bipartite_two_matching_core G h_conn h_nontriv h_bip
  have hM_acyc : M.IsAcyclic := by
    intro v0 p hp
    have hpG : (p.map (Hom.ofLE hMle)).IsCycle :=
      isCycle_map_of_injective (Hom.ofLE hMle) Function.injective_id hp
    have hlen_gt := h_girth v0 (p.map (Hom.ofLE hMle)) hpG
    rw [Walk.length_map] at hlen_gt
    have hno_ab : s(a, b) ∉ p.edges := cycle_not_mem_bridge M S0 a b hcross hp
    let M_no_ab := M.deleteEdges {s(a, b)}
    have hdisj_XF : Disjoint (Finset.univ \ F) F := Finset.sdiff_disjoint
    have hbip_no_ab : ∀ x y, M_no_ab.Adj x y →
        (x ∈ Finset.univ \ F ∧ y ∈ F) ∨ (x ∈ F ∧ y ∈ Finset.univ \ F) := by
      intro x y hxy
      have h' := SimpleGraph.deleteEdges_adj.mp hxy
      exact hbip_rest x y h'.1 (fun heq => h'.2 (heq ▸ Set.mem_singleton _))
    let p_no_ab : M_no_ab.Walk v0 v0 := p.transfer M_no_ab (fun e he => by
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, SimpleGraph.deleteEdges_adj]
        exact ⟨Walk.adj_of_mem_edges p he, fun hm => hno_ab ((Set.mem_singleton_iff.mp hm) ▸ he)⟩)
    have hp_no_ab_cyc : p_no_ab.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [Walk.edges_transfer]; exact hp.edges_nodup
      · intro hnil
        have hlen : p_no_ab.length = 0 := by rw [hnil]; rfl
        rw [Walk.length_transfer] at hlen; have := hp.three_le_length; omega
      · rw [Walk.support_transfer]; exact hp.support_nodup
    have hle := bipartite_cycle_length_le_two_card M_no_ab hdisj_XF hbip_no_ab hp_no_ab_cyc
    rw [Walk.length_transfer, Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, hF_max] at hle
    omega
  obtain ⟨P, ⟨hdP, hcovP, hpP⟩, hP_card, _⟩ :=
    acyclic_deg_le_two_pathCover M.edgeFinset.card M rfl hM_acyc hM_deg
  have hP_G : IsPathCover G P := by
    refine ⟨hdP, hcovP, ?_⟩
    intro s hs
    obtain ⟨u, v, p, hp, rfl⟩ := hpP s hs
    exact ⟨u, v, p.map (Hom.ofLE hMle),
      by rw [Walk.isPath_def, Walk.support_map]; simpa using hp.support_nodup,
      by simp [Walk.support_map]⟩
  have hp_le : pathCoverNumber G ≤ P.card := by
    unfold pathCoverNumber; exact Nat.sInf_le ⟨P, rfl, hP_G⟩
  have hP_pos : 1 ≤ P.card := by
    obtain ⟨v0⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s, hsP, _⟩ := Finset.mem_biUnion.mp (hcovP (Finset.mem_univ v0))
    exact Finset.card_pos.mpr ⟨s, hsP⟩
  have hFle : F.card ≤ Fintype.card α := F.card_le_univ
  have hb_le := largestInducedBipartiteSubgraphSize_le_card G
  apply conjecture40_of_nat_bound G
  omega

end GlobalConjecture40

end WOWII40GeneralX

#print axioms WOWII40GeneralX.star_cond_endpoint_two_matching
#print axioms WOWII40GeneralX.bipartite_two_matching_conjecture40
#print axioms WOWII40GeneralX.acyclic_deg_le_two_pathCover
#print axioms WOWII40GeneralX.conjecture40_bipartite_of_girth_gt_two_tau
