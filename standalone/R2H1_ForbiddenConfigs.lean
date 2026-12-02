/-
  Kernel-verified Lean 4.36.0 formalization of four structural forbidden-configuration
  theorems compressing Written on the Wall II - Conjecture 40 (R2.H1 and R2.H2).
  Zero sorry, zero axiom, zero native_decide.
-/

namespace WOWII40

/-! ### Core Simple Graph Definitions -/

structure SimpleGraph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loopless : ∀ x, ¬ Adj x x

namespace SimpleGraph

variable {V : Type}

/-- Walk adjacency along a list of vertices. -/
def AdjChain (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => G.Adj x y ∧ AdjChain G (y :: rest)

/-- A simple path is a nonempty duplicate-free list of consecutively adjacent vertices. -/
def IsPath (G : SimpleGraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ AdjChain G p

/-- A simple cycle is a duplicate-free list of length ≥ 3 forming a closed walk. -/
def IsCycle (G : SimpleGraph V) (c : List V) : Prop :=
  ∃ (hge : 3 ≤ c.length), c.Nodup ∧ AdjChain G c ∧
    G.Adj (c.getLast (List.ne_nil_of_length_pos (by omega)))
          (c.head (List.ne_nil_of_length_pos (by omega)))

/-- Reachability (connectivity) via finite paths. -/
inductive Reachable (G : SimpleGraph V) : V → V → Prop where
  | refl (x : V) : Reachable G x x
  | step {x y z : V} : G.Adj x y → Reachable G y z → Reachable G x z

def Connected (G : SimpleGraph V) : Prop :=
  ∀ x y : V, Reachable G x y

def IsBipartiteOn (G : SimpleGraph V) (S : List V) : Prop :=
  S.Nodup ∧ ∃ col : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → col x ≠ col y

def IsBipartite (G : SimpleGraph V) : Prop :=
  ∃ col : V → Bool, ∀ x y : V, G.Adj x y → col x ≠ col y

/-- An induced forest on a nodup vertex list `S` contains no simple cycle inside `S`. -/
def IsInducedForest (G : SimpleGraph V) (S : List V) : Prop :=
  S.Nodup ∧ ∀ c : List V, (∀ x ∈ c, x ∈ S) → ¬ IsCycle G c

/-- Pairwise disjointness of a list of vertex lists. -/
def PairwiseDisjoint : List (List V) → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, ∀ x, x ∈ p → x ∉ q) ∧ PairwiseDisjoint ps

/-- A path cover of `V` is a pairwise-disjoint list of simple paths covering every vertex. -/
def IsPathCover (G : SimpleGraph V) (P : List (List V)) : Prop :=
  (∀ p ∈ P, IsPath G p) ∧
  PairwiseDisjoint P ∧
  (∀ v : V, ∃ p ∈ P, v ∈ p)

/-! ### Elementary Helpers -/

theorem Reachable.trans {G : SimpleGraph V} {x y z : V}
    (h1 : Reachable G x y) (h2 : Reachable G y z) : Reachable G x z := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

theorem Reachable.symm {G : SimpleGraph V} {x y : V}
    (h : Reachable G x y) : Reachable G y x := by
  induction h with
  | refl => exact Reachable.refl _
  | step hadj _ ih => exact ih.trans (Reachable.step (G.symm hadj) (Reachable.refl _))

/-- Push reachability along any map that sends edges to equalities or edges. -/
theorem reachable_of_map {W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ x y, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {x y : V} (hr : Reachable G x y) : Reachable H (f x) (f y) := by
  induction hr with
  | refl => exact Reachable.refl _
  | step hadj _ ih =>
    rcases hf _ _ hadj with heq | hadj'
    · rw [heq]; exact ih
    · exact Reachable.step hadj' ih

theorem adjChain_getElem {G : SimpleGraph V} {l : List V} (h : AdjChain G l)
    (i : Nat) (hi : i + 1 < l.length) : G.Adj l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b bs =>
      cases i with
      | zero => exact h.1
      | succ i' => exact ih h.2 i' (by simpa using hi)

theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp at heq
        exact False.elim (h.1 (heq ▸ List.getElem_mem (by simpa using hj)))
    | succ i' =>
      cases j with
      | zero =>
        simp at heq
        exact False.elim (h.1 (heq.symm ▸ List.getElem_mem (by simpa using hi)))
      | succ j' =>
        exact congrArg Nat.succ (ih h.2 (by simpa using hi) (by simpa using hj) (by simpa using heq))

theorem nodup_reverse {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    exact ⟨ih h.2, by simp, fun x hx y hy hxy => by
      simp at hy; subst hy; subst hxy
      exact h.1 (List.mem_reverse.mp hx)⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact h.1 (hinj b a hfb ▸ hb)

theorem adjChain_append {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : AdjChain G l₁) (h₂ : AdjChain G l₂)
    (hlink : ∀ (h1 : l₁ ≠ []) (h2 : l₂ ≠ []), G.Adj (l₁.getLast h1) (l₂.head h2)) :
    AdjChain G (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons b bs => exact ⟨hlink (by simp) (by simp), h₂⟩
    | cons b bs =>
      have ⟨hab, hrest⟩ := h₁
      refine ⟨hab, ih hrest ?_⟩
      intro hne1 hne2
      have hlast : (a :: b :: bs).getLast (by simp) = (b :: bs).getLast hne1 := by simp
      rw [← hlast]
      exact hlink (by simp) hne2

theorem adjChain_reverse {G : SimpleGraph V} {l : List V}
    (h : AdjChain G l) : AdjChain G l.reverse := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      have ⟨hab, hrest⟩ := h
      rw [List.reverse_cons]
      refine adjChain_append (ih hrest) (by trivial) ?_
      intro hne1 _
      have hlast : (b :: bs).reverse.getLast hne1 = b := by simp
      rw [hlast]
      exact G.symm hab

theorem adjChain_of_append_left {G : SimpleGraph V} {l₁ l₂ : List V}
    (h : AdjChain G (l₁ ++ l₂)) : AdjChain G l₁ := by
  induction l₁ with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs => exact ⟨h.1, ih h.2⟩

theorem adjChain_of_append_right {G : SimpleGraph V} {l₁ l₂ : List V}
    (h : AdjChain G (l₁ ++ l₂)) : AdjChain G l₂ := by
  induction l₁ with
  | nil => simpa using h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons b bs => exact h.2
    | cons b bs => exact ih h.2

theorem adjChain_take {G : SimpleGraph V} {l : List V} (n : Nat)
    (h : AdjChain G l) : AdjChain G (l.take n) := by
  have heq : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← heq] at h
  exact adjChain_of_append_left h

theorem adjChain_drop {G : SimpleGraph V} {l : List V} (n : Nat)
    (h : AdjChain G l) : AdjChain G (l.drop n) := by
  have heq : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← heq] at h
  exact adjChain_of_append_right h

/-- Every vertex on a simple cycle has two distinct neighbors in the cycle. -/
theorem cycle_two_distinct_neighbors {G : SimpleGraph V} {c : List V}
    (hc : IsCycle G c) {v : V} (hv : v ∈ c) :
    ∃ x y : V, x ∈ c ∧ y ∈ c ∧ x ≠ y ∧ G.Adj v x ∧ G.Adj v y := by
  rcases hc with ⟨hge, hnodup, hchain, hclose⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hhead : c.head (List.ne_nil_of_length_pos (by omega)) = c[0] := by
    simp [List.head_eq_getElem]
  have hlast : c.getLast (List.ne_nil_of_length_pos (by omega)) = c[c.length - 1] := by
    simp [List.getLast_eq_getElem]
  rw [hhead, hlast] at hclose
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨c[1], c[c.length - 1], List.getElem_mem _, List.getElem_mem _, ?_,
            adjChain_getElem hchain 0 (by omega), G.symm hclose⟩
    intro heq
    have := nodup_getElem_inj hnodup (by omega) (by omega) heq
    omega
  · by_cases hklast : k = c.length - 1
    · subst hklast
      have hadj_prev : G.Adj c[c.length - 2] c[c.length - 1] := by
        have h1 := adjChain_getElem hchain (c.length - 2) (by omega)
        have idx_eq : c.length - 2 + 1 = c.length - 1 := by omega
        simpa [idx_eq] using h1
      refine ⟨c[c.length - 2], c[0], List.getElem_mem _, List.getElem_mem _, ?_,
              G.symm hadj_prev, hclose⟩
      intro heq
      have := nodup_getElem_inj hnodup (by omega) (by omega) heq
      omega
    · have hadj_prev : G.Adj c[k - 1] c[k] := by
        have h1 := adjChain_getElem hchain (k - 1) (by omega)
        have idx_eq : k - 1 + 1 = k := by omega
        simpa [idx_eq] using h1
      refine ⟨c[k - 1], c[k + 1], List.getElem_mem _, List.getElem_mem _, ?_,
              G.symm hadj_prev, adjChain_getElem hchain k (by omega)⟩
      intro heq
      have := nodup_getElem_inj hnodup (by omega) (by omega) heq
      omega

/-- A vertex with at most 1 neighbor in `S` cannot lie on any simple cycle inside `S`. -/
theorem not_mem_cycle_of_at_most_one_neighbor {G : SimpleGraph V} {S c : List V} {v : V}
    (hc : IsCycle G c) (hsub : ∀ x ∈ c, x ∈ S)
    (hdeg1 : ∀ x ∈ S, ∀ y ∈ S, G.Adj v x → G.Adj v y → x = y) :
    v ∉ c := by
  intro hv
  obtain ⟨x, y, hx, hy, hne, hxv, hyv⟩ := cycle_two_distinct_neighbors hc hv
  exact hne (hdeg1 x (hsub x hx) y (hsub y hy) hxv hyv)

/-- Adding a vertex with at most 1 neighbor in a forest preserves being an induced forest. -/
theorem inducedForest_cons_of_at_most_one_nbr {G : SimpleGraph V} {F : List V} {v : V}
    (hF : IsInducedForest G F) (hv : v ∉ F)
    (hdeg1 : ∀ x ∈ F, ∀ y ∈ F, G.Adj v x → G.Adj v y → x = y) :
    IsInducedForest G (v :: F) := by
  refine ⟨List.nodup_cons.mpr ⟨hv, hF.1⟩, ?_⟩
  intro c hsub hc
  have hv_not : v ∉ c := by
    apply not_mem_cycle_of_at_most_one_neighbor hc hsub
    intro x hx y hy hxv hyv
    have hx' : x ∈ F := by
      rcases List.mem_cons.mp hx with rfl | hxF
      · exact False.elim (G.loopless x hxv)
      · exact hxF
    have hy' : y ∈ F := by
      rcases List.mem_cons.mp hy with rfl | hyF
      · exact False.elim (G.loopless y hyv)
      · exact hyF
    exact hdeg1 x hx' y hy' hxv hyv
  apply hF.2 c _ hc
  intro x hx
  rcases List.mem_cons.mp (hsub x hx) with rfl | hxF
  · exact False.elim (hv_not hx)
  · exact hxF

/-- Injective graph homomorphism maps simple cycles to simple cycles. -/
theorem cycle_map_of_inj_hom {W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hinj : ∀ x y, f x = f y → x = y)
    (hhom : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    {c : List V} (hc : IsCycle G c) : IsCycle H (c.map f) := by
  rcases hc with ⟨hge, hnodup, hchain, hclose⟩
  have hge' : 3 ≤ (c.map f).length := by simpa using hge
  refine ⟨hge', nodup_map_of_inj hinj hnodup, ?_, ?_⟩
  · clear hge hge' hnodup hclose
    induction c with
    | nil => trivial
    | cons a rest ih =>
      cases rest with
      | nil => trivial
      | cons b bs => exact ⟨hhom a b hchain.1, ih hchain.2⟩
  · have hlast : (c.map f).getLast (List.ne_nil_of_length_pos (by omega)) =
        f (c.getLast (List.ne_nil_of_length_pos (by omega))) := by
      rw [List.getLast_map]
    have hhead : (c.map f).head (List.ne_nil_of_length_pos (by omega)) =
        f (c.head (List.ne_nil_of_length_pos (by omega))) := by
      rw [List.head_map]
    rw [hlast, hhead]
    exact hhom _ _ hclose

/-- Splitting a list at a member element. -/
theorem list_split_at_mem {α : Type} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ l₁ l₂ : List α, l = l₁ ++ x :: l₂ := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨[], rest, rfl⟩
    · obtain ⟨l₁, l₂, rfl⟩ := ih hmem
      exact ⟨a :: l₁, l₂, rfl⟩

/-- `PairwiseDisjoint` characterization via index pairs / append. -/
theorem pairwiseDisjoint_append {P₁ P₂ : List (List V)} :
    PairwiseDisjoint (P₁ ++ P₂) ↔
      PairwiseDisjoint P₁ ∧ PairwiseDisjoint P₂ ∧
      (∀ p ∈ P₁, ∀ q ∈ P₂, ∀ x, x ∈ p → x ∉ q) := by
  induction P₁ with
  | nil => simp [PairwiseDisjoint]
  | cons a rest ih =>
    simp only [List.cons_append, PairwiseDisjoint, ih, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨ha, h1, h2, h12⟩
      refine ⟨⟨fun q hq => ha q (Or.inl hq), h1⟩, h2, ?_⟩
      intro p hp q hq x hx
      rcases hp with rfl | hp'
      · exact ha q (Or.inr hq) x hx
      · exact h12 p hp' q hq x hx
    · rintro ⟨⟨ha1, h1⟩, h2, h12⟩
      refine ⟨?_, h1, h2, fun p hp => h12 p (Or.inr hp)⟩
      intro q hq x hx
      rcases hq with hq1 | hq2
      · exact ha1 q hq1 x hx
      · exact h12 a (Or.inl rfl) q hq2 x hx

/-- `PairwiseDisjoint` when replacing a single element `p` in `P₁ ++ p :: P₂` by `p'`. -/
theorem pairwiseDisjoint_replace {P₁ P₂ : List (List V)} {p p' : List V}
    (hpd : PairwiseDisjoint (P₁ ++ p :: P₂))
    (hdisj : ∀ q, (q ∈ P₁ ∨ q ∈ P₂) → ∀ x, x ∈ p' → x ∉ q) :
    PairwiseDisjoint (P₁ ++ p' :: P₂) := by
  rw [pairwiseDisjoint_append] at hpd ⊢
  rcases hpd with ⟨h1, ⟨_, h2⟩, h12⟩
  refine ⟨h1, ⟨fun q hq x hx => hdisj q (Or.inr hq) x hx, h2⟩, ?_⟩
  intro q hq r hr x hxq
  rcases List.mem_cons.mp hr with rfl | hr2
  · intro hxp'
    exact hdisj q (Or.inl hq) x hxp' hxq
  · exact h12 q hq r (List.mem_cons_of_mem p hr2) x hxq

/-- Sum of lengths of `filter p` and `filter (!p)` equals list length. -/
theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- A list with `Nodup` whose elements all lie in another list has length ≤ that list's length. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    obtain ⟨u, v, rfl⟩ := list_split_at_mem ha
    have hsub' : ∀ x ∈ rest, x ∈ u ++ v := by
      intro x hx
      have hxin := hsub x (List.mem_cons_of_mem a hx)
      rw [List.mem_append, List.mem_cons] at hxin
      rw [List.mem_append]
      rcases hxin with hxu | rfl | hxv
      · exact Or.inl hxu
      · exact False.elim (hnd.1 hx)
      · exact Or.inr hxv
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

/-! ============================================================================
    THEOREM A: False-Twin Independent Set Size Bound (`|S| ≤ |T|`)
    ============================================================================
    If `S` and `T` are disjoint nodup lists with `∀ u ∈ S, ∀ x, G.Adj u x ↔ x ∈ T`
    and `T.length < S.length`, then for EVERY induced forest `F` missing some
    `u₀ ∈ S`, there exists a strictly larger induced forest `F*` (`F.length < F*.length`).
    Hence no graph satisfying R2 condition (A) (`∀ v, f(G - v) = f(G)`) can have
    a false-twin class with `|S| > |T|`.
-/

theorem false_twin_not_vertex_forest_critical [DecidableEq V]
    (G : SimpleGraph V) (S T : List V)
    (hS_nd : S.Nodup) (hT_nd : T.Nodup)
    (hdisj : ∀ u ∈ S, u ∉ T)
    (hnbr : ∀ u ∈ S, ∀ x : V, G.Adj u x ↔ x ∈ T)
    (hgt : T.length < S.length)
    (F : List V) (hF : IsInducedForest G F)
    (u₀ : V) (hu₀S : u₀ ∈ S) (hu₀F : u₀ ∉ F) :
    ∃ F' : List V, IsInducedForest G F' ∧ F.length < F'.length := by
  let TF := T.filter (· ∈ F)
  let SF := S.filter (· ∈ F)
  have hTF_nd : TF.Nodup := hT_nd.filter _
  have hSF_nd : SF.Nodup := hS_nd.filter _
  by_cases hTF_le1 : TF.length ≤ 1
  · -- Case 1: |T ∩ F| ≤ 1, so u₀ has at most 1 neighbor in F; add u₀ directly!
    refine ⟨u₀ :: F, inducedForest_cons_of_at_most_one_nbr hF hu₀F ?_, by simp⟩
    intro x hx y hy hux huy
    have hxT : x ∈ T := (hnbr u₀ hu₀S x).mp hux
    have hyT : y ∈ T := (hnbr u₀ hu₀S y).mp huy
    have hxTF : x ∈ TF := List.mem_filter.mpr ⟨hxT, decide_eq_true hx⟩
    have hyTF : y ∈ TF := List.mem_filter.mpr ⟨hyT, decide_eq_true hy⟩
    cases hTF_eq : TF with
    | nil => simp [hTF_eq] at hxTF
    | cons w ws =>
      cases ws with
      | nil =>
        rw [hTF_eq] at hxTF hyTF
        simp at hxTF hyTF
        rw [hxTF, hyTF]
      | cons w2 ws2 =>
        rw [hTF_eq] at hTF_le1
        simp at hTF_le1
  · -- Case 2: |T ∩ F| ≥ 2. Then |S ∩ F| ≤ 1 (else a C_4 inside F!).
    have hTF_ge2 : 2 ≤ TF.length := by omega
    have hSF_le1 : SF.length ≤ 1 := by
      apply Classical.byContradiction
      intro hSF_ge2
      have hSF2 : 2 ≤ SF.length := by omega
      -- Extract two distinct vertices t₁, t₂ ∈ TF and s₁, s₂ ∈ SF
      cases hTF_eq : TF with
      | nil => rw [hTF_eq] at hTF_ge2; simp at hTF_ge2
      | cons t₁ trest =>
        cases trest with
        | nil => rw [hTF_eq] at hTF_ge2; simp at hTF_ge2
        | cons t₂ _ =>
          cases hSF_eq : SF with
          | nil => rw [hSF_eq] at hSF2; simp at hSF2
          | cons s₁ srest =>
            cases srest with
            | nil => rw [hSF_eq] at hSF2; simp at hSF2
            | cons s₂ _ =>
              have ht₁_mem : t₁ ∈ TF := by rw [hTF_eq]; simp
              have ht₂_mem : t₂ ∈ TF := by rw [hTF_eq]; simp
              have hs₁_mem : s₁ ∈ SF := by rw [hSF_eq]; simp
              have hs₂_mem : s₂ ∈ SF := by rw [hSF_eq]; simp
              have ht₁T : t₁ ∈ T := (List.mem_filter.mp ht₁_mem).1
              have ht₁F : t₁ ∈ F := of_decide_eq_true (List.mem_filter.mp ht₁_mem).2
              have ht₂T : t₂ ∈ T := (List.mem_filter.mp ht₂_mem).1
              have ht₂F : t₂ ∈ F := of_decide_eq_true (List.mem_filter.mp ht₂_mem).2
              have hs₁S : s₁ ∈ S := (List.mem_filter.mp hs₁_mem).1
              have hs₁F : s₁ ∈ F := of_decide_eq_true (List.mem_filter.mp hs₁_mem).2
              have hs₂S : s₂ ∈ S := (List.mem_filter.mp hs₂_mem).1
              have hs₂F : s₂ ∈ F := of_decide_eq_true (List.mem_filter.mp hs₂_mem).2
              rw [hTF_eq, List.nodup_cons] at hTF_nd
              rw [hSF_eq, List.nodup_cons] at hSF_nd
              have ht_ne : t₁ ≠ t₂ := fun h => hTF_nd.1 (h ▸ List.mem_cons_self ..)
              have hs_ne : s₁ ≠ s₂ := fun h => hSF_nd.1 (h ▸ List.mem_cons_self ..)
              -- Build the 4-cycle [s₁, t₁, s₂, t₂] in F!
              have hcyc : IsCycle G [s₁, t₁, s₂, t₂] := by
                refine ⟨by simp, ?_, ?_, ?_⟩
                · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true]
                  refine ⟨⟨fun (h : s₁ = t₁) => hdisj s₁ hs₁S (h ▸ ht₁T), hs_ne,
                           fun (h : s₁ = t₂) => hdisj s₁ hs₁S (h ▸ ht₂T)⟩,
                          ⟨fun (h : t₁ = s₂) => hdisj s₂ hs₂S (h ▸ ht₁T), ht_ne⟩,
                          ⟨fun (h : s₂ = t₂) => hdisj s₂ hs₂S (h ▸ ht₂T), id⟩⟩
                · exact ⟨(hnbr s₁ hs₁S t₁).mpr ht₁T,
                         G.symm ((hnbr s₂ hs₂S t₁).mpr ht₁T),
                         (hnbr s₂ hs₂S t₂).mpr ht₂T, trivial⟩
                · exact G.symm ((hnbr s₁ hs₁S t₂).mpr ht₂T)
              apply hF.2 [s₁, t₁, s₂, t₂] _ hcyc
              intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> assumption
    -- Pick w ∈ TF and construct F' = (F \ (T \ {w})) ++ (S \ F)
    cases hTF_eq : TF with
    | nil => rw [hTF_eq] at hTF_ge2; simp at hTF_ge2
    | cons w w_rest =>
      have hw_mem : w ∈ TF := by rw [hTF_eq]; simp
      have hwT : w ∈ T := (List.mem_filter.mp hw_mem).1
      have hwF : w ∈ F := of_decide_eq_true (List.mem_filter.mp hw_mem).2
      let keepF := F.filter (fun x => x = w ∨ x ∉ T)
      let addS := S.filter (fun x => x ∉ F)
      let F' := keepF ++ addS
      refine ⟨F', ?_, ?_⟩
      · -- Proof that F' is an induced forest
        have hF'_nd : F'.Nodup := by
          rw [List.nodup_append]
          refine ⟨hF.1.filter _, hS_nd.filter _, ?_⟩
          intro x hx y hy hxy
          subst hxy
          have hxF : x ∈ F := (List.mem_filter.mp hx).1
          have hxnotF : x ∉ F := of_decide_eq_true (List.mem_filter.mp hy).2
          exact hxnotF hxF
        refine ⟨hF'_nd, ?_⟩
        intro c hsub hc
        -- No vertex of addS can lie on c (every u ∈ S has only w as possible neighbor in F'!)
        have hno_addS : ∀ x ∈ c, x ∉ addS := by
          intro x hxc hxadd
          have hxS : x ∈ S := (List.mem_filter.mp hxadd).1
          have hnot : x ∉ c := by
            apply not_mem_cycle_of_at_most_one_neighbor hc hsub
            intro a ha b hb hxa hxb
            have haT : a ∈ T := (hnbr x hxS a).mp hxa
            have hbT : b ∈ T := (hnbr x hxS b).mp hxb
            have ha_eq : a = w := by
              rcases List.mem_append.mp ha with hka | hadd
              · have hcond := of_decide_eq_true (List.mem_filter.mp hka).2
                rcases hcond with rfl | hnotT
                · rfl
                · exact False.elim (hnotT haT)
              · exact False.elim (hdisj a (List.mem_filter.mp hadd).1 haT)
            have hb_eq : b = w := by
              rcases List.mem_append.mp hb with hkb | hadd
              · have hcond := of_decide_eq_true (List.mem_filter.mp hkb).2
                rcases hcond with rfl | hnotT
                · rfl
                · exact False.elim (hnotT hbT)
              · exact False.elim (hdisj b (List.mem_filter.mp hadd).1 hbT)
            rw [ha_eq, hb_eq]
          exact hnot hxc
        -- Therefore c ⊆ keepF ⊆ F, contradicting hF!
        apply hF.2 c _ hc
        intro x hxc
        rcases List.mem_append.mp (hsub x hxc) with hk | hadd
        · exact (List.mem_filter.mp hk).1
        · exact False.elim (hno_addS x hxc hadd)
      · -- Cardinality calculation: |F'| = |keepF| + |addS| > |F|
        have hdropF : F.length = keepF.length + (F.filter (fun x => ¬ (x = w ∨ x ∉ T))).length := by
          have h := length_filter_add_not F (fun x => decide (x = w ∨ x ∉ T))
          have heq : (F.filter (fun x => !decide (x = w ∨ x ∉ T))) =
              F.filter (fun x => decide (¬ (x = w ∨ x ∉ T))) := by
            congr 1
          rw [heq] at h
          exact h.symm
        have hdrop_le : (F.filter (fun x => ¬ (x = w ∨ x ∉ T))).length ≤ w_rest.length := by
          apply length_le_of_nodup_subset (hF.1.filter _)
          intro x hx
          have hxF : x ∈ F := (List.mem_filter.mp hx).1
          have hcond : ¬ (x = w ∨ x ∉ T) := of_decide_eq_true (List.mem_filter.mp hx).2
          have hxw : x ≠ w := fun h => hcond (Or.inl h)
          have hxT : x ∈ T := Classical.byContradiction (fun h => hcond (Or.inr h))
          have hxTF : x ∈ TF := List.mem_filter.mpr ⟨hxT, decide_eq_true hxF⟩
          rw [hTF_eq, List.mem_cons] at hxTF
          rcases hxTF with rfl | hrest
          · exact False.elim (hxw rfl)
          · exact hrest
        have hTF_le_T : TF.length ≤ T.length := List.length_filter_le ..
        have hw_rest_le : w_rest.length + 1 ≤ T.length := by
          rw [hTF_eq, List.length_cons] at hTF_le_T
          exact hTF_le_T
        have hS_split : S.length = SF.length + addS.length := by
          have h := length_filter_add_not S (fun x => decide (x ∈ F))
          have heq : S.filter (fun x => !decide (x ∈ F)) = addS := by
            congr 1
          rw [heq] at h
          exact h.symm
        have hF'_len : F'.length = keepF.length + addS.length := List.length_append
        omega

/-! ============================================================================
    THEOREM D+: Almost-Dominated Neighbors of a Degree-2 Vertex
    ============================================================================
    If `v, a, b` are pairwise distinct with:
      - `N(v) = {a, b}`,
      - `N(a) \ {v} ⊆ N(b) \ {v}`,
      - `|(N(b) \ {v, a}) \ N(a)| ≤ 1` (i.e. at most one neighbor of b outside {v,a} is non-adj to a),
    let `G₁ = G - {v, a}` on `V₁ = {x : V // x ≠ v ∧ x ≠ a}`. Then:
      1. `G.Connected → G₁.Connected`
      2. `G.IsBipartite → G₁.IsBipartite`
      3. `f(G) ≥ f(G₁) + 1` (every forest in G₁ lifts to a forest in G of size +1)
      4. `b(G) ≤ b(G₁) + 2` (every bipartite set in G restricts to one in G₁ of size ≥ -2)
      5. `p(G) ≤ p(G₁)`     (every path cover of G₁ lifts to a path cover of G of the SAME size!)
      6. Conjecture-40 slack is preserved: `p₁ + b₁ + 1 ≤ 2 f₁ → p₁ + (b₁ + 2) + 1 ≤ 2 (f₁ + 1)`.
-/

section TheoremDPlus

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) (v a b : V)

abbrev VDel2 (v a : V) := { x : V // x ≠ v ∧ x ≠ a }

def inducedDel2 (G : SimpleGraph V) (v a : V) : SimpleGraph (VDel2 v a) where
  Adj x y := G.Adj x.val y.val
  symm h := G.symm h
  loopless x := G.loopless x.val

theorem almost_dominated_deg2_connected
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv_nbr : ∀ x, G.Adj v x ↔ x = a ∨ x = b)
    (ha_sub : ∀ x, x ≠ v → G.Adj a x → x = b ∨ G.Adj b x)
    (hconn : G.Connected) :
    (inducedDel2 G v a).Connected := by
  let b' : VDel2 v a := ⟨b, hvb.symm, hab.symm⟩
  let φ : V → VDel2 v a := fun x =>
    if hx : x ≠ v ∧ x ≠ a then ⟨x, hx⟩ else b'
  have hφ_id : ∀ y : VDel2 v a, φ y.val = y := by
    intro y; simp [φ, y.property]
  intro x y
  have hreach := reachable_of_map (H := inducedDel2 G v a) φ ?_ (hconn x.val y.val)
  · rwa [hφ_id x, hφ_id y] at hreach
  · intro u w huw
    by_cases huv : u = v
    · subst huv
      rcases (hv_nbr w).mp huw with rfl | rfl
      · left; simp [φ]
      · left; simp [φ, hvb.symm, hab.symm, b']
    · by_cases hwv : w = v
      · subst hwv
        rcases (hv_nbr u).mp (G.symm huw) with rfl | rfl
        · left; simp [φ]
        · left; simp [φ, hvb.symm, hab.symm, b']
      · by_cases hua : u = a
        · subst hua
          rcases ha_sub w hwv huw with rfl | hbw
          · left; simp [φ, hvb.symm, hab.symm, b']
          · have hwa : w ≠ u := fun h => G.loopless u (h ▸ huw)
            right; simp [φ, hwv, hwa, b', inducedDel2, hbw]
        · by_cases hwa : w = a
          · subst hwa
            rcases ha_sub u huv (G.symm huw) with rfl | hbu
            · left; simp [φ, hvb.symm, hab.symm, b']
            · right; simp [φ, huv, hua, b', inducedDel2, G.symm hbu]
          · right; simp [φ, huv, hua, hwv, hwa, inducedDel2, huw]

omit [DecidableEq V] in
theorem almost_dominated_deg2_bipartite
    (hbip : G.IsBipartite) : (inducedDel2 G v a).IsBipartite := by
  rcases hbip with ⟨col, hcol⟩
  exact ⟨fun x => col x.val, fun x y h => hcol x.val y.val h⟩

omit [DecidableEq V] in
theorem almost_dominated_deg2_forest_lift
    (hv_nbr : ∀ x, G.Adj v x ↔ x = a ∨ x = b)
    (F₁ : List (VDel2 v a)) (hF₁ : IsInducedForest (inducedDel2 G v a) F₁) :
    ∃ F : List V, IsInducedForest G F ∧ F.length = F₁.length + 1 := by
  let F₀ : List V := F₁.map Subtype.val
  have hF₀_nd : F₀.Nodup := nodup_map_of_inj (fun _ _ h => Subtype.ext h) hF₁.1
  have hF₀_forest : IsInducedForest G F₀ := by
    refine ⟨hF₀_nd, ?_⟩
    intro c hsub hc
    have hmem_prop : ∀ x ∈ c, x ≠ v ∧ x ≠ a := by
      intro x hx
      rcases List.mem_map.mp (hsub x hx) with ⟨y, _, rfl⟩
      exact y.property
    -- Lift c back to VDel2 v a
    let c' : List (VDel2 v a) := c.attach.map (fun ⟨x, hx⟩ => ⟨x, hmem_prop x hx⟩)
    have hcyc' : IsCycle (inducedDel2 G v a) c' := by
      rcases hc with ⟨hge, hnd, hch, hcl⟩
      have hmap_val : c'.map Subtype.val = c := by
        simp [c', List.map_map]
      have hlen_eq : c'.length = c.length := by
        have h1 : (c'.map Subtype.val).length = c'.length := List.length_map Subtype.val
        rw [hmap_val] at h1
        exact h1.symm
      refine ⟨by omega, ?_, ?_, ?_⟩
      · -- Nodup via injective map Subtype.val
        have h1 : (c'.map Subtype.val).Nodup := by rw [hmap_val]; exact hnd
        have helper : ∀ (l : List (VDel2 v a)), (l.map Subtype.val).Nodup → l.Nodup := by
          intro l hl
          induction l with
          | nil => simp
          | cons z zs ih =>
            rw [List.map_cons, List.nodup_cons] at hl
            rw [List.nodup_cons]
            exact ⟨fun hz => hl.1 (List.mem_map_of_mem (f := Subtype.val) hz), ih hl.2⟩
        exact helper c' h1
      · -- AdjChain
        have hch_map : AdjChain G (c'.map Subtype.val) := by rw [hmap_val]; exact hch
        have helper : ∀ (l : List (VDel2 v a)), AdjChain G (l.map Subtype.val) → AdjChain (inducedDel2 G v a) l := by
          intro l hl
          induction l with
          | nil => trivial
          | cons z rest ih =>
            cases rest with
            | nil => trivial
            | cons w ws => exact ⟨hl.1, ih hl.2⟩
        exact helper c' hch_map
      · -- Closing edge
        have hne' : c' ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hne_map : c'.map Subtype.val ≠ [] := by rw [hmap_val]; exact hne
        have hlast : (c'.getLast hne').val = c.getLast hne := by
          have := List.getLast_map (f := Subtype.val) (l := c') hne_map
          simpa [hmap_val] using this.symm
        have hhead : (c'.head hne').val = c.head hne := by
          have := List.head_map (f := Subtype.val) (l := c') hne_map
          simpa [hmap_val] using this.symm
        change G.Adj (c'.getLast hne').val (c'.head hne').val
        rw [hlast, hhead]
        exact hcl
    apply hF₁.2 c' _ hcyc'
    intro y hy
    rcases List.mem_map.mp hy with ⟨⟨x, hxc⟩, _, rfl⟩
    rcases List.mem_map.mp (hsub x hxc) with ⟨z, hzF, hzx⟩
    have hz_eq : z = ⟨x, hmem_prop x hxc⟩ := Subtype.ext hzx
    dsimp only
    exact hz_eq ▸ hzF
  have hv_not : v ∉ F₀ := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, _, hy⟩
    exact y.property.1 hy
  refine ⟨v :: F₀, inducedForest_cons_of_at_most_one_nbr hF₀_forest hv_not ?_, by simp [F₀]⟩
  intro x hx y hy hvx hvy
  have hxa : x ≠ a := by
    rcases List.mem_map.mp hx with ⟨z, _, rfl⟩; exact z.property.2
  have hya : y ≠ a := by
    rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; exact z.property.2
  rcases (hv_nbr x).mp hvx with rfl | rfl
  · exact False.elim (hxa rfl)
  · rcases (hv_nbr y).mp hvy with rfl | rfl
    · exact False.elim (hya rfl)
    · rfl

theorem almost_dominated_deg2_bipartite_restrict
    (B : List V) (hB : IsBipartiteOn G B) :
    ∃ B₁ : List (VDel2 v a), IsBipartiteOn (inducedDel2 G v a) B₁ ∧ B.length ≤ B₁.length + 2 := by
  rcases hB with ⟨hB_nd, col, hcol⟩
  let Bkeep := B.filter (fun x => x ≠ v ∧ x ≠ a)
  let B₁ : List (VDel2 v a) :=
    Bkeep.attach.map (fun ⟨x, hx⟩ => ⟨x, of_decide_eq_true (List.mem_filter.mp hx).2⟩)
  have hmap_val : B₁.map Subtype.val = Bkeep := by
    simp [B₁, List.map_map]
  have hB₁_nd : B₁.Nodup := by
    have hnd : (B₁.map Subtype.val).Nodup := by rw [hmap_val]; exact hB_nd.filter _
    have helper : ∀ (l : List (VDel2 v a)), (l.map Subtype.val).Nodup → l.Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons z zs ih =>
        rw [List.map_cons, List.nodup_cons] at hl
        rw [List.nodup_cons]
        exact ⟨fun hz => hl.1 (List.mem_map_of_mem (f := Subtype.val) hz), ih hl.2⟩
    exact helper B₁ hnd
  refine ⟨B₁, ⟨hB₁_nd, fun x => col x.val, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    have hxB : x.val ∈ B := by
      have : x.val ∈ Bkeep := by rw [← hmap_val]; exact List.mem_map_of_mem hx
      exact (List.mem_filter.mp this).1
    have hyB : y.val ∈ B := by
      have : y.val ∈ Bkeep := by rw [← hmap_val]; exact List.mem_map_of_mem hy
      exact (List.mem_filter.mp this).1
    exact hcol x.val hxB y.val hyB hxy
  · have hlen_eq : B₁.length = Bkeep.length := by
      have h1 : (B₁.map Subtype.val).length = B₁.length := List.length_map Subtype.val
      rw [hmap_val] at h1
      exact h1.symm
    have hsplit : Bkeep.length + (B.filter (fun x => !decide (x ≠ v ∧ x ≠ a))).length = B.length :=
      length_filter_add_not B (fun x => decide (x ≠ v ∧ x ≠ a))
    have hdrop_le : (B.filter (fun x => !decide (x ≠ v ∧ x ≠ a))).length ≤ 2 := by
      have hsub : (B.filter (fun x => !decide (x ≠ v ∧ x ≠ a))).length ≤ ([v, a] : List V).length := by
        apply length_le_of_nodup_subset (hB_nd.filter _)
        intro x hx
        have hcond := (List.mem_filter.mp hx).2
        by_cases h1 : x = v
        · simp [h1]
        · by_cases h2 : x = a
          · simp [h2]
          · simp [h1, h2] at hcond
      exact hsub
    omega

omit [DecidableEq V] in
theorem almost_dominated_deg2_pathCover_lift
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv_nbr : ∀ x, G.Adj v x ↔ x = a ∨ x = b)
    (hb_almost : ∀ x y : V, x ≠ y → x ≠ v → x ≠ a → y ≠ v → y ≠ a →
      G.Adj b x → G.Adj b y → G.Adj a x ∨ G.Adj a y)
    (P₁ : List (List (VDel2 v a))) (hP₁ : IsPathCover (inducedDel2 G v a) P₁) :
    ∃ P : List (List V), IsPathCover G P ∧ P.length = P₁.length := by
  rcases hP₁ with ⟨hpaths, hpd, hcov⟩
  let b' : VDel2 v a := ⟨b, hvb.symm, hab.symm⟩
  obtain ⟨pb, hpb_in, hb_in_pb⟩ := hcov b'
  obtain ⟨Q₁, Q₂, hP₁_eq⟩ := list_split_at_mem hpb_in
  obtain ⟨L, R, hpb_eq⟩ := list_split_at_mem hb_in_pb
  have hpb_path : IsPath (inducedDel2 G v a) pb := hpaths pb hpb_in
  have hpb_nd : (L ++ b' :: R).Nodup := hpb_eq ▸ hpb_path.2.1
  have hpb_ch : AdjChain (inducedDel2 G v a) (L ++ b' :: R) := hpb_eq ▸ hpb_path.2.2
  -- Lift all lists to V
  let lift : List (VDel2 v a) → List V := List.map Subtype.val
  have hlift_path : ∀ q : List (VDel2 v a), IsPath (inducedDel2 G v a) q → IsPath G (lift q) := by
    intro q ⟨hne, hnd, hch⟩
    refine ⟨fun h => hne (List.map_eq_nil_iff.mp h), nodup_map_of_inj (fun _ _ h => Subtype.ext h) hnd, ?_⟩
    clear hne hnd
    induction q with
    | nil => trivial
    | cons x rest ih =>
      cases rest with
      | nil => trivial
      | cons y ys => exact ⟨hch.1, ih hch.2⟩
  have hlift_ch : ∀ q : List (VDel2 v a), AdjChain (inducedDel2 G v a) q → AdjChain G (lift q) := by
    intro q hch
    induction q with
    | nil => trivial
    | cons x rest ih =>
      cases rest with
      | nil => trivial
      | cons y ys => exact ⟨hch.1, ih hch.2⟩
  have hlift_nd : ∀ q : List (VDel2 v a), q.Nodup → (lift q).Nodup :=
    fun _ h => nodup_map_of_inj (fun _ _ heq => Subtype.ext heq) h
  have hnot_va : ∀ q : List (VDel2 v a), v ∉ lift q ∧ a ∉ lift q := by
    intro q
    constructor <;> (intro h; rcases List.mem_map.mp h with ⟨z, _, hz⟩; first | exact z.property.1 hz | exact z.property.2 hz)
  have hva_adj : G.Adj v a := (hv_nbr a).mpr (Or.inl rfl)
  have hvb_adj : G.Adj v b := (hv_nbr b).mpr (Or.inr rfl)
  -- Helper: given a valid replacement path `pnew` for `pb` covering `lift pb ∪ {v, a}` and only using `lift pb ∪ {v, a}`
  have finish : ∀ pnew : List V,
      IsPath G pnew →
      (∀ x, x ∈ pnew ↔ x ∈ lift pb ∨ x = v ∨ x = a) →
      ∃ P : List (List V), IsPathCover G P ∧ P.length = P₁.length := by
    intro pnew hpnew hmem_eq
    let P := Q₁.map lift ++ pnew :: Q₂.map lift
    refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- All paths valid
      intro q hq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq1 | rfl | hq2
      · rcases List.mem_map.mp hq1 with ⟨r, hr, rfl⟩
        exact hlift_path r (hpaths r (by rw [hP₁_eq]; simp [hr]))
      · exact hpnew
      · rcases List.mem_map.mp hq2 with ⟨r, hr, rfl⟩
        exact hlift_path r (hpaths r (by rw [hP₁_eq]; simp [hr]))
    · -- PairwiseDisjoint
      have hpd_map : PairwiseDisjoint (Q₁.map lift ++ lift pb :: Q₂.map lift) := by
        have hpd' : PairwiseDisjoint (P₁.map lift) := by
          clear hP₁_eq hpb_in hb_in_pb hpb_eq hpb_path hpb_nd hpb_ch hpaths hcov pnew hpnew hmem_eq P
          induction P₁ with
          | nil => trivial
          | cons r rs ih =>
            simp only [List.map_cons, PairwiseDisjoint] at hpd ⊢
            refine ⟨?_, ih hpd.2⟩
            intro q hq x hxr hxq
            rcases List.mem_map.mp hq with ⟨r', hr', rfl⟩
            rcases List.mem_map.mp hxr with ⟨u, hur, rfl⟩
            rcases List.mem_map.mp hxq with ⟨w, hwr', huw⟩
            have : u = w := Subtype.ext huw.symm
            exact hpd.1 r' hr' u hur (this ▸ hwr')
        simpa [hP₁_eq] using hpd'
      apply pairwiseDisjoint_replace hpd_map
      intro q hq x hxpnew hxq
      rcases (hmem_eq x).mp hxpnew with hxpb | rfl | rfl
      · -- x ∈ lift pb and x ∈ q (with q ∈ Q₁.map lift ∨ Q₂.map lift): contradicts hpd_map!
        rw [pairwiseDisjoint_append] at hpd_map
        rcases hq with hq1 | hq2
        · exact hpd_map.2.2 q hq1 (lift pb) (List.mem_cons_self ..) x hxq hxpb
        · exact hpd_map.2.1.1 q hq2 x hxpb hxq
      · rcases hq with hq1 | hq2
        · rcases List.mem_map.mp hq1 with ⟨r, _, rfl⟩; exact (hnot_va r).1 hxq
        · rcases List.mem_map.mp hq2 with ⟨r, _, rfl⟩; exact (hnot_va r).1 hxq
      · rcases hq with hq1 | hq2
        · rcases List.mem_map.mp hq1 with ⟨r, _, rfl⟩; exact (hnot_va r).2 hxq
        · rcases List.mem_map.mp hq2 with ⟨r, _, rfl⟩; exact (hnot_va r).2 hxq
    · -- Covers every vertex in V
      intro u
      by_cases huv : u = v
      · exact ⟨pnew, by simp [P], (hmem_eq u).mpr (Or.inr (Or.inl huv))⟩
      · by_cases hua : u = a
        · exact ⟨pnew, by simp [P], (hmem_eq u).mpr (Or.inr (Or.inr hua))⟩
        · obtain ⟨r, hr_in, hu_in⟩ := hcov ⟨u, huv, hua⟩
          rw [hP₁_eq, List.mem_append, List.mem_cons] at hr_in
          rcases hr_in with hr1 | rfl | hr2
          · exact ⟨lift r, by simp [P]; left; exact ⟨r, hr1, rfl⟩,
                   List.mem_map_of_mem (f := Subtype.val) hu_in⟩
          · exact ⟨pnew, by simp [P],
                   (hmem_eq u).mpr (Or.inl (List.mem_map_of_mem (f := Subtype.val) hu_in))⟩
          · exact ⟨lift r, by simp [P]; right; right; exact ⟨r, hr2, rfl⟩,
                   List.mem_map_of_mem (f := Subtype.val) hu_in⟩
    · simp [P, hP₁_eq]
  -- Now construct `pnew` by splitting on whether L and R are empty!
  have hL_ch : AdjChain G (lift L) := hlift_ch L (adjChain_of_append_left hpb_ch)
  have hbR_ch : AdjChain G (b :: lift R) := by
    have := hlift_ch (b' :: R) (adjChain_of_append_right hpb_ch)
    simpa [lift, b'] using this
  have hR_ch : AdjChain G (lift R) := by
    cases hR : R with
    | nil => trivial
    | cons r rs =>
      rw [hR] at hbR_ch
      exact hbR_ch.2
  have hLR_nd : (lift L ++ b :: lift R).Nodup := by
    have := hlift_nd (L ++ b' :: R) hpb_nd
    simpa [lift, b'] using this
  cases hL : L with
  | nil =>
    -- L = []: pnew = a :: v :: b :: lift R
    apply finish (a :: v :: b :: lift R)
    · refine ⟨by simp, ?_, ?_⟩
      · rw [hL] at hLR_nd
        simp only [lift, List.map_nil, List.nil_append] at hLR_nd
        simp only [List.nodup_cons, List.mem_cons, not_or]
        have hnotR := hnot_va R
        exact ⟨⟨hva.symm, hab, hnotR.2⟩, ⟨hvb, hnotR.1⟩, List.nodup_cons.mp hLR_nd⟩
      · exact ⟨G.symm hva_adj, hvb_adj, hbR_ch⟩
    · intro x
      simp only [hpb_eq, hL, List.nil_append, lift, List.map_cons, b', List.mem_cons]
      grind
  | cons l0 ls =>
    cases hR : R with
    | nil =>
      -- R = []: pnew = lift L ++ [b, v, a]
      apply finish (lift L ++ [b, v, a])
      · refine ⟨by simp, ?_, ?_⟩
        · rw [hR] at hLR_nd
          have hnotL := hnot_va L
          rw [List.nodup_append] at hLR_nd ⊢
          refine ⟨hLR_nd.1, ?_, ?_⟩
          · simp [hvb.symm, hab.symm, hva]
          · intro x hxL y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl
            · exact hLR_nd.2.2 x hxL y (List.mem_cons_self ..)
            · intro h; subst h; exact hnotL.1 hxL
            · intro h; subst h; exact hnotL.2 hxL
        · have hLb_ch : AdjChain G (lift L ++ [b]) := by
            rw [hR] at hpb_ch
            have := hlift_ch (L ++ [b']) hpb_ch
            simpa [lift, b'] using this
          have hneL : lift L ≠ [] := by simp [lift, hL]
          have hlast_adj : G.Adj ((lift L).getLast hneL) b := by
            have hlen : (lift L).length ≥ 1 := by simp [lift, hL]
            have h1 := adjChain_getElem hLb_ch ((lift L).length - 1) (by simp; omega)
            have hi1 : (lift L ++ [b])[(lift L).length - 1]'(by simp; omega) = (lift L).getLast hneL := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
            have hi2 : (lift L ++ [b])[(lift L).length - 1 + 1]'(by simp; omega) = b := by
              have : (lift L).length - 1 + 1 = (lift L).length := by omega
              simp [this]
            rwa [hi1, hi2] at h1
          exact adjChain_append hL_ch ⟨G.symm hvb_adj, hva_adj, trivial⟩
            (fun h1 _ => by simpa using hlast_adj)
      · intro x
        simp only [hpb_eq, hR, lift, List.map_append, List.map_cons, List.map_nil, b',
                   List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        grind
    | cons y ys =>
      -- Both L and R nonempty! Extract last element x of L and head y of R
      have hneL : L ≠ [] := by simp [hL]
      let x' := L.getLast hneL
      have hxb_adj : G.Adj x'.val b := by
        have hLb : AdjChain G (lift L ++ b :: lift R) := by
          have := hlift_ch (L ++ b' :: R) hpb_ch
          simpa [lift, b'] using this
        have hlenL : 1 ≤ (lift L).length := by simp [lift, hL]
        have h1 := adjChain_getElem hLb ((lift L).length - 1) (by simp; omega)
        have hi1 : (lift L ++ b :: lift R)[(lift L).length - 1]'(by simp; omega) = x'.val := by
          rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem (by simp [lift, hL])]
          exact List.getLast_map (f := Subtype.val) (by simp [hL])
        have hi2 : (lift L ++ b :: lift R)[(lift L).length - 1 + 1]'(by simp; omega) = b := by
          have : (lift L).length - 1 + 1 = (lift L).length := by omega
          simp [this]
        rwa [hi1, hi2] at h1
      have hby_adj : G.Adj b y.val := by
        rw [hR] at hbR_ch
        exact hbR_ch.1
      have hxy_ne : x'.val ≠ y.val := by
        rw [hR, List.nodup_append] at hLR_nd
        have hxmem : x'.val ∈ lift L := List.mem_map_of_mem (List.getLast_mem hneL)
        have hymem : y.val ∈ b :: lift (y :: ys) := by simp [lift]
        exact hLR_nd.2.2 x'.val hxmem y.val hymem
      -- Apply almost-dominance: G.Adj a x' ∨ G.Adj a y!
      rcases hb_almost x'.val y.val hxy_ne x'.property.1 x'.property.2
          y.property.1 y.property.2 (G.symm hxb_adj) hby_adj with hax | hay
      · -- Case 1: a ~ x', replace L ++ [b] ++ R by lift L ++ [a, v, b] ++ lift R!
        apply finish (lift L ++ [a, v, b] ++ lift R)
        · refine ⟨by simp, ?_, ?_⟩
          · -- Nodup
            have hnotL := hnot_va L
            have hnotR := hnot_va R
            rw [List.append_assoc, List.nodup_append]
            rw [List.nodup_append] at hLR_nd
            refine ⟨hLR_nd.1, ?_, ?_⟩
            · dsimp only [List.cons_append, List.nil_append]
              simp only [List.nodup_cons, List.mem_cons, not_or]
              refine ⟨⟨hva.symm, hab, hnotR.2⟩, ⟨hvb, hnotR.1⟩, List.nodup_cons.mp hLR_nd.2.1⟩
            · intro z hzL w hw
              rcases List.mem_cons.mp hw with rfl | hw1
              · intro h; subst h; exact hnotL.2 hzL
              · rcases List.mem_cons.mp hw1 with rfl | hw2
                · intro h; subst h; exact hnotL.1 hzL
                · exact hLR_nd.2.2 z hzL w hw2
          · -- AdjChain
            rw [List.append_assoc]
            refine adjChain_append hL_ch ⟨G.symm hva_adj, hvb_adj, hbR_ch⟩ ?_
            intro h1 _
            have hlast : (lift L).getLast h1 = x'.val := List.getLast_map (f := Subtype.val) h1
            rw [hlast]; exact G.symm hax
        · intro z
          simp only [hpb_eq, lift, List.map_append, List.map_cons, b',
                     List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          grind
      · -- Case 2: a ~ y, replace L ++ [b] ++ R by lift L ++ [b, v, a] ++ lift R!
        apply finish (lift L ++ [b, v, a] ++ lift R)
        · refine ⟨by simp, ?_, ?_⟩
          · have hnotL := hnot_va L
            have hnotR := hnot_va R
            rw [List.append_assoc, List.nodup_append]
            rw [List.nodup_append] at hLR_nd
            refine ⟨hLR_nd.1, ?_, ?_⟩
            · dsimp only [List.cons_append, List.nil_append]
              simp only [List.nodup_cons, List.mem_cons, not_or]
              have hR_nd : (lift R).Nodup := (List.nodup_cons.mp hLR_nd.2.1).2
              have hb_notR : b ∉ lift R := (List.nodup_cons.mp hLR_nd.2.1).1
              refine ⟨⟨hvb.symm, hab.symm, hb_notR⟩, ⟨hva, hnotR.1⟩, ⟨hnotR.2, hR_nd⟩⟩
            · intro z hzL w hw
              rcases List.mem_cons.mp hw with rfl | hw1
              · exact hLR_nd.2.2 z hzL w (List.mem_cons_self ..)
              · rcases List.mem_cons.mp hw1 with rfl | hw2
                · intro h; subst h; exact hnotL.1 hzL
                · rcases List.mem_cons.mp hw2 with rfl | hwR
                  · intro h; subst h; exact hnotL.2 hzL
                  · exact hLR_nd.2.2 z hzL w (List.mem_cons_of_mem b hwR)
          · -- AdjChain
            have hch_mid : AdjChain G (b :: v :: a :: lift R) := by
              refine ⟨G.symm hvb_adj, hva_adj, ?_⟩
              rw [hR] at hR_ch ⊢
              exact ⟨hay, hR_ch⟩
            rw [List.append_assoc]
            refine adjChain_append hL_ch hch_mid ?_
            intro h1 _
            have hlast : (lift L).getLast h1 = x'.val := List.getLast_map (f := Subtype.val) h1
            rw [hlast]; exact hxb_adj
        · intro z
          simp only [hpb_eq, lift, List.map_append, List.map_cons, b',
                     List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          grind

theorem almost_dominated_deg2_conjecture40_step
    {p₁ b₁ f₁ p b_sz f : Nat}
    (hih : p₁ + b₁ + 1 ≤ 2 * f₁)
    (hp : p ≤ p₁) (hb : b_sz ≤ b₁ + 2) (hf : f₁ + 1 ≤ f) :
    p + b_sz + 1 ≤ 2 * f := by
  omega

end TheoremDPlus

/-! ============================================================================
    THEOREM F: Hamiltonian Tight-Hall Module Contraction (Bipartite R2.H1)
    ============================================================================
    Let G be a bipartite graph with 2-coloring `col : V → Bool`, t ≥ 2, and
    injective maps `a u : Fin t → V` such that:
      - `col (a i) = false` and `col (u i) = true` for all i,
      - `G.Adj (a i) (u i)` and `G.Adj (u i) (a ⟨(i.val + 1) % t, _⟩)` for all i
        (i.e. `a_0 - u_0 - a_1 - u_1 - ... - a_{t-1} - u_{t-1} - a_0` is a Hamiltonian
        cycle of G[S ∪ T]),
      - `∀ i x, G.Adj (u i) x → ∃ j, x = a j` (i.e. N_G(S) ⊆ T).
    Contract T into a single vertex `none` and delete S, obtaining `G''` on
    `VContract = Option {x : V // (∀ i, x ≠ a i) ∧ (∀ i, x ≠ u i)}`. Then:
      1. `G.Connected → G''.Connected`
      2. `G''.IsBipartite`
      3. `f(G) ≥ f(G'') + t`
      4. `p(G) ≤ p(G'') + 1`
      5. Conjecture-40 slack is preserved:
           `p'' + (n - (2*t - 1)) + 1 ≤ 2 * f'' → p + n + 1 ≤ 2 * f`.
-/

section TheoremF

variable {V : Type} {t : Nat} (G : SimpleGraph V) (a u : Fin t → V)

/-- Vertices outside S ∪ T, plus `none` representing the contracted set T. -/
abbrev VRest (a u : Fin t → V) := { x : V // (∀ i : Fin t, x ≠ a i) ∧ (∀ i : Fin t, x ≠ u i) }
abbrev VContract (a u : Fin t → V) := Option (VRest a u)

def contractedGraph (G : SimpleGraph V) (a u : Fin t → V) : SimpleGraph (VContract a u) where
  Adj x y := match x, y with
    | none, none => False
    | none, some y' => ∃ i : Fin t, G.Adj (a i) y'.val
    | some x', none => ∃ i : Fin t, G.Adj x'.val (a i)
    | some x', some y' => G.Adj x'.val y'.val
  symm := by
    intro x y h
    cases x <;> cases y
    · exact h
    · rcases h with ⟨i, hi⟩; exact ⟨i, G.symm hi⟩
    · rcases h with ⟨i, hi⟩; exact ⟨i, G.symm hi⟩
    · exact G.symm h
  loopless := by
    intro x
    cases x with
    | none => exact id
    | some x' => exact G.loopless x'.val

theorem hamiltonian_hall_module_bipartite
    (col : V → Bool) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (ha_col : ∀ i : Fin t, col (a i) = false) :
    (contractedGraph G a u).IsBipartite := by
  refine ⟨fun x => match x with | none => false | some x' => col x'.val, ?_⟩
  intro x y hxy
  cases x <;> cases y
  · exact False.elim hxy
  · rcases hxy with ⟨i, hi⟩
    have h := hcol (a i) _ hi
    rw [ha_col i] at h
    exact h
  · rcases hxy with ⟨i, hi⟩
    have h := hcol _ (a i) hi
    rw [ha_col i] at h
    exact h
  · exact hcol _ _ hxy

theorem hamiltonian_hall_module_connected [DecidableEq V]
    (ht : 0 < t)
    (hu_nbr : ∀ (i : Fin t) (x : V), G.Adj (u i) x → ∃ j : Fin t, x = a j)
    (hconn : G.Connected) :
    (contractedGraph G a u).Connected := by
  haveI : ∀ x : V, Decidable ((∀ i : Fin t, x ≠ a i) ∧ (∀ i : Fin t, x ≠ u i)) :=
    fun _ => Classical.propDecidable _
  let ψ : V → VContract a u := fun x =>
    if hx : (∀ i : Fin t, x ≠ a i) ∧ (∀ i : Fin t, x ≠ u i) then some ⟨x, hx⟩ else none
  have hψ_some : ∀ x' : VRest a u, ψ x'.val = some x' := by
    intro x'; simp [ψ, x'.property]
  have hψ_a0 : ψ (a ⟨0, ht⟩) = none := by
    simp only [ψ]
    split
    · next h => exact False.elim (h.1 ⟨0, ht⟩ rfl)
    · rfl
  have hstep : ∀ x y : V, G.Adj x y → ψ x = ψ y ∨ (contractedGraph G a u).Adj (ψ x) (ψ y) := by
    intro x y hxy
    simp only [ψ]
    split <;> split
    · next hx hy => exact Or.inr hxy
    · next hx hy =>
      -- x ∈ VRest, y ∈ S ∪ T. y cannot be in S since N(S) ⊆ T and x ∉ T!
      have hy_a : ∃ i : Fin t, y = a i := by
        apply Classical.byContradiction
        intro hno
        have h1 : ∀ i : Fin t, y ≠ a i := fun i h => hno ⟨i, h⟩
        have h2 : ¬ ∀ i : Fin t, y ≠ u i := fun h2 => hy ⟨h1, h2⟩
        have hu_ex : ∃ i : Fin t, y = u i := by
          apply Classical.byContradiction
          intro hno2; exact h2 (fun i h => hno2 ⟨i, h⟩)
        rcases hu_ex with ⟨i, rfl⟩
        rcases hu_nbr i x (G.symm hxy) with ⟨j, rfl⟩
        exact hx.1 j rfl
      rcases hy_a with ⟨i, rfl⟩
      exact Or.inr ⟨i, hxy⟩
    · next hx hy =>
      have hx_a : ∃ i : Fin t, x = a i := by
        apply Classical.byContradiction
        intro hno
        have h1 : ∀ i : Fin t, x ≠ a i := fun i h => hno ⟨i, h⟩
        have h2 : ¬ ∀ i : Fin t, x ≠ u i := fun h2 => hx ⟨h1, h2⟩
        have hu_ex : ∃ i : Fin t, x = u i := by
          apply Classical.byContradiction
          intro hno2; exact h2 (fun i h => hno2 ⟨i, h⟩)
        rcases hu_ex with ⟨i, rfl⟩
        rcases hu_nbr i y hxy with ⟨j, rfl⟩
        exact hy.1 j rfl
      rcases hx_a with ⟨i, rfl⟩
      exact Or.inr ⟨i, hxy⟩
    · exact Or.inl rfl
  intro x y
  cases x <;> cases y
  · exact Reachable.refl none
  · next y' =>
    have hr := reachable_of_map ψ hstep (hconn (a ⟨0, ht⟩) y'.val)
    rwa [hψ_a0, hψ_some y'] at hr
  · next x' =>
    have hr := reachable_of_map ψ hstep (hconn x'.val (a ⟨0, ht⟩))
    rwa [hψ_some x', hψ_a0] at hr
  · next x' y' =>
    have hr := reachable_of_map ψ hstep (hconn x'.val y'.val)
    rwa [hψ_some x', hψ_some y'] at hr

/-- Auxiliary list of all `u i` for `i : Fin t`. -/
def listFinAux (f : Fin t → V) (ht : 0 < t) : (k : Nat) → k ≤ t → List V
  | 0, _ => []
  | k + 1, hk => f ⟨k, by omega⟩ :: listFinAux f ht k (by omega)

theorem listFinAux_length (f : Fin t → V) (ht : 0 < t) (k : Nat) (hk : k ≤ t) :
    (listFinAux f ht k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [listFinAux, ih]

theorem mem_listFinAux (f : Fin t → V) (ht : 0 < t) (k : Nat) (hk : k ≤ t) (x : V) :
    x ∈ listFinAux f ht k hk ↔ ∃ (i : Fin t), i.val < k ∧ x = f i := by
  induction k with
  | zero => simp [listFinAux]
  | succ k ih =>
    simp only [listFinAux, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hik : i.val = k
      · left; congr 1; exact Fin.ext hik
      · right; exact ⟨i, by omega, rfl⟩

theorem listFinAux_nodup (f : Fin t → V) (ht : 0 < t)
    (hinj : ∀ i j : Fin t, f i = f j → i = j) (k : Nat) (hk : k ≤ t) :
    (listFinAux f ht k hk).Nodup := by
  induction k with
  | zero => simp [listFinAux]
  | succ k ih =>
    rw [listFinAux, List.nodup_cons]
    refine ⟨?_, ih (by omega)⟩
    intro hmem
    rcases (mem_listFinAux f ht k (by omega) _).mp hmem with ⟨i, hi, heq⟩
    have hval := congrArg Fin.val (hinj ⟨k, by omega⟩ i heq)
    dsimp at hval
    omega

/-- Lifting any induced forest `F''` of `G''` to an induced forest `F` of `G` of size `|F''| + t`. -/
theorem hamiltonian_hall_module_forest_lift [DecidableEq V]
    (ht : 0 < t)
    (hu_inj : ∀ i j : Fin t, u i = u j → i = j)
    (hdisj_au : ∀ i j : Fin t, a i ≠ u j)
    (hu_nbr : ∀ (i : Fin t) (x : V), G.Adj (u i) x → ∃ j : Fin t, x = a j)
    (F'' : List (VContract a u)) (hF'' : IsInducedForest (contractedGraph G a u) F'') :
    ∃ F : List V, IsInducedForest G F ∧ F.length = F''.length + t := by
  let Slist : List V := listFinAux u ht t (Nat.le_refl t)
  have hS_len : Slist.length = t := listFinAux_length u ht t (Nat.le_refl t)
  have hS_nd : Slist.Nodup := listFinAux_nodup u ht hu_inj t (Nat.le_refl t)
  have hS_mem : ∀ x, x ∈ Slist ↔ ∃ i : Fin t, x = u i := by
    intro x; rw [mem_listFinAux]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  let a0 : V := a ⟨0, ht⟩
  let toV : VContract a u → V
    | none => a0
    | some x' => x'.val
  have htoV_inj : ∀ x y : VContract a u, toV x = toV y → x = y := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · next y' => exact False.elim (y'.property.1 ⟨0, ht⟩ hxy.symm)
    · next x' => exact False.elim (x'.property.1 ⟨0, ht⟩ hxy)
    · next x' y' => exact congrArg some (Subtype.ext hxy)
  let base : List V := F''.map toV
  have hbase_nd : base.Nodup := nodup_map_of_inj htoV_inj hF''.1
  have hbase_disj_S : ∀ x ∈ base, x ∉ Slist := by
    intro x hx hxS
    rcases List.mem_map.mp hx with ⟨z, _, rfl⟩
    rcases (hS_mem _).mp hxS with ⟨i, hi⟩
    cases z with
    | none => exact hdisj_au ⟨0, ht⟩ i hi
    | some z' => exact z'.property.2 i hi
  let F : List V := base ++ Slist
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · -- F.Nodup
    rw [List.nodup_append]
    exact ⟨hbase_nd, hS_nd, fun x hx y hy hxy => hbase_disj_S x hx (hxy ▸ hy)⟩
  · -- No cycle in F
    intro c hsub hc
    -- No vertex of Slist can lie on c (every u i has only a0 as possible neighbor in F!)
    have hnoS : ∀ x ∈ c, x ∉ Slist := by
      intro x hxc hxS
      rcases (hS_mem x).mp hxS with ⟨i, rfl⟩
      have hnot : u i ∉ c := by
        apply not_mem_cycle_of_at_most_one_neighbor hc hsub
        intro y hy z hz huy huz
        rcases hu_nbr i y huy with ⟨jy, rfl⟩
        rcases hu_nbr i z huz with ⟨jz, rfl⟩
        have hy_eq : a jy = a0 := by
          rcases List.mem_append.mp hy with hyb | hyS
          · rcases List.mem_map.mp hyb with ⟨w, _, hw⟩
            cases w with
            | none => exact hw.symm
            | some w' => exact False.elim (w'.property.1 jy hw)
          · rcases (hS_mem _).mp hyS with ⟨k, hk⟩
            exact False.elim (hdisj_au jy k hk)
        have hz_eq : a jz = a0 := by
          rcases List.mem_append.mp hz with hzb | hzS
          · rcases List.mem_map.mp hzb with ⟨w, _, hw⟩
            cases w with
            | none => exact hw.symm
            | some w' => exact False.elim (w'.property.1 jz hw)
          · rcases (hS_mem _).mp hzS with ⟨k, hk⟩
            exact False.elim (hdisj_au jz k hk)
        rw [hy_eq, hz_eq]
      exact hnot hxc
    -- Every vertex of c is in base = F''.map toV!
    have hc_in_base : ∀ x ∈ c, ∃ w ∈ F'', toV w = x := by
      intro x hxc
      rcases List.mem_append.mp (hsub x hxc) with hb | hS
      · exact List.mem_map.mp hb
      · exact False.elim (hnoS x hxc hS)
    -- Map c back into F'' via inverse of toV
    let inv : V → VContract a u := fun x =>
      if hx : ∃ w ∈ F'', toV w = x then Classical.choose hx else none
    have hinv_spec : ∀ x ∈ c, inv x ∈ F'' ∧ toV (inv x) = x := by
      intro x hxc
      have hex := hc_in_base x hxc
      dsimp only [inv]
      split
      · next h => exact Classical.choose_spec h
      · next h => exact False.elim (h hex)
    have hinv_hom : ∀ x y, x ∈ c → y ∈ c → G.Adj x y → (contractedGraph G a u).Adj (inv x) (inv y) := by
      intro x y hx hy hxy
      have hx_eq := (hinv_spec x hx).2
      have hy_eq := (hinv_spec y hy).2
      cases hix : inv x <;> cases hiy : inv y
      · rw [hix] at hx_eq; rw [hiy] at hy_eq
        simp [toV] at hx_eq hy_eq
        rw [← hx_eq, ← hy_eq] at hxy
        exact G.loopless a0 hxy
      · next y' =>
        rw [hix] at hx_eq; rw [hiy] at hy_eq
        simp [toV] at hx_eq hy_eq
        refine ⟨⟨0, ht⟩, ?_⟩
        change G.Adj a0 y'.val
        rwa [hx_eq, hy_eq]
      · next x' =>
        rw [hix] at hx_eq; rw [hiy] at hy_eq
        simp [toV] at hx_eq hy_eq
        refine ⟨⟨0, ht⟩, ?_⟩
        change G.Adj x'.val a0
        rwa [hx_eq, hy_eq]
      · next x' y' =>
        rw [hix] at hx_eq; rw [hiy] at hy_eq
        simp [toV] at hx_eq hy_eq
        change G.Adj x'.val y'.val
        rwa [hx_eq, hy_eq]
    -- Build cycle c.map inv in G'' inside F''
    have hcyc'' : IsCycle (contractedGraph G a u) (c.map inv) := by
      rcases hc with ⟨hge, hnd, hch, hcl⟩
      have hge' : 3 ≤ (c.map inv).length := by simpa using hge
      refine ⟨hge', ?_, ?_, ?_⟩
      · -- Nodup on c.map inv
        have hinj_c : ∀ x ∈ c, ∀ y ∈ c, inv x = inv y → x = y := by
          intro x hx y hy hEq
          rw [← (hinv_spec x hx).2, ← (hinv_spec y hy).2, hEq]
        clear hge hge' hch hcl hsub hnoS hc_in_base hinv_spec hinv_hom
        induction c with
        | nil => simp
        | cons x rest ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj_c a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
          have := hinj_c y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hyx
          exact hnd.1 (this ▸ hy)
      · -- AdjChain on c.map inv
        have hch_local : ∀ l : List V, (∀ z ∈ l, z ∈ c) → AdjChain G l → AdjChain (contractedGraph G a u) (l.map inv) := by
          intro l hl hcl'
          induction l with
          | nil => trivial
          | cons x rest ih =>
            cases rest with
            | nil => trivial
            | cons y ys =>
              refine ⟨hinv_hom x y (hl x (List.mem_cons_self ..)) (hl y (by simp)) hcl'.1,
                      ih (fun z hz => hl z (List.mem_cons_of_mem x hz)) hcl'.2⟩
        exact hch_local c (fun _ h => h) hch
      · -- Closing edge
        have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hne' : c.map inv ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [List.getLast_map hne', List.head_map hne']
        exact hinv_hom _ _ (List.getLast_mem hne) (List.head_mem hne) hcl
    apply hF''.2 (c.map inv) _ hcyc''
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
    exact (hinv_spec x hx).1
  · simp [F, base, hS_len]

/-- Cyclic Hamiltonian path of G[S ∪ T] starting at `a (cur % t)` of `k` pairs `(a_m, u_m)`. -/
def cycFromAux (a u : Fin t → V) (ht : 0 < t) (cur : Nat) : Nat → List V
  | 0 => []
  | k + 1 =>
    a ⟨cur % t, Nat.mod_lt _ ht⟩ :: u ⟨cur % t, Nat.mod_lt _ ht⟩ :: cycFromAux a u ht (cur + 1) k

theorem cycFromAux_length (a u : Fin t → V) (ht : 0 < t) (cur k : Nat) :
    (cycFromAux a u ht cur k).length = 2 * k := by
  induction k generalizing cur with
  | zero => rfl
  | succ k ih => simp [cycFromAux, ih]; omega

theorem cycFromAux_mem (a u : Fin t → V) (ht : 0 < t) (cur k : Nat) (x : V) :
    x ∈ cycFromAux a u ht cur k ↔
      ∃ m : Nat, m < k ∧
        (x = a ⟨(cur + m) % t, Nat.mod_lt _ ht⟩ ∨ x = u ⟨(cur + m) % t, Nat.mod_lt _ ht⟩) := by
  induction k generalizing cur with
  | zero => simp [cycFromAux]
  | succ k ih =>
    simp only [cycFromAux, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨m, hm, h⟩)
      · exact ⟨0, by omega, Or.inl (by simp)⟩
      · exact ⟨0, by omega, Or.inr (by simp)⟩
      · refine ⟨m + 1, by omega, ?_⟩
        have heq : cur + (m + 1) = cur + 1 + m := by omega
        simpa [heq] using h
    · rintro ⟨m, hm, h⟩
      cases m with
      | zero =>
        simp at h
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      | succ m' =>
        right; right
        refine ⟨m', by omega, ?_⟩
        have heq : cur + 1 + m' = cur + (m' + 1) := by omega
        simpa [heq] using h

theorem cycFromAux_nodup (a u : Fin t → V) (ht : 0 < t)
    (ha_inj : ∀ i j : Fin t, a i = a j → i = j)
    (hu_inj : ∀ i j : Fin t, u i = u j → i = j)
    (hdisj_au : ∀ i j : Fin t, a i ≠ u j)
    (cur k : Nat) (hk : k ≤ t) :
    (cycFromAux a u ht cur k).Nodup := by
  induction k generalizing cur with
  | zero => simp [cycFromAux]
  | succ k ih =>
    rw [cycFromAux, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ih (cur + 1) (by omega)⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨hdisj_au _ _, ?_⟩
      intro hmem
      rcases (cycFromAux_mem a u ht (cur + 1) k _).mp hmem with ⟨m, hm, h1 | h2⟩
      · have hmod := congrArg Fin.val (ha_inj _ _ h1)
        dsimp at hmod
        -- cur % t = (cur + 1 + m) % t with m < k < t is impossible!
        have h1lt : 1 + m < t := by omega
        have hsub : (cur + (1 + m)) % t = cur % t := by
          have : cur + (1 + m) = cur + 1 + m := by omega
          rw [this, ← hmod]
        have hdiv : t ∣ (1 + m) := by
          have hrem : (cur % t + (1 + m)) % t = cur % t := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            exact hsub
          have hlt : cur % t < t := Nat.mod_lt _ ht
          by_cases hsum : cur % t + (1 + m) < t
          · rw [Nat.mod_eq_of_lt hsum] at hrem; omega
          · have hlt2 : cur % t + (1 + m) - t < t := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hrem
            omega
        have hle := Nat.le_of_dvd (by omega) hdiv
        omega
      · exact hdisj_au _ _ h2
    · intro hmem
      rcases (cycFromAux_mem a u ht (cur + 1) k _).mp hmem with ⟨m, hm, h1 | h2⟩
      · exact hdisj_au _ _ h1.symm
      · have hmod := congrArg Fin.val (hu_inj _ _ h2)
        dsimp at hmod
        have h1lt : 1 + m < t := by omega
        have hsub : (cur + (1 + m)) % t = cur % t := by
          have : cur + (1 + m) = cur + 1 + m := by omega
          rw [this, ← hmod]
        have hrem : (cur % t + (1 + m)) % t = cur % t := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact hsub
        have hlt : cur % t < t := Nat.mod_lt _ ht
        by_cases hsum : cur % t + (1 + m) < t
        · rw [Nat.mod_eq_of_lt hsum] at hrem; omega
        · have hlt2 : cur % t + (1 + m) - t < t := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hrem
          omega

theorem cycFromAux_adjChain (ht : 0 < t)
    (hcyc1 : ∀ i : Fin t, G.Adj (a i) (u i))
    (hcyc2 : ∀ i : Fin t, G.Adj (u i) (a ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩))
    (cur k : Nat) :
    AdjChain G (cycFromAux a u ht cur k) := by
  induction k generalizing cur with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero =>
      exact ⟨hcyc1 _, trivial⟩
    | succ k' =>
      refine ⟨hcyc1 _, ?_, ih (cur + 1)⟩
      have hmod : (cur % t + 1) % t = (cur + 1) % t := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have := hcyc2 ⟨cur % t, Nat.mod_lt _ ht⟩
      simpa [hmod] using this

theorem cycFromAux_getElem_even (a u : Fin t → V) (ht : 0 < t) (cur k d : Nat) (hd : d < k) :
    (cycFromAux a u ht cur k)[2 * d]'(by rw [cycFromAux_length]; omega) =
      a ⟨(cur + d) % t, Nat.mod_lt _ ht⟩ := by
  induction d generalizing cur k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => simp [cycFromAux]
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k' =>
      have h1 := ih (cur + 1) k' (by omega)
      have heq : cur + 1 + d = cur + (d + 1) := by omega
      simpa [cycFromAux, Nat.mul_succ, heq] using h1

theorem cycFromAux_mem_full (a u : Fin t → V) (ht : 0 < t) (cur : Nat) (x : V) :
    x ∈ cycFromAux a u ht cur t ↔ (∃ i : Fin t, x = a i) ∨ (∃ i : Fin t, x = u i) := by
  rw [cycFromAux_mem]
  constructor
  · rintro ⟨m, _, rfl | rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · let m := (i.val + t - cur % t) % t
      refine ⟨m, Nat.mod_lt _ ht, Or.inl ?_⟩
      congr 1; apply Fin.ext; dsimp [m]
      have h1 : cur % t < t := Nat.mod_lt _ ht
      have h2 : (cur + (i.val + t - cur % t) % t) % t = (cur % t + (i.val + t - cur % t)) % t := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h2, show cur % t + (i.val + t - cur % t) = i.val + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]
    · let m := (i.val + t - cur % t) % t
      refine ⟨m, Nat.mod_lt _ ht, Or.inr ?_⟩
      congr 1; apply Fin.ext; dsimp [m]
      have h1 : cur % t < t := Nat.mod_lt _ ht
      have h2 : (cur + (i.val + t - cur % t) % t) % t = (cur % t + (i.val + t - cur % t)) % t := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h2, show cur % t + (i.val + t - cur % t) = i.val + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]

/-- Lifting any path cover `P''` of `G''` to a path cover `P` of `G` of size `≤ P''.length + 1`. -/
theorem hamiltonian_hall_module_pathCover_lift
    (ht : 2 ≤ t)
    (ha_inj : ∀ i j : Fin t, a i = a j → i = j)
    (hu_inj : ∀ i j : Fin t, u i = u j → i = j)
    (hdisj_au : ∀ i j : Fin t, a i ≠ u j)
    (hcyc1 : ∀ i : Fin t, G.Adj (a i) (u i))
    (hcyc2 : ∀ i : Fin t, G.Adj (u i) (a ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩))
    (P'' : List (List (VContract a u))) (hP'' : IsPathCover (contractedGraph G a u) P'') :
    ∃ P : List (List V), IsPathCover G P ∧ P.length ≤ P''.length + 1 := by
  have ht0 : 0 < t := by omega
  rcases hP'' with ⟨hpaths, hpd, hcov⟩
  obtain ⟨pw, hpw_in, hw_in_pw⟩ := hcov none
  obtain ⟨Q₁, Q₂, hP''_eq⟩ := list_split_at_mem hpw_in
  obtain ⟨L, R, hpw_eq⟩ := list_split_at_mem hw_in_pw
  have hpw_path : IsPath (contractedGraph G a u) pw := hpaths pw hpw_in
  have hpw_nd : (L ++ none :: R).Nodup := hpw_eq ▸ hpw_path.2.1
  have hpw_ch : AdjChain (contractedGraph G a u) (L ++ none :: R) := hpw_eq ▸ hpw_path.2.2
  -- Extract V-lists for all paths not containing `none` (and for L, R)
  have hnone_not_L : none ∉ L := by
    rw [List.nodup_append] at hpw_nd
    intro h; exact hpw_nd.2.2 none h none (List.mem_cons_self ..) rfl
  have hnone_not_R : none ∉ R := by
    rw [List.nodup_append] at hpw_nd
    exact (List.nodup_cons.mp hpw_nd.2.1).1
  let unopt : List (VContract a u) → List V := List.filterMap (Option.map Subtype.val)
  have hunopt_mem : ∀ (q : List (VContract a u)) (x : V),
      x ∈ unopt q ↔ ∃ x' : VRest a u, some x' ∈ q ∧ x'.val = x := by
    intro q x
    simp only [unopt, List.mem_filterMap]
    constructor
    · rintro ⟨w, hw, hopt⟩
      cases w with
      | none => simp at hopt
      | some x' => simp at hopt; exact ⟨x', hw, hopt⟩
    · rintro ⟨x', hx', rfl⟩
      exact ⟨some x', hx', rfl⟩
  have hunopt_not_ST : ∀ (q : List (VContract a u)) (x : V), x ∈ unopt q →
      (∀ i : Fin t, x ≠ a i) ∧ (∀ i : Fin t, x ≠ u i) := by
    intro q x hx
    rcases (hunopt_mem q x).mp hx with ⟨x', _, rfl⟩
    exact x'.property
  have hunopt_nd : ∀ (q : List (VContract a u)), q.Nodup → (unopt q).Nodup := by
    intro q hnd
    induction q with
    | nil => simp [unopt]
    | cons w ws ih =>
      rw [List.nodup_cons] at hnd
      cases w with
      | none => simpa [unopt] using ih hnd.2
      | some x' =>
        simp only [unopt, List.filterMap_cons, Option.map_some, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        rcases (hunopt_mem ws x'.val).mp hmem with ⟨y', hy', hyx⟩
        exact hnd.1 (Subtype.ext hyx ▸ hy')
  have hunopt_ch : ∀ (q : List (VContract a u)), none ∉ q →
      AdjChain (contractedGraph G a u) q → AdjChain G (unopt q) := by
    intro q hno hch
    induction q with
    | nil => trivial
    | cons w rest ih =>
      cases w with
      | none => exact False.elim (hno (List.mem_cons_self ..))
      | some x' =>
        cases rest with
        | nil => simp [unopt, AdjChain]
        | cons w2 ws =>
          cases w2 with
          | none => exact False.elim (hno (by simp))
          | some y' =>
            simp only [unopt, List.filterMap_cons, Option.map_some]
            exact ⟨hch.1, ih (fun h => hno (List.mem_cons_of_mem _ h)) hch.2⟩
  have hunopt_ne : ∀ (q : List (VContract a u)), q ≠ [] → none ∉ q → unopt q ≠ [] := by
    intro q hne hno
    cases q with
    | nil => exact False.elim (hne rfl)
    | cons w ws =>
      cases w with
      | none => exact False.elim (hno (List.mem_cons_self ..))
      | some x' => simp [unopt]
  have hQ_none : ∀ q, (q ∈ Q₁ ∨ q ∈ Q₂) → none ∉ q := by
    intro q hq hmem
    have hpd' := hpd
    rw [hP''_eq, pairwiseDisjoint_append] at hpd'
    rcases hq with hq1 | hq2
    · exact hpd'.2.2 q hq1 pw (List.mem_cons_self ..) none hmem hw_in_pw
    · exact hpd'.2.1.1 q hq2 none hw_in_pw hmem
  have hpd_Q : PairwiseDisjoint (Q₁.map unopt ++ Q₂.map unopt) := by
    have hpd_all : PairwiseDisjoint (P''.map unopt) := by
      clear hP''_eq hpw_in hw_in_pw hpw_eq hpw_path hpw_nd hpw_ch hpaths hcov hnone_not_L hnone_not_R hQ_none
      induction P'' with
      | nil => trivial
      | cons r rs ih =>
        simp only [List.map_cons, PairwiseDisjoint] at hpd ⊢
        refine ⟨?_, ih hpd.2⟩
        intro q hq x hxr hxq
        rcases List.mem_map.mp hq with ⟨r', hr', rfl⟩
        rcases (hunopt_mem r x).mp hxr with ⟨x', hx'r, rfl⟩
        rcases (hunopt_mem r' x'.val).mp hxq with ⟨y', hy'r', hyx⟩
        exact hpd.1 r' hr' (some x') hx'r (congrArg some (Subtype.ext hyx) ▸ hy'r')
    rw [hP''_eq, List.map_append, List.map_cons, pairwiseDisjoint_append] at hpd_all
    rw [pairwiseDisjoint_append]
    exact ⟨hpd_all.1, hpd_all.2.1.2, fun p hp q hq => hpd_all.2.2 p hp q (List.mem_cons_of_mem _ hq)⟩
  have hdisj_LR_Q : ∀ q, (q ∈ Q₁ ∨ q ∈ Q₂) → ∀ x, (x ∈ unopt L ∨ x ∈ unopt R) → x ∉ unopt q := by
    intro q hq x hx hxuq
    have hxpw : ∃ x' : VRest a u, some x' ∈ pw ∧ x'.val = x := by
      rcases hx with hxL | hxR
      · rcases (hunopt_mem L x).mp hxL with ⟨x', hx', rfl⟩
        exact ⟨x', by rw [hpw_eq]; simp [hx'], rfl⟩
      · rcases (hunopt_mem R x).mp hxR with ⟨x', hx', rfl⟩
        exact ⟨x', by rw [hpw_eq]; simp [hx'], rfl⟩
    rcases hxpw with ⟨x', hx'pw, rfl⟩
    rcases (hunopt_mem q x'.val).mp hxuq with ⟨y', hy'q, hyx⟩
    have hpd' := hpd
    rw [hP''_eq, pairwiseDisjoint_append] at hpd'
    rcases hq with hq1 | hq2
    · exact hpd'.2.2 q hq1 pw (List.mem_cons_self ..) (some x') (congrArg some (Subtype.ext hyx) ▸ hy'q) hx'pw
    · exact hpd'.2.1.1 q hq2 (some x') hx'pw (congrArg some (Subtype.ext hyx) ▸ hy'q)
  -- Helper: finish with 1 or 2 replacement paths covering unopt L ∪ unopt R ∪ S ∪ T
  have finish_paths : ∀ (extra : List (List V)),
      extra.length ≤ 2 →
      (∀ p ∈ extra, IsPath G p) →
      PairwiseDisjoint extra →
      (∀ x, (∃ p ∈ extra, x ∈ p) ↔
        x ∈ unopt L ∨ x ∈ unopt R ∨ (∃ i : Fin t, x = a i) ∨ (∃ i : Fin t, x = u i)) →
      ∃ P : List (List V), IsPathCover G P ∧ P.length ≤ P''.length + 1 := by
    intro extra hex_len hex_paths hex_pd hex_cov
    let P := extra ++ (Q₁.map unopt ++ Q₂.map unopt)
    refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rw [List.mem_append, List.mem_append] at hp
      rcases hp with hpE | hp1 | hp2
      · exact hex_paths p hpE
      · rcases List.mem_map.mp hp1 with ⟨q, hq, rfl⟩
        have hqp := hpaths q (by rw [hP''_eq]; simp [hq])
        exact ⟨hunopt_ne q hqp.1 (hQ_none q (Or.inl hq)), hunopt_nd q hqp.2.1,
               hunopt_ch q (hQ_none q (Or.inl hq)) hqp.2.2⟩
      · rcases List.mem_map.mp hp2 with ⟨q, hq, rfl⟩
        have hqp := hpaths q (by rw [hP''_eq]; simp [hq])
        exact ⟨hunopt_ne q hqp.1 (hQ_none q (Or.inr hq)), hunopt_nd q hqp.2.1,
               hunopt_ch q (hQ_none q (Or.inr hq)) hqp.2.2⟩
    · rw [pairwiseDisjoint_append]
      refine ⟨hex_pd, hpd_Q, ?_⟩
      intro p hp q hq x hxp hxq
      have hx_in := (hex_cov x).mp ⟨p, hp, hxp⟩
      rw [List.mem_append] at hq
      rcases hq with hq1 | hq2
      · rcases List.mem_map.mp hq1 with ⟨r, hr, rfl⟩
        rcases hx_in with hxL | hxR | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hdisj_LR_Q r (Or.inl hr) x (Or.inl hxL) hxq
        · exact hdisj_LR_Q r (Or.inl hr) x (Or.inr hxR) hxq
        · exact (hunopt_not_ST r (a i) hxq).1 i rfl
        · exact (hunopt_not_ST r (u i) hxq).2 i rfl
      · rcases List.mem_map.mp hq2 with ⟨r, hr, rfl⟩
        rcases hx_in with hxL | hxR | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hdisj_LR_Q r (Or.inr hr) x (Or.inl hxL) hxq
        · exact hdisj_LR_Q r (Or.inr hr) x (Or.inr hxR) hxq
        · exact (hunopt_not_ST r (a i) hxq).1 i rfl
        · exact (hunopt_not_ST r (u i) hxq).2 i rfl
    · intro x
      by_cases hx_rest : (∀ i : Fin t, x ≠ a i) ∧ (∀ i : Fin t, x ≠ u i)
      · obtain ⟨q, hq_in, hx_in⟩ := hcov (some ⟨x, hx_rest⟩)
        rw [hP''_eq, List.mem_append, List.mem_cons] at hq_in
        rcases hq_in with hq1 | rfl | hq2
        · refine ⟨unopt q, ?_, (hunopt_mem q x).mpr ⟨⟨x, hx_rest⟩, hx_in, rfl⟩⟩
          simp [P]; right; left; exact ⟨q, hq1, rfl⟩
        · rw [hpw_eq, List.mem_append, List.mem_cons] at hx_in
          have hx_lr : x ∈ unopt L ∨ x ∈ unopt R := by
            rcases hx_in with hL' | hnone | hR'
            · exact Or.inl ((hunopt_mem L x).mpr ⟨⟨x, hx_rest⟩, hL', rfl⟩)
            · simp at hnone
            · exact Or.inr ((hunopt_mem R x).mpr ⟨⟨x, hx_rest⟩, hR', rfl⟩)
          obtain ⟨p, hpE, hxp⟩ := (hex_cov x).mpr (by rcases hx_lr with h | h <;> simp [h])
          exact ⟨p, List.mem_append_left _ hpE, hxp⟩
        · refine ⟨unopt q, ?_, (hunopt_mem q x).mpr ⟨⟨x, hx_rest⟩, hx_in, rfl⟩⟩
          simp [P]; right; right; exact ⟨q, hq2, rfl⟩
      · have hx_ST : (∃ i : Fin t, x = a i) ∨ (∃ i : Fin t, x = u i) := by
          apply Classical.byContradiction
          intro hno
          exact hx_rest ⟨fun i h => hno (Or.inl ⟨i, h⟩), fun i h => hno (Or.inr ⟨i, h⟩)⟩
        obtain ⟨p, hpE, hxp⟩ := (hex_cov x).mpr (Or.inr (Or.inr hx_ST))
        exact ⟨p, List.mem_append_left _ hpE, hxp⟩
    · simp only [P, hP''_eq, List.length_append, List.length_map, List.length_cons]
      omega
  -- Common facts about L and R
  have hL_ch : AdjChain G (unopt L) := hunopt_ch L hnone_not_L (adjChain_of_append_left hpw_ch)
  have hR_ch : AdjChain G (unopt R) := by
    have h1 := adjChain_of_append_right hpw_ch
    cases hR_eq : R with
    | nil => simp [unopt, AdjChain]
    | cons r rs =>
      rw [hR_eq] at h1 hnone_not_R
      exact hunopt_ch (r :: rs) hnone_not_R h1.2
  have hLR_disj : ∀ x ∈ unopt L, x ∉ unopt R := by
    intro x hxL hxR
    rcases (hunopt_mem L x).mp hxL with ⟨x', hx'L, rfl⟩
    rcases (hunopt_mem R x'.val).mp hxR with ⟨y', hy'R, hyx⟩
    rw [List.nodup_append] at hpw_nd
    exact hpw_nd.2.2 (some x') hx'L (some x') (List.mem_cons_of_mem none (congrArg some (Subtype.ext hyx) ▸ hy'R)) rfl
  have hL_nd : (unopt L).Nodup := hunopt_nd L (List.nodup_append.mp hpw_nd).1
  have hR_nd : (unopt R).Nodup := hunopt_nd R (List.nodup_cons.mp (List.nodup_append.mp hpw_nd).2.1).2
  -- Case split on L and R
  cases hL_eq : L with
  | nil =>
    cases hR_eq : R with
    | nil =>
      -- Case 1: L = [], R = [] => 1 path `cycFromAux a u ht0 0 t`!
      let C := cycFromAux a u ht0 0 t
      apply finish_paths [C] (by simp)
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        refine ⟨List.ne_nil_of_length_pos (by rw [cycFromAux_length]; omega),
                cycFromAux_nodup a u ht0 ha_inj hu_inj hdisj_au 0 t (Nat.le_refl t),
                cycFromAux_adjChain G a u ht0 hcyc1 hcyc2 0 t⟩
      · simp [PairwiseDisjoint]
      · intro x
        simp only [List.mem_singleton, exists_eq_left, C, cycFromAux_mem_full, hL_eq, hR_eq,
                   unopt, List.filterMap_nil, List.not_mem_nil, false_or]
    | cons rw_head rw_tail =>
      -- Case 2: L = [], R = some y' :: rw_tail => 1 path `(cycFromAux a u ht0 j.val t).reverse ++ unopt R`!
      cases rw_head with
      | none =>
        rw [hR_eq] at hnone_not_R
        exact False.elim (hnone_not_R (List.mem_cons_self ..))
      | some y' =>
        have hnone_y : (contractedGraph G a u).Adj none (some y') := by
          rw [hL_eq, hR_eq] at hpw_ch; exact hpw_ch.1
        rcases hnone_y with ⟨j, hjy⟩
        let C := cycFromAux a u ht0 j.val t
        have hC_len : C.length = 2 * t := cycFromAux_length a u ht0 j.val t
        have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hC_head : C.head hC_ne = a j := by
          have h1 := cycFromAux_getElem_even a u ht0 j.val t 0 (by omega)
          have hhead : C.head hC_ne = C[0]'(by omega) := List.head_eq_getElem hC_ne
          rw [hhead]
          simpa [Nat.mod_eq_of_lt j.isLt] using h1
        let pnew := C.reverse ++ unopt R
        apply finish_paths [pnew] (by simp)
        · intro p hp
          rcases List.mem_singleton.mp hp with rfl
          refine ⟨by intro h; simp [pnew] at h; exact hC_ne h.1, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨nodup_reverse (cycFromAux_nodup a u ht0 ha_inj hu_inj hdisj_au j.val t (Nat.le_refl t)),
                    hR_nd, ?_⟩
            intro x hxC y hyR hxy; subst hxy
            rw [List.mem_reverse, cycFromAux_mem_full] at hxC
            rcases hxC with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact (hunopt_not_ST R (a k) hyR).1 k rfl
            · exact (hunopt_not_ST R (u k) hyR).2 k rfl
          · refine adjChain_append (adjChain_reverse (cycFromAux_adjChain G a u ht0 hcyc1 hcyc2 j.val t)) hR_ch ?_
            intro hne1 hne2
            have hlast : C.reverse.getLast hne1 = a j := by
              rw [List.getLast_reverse, hC_head]
            have hheadR : (unopt R).head hne2 = y'.val := by simp [hR_eq, unopt]
            rw [hlast, hheadR]
            exact hjy
        · simp [PairwiseDisjoint]
        · intro x
          simp only [List.mem_singleton, exists_eq_left, pnew, List.mem_append, List.mem_reverse,
                     C, cycFromAux_mem_full, hL_eq, unopt, List.filterMap_nil, List.not_mem_nil, false_or]
          constructor
          · rintro ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hxR)
            · exact Or.inr (Or.inl ⟨k, rfl⟩)
            · exact Or.inr (Or.inr ⟨k, rfl⟩)
            · exact Or.inl hxR
          · rintro (hxR | ⟨k, rfl⟩ | ⟨k, rfl⟩)
            · exact Or.inr hxR
            · exact Or.inl (Or.inl ⟨k, rfl⟩)
            · exact Or.inl (Or.inr ⟨k, rfl⟩)
  | cons l0 ls =>
    have hL_ne : L ≠ [] := by simp [hL_eq]
    have hx_not_none : L.getLast hL_ne ≠ none := fun h => hnone_not_L (h ▸ List.getLast_mem hL_ne)
    cases hx_last : L.getLast hL_ne with
    | none => exact False.elim (hx_not_none hx_last)
    | some x' =>
      have hx_adj_none : (contractedGraph G a u).Adj (some x') none := by
        have hlenL : 1 ≤ L.length := by simp [hL_eq]
        have h1 := adjChain_getElem hpw_ch (L.length - 1) (by simp; omega)
        have hi1 : (L ++ none :: R)[L.length - 1]'(by simp; omega) = some x' := by
          rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hL_ne, hx_last]
        have hi2 : (L ++ none :: R)[L.length - 1 + 1]'(by simp; omega) = none := by
          have : L.length - 1 + 1 = L.length := by omega
          simp [this]
        rwa [hi1, hi2] at h1
      rcases hx_adj_none with ⟨i, hxi⟩
      have hunoptL_last : ∀ (hne : unopt L ≠ []), (unopt L).getLast hne = x'.val := by
        -- Prove for any list not containing `none`: `(unopt l).getLast = x'.val` when `l.getLast = some x'`
        have helper : ∀ (l : List (VContract a u)) (hl : l ≠ []) (hno : none ∉ l) (z' : VRest a u),
            l.getLast hl = some z' → ∀ hne : unopt l ≠ [], (unopt l).getLast hne = z'.val := by
          intro l
          induction l with
          | nil => intro hl; exact False.elim (hl rfl)
          | cons w ws ih =>
            intro hl hno z' hlast hne
            cases w with
            | none => exact False.elim (hno (List.mem_cons_self ..))
            | some w' =>
              cases ws with
              | nil =>
                simp [unopt] at hlast ⊢
                exact congrArg Subtype.val hlast
              | cons w2 ws2 =>
                have hno' : none ∉ w2 :: ws2 := fun h => hno (List.mem_cons_of_mem _ h)
                have hne' : unopt (w2 :: ws2) ≠ [] := hunopt_ne (w2 :: ws2) (by simp) hno'
                have hstep := ih (by simp) hno' z' (by simpa using hlast) hne'
                change (w'.val :: unopt (w2 :: ws2)).getLast (by simp) = z'.val
                rw [List.getLast_cons hne']
                exact hstep
        exact helper L hL_ne hnone_not_L x' hx_last
      cases hR_eq : R with
      | nil =>
        -- Case 3: L nonempty, R = [] => 1 path `unopt L ++ cycFromAux a u ht0 i.val t`!
        let C := cycFromAux a u ht0 i.val t
        have hC_len : C.length = 2 * t := cycFromAux_length a u ht0 i.val t
        have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hC_head : C.head hC_ne = a i := by
          have h1 := cycFromAux_getElem_even a u ht0 i.val t 0 (by omega)
          have hhead : C.head hC_ne = C[0]'(by omega) := List.head_eq_getElem hC_ne
          rw [hhead]
          simpa [Nat.mod_eq_of_lt i.isLt] using h1
        let pnew := unopt L ++ C
        apply finish_paths [pnew] (by simp)
        · intro p hp
          rcases List.mem_singleton.mp hp with rfl
          refine ⟨by intro h; simp [pnew] at h; exact hC_ne h.2, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hL_nd, cycFromAux_nodup a u ht0 ha_inj hu_inj hdisj_au i.val t (Nat.le_refl t), ?_⟩
            intro x hxL y hyC hxy; subst hxy
            rw [cycFromAux_mem_full] at hyC
            rcases hyC with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact (hunopt_not_ST L (a k) hxL).1 k rfl
            · exact (hunopt_not_ST L (u k) hxL).2 k rfl
          · refine adjChain_append hL_ch (cycFromAux_adjChain G a u ht0 hcyc1 hcyc2 i.val t) ?_
            intro hne1 hne2
            rw [hunoptL_last hne1, hC_head]
            exact hxi
        · simp [PairwiseDisjoint]
        · intro x
          simp only [List.mem_singleton, exists_eq_left, pnew, List.mem_append,
                     C, cycFromAux_mem_full, hR_eq, unopt, List.filterMap_nil, List.not_mem_nil, false_or]
      | cons rw_head rw_tail =>
        -- Case 4: BOTH L and R nonempty! Split `C = cycFromAux a u ht0 i.val t` at `2*d + 1`!
        cases rw_head with
        | none =>
          rw [hR_eq] at hnone_not_R
          exact False.elim (hnone_not_R (List.mem_cons_self ..))
        | some y' =>
          have hnone_y : (contractedGraph G a u).Adj none (some y') := by
            have h1 := adjChain_of_append_right hpw_ch
            rw [hR_eq] at h1
            exact h1.1
          rcases hnone_y with ⟨j, hjy⟩
          let d := (j.val + t - i.val) % t
          have hd_lt : d < t := Nat.mod_lt _ ht0
          have hid_mod : (i.val + d) % t = j.val := by
            dsimp [d]
            have h1 : (i.val + (j.val + t - i.val) % t) % t = (i.val + (j.val + t - i.val)) % t := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h1, show i.val + (j.val + t - i.val) = j.val + t by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          let C := cycFromAux a u ht0 i.val t
          have hC_len : C.length = 2 * t := cycFromAux_length a u ht0 i.val t
          have hC_nd : C.Nodup := cycFromAux_nodup a u ht0 ha_inj hu_inj hdisj_au i.val t (Nat.le_refl t)
          have hC_ch : AdjChain G C := cycFromAux_adjChain G a u ht0 hcyc1 hcyc2 i.val t
          let arc1 := C.take (2 * d + 1)
          let arc2 := C.drop (2 * d + 1)
          have harc_split : arc1 ++ arc2 = C := List.take_append_drop (2 * d + 1) C
          have harc1_len : arc1.length = 2 * d + 1 := by
            simp [arc1, List.length_take, hC_len]; omega
          have harc2_len : arc2.length = 2 * t - (2 * d + 1) := by
            simp [arc2, List.length_drop, hC_len]
          have harc1_ne : arc1 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have harc2_ne : arc2 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have harc1_head : arc1.head harc1_ne = a i := by
            have h0 : arc1[0]'(by omega) = C[0]'(by omega) := List.getElem_take
            rw [List.head_eq_getElem harc1_ne, h0]
            have h1 := cycFromAux_getElem_even a u ht0 i.val t 0 (by omega)
            simpa [Nat.mod_eq_of_lt i.isLt] using h1
          have harc1_last : arc1.getLast harc1_ne = a j := by
            rw [List.getLast_eq_getElem harc1_ne]
            have hi_eq : arc1.length - 1 = 2 * d := by omega
            have hidx : arc1[arc1.length - 1]'(by omega) = arc1[2 * d]'(by omega) := by congr 1
            have h0 : arc1[2 * d]'(by omega) = C[2 * d]'(by omega) := List.getElem_take
            rw [hidx, h0, cycFromAux_getElem_even a u ht0 i.val t d hd_lt]
            congr 1; exact Fin.ext hid_mod
          have harc_nd_split : arc1.Nodup ∧ arc2.Nodup ∧ (∀ x ∈ arc1, ∀ y ∈ arc2, x ≠ y) := by
            rw [← harc_split, List.nodup_append] at hC_nd
            exact hC_nd
          let p1 := unopt L ++ arc1 ++ unopt R
          apply finish_paths [p1, arc2] (by simp)
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · -- IsPath p1
              refine ⟨by intro h; simp only [p1, List.append_eq_nil_iff] at h; exact harc1_ne h.1.2, ?_, ?_⟩
              · change (unopt L ++ arc1 ++ unopt R).Nodup
                rw [List.append_assoc, List.nodup_append, List.nodup_append]
                refine ⟨hL_nd, ⟨harc_nd_split.1, hR_nd, ?_⟩, ?_⟩
                · intro x hxA y hyR hxy; subst hxy
                  have hxC : x ∈ C := by rw [← harc_split]; exact List.mem_append_left _ hxA
                  rw [cycFromAux_mem_full] at hxC
                  rcases hxC with ⟨k, rfl⟩ | ⟨k, rfl⟩
                  · exact (hunopt_not_ST R (a k) hyR).1 k rfl
                  · exact (hunopt_not_ST R (u k) hyR).2 k rfl
                · intro x hxL y hyAR hxy; subst hxy
                  rcases List.mem_append.mp hyAR with hxA | hxR
                  · have hxC : x ∈ C := by rw [← harc_split]; exact List.mem_append_left _ hxA
                    rw [cycFromAux_mem_full] at hxC
                    rcases hxC with ⟨k, rfl⟩ | ⟨k, rfl⟩
                    · exact (hunopt_not_ST L (a k) hxL).1 k rfl
                    · exact (hunopt_not_ST L (u k) hxL).2 k rfl
                  · exact hLR_disj x hxL hxR
              · change AdjChain G (unopt L ++ arc1 ++ unopt R)
                rw [List.append_assoc]
                have harc1R_ch : AdjChain G (arc1 ++ unopt R) := by
                  refine adjChain_append (adjChain_take (2 * d + 1) hC_ch) hR_ch ?_
                  intro hne1 hne2
                  have hheadR : (unopt R).head hne2 = y'.val := by simp [hR_eq, unopt]
                  rw [harc1_last, hheadR]
                  exact hjy
                refine adjChain_append hL_ch harc1R_ch ?_
                intro hne1 hne2
                have hheadAR : (arc1 ++ unopt R).head hne2 = arc1.head harc1_ne :=
                  List.head_append_of_ne_nil harc1_ne
                rw [hunoptL_last hne1, hheadAR, harc1_head]
                exact hxi
            · -- IsPath arc2
              exact ⟨harc2_ne, harc_nd_split.2.1, adjChain_drop (2 * d + 1) hC_ch⟩
          · -- PairwiseDisjoint [p1, arc2]
            refine ⟨?_, ⟨fun q hq => False.elim (List.not_mem_nil hq), trivial⟩⟩
            intro q hq x hxp1 hx2
            rcases List.mem_singleton.mp hq with rfl
            have hx2C : x ∈ C := by rw [← harc_split]; exact List.mem_append_right _ hx2
            rw [cycFromAux_mem_full] at hx2C
            simp only [p1, List.mem_append] at hxp1
            rcases hxp1 with (hxL | hx1) | hxR
            · rcases hx2C with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact (hunopt_not_ST L (a k) hxL).1 k rfl
              · exact (hunopt_not_ST L (u k) hxL).2 k rfl
            · exact harc_nd_split.2.2 x hx1 x hx2 rfl
            · rcases hx2C with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact (hunopt_not_ST R (a k) hxR).1 k rfl
              · exact (hunopt_not_ST R (u k) hxR).2 k rfl
          · -- Coverage
            intro x
            have hC_iff : x ∈ arc1 ∨ x ∈ arc2 ↔ (∃ k : Fin t, x = a k) ∨ (∃ k : Fin t, x = u k) := by
              rw [← List.mem_append, harc_split, cycFromAux_mem_full]
            constructor
            · rintro ⟨p, hp, hxp⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · simp only [p1, List.mem_append] at hxp
                rcases hxp with (hxL | hx1) | hxR
                · exact Or.inl hxL
                · exact Or.inr (Or.inr (hC_iff.mp (Or.inl hx1)))
                · exact Or.inr (Or.inl hxR)
              · exact Or.inr (Or.inr (hC_iff.mp (Or.inr hxp)))
            · rintro (hxL | hxR | hxST)
              · exact ⟨p1, List.mem_cons_self .., by simp [p1, hxL]⟩
              · exact ⟨p1, List.mem_cons_self .., by simp [p1, hxR]⟩
              · rcases hC_iff.mpr hxST with hx1 | hx2
                · exact ⟨p1, List.mem_cons_self .., by simp [p1, hx1]⟩
                · exact ⟨arc2, by simp, hx2⟩

theorem hamiltonian_hall_module_conjecture40_step
    {t n p'' f'' p f : Nat}
    (ht : 1 ≤ t) (hn : 2 * t ≤ n)
    (hih : p'' + (n - (2 * t - 1)) + 1 ≤ 2 * f'')
    (hp : p ≤ p'' + 1) (hf : f'' + t ≤ f) :
    p + n + 1 ≤ 2 * f := by
  omega

end TheoremF

/-! ============================================================================
    LEMMA 1: Adjacent Degree-2 Contraction (`a - u - v - b`, `a ≠ b`, `¬ G.Adj a b`)
    ============================================================================
    Contracting adjacent degree-2 vertices `u ~ v` with `N(u) = {a, v}`,
    `N(v) = {u, b}`, `a ≠ b`, `¬ G.Adj a b` into edge `a - b` yields
    `G' = (G - {u, v}) + ab` on `VDel2 u v`, satisfying:
      1. `G.Connected → G'.Connected`
      2. `G.IsBipartite → G'.IsBipartite`
      3. `f(G) ≥ f(G') + 2`
      4. `b(G) ≤ b(G') + 2`
      5. `p(G) ≤ p(G') + 1`
      6. Strict Conjecture-40 slack increase:
           `p' + b' + 1 ≤ 2 * f' → p + b_sz + 1 + 1 ≤ 2 * f`.
-/

section Lemma1

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) (u v a b : V)

def contractedEdgeGraph (G : SimpleGraph V) (u v a b : V) (hab : a ≠ b) : SimpleGraph (VDel2 u v) where
  Adj x y := G.Adj x.val y.val ∨ (x.val = a ∧ y.val = b) ∨ (x.val = b ∧ y.val = a)
  symm := by
    intro x y h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless := by
    intro x h
    rcases h with h | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact G.loopless x.val h
    · exact hab (ha.symm.trans hb)
    · exact hab (ha.symm.trans hb)

/-- Rotating a simple cycle by 1 step preserves `IsCycle`. -/
theorem isCycle_rotate {W : Type} {H : SimpleGraph W} {x : W} {xs : List W}
    (hc : IsCycle H (x :: xs)) : IsCycle H (xs ++ [x]) := by
  rcases hc with ⟨hge, hnd, hch, hcl⟩
  have hlen_xs : 2 ≤ xs.length := by simp at hge; omega
  have hxs_ne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨by simp; omega, ?_, ?_, ?_⟩
  · rw [List.nodup_cons] at hnd
    rw [List.nodup_append]
    exact ⟨hnd.2, by simp, fun y hy z hz h => by simp at hz; subst hz; exact hnd.1 (h ▸ hy)⟩
  · have hxs_ch : AdjChain H xs := by
      cases xs with
      | nil => simp at hlen_xs
      | cons y ys => exact hch.2
    refine adjChain_append hxs_ch (by trivial) ?_
    intro hne1 _
    have hlast : (x :: xs).getLast (by simp) = xs.getLast hne1 := by simp [List.getLast_cons hne1]
    have hhead : (x :: xs).head (by simp) = x := rfl
    rw [hlast, hhead] at hcl
    simpa using hcl
  · cases xs with
    | nil => simp at hlen_xs
    | cons y ys =>
      have hhead : ((y :: ys) ++ [x]).head (by simp) = y := rfl
      have hlast : ((y :: ys) ++ [x]).getLast (by simp) = x := by
        rw [List.getLast_append_of_ne_nil _ (by simp : [x] ≠ [])]; rfl
      rw [hhead, hlast]
      exact hch.1

/-- Rotating a simple cycle so any member `w` becomes its head. -/
theorem isCycle_rotate_to_head {W : Type} {H : SimpleGraph W} {c : List W} {w : W}
    (hc : IsCycle H c) (hw : w ∈ c) :
    ∃ rest : List W, IsCycle H (w :: rest) ∧ (∀ z, z ∈ w :: rest ↔ z ∈ c) := by
  obtain ⟨l₁, l₂, rfl⟩ := list_split_at_mem hw
  -- Rotate l₁.length times to bring w to the front!
  have hrot : ∀ (p q : List W), IsCycle H (p ++ q) → IsCycle H (q ++ p) := by
    intro p
    induction p with
    | nil => intro q h; simpa using h
    | cons y ys ih =>
      intro q h
      have h1 : IsCycle H ((ys ++ q) ++ [y]) := by
        simpa [List.cons_append, List.append_assoc] using isCycle_rotate h
      have h2 := ih (q ++ [y]) (by simpa [List.append_assoc] using h1)
      simpa [List.append_assoc] using h2
  refine ⟨l₂ ++ l₁, ?_, ?_⟩
  · simpa [List.cons_append, List.append_assoc] using hrot l₁ (w :: l₂) hc
  · intro z; simp only [List.mem_cons, List.mem_append]; grind

/-- Reversing a simple cycle preserves `IsCycle`. -/
theorem isCycle_reverse {W : Type} {H : SimpleGraph W} {c : List W}
    (hc : IsCycle H c) : IsCycle H c.reverse := by
  rcases hc with ⟨hge, hnd, hch, hcl⟩
  have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne_rev : c.reverse ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  refine ⟨by simp; omega, nodup_reverse hnd, adjChain_reverse hch, ?_⟩
  rw [List.getLast_reverse, List.head_reverse]
  exact H.symm hcl

theorem adj_deg2_connected
    (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) (hub : u ≠ b) (hvb : v ≠ b) (hab : a ≠ b)
    (hu_nbr : ∀ x, G.Adj u x ↔ x = a ∨ x = v)
    (hv_nbr : ∀ x, G.Adj v x ↔ x = u ∨ x = b)
    (hconn : G.Connected) :
    (contractedEdgeGraph G u v a b hab).Connected := by
  let a' : VDel2 u v := ⟨a, hua.symm, hva.symm⟩
  let b' : VDel2 u v := ⟨b, hub.symm, hvb.symm⟩
  let φ : V → VDel2 u v := fun x =>
    if hx : x ≠ u ∧ x ≠ v then ⟨x, hx⟩
    else if x = u then a' else b'
  have hφ_id : ∀ y : VDel2 u v, φ y.val = y := by
    intro y; simp [φ, y.property]
  intro x y
  have hr := reachable_of_map (H := contractedEdgeGraph G u v a b hab) φ ?_ (hconn x.val y.val)
  · rwa [hφ_id x, hφ_id y] at hr
  · intro z w hzw
    by_cases hzu : z = u
    · subst hzu
      rcases (hu_nbr w).mp hzw with rfl | rfl
      · left; simp [φ, hua.symm, hva.symm, a']
      · right; simp [φ, huv.symm, a', b', contractedEdgeGraph]
    · by_cases hwu : w = u
      · subst hwu
        rcases (hu_nbr z).mp (G.symm hzw) with rfl | rfl
        · left; simp [φ, hua.symm, hva.symm, a']
        · right; simp [φ, huv.symm, a', b', contractedEdgeGraph]
      · by_cases hzv : z = v
        · subst hzv
          rcases (hv_nbr w).mp hzw with rfl | rfl
          · exact False.elim (hwu rfl)
          · left; simp [φ, hub.symm, hvb.symm, b', huv.symm]
        · by_cases hwv : w = v
          · subst hwv
            rcases (hv_nbr z).mp (G.symm hzw) with rfl | rfl
            · exact False.elim (hzu rfl)
            · left; simp [φ, hub.symm, hvb.symm, b', huv.symm]
          · right; simp [φ, hzu, hzv, hwu, hwv, contractedEdgeGraph, hzw]

omit [DecidableEq V] in
theorem adj_deg2_bipartite
    (hab : a ≠ b)
    (hau : G.Adj a u) (huv_adj : G.Adj u v) (hvb_adj : G.Adj v b)
    (hbip : G.IsBipartite) : (contractedEdgeGraph G u v a b hab).IsBipartite := by
  rcases hbip with ⟨col, hcol⟩
  refine ⟨fun x => col x.val, ?_⟩
  intro x y hxy
  have hca_ne_cb : col a ≠ col b := by
    have h1 := hcol a u hau
    have h2 := hcol u v huv_adj
    have h3 := hcol v b hvb_adj
    cases ha : col a <;> cases hu : col u <;> cases hv : col v <;> cases hb : col b <;> simp_all
  rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcol x.val y.val h
  · exact hca_ne_cb
  · exact hca_ne_cb.symm

theorem adj_deg2_forest_lift
    (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) (hub : u ≠ b) (hvb : v ≠ b) (hab : a ≠ b)
    (hnot_ab : ¬ G.Adj a b)
    (hu_nbr : ∀ x, G.Adj u x ↔ x = a ∨ x = v)
    (hv_nbr : ∀ x, G.Adj v x ↔ x = u ∨ x = b)
    (F' : List (VDel2 u v)) (hF' : IsInducedForest (contractedEdgeGraph G u v a b hab) F') :
    ∃ F : List V, IsInducedForest G F ∧ F.length = F'.length + 2 := by
  let F₀ : List V := F'.map Subtype.val
  have hF₀_nd : F₀.Nodup := nodup_map_of_inj (fun _ _ h => Subtype.ext h) hF'.1
  have hu_not : u ∉ F₀ := by
    intro h; rcases List.mem_map.mp h with ⟨z, _, hz⟩; exact z.property.1 hz
  have hv_not : v ∉ F₀ := by
    intro h; rcases List.mem_map.mp h with ⟨z, _, hz⟩; exact z.property.2 hz
  let F := u :: v :: F₀
  refine ⟨F, ⟨?_, ?_⟩, by simp [F, F₀]⟩
  · simp [F, List.nodup_cons, huv, hu_not, hv_not, hF₀_nd]
  · intro c hsub hc
    -- Helper: lift any cycle c₀ in G' whose vertices all lie in F₀ to a contradiction with hF'
    have contra_G' : ∀ c₀ : List V, (∀ x ∈ c₀, x ∈ F₀) →
        IsCycle (SimpleGraph.mk (fun x y => G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
          (fun h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (G.symm h); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩))
          (fun x h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G.loopless x h; exact hab (h1.symm.trans h2); exact hab (h2.symm.trans h1))) c₀ → False := by
      intro c₀ hsub₀ hc₀
      have hprop : ∀ x ∈ c₀, x ≠ u ∧ x ≠ v := by
        intro x hx; rcases List.mem_map.mp (hsub₀ x hx) with ⟨z, _, rfl⟩; exact z.property
      let c₀' : List (VDel2 u v) := c₀.attach.map (fun ⟨x, hx⟩ => ⟨x, hprop x hx⟩)
      have hmap : c₀'.map Subtype.val = c₀ := by simp [c₀', List.map_map]
      have hlen : c₀'.length = c₀.length := by
        have h1 : (c₀'.map Subtype.val).length = c₀'.length := List.length_map Subtype.val
        rw [hmap] at h1; exact h1.symm
      rcases hc₀ with ⟨hge₀, hnd₀, hch₀, hcl₀⟩
      have hcyc' : IsCycle (contractedEdgeGraph G u v a b hab) c₀' := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · have h1 : (c₀'.map Subtype.val).Nodup := by rw [hmap]; exact hnd₀
          have help : ∀ l : List (VDel2 u v), (l.map Subtype.val).Nodup → l.Nodup := by
            intro l hl; induction l with
            | nil => simp
            | cons z zs ih =>
              rw [List.map_cons, List.nodup_cons] at hl
              rw [List.nodup_cons]
              exact ⟨fun hz => hl.1 (List.mem_map_of_mem (f := Subtype.val) hz), ih hl.2⟩
          exact help c₀' h1
        · have hch_m : AdjChain (SimpleGraph.mk (fun x y => G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
            (fun h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (G.symm h); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩))
            (fun x h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G.loopless x h; exact hab (h1.symm.trans h2); exact hab (h2.symm.trans h1))) (c₀'.map Subtype.val) := by
            rw [hmap]; exact hch₀
          have help : ∀ l : List (VDel2 u v),
              AdjChain (SimpleGraph.mk (fun x y => G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
                (fun h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (G.symm h); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩))
                (fun x h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact G.loopless x h; exact hab (h1.symm.trans h2); exact hab (h2.symm.trans h1))) (l.map Subtype.val) →
              AdjChain (contractedEdgeGraph G u v a b hab) l := by
            intro l hl; induction l with
            | nil => trivial
            | cons z rest ih => cases rest with | nil => trivial | cons w ws => exact ⟨hl.1, ih hl.2⟩
          exact help c₀' hch_m
        · have hne' : c₀' ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hne₀ : c₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hne_m : c₀'.map Subtype.val ≠ [] := by rw [hmap]; exact hne₀
          have hlast : (c₀'.getLast hne').val = c₀.getLast hne₀ := by
            have := List.getLast_map (f := Subtype.val) (l := c₀') hne_m
            simpa [hmap] using this.symm
          have hhead : (c₀'.head hne').val = c₀.head hne₀ := by
            have := List.head_map (f := Subtype.val) (l := c₀') hne_m
            simpa [hmap] using this.symm
          change G.Adj (c₀'.getLast hne').val (c₀'.head hne').val ∨ _ ∨ _
          rw [hlast, hhead]; exact hcl₀
      apply hF'.2 c₀' _ hcyc'
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨x, hxc⟩, _, rfl⟩
      rcases List.mem_map.mp (hsub₀ x hxc) with ⟨z, hzF, hzx⟩
      have hz_eq : z = ⟨x, hprop x hxc⟩ := Subtype.ext hzx
      dsimp only; exact hz_eq ▸ hzF
    by_cases hu_in : u ∈ c
    · -- Rotate c so u is at the head: c₁ = u :: rest
      obtain ⟨rest, hc₁, hmem₁⟩ := isCycle_rotate_to_head hc hu_in
      -- Since N(u) = {a, v}, rest.head and rest.getLast must be {a, v}!
      rcases hc₁ with ⟨hge₁, hnd₁, hch₁, hcl₁⟩
      cases rest with
      | nil => simp at hge₁
      | cons w ws =>
        have huw : G.Adj u w := hch₁.1
        have hlast_u : G.Adj ((u :: w :: ws).getLast (by simp)) u := hcl₁
        -- Ensure v is immediately after u (reverse and rotate once if w = a!)
        have hnormalized : ∃ tail : List V,
            IsCycle G (u :: v :: tail) ∧ (∀ z, z ∈ u :: v :: tail ↔ z ∈ c) := by
          rcases (hu_nbr w).mp huw with hwa | hwv
          · subst w
            -- w = a, so last element must be v! Reverse (u :: a :: ws) and rotate so u is head, v is second!
            have hrev : IsCycle G (u :: a :: ws).reverse :=
              isCycle_reverse ⟨hge₁, hnd₁, hch₁, hcl₁⟩
            have hws_ne : a :: ws ≠ [] := by simp
            have hlast_is_v : (a :: ws).getLast hws_ne = v := by
              have hl_adj : G.Adj u ((a :: ws).getLast hws_ne) := by
                have := G.symm hlast_u
                simpa [List.getLast_cons hws_ne] using this
              rcases (hu_nbr _).mp hl_adj with h1 | h2
              · -- Can't be a because a is head of (a :: ws) and length ≥ 2, Nodup!
                have hlen_ws : 1 ≤ ws.length := by simp at hge₁; omega
                have hnd_aw : (a :: ws).Nodup := (List.nodup_cons.mp hnd₁).2
                have hidx : (a :: ws)[ws.length]'(by simp) = (a :: ws)[0]'(by simp) := by
                  have hl := List.getLast_eq_getElem hws_ne
                  simp only [List.length_cons, Nat.add_sub_cancel] at hl
                  rw [← hl, h1]; rfl
                have := nodup_getElem_inj hnd_aw (by simp) (by simp) hidx
                omega
              · exact h2
            have hrev_eq : (u :: a :: ws).reverse = (a :: ws).reverse ++ [u] := by simp
            have hcyc_u_rev : IsCycle G (u :: (a :: ws).reverse) := by
              have hrot_rev : ∀ (p : List V) (x : V), IsCycle G (p ++ [x]) → IsCycle G (x :: p) := by
                intro p x hpx
                have h1 := isCycle_reverse hpx
                have h2 : (p ++ [x]).reverse = x :: p.reverse := by simp
                rw [h2] at h1
                have h3 := isCycle_rotate h1
                have h4 := isCycle_reverse h3
                simpa using h4
              exact hrot_rev (a :: ws).reverse u (by simpa [hrev_eq] using hrev)
            cases hrev_aw : (a :: ws).reverse with
            | nil => simp at hrev_aw
            | cons v' tail' =>
              have hv'_eq : v' = v := by
                have hhd : (a :: ws).reverse.head (by simp) = v' := by simp [hrev_aw]
                rw [List.head_reverse] at hhd
                exact hhd.symm.trans hlast_is_v
              subst v'
              refine ⟨tail', by rwa [hrev_aw] at hcyc_u_rev, ?_⟩
              intro z
              rw [← hmem₁]
              have : z ∈ v :: tail' ↔ z ∈ a :: ws := by rw [← hrev_aw, List.mem_reverse]
              simp only [List.mem_cons]; grind
          · subst w
            exact ⟨ws, ⟨hge₁, hnd₁, hch₁, hcl₁⟩, fun z => hmem₁ z⟩
        rcases hnormalized with ⟨tail, hct, hmemt⟩
        rcases hct with ⟨hge_t, hnd_t, hch_t, hcl_t⟩
        -- Extract tail = b :: ... ++ [a], and prove tail has length ≥ 3 (using ¬ G.Adj a b)!
        have htail_ne : tail ≠ [] := by
          intro h; simp [h] at hge_t
        have htail_head_b : tail.head htail_ne = b := by
          cases tail with
          | nil => exact False.elim (htail_ne rfl)
          | cons t0 ts =>
            have hvt0 : G.Adj v t0 := hch_t.2.1
            rcases (hv_nbr t0).mp hvt0 with htu | htb
            · subst htu
              rw [List.nodup_cons] at hnd_t
              exact False.elim (hnd_t.1 (by simp))
            · exact htb
        have htail_last_a : tail.getLast htail_ne = a := by
          have hlast_eq : (u :: v :: tail).getLast (by simp) = tail.getLast htail_ne := by
            simp [List.getLast_cons htail_ne]
          rw [hlast_eq] at hcl_t
          rcases (hu_nbr _).mp (G.symm hcl_t) with h1 | h2
          · exact h1
          · have hmem : tail.getLast htail_ne ∈ tail := List.getLast_mem htail_ne
            rw [h2] at hmem
            rw [List.nodup_cons, List.nodup_cons] at hnd_t
            exact False.elim (hnd_t.2.1 hmem)
        have htail_len_ge3 : 3 ≤ tail.length := by
          have hge1 : 1 ≤ tail.length := by simp at hge_t; omega
          cases tail with
          | nil => simp at hge1
          | cons t0 ts =>
            cases ts with
            | nil =>
              simp at htail_head_b htail_last_a
              exact False.elim (hab (htail_last_a.symm.trans htail_head_b))
            | cons t1 ts2 =>
              cases ts2 with
              | nil =>
                simp at htail_head_b htail_last_a
                subst htail_head_b; subst htail_last_a
                exact False.elim (hnot_ab (G.symm hch_t.2.2.1))
              | cons _ _ => simp
        -- Therefore `tail` is a cycle in G' inside F₀!
        apply contra_G' tail
        · intro x hx
          have hxF : x ∈ F := hsub x ((hmemt x).mp (by simp [hx]))
          rw [List.nodup_cons, List.nodup_cons] at hnd_t
          have hxu : x ≠ u := fun h => hnd_t.1 (List.mem_cons_of_mem v (h ▸ hx))
          have hxv : x ≠ v := fun h => hnd_t.2.1 (h ▸ hx)
          rcases List.mem_cons.mp hxF with rfl | hxF1
          · exact False.elim (hxu rfl)
          · rcases List.mem_cons.mp hxF1 with rfl | hxF₀
            · exact False.elim (hxv rfl)
            · exact hxF₀
        · refine ⟨htail_len_ge3, (List.nodup_cons.mp (List.nodup_cons.mp hnd_t).2).2, ?_, ?_⟩
          · -- AdjChain in G' follows from AdjChain in G
            have htail_G : AdjChain G tail := by
              cases hteq : tail with
              | nil => trivial
              | cons t0 ts => rw [hteq] at hch_t; exact hch_t.2.2
            clear hge_t hnd_t hch_t hcl_t htail_ne htail_head_b htail_last_a htail_len_ge3 hmemt
            induction tail with
            | nil => trivial
            | cons x rest ih =>
              cases rest with
              | nil => trivial
              | cons y ys => exact ⟨Or.inl htail_G.1, ih htail_G.2⟩
          · -- Closing edge: tail.getLast = a and tail.head = b => Or.inr (Or.inl ⟨rfl, rfl⟩)!
            rw [htail_last_a, htail_head_b]
            exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · -- u ∉ c. Then v ∉ c as well (since v only has neighbors u and b, so at most 1 neighbor in c)!
      have hv_not_c : v ∉ c := by
        intro hv_in
        obtain ⟨x, y, hxc, hyc, hne, hvx, hvy⟩ := cycle_two_distinct_neighbors hc hv_in
        rcases (hv_nbr x).mp hvx with rfl | rfl
        · exact hu_in hxc
        · rcases (hv_nbr y).mp hvy with rfl | rfl
          · exact hu_in hyc
          · exact hne rfl
      apply contra_G' c
      · intro x hxc
        rcases List.mem_cons.mp (hsub x hxc) with rfl | hx1
        · exact False.elim (hu_in hxc)
        · rcases List.mem_cons.mp hx1 with rfl | hxF₀
          · exact False.elim (hv_not_c hxc)
          · exact hxF₀
      · rcases hc with ⟨hge, hnd, hch, hcl⟩
        refine ⟨hge, hnd, ?_, Or.inl hcl⟩
        clear hge hnd hcl hsub hu_in hv_not_c
        induction c with
        | nil => trivial
        | cons x rest ih =>
          cases rest with
          | nil => trivial
          | cons y ys => exact ⟨Or.inl hch.1, ih hch.2⟩

theorem adj_deg2_bipartite_restrict
    (hab : a ≠ b)
    (hau : G.Adj a u) (huv_adj : G.Adj u v) (hvb_adj : G.Adj v b)
    (B : List V) (hB : IsBipartiteOn G B) :
    ∃ B' : List (VDel2 u v), IsBipartiteOn (contractedEdgeGraph G u v a b hab) B' ∧
      B.length ≤ B'.length + 2 := by
  rcases hB with ⟨hB_nd, col, hcol⟩
  by_cases huv_in : u ∈ B ∧ v ∈ B
  · -- Case 1: Both u, v ∈ B. If a, b ∈ B then col a ≠ col b automatically!
    let Bkeep := B.filter (fun x => x ≠ u ∧ x ≠ v)
    let B' : List (VDel2 u v) :=
      Bkeep.attach.map (fun ⟨x, hx⟩ => ⟨x, of_decide_eq_true (List.mem_filter.mp hx).2⟩)
    have hmap : B'.map Subtype.val = Bkeep := by simp [B', List.map_map]
    have hB'_nd : B'.Nodup := by
      have hnd : (B'.map Subtype.val).Nodup := by rw [hmap]; exact hB_nd.filter _
      have help : ∀ l : List (VDel2 u v), (l.map Subtype.val).Nodup → l.Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons z zs ih =>
          rw [List.map_cons, List.nodup_cons] at hl; rw [List.nodup_cons]
          exact ⟨fun hz => hl.1 (List.mem_map_of_mem (f := Subtype.val) hz), ih hl.2⟩
      exact help B' hnd
    refine ⟨B', ⟨hB'_nd, fun x => col x.val, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      have hxk : x.val ∈ Bkeep := by rw [← hmap]; exact List.mem_map_of_mem hx
      have hyk : y.val ∈ Bkeep := by rw [← hmap]; exact List.mem_map_of_mem hy
      have hxB : x.val ∈ B := (List.mem_filter.mp hxk).1
      have hyB : y.val ∈ B := (List.mem_filter.mp hyk).1
      rcases hxy with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
      · exact hcol x.val hxB y.val hyB h
      · have h1 := hcol a (hxa ▸ hxB) u huv_in.1 hau
        have h2 := hcol u huv_in.1 v huv_in.2 huv_adj
        have h3 := hcol v huv_in.2 b (hyb ▸ hyB) hvb_adj
        dsimp only; rw [hxa, hyb]
        cases ha : col a <;> cases hu : col u <;> cases hv : col v <;> cases hb : col b <;> simp_all
      · have h1 := hcol a (hya ▸ hyB) u huv_in.1 hau
        have h2 := hcol u huv_in.1 v huv_in.2 huv_adj
        have h3 := hcol v huv_in.2 b (hxb ▸ hxB) hvb_adj
        dsimp only; rw [hxb, hya]
        cases ha : col a <;> cases hu : col u <;> cases hv : col v <;> cases hb : col b <;> simp_all
    · have hlen : B'.length = Bkeep.length := by
        have h1 : (B'.map Subtype.val).length = B'.length := List.length_map Subtype.val
        rw [hmap] at h1; exact h1.symm
      have hsplit : Bkeep.length + (B.filter (fun x => !decide (x ≠ u ∧ x ≠ v))).length = B.length :=
        length_filter_add_not B (fun x => decide (x ≠ u ∧ x ≠ v))
      have hdrop : (B.filter (fun x => !decide (x ≠ u ∧ x ≠ v))).length ≤ 2 := by
        have hsub : (B.filter (fun x => !decide (x ≠ u ∧ x ≠ v))).length ≤ ([u, v] : List V).length := by
          apply length_le_of_nodup_subset (hB_nd.filter _)
          intro x hx
          have hc := (List.mem_filter.mp hx).2
          by_cases h1 : x = u
          · simp [h1]
          · by_cases h2 : x = v
            · simp [h2]
            · simp [h1, h2] at hc
        exact hsub
      omega
  · -- Case 2: At least one of u, v is NOT in B. Drop {u, v, a} (at most 2 vertices of B!).
    let Bkeep := B.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ a)
    let B' : List (VDel2 u v) :=
      Bkeep.attach.map (fun ⟨x, hx⟩ =>
        let hp := of_decide_eq_true (List.mem_filter.mp hx).2
        ⟨x, hp.1, hp.2.1⟩)
    have hmap : B'.map Subtype.val = Bkeep := by simp [B', List.map_map]
    have hB'_nd : B'.Nodup := by
      have hnd : (B'.map Subtype.val).Nodup := by rw [hmap]; exact hB_nd.filter _
      have help : ∀ l : List (VDel2 u v), (l.map Subtype.val).Nodup → l.Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons z zs ih =>
          rw [List.map_cons, List.nodup_cons] at hl; rw [List.nodup_cons]
          exact ⟨fun hz => hl.1 (List.mem_map_of_mem (f := Subtype.val) hz), ih hl.2⟩
      exact help B' hnd
    refine ⟨B', ⟨hB'_nd, fun x => col x.val, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      have hxk : x.val ∈ Bkeep := by rw [← hmap]; exact List.mem_map_of_mem hx
      have hyk : y.val ∈ Bkeep := by rw [← hmap]; exact List.mem_map_of_mem hy
      have hxB : x.val ∈ B := (List.mem_filter.mp hxk).1
      have hyB : y.val ∈ B := (List.mem_filter.mp hyk).1
      have hxa : x.val ≠ a := (of_decide_eq_true (List.mem_filter.mp hxk).2).2.2
      have hya : y.val ≠ a := (of_decide_eq_true (List.mem_filter.mp hyk).2).2.2
      rcases hxy with h | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hcol x.val hxB y.val hyB h
      · exact False.elim (hxa h1)
      · exact False.elim (hya h2)
    · have hlen : B'.length = Bkeep.length := by
        have h1 : (B'.map Subtype.val).length = B'.length := List.length_map Subtype.val
        rw [hmap] at h1; exact h1.symm
      have hsplit : Bkeep.length + (B.filter (fun x => !decide (x ≠ u ∧ x ≠ v ∧ x ≠ a))).length = B.length :=
        length_filter_add_not B (fun x => decide (x ≠ u ∧ x ≠ v ∧ x ≠ a))
      have hdrop : (B.filter (fun x => !decide (x ≠ u ∧ x ≠ v ∧ x ≠ a))).length ≤ 2 := by
        by_cases huB : u ∈ B
        · have hvB : v ∉ B := fun hv => huv_in ⟨huB, hv⟩
          have hsub : (B.filter (fun x => !decide (x ≠ u ∧ x ≠ v ∧ x ≠ a))).length ≤ ([u, a] : List V).length := by
            apply length_le_of_nodup_subset (hB_nd.filter _)
            intro x hx
            have hxB := (List.mem_filter.mp hx).1
            have hc := (List.mem_filter.mp hx).2
            by_cases h1 : x = u
            · simp [h1]
            · by_cases h2 : x = a
              · simp [h2]
              · have h3 : x ≠ v := fun h => hvB (h ▸ hxB)
                simp [h1, h2, h3] at hc
          exact hsub
        · have hsub : (B.filter (fun x => !decide (x ≠ u ∧ x ≠ v ∧ x ≠ a))).length ≤ ([v, a] : List V).length := by
            apply length_le_of_nodup_subset (hB_nd.filter _)
            intro x hx
            have hxB := (List.mem_filter.mp hx).1
            have hc := (List.mem_filter.mp hx).2
            by_cases h1 : x = v
            · simp [h1]
            · by_cases h2 : x = a
              · simp [h2]
              · have h3 : x ≠ u := fun h => huB (h ▸ hxB)
                simp [h1, h2, h3] at hc
          exact hsub
      omega

/-- Splice `[u, v]` into any occurrence of the contracted edge `a - b` or `b - a` along a path of `G'`. -/
def spliceEdge (u v a b : V) : List V → List V
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x = a ∧ y = b then a :: u :: v :: spliceEdge u v a b (b :: rest)
    else if x = b ∧ y = a then b :: v :: u :: spliceEdge u v a b (a :: rest)
    else x :: spliceEdge u v a b (y :: rest)

theorem spliceEdge_ne_nil (p : List V) (hp : p ≠ []) : spliceEdge u v a b p ≠ [] := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons x rest =>
    cases rest with
    | nil => simp [spliceEdge]
    | cons y ys =>
      unfold spliceEdge
      split
      · simp
      · split <;> simp

theorem spliceEdge_head (p : List V) (hp : p ≠ []) :
    (spliceEdge u v a b p).head (spliceEdge_ne_nil u v a b p hp) = p.head hp := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons x rest =>
    cases rest with
    | nil => simp [spliceEdge]
    | cons y ys =>
      unfold spliceEdge
      split
      · next h => simp [h.1]
      · split
        · next h => simp [h.1]
        · simp

theorem spliceEdge_mem_subset (p : List V) (x : V) (hx : x ∈ spliceEdge u v a b p) :
    x ∈ p ∨ x = u ∨ x = v := by
  induction p with
  | nil => simp [spliceEdge] at hx
  | cons y rest ih =>
    cases rest with
    | nil => simp [spliceEdge] at hx; exact Or.inl (by simp [hx])
    | cons z zs =>
      unfold spliceEdge at hx
      split at hx
      · next h =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hrec
        · exact Or.inl (by simp [h.1])
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · rcases ih (by simpa [h.2] using hrec) with hp | hu | hv
          · exact Or.inl (List.mem_cons_of_mem y hp)
          · exact Or.inr (Or.inl hu)
          · exact Or.inr (Or.inr hv)
      · split at hx
        · next h =>
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | hrec
          · exact Or.inl (by simp [h.1])
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · rcases ih (by simpa [h.2] using hrec) with hp | hu | hv
            · exact Or.inl (List.mem_cons_of_mem y hp)
            · exact Or.inr (Or.inl hu)
            · exact Or.inr (Or.inr hv)
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hrec
          · exact Or.inl (List.mem_cons_self ..)
          · rcases ih hrec with hp | hu | hv
            · exact Or.inl (List.mem_cons_of_mem y hp)
            · exact Or.inr (Or.inl hu)
            · exact Or.inr (Or.inr hv)

theorem mem_spliceEdge_of_mem (p : List V) (x : V) (hx : x ∈ p) :
    x ∈ spliceEdge u v a b p := by
  induction p with
  | nil => simp at hx
  | cons y rest ih =>
    cases rest with
    | nil => simpa [spliceEdge] using hx
    | cons z zs =>
      unfold spliceEdge
      rcases List.mem_cons.mp hx with rfl | hrest
      · split
        · next h => simp [h.1]
        · split
          · next h => simp [h.1]
          · simp
      · split
        · next h => rcases h with ⟨_, hzb⟩; subst z; simp only [List.mem_cons]; right; right; right; exact ih hrest
        · split
          · next h => rcases h with ⟨_, hza⟩; subst z; simp only [List.mem_cons]; right; right; right; exact ih hrest
          · simp only [List.mem_cons]; right; exact ih hrest

theorem spliceEdge_uses_iff (p : List V) (hnd : p.Nodup) (hu_not : u ∉ p) (hv_not : v ∉ p) :
    (u ∈ spliceEdge u v a b p ↔ v ∈ spliceEdge u v a b p) := by
  induction p with
  | nil => simp [spliceEdge]
  | cons y rest ih =>
    cases rest with
    | nil =>
      simp only [spliceEdge, List.mem_singleton]
      exact ⟨fun h => False.elim (hu_not (by simp [h])), fun h => False.elim (hv_not (by simp [h]))⟩
    | cons z zs =>
      rw [List.nodup_cons] at hnd
      have hu' : u ∉ z :: zs := fun h => hu_not (List.mem_cons_of_mem y h)
      have hv' : v ∉ z :: zs := fun h => hv_not (List.mem_cons_of_mem y h)
      unfold spliceEdge
      split
      · simp
      · split
        · simp
        · simp only [List.mem_cons]
          have hyu : y ≠ u := fun h => hu_not (by simp [h])
          have hyv : y ≠ v := fun h => hv_not (by simp [h])
          have hrec := ih hnd.2 hu' hv'
          grind

theorem spliceEdge_nodup (p : List V) (huv : u ≠ v) (_hab : a ≠ b)
    (hnd : p.Nodup) (hu_not : u ∉ p) (hv_not : v ∉ p) :
    (spliceEdge u v a b p).Nodup := by
  -- Helper: if a ∉ rest (or b ∉ rest), then u, v ∉ spliceEdge rest
  have hno_uv : ∀ q : List V, (a ∉ q ∨ b ∉ q) → u ∉ q → v ∉ q →
      u ∉ spliceEdge u v a b q ∧ v ∉ spliceEdge u v a b q := by
    intro q hab_no huq hvq
    induction q with
    | nil => simp [spliceEdge]
    | cons x rest ih =>
      cases rest with
      | nil =>
        simp only [spliceEdge, List.mem_singleton]
        exact ⟨fun h => huq (by simp [h]), fun h => hvq (by simp [h])⟩
      | cons y ys =>
        have hab' : a ∉ y :: ys ∨ b ∉ y :: ys := by
          rcases hab_no with ha | hb
          · exact Or.inl (fun h => ha (List.mem_cons_of_mem x h))
          · exact Or.inr (fun h => hb (List.mem_cons_of_mem x h))
        have hrec := ih hab' (fun h => huq (List.mem_cons_of_mem x h)) (fun h => hvq (List.mem_cons_of_mem x h))
        unfold spliceEdge
        split
        · next h =>
          rcases hab_no with ha | hb
          · exact False.elim (ha (by simp [h.1]))
          · exact False.elim (hb (by simp [h.2]))
        · split
          · next h =>
            rcases hab_no with ha | hb
            · exact False.elim (ha (by simp [h.2]))
            · exact False.elim (hb (by simp [h.1]))
          · simp only [List.mem_cons, not_or]
            exact ⟨⟨fun h => huq (by simp [h]), hrec.1⟩, ⟨fun h => hvq (by simp [h]), hrec.2⟩⟩
  induction p with
  | nil => simp [spliceEdge]
  | cons x rest ih =>
    cases rest with
    | nil => simp [spliceEdge]
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      have hu' : u ∉ y :: ys := fun h => hu_not (List.mem_cons_of_mem x h)
      have hv' : v ∉ y :: ys := fun h => hv_not (List.mem_cons_of_mem x h)
      have hrec := ih hnd.2 hu' hv'
      unfold spliceEdge
      split
      · next h =>
        rcases h with ⟨hxa, hyb⟩
        subst x; subst y
        have hno := hno_uv (b :: ys) (Or.inl hnd.1) hu' hv'
        simp only [List.nodup_cons, List.mem_cons, not_or]
        have ha_not_sp : a ∉ spliceEdge u v a b (b :: ys) := by
          intro hm
          rcases spliceEdge_mem_subset u v a b (b :: ys) a hm with h1 | h2 | h3
          · exact hnd.1 h1
          · exact hu_not (by simp [h2])
          · exact hv_not (by simp [h3])
        exact ⟨⟨fun h => hu_not (by simp [h]), fun h => hv_not (by simp [h]), ha_not_sp⟩,
               ⟨huv, hno.1⟩, hno.2, hrec⟩
      · split
        · next h =>
          rcases h with ⟨hxb, hya⟩
          subst x; subst y
          have hno := hno_uv (a :: ys) (Or.inr hnd.1) hu' hv'
          simp only [List.nodup_cons, List.mem_cons, not_or]
          have hb_not_sp : b ∉ spliceEdge u v a b (a :: ys) := by
            intro hm
            rcases spliceEdge_mem_subset u v a b (a :: ys) b hm with h1 | h2 | h3
            · exact hnd.1 h1
            · exact hu_not (by simp [h2])
            · exact hv_not (by simp [h3])
          exact ⟨⟨fun h => hv_not (by simp [h]), fun h => hu_not (by simp [h]), hb_not_sp⟩,
                 ⟨huv.symm, hno.2⟩, hno.1, hrec⟩
        · rw [List.nodup_cons]
          refine ⟨?_, hrec⟩
          intro hm
          rcases spliceEdge_mem_subset u v a b (y :: ys) x hm with h1 | rfl | rfl
          · exact hnd.1 h1
          · exact hu_not (List.mem_cons_self ..)
          · exact hv_not (List.mem_cons_self ..)

def addEdgeGraph (G : SimpleGraph V) (a b : V) (hab : a ≠ b) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  symm := by
    intro x y h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless := by
    intro x h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless x h
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)

theorem spliceEdge_adjChain
    (hab : a ≠ b)
    (hau : G.Adj a u) (huv_adj : G.Adj u v) (hvb_adj : G.Adj v b)
    (p : List V) (hch : AdjChain (addEdgeGraph G a b hab) p) :
    AdjChain G (spliceEdge u v a b p) := by
  induction p with
  | nil => simp [spliceEdge, AdjChain]
  | cons x rest ih =>
    cases rest with
    | nil => simp [spliceEdge, AdjChain]
    | cons y ys =>
      have hxy := hch.1
      have hrec := ih hch.2
      unfold spliceEdge
      split
      · next h =>
        rcases h with ⟨hxa, hyb⟩
        subst x; subst y
        have hne : spliceEdge u v a b (b :: ys) ≠ [] := spliceEdge_ne_nil u v a b (b :: ys) (by simp)
        have hhd : (spliceEdge u v a b (b :: ys)).head hne = b := spliceEdge_head u v a b (b :: ys) (by simp)
        cases hsp : spliceEdge u v a b (b :: ys) with
        | nil => exact False.elim (hne hsp)
        | cons z zs =>
          have hzb : z = b := by simpa [hsp] using hhd
          subst z
          exact ⟨hau, huv_adj, hvb_adj, by rwa [hsp] at hrec⟩
      · split
        · next h =>
          rcases h with ⟨hxb, hya⟩
          subst x; subst y
          have hne : spliceEdge u v a b (a :: ys) ≠ [] := spliceEdge_ne_nil u v a b (a :: ys) (by simp)
          have hhd : (spliceEdge u v a b (a :: ys)).head hne = a := spliceEdge_head u v a b (a :: ys) (by simp)
          cases hsp : spliceEdge u v a b (a :: ys) with
          | nil => exact False.elim (hne hsp)
          | cons z zs =>
            have hza : z = a := by simpa [hsp] using hhd
            subst z
            exact ⟨G.symm hvb_adj, G.symm huv_adj, G.symm hau, by rwa [hsp] at hrec⟩
        · next h1 h2 =>
          have hxy_G : G.Adj x y := by
            rcases hxy with h | h | h
            · exact h
            · exact False.elim (h1 h)
            · exact False.elim (h2 h)
          have hne : spliceEdge u v a b (y :: ys) ≠ [] := spliceEdge_ne_nil u v a b (y :: ys) (by simp)
          have hhd : (spliceEdge u v a b (y :: ys)).head hne = y := spliceEdge_head u v a b (y :: ys) (by simp)
          cases hsp : spliceEdge u v a b (y :: ys) with
          | nil => exact False.elim (hne hsp)
          | cons z zs =>
            have hzy : z = y := by simpa [hsp] using hhd
            subst hzy
            exact ⟨hxy_G, by rwa [hsp] at hrec⟩

theorem adj_deg2_pathCover_lift
    (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) (hub : u ≠ b) (hvb : v ≠ b) (hab : a ≠ b)
    (hau : G.Adj a u) (huv_adj : G.Adj u v) (hvb_adj : G.Adj v b)
    (P' : List (List (VDel2 u v))) (hP' : IsPathCover (contractedEdgeGraph G u v a b hab) P') :
    ∃ P : List (List V), IsPathCover G P ∧ P.length ≤ P'.length + 1 := by
  rcases hP' with ⟨hpaths, hpd, hcov⟩
  let lift : List (VDel2 u v) → List V := List.map Subtype.val
  let sp : List (VDel2 u v) → List V := fun q => spliceEdge u v a b (lift q)
  have hnot_uv : ∀ q : List (VDel2 u v), u ∉ lift q ∧ v ∉ lift q := by
    intro q
    constructor <;> (intro h; rcases List.mem_map.mp h with ⟨z, _, hz⟩; first | exact z.property.1 hz | exact z.property.2 hz)
  have hlift_nd : ∀ q : List (VDel2 u v), q.Nodup → (lift q).Nodup :=
    fun _ h => nodup_map_of_inj (fun _ _ heq => Subtype.ext heq) h
  have hlift_ch : ∀ q : List (VDel2 u v),
      AdjChain (contractedEdgeGraph G u v a b hab) q → AdjChain (addEdgeGraph G a b hab) (lift q) := by
    intro q hch
    induction q with
    | nil => trivial
    | cons x rest ih =>
      cases rest with
      | nil => trivial
      | cons y ys => exact ⟨hch.1, ih hch.2⟩
  have hsp_path : ∀ q ∈ P', IsPath G (sp q) := by
    intro q hq
    have ⟨hne, hnd, hch⟩ := hpaths q hq
    have hne_l : lift q ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
    refine ⟨spliceEdge_ne_nil u v a b (lift q) hne_l,
            spliceEdge_nodup u v a b (lift q) huv hab (hlift_nd q hnd) (hnot_uv q).1 (hnot_uv q).2,
            spliceEdge_adjChain G u v a b hab hau huv_adj hvb_adj (lift q) (hlift_ch q hch)⟩
  -- Key observation: at most ONE path in P' can contain both a and b, so at most ONE `sp q` contains u or v!
  have hsp_uses_ab : ∀ q : List (VDel2 u v), (u ∈ sp q ∨ v ∈ sp q) → a ∈ lift q ∧ b ∈ lift q := by
    intro q hmem
    have hno_ab : ∀ l : List V, (a ∉ l ∨ b ∉ l) → u ∉ l → v ∉ l →
        u ∉ spliceEdge u v a b l ∧ v ∉ spliceEdge u v a b l := by
      intro l hab_no hul hvl
      induction l with
      | nil => simp [spliceEdge]
      | cons x rest ih =>
        cases rest with
        | nil =>
          simp only [spliceEdge, List.mem_singleton]
          exact ⟨fun h => hul (by simp [h]), fun h => hvl (by simp [h])⟩
        | cons y ys =>
          have hab' : a ∉ y :: ys ∨ b ∉ y :: ys := by
            rcases hab_no with ha | hb
            · exact Or.inl (fun h => ha (List.mem_cons_of_mem x h))
            · exact Or.inr (fun h => hb (List.mem_cons_of_mem x h))
          have hrec := ih hab' (fun h => hul (List.mem_cons_of_mem x h)) (fun h => hvl (List.mem_cons_of_mem x h))
          unfold spliceEdge
          split
          · next h =>
            rcases hab_no with ha | hb
            · exact False.elim (ha (by simp [h.1]))
            · exact False.elim (hb (by simp [h.2]))
          · split
            · next h =>
              rcases hab_no with ha | hb
              · exact False.elim (ha (by simp [h.2]))
              · exact False.elim (hb (by simp [h.1]))
            · simp only [List.mem_cons, not_or]
              exact ⟨⟨fun h => hul (by simp [h]), hrec.1⟩, ⟨fun h => hvl (by simp [h]), hrec.2⟩⟩
    constructor
    · apply Classical.byContradiction
      intro ha_not
      have h := hno_ab (lift q) (Or.inl ha_not) (hnot_uv q).1 (hnot_uv q).2
      rcases hmem with hu | hv
      · exact h.1 hu
      · exact h.2 hv
    · apply Classical.byContradiction
      intro hb_not
      have h := hno_ab (lift q) (Or.inr hb_not) (hnot_uv q).1 (hnot_uv q).2
      rcases hmem with hu | hv
      · exact h.1 hu
      · exact h.2 hv
  have hpd_sp : PairwiseDisjoint (P'.map sp) := by
    clear hpaths hcov hsp_path
    induction P' with
    | nil => trivial
    | cons r rs ih =>
      simp only [List.map_cons, PairwiseDisjoint] at hpd ⊢
      refine ⟨?_, ih hpd.2⟩
      intro q hq x hxr hxq
      rcases List.mem_map.mp hq with ⟨r', hr', rfl⟩
      rcases spliceEdge_mem_subset u v a b (lift r) x hxr with hxrL | rfl | rfl
      · rcases spliceEdge_mem_subset u v a b (lift r') x hxq with hxqL | rfl | rfl
        · rcases List.mem_map.mp hxrL with ⟨w1, hw1, rfl⟩
          rcases List.mem_map.mp hxqL with ⟨w2, hw2, hw12⟩
          exact hpd.1 r' hr' w1 hw1 (Subtype.ext hw12.symm ▸ hw2)
        · exact (hnot_uv r).1 hxrL
        · exact (hnot_uv r).2 hxrL
      · have hab1 := hsp_uses_ab r (Or.inl hxr)
        have hab2 := hsp_uses_ab r' (Or.inl hxq)
        rcases List.mem_map.mp hab1.1 with ⟨w1, hw1, hwa1⟩
        rcases List.mem_map.mp hab2.1 with ⟨w2, hw2, hwa2⟩
        exact hpd.1 r' hr' w1 hw1 (Subtype.ext (hwa2.trans hwa1.symm) ▸ hw2)
      · have hab1 := hsp_uses_ab r (Or.inr hxr)
        have hab2 := hsp_uses_ab r' (Or.inr hxq)
        rcases List.mem_map.mp hab1.1 with ⟨w1, hw1, hwa1⟩
        rcases List.mem_map.mp hab2.1 with ⟨w2, hw2, hwa2⟩
        exact hpd.1 r' hr' w1 hw1 (Subtype.ext (hwa2.trans hwa1.symm) ▸ hw2)
  by_cases huv_cov : ∃ q ∈ P', u ∈ sp q
  · -- Edge a-b WAS used! P = P'.map sp already covers u, v, and all of V in P'.length paths!
    rcases huv_cov with ⟨q₀, hq₀, hu_q₀⟩
    have hv_q₀ : v ∈ sp q₀ :=
      (spliceEdge_uses_iff u v a b (lift q₀) (hlift_nd q₀ (hpaths q₀ hq₀).2.1)
        (hnot_uv q₀).1 (hnot_uv q₀).2).mp hu_q₀
    refine ⟨P'.map sp, ⟨?_, hpd_sp, ?_⟩, by simp⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact hsp_path q hq
    · intro x
      by_cases hxu : x = u
      · exact ⟨sp q₀, List.mem_map_of_mem hq₀, hxu ▸ hu_q₀⟩
      · by_cases hxv : x = v
        · exact ⟨sp q₀, List.mem_map_of_mem hq₀, hxv ▸ hv_q₀⟩
        · obtain ⟨q, hq, hx_in⟩ := hcov ⟨x, hxu, hxv⟩
          exact ⟨sp q, List.mem_map_of_mem hq,
                 mem_spliceEdge_of_mem u v a b (lift q) x (List.mem_map_of_mem (f := Subtype.val) hx_in)⟩
  · -- Edge a-b was NOT used! Add the single path [u, v] => P'.length + 1 paths!
    have hno_u : ∀ q ∈ P', u ∉ sp q := fun q hq hu => huv_cov ⟨q, hq, hu⟩
    have hno_v : ∀ q ∈ P', v ∉ sp q := fun q hq hv =>
      hno_u q hq ((spliceEdge_uses_iff u v a b (lift q) (hlift_nd q (hpaths q hq).2.1)
        (hnot_uv q).1 (hnot_uv q).2).mpr hv)
    refine ⟨[u, v] :: P'.map sp, ⟨?_, ?_, ?_⟩, by simp⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨by simp, by simp [huv], ⟨huv_adj, trivial⟩⟩
      · rcases List.mem_map.mp hp' with ⟨q, hq, rfl⟩
        exact hsp_path q hq
    · refine ⟨?_, hpd_sp⟩
      intro p hp x hxuv hxp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxuv
      rcases hxuv with rfl | rfl
      · exact hno_u q hq hxp
      · exact hno_v q hq hxp
    · intro x
      by_cases hxu : x = u
      · exact ⟨[u, v], List.mem_cons_self .., by simp [hxu]⟩
      · by_cases hxv : x = v
        · exact ⟨[u, v], List.mem_cons_self .., by simp [hxv]⟩
        · obtain ⟨q, hq, hx_in⟩ := hcov ⟨x, hxu, hxv⟩
          exact ⟨sp q, List.mem_cons_of_mem _ (List.mem_map_of_mem hq),
                 mem_spliceEdge_of_mem u v a b (lift q) x (List.mem_map_of_mem (f := Subtype.val) hx_in)⟩

theorem adj_deg2_conjecture40_strict_step
    {p' b' f' p b_sz f : Nat}
    (hih : p' + b' + 1 ≤ 2 * f')
    (hp : p ≤ p' + 1) (hb : b_sz ≤ b' + 2) (hf : f' + 2 ≤ f) :
    p + b_sz + 2 ≤ 2 * f := by
  omega

end Lemma1

end SimpleGraph
end WOWII40

/-! ### Axiom Audit (confirming zero sorry / custom axiom / native_decide) -/
#print axioms WOWII40.SimpleGraph.false_twin_not_vertex_forest_critical
#print axioms WOWII40.SimpleGraph.almost_dominated_deg2_connected
#print axioms WOWII40.SimpleGraph.almost_dominated_deg2_forest_lift
#print axioms WOWII40.SimpleGraph.almost_dominated_deg2_bipartite_restrict
#print axioms WOWII40.SimpleGraph.almost_dominated_deg2_pathCover_lift
#print axioms WOWII40.SimpleGraph.almost_dominated_deg2_conjecture40_step
#print axioms WOWII40.SimpleGraph.hamiltonian_hall_module_connected
#print axioms WOWII40.SimpleGraph.hamiltonian_hall_module_bipartite
#print axioms WOWII40.SimpleGraph.hamiltonian_hall_module_forest_lift
#print axioms WOWII40.SimpleGraph.hamiltonian_hall_module_pathCover_lift
#print axioms WOWII40.SimpleGraph.hamiltonian_hall_module_conjecture40_step
#print axioms WOWII40.SimpleGraph.adj_deg2_connected
#print axioms WOWII40.SimpleGraph.adj_deg2_bipartite
#print axioms WOWII40.SimpleGraph.adj_deg2_forest_lift
#print axioms WOWII40.SimpleGraph.adj_deg2_bipartite_restrict
#print axioms WOWII40.SimpleGraph.adj_deg2_pathCover_lift
#print axioms WOWII40.SimpleGraph.adj_deg2_conjecture40_strict_step


