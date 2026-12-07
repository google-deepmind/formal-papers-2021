module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang
   Cheon, Suh-Ryung Kim, Bumtle Kang, "Structural properties of Toeplitz graphs",
   arXiv:2112.14371v1, https://arxiv.org/abs/2112.14371v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Interval Graphs and Closed-Interval Representations

Foundational definitions and chordality theorem for real interval graphs used in the formalization
of `arXiv:2112.14371v1`:

1. `IsIntervalRepr`: representation of `G : SimpleGraph V` as the intersection graph
   of a family of nonempty order-connected subsets (intervals) of `ℝ`.
2. `IsClosedIntervalRepr`: representation of `G` by closed real intervals
   `[l v, r v]`, together with the endpoint overlap criterion `isClosedIntervalRepr_iff_max_le_min`.
3. `IsIntervalGraph`: existence of a real interval representation, implied by
   `IsClosedIntervalRepr.isIntervalGraph`.
4. `IsIntervalGraph.isChordal`: every interval graph is chordal (no induced cycle of
   length `≥ 4`).
-/

public section

namespace Papers.arxiv_2112_14371

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A family `I : V → Set ℝ` is an **interval representation** of `G` if each `I v` is a nonempty
order-connected subset (interval) of `ℝ`, and distinct vertices `u ≠ v` are adjacent in `G` iff
`I u ∩ I v` is nonempty. -/
@[expose] def IsIntervalRepr (G : SimpleGraph V) (I : V → Set ℝ) : Prop :=
  (∀ v, (I v).Nonempty ∧ Set.OrdConnected (I v)) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty)

/-- Definitional expansion of `IsIntervalRepr`. -/
lemma isIntervalRepr_def (G : SimpleGraph V) (I : V → Set ℝ) :
    IsIntervalRepr G I =
      ((∀ v, (I v).Nonempty ∧ Set.OrdConnected (I v)) ∧
        ∀ u v, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty)) := rfl

/-- Endpoint pair `l r : V → ℝ` is a **closed-interval representation** of `G` if `l v ≤ r v` for
every `v` and distinct vertices `u ≠ v` are adjacent iff `Set.Icc (l u) (r u)` and
`Set.Icc (l v) (r v)` intersect. -/
@[expose] def IsClosedIntervalRepr (G : SimpleGraph V) (l r : V → ℝ) : Prop :=
  (∀ v, l v ≤ r v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)

/-- Definitional expansion of `IsClosedIntervalRepr`. -/
lemma isClosedIntervalRepr_def (G : SimpleGraph V) (l r : V → ℝ) :
    IsClosedIntervalRepr G l r =
      ((∀ v, l v ≤ r v) ∧
        ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)) := rfl

/-- Endpoint characterization of `IsClosedIntervalRepr`: closed intervals `[l u, r u]` and
`[l v, r v]` intersect iff `max (l u) (l v) ≤ min (r u) (r v)`. -/
theorem isClosedIntervalRepr_iff_max_le_min {l r : V → ℝ} :
    IsClosedIntervalRepr G l r ↔
      (∀ v, l v ≤ r v) ∧ ∀ u v, u ≠ v → (G.Adj u v ↔ max (l u) (l v) ≤ min (r u) (r v)) := by
  simp only [IsClosedIntervalRepr, Set.Icc_inter_Icc, Set.nonempty_Icc]

/-- Every closed-interval representation yields an interval representation. -/
theorem IsClosedIntervalRepr.isIntervalRepr {l r : V → ℝ} (h : IsClosedIntervalRepr G l r) :
    IsIntervalRepr G (fun v ↦ Set.Icc (l v) (r v)) :=
  ⟨fun v ↦ ⟨Set.nonempty_Icc.mpr (h.1 v), Set.ordConnected_Icc⟩, h.2⟩

/-- A simple graph `G` is an **interval graph** if it admits a real interval representation. -/
@[expose] def IsIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ I : V → Set ℝ, IsIntervalRepr G I

/-- Definitional expansion of `IsIntervalGraph`. -/
lemma isIntervalGraph_def (G : SimpleGraph V) :
    IsIntervalGraph G = ∃ I : V → Set ℝ, IsIntervalRepr G I := rfl

/-- Any graph admitting a closed-interval representation is an interval graph. -/
theorem IsClosedIntervalRepr.isIntervalGraph {l r : V → ℝ} (h : IsClosedIntervalRepr G l r) :
    IsIntervalGraph G :=
  ⟨fun v ↦ Set.Icc (l v) (r v), h.isIntervalRepr⟩

private lemma isIntervalRepr_neg {I : V → Set ℝ} (hI : IsIntervalRepr G I) :
    IsIntervalRepr G (fun v ↦ Neg.neg '' I v) := by
  refine ⟨fun v ↦ ⟨(hI.1 v).1.image _, ⟨?_⟩⟩, fun u v huv ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x hx
    refine ⟨-x, (hI.1 v).2.out hb ha ⟨le_neg.mp hx.2, neg_le.mp hx.1⟩, neg_neg x⟩
  · rw [hI.2 u v huv]
    refine ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨-x, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩, ?_⟩
    rintro ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    exact ⟨a, ha, (neg_inj.mp hba.symm) ▸ hb⟩

private lemma cycleGraph_not_adj_of_ge_three {L : ℕ} (hL : 4 ≤ L) {k : ℕ} (hk3 : 3 ≤ k)
    (hkL : k < L) : ¬ (cycleGraph L).Adj ⟨k, hkL⟩ ⟨1, by omega⟩ := by
  intro hadj
  have : NeZero L := ⟨by omega⟩
  have h1 : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with heq | heq
  · have hv := congrArg Fin.val heq
    simp only [Fin.val_add, h1] at hv
    by_cases h : k + 1 = L
    · rw [h, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hv := congrArg Fin.val heq
    simp only [Fin.val_add, h1] at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma cycleGraph_adj_succ {L : ℕ} (hL : 4 ≤ L) {k : ℕ} (hk : k + 1 < L) :
    (cycleGraph L).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  have : NeZero L := ⟨by omega⟩
  have h1 : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have heq : (⟨k + 1, hk⟩ : Fin L) = ⟨k, by omega⟩ + 1 := by
    ext
    rw [Fin.val_add, h1, Nat.mod_eq_of_lt hk]
  exact heq ▸ TauCeti.cycleGraph_adj_add_one (by omega) ⟨k, by omega⟩

private lemma cycleGraph_adj_last_zero {L : ℕ} (hL : 4 ≤ L) :
    (cycleGraph L).Adj ⟨L - 1, by omega⟩ ⟨0, by omega⟩ := by
  have : NeZero L := ⟨by omega⟩
  have h1 : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have heq : (⟨0, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ + 1 := by
    ext
    rw [Fin.val_add, h1, show L - 1 + 1 = L by omega, Nat.mod_self]
  exact heq ▸ TauCeti.cycleGraph_adj_add_one (by omega) ⟨L - 1, by omega⟩

private lemma not_cycleGraph_embedding_of_isIntervalRepr {L : ℕ} (hL : 4 ≤ L)
    (f : cycleGraph L ↪g G) {I : V → Set ℝ} (hI : IsIntervalRepr G I) : False := by
  have hJ_adj : ∀ {i j : Fin L}, i ≠ j → ((I (f i) ∩ I (f j)).Nonempty ↔ (cycleGraph L).Adj i j) :=
    fun {i j} hij ↦ (hI.2 (f i) (f j) (f.injective.ne hij)).symm.trans f.map_rel_iff'
  let v₀ : Fin L := ⟨0, by omega⟩
  let v₁ : Fin L := ⟨1, by omega⟩
  let v₂ : Fin L := ⟨2, by omega⟩
  have hadj01 : (cycleGraph L).Adj v₀ v₁ := cycleGraph_adj_succ hL (by omega)
  have hadj12 : (cycleGraph L).Adj v₁ v₂ := cycleGraph_adj_succ hL (by omega)
  have hnadj02 : ¬ (cycleGraph L).Adj v₀ v₂ := by
    intro h
    have : NeZero L := ⟨by omega⟩
    have h1 : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with heq | heq
    · have hv := congrArg Fin.val heq
      simp only [Fin.val_add, h1, v₀, v₂] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hv := congrArg Fin.val heq
      simp only [Fin.val_add, h1, v₀, v₂] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  obtain ⟨y, hy0, hy1⟩ := (hJ_adj (by simp [v₀, v₁])).mpr hadj01
  obtain ⟨x, hx1, hx2⟩ := (hJ_adj (by simp [v₁, v₂])).mpr hadj12
  have hdisj02 : Disjoint (I (f v₀)) (I (f v₂)) := Set.disjoint_iff_inter_eq_empty.mpr <|
    Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hnadj02 ((hJ_adj (by simp [v₀, v₂])).mp hne)
  have hyx_ne : y ≠ x := fun h ↦ Set.disjoint_left.mp hdisj02 hy0 (h ▸ hx2)
  wlog hyx : y < x generalizing I y x
  · exact this (isIntervalRepr_neg hI)
      (fun {i j} hij ↦ ((isIntervalRepr_neg hI).2 (f i) (f j) (f.injective.ne hij)).symm.trans
        f.map_rel_iff')
      (-y) ⟨y, hy0, rfl⟩ ⟨y, hy1, rfl⟩ (-x) ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩
      (Set.disjoint_left.mpr (by
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        exact Set.disjoint_left.mp hdisj02 ha (neg_inj.mp hba.symm ▸ hb)))
      (fun h ↦ hyx_ne (neg_inj.mp h))
      (neg_lt_neg (lt_of_le_of_ne (not_lt.mp hyx) hyx_ne.symm))
  have hIcc1 : Set.Icc y x ⊆ I (f v₁) := (hI.1 (f v₁)).2.out hy1 hx1
  have hgt_y : ∀ z ∈ I (f v₂), y < z := fun z hz ↦ by
    by_contra hle; push Not at hle
    exact Set.disjoint_left.mp hdisj02 hy0 ((hI.1 (f v₂)).2.out hz hx2 ⟨hle, hyx.le⟩)
  have hstep_gt : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkL : k < L),
      (∃ z ∈ I (f ⟨k, hkL⟩), y < z) → ∀ w ∈ I (f ⟨k, hkL⟩), x < w := by
    intro k hk3 hkL ⟨z, hz, hyz⟩ w hw
    have hdisj : Disjoint (I (f ⟨k, hkL⟩)) (I (f v₁)) := Set.disjoint_iff_inter_eq_empty.mpr <|
      Set.not_nonempty_iff_eq_empty.mp fun hne ↦
        cycleGraph_not_adj_of_ge_three hL hk3 hkL
          ((hJ_adj (by simp [Fin.ext_iff]; omega)).mp hne)
    have hxz : x < z := by
      by_contra hzx; push Not at hzx
      exact Set.disjoint_left.mp hdisj hz (hIcc1 ⟨hyz.le, hzx⟩)
    by_contra hwx; push Not at hwx
    have hwy : w < y := by
      by_contra hyw; push Not at hyw
      exact Set.disjoint_left.mp hdisj hw (hIcc1 ⟨hyw, hwx⟩)
    exact Set.disjoint_left.mp hdisj
      ((hI.1 (f ⟨k, hkL⟩)).2.out hw hz ⟨(hwy.trans hyx).le, hxz.le⟩) hx1
  have hind : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkL : k < L), ∀ w ∈ I (f ⟨k, hkL⟩), x < w := by
    intro k
    induction k with
    | zero => intro hk3; omega
    | succ k ih =>
      intro hk3 hkL
      by_cases hk2 : k = 2
      · subst hk2
        obtain ⟨z, hz2, hz3⟩ := (hJ_adj (by simp [Fin.ext_iff])).mpr
          (cycleGraph_adj_succ hL hkL)
        exact hstep_gt 3 le_rfl hkL ⟨z, hz3, hgt_y z hz2⟩
      · obtain ⟨z, hzk, hzk1⟩ := (hJ_adj (by simp [Fin.ext_iff])).mpr
          (cycleGraph_adj_succ hL hkL)
        have hxz := ih (by omega) (by omega) z hzk
        exact hstep_gt (k + 1) hk3 hkL ⟨z, hzk1, hyx.trans hxz⟩
  obtain ⟨z, hz_last, hz0⟩ := (hJ_adj (by simp [Fin.ext_iff]; omega)).mpr
    (cycleGraph_adj_last_zero hL)
  have hxz : x < z := hind (L - 1) (by omega) (by omega) z hz_last
  exact Set.disjoint_left.mp hdisj02 ((hI.1 (f v₀)).2.out hy0 hz0 ⟨hyx.le, hxz.le⟩) hx2

/-- Every real interval graph is chordal. -/
theorem IsIntervalGraph.isChordal (hG : IsIntervalGraph G) : G.IsChordal := by
  rcases hG with ⟨I, hI⟩
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  exact fun L hL ↦ ⟨fun f ↦ not_cycleGraph_embedding_of_isIntervalRepr hL f hI⟩

end Papers.arxiv_2112_14371
