module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08943.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Data.Finset.Sort

/-!
# Stepwise Bound Increments and Cyclic Column Contraction

Column-deletion and cycle-contraction infrastructure for inductive lower-bound proofs on
$G \mathbin{\square} C_{n_0}$, proved under standard Lean axioms:
1. **Stepwise increment supremum (`boundStepMax`)**: defines
   $m_i = \sup_{n \ge n_0} (B(n) - B(n - i)) \in \mathbb{N}_\infty$ and proves its exact
   equivalence to the signed integer maximum $\max_{n \ge n_0} (B(n) - B(n - i)) \in \mathbb{Z}$
   whenever bounded above (and $\infty$ otherwise).
2. **Range-density column ordering and strip compression**: orders active columns of
   $R \subseteq V \times \mathrm{Fin}\,k$ by decreasing intersection count (`sortedRangeCols`) and
   reindexes undeleted strip columns (`stripRetainedIndex`, `deleteStripColsSet`).
3. **Nearest-undeleted cycle contraction**: establishes the circular distance contraction
   inequality along `undeletedColOrderIso` and `nearestUndeletedCol` on `cycleGraph`, and proves
   that `contractCycleBroadcast` preserves broadcast strength bounds, never increases
   `broadcastCost`, and dominates the complement of the retained target set.

## Main declarations

- **Stepwise bound increments**: `Papers.arxiv_2110_08943.boundStepMax`,
  `Papers.arxiv_2110_08943.boundStepMax_anti`,
  `Papers.arxiv_2110_08943.le_add_boundStepMax`,
  `Papers.arxiv_2110_08943.coe_nat_eq_boundStepMax_iff_int`,
  `Papers.arxiv_2110_08943.boundStepMax_eq_top_iff_int`.
- **Sorted strip columns and compression**: `Papers.arxiv_2110_08943.colRangeCount`,
  `Papers.arxiv_2110_08943.sortedRangeCols`,
  `Papers.arxiv_2110_08943.stripRetainedIndex`,
  `Papers.arxiv_2110_08943.deleteStripColsSet`,
  `Papers.arxiv_2110_08943.three_le_sub_card_of_le`.
- **Cycle column contraction**: `Papers.arxiv_2110_08943.undeletedColOrderIso`,
  `Papers.arxiv_2110_08943.cyclicArc`,
  `Papers.arxiv_2110_08943.val_sub_undeletedColOrderIso`,
  `Papers.arxiv_2110_08943.nearestUndeletedCol`,
  `Papers.arxiv_2110_08943.cycleDist_undeletedColOrderIso_nearestUndeletedCol_le`,
  `Papers.arxiv_2110_08943.contractCycleBroadcast`,
  `Papers.arxiv_2110_08943.broadcastCost_contractCycleBroadcast_le`,
  `Papers.arxiv_2110_08943.contractCycleBroadcast_dominates_sdiff`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943v4`):
- ``: `boundStepMax`, `coe_nat_eq_boundStepMax_iff_int`,
  `boundStepMax_eq_top_iff_int`.
- ``: `colRangeCount`, `sortedRangeCols`, `stripRetainedIndex`,
  `deleteStripColsSet`.
- ``, ``: `three_le_sub_card_of_le`,
  `undeletedColOrderIso`, `nearestUndeletedCol`,
  `cycleDist_undeletedColOrderIso_nearestUndeletedCol_le`, `contractCycleBroadcast`,
  `broadcastCost_contractCycleBroadcast_le`, `contractCycleBroadcast_dominates_sdiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Stepwise Bound Increments and Signed Difference Equivalence -/

section StepwiseIncrements

/-- Stepwise increment bound $m_i = \sup_{n \ge n_0} (B(n) - B(n - i)) \in \mathbb{N}_\infty$. -/
noncomputable def boundStepMax (B : ℕ → ℕ) (n₀ i : ℕ) : ℕ∞ :=
  ⨆ n ∈ Set.Ici n₀, (((B n - B (n - i) : ℕ) : ℕ∞))

lemma boundStepMax_def (B : ℕ → ℕ) (n₀ i : ℕ) :
    boundStepMax B n₀ i = ⨆ n ∈ Set.Ici n₀, (((B n - B (n - i) : ℕ) : ℕ∞)) := Eq.symm rfl

lemma boundStepMax_anti (B : ℕ → ℕ) {n₀ n₁ : ℕ} (hle : n₀ ≤ n₁) (i : ℕ) :
    boundStepMax B n₁ i ≤ boundStepMax B n₀ i :=
  iSup₂_le fun n hn ↦ le_iSup₂_of_le n (Set.mem_Ici.mpr (hle.trans (Set.mem_Ici.mp hn))) le_rfl

lemma le_add_boundStepMax (B : ℕ → ℕ) (n₀ i : ℕ) :
    (B n₀ : ℕ∞) ≤ (B (n₀ - i) : ℕ∞) + boundStepMax B n₀ i := by
  have h1 : (((B n₀ - B (n₀ - i) : ℕ) : ℕ∞)) ≤ boundStepMax B n₀ i :=
    le_iSup₂_of_le n₀ (Set.mem_Ici.mpr le_rfl) le_rfl
  have h2 : (B n₀ : ℕ∞) ≤ (B (n₀ - i) : ℕ∞) + (((B n₀ - B (n₀ - i) : ℕ) : ℕ∞)) := by
    exact_mod_cast (by omega : B n₀ ≤ B (n₀ - i) + (B n₀ - B (n₀ - i)))
  exact h2.trans (add_le_add le_rfl h1)

private lemma exists_ge_sub_le_apply (B : ℕ → ℕ) (n₀ i : ℕ) :
    ∃ n ≥ n₀, B (n - i) ≤ B n := by
  by_contra h
  push Not at h
  have hdec : ∀ t : ℕ, B (n₀ + t * i) + t ≤ B n₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : B (n₀ + (t + 1) * i) < B (n₀ + t * i) := by
        have hn : n₀ ≤ n₀ + (t + 1) * i := Nat.le_add_right _ _
        have hsub : n₀ + (t + 1) * i - i = n₀ + t * i := by
          rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
        simpa [hsub] using h (n₀ + (t + 1) * i) hn
      omega
  have hbad := hdec (B n₀ + 1)
  omega

/-- Exact equivalence between `boundStepMax B n₀ i = (M : ℕ∞)` and `(M : ℤ)` being the maximum of
the signed step differences `(B n : ℤ) - (B (n - i) : ℤ)` over `n ≥ n₀`. -/
theorem coe_nat_eq_boundStepMax_iff_int (B : ℕ → ℕ) (n₀ i M : ℕ) :
    boundStepMax B n₀ i = (M : ℕ∞) ↔
      (∀ n ≥ n₀, (B n : ℤ) - (B (n - i) : ℤ) ≤ (M : ℤ)) ∧
        ∃ n ≥ n₀, (B n : ℤ) - (B (n - i) : ℤ) = (M : ℤ) := by
  constructor
  · intro hsup
    have hupper : ∀ n ≥ n₀, (B n : ℤ) - (B (n - i) : ℤ) ≤ (M : ℤ) := by
      intro n hn
      have hle_enat : (((B n - B (n - i) : ℕ) : ℕ∞)) ≤ (M : ℕ∞) :=
        hsup ▸ le_iSup₂_of_le n (Set.mem_Ici.mpr hn) le_rfl
      have hle_nat : B n - B (n - i) ≤ M := Nat.cast_le.mp hle_enat
      omega
    refine ⟨hupper, ?_⟩
    rcases M with _ | k
    · obtain ⟨n, hn, hle⟩ := exists_ge_sub_le_apply B n₀ i
      have hup := hupper n hn
      exact ⟨n, hn, by omega⟩
    · by_contra hno
      push Not at hno
      have hle_k : boundStepMax B n₀ i ≤ (k : ℕ∞) := by
        rw [boundStepMax_def]
        refine iSup₂_le fun n hn ↦ Nat.cast_le.mpr ?_
        have hup := hupper n (Set.mem_Ici.mp hn)
        have hne := hno n (Set.mem_Ici.mp hn)
        omega
      rw [hsup] at hle_k
      have hbad : k + 1 ≤ k := Nat.cast_le.mp hle_k
      omega
  · rintro ⟨hupper, n₁, hn₁, heq⟩
    refine le_antisymm ?_ ?_
    · rw [boundStepMax_def]
      refine iSup₂_le fun n hn ↦ Nat.cast_le.mpr ?_
      have hup := hupper n (Set.mem_Ici.mp hn)
      omega
    · have hnat : B n₁ - B (n₁ - i) = M := by omega
      rw [boundStepMax_def]
      exact le_iSup₂_of_le n₁ (Set.mem_Ici.mpr hn₁) (by simp [hnat])

/-- `boundStepMax B n₀ i = ⊤` if and only if the signed step differences
`(B n : ℤ) - (B (n - i) : ℤ)` are unbounded above on `n ≥ n₀`. -/
theorem boundStepMax_eq_top_iff_int (B : ℕ → ℕ) (n₀ i : ℕ) :
    boundStepMax B n₀ i = ⊤ ↔
      ∀ M : ℤ, ∃ n ≥ n₀, M < (B n : ℤ) - (B (n - i) : ℤ) := by
  constructor
  · intro htop M
    by_contra hno
    push Not at hno
    let K : ℕ := M.toNat
    have hle : boundStepMax B n₀ i ≤ (K : ℕ∞) := by
      rw [boundStepMax_def]
      refine iSup₂_le fun n hn ↦ Nat.cast_le.mpr ?_
      have hup := hno n (Set.mem_Ici.mp hn)
      omega
    rw [htop, top_le_iff] at hle
    exact ENat.natCast_ne_top K hle
  · intro hunb
    by_contra hne
    let K : ℕ := (boundStepMax B n₀ i).toNat
    have hK : boundStepMax B n₀ i = (K : ℕ∞) := (ENat.natCast_toNat hne).symm
    obtain ⟨n, hn, hgt⟩ := hunb (K : ℤ)
    have hle_enat : (((B n - B (n - i) : ℕ) : ℕ∞)) ≤ (K : ℕ∞) :=
      hK ▸ le_iSup₂_of_le n (Set.mem_Ici.mpr hn) le_rfl
    have hle_nat : B n - B (n - i) ≤ K := Nat.cast_le.mp hle_enat
    omega

end StepwiseIncrements

/-! ### 2. Sorted Strip Columns and Residual Target Compression -/

section StripColumnCompression

/-- Number of vertices of `R ⊆ V × Fin k` lying in column `j`. -/
noncomputable def colRangeCount {V : Type*} [Fintype V] {k : ℕ}
    (R : Set (V × Fin k)) (j : Fin k) : ℕ := by
  classical exact (Finset.univ.filter fun v : V ↦ (v, j) ∈ R).card

lemma colRangeCount_def {V : Type*} [Fintype V] {k : ℕ}
    (R : Set (V × Fin k)) (j : Fin k) :
    colRangeCount R j =
      (have := Classical.propDecidable; (Finset.univ.filter fun v : V ↦ (v, j) ∈ R).card) :=
  Eq.symm rfl

lemma colRangeCount_eq_card_filter {V : Type*} [Fintype V] {k : ℕ}
    (R : Set (V × Fin k)) [DecidablePred (· ∈ R)] (j : Fin k) :
    colRangeCount R j = (Finset.univ.filter fun v : V ↦ (v, j) ∈ R).card := by
  classical
  dsimp [colRangeCount]
  congr 1; ext v; simp

/-- Columns of `Fin k` containing at least one vertex of `R`, sorted in descending order of
`colRangeCount R` with ties resolved by `j₁ < j₂`. -/
noncomputable def sortedRangeCols {V : Type*} [Fintype V] {k : ℕ}
    (R : Set (V × Fin k)) : List (Fin k) :=
  ((List.finRange k).filter (fun j ↦ decide (0 < colRangeCount R j))).mergeSort
    (fun j₁ j₂ ↦
      decide (colRangeCount R j₂ < colRangeCount R j₁ ∨
        (colRangeCount R j₁ = colRangeCount R j₂ ∧ j₁ ≤ j₂)))

lemma sortedRangeCols_def {V : Type*} [Fintype V] {k : ℕ} (R : Set (V × Fin k)) :
    sortedRangeCols R =
      ((List.finRange k).filter (fun j ↦ decide (0 < colRangeCount R j))).mergeSort
        (fun j₁ j₂ ↦
          decide (colRangeCount R j₂ < colRangeCount R j₁ ∨
            (colRangeCount R j₁ = colRangeCount R j₂ ∧ j₁ ≤ j₂))) := Eq.symm rfl

lemma nodup_sortedRangeCols {V : Type*} [Fintype V] {k : ℕ} (R : Set (V × Fin k)) :
    (sortedRangeCols R).Nodup :=
  List.nodup_mergeSort.mpr ((List.nodup_finRange k).filter _)

lemma length_sortedRangeCols_le {V : Type*} [Fintype V] {k : ℕ} (R : Set (V × Fin k)) :
    (sortedRangeCols R).length ≤ k := by
  rw [sortedRangeCols_def, List.length_mergeSort]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

lemma card_toFinset_take_sortedRangeCols {V : Type*} [Fintype V] {k : ℕ}
    (R : Set (V × Fin k)) {i : ℕ} (hi : i ≤ (sortedRangeCols R).length) :
    ((sortedRangeCols R).take i).toFinset.card = i := by
  rw [List.toFinset_card_of_nodup
      (List.Nodup.sublist (List.take_sublist i _) (nodup_sortedRangeCols R)),
    List.length_take_of_le hi]

/-- Compressed `0`-based column index of `j : Fin k` after deleting the column set `S`. -/
def stripRetainedIndex {k : ℕ} (S : Finset (Fin k)) (j : Fin k) : ℕ :=
  j.val - (S.filter (· < j)).card

lemma stripRetainedIndex_def {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    stripRetainedIndex S j = j.val - (S.filter (· < j)).card := Eq.symm rfl

/-- Residual target set $R' \subseteq V \times \mathrm{Fin}\,m$ obtained from `R` after deleting
the column set `S` and reindexing undeleted columns in increasing order. -/
def deleteStripColsSet {V : Type*} {k m : ℕ} (S : Finset (Fin k))
    (R : Set (V × Fin k)) : Set (V × Fin m) :=
  {y | ∃ j : Fin k, j ∉ S ∧ stripRetainedIndex S j = y.2.val ∧ (y.1, j) ∈ R}

lemma deleteStripColsSet_def {V : Type*} {k m : ℕ} (S : Finset (Fin k))
    (R : Set (V × Fin k)) :
    deleteStripColsSet (m := m) S R =
      {y | ∃ j : Fin k, j ∉ S ∧ stripRetainedIndex S j = y.2.val ∧ (y.1, j) ∈ R} := Eq.symm rfl

@[simp, grind =] lemma mem_deleteStripColsSet {V : Type*} {k m : ℕ} {S : Finset (Fin k)}
    {R : Set (V × Fin k)} {y : V × Fin m} :
    y ∈ deleteStripColsSet S R ↔
      ∃ j : Fin k, j ∉ S ∧ stripRetainedIndex S j = y.2.val ∧ (y.1, j) ∈ R := Iff.rfl

/-- Well-definedness of the contracted cycle length: when `k + 3 ≤ n₀` and `s ≤ k`, at least `3`
columns remain (`3 ≤ n₀ - s`). -/
theorem three_le_sub_card_of_le {k n₀ s : ℕ} (hn₀ : k + 3 ≤ n₀) (hs : s ≤ k) :
    3 ≤ n₀ - s := by
  omega

end StripColumnCompression

/-! ### 3. Nearest-Undeleted Cycle Contraction -/

section CycleContraction

private lemma card_undeleted_fin {n₀ : ℕ} (S : Finset (Fin n₀)) :
    Fintype.card {c : Fin n₀ // c ∉ S} = n₀ - S.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Canonical order isomorphism mapping undeleted columns `{c : Fin n₀ // c ∉ S}` to
`Fin (n₀ - S.card)`. -/
def undeletedColOrderIso {n₀ : ℕ} (S : Finset (Fin n₀)) :
    {c : Fin n₀ // c ∉ S} ≃o Fin (n₀ - S.card) :=
  (Fintype.orderIsoFinOfCardEq {c : Fin n₀ // c ∉ S} (card_undeleted_fin S)).symm

lemma val_undeletedColOrderIso {n₀ : ℕ} (S : Finset (Fin n₀)) (c : {c : Fin n₀ // c ∉ S}) :
    (undeletedColOrderIso S c).val = stripRetainedIndex S c.val := by
  let e := undeletedColOrderIso S
  have h1 : (e c).val = (Finset.Iio (e c)).card := (Fin.card_Iio (e c)).symm
  have h2 : (Finset.Iio (e c)).card = (Finset.Iio c).card := by
    refine Finset.card_bij (fun d _ ↦ e.symm d) (fun d hd ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun x hx ↦ ⟨e x, ?_, e.symm_apply_apply x⟩)
    · rw [Finset.mem_Iio] at hd ⊢
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact hd
    · rw [Finset.mem_Iio] at hx ⊢
      exact e.lt_iff_lt.mpr hx
  have h3 : (Finset.Iio c).card = ((Finset.Iio c.val) \ S).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
    · rw [Finset.mem_Iio] at hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Iio.mpr hx, x.2⟩
    · rw [Finset.mem_sdiff, Finset.mem_Iio] at hy
      exact ⟨⟨y, hy.2⟩, Finset.mem_Iio.mpr hy.1, rfl⟩
  have hsub : S.filter (· < c.val) = S ∩ Finset.Iio c.val := by
    ext y; simp [Finset.mem_Iio]
  have h4 : ((Finset.Iio c.val) \ S).card = stripRetainedIndex S c.val := by
    rw [Finset.card_sdiff, Fin.card_Iio, ← hsub, stripRetainedIndex_def]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Directed forward cyclic arc `[x, y)` on `Fin n₀`, consisting of all `z : Fin n₀` whose cyclic
offset `(z - x).val` is strictly smaller than `(y - x).val`. -/
def cyclicArc {n₀ : ℕ} (x y : Fin n₀) : Finset (Fin n₀) :=
  Finset.univ.filter fun z : Fin n₀ ↦ (z - x).val < (y - x).val

lemma cyclicArc_def {n₀ : ℕ} (x y : Fin n₀) :
    cyclicArc x y = Finset.univ.filter fun z : Fin n₀ ↦ (z - x).val < (y - x).val := Eq.symm rfl

@[simp, grind =] lemma mem_cyclicArc {n₀ : ℕ} {x y z : Fin n₀} :
    z ∈ cyclicArc x y ↔ (z - x).val < (y - x).val := by
  simp [cyclicArc]

lemma card_cyclicArc {n₀ : ℕ} (x y : Fin n₀) :
    (cyclicArc x y).card = (y - x).val := by
  have := x.neZero
  rw [← Fin.card_Iio (y - x)]
  refine Finset.card_bij (fun z _ ↦ z - x) (fun z hz ↦ ?_)
    (fun _ _ _ _ h ↦ sub_left_injective h) (fun w hw ↦ ⟨w + x, ?_, add_sub_cancel_right w x⟩)
  · exact Finset.mem_Iio.mpr (mem_cyclicArc.mp hz)
  · simp [add_sub_cancel_right, Finset.mem_Iio.mp hw]

private lemma cyclicArc_eq_Ico_of_lt {n₀ : ℕ} {a b : Fin n₀} (hab : a < b) :
    cyclicArc a b = Finset.Ico a b := by
  ext z
  simp only [mem_cyclicArc, Finset.mem_Ico]
  rw [Fin.coe_sub_iff_le.mpr hab.le]
  rcases le_or_gt a z with haz | hza
  · rw [Fin.coe_sub_iff_le.mpr haz]
    exact ⟨fun h ↦ ⟨haz, Fin.lt_def.mpr (by omega)⟩, fun ⟨_, hzb⟩ ↦ by omega⟩
  · rw [Fin.coe_sub_iff_lt.mpr hza]
    exact ⟨fun h ↦ by omega, fun ⟨haz, _⟩ ↦ absurd haz (not_le_of_gt hza)⟩

private lemma cyclicArc_eq_sdiff_Ico_of_gt {n₀ : ℕ} {a b : Fin n₀} (hba : b < a) :
    cyclicArc a b = Finset.univ \ Finset.Ico b a := by
  ext z
  simp only [mem_cyclicArc, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_Ico]
  rw [Fin.coe_sub_iff_lt.mpr hba]
  rcases le_or_gt a z with haz | hza
  · rw [Fin.coe_sub_iff_le.mpr haz]
    exact ⟨fun _ ⟨_, hza'⟩ ↦ absurd haz (not_le_of_gt hza'), fun _ ↦ by omega⟩
  · rw [Fin.coe_sub_iff_lt.mpr hza]
    refine ⟨fun h ⟨hbz, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · have : b.val ≤ z.val := hbz; omega
    · have hlt : z < b := lt_of_not_ge fun hbz ↦ h ⟨hbz, hza⟩
      have : z.val < b.val := hlt; omega

/-- Forward cyclic offset between reindexed undeleted columns equals the number of undeleted
columns lying in `cyclicArc a.val b.val`. -/
lemma val_sub_undeletedColOrderIso {n₀ : ℕ} (S : Finset (Fin n₀))
    (a b : {c : Fin n₀ // c ∉ S}) :
    (undeletedColOrderIso S b - undeletedColOrderIso S a).val =
      ((Finset.univ \ S) ∩ cyclicArc a.val b.val).card := by
  let e := undeletedColOrderIso S
  have := a.val.neZero
  have := (e a).neZero
  let U : Finset (Fin n₀) := Finset.univ \ S
  have hU_card : U.card = n₀ - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have he_Iio : ∀ x : {c : Fin n₀ // c ∉ S}, (e x).val = (U ∩ Finset.Iio x.val).card := by
    intro x
    rw [val_undeletedColOrderIso, stripRetainedIndex_def]
    have h1 : U ∩ Finset.Iio x.val = Finset.Iio x.val \ S := by ext z; simp [U, and_comm]
    have h2 : S.filter (· < x.val) = S ∩ Finset.Iio x.val := by ext z; simp [Finset.mem_Iio]
    rw [h1, Finset.card_sdiff, Fin.card_Iio, ← h2]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have he_lt : e a < e b := e.lt_iff_lt.mpr hab
    rw [Fin.coe_sub_iff_le.mpr he_lt.le, he_Iio b, he_Iio a, cyclicArc_eq_Ico_of_lt hab]
    have hsub : U ∩ Finset.Iio a.val ⊆ U ∩ Finset.Iio b.val :=
      Finset.inter_subset_inter_left (Finset.Iio_subset_Iio hab.le)
    have hsdiff : (U ∩ Finset.Iio b.val) \ (U ∩ Finset.Iio a.val) =
        U ∩ Finset.Ico a.val b.val := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Iio, Finset.mem_Ico]
      exact ⟨fun ⟨⟨hzU, hzb⟩, hnot⟩ ↦ ⟨hzU, le_of_not_gt (fun hza ↦ hnot ⟨hzU, hza⟩), hzb⟩,
        fun ⟨hzU, haz, hzb⟩ ↦ ⟨⟨hzU, hzb⟩, fun ⟨_, hza⟩ ↦ not_le_of_gt hza haz⟩⟩
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
  · simp [cyclicArc_def]
  · have he_lt : e b < e a := e.lt_iff_lt.mpr hba
    rw [Fin.coe_sub_iff_lt.mpr he_lt, he_Iio b, he_Iio a, cyclicArc_eq_sdiff_Ico_of_gt hba]
    have hsub : U ∩ Finset.Iio b.val ⊆ U ∩ Finset.Iio a.val :=
      Finset.inter_subset_inter_left (Finset.Iio_subset_Iio hba.le)
    have hsdiff1 : (U ∩ Finset.Iio a.val) \ (U ∩ Finset.Iio b.val) =
        U ∩ Finset.Ico b.val a.val := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Iio, Finset.mem_Ico]
      exact ⟨fun ⟨⟨hzU, hza⟩, hnot⟩ ↦ ⟨hzU, le_of_not_gt (fun hzb ↦ hnot ⟨hzU, hzb⟩), hza⟩,
        fun ⟨hzU, hbz, hza⟩ ↦ ⟨⟨hzU, hza⟩, fun ⟨_, hzb⟩ ↦ not_le_of_gt hzb hbz⟩⟩
    have hsdiff2 : U ∩ (Finset.univ \ Finset.Ico b.val a.val) =
        U \ (U ∩ Finset.Ico b.val a.val) := by ext z; simp
    have hcard_ico : (U ∩ Finset.Ico b.val a.val).card =
        (U ∩ Finset.Iio a.val).card - (U ∩ Finset.Iio b.val).card := by
      rw [← hsdiff1, Finset.card_sdiff_of_subset hsub]
    have hle_u : (U ∩ Finset.Iio a.val).card ≤ U.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hle_ab : (U ∩ Finset.Iio b.val).card ≤ (U ∩ Finset.Iio a.val).card :=
      Finset.card_le_card hsub
    rw [hsdiff2, Finset.card_sdiff_of_subset Finset.inter_subset_left, hcard_ico, hU_card]
    omega

lemma exists_nearestUndeletedCol {n₀ : ℕ} (S : Finset (Fin n₀))
    (hS : 1 ≤ n₀ - S.card) (j : Fin n₀) :
    ∃ c₀ : {c : Fin n₀ // c ∉ S},
      ∀ c : {c : Fin n₀ // c ∉ S}, cycleDist n₀ j c₀.val ≤ cycleDist n₀ j c.val := by
  have hcard : 0 < Fintype.card {c : Fin n₀ // c ∉ S} := by rw [card_undeleted_fin]; omega
  have : Nonempty {c : Fin n₀ // c ∉ S} := Fintype.card_pos_iff.mp hcard
  obtain ⟨c₀, -, hc₀⟩ :=
    Finset.exists_min_image Finset.univ (fun c : {c : Fin n₀ // c ∉ S} ↦ cycleDist n₀ j c.val)
      Finset.univ_nonempty
  exact ⟨c₀, fun c ↦ hc₀ c (Finset.mem_univ c)⟩

/-- Choice of an undeleted column `c ∉ S` minimizing `cycleDist n₀ j c.val` on `Fin n₀`. -/
noncomputable def nearestUndeletedCol {n₀ : ℕ} (S : Finset (Fin n₀))
    (hS : 1 ≤ n₀ - S.card) (j : Fin n₀) : {c : Fin n₀ // c ∉ S} :=
  (exists_nearestUndeletedCol S hS j).choose

lemma nearestUndeletedCol_def {n₀ : ℕ} (S : Finset (Fin n₀)) (hS : 1 ≤ n₀ - S.card)
    (j : Fin n₀) :
    nearestUndeletedCol S hS j = (exists_nearestUndeletedCol S hS j).choose := Eq.symm rfl

lemma nearestUndeletedCol_spec {n₀ : ℕ} (S : Finset (Fin n₀)) (hS : 1 ≤ n₀ - S.card)
    (j : Fin n₀) (c : {c : Fin n₀ // c ∉ S}) :
    cycleDist n₀ j (nearestUndeletedCol S hS j).val ≤ cycleDist n₀ j c.val :=
  (exists_nearestUndeletedCol S hS j).choose_spec c

private lemma cycleDist_eq_zero_iff {n₀ : ℕ} (a b : Fin n₀) :
    cycleDist n₀ a b = 0 ↔ a = b := by
  have := a.neZero
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cycleDist_self a⟩
  rw [cycleDist_def, Nat.min_eq_zero_iff] at h
  rcases h with h1 | h2
  · exact (sub_eq_zero.mp (Fin.ext h1)).symm
  · exact sub_eq_zero.mp (Fin.ext h2)

@[simp] lemma nearestUndeletedCol_of_notMem {n₀ : ℕ} (S : Finset (Fin n₀))
    (hS : 1 ≤ n₀ - S.card) {j : Fin n₀} (hj : j ∉ S) :
    nearestUndeletedCol S hS j = ⟨j, hj⟩ := by
  have hle := nearestUndeletedCol_spec S hS j ⟨j, hj⟩
  rw [cycleDist_self, Nat.le_zero, cycleDist_eq_zero_iff] at hle
  exact Subtype.ext hle.symm

private lemma card_undeleted_opp_arc_le {n₀ : ℕ} {S : Finset (Fin n₀)}
    {j u₀ v₀ : Fin n₀} {du d : ℕ} (hdu_pos : 1 ≤ du)
    (hmin : ∀ w : Fin n₀, w ∉ S → du ≤ cycleDist n₀ j w)
    (hvu : (v₀ - u₀).val = du + d) (g : ℕ → Fin n₀)
    (hg_inj : Set.InjOn g (Finset.Ico 1 (2 * du)))
    (hg_arc : ∀ t : ℕ, 1 ≤ t → t < 2 * du → (g t - u₀).val < du + d)
    (hinterior : ∀ t : ℕ, 1 ≤ t → t < 2 * du → cycleDist n₀ j (g t) < du) :
    ((Finset.univ \ S) ∩ cyclicArc u₀ v₀).card ≤ d := by
  let F : Finset (Fin n₀) := (Finset.Ico 1 (2 * du)).image g
  have hF_card : F.card = 2 * du - 1 := by
    rw [Finset.card_image_of_injOn hg_inj, Nat.card_Ico]
  have hF_sub : F ⊆ cyclicArc u₀ v₀ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    rw [Finset.mem_Ico] at ht
    rw [mem_cyclicArc, hvu]
    exact hg_arc t ht.1 ht.2
  have hsub_sdiff : (Finset.univ \ S) ∩ cyclicArc u₀ v₀ ⊆ cyclicArc u₀ v₀ \ F := by
    intro z hz
    rw [Finset.mem_inter, Finset.mem_sdiff] at hz
    refine Finset.mem_sdiff.mpr ⟨hz.2, ?_⟩
    rintro hzF
    rcases Finset.mem_image.mp hzF with ⟨t, ht, rfl⟩
    rw [Finset.mem_Ico] at ht
    exact not_lt_of_ge (hmin _ hz.1.2) (hinterior t ht.1 ht.2)
  have hle := Finset.card_le_card hsub_sdiff
  rw [Finset.card_sdiff_of_subset hF_sub, card_cyclicArc, hvu, hF_card] at hle
  omega

/-- Metric contraction on `cycleGraph`: mapping every column `j : Fin n₀` to an undeleted column
minimizing `cycleDist n₀ j` and reindexing via `undeletedColOrderIso S` never increases circular
distance to any undeleted column `cv`. -/
theorem cycleDist_undeletedColOrderIso_nearestUndeletedCol_le {n₀ : ℕ} (S : Finset (Fin n₀))
    (hS : 1 ≤ n₀ - S.card) (j : Fin n₀) (cv : {c : Fin n₀ // c ∉ S}) :
    cycleDist (n₀ - S.card) (undeletedColOrderIso S (nearestUndeletedCol S hS j))
        (undeletedColOrderIso S cv) ≤
      cycleDist n₀ j cv.val := by
  have : NeZero n₀ := j.neZero
  have : NeZero (n₀ - S.card) := ⟨by omega⟩
  let u := nearestUndeletedCol S hS j
  let du := cycleDist n₀ j u.val
  let d := cycleDist n₀ j cv.val
  have hdu_le : du ≤ d := nearestUndeletedCol_spec S hS j cv
  have hmin : ∀ w : Fin n₀, w ∉ S → du ≤ cycleDist n₀ j w := fun w hw ↦
    nearestUndeletedCol_spec S hS j ⟨w, hw⟩
  rcases Nat.eq_zero_or_pos du with hdu0 | hdu_pos
  · have huj : u.val = j := ((cycleDist_eq_zero_iff j u.val).mp hdu0).symm
    rw [cycleDist_def, val_sub_undeletedColOrderIso S u cv,
      val_sub_undeletedColOrderIso S cv u, huj, cycleDist_def]
    exact min_le_min
      ((Finset.card_le_card Finset.inter_subset_right).trans_eq (card_cyclicArc j cv.val))
      ((Finset.card_le_card Finset.inter_subset_right).trans_eq (card_cyclicArc cv.val j))
  · rcases le_or_gt n₀ (2 * d) with hd_ge | hd_lt
    · exact (cycleDist_le_half _ _).trans (by omega)
    · have hu_choice : u.val = j + Fin.ofNat n₀ du ∨ u.val = j - Fin.ofNat n₀ du := by
        have hcd : du = cycleDist n₀ j u.val := rfl
        rw [cycleDist_def] at hcd
        rcases min_choice (u.val - j).val (j - u.val).val with hm | hm
        · left; have hf : Fin.ofNat n₀ du = u.val - j := by ext; simp [hcd, hm]
          rw [hf, add_sub_cancel]
        · right; have hf : Fin.ofNat n₀ du = j - u.val := by ext; simp [hcd, hm]
          rw [hf, sub_sub_cancel]
      have hv_choice : cv.val = j + Fin.ofNat n₀ d ∨ cv.val = j - Fin.ofNat n₀ d := by
        have hcd : d = cycleDist n₀ j cv.val := rfl
        rw [cycleDist_def] at hcd
        rcases min_choice (cv.val - j).val (j - cv.val).val with hm | hm
        · left; have hf : Fin.ofNat n₀ d = cv.val - j := by ext; simp [hcd, hm]
          rw [hf, add_sub_cancel]
        · right; have hf : Fin.ofNat n₀ d = j - cv.val := by ext; simp [hcd, hm]
          rw [hf, sub_sub_cancel]
      have hofNat_add : ∀ a b : ℕ, Fin.ofNat n₀ a + Fin.ofNat n₀ b = Fin.ofNat n₀ (a + b) := by
        intro a b; ext; simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
      have hofNat_sub : ∀ {a b : ℕ}, b ≤ a →
          Fin.ofNat n₀ a - Fin.ofNat n₀ b = Fin.ofNat n₀ (a - b) := by
        intro a b hba
        rw [sub_eq_iff_eq_add, hofNat_add, Nat.sub_add_cancel hba]
      change cycleDist _ (undeletedColOrderIso S u) (undeletedColOrderIso S cv) ≤ d
      rw [cycleDist_def, val_sub_undeletedColOrderIso S u cv,
        val_sub_undeletedColOrderIso S cv u]
      rcases hu_choice with hu_pos | hu_neg <;> rcases hv_choice with hv_pos | hv_neg
      · refine (min_le_left _ _).trans ?_
        have hf : cv.val - u.val = Fin.ofNat n₀ (d - du) := by
          rw [show cv.val - u.val = Fin.ofNat n₀ d - Fin.ofNat n₀ du by
            rw [hu_pos, hv_pos]; abel, hofNat_sub hdu_le]
        have hsub : (cv.val - u.val).val = d - du := by
          rw [hf, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ((Finset.card_le_card Finset.inter_subset_right).trans_eq
          (card_cyclicArc u.val cv.val)).trans (by omega)
      · refine (min_le_right _ _).trans ?_
        have hf : u.val - cv.val = Fin.ofNat n₀ (du + d) := by
          rw [show u.val - cv.val = Fin.ofNat n₀ du + Fin.ofNat n₀ d by
            rw [hu_pos, hv_neg]; abel, hofNat_add]
        have hvu : (u.val - cv.val).val = du + d := by
          rw [hf, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine card_undeleted_opp_arc_le hdu_pos hmin hvu
          (fun t ↦ u.val - Fin.ofNat n₀ t) ?_ ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
          have hval := congrArg Fin.val (sub_right_inj.mp heq)
          rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval
          exact hval
        · intro t ht1 ht2
          have hdiff : u.val - Fin.ofNat n₀ t - cv.val = Fin.ofNat n₀ (du + d - t) := by
            rw [sub_right_comm, hf, hofNat_sub (by omega)]
          rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · intro t ht1 ht2
          rcases le_or_gt t du with htle | htgt
          · have hsub : (u.val - Fin.ofNat n₀ t) - j = Fin.ofNat n₀ (du - t) := by
              rw [show (u.val - Fin.ofNat n₀ t) - j = Fin.ofNat n₀ du - Fin.ofNat n₀ t by
                rw [hu_pos]; abel, hofNat_sub htle]
            rw [cycleDist_def, hsub, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact (min_le_left _ _).trans_lt (by omega)
          · have hsub : j - (u.val - Fin.ofNat n₀ t) = Fin.ofNat n₀ (t - du) := by
              rw [show j - (u.val - Fin.ofNat n₀ t) = Fin.ofNat n₀ t - Fin.ofNat n₀ du by
                rw [hu_pos]; abel, hofNat_sub htgt.le]
            rw [cycleDist_def, hsub, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact (min_le_right _ _).trans_lt (by omega)
      · refine (min_le_left _ _).trans ?_
        have hf : cv.val - u.val = Fin.ofNat n₀ (du + d) := by
          rw [show cv.val - u.val = Fin.ofNat n₀ du + Fin.ofNat n₀ d by
            rw [hu_neg, hv_pos]; abel, hofNat_add]
        have hvu : (cv.val - u.val).val = du + d := by
          rw [hf, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine card_undeleted_opp_arc_le hdu_pos hmin hvu
          (fun t ↦ u.val + Fin.ofNat n₀ t) ?_ ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
          have hval := congrArg Fin.val (add_left_cancel heq)
          rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval
          exact hval
        · intro t ht1 ht2
          rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · intro t ht1 ht2
          rcases le_or_gt t du with htle | htgt
          · have hsub : j - (u.val + Fin.ofNat n₀ t) = Fin.ofNat n₀ (du - t) := by
              rw [show j - (u.val + Fin.ofNat n₀ t) = Fin.ofNat n₀ du - Fin.ofNat n₀ t by
                rw [hu_neg]; abel, hofNat_sub htle]
            rw [cycleDist_def, hsub, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact (min_le_right _ _).trans_lt (by omega)
          · have hsub : (u.val + Fin.ofNat n₀ t) - j = Fin.ofNat n₀ (t - du) := by
              rw [show (u.val + Fin.ofNat n₀ t) - j = Fin.ofNat n₀ t - Fin.ofNat n₀ du by
                rw [hu_neg]; abel, hofNat_sub htgt.le]
            rw [cycleDist_def, hsub, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact (min_le_left _ _).trans_lt (by omega)
      · refine (min_le_right _ _).trans ?_
        have hf : u.val - cv.val = Fin.ofNat n₀ (d - du) := by
          rw [show u.val - cv.val = Fin.ofNat n₀ d - Fin.ofNat n₀ du by
            rw [hu_neg, hv_neg]; abel, hofNat_sub hdu_le]
        have hsub : (u.val - cv.val).val = d - du := by
          rw [hf, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ((Finset.card_le_card Finset.inter_subset_right).trans_eq
          (card_cyclicArc cv.val u.val)).trans (by omega)

/-- Contraction of a broadcast `f'` on `V × Fin n₀` after deleting columns `S : Finset (Fin n₀)`:
each undeleted column receives the maximum of `f'` over itself and all deleted columns `j ∈ S`
whose chosen nearest undeleted column is it. -/
noncomputable def contractCycleBroadcast {V : Type*} {n₀ : ℕ} (S : Finset (Fin n₀))
    (hS : 1 ≤ n₀ - S.card) (f' : V × Fin n₀ → ℕ)
    (y : V × Fin (n₀ - S.card)) : ℕ :=
  (Finset.univ.filter fun j ↦ nearestUndeletedCol S hS j = (undeletedColOrderIso S).symm y.2).sup
    fun j ↦ f' (y.1, j)

lemma contractCycleBroadcast_def {V : Type*} {n₀ : ℕ} (S : Finset (Fin n₀))
    (hS : 1 ≤ n₀ - S.card) (f' : V × Fin n₀ → ℕ) (y : V × Fin (n₀ - S.card)) :
    contractCycleBroadcast S hS f' y =
      (Finset.univ.filter fun j ↦
        nearestUndeletedCol S hS j = (undeletedColOrderIso S).symm y.2).sup
          fun j ↦ f' (y.1, j) := Eq.symm rfl

lemma isLimitedBroadcast_contractCycleBroadcast {V : Type*} {m n₀ : ℕ} {S : Finset (Fin n₀)}
    (hS : 1 ≤ n₀ - S.card) {f' : V × Fin n₀ → ℕ} (hf' : IsLimitedBroadcast m f') :
    IsLimitedBroadcast m (contractCycleBroadcast S hS f') := by
  rw [isLimitedBroadcast_iff] at hf' ⊢
  intro y
  rw [contractCycleBroadcast_def]
  exact Finset.sup_le fun j _ ↦ hf' (y.1, j)

lemma broadcastCost_contractCycleBroadcast_le {V : Type*} [Fintype V] {n₀ : ℕ}
    (S : Finset (Fin n₀)) (hS : 1 ≤ n₀ - S.card) (f' : V × Fin n₀ → ℕ) :
    broadcastCost (contractCycleBroadcast S hS f') ≤ broadcastCost f' := by
  rw [broadcastCost_def, broadcastCost_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  calc ∑ y : Fin (n₀ - S.card), contractCycleBroadcast S hS f' (v, y)
      ≤ ∑ y : Fin (n₀ - S.card), ∑ j ∈ Finset.univ.filter
          (fun j : Fin n₀ ↦ undeletedColOrderIso S (nearestUndeletedCol S hS j) = y),
          f' (v, j) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [contractCycleBroadcast_def]
        refine Finset.sup_le fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hmem : j ∈ Finset.univ.filter
            (fun j : Fin n₀ ↦ undeletedColOrderIso S (nearestUndeletedCol S hS j) = y) := by
          simp [hj.2, (undeletedColOrderIso S).apply_symm_apply]
        exact Finset.single_le_sum (f := fun j ↦ f' (v, j)) (fun _ _ ↦ Nat.zero_le _) hmem
    _ = ∑ j : Fin n₀, f' (v, j) :=
        Finset.sum_fiberwise Finset.univ
          (fun j ↦ undeletedColOrderIso S (nearestUndeletedCol S hS j)) (fun j ↦ f' (v, j))

/-- Contraction residual domination: if `f'` dominates `Set.univ \ R` in `G □ cycleGraph n₀`
with `1 ≤ n₀ - S.card`, then `contractCycleBroadcast S hS f'` dominates the complement of
`{y | (y.1, ((undeletedColOrderIso S).symm y.2).val) ∈ R}` in `G □ cycleGraph (n₀ - S.card)`. -/
theorem contractCycleBroadcast_dominates_sdiff {V : Type*} (G : SimpleGraph V) {n₀ : ℕ}
    (S : Finset (Fin n₀)) (hS : 1 ≤ n₀ - S.card) {f' : V × Fin n₀ → ℕ} {R : Set (V × Fin n₀)}
    (hf' : (G □ cycleGraph n₀).BroadcastDominates f' (Set.univ \ R)) :
    (G □ cycleGraph (n₀ - S.card)).BroadcastDominates (contractCycleBroadcast S hS f')
      (Set.univ \ {y : V × Fin (n₀ - S.card) |
        (y.1, ((undeletedColOrderIso S).symm y.2).val) ∈ R}) := by
  rw [broadcastDominates_iff] at hf' ⊢
  rintro ⟨v, q⟩ ⟨_, hqR⟩
  let cv : {c : Fin n₀ // c ∉ S} := (undeletedColOrderIso S).symm q
  have hmem : (v, cv.val) ∈ Set.univ \ R := ⟨trivial, hqR⟩
  obtain ⟨⟨u, ju⟩, hu⟩ := hf' (v, cv.val) hmem
  rw [broadcastHears_iff] at hu
  let q' : Fin (n₀ - S.card) := undeletedColOrderIso S (nearestUndeletedCol S hS ju)
  refine ⟨(u, q'), ?_⟩
  rw [broadcastHears_iff]
  have hle_val : f' (u, ju) ≤ contractCycleBroadcast S hS f' (u, q') := by
    rw [contractCycleBroadcast_def]
    refine Finset.le_sup (f := fun j ↦ f' (u, j)) ?_
    simp [q']
  have hdist : (G □ cycleGraph (n₀ - S.card)).edist (u, q') (v, q) ≤
      (G □ cycleGraph n₀).edist (u, ju) (v, cv.val) := by
    rw [edist_boxProd, edist_boxProd, edist_cycleGraph, edist_cycleGraph]
    refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
    have hq_eq : q = undeletedColOrderIso S cv := ((undeletedColOrderIso S).apply_symm_apply q).symm
    rw [hq_eq]
    exact cycleDist_undeletedColOrderIso_nearestUndeletedCol_le S hS ju cv
  exact ⟨hu.1.trans_le hle_val, hdist.trans (hu.2.trans (Nat.cast_le.mpr hle_val))⟩

end CycleContraction

end Papers.arxiv_2110_08943
