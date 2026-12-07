module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matija Bucić and Amir Khamseh,
"The (t-1)-chromatic Ramsey number for paths", arXiv:2101.00779 (v2),
https://arxiv.org/abs/2101.00779. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.ChromaticRamsey

import Mathlib.Algebra.BigOperators.Fin

/-!
# Chromatic Ramsey Numbers and Asymmetric Color-Avoiding Path Ramsey Bounds

Foundational definitions, palette-reindexing bounds, prefix stabilization (Lemma 2.2), and the
threshold formula $s(\ell_1, \dots, \ell_k)$ from Sections 1–3 of Matija Bucić and Amir Khamseh,
*The $(t-1)$-chromatic Ramsey number for paths* (`arXiv:2101.00779v2`).
-/

public section

namespace Papers.arxiv_2101_00779

open SimpleGraph

/-! ### 1. Transparent Recalls of Chromatic and Avoid-Color Ramsey Numbers -/

/-- Edge labeling `C` admitting a copy of `H` using at most `k` edge colors. -/
abbrev HasAtMostColorsCopy {V κ W : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling κ) (k : ℕ) (H : SimpleGraph W) : Prop :=
  C.HasAtMostColorsCopy k H

/-- Every `Fin t`-edge-labeling of `G` contains a copy of `H` using at most `k` colors. -/
abbrev IsChromaticRamsey {V W : Type*} (G : SimpleGraph V) (k t : ℕ) (H : SimpleGraph W) : Prop :=
  G.IsChromaticRamsey k t H

/-- The `k`-chromatic `t`-color Ramsey number $R_k^t(H)$. -/
noncomputable abbrev chromaticRamseyNumber {W : Type*} (k t : ℕ) (H : SimpleGraph W) : ℕ :=
  SimpleGraph.chromaticRamseyNumber k t H

/-- Every `κ`-edge-labeling of `G` contains a copy of `H i` avoiding color `i`. -/
abbrev IsAvoidColorRamsey {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i : κ, SimpleGraph (W i)) : Prop :=
  G.IsAvoidColorRamsey H

/-- The asymmetric `(t - 1)`-chromatic Ramsey number $R_{t-1}^t(H_1, \dots, H_t)$. -/
noncomputable abbrev chromaticRamseySubOne {κ : Type*} {W : κ → Type*}
    (H : ∀ i : κ, SimpleGraph (W i)) : ℕ :=
  SimpleGraph.chromaticRamseySubOne H

/-- At `k = 1` and `1 ≤ t`, $R_1^t(H)$ equals the classical `t`-color Ramsey number. -/
theorem chromaticRamseyNumber_one_eq_edgeRamseyNumber {W : Type*} {t : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph W) : chromaticRamseyNumber 1 t H = edgeRamseyNumber (fun _ : Fin t ↦ H) :=
  SimpleGraph.chromaticRamseyNumber_one_eq_edgeRamseyNumber ht H

/-- For `1 ≤ t`, $R_{t-1}^t(H)$ equals `chromaticRamseySubOne (fun _ : Fin t ↦ H)`. -/
theorem chromaticRamseyNumber_sub_one_eq_chromaticRamseySubOne {W : Type*} {t : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph W) :
    chromaticRamseyNumber (t - 1) t H = chromaticRamseySubOne (fun _ : Fin t ↦ H) :=
  SimpleGraph.chromaticRamseyNumber_sub_one_eq_chromaticRamseySubOne ht H

/-! ### 2. Asymmetric Path Chromatic Ramsey Numbers and Coordinate Reindexing -/

private lemma nontrivial_of_two_le_card {κ : Type*} [Finite κ] (hκ : 2 ≤ Nat.card κ) :
    Nontrivial κ :=
  Finite.one_lt_card_iff_nontrivial.mp (by omega)

/-- Asymmetric `(t - 1)`-chromatic Ramsey number for paths $p(\ell_1, \dots, \ell_t)$. -/
@[expose] noncomputable def pathChromaticRamsey {κ : Type*} (ℓ : κ → ℕ) : ℕ :=
  chromaticRamseySubOne (fun i ↦ pathGraph (ℓ i))

/-- Definitional unfolding of `pathChromaticRamsey`. -/
lemma pathChromaticRamsey_def {κ : Type*} (ℓ : κ → ℕ) :
    pathChromaticRamsey ℓ = chromaticRamseySubOne (fun i ↦ pathGraph (ℓ i)) := rfl

/-- Attainment of `pathChromaticRamsey` for finite `κ` with `2 ≤ Nat.card κ`. -/
theorem isAvoidColorRamsey_top_pathChromaticRamsey {κ : Type*} [Finite κ] (hκ : 2 ≤ Nat.card κ)
    (ℓ : κ → ℕ) :
    (⊤ : SimpleGraph (Fin (pathChromaticRamsey ℓ))).IsAvoidColorRamsey
      (fun i ↦ pathGraph (ℓ i)) :=
  have := nontrivial_of_two_le_card hκ
  isAvoidColorRamsey_top_chromaticRamseySubOne (fun i ↦ pathGraph (ℓ i))

/-- Threshold characterization of `pathChromaticRamsey` for finite `κ` with `2 ≤ Nat.card κ`. -/
@[simp, grind =]
theorem pathChromaticRamsey_le_iff {κ : Type*} [Finite κ] (hκ : 2 ≤ Nat.card κ)
    {ℓ : κ → ℕ} {N : ℕ} :
    pathChromaticRamsey ℓ ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey (fun i ↦ pathGraph (ℓ i)) :=
  have := nontrivial_of_two_le_card hκ
  SimpleGraph.chromaticRamseySubOne_le_iff

/-- Strict lower-bound characterization of `pathChromaticRamsey` for `2 ≤ Nat.card κ`. -/
theorem lt_pathChromaticRamsey_iff {κ : Type*} [Finite κ] (hκ : 2 ≤ Nat.card κ)
    {ℓ : κ → ℕ} {N : ℕ} :
    N < pathChromaticRamsey ℓ ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey (fun i ↦ pathGraph (ℓ i)) := by
  rw [← not_le, pathChromaticRamsey_le_iff hκ]

/-- Color-merging upper bound for `pathChromaticRamsey` along a right inverse `σ` to `π`. -/
theorem pathChromaticRamsey_le_of_rightInverse {κ κ' : Type*} [Finite κ] (hκ : 2 ≤ Nat.card κ)
    {ℓ : κ' → ℕ} {π : κ' → κ} {σ : κ → κ'} (hπ : Function.RightInverse σ π) :
    pathChromaticRamsey ℓ ≤ pathChromaticRamsey (fun i : κ ↦ ℓ (σ i)) :=
  have := nontrivial_of_two_le_card hκ
  SimpleGraph.chromaticRamseySubOne_le_of_rightInverse hπ

/-- Reindexing invariance of `pathChromaticRamsey` along a palette equivalence `e : κ ≃ κ'`. -/
theorem pathChromaticRamsey_comp_equiv {κ κ' : Type*} (e : κ ≃ κ') (ℓ : κ' → ℕ) :
    pathChromaticRamsey (fun i : κ ↦ ℓ (e i)) = pathChromaticRamsey ℓ :=
  SimpleGraph.chromaticRamseySubOne_comp_equiv (H := fun i ↦ pathGraph (ℓ i)) e

private lemma pathGraph_isContained_of_le {m n : ℕ} (h : m ≤ n) : pathGraph m ⊑ pathGraph n :=
  ⟨⟨⟨Fin.castLEEmb h, fun huv ↦ by simpa [pathGraph_adj] using huv⟩, (Fin.castLEEmb h).injective⟩⟩

/-- Pointwise monotonicity of `pathChromaticRamsey` for finite `κ` with `2 ≤ Nat.card κ`. -/
theorem pathChromaticRamsey_mono {κ : Type*} [Finite κ] (hκ : 2 ≤ Nat.card κ)
    {ℓ₁ ℓ₂ : κ → ℕ} (hℓ : ∀ i, ℓ₁ i ≤ ℓ₂ i) : pathChromaticRamsey ℓ₁ ≤ pathChromaticRamsey ℓ₂ :=
  (pathChromaticRamsey_le_iff hκ).mpr
    ((isAvoidColorRamsey_top_pathChromaticRamsey hκ ℓ₂).mono_target fun i ↦
      pathGraph_isContained_of_le (hℓ i))

/-- If `2 ≤ Nat.card κ` and `2 ≤ ℓ i` for every `i : κ`, then `2 ≤ pathChromaticRamsey ℓ`. -/
theorem two_le_pathChromaticRamsey {κ : Type*} [Finite κ] (hκ : 2 ≤ Nat.card κ)
    {ℓ : κ → ℕ} (h₂ : ∀ i, 2 ≤ ℓ i) : 2 ≤ pathChromaticRamsey ℓ := by
  by_contra! hlt
  have h1 := (pathChromaticRamsey_le_iff hκ).mp (by omega : pathChromaticRamsey ℓ ≤ 1)
  obtain ⟨c₀⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card κ)).1
  obtain ⟨i, ⟨f⟩⟩ := isAvoidColorRamsey_iff.mp h1 (fun _ ↦ c₀)
  have hcard : Fintype.card (Fin (ℓ i)) ≤ Fintype.card (Fin 1) :=
    Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hcard
  exact absurd (h₂ i) (by omega)

/-- Order isomorphism between `Fin (t - 1)` and `{i : Fin t // i ≠ j}` for `1 ≤ t`. -/
@[expose] def finPredOrderIsoSubtypeNe {t : ℕ} (ht : 1 ≤ t) (j : Fin t) :
    Fin (t - 1) ≃o {i : Fin t // i ≠ j} where
  toFun i := if h : i.val < j.val then
    ⟨⟨i.val, lt_trans h j.isLt⟩, fun heq ↦ Nat.ne_of_lt h (congrArg Fin.val heq)⟩
  else ⟨⟨i.val + 1, by omega⟩, fun heq ↦ by
    have hval := congrArg Fin.val heq; dsimp at hval; omega⟩
  invFun k := if h : k.1.val < j.val then ⟨k.1.val, by omega⟩ else ⟨k.1.val - 1, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < j.val
    · simp [h]
    · have hnot : ¬ (i.val + 1 < j.val) := by omega
      simp [h, hnot]
  right_inv k := by
    ext
    by_cases h : k.1.val < j.val
    · simp [h]
    · have hne : k.1.val ≠ j.val := fun hv ↦ k.2 (Fin.ext hv)
      have hnot : ¬ (k.1.val - 1 < j.val) := by omega
      simp [h, hnot]; omega
  map_rel_iff' {a b} := by
    dsimp; split_ifs <;> simp only [Subtype.mk_le_mk, Fin.le_iff_val_le_val] <;> omega

/-- Definitional unfolding of `finPredOrderIsoSubtypeNe`. -/
lemma finPredOrderIsoSubtypeNe_def {t : ℕ} (ht : 1 ≤ t) (j : Fin t) (i : Fin (t - 1)) :
    finPredOrderIsoSubtypeNe ht j i = if h : i.val < j.val then
      ⟨⟨i.val, lt_trans h j.isLt⟩, fun heq ↦ Nat.ne_of_lt h (congrArg Fin.val heq)⟩
    else ⟨⟨i.val + 1, by omega⟩, fun heq ↦ by
      have hval := congrArg Fin.val heq; dsimp at hval; omega⟩ := rfl

/-- Underlying natural-number index of `finPredOrderIsoSubtypeNe ht j i`. -/
@[simp, grind =]
theorem val_coe_finPredOrderIsoSubtypeNe {t : ℕ} (ht : 1 ≤ t) (j : Fin t) (i : Fin (t - 1)) :
    (finPredOrderIsoSubtypeNe ht j i).1.val = if i.val < j.val then i.val else i.val + 1 := by
  rw [finPredOrderIsoSubtypeNe_def]; split_ifs <;> rfl

/-- Below `j`, `finPredOrderIsoSubtypeNe ht j i` has underlying `Fin t` index `⟨i.val, ...⟩`. -/
@[simp]
theorem coe_finPredOrderIsoSubtypeNe_of_lt {t : ℕ} (ht : 1 ≤ t) {j : Fin t} {i : Fin (t - 1)}
    (h : i.val < j.val) :
    (finPredOrderIsoSubtypeNe ht j i).1 = ⟨i.val, lt_trans h j.isLt⟩ := by
  ext; simp [h]

/-- From `j` upward, `finPredOrderIsoSubtypeNe ht j i` has underlying `Fin t` index `i.val + 1`. -/
@[simp]
theorem coe_finPredOrderIsoSubtypeNe_of_le {t : ℕ} (ht : 1 ≤ t) {j : Fin t} {i : Fin (t - 1)}
    (h : j.val ≤ i.val) :
    (finPredOrderIsoSubtypeNe ht j i).1 = ⟨i.val + 1, by omega⟩ := by
  ext; have : ¬ (i.val < j.val) := Nat.not_lt.mpr h; simp [this]

/-- Evaluation of the inverse of `finPredOrderIsoSubtypeNe` on `{i : Fin t // i ≠ j}`. -/
@[simp, grind =]
theorem val_finPredOrderIsoSubtypeNe_symm {t : ℕ} (ht : 1 ≤ t) (j : Fin t)
    (k : {i : Fin t // i ≠ j}) :
    ((finPredOrderIsoSubtypeNe ht j).symm k).val =
      if k.1.val < j.val then k.1.val else k.1.val - 1 := by
  change (if h : k.1.val < j.val then (⟨k.1.val, _⟩ : Fin (t - 1))
    else ⟨k.1.val - 1, _⟩).val = _
  split_ifs <;> rfl

/-- Deleting index `j : Fin t` (`1 ≤ t`) reindexes `pathChromaticRamsey` to `Fin (t - 1)`. -/
theorem pathChromaticRamsey_subtype_ne_eq {t : ℕ} (ht : 1 ≤ t) (j : Fin t) (f : Fin t → ℕ) :
    pathChromaticRamsey (fun i : {i : Fin t // i ≠ j} ↦ f i.1) =
      pathChromaticRamsey (fun i : Fin (t - 1) ↦ f (finPredOrderIsoSubtypeNe ht j i).1) :=
  (pathChromaticRamsey_comp_equiv (finPredOrderIsoSubtypeNe ht j).toEquiv
    (fun i : {i : Fin t // i ≠ j} ↦ f i.1)).symm

/-! ### 3. Weighted Threshold Formula $s(\ell_1, \dots, \ell_k)$ -/

/-- Threshold $s(\ell_1, \dots, \ell_k) = \lfloor (\sum 2^i \ell_{i+1} - 2) / (2^k - 2) \rfloor$. -/
@[expose] def pathRamseyBound {k : ℕ} (ℓ : Fin k → ℕ) : ℕ :=
  ((∑ i : Fin k, 2 ^ i.val * ℓ i) - 2) / (2 ^ k - 2)

/-- Definitional unfolding of `pathRamseyBound`. -/
lemma pathRamseyBound_def {k : ℕ} (ℓ : Fin k → ℕ) :
    pathRamseyBound ℓ = ((∑ i : Fin k, 2 ^ i.val * ℓ i) - 2) / (2 ^ k - 2) := rfl

/-- Two-color evaluation `pathRamseyBound ℓ = ℓ 1 + ℓ 0 / 2 - 1` when `2 ≤ ℓ 0`. -/
theorem pathRamseyBound_fin_two {ℓ : Fin 2 → ℕ} (h₀ : 2 ≤ ℓ 0) :
    pathRamseyBound ℓ = ℓ 1 + ℓ 0 / 2 - 1 := by
  rw [pathRamseyBound_def, Fin.sum_univ_two]
  have hdiv : 1 ≤ ℓ 0 / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr (by simpa using h₀)
  have hnum : 2 ^ (0 : Fin 2).val * ℓ 0 + 2 ^ (1 : Fin 2).val * ℓ 1 - 2 = (ℓ 0 - 2) + ℓ 1 * 2 := by
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, mul_comm 2]; omega
  rw [hnum, show 2 ^ 2 - 2 = 2 from rfl, Nat.add_mul_div_right _ _ zero_lt_two]; omega

private lemma sum_fin_two_pow : ∀ k : ℕ, (∑ i : Fin k, 2 ^ i.val) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [sum_fin_two_pow k]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

/-- Constant-length evaluation `pathRamseyBound (fun _ ↦ l) = l + (l - 2) / (2 ^ k - 2)`. -/
theorem pathRamseyBound_const {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    pathRamseyBound (fun _ : Fin k ↦ l) = l + (l - 2) / (2 ^ k - 2) := by
  rw [pathRamseyBound_def, ← Finset.sum_mul, sum_fin_two_pow]
  have hpow : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right zero_lt_two hk)
  have hsplit : (2 ^ k - 1) * l - 2 = (l - 2) + l * (2 ^ k - 2) := by
    have : (2 ^ k - 1) * l = ((2 ^ k - 2) + 1) * l := by congr 1; omega
    rw [this, Nat.add_mul, one_mul, add_comm, mul_comm, Nat.sub_add_comm hl]
  rw [hsplit, Nat.add_mul_div_right _ _ (by omega), add_comm]

end Papers.arxiv_2101_00779

end
