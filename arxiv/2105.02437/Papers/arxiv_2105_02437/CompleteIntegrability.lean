/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Links, "The Yang-Baxter paradox",
   arXiv:2105.02437 (v2), https://arxiv.org/abs/2105.02437, DOI:
   https://doi.org/10.1088/1751-8121/abfe48. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Jacobian.AlgebraicIndependence
public import Papers.arxiv_2105_02437.JordanSchwinger

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Section 3 (continued): Functional Independence and Complete Integrability (``)

This module formalizes the remaining claims of Section 3 of Jon Links, *The Yang-Baxter paradox*
(`arXiv:2105.02437v2`), strictly inside `namespace Papers.arxiv_2105_02437`:

* `card_modeIndex_sum_eq_two_mul`: when `m j = 1` for all `j : Fin L`, the two-species mode space
  `ModeIndex m ⊕ ModeIndex m` has cardinality $\mathcal{L} = 2L$.
* **Section 3 Lemma (`main.tex` L358–360, `isFunctionallyIndependent_linksConservedFamily`)**:
  for $U \neq 0$, $m_j = 1$ for all $j$, $\varepsilon_j \neq 0$ for all $j$, and
  $\varepsilon_j^2 \neq \varepsilon_k^2$ ($j \neq k$), the $2L$-operator conserved family
  `linksConservedFamily m U ε` (Corollary 1) is functionally independent
  (`IsFunctionallyIndependent`), proved via the Jacobian criterion on degree-4 PBW slices.
* **Free-boson counterpart (`isCompletelyIntegrable_linksHam_of_zero_U`)**: when $U = 0$,
  $m_j = 1$, and $\varepsilon_j \neq 0$, `linksHam m 0 ε` is completely integrable via the
  quadratic conserved family `{H, \bar{K}_1, ..., \bar{K}_{L-1}, N_0, ..., N_{L-1}}`.
* `isCompletelyIntegrable_linksHam_of_sq_ne`: combining both regimes, complete integrability
  according to Definition 5 (`IsCompletelyIntegrable`) under the squared-distinctness hypothesis
  $\varepsilon_j^2 \neq \varepsilon_k^2$ ($j \neq k$) for all $U \in \mathbb{R}$ (extended to
  arbitrary injective $\varepsilon$ without $\varepsilon_j^2 \neq \varepsilon_k^2$ in
  `ClusterIntegrability.lean` as `isCompletelyIntegrable_linksHam`, Corollary 2 ``).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2105_02437

section CompleteIntegrability

/-- When every site multiplicity equals `1`, the two-species mode space
`ModeIndex m ⊕ ModeIndex m` has cardinality `2 * L`. -/
theorem card_modeIndex_sum_eq_two_mul {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j : Fin L, m j = 1) :
    Fintype.card (ModeIndex m ⊕ ModeIndex m) = 2 * L := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  have hsum : (∑ j : Fin L, Fintype.card (Fin (m j))) = L := by simp [hm]
  rw [hsum, two_mul]

private def siteZ0 {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) : Fin (m j) :=
  ⟨0, by rw [hm j]; omega⟩

private lemma modeIndex_single_eq {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L)
    (μ : Fin (m j)) : μ = siteZ0 hm j := by
  ext; have := hm j; dsimp [siteZ0]; omega

private lemma sum_fin_one_eq {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L)
    {M : Type*} [AddCommMonoid M] (f : Fin (m j) → M) :
    (∑ μ : Fin (m j), f μ) = f (siteZ0 hm j) := by
  rw [Finset.sum_eq_single (siteZ0 hm j)]
  · intro μ _ hμ; exact (hμ (modeIndex_single_eq hm j μ)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma create_mul_ann_mem_pbwDegreeLE_two {τ : Type*} (a b : τ) :
    bosonCreate a * bosonAnnihilate b ∈ WeylAlgebra.pbwDegreeLE ℂ τ 2 := by
  rw [bosonCreate_def, bosonAnnihilate_def]
  exact WeylAlgebra.mul_mem_pbwDegreeLE (WeylAlgebra.X_mem_pbwDegreeLE_one ℂ a)
    (WeylAlgebra.D_mem_pbwDegreeLE_one ℂ b)

private lemma modeNumberOp_mem_pbwDegreeLE_two {τ : Type*} (s : τ) :
    modeNumberOp s ∈ WeylAlgebra.pbwDegreeLE ℂ τ 2 := by
  rw [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
  exact create_mul_ann_mem_pbwDegreeLE_two s s

private lemma slice_two_create_mul_ann {τ : Type*} (a b : τ) :
    WeylAlgebra.sliceMvPolyEquiv ℂ τ
        (WeylAlgebra.homogeneousSlice ℂ τ 2 (bosonCreate a * bosonAnnihilate b)) =
      MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b) := by
  have heq : bosonCreate a * bosonAnnihilate b =
      WeylAlgebra.universalPbwBasis ℂ τ (Finsupp.single a 1, Finsupp.single b 1) := by
    simp [bosonCreate_def, bosonAnnihilate_def]
  rw [heq, WeylAlgebra.homogeneousSlice_universalPbwBasis]
  have hdeg : (Finsupp.single a 1).sum (fun _ n ↦ n) +
      (Finsupp.single b 1).sum (fun _ n ↦ n) = 2 := by simp
  simp only [hdeg, ↓reduceIte]
  have hmon : MvPolynomial.monomial (Finsupp.single b 1)
      (MvPolynomial.monomial (Finsupp.single a 1) (1 : ℂ)) =
      MvPolynomial.C (MvPolynomial.X a) * MvPolynomial.X b := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, WeylAlgebra.sliceMvPolyEquiv_C_X, WeylAlgebra.sliceMvPolyEquiv_X]

private lemma slice_two_modeNumberOp {τ : Type*} (s : τ) :
    WeylAlgebra.sliceMvPolyEquiv ℂ τ (WeylAlgebra.homogeneousSlice ℂ τ 2 (modeNumberOp s)) =
      MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr s) := by
  rw [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
  exact slice_two_create_mul_ann s s

private lemma jsSpin_mem_pbwDegreeLE_two {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    jsSpinZ m j ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 ∧
    jsSpinPlus m j ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 ∧
    jsSpinMinus m j ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [jsSpinZ_def, sum_fin_one_eq hm j]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (modeNumberOp_mem_pbwDegreeLE_two _) (modeNumberOp_mem_pbwDegreeLE_two _))
  · rw [jsSpinPlus_def, sum_fin_one_eq hm j]
    exact create_mul_ann_mem_pbwDegreeLE_two _ _
  · rw [jsSpinMinus_def, sum_fin_one_eq hm j]
    exact create_mul_ann_mem_pbwDegreeLE_two _ _

private abbrev ModeVar {L : ℕ} (m : Fin L → ℕ) :=
  (ModeIndex m ⊕ ModeIndex m) ⊕ (ModeIndex m ⊕ ModeIndex m)

private def xVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) : ModeVar m :=
  Sum.inl (Sum.inl ⟨j, siteZ0 hm j⟩)

private def yVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) : ModeVar m :=
  Sum.inl (Sum.inr ⟨j, siteZ0 hm j⟩)

private def uVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) : ModeVar m :=
  Sum.inr (Sum.inl ⟨j, siteZ0 hm j⟩)

private def vVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) : ModeVar m :=
  Sum.inr (Sum.inr ⟨j, siteZ0 hm j⟩)

private lemma xVar_ne_uVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l k : Fin L) :
    xVar hm l ≠ uVar hm k := by simp [xVar, uVar]

private lemma xVar_ne_vVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l k : Fin L) :
    xVar hm l ≠ vVar hm k := by simp [xVar, vVar]

private lemma yVar_ne_uVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l k : Fin L) :
    yVar hm l ≠ uVar hm k := by simp [yVar, uVar]

private lemma yVar_ne_vVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l k : Fin L) :
    yVar hm l ≠ vVar hm k := by simp [yVar, vVar]

private lemma uVar_ne_vVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l k : Fin L) :
    uVar hm l ≠ vVar hm k := by simp [uVar, vVar]

private lemma vVar_ne_uVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l k : Fin L) :
    vVar hm l ≠ uVar hm k := by simp [vVar, uVar]

private lemma uVar_eq_iff {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l k : Fin L) :
    uVar hm l = uVar hm k ↔ l = k :=
  ⟨fun h ↦ (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj h))).1, fun h ↦ by subst h; rfl⟩

private lemma vVar_eq_iff {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l k : Fin L) :
    vVar hm l = vVar hm k ↔ l = k :=
  ⟨fun h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1, fun h ↦ by subst h; rfl⟩

private noncomputable def symZ {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    MvPolynomial (ModeVar m) ℂ :=
  ((2 : ℂ)⁻¹) • (MvPolynomial.X (xVar hm j) * MvPolynomial.X (uVar hm j) -
    MvPolynomial.X (yVar hm j) * MvPolynomial.X (vVar hm j))

private noncomputable def symP {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    MvPolynomial (ModeVar m) ℂ :=
  MvPolynomial.X (xVar hm j) * MvPolynomial.X (vVar hm j)

private noncomputable def symM {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    MvPolynomial (ModeVar m) ℂ :=
  MvPolynomial.X (yVar hm j) * MvPolynomial.X (uVar hm j)

private noncomputable def symN {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    MvPolynomial (ModeVar m) ℂ :=
  MvPolynomial.X (xVar hm j) * MvPolynomial.X (uVar hm j) +
    MvPolynomial.X (yVar hm j) * MvPolynomial.X (vVar hm j)

private lemma slice_two_jsSpin {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2 (jsSpinZ m j)) =
      symZ hm j ∧
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2 (jsSpinPlus m j)) =
      symP hm j ∧
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2 (jsSpinMinus m j)) =
      symM hm j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [jsSpinZ_def, sum_fin_one_eq hm j, map_smul, map_smul, map_sub, map_sub,
      slice_two_modeNumberOp, slice_two_modeNumberOp]; rfl
  · rw [jsSpinPlus_def, sum_fin_one_eq hm j, slice_two_create_mul_ann]; rfl
  · rw [jsSpinMinus_def, sum_fin_one_eq hm j, slice_two_create_mul_ann]; rfl

private lemma eval_smul_complex {τ : Type*} (a : τ → ℂ) (c : ℂ) (p : MvPolynomial τ ℂ) :
    MvPolynomial.eval a (c • p) = c * MvPolynomial.eval a p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private lemma eval_pderiv_X_mul_X {τ : Type*} [DecidableEq τ] (pt : τ → ℂ) (a b c : τ)
    (hac : a ≠ c) :
    MvPolynomial.eval pt (MvPolynomial.pderiv c (MvPolynomial.X a * MvPolynomial.X b)) =
      if b = c then pt a else 0 := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hac, zero_mul, zero_add]
  by_cases hbc : b = c
  · subst hbc
    rw [MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.eval_X, ite_eq_left rfl]
  · rw [MvPolynomial.pderiv_X_of_ne hbc, mul_zero, map_zero, ite_eq_right hbc]

private lemma det_ne_zero_of_vecMul_eq_zero_imp {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (hker : ∀ w : Fin n → ℂ, J.vecMul w = 0 → w = 0) :
    J.det ≠ 0 := by
  have hinj : Function.Injective J.vecMul := by
    intro w₁ w₂ h
    dsimp only at h
    rw [← sub_eq_zero]
    exact hker (w₁ - w₂) (by rw [Matrix.sub_vecMul, h, sub_self])
  exact ((Matrix.isUnit_iff_isUnit_det J).mp
    (Matrix.vecMul_injective_iff_isUnit.mp hinj)).ne_zero

private lemma isFunctionallyIndependent_cast {A : Type*} [Ring A] [Algebra ℂ A]
    {q₁ q₂ : ℕ} (hq : q₁ = q₂) {K : Fin q₂ → A} (_hcomm : ∀ i j, Commute (K i) (K j))
    (hind : IsFunctionallyIndependent K) :
    IsFunctionallyIndependent (fun i : Fin q₁ ↦ K (i.cast hq)) := by
  subst hq; exact hind

private noncomputable def ciEvalPt {L : ℕ} (m : Fin L → ℕ) : ModeVar m → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl ⟨j, _⟩) => if j.1 = 0 then 2 else 1
  | Sum.inr (Sum.inr _) => 1

private lemma ciEvalPt_xVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    ciEvalPt m (xVar hm j) = 1 := rfl

private lemma ciEvalPt_yVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    ciEvalPt m (yVar hm j) = 1 := rfl

private lemma ciEvalPt_uVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    ciEvalPt m (uVar hm j) = if j.1 = 0 then 2 else 1 := rfl

private lemma ciEvalPt_vVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    ciEvalPt m (vVar hm j) = 1 := rfl

private lemma eval_ciEvalPt_sym {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (l : Fin L) :
    MvPolynomial.eval (ciEvalPt m) (symZ hm l) = (if l.1 = 0 then (2 : ℂ)⁻¹ else 0) ∧
    MvPolynomial.eval (ciEvalPt m) (symP hm l) = 1 ∧
    MvPolynomial.eval (ciEvalPt m) (symM hm l) = (if l.1 = 0 then 2 else 1) ∧
    MvPolynomial.eval (ciEvalPt m) (symN hm l) = (if l.1 = 0 then 3 else 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [symZ, eval_smul_complex, map_sub, map_mul, MvPolynomial.eval_X,
      ciEvalPt_xVar, ciEvalPt_yVar, ciEvalPt_uVar, ciEvalPt_vVar]
    split_ifs <;> norm_num
  · simp only [symP, map_mul, MvPolynomial.eval_X, ciEvalPt_xVar, ciEvalPt_vVar, mul_one]
  · simp only [symM, map_mul, MvPolynomial.eval_X, ciEvalPt_yVar, ciEvalPt_uVar, one_mul]
  · simp only [symN, map_add, map_mul, MvPolynomial.eval_X,
      ciEvalPt_xVar, ciEvalPt_yVar, ciEvalPt_uVar, ciEvalPt_vVar]
    split_ifs <;> norm_num

private lemma pderiv_symZ_eval {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k l : Fin L) :
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (uVar hm k) (symZ hm l)) =
      (if l = k then (2 : ℂ)⁻¹ else 0) ∧
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (vVar hm k) (symZ hm l)) =
      (if l = k then -((2 : ℂ)⁻¹) else 0) := by
  refine ⟨?_, ?_⟩
  · rw [symZ, Derivation.map_smul, eval_smul_complex, map_sub, map_sub,
      eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_uVar hm l k),
      eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_uVar hm l k),
      ite_eq_right (vVar_ne_uVar hm l k), ciEvalPt_xVar]
    simp only [uVar_eq_iff]
    split_ifs <;> ring
  · rw [symZ, Derivation.map_smul, eval_smul_complex, map_sub, map_sub,
      eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_vVar hm l k),
      eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_vVar hm l k),
      ite_eq_right (uVar_ne_vVar hm l k), ciEvalPt_yVar]
    simp only [vVar_eq_iff]
    split_ifs <;> ring

private lemma pderiv_symPMN_eval {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k l : Fin L) :
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (uVar hm k) (symP hm l)) = 0 ∧
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (vVar hm k) (symP hm l)) =
      (if l = k then 1 else 0) ∧
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (uVar hm k) (symM hm l)) =
      (if l = k then 1 else 0) ∧
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (vVar hm k) (symM hm l)) = 0 ∧
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (uVar hm k) (symN hm l)) =
      (if l = k then 1 else 0) ∧
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (vVar hm k) (symN hm l)) =
      (if l = k then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [symP, eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_uVar hm l k),
      ite_eq_right (vVar_ne_uVar hm l k)]
  · rw [symP, eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_vVar hm l k), ciEvalPt_xVar]
    simp only [vVar_eq_iff]
  · rw [symM, eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_uVar hm l k), ciEvalPt_yVar]
    simp only [uVar_eq_iff]
  · rw [symM, eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_vVar hm l k),
      ite_eq_right (uVar_ne_vVar hm l k)]
  · rw [symN, map_add, map_add, eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_uVar hm l k),
      eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_uVar hm l k),
      ite_eq_right (vVar_ne_uVar hm l k), ciEvalPt_xVar, add_zero]
    simp only [uVar_eq_iff]
  · rw [symN, map_add, map_add, eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_vVar hm l k),
      eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_vVar hm l k),
      ite_eq_right (uVar_ne_vVar hm l k), ciEvalPt_yVar, zero_add]
    simp only [vVar_eq_iff]

private noncomputable def diffDeriv {L : ℕ} (m : Fin L → ℕ) (hm : ∀ j, m j = 1) (k : Fin L)
    (Q : MvPolynomial (ModeVar m) ℂ) : ℂ :=
  MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (uVar hm k) Q) -
    MvPolynomial.eval (ciEvalPt m) (MvPolynomial.pderiv (vVar hm k) Q)

private lemma diffDeriv_add {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k : Fin L)
    (Q₁ Q₂ : MvPolynomial (ModeVar m) ℂ) :
    diffDeriv m hm k (Q₁ + Q₂) = diffDeriv m hm k Q₁ + diffDeriv m hm k Q₂ := by
  dsimp [diffDeriv]; simp only [map_add]; ring

private lemma diffDeriv_smul {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k : Fin L) (c : ℂ)
    (Q : MvPolynomial (ModeVar m) ℂ) :
    diffDeriv m hm k (c • Q) = c * diffDeriv m hm k Q := by
  dsimp [diffDeriv]
  simp only [Derivation.map_smul, eval_smul_complex]
  ring

private lemma diffDeriv_mul {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k : Fin L)
    (Q₁ Q₂ : MvPolynomial (ModeVar m) ℂ) :
    diffDeriv m hm k (Q₁ * Q₂) =
      diffDeriv m hm k Q₁ * MvPolynomial.eval (ciEvalPt m) Q₂ +
        MvPolynomial.eval (ciEvalPt m) Q₁ * diffDeriv m hm k Q₂ := by
  dsimp [diffDeriv]; simp only [MvPolynomial.pderiv_mul, map_add, map_mul]; ring

private lemma diffDeriv_sq {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k : Fin L)
    (Q : MvPolynomial (ModeVar m) ℂ) :
    diffDeriv m hm k (Q ^ 2) = 2 * MvPolynomial.eval (ciEvalPt m) Q * diffDeriv m hm k Q := by
  rw [sq, diffDeriv_mul]; ring

private lemma diffDeriv_sum {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k : Fin L)
    {ι : Type*} (S : Finset ι) (Q : ι → MvPolynomial (ModeVar m) ℂ) :
    diffDeriv m hm k (∑ i ∈ S, Q i) = ∑ i ∈ S, diffDeriv m hm k (Q i) := by
  dsimp [diffDeriv]; simp only [map_sum, Finset.sum_sub_distrib]

private lemma diffDeriv_sym {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k l : Fin L) :
    diffDeriv m hm k (symZ hm l) = (if l = k then 1 else 0) ∧
    diffDeriv m hm k (symP hm l) = (if l = k then -1 else 0) ∧
    diffDeriv m hm k (symM hm l) = (if l = k then 1 else 0) ∧
    diffDeriv m hm k (symN hm l) = 0 := by
  have hz := pderiv_symZ_eval hm k l
  have hpmn := pderiv_symPMN_eval hm k l
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [diffDeriv]; rw [hz.1, hz.2]; split_ifs <;> norm_num
  · dsimp [diffDeriv]; rw [hpmn.1, hpmn.2.1]; split_ifs <;> norm_num
  · dsimp [diffDeriv]; rw [hpmn.2.2.1, hpmn.2.2.2.1]; split_ifs <;> norm_num
  · dsimp [diffDeriv]; rw [hpmn.2.2.2.2.1, hpmn.2.2.2.2.2]; simp only [sub_self]

private lemma diffDeriv_gaudinTerm {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1)
    (εC : Fin L → ℂ) (j : Fin L) (hj_ne0 : j.1 ≠ 0) (k l : Fin L) :
    diffDeriv m hm k
        ((4 * εC j ^ 2 / (εC j ^ 2 - εC l ^ 2)) • (symZ hm j * symZ hm l) +
         (2 * εC j * εC l / (εC j ^ 2 - εC l ^ 2)) •
           (symP hm j * symM hm l + symM hm j * symP hm l)) =
      if k = j then
        (4 * εC j ^ 2 / (εC j ^ 2 - εC l ^ 2)) * MvPolynomial.eval (ciEvalPt m) (symZ hm l) +
          (2 * εC j * εC l / (εC j ^ 2 - εC l ^ 2)) *
            (MvPolynomial.eval (ciEvalPt m) (symP hm l) -
              MvPolynomial.eval (ciEvalPt m) (symM hm l))
      else 0 := by
  have hj_z : MvPolynomial.eval (ciEvalPt m) (symZ hm j) = 0 := by
    simpa [hj_ne0] using (eval_ciEvalPt_sym hm j).1
  have hj_p : MvPolynomial.eval (ciEvalPt m) (symP hm j) = 1 := (eval_ciEvalPt_sym hm j).2.1
  have hj_m : MvPolynomial.eval (ciEvalPt m) (symM hm j) = 1 := by
    simpa [hj_ne0] using (eval_ciEvalPt_sym hm j).2.2.1
  rw [diffDeriv_add, diffDeriv_smul, diffDeriv_smul, diffDeriv_mul, diffDeriv_add,
    diffDeriv_mul, diffDeriv_mul, hj_z, hj_p, hj_m,
    (diffDeriv_sym hm k j).1, (diffDeriv_sym hm k j).2.1, (diffDeriv_sym hm k j).2.2.1,
    (diffDeriv_sym hm k l).2.1, (diffDeriv_sym hm k l).2.2.1]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    split_ifs <;> ring
  · simp only [hkj, Ne.symm hkj, ↓reduceIte]
    split_ifs <;> ring

private lemma speciesDiff_mem_pbwDegreeLE_two {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) :
    speciesANumberOp m - speciesBNumberOp m ∈
      WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 := by
  rw [speciesANumberOp_def, speciesBNumberOp_def]
  exact Submodule.sub_mem _
    (Submodule.sum_mem _ fun j _ ↦ by
      rw [sum_fin_one_eq hm j]; exact modeNumberOp_mem_pbwDegreeLE_two _)
    (Submodule.sum_mem _ fun j _ ↦ by
      rw [sum_fin_one_eq hm j]; exact modeNumberOp_mem_pbwDegreeLE_two _)

private lemma slice_two_speciesDiff {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2
          (speciesANumberOp m - speciesBNumberOp m)) =
      (2 : ℂ) • ∑ j : Fin L, symZ hm j := by
  rw [speciesANumberOp_def, speciesBNumberOp_def, map_sub, map_sub, map_sum, map_sum,
    map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_fin_one_eq hm j, sum_fin_one_eq hm j, slice_two_modeNumberOp, slice_two_modeNumberOp]
  dsimp [symZ]; rw [smul_smul]; norm_num; rfl

private lemma linksHop_mem_pbwDegreeLE_two {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1)
    (ε : Fin L → ℝ) :
    (∑ j : Fin L, (ε j : ℂ) • ∑ μ : Fin (m j),
      (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
        bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))) ∈
      WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 := by
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [sum_fin_one_eq hm j]
  exact Submodule.add_mem _ (create_mul_ann_mem_pbwDegreeLE_two _ _)
    (create_mul_ann_mem_pbwDegreeLE_two _ _)

private lemma js_gaudinTheta_eq {L : ℕ} (m : Fin L → ℕ) (εC : Fin L → ℂ) (j k : Fin L) :
    jordanSchwingerHom m (GaudinModel.gaudinTheta εC j k) =
      (4 * εC j ^ 2 / (εC j ^ 2 - εC k ^ 2)) • (jsSpinZ m j * jsSpinZ m k) +
        (2 * εC j * εC k / (εC j ^ 2 - εC k ^ 2)) •
          (jsSpinPlus m j * jsSpinMinus m k + jsSpinMinus m j * jsSpinPlus m k) := by
  rw [GaudinModel.gaudinTheta_def]
  simp only [map_add, map_smul, map_mul, jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus,
    jordanSchwingerHom_sl2Minus]

private lemma js_gaudinOp_eq {L : ℕ} (m : Fin L → ℕ) (β : ℂ) (εC : Fin L → ℂ) (j : Fin L) :
    jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC j) =
      2 * jsSpinZ m j ^ 2 + (β * εC j) • (jsSpinPlus m j + jsSpinMinus m j) +
        ∑ k ∈ Finset.univ.erase j, jordanSchwingerHom m (GaudinModel.gaudinTheta εC j k) := by
  rw [GaudinModel.gaudinOp_def]
  simp only [map_add, map_mul, map_ofNat, map_pow, map_smul, map_sum,
    jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus,
    mul_zero, zero_smul, add_zero]

private lemma js_casimir_eq {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    jordanSchwingerHom m (GaudinModel.casimir j) =
      2 * jsSpinZ m j ^ 2 + jsSpinPlus m j * jsSpinMinus m j +
        jsSpinMinus m j * jsSpinPlus m j := by
  rw [GaudinModel.casimir_def]
  simp only [map_add, map_mul, map_ofNat, map_pow, jordanSchwingerHom_sl2Z,
    jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus]

private lemma gaudinTheta_mem_pbwDegreeLE_four {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1)
    (εC : Fin L → ℂ) (j k : Fin L) :
    jordanSchwingerHom m (GaudinModel.gaudinTheta εC j k) ∈
      WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 4 := by
  have hz := (jsSpin_mem_pbwDegreeLE_two hm j).1
  have hp := (jsSpin_mem_pbwDegreeLE_two hm j).2.1
  have hmn := (jsSpin_mem_pbwDegreeLE_two hm j).2.2
  have hzk := (jsSpin_mem_pbwDegreeLE_two hm k).1
  have hpk := (jsSpin_mem_pbwDegreeLE_two hm k).2.1
  have hmk := (jsSpin_mem_pbwDegreeLE_two hm k).2.2
  rw [js_gaudinTheta_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (WeylAlgebra.mul_mem_pbwDegreeLE hz hzk))
    (Submodule.smul_mem _ _ (Submodule.add_mem _
      (WeylAlgebra.mul_mem_pbwDegreeLE hp hmk) (WeylAlgebra.mul_mem_pbwDegreeLE hmn hpk)))

private lemma gaudinOp_mem_pbwDegreeLE_four {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1)
    (β : ℂ) (εC : Fin L → ℂ) (j : Fin L) :
    jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC j) ∈
      WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 4 := by
  have hz := (jsSpin_mem_pbwDegreeLE_two hm j).1
  have hp := (jsSpin_mem_pbwDegreeLE_two hm j).2.1
  have hmn := (jsSpin_mem_pbwDegreeLE_two hm j).2.2
  rw [js_gaudinOp_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [two_mul, sq]
    exact Submodule.add_mem _ (WeylAlgebra.mul_mem_pbwDegreeLE hz hz)
      (WeylAlgebra.mul_mem_pbwDegreeLE hz hz)
  · exact WeylAlgebra.pbwDegreeLE_mono (by omega : 2 ≤ 4)
      (Submodule.smul_mem _ _ (Submodule.add_mem _ hp hmn))
  · exact Submodule.sum_mem _ fun k _ ↦ gaudinTheta_mem_pbwDegreeLE_four hm εC j k

private lemma casimir_mem_pbwDegreeLE_four {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    jordanSchwingerHom m (GaudinModel.casimir j) ∈
      WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 4 := by
  have hz := (jsSpin_mem_pbwDegreeLE_two hm j).1
  have hp := (jsSpin_mem_pbwDegreeLE_two hm j).2.1
  have hmn := (jsSpin_mem_pbwDegreeLE_two hm j).2.2
  rw [js_casimir_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [two_mul, sq]
    exact Submodule.add_mem _ (WeylAlgebra.mul_mem_pbwDegreeLE hz hz)
      (WeylAlgebra.mul_mem_pbwDegreeLE hz hz)
  · exact WeylAlgebra.mul_mem_pbwDegreeLE hp hmn
  · exact WeylAlgebra.mul_mem_pbwDegreeLE hmn hp

private lemma slice_four_gaudinTheta {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1)
    (εC : Fin L → ℂ) (j k : Fin L) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 4
          (jordanSchwingerHom m (GaudinModel.gaudinTheta εC j k))) =
      (4 * εC j ^ 2 / (εC j ^ 2 - εC k ^ 2)) • (symZ hm j * symZ hm k) +
        (2 * εC j * εC k / (εC j ^ 2 - εC k ^ 2)) •
          (symP hm j * symM hm k + symM hm j * symP hm k) := by
  have hz := (jsSpin_mem_pbwDegreeLE_two hm j).1
  have hp := (jsSpin_mem_pbwDegreeLE_two hm j).2.1
  have hmn := (jsSpin_mem_pbwDegreeLE_two hm j).2.2
  have hzk := (jsSpin_mem_pbwDegreeLE_two hm k).1
  have hpk := (jsSpin_mem_pbwDegreeLE_two hm k).2.1
  have hmk := (jsSpin_mem_pbwDegreeLE_two hm k).2.2
  rw [js_gaudinTheta_eq, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_add, map_add, WeylAlgebra.homogeneousSlice_mul hz hzk, map_mul,
    (slice_two_jsSpin hm j).1, (slice_two_jsSpin hm k).1,
    WeylAlgebra.homogeneousSlice_mul hp hmk, map_mul,
    (slice_two_jsSpin hm j).2.1, (slice_two_jsSpin hm k).2.2,
    WeylAlgebra.homogeneousSlice_mul hmn hpk, map_mul,
    (slice_two_jsSpin hm j).2.2, (slice_two_jsSpin hm k).2.1]

private lemma slice_four_gaudinOp {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1)
    (β : ℂ) (εC : Fin L → ℂ) (j : Fin L) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 4
          (jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC j))) =
      (2 : ℂ) • symZ hm j ^ 2 +
        ∑ k ∈ Finset.univ.erase j,
          ((4 * εC j ^ 2 / (εC j ^ 2 - εC k ^ 2)) • (symZ hm j * symZ hm k) +
           (2 * εC j * εC k / (εC j ^ 2 - εC k ^ 2)) •
             (symP hm j * symM hm k + symM hm j * symP hm k)) := by
  have hz := (jsSpin_mem_pbwDegreeLE_two hm j).1
  have hp := (jsSpin_mem_pbwDegreeLE_two hm j).2.1
  have hmn := (jsSpin_mem_pbwDegreeLE_two hm j).2.2
  have hlin_deg : (β * εC j) • (jsSpinPlus m j + jsSpinMinus m j) ∈
      WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hp hmn)
  rw [js_gaudinOp_eq, map_add, map_add, map_add, map_add,
    WeylAlgebra.homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (by omega : 2 < 4) hlin_deg,
    map_zero, add_zero]
  congr 1
  · rw [two_mul, map_add, map_add, sq, WeylAlgebra.homogeneousSlice_mul hz hz, map_mul,
      (slice_two_jsSpin hm j).1, ← sq, two_smul]
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ slice_four_gaudinTheta hm εC j k

private lemma slice_four_casimir {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 4
          (jordanSchwingerHom m (GaudinModel.casimir j))) =
      ((2 : ℂ)⁻¹) • symN hm j ^ 2 := by
  have hz := (jsSpin_mem_pbwDegreeLE_two hm j).1
  have hp := (jsSpin_mem_pbwDegreeLE_two hm j).2.1
  have hmn := (jsSpin_mem_pbwDegreeLE_two hm j).2.2
  rw [js_casimir_eq, map_add, map_add, map_add, map_add, two_mul, map_add, map_add, sq,
    WeylAlgebra.homogeneousSlice_mul hz hz, map_mul, (slice_two_jsSpin hm j).1, ← sq,
    WeylAlgebra.homogeneousSlice_mul hp hmn, map_mul,
    (slice_two_jsSpin hm j).2.1, (slice_two_jsSpin hm j).2.2,
    WeylAlgebra.homogeneousSlice_mul hmn hp, map_mul,
    (slice_two_jsSpin hm j).2.2, (slice_two_jsSpin hm j).2.1]
  dsimp [symZ, symP, symM, symN]
  set A : MvPolynomial (ModeVar m) ℂ :=
    MvPolynomial.X (xVar hm j) * MvPolynomial.X (uVar hm j)
  set B : MvPolynomial (ModeVar m) ℂ :=
    MvPolynomial.X (yVar hm j) * MvPolynomial.X (vVar hm j)
  have hAB : MvPolynomial.X (xVar hm j) * MvPolynomial.X (vVar hm j) *
      (MvPolynomial.X (yVar hm j) * MvPolynomial.X (uVar hm j)) = A * B := by
    dsimp [A, B]; ring
  have hBA : MvPolynomial.X (yVar hm j) * MvPolynomial.X (uVar hm j) *
      (MvPolynomial.X (xVar hm j) * MvPolynomial.X (vVar hm j)) = A * B := by
    dsimp [A, B]; ring
  have h2 : (2 : ℂ) • (A * B) = ((2 : ℂ)⁻¹) • ((4 : ℂ) • (A * B)) := by
    rw [smul_smul]; norm_num
  rw [hAB, hBA, add_assoc _ (A * B) (A * B), ← two_smul ℂ (((2 : ℂ)⁻¹ • (A - B)) ^ 2),
    smul_pow, ← two_smul ℂ (A * B), smul_smul,
    show (2 : ℂ) * ((2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ by norm_num, h2, ← smul_add]
  congr 1
  simp only [Algebra.smul_def, map_ofNat]
  ring

private noncomputable def ciPoly {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (U : ℝ)
    (εC : Fin L → ℂ) : Fin (2 * L) → MvPolynomial (ModeVar m) ℂ := fun i ↦
  if i.1 = 0 then
    (4 * (U : ℂ)) • (∑ j : Fin L, symZ hm j) ^ 2
  else if hiL : i.1 < L then
    let j : Fin L := ⟨i.1, hiL⟩
    (2 : ℂ) • symZ hm j ^ 2 +
      ∑ k ∈ Finset.univ.erase j,
        ((4 * (εC j) ^ 2 / ((εC j) ^ 2 - (εC k) ^ 2)) • (symZ hm j * symZ hm k) +
         (2 * εC j * εC k / ((εC j) ^ 2 - (εC k) ^ 2)) •
           (symP hm j * symM hm k + symM hm j * symP hm k))
  else
    let j : Fin L := ⟨i.1 - L, by omega⟩
    ((2 : ℂ)⁻¹) • symN hm j ^ 2

private lemma ciPoly_zero {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (U : ℝ) (εC : Fin L → ℂ)
    (i : Fin (2 * L)) (hi0 : i.1 = 0) :
    ciPoly hm U εC i = (4 * (U : ℂ)) • (∑ j : Fin L, symZ hm j) ^ 2 := by
  rw [ciPoly, ite_eq_left hi0]

private lemma ciPoly_lt {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (U : ℝ) (εC : Fin L → ℂ)
    (i : Fin (2 * L)) (hi0 : i.1 ≠ 0) (hiL : i.1 < L) :
    ciPoly hm U εC i =
      let j : Fin L := ⟨i.1, hiL⟩
      (2 : ℂ) • symZ hm j ^ 2 +
        ∑ k ∈ Finset.univ.erase j,
          ((4 * (εC j) ^ 2 / ((εC j) ^ 2 - (εC k) ^ 2)) • (symZ hm j * symZ hm k) +
           (2 * εC j * εC k / ((εC j) ^ 2 - (εC k) ^ 2)) •
             (symP hm j * symM hm k + symM hm j * symP hm k)) := by
  rw [ciPoly, ite_eq_right hi0, dite_eq_left hiL]

private lemma ciPoly_ge {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (U : ℝ) (εC : Fin L → ℂ)
    (i : Fin (2 * L)) (hiL : ¬ i.1 < L) :
    ciPoly hm U εC i = ((2 : ℂ)⁻¹) • symN hm ⟨i.1 - L, by omega⟩ ^ 2 := by
  have hi0 : i.1 ≠ 0 := by omega
  rw [ciPoly, ite_eq_right hi0, dite_eq_right hiL]

private def ciVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) : Fin (2 * L) → ModeVar m :=
  fun r ↦ if hr : r.1 < L then uVar hm ⟨r.1, hr⟩ else vVar hm ⟨r.1 - L, by omega⟩

private lemma ciVar_lt {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k : Fin L) :
    ciVar hm ⟨k.1, by omega⟩ = uVar hm k := by
  dsimp [ciVar]; rw [dite_eq_left k.isLt]

private lemma ciVar_ge {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k : Fin L) :
    ciVar hm ⟨L + k.1, by omega⟩ = vVar hm k := by
  have hnot : ¬ (L + k.1 < L) := by omega
  have heq : (⟨L + k.1 - L, by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
  dsimp [ciVar]; rw [dite_eq_right hnot, heq]

private lemma ciPoly_algebraicIndependent {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) {U : ℝ} (hU : U ≠ 0) (ε : Fin L → ℝ) (hε_ne0 : ∀ j, ε j ≠ 0)
    (hε_sq : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) :
    AlgebraicIndependent ℂ (ciPoly hm U (fun l ↦ (ε l : ℂ))) := by
  classical
  let εC : Fin L → ℂ := fun l ↦ (ε l : ℂ)
  let P := ciPoly hm U εC
  let a := ciEvalPt m
  let J : Matrix (Fin (2 * L)) (Fin (2 * L)) ℂ :=
    Matrix.of fun i r ↦ MvPolynomial.eval a (MvPolynomial.pderiv (ciVar hm r) (P i))
  refine MvPolynomial.algebraicIndependent_of_det_jacobian_eval_ne_zero P (ciVar hm) a ?_
  change J.det ≠ 0
  apply det_ne_zero_of_vecMul_eq_zero_imp J
  intro w hw
  have hu_row : ∀ k : Fin L, (∑ i : Fin (2 * L), w i * J i ⟨k.1, by omega⟩) = 0 := fun k ↦
    congrFun hw ⟨k.1, by omega⟩
  have hdiff_row : ∀ k : Fin L,
      (∑ i : Fin (2 * L), w i * diffDeriv m hm k (P i)) = 0 := by
    intro k
    have hv_row : (∑ i : Fin (2 * L), w i * J i ⟨L + k.1, by omega⟩) = 0 :=
      congrFun hw ⟨L + k.1, by omega⟩
    calc
      ∑ i : Fin (2 * L), w i * diffDeriv m hm k (P i)
        = ∑ i : Fin (2 * L), (w i * J i ⟨k.1, by omega⟩ - w i * J i ⟨L + k.1, by omega⟩) :=
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp [J, diffDeriv, a]; rw [ciVar_lt, ciVar_ge]; ring
      _ = (∑ i : Fin (2 * L), w i * J i ⟨k.1, by omega⟩) -
            (∑ i : Fin (2 * L), w i * J i ⟨L + k.1, by omega⟩) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hu_row k, hv_row, sub_zero]
  have heval_sumZ : MvPolynomial.eval a (∑ l : Fin L, symZ hm l) = (2 : ℂ)⁻¹ := by
    rw [map_sum, Finset.sum_eq_single ⟨0, hL⟩]
    · simpa [a] using (eval_ciEvalPt_sym hm ⟨0, hL⟩).1
    · intro l _ hl
      have hl1 : l.1 ≠ 0 := fun h ↦ hl (Fin.ext h)
      simpa [a, hl1] using (eval_ciEvalPt_sym hm l).1
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdiff_0 : ∀ k : Fin L, diffDeriv m hm k (P ⟨0, by omega⟩) = 4 * (U : ℂ) := by
    intro k
    have hsum_d : diffDeriv m hm k (∑ l : Fin L, symZ hm l) = 1 := by
      rw [diffDeriv_sum, Finset.sum_eq_single k]
      · simp [(diffDeriv_sym hm k k).1]
      · intro l _ hlk; simp [hlk, (diffDeriv_sym hm k l).1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    dsimp [P]
    rw [ciPoly_zero hm U εC _ rfl, diffDeriv_smul, diffDeriv_sq]
    change (4 * (U : ℂ)) * (2 * MvPolynomial.eval a (∑ l : Fin L, symZ hm l) *
      diffDeriv m hm k (∑ l : Fin L, symZ hm l)) = _
    rw [heval_sumZ, hsum_d]; ring
  have hdiff_gaudin : ∀ (j : Fin L) (hj0 : j.1 ≠ 0) (k : Fin L),
      diffDeriv m hm k (P ⟨j.1, by omega⟩) =
        if k = j then 2 * εC j / (εC j + εC ⟨0, hL⟩) else 0 := by
    intro j hj0 k
    have hj_ne0 : j ≠ ⟨0, hL⟩ := fun h ↦ hj0 (congrArg Fin.val h)
    have hj_z : MvPolynomial.eval a (symZ hm j) = 0 := by
      simpa [a, hj0] using (eval_ciEvalPt_sym hm j).1
    dsimp [P]
    rw [ciPoly_lt hm U εC _ hj0 j.isLt, diffDeriv_add, diffDeriv_smul, diffDeriv_sq]
    change (2 : ℂ) * (2 * MvPolynomial.eval a (symZ hm j) * diffDeriv m hm k (symZ hm j)) +
      diffDeriv m hm k (∑ l ∈ Finset.univ.erase j, _) = _
    rw [hj_z, mul_zero, zero_mul, mul_zero, zero_add, diffDeriv_sum]
    simp_rw [diffDeriv_gaudinTerm hm εC j hj0 k]
    by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl, Finset.sum_eq_single ⟨0, hL⟩]
      · have h0_z : MvPolynomial.eval (ciEvalPt m) (symZ hm ⟨0, hL⟩) = (2 : ℂ)⁻¹ := by
          simpa using (eval_ciEvalPt_sym hm ⟨0, hL⟩).1
        have h0_p : MvPolynomial.eval (ciEvalPt m) (symP hm ⟨0, hL⟩) = 1 :=
          (eval_ciEvalPt_sym hm ⟨0, hL⟩).2.1
        have h0_m : MvPolynomial.eval (ciEvalPt m) (symM hm ⟨0, hL⟩) = 2 := by
          simpa using (eval_ciEvalPt_sym hm ⟨0, hL⟩).2.2.1
        have hden : (εC k) ^ 2 - (εC ⟨0, hL⟩) ^ 2 ≠ 0 := by
          intro h
          have h' : ((ε k ^ 2 - ε ⟨0, hL⟩ ^ 2 : ℝ) : ℂ) = 0 := by
            simpa [εC] using h
          exact hε_sq k ⟨0, hL⟩ hj_ne0 (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h'))
        have hsum_add : εC k + εC ⟨0, hL⟩ ≠ 0 := fun h ↦ hden (by
          have hfac : (εC k) ^ 2 - (εC ⟨0, hL⟩) ^ 2 =
              (εC k - εC ⟨0, hL⟩) * (εC k + εC ⟨0, hL⟩) := by ring
          rw [hfac, h, mul_zero])
        rw [ite_eq_left rfl, h0_z, h0_p, h0_m]
        field_simp [hden, hsum_add]
        ring
      · intro l _ hl0
        have hl1 : l.1 ≠ 0 := fun h ↦ hl0 (Fin.ext h)
        have hl_z : MvPolynomial.eval (ciEvalPt m) (symZ hm l) = 0 := by
          simpa [hl1] using (eval_ciEvalPt_sym hm l).1
        have hl_p : MvPolynomial.eval (ciEvalPt m) (symP hm l) = 1 :=
          (eval_ciEvalPt_sym hm l).2.1
        have hl_m : MvPolynomial.eval (ciEvalPt m) (symM hm l) = 1 := by
          simpa [hl1] using (eval_ciEvalPt_sym hm l).2.2.1
        rw [ite_eq_left rfl, hl_z, hl_p, hl_m]; ring
      · intro h; exact (h (Finset.mem_erase.mpr ⟨hj_ne0.symm, Finset.mem_univ _⟩)).elim
    · rw [ite_eq_right hkj]
      exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right hkj
  have hdiff_cas : ∀ (j k : Fin L), diffDeriv m hm k (P ⟨L + j.1, by omega⟩) = 0 := by
    intro j k
    have hnotL : ¬ (L + j.1 < L) := by omega
    have hj_eq : (⟨L + j.1 - L, by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
    dsimp [P]
    rw [ciPoly_ge hm U εC _ hnotL, hj_eq, diffDeriv_smul, diffDeriv_sq,
      (diffDeriv_sym hm k j).2.2.2, mul_zero, mul_zero]
  have hw0 : w ⟨0, by omega⟩ = 0 := by
    have h0 := hdiff_row ⟨0, hL⟩
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at h0
    · rw [hdiff_0 ⟨0, hL⟩] at h0
      exact (mul_eq_zero.mp h0).resolve_right
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hU))
    · intro i _ hi0
      have hi_pos : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      by_cases hiL : i.1 < L
      · have hj_ne0 : (⟨i.1, hiL⟩ : Fin L) ≠ ⟨0, hL⟩ := fun h ↦ hi_pos (congrArg Fin.val h)
        have heq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
        rw [heq, hdiff_gaudin ⟨i.1, hiL⟩ hi_pos ⟨0, hL⟩,
          ite_eq_right (fun h ↦ absurd h.symm hj_ne0), mul_zero]
      · have heq : i = ⟨L + (⟨i.1 - L, by omega⟩ : Fin L).1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hdiff_cas ⟨i.1 - L, by omega⟩ ⟨0, hL⟩, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hwk_lt : ∀ k : Fin L, w ⟨k.1, by omega⟩ = 0 := by
    intro k; by_cases hk0 : k.1 = 0
    · exact (show (⟨k.1, by omega⟩ : Fin (2 * L)) = ⟨0, by omega⟩ from Fin.ext hk0) ▸ hw0
    · have hk := hdiff_row k
      rw [Finset.sum_eq_single ⟨k.1, by omega⟩] at hk
      · rw [hdiff_gaudin k hk0 k, ite_eq_left rfl] at hk
        have hk_ne0 : k ≠ ⟨0, hL⟩ := fun h ↦ hk0 (congrArg Fin.val h)
        have hden : (εC k) ^ 2 - (εC ⟨0, hL⟩) ^ 2 ≠ 0 := by
          intro h
          have h' : ((ε k ^ 2 - ε ⟨0, hL⟩ ^ 2 : ℝ) : ℂ) = 0 := by
            simpa [εC] using h
          exact hε_sq k ⟨0, hL⟩ hk_ne0 (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h'))
        have hsum_add : εC k + εC ⟨0, hL⟩ ≠ 0 := fun h ↦ hden (by
          have hfac : (εC k) ^ 2 - (εC ⟨0, hL⟩) ^ 2 =
              (εC k - εC ⟨0, hL⟩) * (εC k + εC ⟨0, hL⟩) := by ring
          rw [hfac, h, mul_zero])
        exact (mul_eq_zero.mp hk).resolve_right
          (div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hε_ne0 k)))
            hsum_add)
      · intro i _ hik
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hw0, zero_mul]
        · by_cases hiL : i.1 < L
          · have hne : k ≠ ⟨i.1, hiL⟩ := fun h ↦
              hik (Fin.ext (show i.1 = k.1 from (congrArg Fin.val h).symm))
            rw [show i = ⟨i.1, by omega⟩ from Fin.ext rfl, hdiff_gaudin ⟨i.1, hiL⟩ hi0 k,
              ite_eq_right hne, mul_zero]
          · rw [show i = ⟨L + (⟨i.1 - L, by omega⟩ : Fin L).1, by omega⟩ from
              Fin.ext (by dsimp; omega), hdiff_cas ⟨i.1 - L, by omega⟩ k, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hwk_ge : ∀ k : Fin L, w ⟨L + k.1, by omega⟩ = 0 := by
    intro k; have hk := hu_row k
    rw [Finset.sum_eq_single ⟨L + k.1, by omega⟩] at hk
    · have hnotL : ¬ (L + k.1 < L) := by omega
      have hJk : J ⟨L + k.1, by omega⟩ ⟨k.1, by omega⟩ = MvPolynomial.eval a (symN hm k) := by
        have hj_eq : (⟨L + k.1 - L, by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
        dsimp [J, P]
        rw [ciPoly_ge hm U εC _ hnotL, hj_eq, sq, Derivation.map_smul, eval_smul_complex,
          MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ciVar_lt]
        have hd : MvPolynomial.eval a (MvPolynomial.pderiv (uVar hm k) (symN hm k)) = 1 := by
          simpa [a] using (pderiv_symPMN_eval hm k k).2.2.2.2.1
        rw [hd]; ring
      rw [hJk] at hk
      have hN_ne : MvPolynomial.eval a (symN hm k) ≠ 0 := by
        have := (eval_ciEvalPt_sym hm k).2.2.2
        dsimp [a]; rw [this]; split_ifs <;> norm_num
      exact (mul_eq_zero.mp hk).resolve_right hN_ne
    · intro i _ hik
      by_cases hiL : i.1 < L
      · rw [show i = ⟨i.1, by omega⟩ from Fin.ext rfl, hwk_lt ⟨i.1, hiL⟩, zero_mul]
      · have hiL' : L ≤ i.1 := Nat.le_of_not_lt hiL
        have hne : (⟨i.1 - L, by omega⟩ : Fin L) ≠ k := fun h ↦ by
          have hval : i.1 - L = k.1 := congrArg Fin.val h
          exact hik (Fin.ext (show i.1 = L + k.1 by omega))
        have hJi : J i ⟨k.1, by omega⟩ = 0 := by
          dsimp [J, P]
          rw [ciPoly_ge hm U εC _ hiL, sq, Derivation.map_smul, eval_smul_complex,
            MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ciVar_lt]
          have hd : MvPolynomial.eval a (MvPolynomial.pderiv (uVar hm k)
              (symN hm ⟨i.1 - L, by omega⟩)) = 0 := by
            simpa [a, hne] using (pderiv_symPMN_eval hm k ⟨i.1 - L, by omega⟩).2.2.2.2.1
          rw [hd]; ring
        rw [hJi, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  ext i; by_cases hiL : i.1 < L
  · exact hwk_lt ⟨i.1, hiL⟩
  · exact (show i = ⟨L + (⟨i.1 - L, by omega⟩ : Fin L).1, by omega⟩ from
      Fin.ext (by dsimp; omega)) ▸ hwk_ge ⟨i.1 - L, by omega⟩

/-- **Section 3 Lemma (`main.tex` L358–360)**: When $L \ge 1$, $m_j = 1$ for all $j$, $U \neq 0$,
$\varepsilon_j \neq 0$ for all $j$, and $\varepsilon_j^2 \neq \varepsilon_k^2$ for all $j \neq k$,
the $2L$-element conserved family `linksConservedFamily m U ε` is functionally independent
(`IsFunctionallyIndependent`, Definition 4). -/
theorem isFunctionallyIndependent_linksConservedFamily {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) {U : ℝ} (hU : U ≠ 0) (ε : Fin L → ℝ) (hε_ne0 : ∀ j, ε j ≠ 0)
    (hε_sq : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) :
    IsFunctionallyIndependent (linksConservedFamily m U ε) := by
  classical
  let σ := ModeIndex m ⊕ ModeIndex m
  let K := linksConservedFamily m U ε
  have hcomm : ∀ i j : Fin (2 * L), Commute (K i) (K j) :=
    commute_linksConservedFamily m hU ε hε_sq
  let εC : Fin L → ℂ := fun l ↦ (ε l : ℂ)
  let β : ℂ := (2 * (U : ℂ))⁻¹
  have hK_deg : ∀ i : Fin (2 * L), K i ∈ WeylAlgebra.pbwDegreeLE ℂ σ 4 := by
    intro i; dsimp only [K]; rw [linksConservedFamily_def]
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0, linksHam_def]
      have hNaNb := speciesDiff_mem_pbwDegreeLE_two hm
      have hsq : ((U : ℂ) • (speciesANumberOp m - speciesBNumberOp m) ^ 2) ∈
          WeylAlgebra.pbwDegreeLE ℂ σ 4 := by
        rw [sq]; exact Submodule.smul_mem _ _ (WeylAlgebra.mul_mem_pbwDegreeLE hNaNb hNaNb)
      exact Submodule.add_mem _ hsq
        (WeylAlgebra.pbwDegreeLE_mono (by omega : 2 ≤ 4) (linksHop_mem_pbwDegreeLE_two hm ε))
    · by_cases hiL : i.1 < L
      · rw [ite_eq_right hi0, dite_eq_left hiL]
        exact gaudinOp_mem_pbwDegreeLE_four hm β εC ⟨i.1, hiL⟩
      · rw [ite_eq_right hi0, dite_eq_right hiL]
        exact casimir_mem_pbwDegreeLE_four hm ⟨i.1 - L, by omega⟩
  have hslice_eq : ∀ i : Fin (2 * L),
      WeylAlgebra.sliceMvPolyEquiv ℂ σ (WeylAlgebra.homogeneousSlice ℂ σ 4 (K i)) =
        ciPoly hm U εC i := by
    intro i; dsimp only [K]; rw [linksConservedFamily_def]
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0, ciPoly_zero hm U εC _ hi0, linksHam_def, map_add, map_add,
        WeylAlgebra.homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (by omega : 2 < 4)
          (linksHop_mem_pbwDegreeLE_two hm ε),
        map_zero, add_zero, map_smul, map_smul, sq,
        WeylAlgebra.homogeneousSlice_mul (speciesDiff_mem_pbwDegreeLE_two hm)
          (speciesDiff_mem_pbwDegreeLE_two hm),
        map_mul, slice_two_speciesDiff hm, ← sq, smul_pow, smul_smul]
      congr 1; ring
    · by_cases hiL : i.1 < L
      · rw [ite_eq_right hi0, dite_eq_left hiL, ciPoly_lt hm U εC _ hi0 hiL]
        exact slice_four_gaudinOp hm β εC ⟨i.1, hiL⟩
      · rw [ite_eq_right hi0, dite_eq_right hiL, ciPoly_ge hm U εC _ hiL]
        exact slice_four_casimir hm ⟨i.1 - L, by omega⟩
  rw [isFunctionallyIndependent_iff_injective_mvEvalCommAlgHom hcomm]
  refine WeylAlgebra.mvEvalCommAlgHom_injective_of_algebraicIndependent_homogeneousSlice
    hcomm (by omega) hK_deg ?_
  have hfun : (fun i : Fin (2 * L) ↦ WeylAlgebra.sliceMvPolyEquiv ℂ σ
      (WeylAlgebra.homogeneousSlice ℂ σ 4 (K i))) = ciPoly hm U εC := funext hslice_eq
  rw [hfun]
  exact ciPoly_algebraicIndependent hL m hm hU ε hε_ne0 hε_sq

/-- Conserved $2L$-element family for the free-boson ($U = 0$) single-mode case:
$\{H, \varepsilon_1 (a_1^\dagger b_1 + b_1^\dagger a_1), \dots,
\varepsilon_{L-1}(a_{L-1}^\dagger b_{L-1} + b_{L-1}^\dagger a_{L-1}), N_0, \dots, N_{L-1}\}$. -/
private noncomputable def linksZeroUConservedFamily {L : ℕ} (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (ε : Fin L → ℝ) :
    Fin (2 * L) → WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) := fun idx ↦
  if idx.1 = 0 then
    linksHam m 0 ε
  else if hL : idx.1 < L then
    (Complex.ofReal (ε ⟨idx.1, hL⟩)) • (jsSpinPlus m ⟨idx.1, hL⟩ + jsSpinMinus m ⟨idx.1, hL⟩)
  else
    let j : Fin L := ⟨idx.1 - L, by omega⟩
    modeNumberOp (Sum.inl ⟨j, siteZ0 hm j⟩) + modeNumberOp (Sum.inr ⟨j, siteZ0 hm j⟩)

private lemma linksZeroUConservedFamily_zero {L : ℕ} (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (ε : Fin L → ℝ) (i : Fin (2 * L)) (hi : i.1 = 0) :
    linksZeroUConservedFamily m hm ε i = linksHam m 0 ε := by
  rw [linksZeroUConservedFamily, ite_eq_left hi]

private lemma linksZeroUConservedFamily_lt {L : ℕ} (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (ε : Fin L → ℝ) (i : Fin (2 * L)) (hi0 : i.1 ≠ 0) (hiL : i.1 < L) :
    linksZeroUConservedFamily m hm ε i =
      (Complex.ofReal (ε ⟨i.1, hiL⟩)) •
        (jsSpinPlus m ⟨i.1, hiL⟩ + jsSpinMinus m ⟨i.1, hiL⟩) := by
  rw [linksZeroUConservedFamily, ite_eq_right hi0, dite_eq_left hiL]

private lemma linksZeroUConservedFamily_ge {L : ℕ} (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (ε : Fin L → ℝ) (i : Fin (2 * L)) (hiL : ¬ i.1 < L) :
    linksZeroUConservedFamily m hm ε i =
      modeNumberOp (Sum.inl ⟨⟨i.1 - L, by omega⟩, siteZ0 hm ⟨i.1 - L, by omega⟩⟩) +
        modeNumberOp (Sum.inr ⟨⟨i.1 - L, by omega⟩, siteZ0 hm ⟨i.1 - L, by omega⟩⟩) := by
  have hi0 : i.1 ≠ 0 := by omega
  rw [linksZeroUConservedFamily, ite_eq_right hi0, dite_eq_right hiL]

private lemma linksHam_zero_eq {L : ℕ} (m : Fin L → ℕ) (hm : ∀ j, m j = 1) (ε : Fin L → ℝ) :
    linksHam m 0 ε =
      ∑ j : Fin L, (Complex.ofReal (ε j)) • (jsSpinPlus m j + jsSpinMinus m j) := by
  rw [linksHam_def, Complex.ofReal_zero, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jsSpinPlus_def, jsSpinMinus_def, sum_fin_one_eq hm j, sum_fin_one_eq hm j,
    sum_fin_one_eq hm j]

private lemma commute_siteNumber_jsSpinPM {L : ℕ} (m : Fin L → ℕ) (hm : ∀ j, m j = 1)
    (j k : Fin L) :
    Commute (modeNumberOp (Sum.inl ⟨j, siteZ0 hm j⟩) + modeNumberOp (Sum.inr ⟨j, siteZ0 hm j⟩))
      (jsSpinPlus m k + jsSpinMinus m k) := by
  let sA : ModeIndex m ⊕ ModeIndex m := Sum.inl ⟨j, siteZ0 hm j⟩
  let sB : ModeIndex m ⊕ ModeIndex m := Sum.inr ⟨j, siteZ0 hm j⟩
  rw [jsSpinPlus_def, jsSpinMinus_def, sum_fin_one_eq hm k, sum_fin_one_eq hm k]
  by_cases hjk : j = k
  · subst hjk
    have hne : sA ≠ sB := by simp [sA, sB]
    have h1 : (modeNumberOp sA + modeNumberOp sB) * (bosonCreate sA * bosonAnnihilate sB) =
        (bosonCreate sA * bosonAnnihilate sB) * (modeNumberOp sA + modeNumberOp sB) := by
      simp only [modeNumberOp_def, bosonCreate_def, bosonAnnihilate_def]
      set X₁ := WeylAlgebra.X ℂ sA; set D₁ := WeylAlgebra.D ℂ sA
      set X₂ := WeylAlgebra.X ℂ sB; set D₂ := WeylAlgebra.D ℂ sB
      have hA1 : X₁ * D₁ * (X₁ * D₂) = X₁ * (X₁ * D₁ + 1) * D₂ := by
        calc X₁ * D₁ * (X₁ * D₂) = X₁ * (D₁ * X₁) * D₂ := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_X_self sA]
      have hA2 : X₁ * D₂ * (X₁ * D₁) = X₁ * X₁ * D₁ * D₂ := by
        calc X₁ * D₂ * (X₁ * D₁) = X₁ * (D₂ * X₁) * D₁ := by noncomm_ring
          _ = X₁ * (X₁ * D₂) * D₁ := by rw [WeylAlgebra.D_mul_X_of_ne hne.symm]
          _ = X₁ * X₁ * (D₂ * D₁) := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_D sB sA]; noncomm_ring
      have hB1 : X₂ * D₂ * (X₁ * D₂) = X₁ * X₂ * D₂ * D₂ := by
        calc X₂ * D₂ * (X₁ * D₂) = X₂ * (D₂ * X₁) * D₂ := by noncomm_ring
          _ = (X₂ * X₁) * D₂ * D₂ := by rw [WeylAlgebra.D_mul_X_of_ne hne.symm]; noncomm_ring
          _ = _ := by rw [WeylAlgebra.X_mul_X sB sA]
      have hB2 : X₁ * D₂ * (X₂ * D₂) = X₁ * (X₂ * D₂ + 1) * D₂ := by
        calc X₁ * D₂ * (X₂ * D₂) = X₁ * (D₂ * X₂) * D₂ := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_X_self sB]
      rw [add_mul, mul_add, hA1, hA2, hB1, hB2]; noncomm_ring
    have h2 : (modeNumberOp sA + modeNumberOp sB) * (bosonCreate sB * bosonAnnihilate sA) =
        (bosonCreate sB * bosonAnnihilate sA) * (modeNumberOp sA + modeNumberOp sB) := by
      simp only [modeNumberOp_def, bosonCreate_def, bosonAnnihilate_def]
      set X₁ := WeylAlgebra.X ℂ sA; set D₁ := WeylAlgebra.D ℂ sA
      set X₂ := WeylAlgebra.X ℂ sB; set D₂ := WeylAlgebra.D ℂ sB
      have hA1 : X₁ * D₁ * (X₂ * D₁) = X₁ * X₂ * D₁ * D₁ := by
        calc X₁ * D₁ * (X₂ * D₁) = X₁ * (D₁ * X₂) * D₁ := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_X_of_ne hne]; noncomm_ring
      have hA2 : X₂ * D₁ * (X₁ * D₁) = X₂ * (X₁ * D₁ + 1) * D₁ := by
        calc X₂ * D₁ * (X₁ * D₁) = X₂ * (D₁ * X₁) * D₁ := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_X_self sA]
      have hB1 : X₂ * D₂ * (X₂ * D₁) = X₂ * (X₂ * D₂ + 1) * D₁ := by
        calc X₂ * D₂ * (X₂ * D₁) = X₂ * (D₂ * X₂) * D₁ := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_X_self sB]
      have hB2 : X₂ * D₁ * (X₂ * D₂) = X₂ * X₂ * D₂ * D₁ := by
        calc X₂ * D₁ * (X₂ * D₂) = X₂ * (D₁ * X₂) * D₂ := by noncomm_ring
          _ = X₂ * (X₂ * D₁) * D₂ := by rw [WeylAlgebra.D_mul_X_of_ne hne]
          _ = X₂ * X₂ * (D₁ * D₂) := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_D sA sB]; noncomm_ring
      have hXAB : X₂ * X₁ = X₁ * X₂ := WeylAlgebra.X_mul_X sB sA
      rw [add_mul, mul_add, hA1, hA2, hB1, hB2]
      calc X₁ * X₂ * D₁ * D₁ + X₂ * (X₂ * D₂ + 1) * D₁
          = (X₂ * X₁) * D₁ * D₁ + X₂ * (X₂ * D₂) * D₁ + X₂ * D₁ := by rw [hXAB]; noncomm_ring
        _ = _ := by noncomm_ring
    exact Commute.add_right (show Commute _ _ from h1) h2
  · have hne : ∀ a b : ModeIndex m ⊕ ModeIndex m,
        (a = sA ∨ a = sB) →
        (b = Sum.inl ⟨k, siteZ0 hm k⟩ ∨ b = Sum.inr ⟨k, siteZ0 hm k⟩) → a ≠ b := by
      intro a b ha hb hab; subst hab
      rcases ha with rfl | rfl <;> rcases hb with hb | hb
      · exact hjk (Sigma.mk.inj_iff.mp (Sum.inl.inj hb)).1
      · exact absurd hb (by simp [sA])
      · exact absurd hb (by simp [sB])
      · exact hjk (Sigma.mk.inj_iff.mp (Sum.inr.inj hb)).1
    have hc : ∀ (x y c d : ModeIndex m ⊕ ModeIndex m),
        (x = sA ∨ x = sB) → (y = sA ∨ y = sB) →
        (c = Sum.inl ⟨k, siteZ0 hm k⟩ ∨ c = Sum.inr ⟨k, siteZ0 hm k⟩) →
        (d = Sum.inl ⟨k, siteZ0 hm k⟩ ∨ d = Sum.inr ⟨k, siteZ0 hm k⟩) →
        Commute (bosonCreate x * bosonAnnihilate y) (bosonCreate c * bosonAnnihilate d) :=
      fun x y c d hx hy hc' hd ↦
        ((commute_bosonCreate x c).mul_right
          (commute_bosonAnnihilate_bosonCreate_of_ne (hne x d hx hd).symm).symm).mul_left
          ((commute_bosonAnnihilate_bosonCreate_of_ne (hne y c hy hc')).mul_right
            (commute_bosonAnnihilate y d))
    simp only [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
    exact (hc sA sA _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) |>.add_right
      (hc sA sA _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))).add_left
      (hc sB sB _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) |>.add_right
      (hc sB sB _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)))

private noncomputable def zeroUEvalPt {L : ℕ} (m : Fin L → ℕ) : ModeVar m → ℂ
  | Sum.inl (Sum.inl _) => 1
  | _ => 0

private lemma zeroUEvalPt_xVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    zeroUEvalPt m (xVar hm j) = 1 := rfl

private lemma zeroUEvalPt_yVar {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (j : Fin L) :
    zeroUEvalPt m (yVar hm j) = 0 := rfl

private lemma eval_b_pderiv_symPMN {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (k l : Fin L) :
    MvPolynomial.eval (zeroUEvalPt m) (MvPolynomial.pderiv (uVar hm k) (symP hm l)) = 0 ∧
    MvPolynomial.eval (zeroUEvalPt m) (MvPolynomial.pderiv (vVar hm k) (symP hm l)) =
      (if l = k then 1 else 0) ∧
    MvPolynomial.eval (zeroUEvalPt m) (MvPolynomial.pderiv (uVar hm k) (symM hm l)) = 0 ∧
    MvPolynomial.eval (zeroUEvalPt m) (MvPolynomial.pderiv (vVar hm k) (symM hm l)) = 0 ∧
    MvPolynomial.eval (zeroUEvalPt m) (MvPolynomial.pderiv (uVar hm k) (symN hm l)) =
      (if l = k then 1 else 0) ∧
    MvPolynomial.eval (zeroUEvalPt m) (MvPolynomial.pderiv (vVar hm k) (symN hm l)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [symP, eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_uVar hm l k),
      ite_eq_right (vVar_ne_uVar hm l k)]
  · rw [symP, eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_vVar hm l k), zeroUEvalPt_xVar]
    simp only [vVar_eq_iff]
  · rw [symM, eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_uVar hm l k), zeroUEvalPt_yVar, ite_self]
  · rw [symM, eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_vVar hm l k),
      ite_eq_right (uVar_ne_vVar hm l k)]
  · rw [symN, map_add, map_add, eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_uVar hm l k),
      eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_uVar hm l k),
      ite_eq_right (vVar_ne_uVar hm l k), zeroUEvalPt_xVar, add_zero]
    simp only [uVar_eq_iff]
  · rw [symN, map_add, map_add, eval_pderiv_X_mul_X _ _ _ _ (xVar_ne_vVar hm l k),
      eval_pderiv_X_mul_X _ _ _ _ (yVar_ne_vVar hm l k),
      ite_eq_right (uVar_ne_vVar hm l k), zeroUEvalPt_yVar, ite_self, zero_add]

private noncomputable def zeroUPoly {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1)
    (ε : Fin L → ℝ) : Fin (2 * L) → MvPolynomial (ModeVar m) ℂ := fun i ↦
  if i.1 = 0 then ∑ j : Fin L, (Complex.ofReal (ε j)) • (symP hm j + symM hm j)
  else if hiL : i.1 < L then
    (Complex.ofReal (ε ⟨i.1, hiL⟩)) • (symP hm ⟨i.1, hiL⟩ + symM hm ⟨i.1, hiL⟩)
  else symN hm ⟨i.1 - L, by omega⟩

private lemma zeroUPoly_zero {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (ε : Fin L → ℝ)
    (i : Fin (2 * L)) (hi0 : i.1 = 0) :
    zeroUPoly hm ε i = ∑ j : Fin L, (Complex.ofReal (ε j)) • (symP hm j + symM hm j) := by
  rw [zeroUPoly, ite_eq_left hi0]

private lemma zeroUPoly_lt {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (ε : Fin L → ℝ)
    (i : Fin (2 * L)) (hi0 : i.1 ≠ 0) (hiL : i.1 < L) :
    zeroUPoly hm ε i =
      (Complex.ofReal (ε ⟨i.1, hiL⟩)) • (symP hm ⟨i.1, hiL⟩ + symM hm ⟨i.1, hiL⟩) := by
  rw [zeroUPoly, ite_eq_right hi0, dite_eq_left hiL]

private lemma zeroUPoly_ge {L : ℕ} {m : Fin L → ℕ} (hm : ∀ j, m j = 1) (ε : Fin L → ℝ)
    (i : Fin (2 * L)) (hiL : ¬ i.1 < L) :
    zeroUPoly hm ε i = symN hm ⟨i.1 - L, by omega⟩ := by
  have hi0 : i.1 ≠ 0 := by omega
  rw [zeroUPoly, ite_eq_right hi0, dite_eq_right hiL]

private lemma zeroUPoly_algebraicIndependent {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (ε : Fin L → ℝ) (hε_ne0 : ∀ j, ε j ≠ 0) :
    AlgebraicIndependent ℂ (zeroUPoly hm ε) := by
  classical
  let P := zeroUPoly hm ε
  let b := zeroUEvalPt m
  let J : Matrix (Fin (2 * L)) (Fin (2 * L)) ℂ :=
    Matrix.of fun i r ↦ MvPolynomial.eval b (MvPolynomial.pderiv (ciVar hm r) (P i))
  refine MvPolynomial.algebraicIndependent_of_det_jacobian_eval_ne_zero P (ciVar hm) b ?_
  change J.det ≠ 0
  apply det_ne_zero_of_vecMul_eq_zero_imp J
  intro w hw
  have hu : ∀ k : Fin L, (∑ i : Fin (2 * L), w i * J i ⟨k.1, by omega⟩) = 0 := fun k ↦
    congrFun hw ⟨k.1, by omega⟩
  have hv : ∀ k : Fin L, (∑ i : Fin (2 * L), w i * J i ⟨L + k.1, by omega⟩) = 0 := fun k ↦
    congrFun hw ⟨L + k.1, by omega⟩
  have hwk_ge : ∀ k : Fin L, w ⟨L + k.1, by omega⟩ = 0 := by
    intro k; have hk := hu k
    rw [Finset.sum_eq_single ⟨L + k.1, by omega⟩] at hk
    · have hnotL : ¬ (L + k.1 < L) := by omega
      have hJk : J ⟨L + k.1, by omega⟩ ⟨k.1, by omega⟩ = 1 := by
        dsimp [J, P]; rw [zeroUPoly_ge hm ε _ hnotL, ciVar_lt]
        rw [show (⟨L + k.1 - L, by omega⟩ : Fin L) = k from Fin.ext (by dsimp; omega)]
        simpa [b] using (eval_b_pderiv_symPMN hm k k).2.2.2.2.1
      rw [hJk, mul_one] at hk; exact hk
    · intro i _ hik
      have hJi : J i ⟨k.1, by omega⟩ = 0 := by
        dsimp [J, P]
        by_cases hi0 : i.1 = 0
        · rw [zeroUPoly_zero hm ε _ hi0, ciVar_lt, map_sum, map_sum]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [Derivation.map_smul, eval_smul_complex, map_add, map_add,
            (eval_b_pderiv_symPMN hm k l).1, (eval_b_pderiv_symPMN hm k l).2.2.1,
            add_zero, mul_zero]
        · by_cases hiL : i.1 < L
          · rw [zeroUPoly_lt hm ε _ hi0 hiL, ciVar_lt, Derivation.map_smul, eval_smul_complex,
              map_add, map_add, (eval_b_pderiv_symPMN hm k ⟨i.1, hiL⟩).1,
              (eval_b_pderiv_symPMN hm k ⟨i.1, hiL⟩).2.2.1, add_zero, mul_zero]
          · have hiL' : L ≤ i.1 := Nat.le_of_not_lt hiL
            have hne : (⟨i.1 - L, by omega⟩ : Fin L) ≠ k := fun h ↦ by
              have hval : i.1 - L = k.1 := congrArg Fin.val h
              exact hik (Fin.ext (show i.1 = L + k.1 by omega))
            rw [zeroUPoly_ge hm ε _ hiL, ciVar_lt]
            simpa [b, hne] using (eval_b_pderiv_symPMN hm k ⟨i.1 - L, by omega⟩).2.2.2.2.1
      rw [hJi, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hw0 : w ⟨0, by omega⟩ = 0 := by
    have h0 := hv ⟨0, hL⟩
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at h0
    · have hJ0 : J ⟨0, by omega⟩ ⟨L + (⟨0, hL⟩ : Fin L).1, by omega⟩ = (ε ⟨0, hL⟩ : ℂ) := by
        dsimp only [J, P]
        rw [Matrix.of_apply, zeroUPoly_zero hm ε _ rfl, ciVar_ge hm ⟨0, hL⟩, map_sum, map_sum,
          Finset.sum_eq_single ⟨0, hL⟩]
        · rw [Derivation.map_smul, eval_smul_complex, map_add, map_add,
            (eval_b_pderiv_symPMN hm ⟨0, hL⟩ ⟨0, hL⟩).2.1,
            (eval_b_pderiv_symPMN hm ⟨0, hL⟩ ⟨0, hL⟩).2.2.2.1]
          simp
        · intro l _ hl
          rw [Derivation.map_smul, eval_smul_complex, map_add, map_add,
            (eval_b_pderiv_symPMN hm ⟨0, hL⟩ l).2.1,
            (eval_b_pderiv_symPMN hm ⟨0, hL⟩ l).2.2.2.1]
          simp [hl]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hJ0] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr (hε_ne0 ⟨0, hL⟩))
    · intro i _ hi0
      have hi_pos : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      by_cases hiL : i.1 < L
      · have hj : (⟨i.1, hiL⟩ : Fin L) ≠ ⟨0, hL⟩ := fun h ↦ hi_pos (congrArg Fin.val h)
        have hJi : J i ⟨L + (⟨0, hL⟩ : Fin L).1, by omega⟩ = 0 := by
          dsimp only [J, P]
          rw [Matrix.of_apply, zeroUPoly_lt hm ε _ hi_pos hiL, ciVar_ge hm ⟨0, hL⟩,
            Derivation.map_smul, eval_smul_complex, map_add, map_add,
            (eval_b_pderiv_symPMN hm ⟨0, hL⟩ ⟨i.1, hiL⟩).2.1,
            (eval_b_pderiv_symPMN hm ⟨0, hL⟩ ⟨i.1, hiL⟩).2.2.2.1]
          simp [hj]
        rw [hJi, mul_zero]
      · have hiL' : L ≤ i.1 := Nat.le_of_not_lt hiL
        rw [show i = ⟨L + (⟨i.1 - L, by omega⟩ : Fin L).1, by omega⟩ from
          Fin.ext (by dsimp; omega), hwk_ge ⟨i.1 - L, by omega⟩, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hwk_lt : ∀ k : Fin L, w ⟨k.1, by omega⟩ = 0 := by
    intro k; by_cases hk0 : k.1 = 0
    · exact (show (⟨k.1, by omega⟩ : Fin (2 * L)) = ⟨0, by omega⟩ from Fin.ext hk0) ▸ hw0
    · have hk := hv k
      rw [Finset.sum_eq_single ⟨k.1, by omega⟩] at hk
      · have hJk : J ⟨k.1, by omega⟩ ⟨L + k.1, by omega⟩ = (ε k : ℂ) := by
          dsimp [J, P]
          rw [zeroUPoly_lt hm ε _ hk0 k.isLt, ciVar_ge, Derivation.map_smul, eval_smul_complex,
            map_add, map_add, (eval_b_pderiv_symPMN hm k k).2.1,
            (eval_b_pderiv_symPMN hm k k).2.2.2.1]
          simp
        rw [hJk] at hk
        exact (mul_eq_zero.mp hk).resolve_right (Complex.ofReal_ne_zero.mpr (hε_ne0 k))
      · intro i _ hik
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hw0, zero_mul]
        · by_cases hiL : i.1 < L
          · have hne : (⟨i.1, hiL⟩ : Fin L) ≠ k := fun h ↦
              hik (Fin.ext (show i.1 = k.1 from congrArg Fin.val h))
            have hJi : J i ⟨L + k.1, by omega⟩ = 0 := by
              dsimp [J, P]
              rw [zeroUPoly_lt hm ε _ hi0 hiL, ciVar_ge, Derivation.map_smul, eval_smul_complex,
                map_add, map_add, (eval_b_pderiv_symPMN hm k ⟨i.1, hiL⟩).2.1,
                (eval_b_pderiv_symPMN hm k ⟨i.1, hiL⟩).2.2.2.1]
              simp [hne]
            rw [hJi, mul_zero]
          · have hiL' : L ≤ i.1 := Nat.le_of_not_lt hiL
            rw [show i = ⟨L + (⟨i.1 - L, by omega⟩ : Fin L).1, by omega⟩ from
              Fin.ext (by dsimp; omega), hwk_ge ⟨i.1 - L, by omega⟩, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
  ext i; by_cases hiL : i.1 < L
  · exact hwk_lt ⟨i.1, hiL⟩
  · exact (show i = ⟨L + (⟨i.1 - L, by omega⟩ : Fin L).1, by omega⟩ from
      Fin.ext (by dsimp; omega)) ▸ hwk_ge ⟨i.1 - L, by omega⟩

private lemma isFunctionallyIndependent_linksZeroU {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (ε : Fin L → ℝ) (hε_ne0 : ∀ j, ε j ≠ 0)
    (hcomm : ∀ a b : Fin (2 * L),
      Commute (linksZeroUConservedFamily m hm ε a) (linksZeroUConservedFamily m hm ε b)) :
    IsFunctionallyIndependent (linksZeroUConservedFamily m hm ε) := by
  classical
  let σ := ModeIndex m ⊕ ModeIndex m
  let K := linksZeroUConservedFamily m hm ε
  have hK_deg : ∀ i : Fin (2 * L), K i ∈ WeylAlgebra.pbwDegreeLE ℂ σ 2 := by
    intro i; dsimp [K]
    by_cases hi0 : i.1 = 0
    · rw [linksZeroUConservedFamily_zero m hm ε i hi0, linksHam_zero_eq m hm ε]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.add_mem _ (jsSpin_mem_pbwDegreeLE_two hm j).2.1
          (jsSpin_mem_pbwDegreeLE_two hm j).2.2)
    · by_cases hiL : i.1 < L
      · rw [linksZeroUConservedFamily_lt m hm ε i hi0 hiL]
        exact Submodule.smul_mem _ _
          (Submodule.add_mem _ (jsSpin_mem_pbwDegreeLE_two hm _).2.1
            (jsSpin_mem_pbwDegreeLE_two hm _).2.2)
      · rw [linksZeroUConservedFamily_ge m hm ε i hiL]
        exact Submodule.add_mem _ (modeNumberOp_mem_pbwDegreeLE_two _)
          (modeNumberOp_mem_pbwDegreeLE_two _)
  have hslice : ∀ i : Fin (2 * L),
      WeylAlgebra.sliceMvPolyEquiv ℂ σ (WeylAlgebra.homogeneousSlice ℂ σ 2 (K i)) =
        zeroUPoly hm ε i := by
    intro i; dsimp [K]
    by_cases hi0 : i.1 = 0
    · rw [linksZeroUConservedFamily_zero m hm ε i hi0, zeroUPoly_zero hm ε i hi0,
        linksHam_zero_eq m hm ε, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, map_add, map_add, (slice_two_jsSpin hm j).2.1,
        (slice_two_jsSpin hm j).2.2]
    · by_cases hiL : i.1 < L
      · rw [linksZeroUConservedFamily_lt m hm ε i hi0 hiL, zeroUPoly_lt hm ε i hi0 hiL,
          map_smul, map_smul, map_add, map_add, (slice_two_jsSpin hm _).2.1,
          (slice_two_jsSpin hm _).2.2]
      · rw [linksZeroUConservedFamily_ge m hm ε i hiL, zeroUPoly_ge hm ε i hiL,
          map_add, map_add, slice_two_modeNumberOp, slice_two_modeNumberOp]; rfl
  rw [isFunctionallyIndependent_iff_injective_mvEvalCommAlgHom hcomm]
  refine WeylAlgebra.mvEvalCommAlgHom_injective_of_algebraicIndependent_homogeneousSlice
    hcomm (by omega) hK_deg ?_
  have hfun : (fun i : Fin (2 * L) ↦ WeylAlgebra.sliceMvPolyEquiv ℂ σ
      (WeylAlgebra.homogeneousSlice ℂ σ 2 (K i))) = zeroUPoly hm ε := funext hslice
  rw [hfun]
  exact zeroUPoly_algebraicIndependent hL m hm ε hε_ne0

private lemma isNontrivialPoly_jsSpinPlus_add_jsSpinMinus {L : ℕ} (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (j : Fin L) :
    IsNontrivialPoly (jsSpinPlus m j + jsSpinMinus m j) := by
  let σ := ModeIndex m ⊕ ModeIndex m
  let sA : σ := Sum.inl ⟨j, siteZ0 hm j⟩
  let sB : σ := Sum.inr ⟨j, siteZ0 hm j⟩
  apply isNontrivialPoly_of_pbw_coeff_ne_zero
    (p := (Finsupp.single sA 1, Finsupp.single sB 1))
    (fun h ↦ by simpa using congrArg (fun q : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ q.1 sA) h)
  rw [jsSpinPlus_def, jsSpinMinus_def, sum_fin_one_eq hm j, sum_fin_one_eq hm j]
  have h1 : bosonCreate sA * bosonAnnihilate sB =
      WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single sA 1, Finsupp.single sB 1) := by
    simp [bosonCreate_def, bosonAnnihilate_def]
  have h2 : bosonCreate sB * bosonAnnihilate sA =
      WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single sB 1, Finsupp.single sA 1) := by
    simp [bosonCreate_def, bosonAnnihilate_def]
  rw [h1, h2, map_add, Finsupp.coe_add, Pi.add_apply, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
  · simp
  · intro h
    have h' := congrArg (fun q : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ q.1 sB) h
    simp [show sB ≠ sA by simp [sA, sB]] at h'

private lemma isNontrivialPoly_siteNumber {L : ℕ} (m : Fin L → ℕ) (hm : ∀ j, m j = 1)
    (j : Fin L) :
    IsNontrivialPoly
      (modeNumberOp (Sum.inl (⟨j, siteZ0 hm j⟩ : ModeIndex m)) +
        modeNumberOp (Sum.inr (⟨j, siteZ0 hm j⟩ : ModeIndex m))) := by
  let σ := ModeIndex m ⊕ ModeIndex m
  let sA : σ := Sum.inl ⟨j, siteZ0 hm j⟩
  let sB : σ := Sum.inr ⟨j, siteZ0 hm j⟩
  apply isNontrivialPoly_of_pbw_coeff_ne_zero
    (p := (Finsupp.single sA 1, Finsupp.single sA 1))
    (fun h ↦ by simpa using congrArg (fun q : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ q.1 sA) h)
  have h1 : modeNumberOp sA =
      WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single sA 1, Finsupp.single sA 1) := by
    simp [modeNumberOp_def]
  have h2 : modeNumberOp sB =
      WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single sB 1, Finsupp.single sB 1) := by
    simp [modeNumberOp_def]
  rw [h1, h2, map_add, Finsupp.coe_add, Pi.add_apply, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
  · simp
  · intro h
    have h' := congrArg (fun q : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ q.1 sB) h
    simp [show sB ≠ sA by simp [sA, sB]] at h'

/-- **Corollary 2 (free-boson case $U = 0$, ``)**: When $L \ge 1$, $m_j = 1$ for
all $j$, and $\varepsilon_j \neq 0$ for all $j$, `linksHam m 0 ε` is completely integrable
(`IsCompletelyIntegrable`, Definition 5). -/
theorem isCompletelyIntegrable_linksHam_of_zero_U {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (ε : Fin L → ℝ) (hε_ne0 : ∀ j, ε j ≠ 0) :
    IsCompletelyIntegrable (linksHam m 0 ε) := by
  classical
  let σ := ModeIndex m ⊕ ModeIndex m
  have ⟨hH, hdof⟩ :=
    isBosonicHamiltonian_and_dof_linksHam hL m (fun j ↦ by rw [hm j]) 0 ε (Or.inr hε_ne0)
  let K := linksZeroUConservedFamily m hm ε
  have hlinks0 := linksHam_zero_eq m hm ε
  have hspin_comm : ∀ j k : Fin L,
      Commute (jsSpinPlus m j + jsSpinMinus m j) (jsSpinPlus m k + jsSpinMinus m k) := by
    intro j k; by_cases hjk : j = k
    · subst hjk; exact Commute.refl _
    · have hc := (GaudinModel.commute_sl2Plus (K := ℂ) j k).map (jordanSchwingerHom m)
      have hc2 := (GaudinModel.commute_sl2Plus_sl2Minus_of_ne (K := ℂ) hjk).map
        (jordanSchwingerHom m)
      have hc3 := (GaudinModel.commute_sl2Plus_sl2Minus_of_ne (K := ℂ) (Ne.symm hjk)).map
        (jordanSchwingerHom m)
      have hc4 := (GaudinModel.commute_sl2Minus (K := ℂ) j k).map (jordanSchwingerHom m)
      simp only [jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus] at hc hc2 hc3 hc4
      exact (hc.add_right hc2).add_left (hc3.symm.add_right hc4)
  have hcomm : ∀ a b : Fin (2 * L), Commute (K a) (K b) := by
    intro a b; dsimp [K]
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · rw [linksZeroUConservedFamily_zero m hm ε a ha0,
        linksZeroUConservedFamily_zero m hm ε b hb0]
    · by_cases hbL : b.1 < L
      · rw [linksZeroUConservedFamily_zero m hm ε a ha0,
          linksZeroUConservedFamily_lt m hm ε b hb0 hbL, hlinks0]
        exact (Commute.sum_left _ _ _ fun l _ ↦ (hspin_comm l _).smul_left _).smul_right _
      · rw [linksZeroUConservedFamily_zero m hm ε a ha0,
          linksZeroUConservedFamily_ge m hm ε b hbL, hlinks0]
        exact Commute.sum_left _ _ _ fun l _ ↦
          (commute_siteNumber_jsSpinPM m hm _ l).symm.smul_left _
    · by_cases haL : a.1 < L
      · rw [linksZeroUConservedFamily_lt m hm ε a ha0 haL,
          linksZeroUConservedFamily_zero m hm ε b hb0, hlinks0]
        exact (Commute.sum_right _ _ _ fun l _ ↦ (hspin_comm _ l).smul_right _).smul_left _
      · rw [linksZeroUConservedFamily_ge m hm ε a haL,
          linksZeroUConservedFamily_zero m hm ε b hb0, hlinks0]
        exact Commute.sum_right _ _ _ fun l _ ↦
          (commute_siteNumber_jsSpinPM m hm _ l).smul_right _
    · by_cases haL : a.1 < L <;> by_cases hbL : b.1 < L
      · rw [linksZeroUConservedFamily_lt m hm ε a ha0 haL,
          linksZeroUConservedFamily_lt m hm ε b hb0 hbL]
        exact ((hspin_comm _ _).smul_left _).smul_right _
      · rw [linksZeroUConservedFamily_lt m hm ε a ha0 haL,
          linksZeroUConservedFamily_ge m hm ε b hbL]
        exact (commute_siteNumber_jsSpinPM m hm _ _).symm.smul_left _
      · rw [linksZeroUConservedFamily_ge m hm ε a haL,
          linksZeroUConservedFamily_lt m hm ε b hb0 hbL]
        exact (commute_siteNumber_jsSpinPM m hm _ _).smul_right _
      · rw [linksZeroUConservedFamily_ge m hm ε a haL,
          linksZeroUConservedFamily_ge m hm ε b hbL]
        exact (commute_modeNumberOp _ _).add_right (commute_modeNumberOp _ _) |>.add_left
          ((commute_modeNumberOp _ _).add_right (commute_modeNumberOp _ _))
  have hind := isFunctionallyIndependent_linksZeroU hL m hm ε hε_ne0 hcomm
  have hK_nt : ∀ i : Fin (2 * L), IsNontrivialPoly (K i) := by
    intro i; dsimp [K]
    by_cases hi0 : i.1 = 0
    · rw [linksZeroUConservedFamily_zero m hm ε i hi0]
      exact (isBosonicHamiltonian_iff.mp hH).2
    · by_cases hiL : i.1 < L
      · rw [linksZeroUConservedFamily_lt m hm ε i hi0 hiL,
          isNontrivialPoly_smul_iff (Complex.ofReal_ne_zero.mpr (hε_ne0 ⟨i.1, hiL⟩))]
        exact isNontrivialPoly_jsSpinPlus_add_jsSpinMinus m hm ⟨i.1, hiL⟩
      · rw [linksZeroUConservedFamily_ge m hm ε i hiL]
        exact isNontrivialPoly_siteNumber m hm ⟨i.1 - L, by omega⟩
  have hcard : Fintype.card σ = 2 * L := card_modeIndex_sum_eq_two_mul hm
  have h0_card : 0 < Fintype.card σ := by omega
  let K' : Fin (Fintype.card σ) → WeylAlgebra ℂ σ := fun i ↦ K (i.cast hcard)
  have hK'0 : K' ⟨0, h0_card⟩ = linksHam m 0 ε := by simp [K', K, linksZeroUConservedFamily]
  have hcons' : ∀ i, IsConservedOperator (linksHam m 0 ε) (K' i) := by
    intro i; rw [isConservedOperator_iff]; refine ⟨hK_nt _, ?_⟩
    have h0 : K ⟨0, by omega⟩ = linksHam m 0 ε := by simp [K, linksZeroUConservedFamily]
    rw [← h0]; exact hcomm ⟨0, by omega⟩ _
  rw [isCompletelyIntegrable_def]
  exact ⟨hH, hdof, K', h0_card, hK'0, hcons', fun i j ↦ hcomm _ _,
    isFunctionallyIndependent_cast hcard hcomm hind⟩

/-- Squared-distinct case of **Corollary 2 (``)**: if $L \ge 1$, $m_j = 1$ for all
$j$, $\varepsilon_j \neq 0$ for all $j$, and $\varepsilon_j^2 \neq \varepsilon_k^2$ ($j \neq k$),
then `linksHam m U ε` is completely integrable (`IsCompletelyIntegrable`, Definition 5) for all
$U \in \mathbb{R}$ (generalized to arbitrary injective $\varepsilon$ in
`isCompletelyIntegrable_linksHam`). -/
theorem isCompletelyIntegrable_linksHam_of_sq_ne {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (U : ℝ) (ε : Fin L → ℝ) (hε_ne0 : ∀ j, ε j ≠ 0)
    (hε_sq : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) :
    IsCompletelyIntegrable (linksHam m U ε) := by
  classical
  rcases eq_or_ne U 0 with rfl | hU
  · exact isCompletelyIntegrable_linksHam_of_zero_U hL m hm ε hε_ne0
  · have hm_pos : ∀ j, 1 ≤ m j := fun j ↦ by rw [hm j]
    have ⟨hH, hdof⟩ := isBosonicHamiltonian_and_dof_linksHam hL m hm_pos U ε (Or.inl hU)
    let σ := ModeIndex m ⊕ ModeIndex m
    let K := linksConservedFamily m U ε
    have hcomm := commute_linksConservedFamily m hU ε hε_sq
    have hind := isFunctionallyIndependent_linksConservedFamily hL m hm hU ε hε_ne0 hε_sq
    have hcard : Fintype.card σ = 2 * L := card_modeIndex_sum_eq_two_mul hm
    have h0_card : 0 < Fintype.card σ := by omega
    let K' : Fin (Fintype.card σ) → WeylAlgebra ℂ σ := fun i ↦ K (i.cast hcard)
    have hK'0 : K' ⟨0, h0_card⟩ = linksHam m U ε := by
      simp [K', K, linksConservedFamily_def]
    have hcons' : ∀ i, IsConservedOperator (linksHam m U ε) (K' i) := fun i ↦
      isConservedOperator_linksConservedFamily hL m hm_pos hU ε hε_sq (i.cast hcard)
    rw [isCompletelyIntegrable_def]
    exact ⟨hH, hdof, K', h0_card, hK'0, hcons', fun i j ↦ hcomm _ _,
      isFunctionallyIndependent_cast hcard hcomm hind⟩

end CompleteIntegrability

end Papers.arxiv_2105_02437
