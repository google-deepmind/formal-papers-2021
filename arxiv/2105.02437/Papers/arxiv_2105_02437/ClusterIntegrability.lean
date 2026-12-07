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

public import Papers.arxiv_2105_02437.CompleteIntegrability
public import Papers.arxiv_2105_02437.ModeReduction

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Section 3 (continued): Cluster Reduction and Full Corollary 2 (``)

This module proves the full unnarrowed **Corollary 2 (``)** for `linksHam m U ε`
without the squared-distinctness hypothesis $\varepsilon_j^2 \neq \varepsilon_k^2$, strictly inside
`namespace Papers.arxiv_2105_02437`:

* `modeTotalNumber`, `singleModeCasimir`: per-mode total number operator
  $N_{(c,\nu)} = a_{(c,\nu)}^\dagger a_{(c,\nu)} + b_{(c,\nu)}^\dagger b_{(c,\nu)}$ and
  single-mode Casimir $\frac{1}{2} N_{(c,\nu)}^2 + N_{(c,\nu)}$, which commute with all
  Jordan–Schwinger `sl(2)` generators and with `linksHam`.
* `isCompletelyIntegrable_linksHam_grouped`: complete integrability for grouped clusters of size
  $m'_c \in \{1, 2\}$ with nonzero squared-distinct parameters via Gaudin operators, cluster
  Casimirs, and single-mode Casimirs on size-2 clusters.
* **Corollary 2 (``, `isCompletelyIntegrable_linksHam`)**: complete integrability of
  `linksHam m U ε` for all $L \ge 1$, $m_j = 1$, $U \in \mathbb{R}$, $\varepsilon_j \neq 0$, and
  pairwise distinct $\varepsilon$ (`Function.Injective ε`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2105_02437

section ClusterIntegrability

/-- Per-mode total particle number operator
$N_p = a_p^\dagger a_p + b_p^\dagger b_p$ for `p : ModeIndex m`. -/
noncomputable def modeTotalNumber {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  modeNumberOp (Sum.inl p) + modeNumberOp (Sum.inr p)

/-- Definitional equality for `modeTotalNumber`. -/
theorem modeTotalNumber_def {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    modeTotalNumber m p = modeNumberOp (Sum.inl p) + modeNumberOp (Sum.inr p) := by rfl

/-- Single-mode Casimir invariant $\frac{1}{2} N_p^2 + N_p$ for `p : ModeIndex m`. -/
noncomputable def singleModeCasimir {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  ((2 : ℂ)⁻¹) • modeTotalNumber m p ^ 2 + modeTotalNumber m p

/-- Definitional equality for `singleModeCasimir`. -/
theorem singleModeCasimir_def {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    singleModeCasimir m p = ((2 : ℂ)⁻¹) • modeTotalNumber m p ^ 2 + modeTotalNumber m p := by
  rfl

private lemma commute_modeTotalNumber_pair {L : ℕ} (m : Fin L → ℕ) (p q : ModeIndex m) :
    Commute (modeTotalNumber m p)
        (bosonCreate (Sum.inl q) * bosonAnnihilate (Sum.inr q)) ∧
      Commute (modeTotalNumber m p)
        (bosonCreate (Sum.inr q) * bosonAnnihilate (Sum.inl q)) := by
  let sA : ModeIndex m ⊕ ModeIndex m := Sum.inl p
  let sB : ModeIndex m ⊕ ModeIndex m := Sum.inr p
  by_cases hpq : p = q
  · subst hpq
    have hne : sA ≠ sB := by simp [sA, sB]
    have hpair : ∀ {x y : ModeIndex m ⊕ ModeIndex m}, x ≠ y →
        Commute (WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x +
            WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ y)
          (WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ y) := by
      intro x y hxy
      set X₁ := WeylAlgebra.X ℂ x; set D₁ := WeylAlgebra.D ℂ x
      set X₂ := WeylAlgebra.X ℂ y; set D₂ := WeylAlgebra.D ℂ y
      have hA1 : X₁ * D₁ * (X₁ * D₂) = X₁ * (X₁ * D₁ + 1) * D₂ := by
        calc X₁ * D₁ * (X₁ * D₂) = X₁ * (D₁ * X₁) * D₂ := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_X_self x]
      have hA2 : X₁ * D₂ * (X₁ * D₁) = X₁ * X₁ * D₁ * D₂ := by
        calc X₁ * D₂ * (X₁ * D₁) = X₁ * (D₂ * X₁) * D₁ := by noncomm_ring
          _ = X₁ * (X₁ * D₂) * D₁ := by rw [WeylAlgebra.D_mul_X_of_ne hxy.symm]
          _ = X₁ * X₁ * (D₂ * D₁) := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_D y x]; noncomm_ring
      have hB1 : X₂ * D₂ * (X₁ * D₂) = X₁ * X₂ * D₂ * D₂ := by
        calc X₂ * D₂ * (X₁ * D₂) = X₂ * (D₂ * X₁) * D₂ := by noncomm_ring
          _ = (X₂ * X₁) * D₂ * D₂ := by rw [WeylAlgebra.D_mul_X_of_ne hxy.symm]; noncomm_ring
          _ = _ := by rw [WeylAlgebra.X_mul_X y x]
      have hB2 : X₁ * D₂ * (X₂ * D₂) = X₁ * (X₂ * D₂ + 1) * D₂ := by
        calc X₁ * D₂ * (X₂ * D₂) = X₁ * (D₂ * X₂) * D₂ := by noncomm_ring
          _ = _ := by rw [WeylAlgebra.D_mul_X_self y]
      change (X₁ * D₁ + X₂ * D₂) * (X₁ * D₂) = (X₁ * D₂) * (X₁ * D₁ + X₂ * D₂)
      rw [add_mul, mul_add, hA1, hA2, hB1, hB2]; noncomm_ring
    simp only [modeTotalNumber_def, modeNumberOp_def, bosonCreate_def, bosonAnnihilate_def]
    exact ⟨hpair hne, by rw [add_comm]; exact hpair hne.symm⟩
  · have hcomm_pair : ∀ (x y c d : ModeIndex m ⊕ ModeIndex m),
        (x = sA ∨ x = sB) → (y = sA ∨ y = sB) →
        (c = Sum.inl q ∨ c = Sum.inr q) → (d = Sum.inl q ∨ d = Sum.inr q) →
        Commute (bosonCreate x * bosonAnnihilate y) (bosonCreate c * bosonAnnihilate d) := by
      intro x y c d hx hy hc hd
      have hne : ∀ a b, (a = sA ∨ a = sB) → (b = Sum.inl q ∨ b = Sum.inr q) → a ≠ b := by
        rintro a b (rfl | rfl) (rfl | rfl) hab <;> simp_all [sA, sB]
      exact ((commute_bosonCreate x c).mul_right
        (commute_bosonAnnihilate_bosonCreate_of_ne (hne x d hx hd).symm).symm).mul_left
        ((commute_bosonAnnihilate_bosonCreate_of_ne (hne y c hy hc)).mul_right
          (commute_bosonAnnihilate y d))
    simp only [modeTotalNumber_def, modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
    exact ⟨(hcomm_pair sA sA _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)).add_left
        (hcomm_pair sB sB _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)),
      (hcomm_pair sA sA _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)).add_left
        (hcomm_pair sB sB _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))⟩

private lemma commute_modeTotalNumber_jsSpin {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m)
    (k : Fin L) :
    Commute (modeTotalNumber m p) (jsSpinZ m k) ∧
      Commute (modeTotalNumber m p) (jsSpinPlus m k) ∧
      Commute (modeTotalNumber m p) (jsSpinMinus m k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [modeTotalNumber_def, jsSpinZ_def]
    refine (Commute.sum_right _ _ _ fun μ _ ↦ ?_).smul_right _
    exact ((commute_modeNumberOp _ _).sub_right (commute_modeNumberOp _ _)).add_left
      ((commute_modeNumberOp _ _).sub_right (commute_modeNumberOp _ _))
  · rw [jsSpinPlus_def]
    exact Commute.sum_right _ _ _ fun μ _ ↦ (commute_modeTotalNumber_pair m p ⟨k, μ⟩).1
  · rw [jsSpinMinus_def]
    exact Commute.sum_right _ _ _ fun μ _ ↦ (commute_modeTotalNumber_pair m p ⟨k, μ⟩).2

private lemma commute_singleModeCasimir_jsSpin {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m)
    (k : Fin L) :
    Commute (singleModeCasimir m p) (jsSpinZ m k) ∧
      Commute (singleModeCasimir m p) (jsSpinPlus m k) ∧
      Commute (singleModeCasimir m p) (jsSpinMinus m k) := by
  obtain ⟨hz, hp, hm⟩ := commute_modeTotalNumber_jsSpin m p k
  rw [singleModeCasimir_def]
  exact ⟨((hz.pow_left 2).smul_left _).add_left hz,
    ((hp.pow_left 2).smul_left _).add_left hp,
    ((hm.pow_left 2).smul_left _).add_left hm⟩

private lemma commute_singleModeCasimir_linksHam {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ)
    (p : ModeIndex m) :
    Commute (singleModeCasimir m p) (linksHam m U ε) := by
  have hdiff : speciesANumberOp m - speciesBNumberOp m = (2 : ℂ) • ∑ k : Fin L, jsSpinZ m k := by
    simp only [jsSpinZ_def, ← Finset.smul_sum, Finset.sum_sub_distrib, speciesANumberOp_def,
      speciesBNumberOp_def, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  have hhop : ∀ k : Fin L,
      (∑ μ : Fin (m k),
        (bosonCreate (Sum.inl ⟨k, μ⟩) * bosonAnnihilate (Sum.inr ⟨k, μ⟩) +
          bosonCreate (Sum.inr ⟨k, μ⟩) * bosonAnnihilate (Sum.inl ⟨k, μ⟩))) =
        jsSpinPlus m k + jsSpinMinus m k := fun k ↦ by
    rw [jsSpinPlus_def, jsSpinMinus_def, Finset.sum_add_distrib]
  rw [linksHam_def, hdiff]
  refine ((((Commute.sum_right _ _ _ fun k _ ↦
    (commute_singleModeCasimir_jsSpin m p k).1).smul_right (2 : ℂ)).pow_right 2).smul_right
      _).add_right (Commute.sum_right _ _ _ fun k _ ↦ ?_)
  rw [hhop k]
  exact ((commute_singleModeCasimir_jsSpin m p k).2.1.add_right
    (commute_singleModeCasimir_jsSpin m p k).2.2).smul_right _

private lemma commute_singleModeCasimir_gaudinOp {L : ℕ} (m : Fin L → ℕ) (β : ℂ) (εC : Fin L → ℂ)
    (p : ModeIndex m) (c : Fin L) :
    Commute (singleModeCasimir m p)
      (jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC c)) := by
  rw [GaudinModel.gaudinOp_def]
  simp only [map_add, map_mul, map_ofNat, map_pow, map_smul, map_sum,
    jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus,
    mul_zero, zero_smul, add_zero]
  have hZ := (commute_singleModeCasimir_jsSpin m p c).1
  have hP := (commute_singleModeCasimir_jsSpin m p c).2.1
  have hM := (commute_singleModeCasimir_jsSpin m p c).2.2
  have h2Z : Commute (singleModeCasimir m p) (2 * jsSpinZ m c ^ 2) := by
    rw [two_mul]; exact (hZ.pow_right 2).add_right (hZ.pow_right 2)
  refine (h2Z.add_right ((hP.add_right hM).smul_right _)).add_right
    (Commute.sum_right _ _ _ fun d _ ↦ ?_)
  rw [GaudinModel.gaudinTheta_def, map_add, map_smul, map_smul, map_add, map_mul, map_mul, map_mul,
    jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus,
    jordanSchwingerHom_sl2Minus, jordanSchwingerHom_sl2Minus, jordanSchwingerHom_sl2Plus]
  exact ((hZ.mul_right (commute_singleModeCasimir_jsSpin m p d).1).smul_right _).add_right
    (((hP.mul_right (commute_singleModeCasimir_jsSpin m p d).2.2).add_right
      (hM.mul_right (commute_singleModeCasimir_jsSpin m p d).2.1)).smul_right _)

private lemma commute_singleModeCasimir_casimir {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m)
    (c : Fin L) :
    Commute (singleModeCasimir m p) (jordanSchwingerHom m (GaudinModel.casimir c)) := by
  rw [GaudinModel.casimir_def, map_add, map_add, map_mul, map_ofNat, map_pow, map_mul, map_mul,
    jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus]
  have hZ := (commute_singleModeCasimir_jsSpin m p c).1
  have hP := (commute_singleModeCasimir_jsSpin m p c).2.1
  have hM := (commute_singleModeCasimir_jsSpin m p c).2.2
  have h2Z : Commute (singleModeCasimir m p) (2 * jsSpinZ m c ^ 2) := by
    rw [two_mul]; exact (hZ.pow_right 2).add_right (hZ.pow_right 2)
  exact (h2Z.add_right (hP.mul_right hM)).add_right (hM.mul_right hP)

private lemma commute_singleModeCasimir {L : ℕ} (m : Fin L → ℕ) (p q : ModeIndex m) :
    Commute (singleModeCasimir m p) (singleModeCasimir m q) := by
  have hN : Commute (modeTotalNumber m p) (modeTotalNumber m q) := by
    rw [modeTotalNumber_def, modeTotalNumber_def]
    exact ((commute_modeNumberOp _ _).add_right (commute_modeNumberOp _ _)).add_left
      ((commute_modeNumberOp _ _).add_right (commute_modeNumberOp _ _))
  rw [singleModeCasimir_def, singleModeCasimir_def]
  exact (((hN.pow_left 2).smul_left _).add_left hN).pow_right 2 |>.smul_right _ |>.add_right
    (((hN.pow_left 2).smul_left _).add_left hN)

/-! ### PBW degree-4 homogeneous slices and Jacobian criterion for size-`≤ 2` clusters -/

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

private abbrev ClusterVar {L : ℕ} (m : Fin L → ℕ) :=
  (ModeIndex m ⊕ ModeIndex m) ⊕ (ModeIndex m ⊕ ModeIndex m)

private def xMode {L : ℕ} {m : Fin L → ℕ} (p : ModeIndex m) : ClusterVar m :=
  Sum.inl (Sum.inl p)

private def yMode {L : ℕ} {m : Fin L → ℕ} (p : ModeIndex m) : ClusterVar m :=
  Sum.inl (Sum.inr p)

private def uMode {L : ℕ} {m : Fin L → ℕ} (p : ModeIndex m) : ClusterVar m :=
  Sum.inr (Sum.inl p)

private def vMode {L : ℕ} {m : Fin L → ℕ} (p : ModeIndex m) : ClusterVar m :=
  Sum.inr (Sum.inr p)

private noncomputable def symZMode {L : ℕ} {m : Fin L → ℕ} (p : ModeIndex m) :
    MvPolynomial (ClusterVar m) ℂ :=
  ((2 : ℂ)⁻¹) • (MvPolynomial.X (xMode p) * MvPolynomial.X (uMode p) -
    MvPolynomial.X (yMode p) * MvPolynomial.X (vMode p))

private noncomputable def symPMode {L : ℕ} {m : Fin L → ℕ} (p : ModeIndex m) :
    MvPolynomial (ClusterVar m) ℂ :=
  MvPolynomial.X (xMode p) * MvPolynomial.X (vMode p)

private noncomputable def symMMode {L : ℕ} {m : Fin L → ℕ} (p : ModeIndex m) :
    MvPolynomial (ClusterVar m) ℂ :=
  MvPolynomial.X (yMode p) * MvPolynomial.X (uMode p)

private noncomputable def symNMode {L : ℕ} {m : Fin L → ℕ} (p : ModeIndex m) :
    MvPolynomial (ClusterVar m) ℂ :=
  MvPolynomial.X (xMode p) * MvPolynomial.X (uMode p) +
    MvPolynomial.X (yMode p) * MvPolynomial.X (vMode p)

private noncomputable def symZClus {L : ℕ} (m : Fin L → ℕ) (c : Fin L) :
    MvPolynomial (ClusterVar m) ℂ :=
  ∑ μ : Fin (m c), symZMode ⟨c, μ⟩

private noncomputable def symPClus {L : ℕ} (m : Fin L → ℕ) (c : Fin L) :
    MvPolynomial (ClusterVar m) ℂ :=
  ∑ μ : Fin (m c), symPMode ⟨c, μ⟩

private noncomputable def symMClus {L : ℕ} (m : Fin L → ℕ) (c : Fin L) :
    MvPolynomial (ClusterVar m) ℂ :=
  ∑ μ : Fin (m c), symMMode ⟨c, μ⟩

private lemma modeTotalNumber_mem_pbwDegreeLE_two {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    modeTotalNumber m p ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 :=
  Submodule.add_mem _ (modeNumberOp_mem_pbwDegreeLE_two _) (modeNumberOp_mem_pbwDegreeLE_two _)

private lemma slice_two_modeTotalNumber {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2 (modeTotalNumber m p)) =
      symNMode p := by
  rw [modeTotalNumber_def, map_add, map_add, slice_two_modeNumberOp, slice_two_modeNumberOp]
  rfl

private lemma singleModeCasimir_mem_pbwDegreeLE_four {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    singleModeCasimir m p ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 4 := by
  rw [singleModeCasimir_def, sq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (WeylAlgebra.mul_mem_pbwDegreeLE
      (modeTotalNumber_mem_pbwDegreeLE_two m p) (modeTotalNumber_mem_pbwDegreeLE_two m p)))
    (WeylAlgebra.pbwDegreeLE_mono (by omega : 2 ≤ 4)
      (modeTotalNumber_mem_pbwDegreeLE_two m p))

private lemma slice_four_singleModeCasimir {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 4
          (singleModeCasimir m p)) =
      ((2 : ℂ)⁻¹) • symNMode p ^ 2 := by
  have hN := modeTotalNumber_mem_pbwDegreeLE_two m p
  rw [singleModeCasimir_def, map_add, map_add,
    WeylAlgebra.homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (by omega : 2 < 4) hN,
    map_zero, add_zero, map_smul, map_smul, sq, WeylAlgebra.homogeneousSlice_mul hN hN,
    map_mul, slice_two_modeTotalNumber, ← sq]

private lemma isNontrivialPoly_singleModeCasimir {L : ℕ} (m : Fin L → ℕ) (p : ModeIndex m) :
    IsNontrivialPoly (singleModeCasimir m p) := by
  rw [isNontrivialPoly_iff]
  intro c hc
  have h0 : WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
      (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 4
        (singleModeCasimir m p)) = 0 := by
    rw [← hc, WeylAlgebra.homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (by omega : 0 < 4)
      (WeylAlgebra.algebraMap_mem_pbwDegreeLE_zero ℂ _ c), map_zero]
  rw [slice_four_singleModeCasimir] at h0
  have hev := congrArg (MvPolynomial.eval (fun _ : ClusterVar m ↦ (1 : ℂ))) h0
  simp only [symNMode, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow,
    map_add, MvPolynomial.eval_X, map_zero] at hev
  norm_num at hev

private lemma jsSpin_clus_mem_pbwDegreeLE_two {L : ℕ} (m : Fin L → ℕ) (c : Fin L) :
    jsSpinZ m c ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 ∧
    jsSpinPlus m c ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 ∧
    jsSpinMinus m c ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [jsSpinZ_def]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun μ _ ↦
      Submodule.sub_mem _ (modeNumberOp_mem_pbwDegreeLE_two _)
        (modeNumberOp_mem_pbwDegreeLE_two _))
  · rw [jsSpinPlus_def]
    exact Submodule.sum_mem _ fun μ _ ↦ create_mul_ann_mem_pbwDegreeLE_two _ _
  · rw [jsSpinMinus_def]
    exact Submodule.sum_mem _ fun μ _ ↦ create_mul_ann_mem_pbwDegreeLE_two _ _

private lemma slice_two_jsSpin_clus {L : ℕ} (m : Fin L → ℕ) (c : Fin L) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2 (jsSpinZ m c)) =
      symZClus m c ∧
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2 (jsSpinPlus m c)) =
      symPClus m c ∧
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2 (jsSpinMinus m c)) =
      symMClus m c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [jsSpinZ_def, map_smul, map_smul, map_sum, map_sum, symZClus, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_sub, map_sub, slice_two_modeNumberOp, slice_two_modeNumberOp]; rfl
  · rw [jsSpinPlus_def, map_sum, map_sum, symPClus]
    exact Finset.sum_congr rfl fun μ _ ↦ slice_two_create_mul_ann _ _
  · rw [jsSpinMinus_def, map_sum, map_sum, symMClus]
    exact Finset.sum_congr rfl fun μ _ ↦ slice_two_create_mul_ann _ _

private lemma linksHam_terms_mem_pbwDegreeLE_two {L : ℕ} (m : Fin L → ℕ) (ε : Fin L → ℝ) :
    speciesANumberOp m - speciesBNumberOp m ∈
        WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 ∧
      (∑ j : Fin L, (ε j : ℂ) • ∑ μ : Fin (m j),
        (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
          bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))) ∈
        WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 2 := by
  refine ⟨?_, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun μ _ ↦
    Submodule.add_mem _ (create_mul_ann_mem_pbwDegreeLE_two _ _)
      (create_mul_ann_mem_pbwDegreeLE_two _ _))⟩
  rw [speciesANumberOp_def, speciesBNumberOp_def]
  exact Submodule.sub_mem _
    (Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun μ _ ↦ modeNumberOp_mem_pbwDegreeLE_two _)
    (Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun μ _ ↦ modeNumberOp_mem_pbwDegreeLE_two _)

private lemma linksHam_mem_pbwDegreeLE_four {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) :
    linksHam m U ε ∈ WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 4 := by
  obtain ⟨hdiff, hhop⟩ := linksHam_terms_mem_pbwDegreeLE_two m ε
  rw [linksHam_def, sq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (WeylAlgebra.mul_mem_pbwDegreeLE hdiff hdiff))
    (WeylAlgebra.pbwDegreeLE_mono (by omega : 2 ≤ 4) hhop)

private lemma slice_four_linksHam {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 4 (linksHam m U ε)) =
      (4 * (U : ℂ)) • (∑ c : Fin L, symZClus m c) ^ 2 := by
  obtain ⟨hdiff, hhop⟩ := linksHam_terms_mem_pbwDegreeLE_two m ε
  have hslice_diff : WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
      (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 2
        (speciesANumberOp m - speciesBNumberOp m)) = (2 : ℂ) • ∑ c : Fin L, symZClus m c := by
    have hdiffZ : speciesANumberOp m - speciesBNumberOp m = (2 : ℂ) • ∑ c : Fin L, jsSpinZ m c := by
      simp only [jsSpinZ_def, ← Finset.smul_sum, Finset.sum_sub_distrib, speciesANumberOp_def,
        speciesBNumberOp_def, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
    rw [hdiffZ, map_smul, map_smul, map_sum, map_sum]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ (slice_two_jsSpin_clus m c).1
  rw [linksHam_def, map_add, map_add,
    WeylAlgebra.homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (by omega : 2 < 4) hhop,
    map_zero, add_zero, map_smul, map_smul, sq, WeylAlgebra.homogeneousSlice_mul hdiff hdiff,
    map_mul, hslice_diff, ← sq, smul_pow, smul_smul]
  congr 1; ring

private lemma gaudinOp_clus_mem_pbwDegreeLE_four {L : ℕ} (m : Fin L → ℕ) (β : ℂ) (εC : Fin L → ℂ)
    (c : Fin L) :
    jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC c) ∈
      WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 4 := by
  have hz := (jsSpin_clus_mem_pbwDegreeLE_two m c).1
  have hp := (jsSpin_clus_mem_pbwDegreeLE_two m c).2.1
  have hm := (jsSpin_clus_mem_pbwDegreeLE_two m c).2.2
  rw [GaudinModel.gaudinOp_def]
  simp only [map_add, map_mul, map_ofNat, map_pow, map_smul, map_sum,
    jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus,
    mul_zero, zero_smul, add_zero]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.sum_mem _ fun d _ ↦ ?_)
  · rw [two_mul, sq]
    exact Submodule.add_mem _ (WeylAlgebra.mul_mem_pbwDegreeLE hz hz)
      (WeylAlgebra.mul_mem_pbwDegreeLE hz hz)
  · exact WeylAlgebra.pbwDegreeLE_mono (by omega : 2 ≤ 4)
      (Submodule.smul_mem _ _ (Submodule.add_mem _ hp hm))
  · have hzd := (jsSpin_clus_mem_pbwDegreeLE_two m d).1
    have hpd := (jsSpin_clus_mem_pbwDegreeLE_two m d).2.1
    have hmd := (jsSpin_clus_mem_pbwDegreeLE_two m d).2.2
    rw [GaudinModel.gaudinTheta_def, map_add, map_smul, map_smul, map_add, map_mul, map_mul,
      map_mul, jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus,
      jordanSchwingerHom_sl2Minus, jordanSchwingerHom_sl2Minus, jordanSchwingerHom_sl2Plus]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (WeylAlgebra.mul_mem_pbwDegreeLE hz hzd))
      (Submodule.smul_mem _ _ (Submodule.add_mem _
        (WeylAlgebra.mul_mem_pbwDegreeLE hp hmd) (WeylAlgebra.mul_mem_pbwDegreeLE hm hpd)))

private lemma slice_four_gaudinOp_clus {L : ℕ} (m : Fin L → ℕ) (β : ℂ) (εC : Fin L → ℂ)
    (c : Fin L) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 4
          (jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC c))) =
      (2 : ℂ) • symZClus m c ^ 2 +
        ∑ d ∈ Finset.univ.erase c,
          ((4 * εC c ^ 2 / (εC c ^ 2 - εC d ^ 2)) • (symZClus m c * symZClus m d) +
           (2 * εC c * εC d / (εC c ^ 2 - εC d ^ 2)) •
             (symPClus m c * symMClus m d + symMClus m c * symPClus m d)) := by
  have hz := (jsSpin_clus_mem_pbwDegreeLE_two m c).1
  have hp := (jsSpin_clus_mem_pbwDegreeLE_two m c).2.1
  have hm := (jsSpin_clus_mem_pbwDegreeLE_two m c).2.2
  rw [GaudinModel.gaudinOp_def]
  simp only [map_add, map_mul, map_ofNat, map_pow, map_smul, map_sum,
    jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus,
    mul_zero, zero_smul, add_zero]
  rw [WeylAlgebra.homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (by omega : 2 < 4) hp,
    WeylAlgebra.homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (by omega : 2 < 4) hm,
    map_zero, add_zero, smul_zero, add_zero]
  congr 1
  · rw [two_mul, map_add, map_add, sq, WeylAlgebra.homogeneousSlice_mul hz hz, map_mul,
      (slice_two_jsSpin_clus m c).1, ← sq, two_smul]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hzd := (jsSpin_clus_mem_pbwDegreeLE_two m d).1
    have hpd := (jsSpin_clus_mem_pbwDegreeLE_two m d).2.1
    have hmd := (jsSpin_clus_mem_pbwDegreeLE_two m d).2.2
    have hth : jordanSchwingerHom m (GaudinModel.gaudinTheta εC c d) =
        (4 * εC c ^ 2 / (εC c ^ 2 - εC d ^ 2)) • (jsSpinZ m c * jsSpinZ m d) +
        (2 * εC c * εC d / (εC c ^ 2 - εC d ^ 2)) •
          (jsSpinPlus m c * jsSpinMinus m d + jsSpinMinus m c * jsSpinPlus m d) := by
      rw [GaudinModel.gaudinTheta_def, map_add, map_smul, map_smul, map_add, map_mul, map_mul,
        map_mul, jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus,
        jordanSchwingerHom_sl2Minus, jordanSchwingerHom_sl2Minus, jordanSchwingerHom_sl2Plus]
    rw [hth]
    simp only [map_add, map_smul]
    rw [WeylAlgebra.homogeneousSlice_mul hz hzd, WeylAlgebra.homogeneousSlice_mul hp hmd,
      WeylAlgebra.homogeneousSlice_mul hm hpd]
    simp only [map_mul, (slice_two_jsSpin_clus m c).1, (slice_two_jsSpin_clus m d).1,
      (slice_two_jsSpin_clus m c).2.1, (slice_two_jsSpin_clus m d).2.2,
      (slice_two_jsSpin_clus m c).2.2, (slice_two_jsSpin_clus m d).2.1]

private lemma casimir_clus_mem_pbwDegreeLE_four {L : ℕ} (m : Fin L → ℕ) (c : Fin L) :
    jordanSchwingerHom m (GaudinModel.casimir c) ∈
      WeylAlgebra.pbwDegreeLE ℂ (ModeIndex m ⊕ ModeIndex m) 4 := by
  have hz := (jsSpin_clus_mem_pbwDegreeLE_two m c).1
  have hp := (jsSpin_clus_mem_pbwDegreeLE_two m c).2.1
  have hm := (jsSpin_clus_mem_pbwDegreeLE_two m c).2.2
  rw [GaudinModel.casimir_def, map_add, map_add, map_mul, map_ofNat, map_pow, map_mul, map_mul,
    jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [two_mul, sq]
    exact Submodule.add_mem _ (WeylAlgebra.mul_mem_pbwDegreeLE hz hz)
      (WeylAlgebra.mul_mem_pbwDegreeLE hz hz)
  · exact WeylAlgebra.mul_mem_pbwDegreeLE hp hm
  · exact WeylAlgebra.mul_mem_pbwDegreeLE hm hp

private lemma slice_four_casimir_clus {L : ℕ} (m : Fin L → ℕ) (c : Fin L) :
    WeylAlgebra.sliceMvPolyEquiv ℂ (ModeIndex m ⊕ ModeIndex m)
        (WeylAlgebra.homogeneousSlice ℂ (ModeIndex m ⊕ ModeIndex m) 4
          (jordanSchwingerHom m (GaudinModel.casimir c))) =
      (2 : ℂ) • symZClus m c ^ 2 + (2 : ℂ) • (symPClus m c * symMClus m c) := by
  have hz := (jsSpin_clus_mem_pbwDegreeLE_two m c).1
  have hp := (jsSpin_clus_mem_pbwDegreeLE_two m c).2.1
  have hm := (jsSpin_clus_mem_pbwDegreeLE_two m c).2.2
  have hcas : jordanSchwingerHom m (GaudinModel.casimir c) =
      jsSpinZ m c * jsSpinZ m c + jsSpinZ m c * jsSpinZ m c +
        jsSpinPlus m c * jsSpinMinus m c + jsSpinMinus m c * jsSpinPlus m c := by
    rw [GaudinModel.casimir_def, map_add, map_add, map_mul, map_ofNat, map_pow,
      map_mul, map_mul, jordanSchwingerHom_sl2Z, jordanSchwingerHom_sl2Plus,
      jordanSchwingerHom_sl2Minus, two_mul, sq]
  rw [hcas]
  simp only [map_add]
  rw [WeylAlgebra.homogeneousSlice_mul hz hz, map_mul, (slice_two_jsSpin_clus m c).1, ← sq,
    WeylAlgebra.homogeneousSlice_mul hp hm, map_mul, (slice_two_jsSpin_clus m c).2.1,
    (slice_two_jsSpin_clus m c).2.2, WeylAlgebra.homogeneousSlice_mul hm hp, map_mul,
    (slice_two_jsSpin_clus m c).2.2, (slice_two_jsSpin_clus m c).2.1]
  rw [two_smul, two_smul, add_assoc]
  congr 2; exact mul_comm _ _

private noncomputable def clusterEvalPt {L : ℕ} (m : Fin L → ℕ) : ClusterVar m → ℂ
  | Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr ⟨c, ν⟩) => if m c = 2 ∧ ν.1 = 0 then 0 else 1
  | Sum.inr (Sum.inl ⟨c, ν⟩) =>
      if m c = 2 then
        if ν.1 = 0 then (if c.1 = 0 then 1 else -1)
        else (if c.1 = 0 then 1 else 2)
      else (if c.1 = 0 then 2 else 1)
  | Sum.inr (Sum.inr ⟨c, ν⟩) =>
      if m c = 2 ∧ ν.1 = 0 then (if c.1 = 0 then -1 else 1) else 1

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
    intro w₁ w₂ h; dsimp only at h; rw [← sub_eq_zero]
    exact hker (w₁ - w₂) (by rw [Matrix.sub_vecMul, h, sub_self])
  exact ((Matrix.isUnit_iff_isUnit_det J).mp
    (Matrix.vecMul_injective_iff_isUnit.mp hinj)).ne_zero

private lemma eval_symMode_clusterEvalPt {L : ℕ} (m : Fin L → ℕ) (c : Fin L) (ν : Fin (m c)) :
    let a := clusterEvalPt m
    MvPolynomial.eval a (symZMode ⟨c, ν⟩) =
      (if m c = 2 then
        if ν.1 = 0 then (if c.1 = 0 then (2 : ℂ)⁻¹ else -((2 : ℂ)⁻¹))
        else (if c.1 = 0 then 0 else (2 : ℂ)⁻¹)
      else (if c.1 = 0 then (2 : ℂ)⁻¹ else 0)) ∧
    MvPolynomial.eval a (symPMode ⟨c, ν⟩) =
      (if m c = 2 ∧ ν.1 = 0 then (if c.1 = 0 then -1 else 1) else 1) ∧
    MvPolynomial.eval a (symMMode ⟨c, ν⟩) =
      (if m c = 2 then
        if ν.1 = 0 then 0 else (if c.1 = 0 then 1 else 2)
      else (if c.1 = 0 then 2 else 1)) ∧
    MvPolynomial.eval a (symNMode ⟨c, ν⟩) =
      (if m c = 2 then
        if ν.1 = 0 then (if c.1 = 0 then 1 else -1)
        else (if c.1 = 0 then 2 else 3)
      else (if c.1 = 0 then 3 else 2)) := by
  intro a
  have hx : a (xMode ⟨c, ν⟩) = 1 := rfl
  have hy : a (yMode ⟨c, ν⟩) = if m c = 2 ∧ ν.1 = 0 then 0 else 1 := rfl
  have hu : a (uMode ⟨c, ν⟩) = if m c = 2 then
      if ν.1 = 0 then (if c.1 = 0 then 1 else -1) else (if c.1 = 0 then 1 else 2)
    else (if c.1 = 0 then 2 else 1) := rfl
  have hv : a (vMode ⟨c, ν⟩) = if m c = 2 ∧ ν.1 = 0 then (if c.1 = 0 then -1 else 1) else 1 :=
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [symZMode, eval_smul_complex, map_sub, map_mul, MvPolynomial.eval_X, hx, hy, hu, hv]
    by_cases hm2 : m c = 2 <;> by_cases hν : ν.1 = 0 <;> by_cases hc0 : c.1 = 0 <;>
      simp [hm2, hν, hc0] <;> norm_num
  · simp only [symPMode, map_mul, MvPolynomial.eval_X, hx, hv, one_mul]
  · simp only [symMMode, map_mul, MvPolynomial.eval_X, hy, hu]
    by_cases hm2 : m c = 2 <;> by_cases hν : ν.1 = 0 <;> by_cases hc0 : c.1 = 0 <;>
      simp [hm2, hν, hc0]
  · simp only [symNMode, map_add, map_mul, MvPolynomial.eval_X, hx, hy, hu, hv]
    by_cases hm2 : m c = 2 <;> by_cases hν : ν.1 = 0 <;> by_cases hc0 : c.1 = 0 <;>
      simp [hm2, hν, hc0] <;> norm_num

private lemma eval_symClus_clusterEvalPt {L : ℕ} (m : Fin L → ℕ)
    (hm2 : ∀ c, m c = 1 ∨ m c = 2) (c : Fin L) :
    let a := clusterEvalPt m
    MvPolynomial.eval a (symZClus m c) = (if c.1 = 0 then (2 : ℂ)⁻¹ else 0) ∧
    MvPolynomial.eval a (symPClus m c) =
      (if m c = 2 then (if c.1 = 0 then 0 else 2) else 1) ∧
    MvPolynomial.eval a (symMClus m c) =
      (if m c = 2 then (if c.1 = 0 then 1 else 2) else (if c.1 = 0 then 2 else 1)) := by
  intro a
  rcases hm2 c with hmc | hmc
  · have hsum : ∀ f : Fin (m c) → ℂ, (∑ ν : Fin (m c), f ν) = f ⟨0, by omega⟩ := fun f ↦
      Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _) fun ν _ hν ↦
        absurd (Fin.ext (by omega)) hν
    simp only [symZClus, symPClus, symMClus, map_sum, hsum]
    exact ⟨by simpa [hmc] using (eval_symMode_clusterEvalPt m c ⟨0, by omega⟩).1,
      by simpa [hmc] using (eval_symMode_clusterEvalPt m c ⟨0, by omega⟩).2.1,
      by simpa [hmc] using (eval_symMode_clusterEvalPt m c ⟨0, by omega⟩).2.2.1⟩
  · have hsum : ∀ f : Fin (m c) → ℂ,
        (∑ ν : Fin (m c), f ν) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := fun f ↦ by
      have huniv : (Finset.univ : Finset (Fin (m c))) =
          insert ⟨0, by omega⟩ {⟨1, by omega⟩} := by
        ext ν; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff]
        omega
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [symZClus, symPClus, symMClus, map_sum, hsum]
    have h0 := eval_symMode_clusterEvalPt m c ⟨0, by omega⟩
    have h1 := eval_symMode_clusterEvalPt m c ⟨1, by omega⟩
    dsimp only at h0 h1
    refine ⟨?_, ?_, ?_⟩
    · rw [h0.1, h1.1]; by_cases hc0 : c.1 = 0 <;> simp [hmc, hc0]
    · rw [h0.2.1, h1.2.1]; by_cases hc0 : c.1 = 0 <;> simp [hmc, hc0]; norm_num
    · rw [h0.2.2.1, h1.2.2.1]; by_cases hc0 : c.1 = 0 <;> simp [hmc, hc0]

private lemma eval_symClus_P_sub_M {L : ℕ} (m : Fin L → ℕ) (hm2 : ∀ c, m c = 1 ∨ m c = 2)
    (c : Fin L) :
    MvPolynomial.eval (clusterEvalPt m) (symPClus m c) -
      MvPolynomial.eval (clusterEvalPt m) (symMClus m c) =
      if c.1 = 0 then -1 else 0 := by
  have hev := eval_symClus_clusterEvalPt m hm2 c
  rw [hev.2.1, hev.2.2]
  rcases hm2 c with h | h <;> by_cases hc0 : c.1 = 0 <;> simp [h, hc0]; norm_num

private lemma pderiv_u_v_symMode {L : ℕ} (m : Fin L → ℕ) (p q : ModeIndex m)
    (hxy : clusterEvalPt m (yMode q) = 1) :
    let a := clusterEvalPt m
    MvPolynomial.eval a (MvPolynomial.pderiv (uMode p) (symZMode q)) =
      (if q = p then (2 : ℂ)⁻¹ else 0) ∧
    MvPolynomial.eval a (MvPolynomial.pderiv (vMode p) (symZMode q)) =
      (if q = p then -((2 : ℂ)⁻¹) else 0) ∧
    MvPolynomial.eval a (MvPolynomial.pderiv (uMode p) (symPMode q)) = 0 ∧
    MvPolynomial.eval a (MvPolynomial.pderiv (vMode p) (symPMode q)) =
      (if q = p then 1 else 0) ∧
    MvPolynomial.eval a (MvPolynomial.pderiv (uMode p) (symMMode q)) =
      (if q = p then 1 else 0) ∧
    MvPolynomial.eval a (MvPolynomial.pderiv (vMode p) (symMMode q)) = 0 ∧
    MvPolynomial.eval a (MvPolynomial.pderiv (uMode p) (symNMode q)) =
      (if q = p then 1 else 0) ∧
    MvPolynomial.eval a (MvPolynomial.pderiv (vMode p) (symNMode q)) =
      (if q = p then 1 else 0) := by
  intro a
  have hax : a (xMode q) = 1 := rfl
  have hay : a (yMode q) = 1 := hxy
  have hxu : xMode q ≠ uMode p := by simp [xMode, uMode]
  have hxv : xMode q ≠ vMode p := by simp [xMode, vMode]
  have hyu : yMode q ≠ uMode p := by simp [yMode, uMode]
  have hyv : yMode q ≠ vMode p := by simp [yMode, vMode]
  have huv : uMode q ≠ vMode p := by simp [uMode, vMode]
  have hvu : vMode q ≠ uMode p := by simp [vMode, uMode]
  have huq : uMode q = uMode p ↔ q = p :=
    ⟨fun h ↦ by simpa [uMode] using h, fun h ↦ by subst h; rfl⟩
  have hvq : vMode q = vMode p ↔ q = p :=
    ⟨fun h ↦ by simpa [vMode] using h, fun h ↦ by subst h; rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [symZMode, Derivation.map_smul, eval_smul_complex, map_sub, map_sub,
      eval_pderiv_X_mul_X _ _ _ _ hxu, eval_pderiv_X_mul_X _ _ _ _ hyu,
      ite_eq_right hvu, hax]; simp only [huq]; split_ifs <;> ring
  · rw [symZMode, Derivation.map_smul, eval_smul_complex, map_sub, map_sub,
      eval_pderiv_X_mul_X _ _ _ _ hxv, eval_pderiv_X_mul_X _ _ _ _ hyv,
      ite_eq_right huv, hay]; simp only [hvq]; split_ifs <;> ring
  · rw [symPMode, eval_pderiv_X_mul_X _ _ _ _ hxu, ite_eq_right hvu]
  · rw [symPMode, eval_pderiv_X_mul_X _ _ _ _ hxv, hax]; simp only [hvq]
  · rw [symMMode, eval_pderiv_X_mul_X _ _ _ _ hyu, hay]; simp only [huq]
  · rw [symMMode, eval_pderiv_X_mul_X _ _ _ _ hyv, ite_eq_right huv]
  · rw [symNMode, map_add, map_add, eval_pderiv_X_mul_X _ _ _ _ hxu,
      eval_pderiv_X_mul_X _ _ _ _ hyu, ite_eq_right hvu, hax, add_zero]; simp only [huq]
  · rw [symNMode, map_add, map_add, eval_pderiv_X_mul_X _ _ _ _ hxv,
      eval_pderiv_X_mul_X _ _ _ _ hyv, ite_eq_right huv, hay, zero_add]; simp only [hvq]

private noncomputable def diffDerivClus {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c) (c : Fin L)
    (Q : MvPolynomial (ClusterVar m) ℂ) : ℂ :=
  let p : ModeIndex m := ⟨c, ⟨m c - 1, by have := hm1 c; omega⟩⟩
  MvPolynomial.eval (clusterEvalPt m) (MvPolynomial.pderiv (uMode p) Q) -
    MvPolynomial.eval (clusterEvalPt m) (MvPolynomial.pderiv (vMode p) Q)

private lemma diffDerivClus_add {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c) (c : Fin L)
    (Q₁ Q₂ : MvPolynomial (ClusterVar m) ℂ) :
    diffDerivClus m hm1 c (Q₁ + Q₂) =
      diffDerivClus m hm1 c Q₁ + diffDerivClus m hm1 c Q₂ := by
  dsimp [diffDerivClus]; simp only [map_add]; ring

private lemma diffDerivClus_smul {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c) (c : Fin L) (z : ℂ)
    (Q : MvPolynomial (ClusterVar m) ℂ) :
    diffDerivClus m hm1 c (z • Q) = z * diffDerivClus m hm1 c Q := by
  dsimp [diffDerivClus]; simp only [Derivation.map_smul, eval_smul_complex]; ring

private lemma diffDerivClus_mul {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c) (c : Fin L)
    (Q₁ Q₂ : MvPolynomial (ClusterVar m) ℂ) :
    diffDerivClus m hm1 c (Q₁ * Q₂) =
      diffDerivClus m hm1 c Q₁ * MvPolynomial.eval (clusterEvalPt m) Q₂ +
        MvPolynomial.eval (clusterEvalPt m) Q₁ * diffDerivClus m hm1 c Q₂ := by
  dsimp [diffDerivClus]; simp only [MvPolynomial.pderiv_mul, map_add, map_mul]; ring

private lemma diffDerivClus_sq {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c) (c : Fin L)
    (Q : MvPolynomial (ClusterVar m) ℂ) :
    diffDerivClus m hm1 c (Q ^ 2) =
      2 * MvPolynomial.eval (clusterEvalPt m) Q * diffDerivClus m hm1 c Q := by
  rw [sq, diffDerivClus_mul]; ring

private lemma diffDerivClus_sum {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c) (c : Fin L)
    {ι : Type*} (S : Finset ι) (Q : ι → MvPolynomial (ClusterVar m) ℂ) :
    diffDerivClus m hm1 c (∑ i ∈ S, Q i) = ∑ i ∈ S, diffDerivClus m hm1 c (Q i) := by
  dsimp [diffDerivClus]; simp only [map_sum, Finset.sum_sub_distrib]

private lemma diffDerivClus_symNMode {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c)
    (hm2 : ∀ c, m c = 1 ∨ m c = 2) (c : Fin L) (q : ModeIndex m) :
    diffDerivClus m hm1 c (symNMode q) = 0 := by
  let p : ModeIndex m := ⟨c, ⟨m c - 1, by have := hm1 c; omega⟩⟩
  have hdd : ∀ Q, diffDerivClus m hm1 c Q =
      MvPolynomial.eval (clusterEvalPt m) (MvPolynomial.pderiv (uMode p) Q) -
        MvPolynomial.eval (clusterEvalPt m) (MvPolynomial.pderiv (vMode p) Q) := fun _ ↦ rfl
  rw [hdd]
  by_cases hqp : q = p
  · subst hqp
    have hxy : clusterEvalPt m (yMode p) = 1 := by
      dsimp [clusterEvalPt, yMode, p]; rcases hm2 c with h | h <;> simp [h]
    have hd := pderiv_u_v_symMode m p p hxy
    rw [hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2, sub_self]
  · have hu : uMode q ≠ uMode p := fun h ↦ hqp (by simpa [uMode] using h)
    have hv : vMode q ≠ vMode p := fun h ↦ hqp (by simpa [vMode] using h)
    have huv : uMode q ≠ vMode p := by simp [uMode, vMode]
    have hvu : vMode q ≠ uMode p := by simp [vMode, uMode]
    rw [symNMode]; simp only [map_add]
    rw [eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, uMode]),
      eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, uMode]),
      eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, vMode]),
      eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, vMode]),
      ite_eq_right hu, ite_eq_right hvu, ite_eq_right huv, ite_eq_right hv]
    ring

private lemma diffDerivClus_symClus {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c)
    (hm2 : ∀ c, m c = 1 ∨ m c = 2) (c d : Fin L) :
    diffDerivClus m hm1 c (symZClus m d) = (if d = c then 1 else 0) ∧
    diffDerivClus m hm1 c (symPClus m d) = (if d = c then -1 else 0) ∧
    diffDerivClus m hm1 c (symMClus m d) = (if d = c then 1 else 0) := by
  let p : ModeIndex m := ⟨c, ⟨m c - 1, by have := hm1 c; omega⟩⟩
  have hdd : ∀ Q, diffDerivClus m hm1 c Q =
      MvPolynomial.eval (clusterEvalPt m) (MvPolynomial.pderiv (uMode p) Q) -
        MvPolynomial.eval (clusterEvalPt m) (MvPolynomial.pderiv (vMode p) Q) := fun _ ↦ rfl
  have hxy : clusterEvalPt m (yMode p) = 1 := by
    dsimp [clusterEvalPt, yMode, p]; rcases hm2 c with h | h <;> simp [h]
  have hdiff_mode : ∀ μ : Fin (m d),
      diffDerivClus m hm1 c (symZMode ⟨d, μ⟩) = (if (⟨d, μ⟩ : ModeIndex m) = p then 1 else 0) ∧
      diffDerivClus m hm1 c (symPMode ⟨d, μ⟩) = (if (⟨d, μ⟩ : ModeIndex m) = p then -1 else 0) ∧
      diffDerivClus m hm1 c (symMMode ⟨d, μ⟩) = (if (⟨d, μ⟩ : ModeIndex m) = p then 1 else 0) := by
    intro μ
    by_cases hqp : (⟨d, μ⟩ : ModeIndex m) = p
    · have hd := pderiv_u_v_symMode m p ⟨d, μ⟩ (by rw [hqp]; exact hxy)
      dsimp only at hd
      refine ⟨?_, ?_, ?_⟩
      · rw [hdd, hd.1, hd.2.1]; simp only [hqp, ↓reduceIte]; norm_num
      · rw [hdd, hd.2.2.1, hd.2.2.2.1]; simp only [hqp, ↓reduceIte]; norm_num
      · rw [hdd, hd.2.2.2.2.1, hd.2.2.2.2.2.1]; simp only [hqp, ↓reduceIte]; norm_num
    · have hu : uMode ⟨d, μ⟩ ≠ uMode p := fun h ↦ hqp (by simpa [uMode] using h)
      have hv : vMode ⟨d, μ⟩ ≠ vMode p := fun h ↦ hqp (by simpa [vMode] using h)
      have huv : uMode ⟨d, μ⟩ ≠ vMode p := by simp [uMode, vMode]
      have hvu : vMode ⟨d, μ⟩ ≠ uMode p := by simp [vMode, uMode]
      refine ⟨?_, ?_, ?_⟩
      · rw [hdd, symZMode, Derivation.map_smul, eval_smul_complex, Derivation.map_smul,
          eval_smul_complex]
        simp only [map_sub]
        rw [eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, uMode]),
          eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, uMode]),
          eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, vMode]),
          eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, vMode]),
          ite_eq_right hu, ite_eq_right hvu, ite_eq_right huv, ite_eq_right hv, ite_eq_right hqp]
        ring
      · rw [hdd, symPMode, eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, uMode]),
          eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, vMode]),
          ite_eq_right hvu, ite_eq_right hv, ite_eq_right hqp]
        ring
      · rw [hdd, symMMode, eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, uMode]),
          eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, vMode]),
          ite_eq_right hu, ite_eq_right huv, ite_eq_right hqp]
        ring
  by_cases hdc : d = c
  · subst hdc
    let μ₀ : Fin (m d) := ⟨m d - 1, by have := hm1 d; omega⟩
    have huniq : ∀ μ : Fin (m d), (⟨d, μ⟩ : ModeIndex m) = p ↔ μ = μ₀ := fun μ ↦
      ⟨fun h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2, fun h ↦ by subst h; rfl⟩
    have hsum_single : ∀ (g : Fin (m d) → ℂ) (r : ℂ), g μ₀ = r →
        (∀ μ, μ ≠ μ₀ → g μ = 0) → (∑ μ : Fin (m d), g μ) = r := fun g r h0 hne ↦
      (Finset.sum_eq_single_of_mem μ₀ (Finset.mem_univ _) fun μ _ hμ ↦ hne μ hμ).trans h0
    simp only [symZClus, symPClus, symMClus, diffDerivClus_sum, ↓reduceIte]
    refine ⟨hsum_single _ 1 (by simp [(hdiff_mode μ₀).1, huniq])
        fun μ hμ ↦ by simp [(hdiff_mode μ).1, huniq, hμ],
      hsum_single _ (-1) (by simp [(hdiff_mode μ₀).2.1, huniq])
        fun μ hμ ↦ by simp [(hdiff_mode μ).2.1, huniq, hμ],
      hsum_single _ 1 (by simp [(hdiff_mode μ₀).2.2, huniq])
        fun μ hμ ↦ by simp [(hdiff_mode μ).2.2, huniq, hμ]⟩
  · have hne : ∀ μ : Fin (m d), (⟨d, μ⟩ : ModeIndex m) ≠ p := fun μ h ↦
      hdc (congrArg Sigma.fst h)
    simp only [symZClus, symPClus, symMClus, diffDerivClus_sum, hdc, ↓reduceIte]
    refine ⟨Finset.sum_eq_zero fun μ _ ↦ by simp [(hdiff_mode μ).1, hne μ],
      Finset.sum_eq_zero fun μ _ ↦ by simp [(hdiff_mode μ).2.1, hne μ],
      Finset.sum_eq_zero fun μ _ ↦ by simp [(hdiff_mode μ).2.2, hne μ]⟩

private noncomputable def clusterPoly {L : ℕ} (_hL : 1 ≤ L) (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c)
    (U : ℝ) (εC : Fin L → ℂ) : (ModeIndex m ⊕ ModeIndex m) → MvPolynomial (ClusterVar m) ℂ
  | Sum.inl ⟨c, ν⟩ =>
      if ν.1 = 0 then
        if c.1 = 0 then (4 * (U : ℂ)) • (∑ d : Fin L, symZClus m d) ^ 2
        else (2 : ℂ) • symZClus m c ^ 2 +
          ∑ d ∈ Finset.univ.erase c,
            ((4 * εC c ^ 2 / (εC c ^ 2 - εC d ^ 2)) • (symZClus m c * symZClus m d) +
             (2 * εC c * εC d / (εC c ^ 2 - εC d ^ 2)) •
               (symPClus m c * symMClus m d + symMClus m c * symPClus m d))
      else ((2 : ℂ)⁻¹) • symNMode ⟨c, ⟨0, hm1 c⟩⟩ ^ 2
  | Sum.inr ⟨c, ν⟩ =>
      if ν.1 = 0 then (2 : ℂ) • symZClus m c ^ 2 + (2 : ℂ) • (symPClus m c * symMClus m c)
      else ((2 : ℂ)⁻¹) • symNMode ⟨c, ν⟩ ^ 2

private lemma diffDerivClus_gaudinTerm {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c)
    (hm2 : ∀ c, m c = 1 ∨ m c = 2) (εC : Fin L → ℂ) (c : Fin L) (hc0 : c.1 ≠ 0) (k d : Fin L) :
    diffDerivClus m hm1 k
        ((4 * εC c ^ 2 / (εC c ^ 2 - εC d ^ 2)) • (symZClus m c * symZClus m d) +
         (2 * εC c * εC d / (εC c ^ 2 - εC d ^ 2)) •
           (symPClus m c * symMClus m d + symMClus m c * symPClus m d)) =
      if k = c then
        (4 * εC c ^ 2 / (εC c ^ 2 - εC d ^ 2)) *
            MvPolynomial.eval (clusterEvalPt m) (symZClus m d) +
          (2 * εC c * εC d / (εC c ^ 2 - εC d ^ 2)) *
            (MvPolynomial.eval (clusterEvalPt m) (symPClus m d) -
              MvPolynomial.eval (clusterEvalPt m) (symMClus m d))
      else 0 := by
  have hcz : MvPolynomial.eval (clusterEvalPt m) (symZClus m c) = 0 := by
    simpa [hc0] using (eval_symClus_clusterEvalPt m hm2 c).1
  have hcp_eq_m :
      MvPolynomial.eval (clusterEvalPt m) (symPClus m c) =
        MvPolynomial.eval (clusterEvalPt m) (symMClus m c) := by
    have := eval_symClus_P_sub_M m hm2 c
    simp only [hc0, ↓reduceIte] at this
    exact sub_eq_zero.mp this
  rw [diffDerivClus_add, diffDerivClus_smul, diffDerivClus_smul, diffDerivClus_mul,
    diffDerivClus_add, diffDerivClus_mul, diffDerivClus_mul, hcz, hcp_eq_m,
    (diffDerivClus_symClus m hm1 hm2 k c).1, (diffDerivClus_symClus m hm1 hm2 k c).2.1,
    (diffDerivClus_symClus m hm1 hm2 k c).2.2, (diffDerivClus_symClus m hm1 hm2 k d).2.1,
    (diffDerivClus_symClus m hm1 hm2 k d).2.2]
  by_cases hkc : k = c
  · subst hkc; simp only [↓reduceIte]; split_ifs <;> ring
  · simp only [hkc, Ne.symm hkc, ↓reduceIte]; split_ifs <;> ring

private lemma clusterPoly_algebraicIndependent {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm1 : ∀ c, 1 ≤ m c) (hm2 : ∀ c, m c = 1 ∨ m c = 2) {U : ℝ} (hU : U ≠ 0)
    (ε : Fin L → ℝ) (hε_ne0 : ∀ c, ε c ≠ 0) (hε_sq : ∀ c d : Fin L, c ≠ d → (ε c) ^ 2 ≠ (ε d) ^ 2)
    (eFin : Fin (Fintype.card (ModeIndex m ⊕ ModeIndex m)) ≃ (ModeIndex m ⊕ ModeIndex m)) :
    AlgebraicIndependent ℂ (fun i ↦ clusterPoly hL m hm1 U (fun l ↦ (ε l : ℂ)) (eFin i)) := by
  classical
  let εC : Fin L → ℂ := fun l ↦ (ε l : ℂ)
  let P := clusterPoly hL m hm1 U εC
  let a := clusterEvalPt m
  let n := Fintype.card (ModeIndex m ⊕ ModeIndex m)
  let J : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i r ↦ MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr (eFin r)) (P (eFin i)))
  refine MvPolynomial.algebraicIndependent_of_det_jacobian_eval_ne_zero
    (fun i ↦ P (eFin i)) (fun r ↦ Sum.inr (eFin r)) a ?_
  change J.det ≠ 0
  apply det_ne_zero_of_vecMul_eq_zero_imp J
  intro v hv
  let w : (ModeIndex m ⊕ ModeIndex m) → ℂ := fun s ↦ v (eFin.symm s)
  have hw : ∀ t : ModeIndex m ⊕ ModeIndex m,
      (∑ s : ModeIndex m ⊕ ModeIndex m,
        w s * MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr t) (P s))) = 0 := by
    intro t
    have hvt := congrFun hv (eFin.symm t)
    dsimp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply] at hvt
    rw [← Equiv.sum_comp eFin (fun s ↦
      w s * MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr t) (P s)))]
    simpa [w, Equiv.apply_symm_apply] using hvt
  have hdiff_row : ∀ k : Fin L,
      (∑ s : ModeIndex m ⊕ ModeIndex m, w s * diffDerivClus m hm1 k (P s)) = 0 := by
    intro k
    let pk : ModeIndex m := ⟨k, ⟨m k - 1, by have := hm1 k; omega⟩⟩
    have hu := hw (Sum.inl pk)
    have hv' := hw (Sum.inr pk)
    calc ∑ s, w s * diffDerivClus m hm1 k (P s)
        = ∑ s, (w s * MvPolynomial.eval a (MvPolynomial.pderiv (uMode pk) (P s)) -
            w s * MvPolynomial.eval a (MvPolynomial.pderiv (vMode pk) (P s))) :=
          Finset.sum_congr rfl fun s _ ↦ by dsimp [diffDerivClus, uMode, vMode, pk]; ring
      _ = (∑ s, w s * MvPolynomial.eval a (MvPolynomial.pderiv (uMode pk) (P s))) -
            (∑ s, w s * MvPolynomial.eval a (MvPolynomial.pderiv (vMode pk) (P s))) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := by
        change (∑ s, w s *
            MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr (Sum.inl pk)) (P s))) -
          (∑ s, w s *
            MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr (Sum.inr pk)) (P s))) = 0
        rw [hu, hv', sub_zero]
  have heval_sumZ : MvPolynomial.eval a (∑ d : Fin L, symZClus m d) = (2 : ℂ)⁻¹ := by
    rw [map_sum, Finset.sum_eq_single_of_mem ⟨0, hL⟩ (Finset.mem_univ _)]
    · simpa [a] using (eval_symClus_clusterEvalPt m hm2 ⟨0, hL⟩).1
    · intro d _ hd
      have hd1 : d.1 ≠ 0 := fun h ↦ hd (Fin.ext h)
      simpa [a, hd1] using (eval_symClus_clusterEvalPt m hm2 d).1
  have hdiff_H : ∀ k : Fin L,
      diffDerivClus m hm1 k (P (Sum.inl ⟨⟨0, hL⟩, ⟨0, hm1 ⟨0, hL⟩⟩⟩)) = 4 * (U : ℂ) := by
    intro k
    have hsum_d : diffDerivClus m hm1 k (∑ d : Fin L, symZClus m d) = 1 := by
      rw [diffDerivClus_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · simp [(diffDerivClus_symClus m hm1 hm2 k k).1]
      · intro d _ hdk; simp [hdk, (diffDerivClus_symClus m hm1 hm2 k d).1]
    dsimp [P, clusterPoly]
    rw [diffDerivClus_smul, diffDerivClus_sq]
    change (4 * (U : ℂ)) * (2 * MvPolynomial.eval a (∑ d : Fin L, symZClus m d) *
      diffDerivClus m hm1 k (∑ d : Fin L, symZClus m d)) = _
    rw [heval_sumZ, hsum_d]; ring
  have hdiff_G : ∀ (c : Fin L) (hc0 : c.1 ≠ 0) (k : Fin L),
      diffDerivClus m hm1 k (P (Sum.inl ⟨c, ⟨0, hm1 c⟩⟩)) =
        if k = c then 2 * εC c / (εC c + εC ⟨0, hL⟩) else 0 := by
    intro c hc0 k
    have hc_ne0 : c ≠ ⟨0, hL⟩ := fun h ↦ hc0 (congrArg Fin.val h)
    have hcz : MvPolynomial.eval a (symZClus m c) = 0 := by
      simpa [a, hc0] using (eval_symClus_clusterEvalPt m hm2 c).1
    dsimp [P, clusterPoly]
    rw [ite_eq_right hc0, diffDerivClus_add, diffDerivClus_smul, diffDerivClus_sq]
    change (2 : ℂ) * (2 * MvPolynomial.eval a (symZClus m c) *
        diffDerivClus m hm1 k (symZClus m c)) +
      diffDerivClus m hm1 k (∑ d ∈ Finset.univ.erase c, _) = _
    rw [hcz, mul_zero, zero_mul, mul_zero, zero_add, diffDerivClus_sum]
    simp_rw [diffDerivClus_gaudinTerm m hm1 hm2 εC c hc0 k]
    by_cases hkc : k = c
    · subst hkc
      rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem ⟨0, hL⟩
        (Finset.mem_erase.mpr ⟨hc_ne0.symm, Finset.mem_univ _⟩)]
      · have h0z : MvPolynomial.eval (clusterEvalPt m) (symZClus m ⟨0, hL⟩) = (2 : ℂ)⁻¹ := by
          simpa using (eval_symClus_clusterEvalPt m hm2 ⟨0, hL⟩).1
        have h0pm := eval_symClus_P_sub_M m hm2 ⟨0, hL⟩
        simp only [↓reduceIte] at h0pm
        have hden : (εC k) ^ 2 - (εC ⟨0, hL⟩) ^ 2 ≠ 0 := fun h ↦
          hε_sq k ⟨0, hL⟩ hc_ne0
            (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (by simpa [εC] using h)))
        have hsum_add : εC k + εC ⟨0, hL⟩ ≠ 0 := fun h ↦ hden (by
          rw [show (εC k) ^ 2 - (εC ⟨0, hL⟩) ^ 2 = (εC k - εC ⟨0, hL⟩) * (εC k + εC ⟨0, hL⟩) by
            ring, h, mul_zero])
        rw [ite_eq_left rfl, h0z, h0pm]
        field_simp [hden, hsum_add]; ring
      · intro d _ hd0
        have hd1 : d.1 ≠ 0 := fun h ↦ hd0 (Fin.ext h)
        have hdz : MvPolynomial.eval (clusterEvalPt m) (symZClus m d) = 0 := by
          simpa [hd1] using (eval_symClus_clusterEvalPt m hm2 d).1
        have hdpm := eval_symClus_P_sub_M m hm2 d
        simp only [hd1, ↓reduceIte] at hdpm
        rw [ite_eq_left rfl, hdz, hdpm]; ring
    · rw [ite_eq_right hkc]; exact Finset.sum_eq_zero fun d _ ↦ ite_eq_right hkc
  have hdiff_C : ∀ (c k : Fin L),
      diffDerivClus m hm1 k (P (Sum.inr ⟨c, ⟨0, hm1 c⟩⟩)) = 0 := by
    intro c k
    dsimp [P, clusterPoly]
    rw [diffDerivClus_add, diffDerivClus_smul, diffDerivClus_smul, diffDerivClus_sq,
      diffDerivClus_mul, (diffDerivClus_symClus m hm1 hm2 k c).1,
      (diffDerivClus_symClus m hm1 hm2 k c).2.1, (diffDerivClus_symClus m hm1 hm2 k c).2.2]
    by_cases hck : c = k
    · subst hck
      have hz := (eval_symClus_clusterEvalPt m hm2 c).1
      have hpm := eval_symClus_P_sub_M m hm2 c
      by_cases hc0 : c.1 = 0 <;> simp only [hc0, ↓reduceIte] at hz hpm ⊢ <;>
        (rw [hz]; linear_combination 2 * hpm)
    · simp [hck]
  have hdiff_other : ∀ (s : ModeIndex m ⊕ ModeIndex m) (k : Fin L),
      (∀ c : Fin L, s ≠ Sum.inl ⟨c, ⟨0, hm1 c⟩⟩) →
      diffDerivClus m hm1 k (P s) = 0 := by
    intro s k hs
    rcases s with ⟨c, ν⟩ | ⟨c, ν⟩
    · have hν : ν.1 ≠ 0 := fun h ↦ hs c (by congr 2; exact Fin.ext h)
      dsimp [P, clusterPoly]; rw [ite_eq_right hν, diffDerivClus_smul, diffDerivClus_sq,
        diffDerivClus_symNMode m hm1 hm2, mul_zero, mul_zero]
    · by_cases hν : ν.1 = 0
      · have heq : (⟨c, ν⟩ : ModeIndex m) = ⟨c, ⟨0, hm1 c⟩⟩ := by congr 1; exact Fin.ext hν
        rw [heq]; exact hdiff_C c k
      · dsimp [P, clusterPoly]; rw [ite_eq_right hν, diffDerivClus_smul, diffDerivClus_sq,
          diffDerivClus_symNMode m hm1 hm2, mul_zero, mul_zero]
  have hw_H : w (Sum.inl ⟨⟨0, hL⟩, ⟨0, hm1 ⟨0, hL⟩⟩⟩) = 0 := by
    have h0 := hdiff_row ⟨0, hL⟩
    rw [Finset.sum_eq_single_of_mem (Sum.inl ⟨⟨0, hL⟩, ⟨0, hm1 ⟨0, hL⟩⟩⟩) (Finset.mem_univ _)]
      at h0
    · rw [hdiff_H] at h0
      exact (mul_eq_zero.mp h0).resolve_right
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hU))
    · intro s _ hs
      by_cases hex : ∃ c : Fin L, s = Sum.inl ⟨c, ⟨0, hm1 c⟩⟩
      · obtain ⟨c, rfl⟩ := hex
        have hc0 : c.1 ≠ 0 := fun h ↦ hs (by
          have hc_eq : c = ⟨0, hL⟩ := Fin.ext h; subst hc_eq; rfl)
        have hc_ne0 : c ≠ ⟨0, hL⟩ := fun h ↦ hc0 (congrArg Fin.val h)
        rw [hdiff_G c hc0 ⟨0, hL⟩, ite_eq_right (Ne.symm hc_ne0), mul_zero]
      · rw [not_exists] at hex; rw [hdiff_other s ⟨0, hL⟩ hex, mul_zero]
  have hw_G : ∀ c : Fin L, w (Sum.inl ⟨c, ⟨0, hm1 c⟩⟩) = 0 := by
    intro c; by_cases hc0 : c.1 = 0
    · have : (⟨c, ⟨0, hm1 c⟩⟩ : ModeIndex m) = ⟨⟨0, hL⟩, ⟨0, hm1 ⟨0, hL⟩⟩⟩ := by
        have hc_eq : c = ⟨0, hL⟩ := Fin.ext hc0; subst hc_eq; rfl
      rw [this]; exact hw_H
    · have hc_eq := hdiff_row c
      rw [Finset.sum_eq_single_of_mem (Sum.inl ⟨c, ⟨0, hm1 c⟩⟩) (Finset.mem_univ _)] at hc_eq
      · rw [hdiff_G c hc0 c, ite_eq_left rfl] at hc_eq
        have hc_ne0 : c ≠ ⟨0, hL⟩ := fun h ↦ hc0 (congrArg Fin.val h)
        have hden : (εC c) ^ 2 - (εC ⟨0, hL⟩) ^ 2 ≠ 0 := fun h ↦
          hε_sq c ⟨0, hL⟩ hc_ne0
            (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (by simpa [εC] using h)))
        have hsum_add : εC c + εC ⟨0, hL⟩ ≠ 0 := fun h ↦ hden (by
          rw [show (εC c) ^ 2 - (εC ⟨0, hL⟩) ^ 2 = (εC c - εC ⟨0, hL⟩) * (εC c + εC ⟨0, hL⟩) by
            ring, h, mul_zero])
        exact (mul_eq_zero.mp hc_eq).resolve_right
          (div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hε_ne0 c))) hsum_add)
      · intro s _ hs
        by_cases hex : ∃ d : Fin L, s = Sum.inl ⟨d, ⟨0, hm1 d⟩⟩
        · obtain ⟨d, rfl⟩ := hex
          by_cases hd0 : d.1 = 0
          · have : (⟨d, ⟨0, hm1 d⟩⟩ : ModeIndex m) = ⟨⟨0, hL⟩, ⟨0, hm1 ⟨0, hL⟩⟩⟩ := by
              have hd_eq : d = ⟨0, hL⟩ := Fin.ext hd0; subst hd_eq; rfl
            rw [this, hw_H, zero_mul]
          · have hdc : c ≠ d := fun h ↦ hs (by subst h; rfl)
            rw [hdiff_G d hd0 c, ite_eq_right hdc, mul_zero]
        · rw [not_exists] at hex; rw [hdiff_other s c hex, mul_zero]
  have hpderiv_diff_clus : ∀ (q : ModeIndex m) (v : ClusterVar m)
      (c : Fin L) (hc : q.1 ≠ c),
      (v = uMode q ∨ v = vMode q) →
      MvPolynomial.pderiv v (symZClus m c) = 0 ∧
      MvPolynomial.pderiv v (symPClus m c) = 0 ∧
      MvPolynomial.pderiv v (symMClus m c) = 0 := by
    intro q v c hc hv
    have hv_ne : ∀ μ : Fin (m c),
        xMode ⟨c, μ⟩ ≠ v ∧ yMode ⟨c, μ⟩ ≠ v ∧ uMode ⟨c, μ⟩ ≠ v ∧ vMode ⟨c, μ⟩ ≠ v := by
      intro μ
      rcases hv with rfl | rfl <;> refine ⟨by simp [xMode, uMode, vMode],
        by simp [yMode, uMode, vMode], ?_, ?_⟩
      · exact fun h ↦ hc (congrArg Sigma.fst (by simpa [uMode] using h)).symm
      · simp [vMode, uMode]
      · simp [uMode, vMode]
      · exact fun h ↦ hc (congrArg Sigma.fst (by simpa [vMode] using h)).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [symZClus, map_sum]; refine Finset.sum_eq_zero fun μ _ ↦ ?_
      obtain ⟨hx, hy, hu, hv'⟩ := hv_ne μ
      rw [symZMode, Derivation.map_smul, map_sub, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hx, MvPolynomial.pderiv_X_of_ne hy,
        MvPolynomial.pderiv_X_of_ne hu, MvPolynomial.pderiv_X_of_ne hv']
      simp
    · rw [symPClus, map_sum]; refine Finset.sum_eq_zero fun μ _ ↦ ?_
      obtain ⟨hx, _, _, hv'⟩ := hv_ne μ
      rw [symPMode, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hx,
        MvPolynomial.pderiv_X_of_ne hv']
      simp
    · rw [symMClus, map_sum]; refine Finset.sum_eq_zero fun μ _ ↦ ?_
      obtain ⟨_, hy, hu, _⟩ := hv_ne μ
      rw [symMMode, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hy,
        MvPolynomial.pderiv_X_of_ne hu]
      simp
  have hpderiv_diff_symN : ∀ (p q : ModeIndex m) (v : ClusterVar m),
      p ≠ q → (v = uMode q ∨ v = vMode q) → MvPolynomial.pderiv v (symNMode p) = 0 := by
    intro p q v hpq hv
    have hxyuv : xMode p ≠ v ∧ yMode p ≠ v ∧ uMode p ≠ v ∧ vMode p ≠ v := by
      rcases hv with rfl | rfl
      · exact ⟨by simp [xMode, uMode], by simp [yMode, uMode],
          fun h ↦ hpq (by simpa [uMode] using h), by simp [vMode, uMode]⟩
      · exact ⟨by simp [xMode, vMode], by simp [yMode, vMode],
          by simp [uMode, vMode], fun h ↦ hpq (by simpa [vMode] using h)⟩
    rw [symNMode, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne hxyuv.1, MvPolynomial.pderiv_X_of_ne hxyuv.2.1,
      MvPolynomial.pderiv_X_of_ne hxyuv.2.2.1, MvPolynomial.pderiv_X_of_ne hxyuv.2.2.2]
    simp
  have hterm_off : ∀ (s : ModeIndex m ⊕ ModeIndex m) (q : ModeIndex m) (v : ClusterVar m),
      (v = uMode q ∨ v = vMode q) →
      (s ≠ Sum.inr ⟨q.1, ⟨0, hm1 q.1⟩⟩) →
      (∀ d : Fin L, ∀ ν : Fin (m d), ν.1 ≠ 0 → s = Sum.inl ⟨d, ν⟩ →
        (⟨d, ⟨0, hm1 d⟩⟩ : ModeIndex m) ≠ q) →
      (∀ d : Fin L, ∀ ν : Fin (m d), ν.1 ≠ 0 → s = Sum.inr ⟨d, ν⟩ →
        (⟨d, ν⟩ : ModeIndex m) ≠ q) →
      w s * MvPolynomial.eval a (MvPolynomial.pderiv v (P s)) = 0 := by
    intro s q v hv hnr hnl1 hnl2
    rcases s with ⟨d, ν⟩ | ⟨d, ν⟩
    · by_cases hν : ν.1 = 0
      · rw [show (⟨d, ν⟩ : ModeIndex m) = ⟨d, ⟨0, hm1 d⟩⟩ from by congr 1; exact Fin.ext hν,
          hw_G d, zero_mul]
      · dsimp [P, clusterPoly]
        rw [ite_eq_right hν, Derivation.map_smul, eval_smul_complex, sq, MvPolynomial.pderiv_mul,
          hpderiv_diff_symN _ q _ (hnl1 d ν hν rfl) hv]
        simp
    · by_cases hν : ν.1 = 0
      · have heq : (⟨d, ν⟩ : ModeIndex m) = ⟨d, ⟨0, hm1 d⟩⟩ := by congr 1; exact Fin.ext hν
        have hdc : d ≠ q.1 := fun h ↦ hnr (by subst h; rw [heq])
        obtain ⟨hz, hp, hm⟩ := hpderiv_diff_clus q v d hdc.symm hv
        dsimp [P, clusterPoly]
        rw [ite_eq_left hν, map_add, map_add, Derivation.map_smul, eval_smul_complex,
          Derivation.map_smul, eval_smul_complex, sq, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_mul, hz, hp, hm]
        simp
      · dsimp [P, clusterPoly]
        rw [ite_eq_right hν, Derivation.map_smul, eval_smul_complex, sq, MvPolynomial.pderiv_mul,
          hpderiv_diff_symN _ q _ (hnl2 d ν hν rfl) hv]
        simp
  have hw_clus : ∀ c : Fin L,
      (w (Sum.inr ⟨c, ⟨0, hm1 c⟩⟩) = 0 ∧
      ∀ (ν : Fin (m c)), ν.1 ≠ 0 →
        w (Sum.inl ⟨c, ν⟩) = 0 ∧ w (Sum.inr ⟨c, ν⟩) = 0) := by
    intro c
    rcases hm2 c with hmc | hmc
    · refine ⟨?_, fun ν hν ↦ by omega⟩
      let p₀ : ModeIndex m := ⟨c, ⟨0, hm1 c⟩⟩
      have hcol := hw (Sum.inl p₀)
      rw [Finset.sum_eq_single_of_mem (Sum.inr p₀) (Finset.mem_univ _)] at hcol
      · have hJc : MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀) (P (Sum.inr p₀))) =
            (if c.1 = 0 then (3 : ℂ) else 2) := by
          have hxy : a (yMode p₀) = 1 := by simp [a, clusterEvalPt, yMode, p₀, hmc]
          have hpz : MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀) (symZClus m c)) =
              (2 : ℂ)⁻¹ := by
            rw [symZClus, map_sum, map_sum,
              Finset.sum_eq_single_of_mem ⟨0, hm1 c⟩ (Finset.mem_univ _) fun ν _ hν ↦ by omega]
            exact (pderiv_u_v_symMode m p₀ p₀ hxy).1.trans (ite_eq_left rfl)
          have hpp : MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀) (symPClus m c)) = 0 := by
            rw [symPClus, map_sum, map_sum,
              Finset.sum_eq_single_of_mem ⟨0, hm1 c⟩ (Finset.mem_univ _) fun ν _ hν ↦ by omega]
            exact (pderiv_u_v_symMode m p₀ p₀ hxy).2.2.1
          have hpm : MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀) (symMClus m c)) = 1 := by
            rw [symMClus, map_sum, map_sum,
              Finset.sum_eq_single_of_mem ⟨0, hm1 c⟩ (Finset.mem_univ _) fun ν _ hν ↦ by omega]
            exact (pderiv_u_v_symMode m p₀ p₀ hxy).2.2.2.2.1.trans (ite_eq_left rfl)
          have hevz := (eval_symClus_clusterEvalPt m hm2 c).1
          have hevp := (eval_symClus_clusterEvalPt m hm2 c).2.1
          change MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀)
            ((2 : ℂ) • symZClus m c ^ 2 + (2 : ℂ) • (symPClus m c * symMClus m c))) = _
          rw [map_add, map_add, Derivation.map_smul, eval_smul_complex,
            Derivation.map_smul, eval_smul_complex, sq, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
            hpz, hpp, hpm]
          dsimp only [a] at hevz hevp ⊢
          rw [hevz, hevp]
          by_cases hc0 : c.1 = 0 <;> simp only [hmc, hc0, ↓reduceIte] <;> norm_num
        change w (Sum.inr p₀) *
          MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀) (P (Sum.inr p₀))) = 0 at hcol
        rw [hJc] at hcol
        exact (mul_eq_zero.mp hcol).resolve_right (by by_cases hc0 : c.1 = 0 <;> simp [hc0])
      · intro s _ hs
        exact hterm_off s p₀ (uMode p₀) (Or.inl rfl) hs
          (fun d ν hν _ h ↦ by
            have hd := congrArg Sigma.fst h; simp only [p₀] at hd
            have hlt : ν.1 < 1 := lt_of_lt_of_eq ν.isLt (by rw [hd, hmc]); omega)
          (fun d ν hν _ h ↦ hν (congrArg (fun x : ModeIndex m ↦ x.2.1) h))
    · let p₀ : ModeIndex m := ⟨c, ⟨0, by omega⟩⟩
      let p₁ : ModeIndex m := ⟨c, ⟨1, by omega⟩⟩
      have h0_eq : (⟨c, ⟨0, hm1 c⟩⟩ : ModeIndex m) = p₀ := rfl
      have hdu_one : ∀ q : ModeIndex m,
          MvPolynomial.eval a (MvPolynomial.pderiv (uMode q) (symNMode q)) = 1 := fun q ↦ by
        have hxp : a (xMode q) = 1 := rfl
        rw [symNMode, map_add, map_add,
          eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, uMode]),
          eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, uMode]),
          ite_eq_left rfl, ite_eq_right (by simp [vMode, uMode]), hxp, add_zero]
      have hC0 : w (Sum.inr p₀) = 0 := by
        have hcol := hw (Sum.inr p₀)
        rw [Finset.sum_eq_single_of_mem (Sum.inr p₀) (Finset.mem_univ _)] at hcol
        · have hy0 : a (yMode p₀) = 0 := by simp [a, clusterEvalPt, yMode, p₀, hmc]
          have hx0 : a (xMode p₀) = 1 := rfl
          have hpz : MvPolynomial.eval a (MvPolynomial.pderiv (vMode p₀) (symZClus m c)) = 0 := by
            rw [symZClus, map_sum, map_sum]
            refine Finset.sum_eq_zero fun μ _ ↦ ?_
            rw [symZMode, Derivation.map_smul, eval_smul_complex, map_sub, map_sub,
              eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, vMode]),
              eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, vMode]),
              ite_eq_right (by simp [uMode, vMode])]
            by_cases hμ : μ.1 = 0
            · have hq : (⟨c, μ⟩ : ModeIndex m) = p₀ := by congr 1; exact Fin.ext hμ
              rw [hq, hy0]; simp
            · have hvne : vMode ⟨c, μ⟩ ≠ vMode p₀ := fun h ↦
                hμ (congrArg (fun x : ModeIndex m ↦ x.2.1) (by simpa [vMode] using h))
              rw [ite_eq_right hvne]; simp
          have hpp : MvPolynomial.eval a (MvPolynomial.pderiv (vMode p₀) (symPClus m c)) = 1 := by
            rw [symPClus, map_sum, map_sum,
              Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
            · rw [symPMode, eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, vMode]), hx0]
              simp [p₀, vMode]
            · intro μ _ hμ
              have hvne : vMode ⟨c, μ⟩ ≠ vMode p₀ := fun h ↦
                hμ (Fin.ext (congrArg (fun x : ModeIndex m ↦ x.2.1) (by simpa [vMode] using h)))
              rw [symPMode, eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, vMode]),
                ite_eq_right hvne]
          have hpm : MvPolynomial.eval a (MvPolynomial.pderiv (vMode p₀) (symMClus m c)) = 0 := by
            rw [symMClus, map_sum, map_sum]
            refine Finset.sum_eq_zero fun μ _ ↦ ?_
            rw [symMMode, eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, vMode]),
              ite_eq_right (by simp [uMode, vMode])]
          have hevm := (eval_symClus_clusterEvalPt m hm2 c).2.2
          have hJc : MvPolynomial.eval a (MvPolynomial.pderiv (vMode p₀) (P (Sum.inr p₀))) =
              (if c.1 = 0 then (2 : ℂ) else 4) := by
            change MvPolynomial.eval a (MvPolynomial.pderiv (vMode p₀)
              ((2 : ℂ) • symZClus m c ^ 2 + (2 : ℂ) • (symPClus m c * symMClus m c))) = _
            rw [map_add, map_add, Derivation.map_smul, eval_smul_complex,
              Derivation.map_smul, eval_smul_complex, sq, MvPolynomial.pderiv_mul,
              MvPolynomial.pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
              hpz, hpp, hpm]
            dsimp only [a] at hevm ⊢
            rw [hevm]
            by_cases hc0 : c.1 = 0 <;> simp only [hmc, hc0, ↓reduceIte] <;> norm_num
          change w (Sum.inr p₀) *
            MvPolynomial.eval a (MvPolynomial.pderiv (vMode p₀) (P (Sum.inr p₀))) = 0 at hcol
          rw [hJc] at hcol
          exact (mul_eq_zero.mp hcol).resolve_right (by by_cases hc0 : c.1 = 0 <;> simp [hc0])
        · intro s _ hs
          by_cases hloc : ∃ ν : Fin (m c), ν.1 ≠ 0 ∧ s = Sum.inl ⟨c, ν⟩
          · obtain ⟨ν, hν, rfl⟩ := hloc
            have hy0 : a (yMode p₀) = 0 := by simp [a, clusterEvalPt, yMode, p₀, hmc]
            have hdv : MvPolynomial.eval a
                (MvPolynomial.pderiv (Sum.inr (Sum.inr p₀)) (symNMode p₀)) = 0 := by
              change MvPolynomial.eval a (MvPolynomial.pderiv (vMode p₀) (symNMode p₀)) = 0
              rw [symNMode, map_add, map_add,
                eval_pderiv_X_mul_X _ _ _ _ (by simp [xMode, vMode]),
                eval_pderiv_X_mul_X _ _ _ _ (by simp [yMode, vMode]),
                ite_eq_right (by simp [uMode, vMode]), ite_eq_left rfl, hy0, add_zero]
            dsimp [P, clusterPoly]
            rw [ite_eq_right hν, Derivation.map_smul, eval_smul_complex, sq,
              MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, h0_eq, hdv]
            ring
          · exact hterm_off s p₀ (vMode p₀) (Or.inr rfl) hs
              (fun d ν hν heq h ↦ by
                have hdc : d = c := congrArg Sigma.fst h; subst hdc; exact hloc ⟨ν, hν, heq⟩)
              (fun d ν hν _ h ↦ hν (congrArg (fun x ↦ x.2.1) h))
      have hN0 : w (Sum.inl p₁) = 0 := by
        have hcol := hw (Sum.inl p₀)
        rw [Finset.sum_eq_single_of_mem (Sum.inl p₁) (Finset.mem_univ _)] at hcol
        · have hevN := (eval_symMode_clusterEvalPt m c ⟨0, by omega⟩).2.2.2
          have hJ : MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀) (P (Sum.inl p₁))) =
              (if c.1 = 0 then (1 : ℂ) else -1) := by
            change MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀)
              (((2 : ℂ)⁻¹) • symNMode ⟨c, ⟨0, hm1 c⟩⟩ ^ 2)) = _
            rw [Derivation.map_smul, eval_smul_complex, sq,
              MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, h0_eq, hdu_one p₀]
            dsimp only [a] at hevN ⊢
            rw [hevN]
            by_cases hc0 : c.1 = 0 <;> simp only [hmc, hc0, ↓reduceIte] <;> norm_num
          change w (Sum.inl p₁) *
            MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₀) (P (Sum.inl p₁))) = 0 at hcol
          rw [hJ] at hcol
          exact (mul_eq_zero.mp hcol).resolve_right (by by_cases hc0 : c.1 = 0 <;> simp [hc0])
        · intro s _ hs
          by_cases hC : s = Sum.inr p₀
          · rw [hC, hC0, zero_mul]
          · exact hterm_off s p₀ (uMode p₀) (Or.inl rfl) hC
              (fun d ν hν heq h ↦ by
                have hdc : d = c := congrArg Sigma.fst h; subst hdc
                have hlt : ν.1 < 2 := lt_of_lt_of_eq ν.isLt hmc
                have hv1 : ν = ⟨1, by omega⟩ := Fin.ext (show ν.1 = 1 by omega)
                exact hs (by rw [heq, hv1]))
              (fun d ν hν _ h ↦ hν (congrArg (fun x ↦ x.2.1) h))
      have hN1 : w (Sum.inr p₁) = 0 := by
        have hcol := hw (Sum.inl p₁)
        rw [Finset.sum_eq_single_of_mem (Sum.inr p₁) (Finset.mem_univ _)] at hcol
        · have hevN := (eval_symMode_clusterEvalPt m c ⟨1, by omega⟩).2.2.2
          have hJ₁ : MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₁) (P (Sum.inr p₁))) =
              (if c.1 = 0 then (2 : ℂ) else 3) := by
            change MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₁)
              (((2 : ℂ)⁻¹) • symNMode p₁ ^ 2)) = _
            rw [Derivation.map_smul, eval_smul_complex, sq,
              MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hdu_one p₁]
            dsimp only [a] at hevN ⊢
            rw [hevN]
            by_cases hc0 : c.1 = 0 <;> simp only [hmc, hc0, ↓reduceIte] <;> norm_num
          change w (Sum.inr p₁) *
            MvPolynomial.eval a (MvPolynomial.pderiv (uMode p₁) (P (Sum.inr p₁))) = 0 at hcol
          rw [hJ₁] at hcol
          exact (mul_eq_zero.mp hcol).resolve_right (by by_cases hc0 : c.1 = 0 <;> simp [hc0])
        · intro s _ hs
          by_cases hC : s = Sum.inr p₀
          · rw [hC, hC0, zero_mul]
          · by_cases hL1 : ∃ ν : Fin (m c), ν.1 ≠ 0 ∧ s = Sum.inl ⟨c, ν⟩
            · obtain ⟨ν, hν, rfl⟩ := hL1
              have hlt : ν.1 < 2 := lt_of_lt_of_eq ν.isLt hmc
              have hv1 : ν = ⟨1, by omega⟩ := Fin.ext (show ν.1 = 1 by omega)
              rw [hv1, hN0, zero_mul]
            · exact hterm_off s p₁ (uMode p₁) (Or.inl rfl) hC
                (fun d ν hν heq h ↦ by
                  have hdc : d = c := congrArg Sigma.fst h; subst hdc; exact hL1 ⟨ν, hν, heq⟩)
                (fun d ν _ heq h ↦ hs (heq.trans (congrArg Sum.inr h)))
      refine ⟨hC0, fun ν hν ↦ ?_⟩
      have hlt : ν.1 < 2 := lt_of_lt_of_eq ν.isLt hmc
      have hν1 : ν = ⟨1, by omega⟩ := Fin.ext (show ν.1 = 1 by omega)
      rw [hν1]; exact ⟨hN0, hN1⟩
  ext i
  have hws : w (eFin i) = 0 := by
    rcases he : eFin i with ⟨c, ν⟩ | ⟨c, ν⟩
    · by_cases hν : ν.1 = 0
      · rw [show (⟨c, ν⟩ : ModeIndex m) = ⟨c, ⟨0, hm1 c⟩⟩ from by congr 1; exact Fin.ext hν]
        exact hw_G c
      · exact (hw_clus c).2 ν hν |>.1
    · by_cases hν : ν.1 = 0
      · rw [show (⟨c, ν⟩ : ModeIndex m) = ⟨c, ⟨0, hm1 c⟩⟩ from by congr 1; exact Fin.ext hν]
        exact (hw_clus c).1
      · exact (hw_clus c).2 ν hν |>.2
  simpa [w] using hws

private noncomputable def clusterOp {L : ℕ} (m : Fin L → ℕ) (hm1 : ∀ c, 1 ≤ m c)
    (U : ℝ) (ε : Fin L → ℝ) :
    (ModeIndex m ⊕ ModeIndex m) → WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m)
  | Sum.inl ⟨c, ν⟩ =>
      if ν.1 = 0 then
        if c.1 = 0 then linksHam m U ε
        else jordanSchwingerHom m
          (GaudinModel.gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) c)
      else singleModeCasimir m ⟨c, ⟨0, hm1 c⟩⟩
  | Sum.inr ⟨c, ν⟩ =>
      if ν.1 = 0 then jordanSchwingerHom m (GaudinModel.casimir c)
      else singleModeCasimir m ⟨c, ν⟩

/-- Complete integrability (`IsCompletelyIntegrable`, Definition 5) for grouped clusters of size
$m'_c \in \{1, 2\}$ with $U \neq 0$, $\varepsilon'_c \neq 0$, and squared-distinct parameters
$\varepsilon'_c{}^2 \neq \varepsilon'_d{}^2$ ($c \neq d$). -/
theorem isCompletelyIntegrable_linksHam_grouped {L' : ℕ} (hL' : 1 ≤ L') (m' : Fin L' → ℕ)
    (hm'1 : ∀ c, 1 ≤ m' c) (hm'2 : ∀ c, m' c = 1 ∨ m' c = 2) {U : ℝ} (hU : U ≠ 0)
    (ε' : Fin L' → ℝ) (hε'_ne0 : ∀ c, ε' c ≠ 0)
    (hε'_sq : ∀ c d : Fin L', c ≠ d → (ε' c) ^ 2 ≠ (ε' d) ^ 2) :
    IsCompletelyIntegrable (linksHam m' U ε') := by
  classical
  let σ := ModeIndex m' ⊕ ModeIndex m'
  have ⟨hH, hdof⟩ := isBosonicHamiltonian_and_dof_linksHam hL' m' hm'1 U ε' (Or.inl hU)
  let n := Fintype.card σ
  let s₀ : σ := Sum.inl ⟨⟨0, hL'⟩, ⟨0, hm'1 ⟨0, hL'⟩⟩⟩
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨s₀⟩
  let eFin : Fin n ≃ σ :=
    (Equiv.swap ⟨0, hn⟩ (Fintype.equivFin σ s₀)).trans (Fintype.equivFin σ).symm
  let K : Fin n → WeylAlgebra ℂ σ := fun i ↦ clusterOp m' hm'1 U ε' (eFin i)
  have hK0 : K ⟨0, hn⟩ = linksHam m' U ε' := by
    simp [K, eFin, s₀, clusterOp]
  have hεC : ∀ c d : Fin L', c ≠ d → ((ε' c : ℂ)) ^ 2 ≠ ((ε' d : ℂ)) ^ 2 := fun c d hcd h ↦
    hε'_sq c d hcd (by exact_mod_cast h)
  let β : ℂ := (2 * (U : ℂ))⁻¹
  let εC : Fin L' → ℂ := fun l ↦ (ε' l : ℂ)
  have hcomm_raw : ∀ a b : σ,
      Commute (clusterOp m' hm'1 U ε' a) (clusterOp m' hm'1 U ε' b) := by
    intro a b
    rcases a with ⟨ca, νa⟩ | ⟨ca, νa⟩ <;> rcases b with ⟨cb, νb⟩ | ⟨cb, νb⟩ <;>
      by_cases hνa : νa.1 = 0 <;> by_cases hνb : νb.1 = 0 <;>
      simp only [clusterOp, hνa, hνb, ↓reduceIte]
    · by_cases hca : ca.1 = 0 <;> by_cases hcb : cb.1 = 0 <;> simp only [hca, hcb, ↓reduceIte]
      · exact Commute.refl _
      · exact commute_linksHam_gaudinOp m' hU ε' hε'_sq cb
      · exact (commute_linksHam_gaudinOp m' hU ε' hε'_sq ca).symm
      · exact (GaudinModel.commute_gaudinOp 0 β εC hεC ca cb).map _
    · by_cases hca : ca.1 = 0 <;> simp only [hca, ↓reduceIte]
      · exact (commute_singleModeCasimir_linksHam m' U ε' _).symm
      · exact (commute_singleModeCasimir_gaudinOp m' β εC _ ca).symm
    · by_cases hcb : cb.1 = 0 <;> simp only [hcb, ↓reduceIte]
      · exact commute_singleModeCasimir_linksHam m' U ε' _
      · exact commute_singleModeCasimir_gaudinOp m' β εC _ cb
    · exact commute_singleModeCasimir m' _ _
    · by_cases hca : ca.1 = 0 <;> simp only [hca, ↓reduceIte]
      · exact commute_linksHam_casimir m' U ε' cb
      · exact (GaudinModel.commute_casimir cb _).symm.map _
    · by_cases hca : ca.1 = 0 <;> simp only [hca, ↓reduceIte]
      · exact (commute_singleModeCasimir_linksHam m' U ε' _).symm
      · exact (commute_singleModeCasimir_gaudinOp m' β εC _ ca).symm
    · exact commute_singleModeCasimir_casimir m' _ cb
    · exact commute_singleModeCasimir m' _ _
    · by_cases hcb : cb.1 = 0 <;> simp only [hcb, ↓reduceIte]
      · exact (commute_linksHam_casimir m' U ε' ca).symm
      · exact (GaudinModel.commute_casimir ca _).map _
    · exact (commute_singleModeCasimir_casimir m' _ ca).symm
    · by_cases hcb : cb.1 = 0 <;> simp only [hcb, ↓reduceIte]
      · exact commute_singleModeCasimir_linksHam m' U ε' _
      · exact commute_singleModeCasimir_gaudinOp m' β εC _ cb
    · exact commute_singleModeCasimir m' _ _
    · exact (GaudinModel.commute_casimir ca _).map _
    · exact (commute_singleModeCasimir_casimir m' _ ca).symm
    · exact commute_singleModeCasimir_casimir m' _ cb
    · exact commute_singleModeCasimir m' _ _
  have hcomm : ∀ i j : Fin n, Commute (K i) (K j) := fun i j ↦ hcomm_raw (eFin i) (eFin j)
  have hnt : ∀ i : Fin n, IsNontrivialPoly (K i) := fun i ↦ by
    rcases h : eFin i with ⟨c, ν⟩ | ⟨c, ν⟩ <;> dsimp only [K, clusterOp] <;> rw [h] <;>
      dsimp only <;> split_ifs
    · exact (isBosonicHamiltonian_iff.mp hH).2
    · exact isNontrivialPoly_jordanSchwinger_gaudinOp m' hm'1 β εC c
    · exact isNontrivialPoly_singleModeCasimir m' _
    · exact isNontrivialPoly_jordanSchwinger_casimir m' hm'1 c
    · exact isNontrivialPoly_singleModeCasimir m' _
  have hK_deg : ∀ i : Fin n, K i ∈ WeylAlgebra.pbwDegreeLE ℂ σ 4 := fun i ↦ by
    rcases h : eFin i with ⟨c, ν⟩ | ⟨c, ν⟩ <;> dsimp only [K, clusterOp] <;> rw [h] <;>
      dsimp only <;> split_ifs
    · exact linksHam_mem_pbwDegreeLE_four m' U ε'
    · exact gaudinOp_clus_mem_pbwDegreeLE_four m' β εC c
    · exact singleModeCasimir_mem_pbwDegreeLE_four m' _
    · exact casimir_clus_mem_pbwDegreeLE_four m' c
    · exact singleModeCasimir_mem_pbwDegreeLE_four m' _
  have hslice : ∀ i : Fin n,
      WeylAlgebra.sliceMvPolyEquiv ℂ σ (WeylAlgebra.homogeneousSlice ℂ σ 4 (K i)) =
        clusterPoly hL' m' hm'1 U εC (eFin i) := fun i ↦ by
    rcases h : eFin i with ⟨c, ν⟩ | ⟨c, ν⟩ <;>
      dsimp only [K, clusterOp, clusterPoly] <;> rw [h] <;> dsimp only <;> split_ifs
    · exact slice_four_linksHam m' U ε'
    · exact slice_four_gaudinOp_clus m' β εC c
    · exact slice_four_singleModeCasimir m' _
    · exact slice_four_casimir_clus m' c
    · exact slice_four_singleModeCasimir m' _
  have hind : IsFunctionallyIndependent K := by
    rw [isFunctionallyIndependent_iff_injective_mvEvalCommAlgHom hcomm]
    refine WeylAlgebra.mvEvalCommAlgHom_injective_of_algebraicIndependent_homogeneousSlice
      hcomm (by omega) hK_deg ?_
    have hfun : (fun i : Fin n ↦ WeylAlgebra.sliceMvPolyEquiv ℂ σ
        (WeylAlgebra.homogeneousSlice ℂ σ 4 (K i))) =
        (fun i ↦ clusterPoly hL' m' hm'1 U εC (eFin i)) := funext hslice
    rw [hfun]
    exact clusterPoly_algebraicIndependent hL' m' hm'1 hm'2 hU ε' hε'_ne0 hε'_sq eFin
  refine isCompletelyIntegrable_def.mpr ⟨hH, hdof, K, hn, hK0, fun i ↦ ?_, hcomm, hind⟩
  rw [isConservedOperator_iff]
  refine ⟨hnt i, ?_⟩
  rw [← hK0]
  exact hcomm ⟨0, hn⟩ i

/-- **Corollary 2 (``, `main.tex` L392–394)**: For all $L \ge 1$, $m_j = 1$ for all
$j$, $U \in \mathbb{R}$, $\varepsilon_j \neq 0$ for all $j$, and pairwise distinct parameters
$\varepsilon$ (`Function.Injective ε`), `linksHam m U ε` is completely integrable
(`IsCompletelyIntegrable`, Definition 5), without any squared-distinctness restriction
$\varepsilon_j^2 \neq \varepsilon_k^2$. -/
theorem isCompletelyIntegrable_linksHam {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, m j = 1) (U : ℝ) (ε : Fin L → ℝ) (hε_ne0 : ∀ j, ε j ≠ 0)
    (hε : Function.Injective ε) :
    IsCompletelyIntegrable (linksHam m U ε) := by
  classical
  rcases eq_or_ne U 0 with rfl | hU
  · exact isCompletelyIntegrable_linksHam_of_zero_U hL m hm ε hε_ne0
  · have hm_pos : ∀ j, 1 ≤ m j := fun j ↦ by rw [hm j]
    have ⟨hH, hdof⟩ := isBosonicHamiltonian_and_dof_linksHam hL m hm_pos U ε (Or.inl hU)
    obtain ⟨L', hL', m', hm'1, hm'2, ε', hε'_ne0, hε'_sq, eGrp, heGrp⟩ :=
      exists_linksHam_grouped_of_injective_ne_zero hL m hm U ε hε_ne0 hε
    have hci_grp : IsCompletelyIntegrable (linksHam m' U ε') :=
      isCompletelyIntegrable_linksHam_grouped hL' m' hm'1 hm'2 hU ε' hε'_ne0 hε'_sq
    have hci_abs : IsCompletelyIntegrable (linksHam m U (fun j ↦ |ε j|)) := by
      rw [← heGrp, isCompletelyIntegrable_weylRenameEquiv eGrp]
      exact hci_grp
    let W := signFlipUnitary m ε
    have hW1 := signFlipUnitary_conjTranspose_mul_self m ε
    have hW2 := signFlipUnitary_mul_conjTranspose_self m ε
    let φ := WeylAlgebra.weylUnitaryAlgEquiv W hW1 hW2
    have hφ : φ (linksHam m U ε) = linksHam m U (fun j ↦ |ε j|) :=
      (linksHam_abs_eq_weylUnitaryAlgEquiv m U ε).symm
    rw [← hφ, isCompletelyIntegrable_def] at hci_abs
    obtain ⟨_, _, K, h0, hK0, hcons, hcomm, hind⟩ := hci_abs
    refine isCompletelyIntegrable_def.mpr ⟨hH, hdof, fun i ↦ φ.symm (K i), h0, ?_, ?_, ?_, ?_⟩
    · change φ.symm (K ⟨0, h0⟩) = linksHam m U ε
      rw [hK0, AlgEquiv.symm_apply_apply]
    · intro i
      exact isConservedOperator_iff.mpr
        ⟨(isNontrivialPoly_algEquiv φ.symm).mpr (isConservedOperator_iff.mp (hcons i)).1,
          by simpa only [AlgEquiv.symm_apply_apply] using
            ((isConservedOperator_iff.mp (hcons i)).2.map φ.symm)⟩
    · intro i j; exact (hcomm i j).map φ.symm
    · exact hind.map_of_injective φ.symm.toAlgHom φ.symm.injective

end ClusterIntegrability

end Papers.arxiv_2105_02437
