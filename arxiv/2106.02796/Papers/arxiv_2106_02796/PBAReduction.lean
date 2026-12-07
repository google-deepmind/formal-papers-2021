module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02796.DiagOptimal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal Bit Analysis: Distortion Reduction and Ordering Lemma (Lemma 4, `lem:NORM_INC`)

This module formalizes the Lagrangian reduction and contiguity/ordering lemma for Section 3.2
(`pbca.tex:58-318`) of Bhadane, Wagner, and Acharya (2021), *Principal Bit Analysis: Autoencoding
with Schur-Concave Loss* (`arXiv:2106.02796v2`):

1. **Lagrangian and distortion reduction (`eq:PBA_OPT` → `eq:PBA_REDUCED_OPT`)**:
   `pbaRate`, `pbaLagrangian`, `pbaDiagLagrangian`, and the exact distortion bijection
   `D_i = σ_i² / (α + γ σ_i² s_i²)` (`α = γ * noiseVar`, `μ = λ / (2 * α)`), giving
   `pbaDiagLagrangian ... s = α * pbaReducedObj σSq α μ D`.
2. **Contiguity / ordering lemma (Lemma 4, `lem:NORM_INC`, `pbca.tex:303-318`)**:
   rearranging `x_i = σ_i² / D_i` in nonincreasing order (`decSort x`) decreases `∑ D_i` while
   preserving the log-rate sum, ensuring an optimal normalized-variance profile with
   `{i | D_i < σ_i² / α}` equal to a prefix `{i | i.1 < r}`.
-/

@[expose] public section

namespace Papers.arxiv_2106_02796

open Finset Matrix TauCeti
open scoped Matrix

section PBALagrangianAndReduction

/-- The separable PBA rate function `ρ(v) = ∑_{i=1}^d (1/2) log (γ * v_i + 1)`. -/
noncomputable def pbaRate {d : ℕ} (γ : ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, pbaRateFn γ (v i)

/-- Definitional unfolding of `pbaRate`. -/
theorem pbaRate_def {d : ℕ} (γ : ℝ) (v : Fin d → ℝ) :
    pbaRate γ v = ∑ i : Fin d, pbaRateFn γ (v i) := rfl

@[simp]
theorem pbaRate_zero (d : ℕ) (γ : ℝ) : pbaRate γ (0 : Fin d → ℝ) = 0 := by
  simp [pbaRate_def]

/-- `pbaRate` is nonnegative on `nonnegOrthant d` when `0 ≤ γ`. -/
theorem pbaRate_nonneg {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {v : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ pbaRate γ v :=
  Finset.sum_nonneg fun i _ ↦ pbaRateFn_nonneg hγ (hv i)

/-- The matrix PBA Lagrangian `mmseObj K noiseVar W + lam * pbaRate γ (latentVariances K W)`. -/
noncomputable def pbaLagrangian {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar γ lam : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  mmseObj K noiseVar W + lam * pbaRate γ (latentVariances K W)

/-- Definitional unfolding of `pbaLagrangian`. -/
theorem pbaLagrangian_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar γ lam : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    pbaLagrangian K noiseVar γ lam W =
      mmseObj K noiseVar W + lam * pbaRate γ (latentVariances K W) := rfl

/-- Diagonalized PBA Lagrangian over scaling vector `s : Fin d → ℝ`. -/
noncomputable def pbaDiagLagrangian {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ)
    (s : Fin d → ℝ) : ℝ :=
  diagMmseObj σSq noiseVar s + lam * pbaRate γ (fun i ↦ s i ^ 2 * σSq i)

/-- Definitional unfolding of `pbaDiagLagrangian`. -/
theorem pbaDiagLagrangian_def {d : ℕ} (σSq : Fin d → ℝ) (noiseVar γ lam : ℝ)
    (s : Fin d → ℝ) :
    pbaDiagLagrangian σSq noiseVar γ lam s =
      diagMmseObj σSq noiseVar s + lam * pbaRate γ (fun i ↦ s i ^ 2 * σSq i) := rfl

/-- Evaluating `pbaLagrangian` at an eigenbasis-aligned diagonal encoder `U * diagonal s`
recovers `pbaDiagLagrangian (sortedEigenvalues hK) noiseVar γ lam s`. -/
theorem pbaLagrangian_diagEncoder {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) (γ lam : ℝ) (s : Fin d → ℝ) :
    pbaLagrangian K noiseVar γ lam (sortedEigenMatrix hK.isHermitian * diagonal s) =
      pbaDiagLagrangian (sortedEigenvalues hK.isHermitian) noiseVar γ lam s := by
  obtain ⟨_, hlat, hmmse, _⟩ := diagEncoder_properties hK hσ s
  rw [pbaLagrangian_def, pbaDiagLagrangian_def]
  change mmseObj K noiseVar (sortedEigenMatrix hK.isHermitian * diagonal s) =
    diagMmseObj (sortedEigenvalues hK.isHermitian) noiseVar s at hmmse
  change latentVariances K (sortedEigenMatrix hK.isHermitian * diagonal s) =
    fun i ↦ s i ^ 2 * sortedEigenvalues hK.isHermitian i at hlat
  rw [hmmse, hlat]

/-- **Diagonal Lagrangian reduction**: when `K.PosDef`, `0 < noiseVar`, `0 < γ`, and `0 ≤ lam`,
every matrix encoder `W` is matched or beaten in `pbaLagrangian` by an eigenbasis-aligned diagonal
encoder `s`. -/
theorem pbaDiagLagrangian_le_pbaLagrangian {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ∃ s : Fin d → ℝ,
      pbaDiagLagrangian (sortedEigenvalues hK.isHermitian) noiseVar γ lam s ≤
        pbaLagrangian K noiseVar γ lam W := by
  set R : ℝ := pbaRate γ (latentVariances K W)
  have hW : IsRateFeasible K (pbaRate γ) R W := le_rfl
  have hρ : IsSchurConcaveOn (nonnegOrthant d) (pbaRate γ) :=
    (isStrictlySchurConcaveOn_pbaRate hγ).isSchurConcaveOn
  obtain ⟨s, hs_feas, hs_le, _⟩ := exists_diag_encoder_le_mmseObj hK hσ hρ hW
  refine ⟨s, ?_⟩
  rw [← pbaLagrangian_diagEncoder hK.posSemidef hσ γ lam s, pbaLagrangian_def, pbaLagrangian_def]
  exact add_le_add hs_le (mul_le_mul_of_nonneg_left hs_feas hlam)

/-- Single-coordinate PBA rate term `log (σ² / D - (α - 1))`. -/
noncomputable def pbaRateTerm (σSq_i α D : ℝ) : ℝ :=
  Real.log (σSq_i / D - (α - 1))

/-- Definitional unfolding of `pbaRateTerm`. -/
theorem pbaRateTerm_def (σSq_i α D : ℝ) :
    pbaRateTerm σSq_i α D = Real.log (σSq_i / D - (α - 1)) := rfl

/-- Single-coordinate reduced PBA Lagrangian term `D + μ * log (σ² / D - (α - 1))`, matching
`(1 / α)` times the diagonal Lagrangian term with `α = γ * noiseVar` and `μ = lam / (2 * α)`. -/
noncomputable def pbaReducedTerm (σSq_i α μ D : ℝ) : ℝ :=
  D + μ * pbaRateTerm σSq_i α D

/-- Definitional unfolding of `pbaReducedTerm`. -/
theorem pbaReducedTerm_def (σSq_i α μ D : ℝ) :
    pbaReducedTerm σSq_i α μ D = D + μ * pbaRateTerm σSq_i α D := rfl

/-- Reduced PBA Lagrangian objective `∑ i, (D_i + μ * log (σ_i² / D_i - (α - 1)))`. -/
noncomputable def pbaReducedObj {d : ℕ} (σSq : Fin d → ℝ) (α μ : ℝ) (D : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, pbaReducedTerm (σSq i) α μ (D i)

/-- Definitional unfolding of `pbaReducedObj`. -/
theorem pbaReducedObj_def {d : ℕ} (σSq : Fin d → ℝ) (α μ : ℝ) (D : Fin d → ℝ) :
    pbaReducedObj σSq α μ D = ∑ i : Fin d, pbaReducedTerm (σSq i) α μ (D i) := rfl

/-- Reduced distortion `D_i = σ_i² / (γ * noiseVar + γ * s_i² * σ_i²)` associated to scaling
`s_i`. -/
noncomputable def pbaDistortionOfScaling (σSq_i noiseVar γ s_i : ℝ) : ℝ :=
  σSq_i / (γ * noiseVar + γ * s_i ^ 2 * σSq_i)

/-- Definitional unfolding of `pbaDistortionOfScaling`. -/
theorem pbaDistortionOfScaling_def (σSq_i noiseVar γ s_i : ℝ) :
    pbaDistortionOfScaling σSq_i noiseVar γ s_i =
      σSq_i / (γ * noiseVar + γ * s_i ^ 2 * σSq_i) := rfl

/-- Inverse scaling `s_i = √(((σ_i² / D_i) - γ * noiseVar) / (γ * σ_i²))` recovering `s_i` from
a feasible distortion `D_i ∈ (0, σ_i² / (γ * noiseVar)]`. -/
noncomputable def pbaScalingOfDistortion (σSq_i noiseVar γ D_i : ℝ) : ℝ :=
  Real.sqrt ((σSq_i / D_i - γ * noiseVar) / (γ * σSq_i))

/-- Definitional unfolding of `pbaScalingOfDistortion`. -/
theorem pbaScalingOfDistortion_def (σSq_i noiseVar γ D_i : ℝ) :
    pbaScalingOfDistortion σSq_i noiseVar γ D_i =
      Real.sqrt ((σSq_i / D_i - γ * noiseVar) / (γ * σSq_i)) := rfl

/-- `pbaDistortionOfScaling` always lies in `Set.Ioc 0 (σSq_i / (γ * noiseVar))`. -/
theorem pbaDistortionOfScaling_mem_Ioc {σSq_i noiseVar γ : ℝ} (hσSq : 0 < σSq_i)
    (hσ : 0 < noiseVar) (hγ : 0 < γ) (s_i : ℝ) :
    pbaDistortionOfScaling σSq_i noiseVar γ s_i ∈ Set.Ioc 0 (σSq_i / (γ * noiseVar)) := by
  have hden : 0 < γ * noiseVar + γ * s_i ^ 2 * σSq_i := by positivity
  refine ⟨div_pos hσSq hden, ?_⟩
  exact div_le_div_of_nonneg_left hσSq.le (mul_pos hγ hσ)
    (le_add_of_nonneg_right (by positivity))

/-- Recovering `s_i²` from `pbaScalingOfDistortion` on `Set.Ioc 0 (σSq_i / (γ * noiseVar))`. -/
theorem pbaScalingOfDistortion_sq {σSq_i noiseVar γ D_i : ℝ} (hσSq : 0 < σSq_i)
    (hσ : 0 < noiseVar) (hγ : 0 < γ) (hD_pos : 0 < D_i) (hD_le : D_i ≤ σSq_i / (γ * noiseVar)) :
    pbaScalingOfDistortion σSq_i noiseVar γ D_i ^ 2 =
      (σSq_i / D_i - γ * noiseVar) / (γ * σSq_i) := by
  rw [pbaScalingOfDistortion_def, Real.sq_sqrt]
  refine div_nonneg (sub_nonneg.mpr ?_) (mul_pos hγ hσSq).le
  exact (le_div_iff₀ hD_pos).mpr (by
    calc γ * noiseVar * D_i
        ≤ γ * noiseVar * (σSq_i / (γ * noiseVar)) :=
          mul_le_mul_of_nonneg_left hD_le (mul_pos hγ hσ).le
      _ = σSq_i := mul_div_cancel₀ _ (mul_pos hγ hσ).ne')

/-- Round-trip identity `pbaDistortionOfScaling ... (pbaScalingOfDistortion ...) = D_i`. -/
theorem pbaDistortionOfScaling_pbaScalingOfDistortion {σSq_i noiseVar γ D_i : ℝ}
    (hσSq : 0 < σSq_i) (hσ : 0 < noiseVar) (hγ : 0 < γ) (hD_pos : 0 < D_i)
    (hD_le : D_i ≤ σSq_i / (γ * noiseVar)) :
    pbaDistortionOfScaling σSq_i noiseVar γ (pbaScalingOfDistortion σSq_i noiseVar γ D_i) =
      D_i := by
  rw [pbaDistortionOfScaling_def, pbaScalingOfDistortion_sq hσSq hσ hγ hD_pos hD_le]
  have h1 : γ * noiseVar + γ * ((σSq_i / D_i - γ * noiseVar) / (γ * σSq_i)) * σSq_i =
      σSq_i / D_i := by
    field_simp [hγ.ne', hσSq.ne', hD_pos.ne']
    ring
  rw [h1]
  field_simp [hσSq.ne', hD_pos.ne']

/-- Exact equivalence `pbaDiagLagrangian = α * pbaReducedObj` under `D_i = pbaDistortionOfScaling`.
-/
theorem pbaDiagLagrangian_eq_mul_pbaReducedObj {d : ℕ} {σSq : Fin d → ℝ}
    (hσSq : ∀ i, 0 < σSq i) {noiseVar γ : ℝ} (hσ : 0 < noiseVar) (hγ : 0 < γ) (lam : ℝ)
    (s : Fin d → ℝ) :
    let α := γ * noiseVar
    let D := fun i ↦ pbaDistortionOfScaling (σSq i) noiseVar γ (s i)
    pbaDiagLagrangian σSq noiseVar γ lam s =
      α * pbaReducedObj σSq α (lam / (2 * α)) D := by
  intro α D
  rw [pbaDiagLagrangian_def, diagMmseObj_def, pbaRate_def, pbaReducedObj_def, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pbaReducedTerm_def, pbaRateTerm_def, pbaRateFn_def]
  have hσi_pos : 0 < σSq i := hσSq i
  have hden : 0 < noiseVar + s i ^ 2 * σSq i := by positivity
  have hdenα : 0 < γ * noiseVar + γ * s i ^ 2 * σSq i := by positivity
  have hD_term : α * D i = noiseVar * σSq i / (noiseVar + s i ^ 2 * σSq i) := by
    dsimp only [α, D, pbaDistortionOfScaling]
    field_simp [hγ.ne', hden.ne', hdenα.ne']
  have hR_term : σSq i / D i - (α - 1) = γ * (s i ^ 2 * σSq i) + 1 := by
    dsimp only [α, D, pbaDistortionOfScaling]
    field_simp [hσi_pos.ne', hdenα.ne']
    ring
  rw [hR_term]
  have hα0 : α ≠ 0 := (mul_pos hγ hσ).ne'
  calc noiseVar * σSq i / (noiseVar + s i ^ 2 * σSq i) +
        lam * ((1 / 2 : ℝ) * Real.log (γ * (s i ^ 2 * σSq i) + 1))
      = α * D i + α * (lam / (2 * α) * Real.log (γ * (s i ^ 2 * σSq i) + 1)) := by
          rw [hD_term]; field_simp [hα0]
    _ = α * (D i + lam / (2 * α) * Real.log (γ * (s i ^ 2 * σSq i) + 1)) := by ring

/-- Evaluating `pbaDiagLagrangian` at `s_i = pbaScalingOfDistortion ... D_i` recovers
`α * pbaReducedObj σSq α (lam / (2 * α)) D`. -/
theorem pbaDiagLagrangian_pbaScalingOfDistortion {d : ℕ} {σSq : Fin d → ℝ}
    (hσSq : ∀ i, 0 < σSq i) {noiseVar γ : ℝ} (hσ : 0 < noiseVar) (hγ : 0 < γ) (lam : ℝ)
    {D : Fin d → ℝ} (hD : ∀ i, D i ∈ Set.Ioc 0 (σSq i / (γ * noiseVar))) :
    pbaDiagLagrangian σSq noiseVar γ lam
        (fun i ↦ pbaScalingOfDistortion (σSq i) noiseVar γ (D i)) =
      (γ * noiseVar) * pbaReducedObj σSq (γ * noiseVar) (lam / (2 * (γ * noiseVar))) D := by
  have h := pbaDiagLagrangian_eq_mul_pbaReducedObj hσSq hσ hγ lam
    (fun i ↦ pbaScalingOfDistortion (σSq i) noiseVar γ (D i))
  have hDeq : (fun i ↦ pbaDistortionOfScaling (σSq i) noiseVar γ
      (pbaScalingOfDistortion (σSq i) noiseVar γ (D i))) = D := funext fun i ↦
    pbaDistortionOfScaling_pbaScalingOfDistortion (hσSq i) hσ hγ (hD i).1 (hD i).2
  simpa only [hDeq] using h

end PBALagrangianAndReduction

section NormIncreasingLemma

/-- Two-coordinate ratio exchange inequality: if `σ_2 ≤ σ_1` and `0 < x_2 ≤ x_1`, then
`σ_1 / x_1 + σ_2 / x_2 ≤ σ_1 / x_2 + σ_2 / x_1`. -/
theorem two_coord_ratio_exchange {σ1 σ2 x1 x2 : ℝ} (hσ : σ2 ≤ σ1) (hx2 : 0 < x2)
    (hx : x2 ≤ x1) :
    σ1 / x1 + σ2 / x2 ≤ σ1 / x2 + σ2 / x1 := by
  have hx1 : 0 < x1 := lt_of_lt_of_le hx2 hx
  rw [← sub_nonneg]
  have hid : σ1 / x2 + σ2 / x1 - (σ1 / x1 + σ2 / x2) =
      (σ1 - σ2) * (x1 - x2) / (x1 * x2) := by
    field_simp [hx1.ne', hx2.ne']
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr hx)) (mul_pos hx1 hx2).le

private lemma prefix_sum_le_perm_of_monotone {d : ℕ} {g : Fin d → ℝ} (hg : Monotone g)
    (π : Equiv.Perm (Fin d)) (r : ℕ) (hr : r ≤ d) :
    ∑ i : Fin r, g ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ ≤
      ∑ i : Fin r, g (π ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) := by
  let A : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.1 < r
  let B : Finset (Fin d) := A.image π
  have hA_sum : ∑ i : Fin r, g ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = ∑ i ∈ A, g i :=
    Finset.sum_bij (fun i _ ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ : Fin d))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hB_sum : ∑ i : Fin r, g (π ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) = ∑ j ∈ B, g j := by
    rw [Finset.sum_image (fun x _ y _ h ↦ π.injective h)]
    exact Finset.sum_bij (fun i _ ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ : Fin d))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hA_sum, hB_sum]
  have hcard_eq : A.card = B.card :=
    (Finset.card_image_of_injective A π.injective).symm
  have hdiff_card : (A \ B).card = (B \ A).card := by
    have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    linarith
  have hsA : A \ (A ∩ B) = A \ B := by ext x; simp
  have hsB : B \ (A ∩ B) = B \ A := by ext x; simp
  have hsplitA : ∑ i ∈ A, g i = (∑ i ∈ A \ B, g i) + ∑ i ∈ A ∩ B, g i := by
    rw [← hsA, Finset.sum_sdiff Finset.inter_subset_left]
  have hsplitB : ∑ j ∈ B, g j = (∑ j ∈ B \ A, g j) + ∑ j ∈ A ∩ B, g j := by
    rw [← hsB, Finset.sum_sdiff Finset.inter_subset_right]
  rw [hsplitA, hsplitB]
  refine add_le_add ?_ le_rfl
  by_cases hne : (A \ B).Nonempty
  · have hr_lt : r ≤ d := hr
    by_cases hfull : r = d
    · subst hfull
      have hA_univ : A = Finset.univ := by ext i; simp [A]
      have hB_univ : B = Finset.univ := by
        ext j
        simp only [B, hA_univ, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨π.symm j, π.apply_symm_apply j⟩⟩
      rw [hA_univ, hB_univ]
    · have hrd : r < d := lt_of_le_of_ne hr_lt hfull
      let mid : Fin d := ⟨r, hrd⟩
      have hA_le : ∀ a ∈ A \ B, g a ≤ g mid := fun a ha ↦ by
        have haA : a.1 < r := (Finset.mem_filter.mp (Finset.sdiff_subset ha)).2
        exact hg (Fin.le_iff_val_le_val.mpr haA.le)
      have hB_ge : ∀ b ∈ B \ A, g mid ≤ g b := fun b hb ↦ by
        have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
        have hbge : r ≤ b.1 :=
          not_lt.mp fun h ↦ hbA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact hg (Fin.le_iff_val_le_val.mpr hbge)
      calc ∑ a ∈ A \ B, g a
          ≤ ∑ _a ∈ A \ B, g mid := Finset.sum_le_sum hA_le
        _ = ((A \ B).card : ℝ) * g mid := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((B \ A).card : ℝ) * g mid := by rw [hdiff_card]
        _ = ∑ _b ∈ B \ A, g mid := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ B \ A, g b := Finset.sum_le_sum hB_ge
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hneB : B \ A = ∅ :=
      Finset.card_eq_zero.mp (hdiff_card.symm.trans (Finset.card_eq_zero.mpr hne))
    rw [hne, hneB]

/-- **Rearrangement inequality for `∑ σ_i² / x_i`**: for nonincreasing nonnegative `σSq` and
positive `x`, replacing `x` by `decSort x` does not increase `∑ i, σSq i / x i`. -/
theorem sum_div_decSort_le {d : ℕ} {σSq x : Fin d → ℝ} (hanti : Antitone σSq)
    (hσ_nn : ∀ i, 0 ≤ σSq i) (hx_pos : ∀ i, 0 < x i) :
    ∑ i : Fin d, σSq i / decSort x i ≤ ∑ i : Fin d, σSq i / x i := by
  let τ : Equiv.Perm (Fin d) := Tuple.sortDesc x
  have hdec_eq : decSort x = x ∘ τ := decSort_eq_comp_sortDesc x
  have hdec_pos : ∀ i, 0 < decSort x i := fun i ↦ by rw [hdec_eq]; exact hx_pos _
  let g : Fin d → ℝ := fun i ↦ (decSort x i)⁻¹
  have hg_mono : Monotone g := fun i j hij ↦ by
    dsimp only [g]
    exact (inv_le_inv₀ (hdec_pos i) (hdec_pos j)).mpr (decSort_antitone x hij)
  have hpref : ∀ r : ℕ, ∀ hr : r ≤ d,
      ∑ i : Fin r, (-g (τ.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)) ≤
        ∑ i : Fin r, (-g ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) := by
    intro r hr
    simp only [Finset.sum_neg_distrib, neg_le_neg_iff]
    exact prefix_sum_le_perm_of_monotone hg_mono τ.symm r hr
  have habel := abel_sum_le (a := fun i ↦ -g (τ.symm i)) (b := fun i ↦ -g i) hanti hσ_nn hpref
  have hleft : ∑ i : Fin d, σSq i * (-g (τ.symm i)) = -∑ i : Fin d, σSq i / x i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : g (τ.symm i) = (x i)⁻¹ := by
      dsimp only [g]; rw [hdec_eq, Function.comp_apply, Equiv.apply_symm_apply]
    rw [hgi, mul_neg, ← div_eq_mul_inv]
  have hright : ∑ i : Fin d, σSq i * (-g i) = -∑ i : Fin d, σSq i / decSort x i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    rw [mul_neg, ← div_eq_mul_inv]
  rw [hleft, hright] at habel
  linarith

/-- **Rearrangement improvement step**: given antitone positive `σSq` and
`D : Fin d → ℝ` with `D i ∈ (0, σSq i / α]` (`1 < α`), sorting `x_i = σSq i / D_i` via
`decSort` yields `D' i := σSq i / decSort x i` remaining in `(0, σSq i / α]`, having antitone
`σSq i / D' i`, satisfying `∑ D' i ≤ ∑ D i`, preserving `∑ pbaRateTerm`, and decreasing
`pbaReducedObj`. -/
theorem lem_NORM_INC_step {d : ℕ} {σSq D : Fin d → ℝ} (hanti : Antitone σSq)
    (hσ_pos : ∀ i, 0 < σSq i) {α : ℝ} (hα : 1 < α) (μ : ℝ)
    (hD : ∀ i, D i ∈ Set.Ioc 0 (σSq i / α)) :
    let x := fun i ↦ σSq i / D i
    let D' := fun i ↦ σSq i / decSort x i
    (∀ i, D' i ∈ Set.Ioc 0 (σSq i / α)) ∧
      Antitone (fun i ↦ σSq i / D' i) ∧
      ∑ i : Fin d, D' i ≤ ∑ i : Fin d, D i ∧
      ∑ i : Fin d, pbaRateTerm (σSq i) α (D' i) = ∑ i : Fin d, pbaRateTerm (σSq i) α (D i) ∧
      (0 ≤ μ → pbaReducedObj σSq α μ D' ≤ pbaReducedObj σSq α μ D) := by
  intro x D'
  let τ : Equiv.Perm (Fin d) := Tuple.sortDesc x
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hx_ge : ∀ i, α ≤ x i := fun i ↦
    (le_div_iff₀ (hD i).1).mpr (by
      calc α * D i ≤ α * (σSq i / α) := mul_le_mul_of_nonneg_left (hD i).2 hα_pos.le
        _ = σSq i := mul_div_cancel₀ _ hα_pos.ne')
  have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le hα_pos (hx_ge i)
  have hdec_eq : decSort x = x ∘ τ := decSort_eq_comp_sortDesc x
  have hdec_ge : ∀ i, α ≤ decSort x i := fun i ↦ by rw [hdec_eq]; exact hx_ge _
  have hdec_pos : ∀ i, 0 < decSort x i := fun i ↦ lt_of_lt_of_le hα_pos (hdec_ge i)
  have hD'_mem : ∀ i, D' i ∈ Set.Ioc 0 (σSq i / α) := fun i ↦ by
    refine ⟨div_pos (hσ_pos i) (hdec_pos i), ?_⟩
    exact div_le_div_of_nonneg_left (hσ_pos i).le hα_pos (hdec_ge i)
  have hratio_eq : ∀ i, σSq i / D' i = decSort x i := fun i ↦ by
    dsimp only [D']
    field_simp [(hσ_pos i).ne', (hdec_pos i).ne']
  have hanti_ratio : Antitone (fun i ↦ σSq i / D' i) := by
    simp_rw [hratio_eq]
    exact decSort_antitone x
  have hsum_D : ∑ i : Fin d, D' i ≤ ∑ i : Fin d, D i := by
    have hD_rew : (fun i ↦ σSq i / x i) = D := funext fun i ↦ by
      dsimp only [x]
      field_simp [(hσ_pos i).ne', (hD i).1.ne']
    simpa only [D', hD_rew] using sum_div_decSort_le hanti (fun i ↦ (hσ_pos i).le) hx_pos
  have hsum_R : ∑ i : Fin d, pbaRateTerm (σSq i) α (D' i) =
      ∑ i : Fin d, pbaRateTerm (σSq i) α (D i) := by
    simp only [pbaRateTerm_def, hratio_eq, hdec_eq, Function.comp_apply]
    exact Equiv.sum_comp τ (fun j ↦ Real.log (x j - (α - 1)))
  refine ⟨hD'_mem, hanti_ratio, hsum_D, hsum_R, fun hμ ↦ ?_⟩
  rw [pbaReducedObj_def, pbaReducedObj_def]
  simp only [pbaReducedTerm_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_R]
  linarith

/-- **Contiguity and ordering of optimal normalized variances**: whenever `D*` minimizes
`pbaReducedObj σSq α μ` over `∏ i, (0, σSq i / α]` (`1 < α`, `0 ≤ μ`, antitone positive `σSq`),
there exists an optimal `D**` such that `i ↦ σSq i / D** i` is antitone and
`F = {i | D** i < σSq i / α}` is the prefix `{i | i.1 < F.card}`. -/
theorem lem_NORM_INC {d : ℕ} {σSq Dstar : Fin d → ℝ} (hanti : Antitone σSq)
    (hσ_pos : ∀ i, 0 < σSq i) {α : ℝ} (hα : 1 < α) {μ : ℝ} (hμ : 0 ≤ μ)
    (hDstar_mem : ∀ i, Dstar i ∈ Set.Ioc 0 (σSq i / α))
    (hDstar_opt : ∀ D : Fin d → ℝ, (∀ i, D i ∈ Set.Ioc 0 (σSq i / α)) →
      pbaReducedObj σSq α μ Dstar ≤ pbaReducedObj σSq α μ D) :
    ∃ D : Fin d → ℝ,
      (∀ i, D i ∈ Set.Ioc 0 (σSq i / α)) ∧
      (∀ D' : Fin d → ℝ, (∀ i, D' i ∈ Set.Ioc 0 (σSq i / α)) →
        pbaReducedObj σSq α μ D ≤ pbaReducedObj σSq α μ D') ∧
      Antitone (fun i ↦ σSq i / D i) ∧
      (Finset.univ.filter fun i : Fin d ↦ D i < σSq i / α) =
        Finset.univ.filter fun i : Fin d ↦
          i.1 < (Finset.univ.filter fun j : Fin d ↦ D j < σSq j / α).card := by
  obtain ⟨hmem, hratio, _, _, hred⟩ := lem_NORM_INC_step hanti hσ_pos hα μ hDstar_mem
  set x := fun i ↦ σSq i / Dstar i
  set D := fun i ↦ σSq i / decSort x i
  have hopt : ∀ D' : Fin d → ℝ, (∀ i, D' i ∈ Set.Ioc 0 (σSq i / α)) →
      pbaReducedObj σSq α μ D ≤ pbaReducedObj σSq α μ D' := fun D' hD' ↦
    (hred hμ).trans (hDstar_opt D' hD')
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hanti_diff : Antitone (fun i ↦ σSq i / D i - α) :=
    fun _ _ hij ↦ sub_le_sub_right (hratio hij) α
  have hiff : ∀ i : Fin d, D i < σSq i / α ↔ 0 < σSq i / D i - α := fun i ↦ by
    rw [sub_pos, lt_div_iff₀ (hmem i).1, mul_comm, ← lt_div_iff₀ hα_pos]
  have hcard := antitone_pos_iff_lt_card hanti_diff
  have hfilt_eq : (Finset.univ.filter fun j : Fin d ↦ D j < σSq j / α) =
      Finset.univ.filter fun j : Fin d ↦ 0 < σSq j / D j - α := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff j]
  refine ⟨D, hmem, hopt, hratio, ?_⟩
  rw [hfilt_eq]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard i]

end NormIncreasingLemma

end Papers.arxiv_2106_02796
