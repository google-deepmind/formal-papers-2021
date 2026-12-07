module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08766.DiscreteTimeReversal
public import Papers.arxiv_2101_08766.GrassmannActions

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2101_08766.ExteriorWardHelpers
import Papers.arxiv_2101_08766.WitnessEvaluators

/-!
# Correlated White Noise Supersymmetries and Modified FDRs

Formalization of Section 6 (`arXiv:2101.08766v4`): correlated additive white noise with
symmetric invertible matrix $D$, $\mathrm{BRST}$ (Footnote 7), $\mathrm{PS}_{1,2}$, and
$\mathrm{PS}_{\mathrm{OM}}$ invariances, and discrete-time Berezin–Lebesgue modified
fluctuation-dissipation relations (Eqs. 29–30), under standard Lean axioms.

## Main declarations
* **Correlated SUSY & OM**: `correlatedForwardNoise`, `correlatedAdjointNoise`,
  `correlatedRevAdjointNoise`, Fréchet ops, Lagrangians (`correlatedSusyLagrangian`,
  `correlatedAdjointSusyLagrangian`, `correlatedFactorizedAdjointSusyLagrangian`,
  `correlatedOnsagerMachlupLagrangian`, `correlatedFactorizedAdjointOMLagrangian`), reversible
  limit, optimal responses, `correlatedBrstVariationSusyLagrangian_eq_zero`,
  `correlatedBrstVariationOnsagerMachlup_eq_zero`,
  `correlatedPs1VariationFactorizedAdjointSusy_eq_zero`,
  `correlatedPs2VariationFactorizedAdjointSusy_eq_zero`, and
  `correlatedPsOMVariationFactorizedAdjointOM_eq_zero`.
* **Berezin–Lebesgue FDRs & witnesses**: `correlated_modified_fdr_driving` (Eq. 29),
  `correlated_modified_fdr_potential` (Eq. 30), `correlated_causal_grassmann_correlator_eq_zero`,
  `correlated_modified_fdr_driving_of_causal`, `correlated_modified_fdr_potential_of_causal`,
  `correlated_schwinger_dyson_identity`, `correlated_modified_fdr_witness`,
  `correlated_ward_exterior_witness`, and `correlated_modified_fdr_stochastic_witness`.

## Source correspondence (`KPZ_symmetries_short_8.tex`)
* Correlated noise: Section "Correlated noise" (lines 1255–1399, Footnote 7, Eqs. 29–30).

## Formalization notes
None.
-/

public section

open ProbabilityTheory Matrix Superalgebra CliffordAlgebra MeasureTheory

namespace Papers.arxiv_2101_08766

/-! ### 1. Private superalgebra and matrix-inverse helpers -/
section PrivateCorrelatedHelpers
variable {ι : Type*} [Fintype ι] {A : Type*} [Ring A] [Algebra ℝ A]

private lemma sum_symm_mul_odd_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (C : ι → ι → ℝ) (hC : ∀ i j : ι, C i j = C j i) (ξ : ι → A) (hξ : ∀ i : ι, ξ i ∈ 𝒜 1) :
    ∑ i : ι, ∑ j : ι, algebraMap ℝ A (C i j) * (ξ i * ξ j) = 0 := by
  set S : A := ∑ i : ι, ∑ j : ι, algebraMap ℝ A (C i j) * (ξ i * ξ j)
  have hS : (2 : ℝ) • S = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    calc S = ∑ j, ∑ i, algebraMap ℝ A (C i j) * (ξ i * ξ j) := Finset.sum_comm
      _ = -S := by simp_rw [S, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [hC j i, odd_mul_odd_comm (hξ j) (hξ i), mul_neg]
  simpa [smul_smul] using congr_arg ((2 : ℝ)⁻¹ • ·) hS
private lemma sum_odd_hessian_second_var_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] (C : ι → ι → ℝ) (hC : ∀ j k : ι, C j k = C k j) (a : A)
    (ξ : ι → A) (hξ : ∀ i : ι, ξ i ∈ 𝒜 1) :
    (∑ j : ι, ∑ k : ι, (a * ξ k) * algebraMap ℝ A (C j k) * ξ j) = 0 := by
  rw [Finset.sum_comm, show (∑ k, ∑ j, (a * ξ k) * algebraMap ℝ A (C j k) * ξ j) =
      a * ∑ j, ∑ k, algebraMap ℝ A (C j k) * (ξ j * ξ k) from by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
      fun k _ ↦ by rw [mul_assoc a (ξ j), mul_assoc a, ← Algebra.commutes,
        mul_assoc (algebraMap ℝ A _), hC k j], sum_symm_mul_odd_eq_zero C hC ξ hξ, mul_zero]
private lemma factorized_second_var_zero {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (C : ι → ι → ℝ) (hC : ∀ j m : ι, C j m = C m j) (F : ι → ℝ) (a p : A) (bar : ι → A)
    (hbar : ∀ j : ι, bar j ∈ 𝒜 1) : p * (-0 + ((∑ j : ι, (∑ m : ι, (a * bar m) *
      algebraMap ℝ A (C j m)) * bar j) + ∑ j : ι, algebraMap ℝ A (F j) * 0)) = 0 := by
  simp [Finset.sum_mul, sum_odd_hessian_second_var_eq_zero C hC a bar hbar]
private lemma sum_transpose_odd_eq_neg {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (M : ι → ι → ℝ) (ψ psiBar : ι → A) (hψ : ∀ i : ι, ψ i ∈ 𝒜 1)
    (hpsiBar : ∀ i : ι, psiBar i ∈ 𝒜 1) :
    ∑ i : ι, psiBar i * ∑ j : ι, M i j • ψ j = -∑ i : ι, ψ i * ∑ j : ι, M j i • psiBar j := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, Algebra.smul_def,
    Algebra.commutes, ← mul_assoc, odd_mul_odd_comm (hpsiBar j) (hψ i), neg_mul, mul_assoc,
    Algebra.commutes]
private lemma inv_isSymm_of_isSymm [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    (hD_det : IsUnit D.det) : D⁻¹.IsSymm := calc (D⁻¹)ᵀ
  _ = (D⁻¹)ᵀ * (D * D⁻¹) := by rw [Matrix.mul_nonsing_inv D hD_det, Matrix.mul_one]
  _ = ((D⁻¹)ᵀ * Dᵀ) * D⁻¹ := by rw [hD.eq, Matrix.mul_assoc]
  _ = D⁻¹ := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv D hD_det, Matrix.transpose_one,
      Matrix.one_mul]
private lemma sum_mul_inv_eq [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : IsUnit D.det) (i : ι)
    (v : ι → ℝ) : (∑ k : ι, D i k * ∑ j : ι, D⁻¹ k j * v j) = v i := by
  have h := congr_fun (Matrix.mulVec_mulVec v D D⁻¹) i
  rw [Matrix.mul_nonsing_inv D hD, Matrix.one_mulVec] at h
  simpa [Matrix.mulVec, dotProduct] using h
private lemma sum_inv_mul_eq [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : IsUnit D.det) (i : ι)
    (v : ι → ℝ) : (∑ k : ι, D⁻¹ i k * ∑ j : ι, D k j * v j) = v i := by
  have h := congr_fun (Matrix.mulVec_mulVec v D⁻¹ D) i
  rw [Matrix.nonsing_inv_mul D hD, Matrix.one_mulVec] at h
  simpa [Matrix.mulVec, dotProduct] using h
private lemma dot_alg_symm_left_swap (M : Matrix ι ι ℝ) (hM : M.IsSymm) (u : ι → ℝ) (v : ι → A) :
    (∑ i : ι, algebraMap ℝ A (u i) * ∑ j : ι, algebraMap ℝ A (M i j) * v j) =
      ∑ j : ι, algebraMap ℝ A (∑ i : ι, M j i * u i) * v j := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [map_sum, map_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hM.apply j i, ← mul_assoc, ← map_mul, mul_comm (u i) (M j i), map_mul]
private lemma dot_alg_inv_right [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    (hD_det : IsUnit D.det) (Y : ι → A) (w : ι → ℝ) :
    (∑ i : ι, (∑ k : ι, algebraMap ℝ A (D⁻¹ i k) * Y k) * algebraMap ℝ A (w i)) =
      ∑ k : ι, algebraMap ℝ A (∑ i : ι, D⁻¹ k i * w i) * Y k := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [map_sum, map_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(inv_isSymm_of_isSymm hD hD_det).apply k i, mul_assoc (algebraMap ℝ A _),
      ← Algebra.commutes (w i) (Y k), ← mul_assoc, ← map_mul]
private lemma dot_inv_D_mul_D [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    (hD_det : IsUnit D.det) (u : ι → A) (w : ι → ℝ) :
    (∑ i : ι, (∑ k : ι, algebraMap ℝ A (D⁻¹ i k) * u k) *
      algebraMap ℝ A (∑ l : ι, D i l * w l)) = ∑ k : ι, algebraMap ℝ A (w k) * u k := by
  rw [dot_alg_inv_right hD hD_det]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [sum_inv_mul_eq hD_det]
private lemma sum_epsT_bar_mul (eps : A) (T : ℝ) (f : ι → ℝ) (bar : ι → A) :
    (∑ j : ι, (eps * algebraMap ℝ A T * bar j) * algebraMap ℝ A (f j)) =
      (eps * algebraMap ℝ A T) * ∑ j : ι, algebraMap ℝ A (f j) * bar j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_assoc (_ * _), Algebra.commutes]
private lemma invT_cancel_left {T : ℝ} (hT : T ≠ 0) (r : ℝ) (eps X : A) :
    algebraMap ℝ A (1 / T) * ((eps * algebraMap ℝ A T * X) * algebraMap ℝ A r) =
      eps * (algebraMap ℝ A r * X) := by
  rw [← mul_assoc (algebraMap ℝ A (1 / T)), ← mul_assoc (algebraMap ℝ A (1 / T)),
    ← mul_assoc (algebraMap ℝ A (1 / T)), Algebra.commutes (1 / T) eps, mul_assoc eps
    (algebraMap ℝ A (1 / T)), ← map_mul, one_div_mul_cancel hT, map_one, mul_one, mul_assoc eps,
    ← Algebra.commutes r]
private lemma coordPartial_correlatedLangevinDrift [DecidableEq ι] (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i j : ι)
    (hH : ∀ k : ι, DifferentiableAt ℝ (fun u ↦ coordPartial k H (Function.update x j u)) (x j))
    (hg : ∀ k : ι, DifferentiableAt ℝ (fun u ↦ g (Function.update x j u) k) (x j)) :
    coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i) x = ∑ k : ι, D i k *
      (-coordPartial j (coordPartial k H) x + coordPartial j (fun y ↦ g y k) x) := by
  rw [show (fun y ↦ correlatedLangevinDrift D H g y i) = fun y ↦ ∑ k, D i k *
      (-coordPartial k H y + g y k) from funext fun y ↦ correlatedLangevinDrift_apply D H g y i,
    coordPartial_finset_sum_at Finset.univ j fun k _ ↦ ((hH k).neg.fun_add (hg k)).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coordPartial_const_mul_at, coordPartial_add_at j (hH k).neg (hg k), coordPartial_neg_at]
end PrivateCorrelatedHelpers

/-! ### 2. Correlated-noise noises, Fréchet operators, Lagrangians, and reductions -/
section CorrelatedFormalism
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Correlated forward Langevin noise
$\eta_i[h](t) = \dot{h}_i(t) - \sum_j D_{ij}(-\partial_j \mathcal{H}[h(t)] + g_j[h(t)])$. -/
noncomputable def correlatedForwardNoise (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  hDot t i - correlatedLangevinDrift D H g (h t) i
theorem correlatedForwardNoise_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    correlatedForwardNoise D H g = fun h hDot t i ↦
    hDot t i - correlatedLangevinDrift D H g (h t) i := (rfl)
@[simp, grind =] theorem correlatedForwardNoise_apply (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    correlatedForwardNoise D H g h hDot t i = hDot t i - correlatedLangevinDrift D H g (h t) i :=
  (rfl)

/-- Correlated adjoint Langevin noise $\tilde{\eta}_i[h](t) =
\dot{h}_i(t) + \sum_j D_{ij}(\partial_j \mathcal{H}[h(t)] + g_j[h(t)])$. -/
noncomputable def correlatedAdjointNoise (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  hDot t i + ∑ j : ι, D i j * (coordPartial j H (h t) + g (h t) j)
theorem correlatedAdjointNoise_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    correlatedAdjointNoise D H g = fun h hDot t i ↦
    hDot t i + ∑ j : ι, D i j * (coordPartial j H (h t) + g (h t) j) := (rfl)
@[simp, grind =] theorem correlatedAdjointNoise_apply (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    correlatedAdjointNoise D H g h hDot t i =
    hDot t i + ∑ j : ι, D i j * (coordPartial j H (h t) + g (h t) j) := (rfl)

/-- Correlated time-reversed adjoint noise
$\bar{\eta}_i[h](t) = -\dot{h}_i(t) + \sum_j D_{ij}(\partial_j \mathcal{H}[h(t)] + g_j[h(t)])$. -/
noncomputable def correlatedRevAdjointNoise (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  -hDot t i + ∑ j : ι, D i j * (coordPartial j H (h t) + g (h t) j)
theorem correlatedRevAdjointNoise_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    correlatedRevAdjointNoise D H g = fun h hDot t i ↦
    -hDot t i + ∑ j : ι, D i j * (coordPartial j H (h t) + g (h t) j) := (rfl)
@[simp, grind =] theorem correlatedRevAdjointNoise_apply (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    correlatedRevAdjointNoise D H g h hDot t i =
    -hDot t i + ∑ j : ι, D i j * (coordPartial j H (h t) + g (h t) j) := (rfl)

/-- Symmetric combination $\frac{1}{2}(\eta_i + \bar{\eta}_i) =
\sum_j D_{ij}\partial_j\mathcal{H}$. -/
theorem correlatedForwardNoise_add_revAdjointNoise_div_two (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    (correlatedForwardNoise D H g h hDot t i + correlatedRevAdjointNoise D H g h hDot t i) / 2 =
      ∑ j : ι, D i j * coordPartial j H (h t) := by
  simp only [correlatedForwardNoise_apply, correlatedRevAdjointNoise_apply,
    correlatedLangevinDrift_apply, mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]; ring

/-- Antisymmetric combination $\frac{1}{2}(\eta_i - \bar{\eta}_i) = \dot{h}_i - (Dg)_i$. -/
theorem correlatedForwardNoise_sub_revAdjointNoise_div_two (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    (correlatedForwardNoise D H g h hDot t i - correlatedRevAdjointNoise D H g h hDot t i) / 2 =
      hDot t i - ∑ j : ι, D i j * g (h t) j := by
  simp only [correlatedForwardNoise_apply, correlatedRevAdjointNoise_apply,
    correlatedLangevinDrift_apply, mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]; ring

/-- Difference between correlated forward and adjoint noises:
$\eta_i[h](t) - \tilde{\eta}_i[h](t) = -2\sum_j D_{ij} g_j[h(t)]$. -/
theorem correlatedForwardNoise_sub_adjointNoise (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    correlatedForwardNoise D H g h hDot t i - correlatedAdjointNoise D H g h hDot t i =
      -2 * ∑ j : ι, D i j * g (h t) j := by
  simp only [correlatedForwardNoise_apply, correlatedAdjointNoise_apply,
    correlatedLangevinDrift_apply, mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]; ring

section CorrelatedOperatorsAndLagrangians
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Correlated forward Fréchet derivative operator acting on Grassmann fields $\Psi$. -/
noncomputable def correlatedForwardFrechetOp (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ) (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι) : A :=
  ψDot t i - ∑ j : ι, coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i) (h t) • ψ t j
theorem correlatedForwardFrechetOp_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) : correlatedForwardFrechetOp (A := A) D H g = fun h ψ ψDot t i ↦
  ψDot t i - ∑ j, coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i) (h t) • ψ t j :=
  (rfl)
@[simp, grind =] theorem correlatedForwardFrechetOp_apply (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ) (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι) :
    correlatedForwardFrechetOp D H g h ψ ψDot t i = ψDot t i - ∑ j : ι,
    coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i) (h t) • ψ t j := (rfl)

/-- Correlated adjoint-transpose Fréchet operator $(\tilde{\eta}_i'^\dagger \Psi)(t) =
\dot{\Psi}_i(t) + \sum_{j,k} D_{jk}(\partial_i\partial_k\mathcal{H} +
\partial_i g_k)\Psi_j(t)$. -/
noncomputable def correlatedAdjointTransposeFrechetOp (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ) (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι) : A :=
  ψDot t i + ∑ j : ι, (∑ k : ι, D j k *
    (coordPartial i (coordPartial k H) (h t) + coordPartial i (fun y ↦ g y k) (h t))) • ψ t j
theorem correlatedAdjointTransposeFrechetOp_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) :
    correlatedAdjointTransposeFrechetOp (A := A) D H g = fun h ψ ψDot t i ↦ ψDot t i + ∑ j : ι,
    (∑ k : ι, D j k * (coordPartial i (coordPartial k H) (h t) +
    coordPartial i (fun y ↦ g y k) (h t))) • ψ t j := (rfl)
@[simp, grind =] theorem correlatedAdjointTransposeFrechetOp_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ) (ψ ψDot : ℝ → ι → A) (t : ℝ)
    (i : ι) : correlatedAdjointTransposeFrechetOp D H g h ψ ψDot t i = ψDot t i + ∑ j : ι,
    (∑ k : ι, D j k * (coordPartial i (coordPartial k H) (h t) +
    coordPartial i (fun y ↦ g y k) (h t))) • ψ t j := (rfl)

/-- Correlated time-reversed adjoint Fréchet operator $(\bar{\eta}_i' \bar{\Psi})(t) =
-\dot{\bar{\Psi}}_i(t) + \sum_{j,k}
D_{ik}(\partial_j\partial_k\mathcal{H} + \partial_j g_k)\bar{\Psi}_j(t)$. -/
noncomputable def correlatedRevAdjointFrechetOp (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ) (psiBar psiBarDot : ℝ → ι → A) (t : ℝ) (i : ι) : A :=
  -psiBarDot t i + ∑ j : ι, (∑ k : ι, D i k * (coordPartial j (coordPartial k H) (h t) +
    coordPartial j (fun y ↦ g y k) (h t))) • psiBar t j
theorem correlatedRevAdjointFrechetOp_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) : correlatedRevAdjointFrechetOp (A := A) D H g = fun h psiBar psiBarDot
    t i ↦ -psiBarDot t i + ∑ j : ι, (∑ k : ι, D i k * (coordPartial j (coordPartial k H) (h t) +
    coordPartial j (fun y ↦ g y k) (h t))) • psiBar t j := (rfl)
@[simp, grind =] theorem correlatedRevAdjointFrechetOp_apply (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ) (psiBar psiBarDot : ℝ → ι → A) (t : ℝ) (i : ι) :
    correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i = -psiBarDot t i + ∑ j : ι,
    (∑ k : ι, D i k * (coordPartial j (coordPartial k H) (h t) +
    coordPartial j (fun y ↦ g y k) (h t))) • psiBar t j := (rfl)

/-- Grassmann transpose identity relating $\sum_i \bar{\Psi}_i \tilde{\eta}_i'^\dagger \Psi$ and
$-\sum_i \Psi_i \bar{\eta}_i' \bar{\Psi}$ in the correlated-noise setting. -/
theorem sum_psiBar_correlatedAdjointTransposeFrechetOp_eq_neg_sum_psi_revAdjointFrechetOp
    {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜] (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ) (ψ ψDot psiBar psiBarDot : ℝ → ι → A) (t : ℝ)
    (hψ : ∀ i : ι, ψ t i ∈ 𝒜 1) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hpsiBarDot : ∀ i : ι, psiBarDot t i ∈ 𝒜 1) :
    ∑ i : ι, psiBar t i * correlatedAdjointTransposeFrechetOp D H g h ψ ψDot t i =
      -(∑ i : ι, ψ t i * correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i) +
        ∑ i : ι, (psiBar t i * ψDot t i + psiBarDot t i * ψ t i) := by
  let M i j := ∑ k : ι, D j k *
    (coordPartial i (coordPartial k H) (h t) + coordPartial i (fun y ↦ g y k) (h t))
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [correlatedAdjointTransposeFrechetOp_apply, mul_add],
    Finset.sum_add_distrib, sum_transpose_odd_eq_neg M (ψ t) (psiBar t) hψ hpsiBar,
    Finset.sum_congr rfl (f := fun i ↦ ψ t i * correlatedRevAdjointFrechetOp D H g h psiBar
      psiBarDot t i) fun i _ ↦ by rw [correlatedRevAdjointFrechetOp_apply, mul_add, mul_neg,
        odd_mul_odd_comm (hψ i) (hpsiBarDot i), neg_neg],
    Finset.sum_add_distrib, Finset.sum_add_distrib]; abel

/-- Correlated MSRJD supersymmetric Lagrangian (Section 6, line 1270):
$\mathcal{L}_{\mathrm{SUSY}}(t) =
\sum_i (\hat{h}_i \eta_i - T \sum_j \hat{h}_i D_{ij} \hat{h}_j - \bar{\Psi}_i \eta_i' \Psi)$. -/
noncomputable def correlatedSusyLagrangian (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A)
    (t : ℝ) : A := ∑ i : ι, (algebraMap ℝ A (hHat t i * correlatedForwardNoise D H g h hDot t i -
  T * hHat t i * ∑ j : ι, D i j * hHat t j) -
  psiBar t i * correlatedForwardFrechetOp D H g h ψ ψDot t i)
theorem correlatedSusyLagrangian_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) : correlatedSusyLagrangian (A := A) D H g T = fun h hDot hHat ψ ψDot psiBar t ↦ ∑ i,
    (algebraMap ℝ A (hHat t i * correlatedForwardNoise D H g h hDot t i - T * hHat t i *
    ∑ j, D i j * hHat t j) - psiBar t i * correlatedForwardFrechetOp D H g h ψ ψDot t i) := (rfl)
@[simp, grind =] theorem correlatedSusyLagrangian_apply (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A)
    (t : ℝ) : correlatedSusyLagrangian D H g T h hDot hHat ψ ψDot psiBar t = ∑ i : ι,
    (algebraMap ℝ A (hHat t i * correlatedForwardNoise D H g h hDot t i - T * hHat t i *
    ∑ j, D i j * hHat t j) - psiBar t i * correlatedForwardFrechetOp D H g h ψ ψDot t i) := (rfl)

/-- Correlated adjoint supersymmetric Lagrangian (Section 6, line 1282):
$\mathcal{L}_{\mathrm{SUSY}}^\dagger(t) = \sum_i (\hat{h}_i \eta_i - T\hat{h}_i (D\hat{h})_i +
\frac{1}{T} g_i (D\nabla\mathcal{H})_i - \bar{\Psi}_i \tilde{\eta}_i'^\dagger \Psi)$. -/
noncomputable def correlatedAdjointSusyLagrangian (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A)
    (t : ℝ) : A := ∑ i : ι, (algebraMap ℝ A (hHat t i * correlatedForwardNoise D H g h hDot t i -
  T * hHat t i * ∑ j : ι, D i j * hHat t j + (1 / T) * g (h t) i * ∑ j : ι, D i j *
  coordPartial j H (h t)) - psiBar t i * correlatedAdjointTransposeFrechetOp D H g h ψ ψDot t i)
theorem correlatedAdjointSusyLagrangian_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedAdjointSusyLagrangian (A := A) D H g T = fun h hDot
    hHat ψ ψDot psiBar t ↦ ∑ i, (algebraMap ℝ A (hHat t i *
    correlatedForwardNoise D H g h hDot t i - T * hHat t i * ∑ j, D i j * hHat t j + (1 / T) *
    g (h t) i * ∑ j, D i j * coordPartial j H (h t)) -
    psiBar t i * correlatedAdjointTransposeFrechetOp D H g h ψ ψDot t i) := (rfl)
@[simp, grind =] theorem correlatedAdjointSusyLagrangian_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) :
    correlatedAdjointSusyLagrangian D H g T h hDot hHat ψ ψDot psiBar t = ∑ i : ι,
    (algebraMap ℝ A (hHat t i * correlatedForwardNoise D H g h hDot t i - T * hHat t i * ∑ j,
    D i j * hHat t j + (1 / T) * g (h t) i * ∑ j, D i j * coordPartial j H (h t)) -
    psiBar t i * correlatedAdjointTransposeFrechetOp D H g h ψ ψDot t i) := (rfl)

/-- Correlated boundary-shifted adjoint supersymmetric Lagrangian (Section 6, line 1297):
$\mathbb{L}_{\mathrm{SUSY}}^\dagger(t) = \sum_i (\hat{h}_i \eta_i - T\hat{h}_i (D\hat{h})_i -
\frac{1}{T}(\dot{h}_i - (Dg)_i)\partial_i \mathcal{H} + \Psi_i \bar{\eta}_i' \bar{\Psi})$. -/
noncomputable def correlatedFactorizedAdjointSusyLagrangian (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) : A := ∑ i : ι,
  (algebraMap ℝ A (hHat t i * correlatedForwardNoise D H g h hDot t i - T * hHat t i * ∑ j : ι,
    D i j * hHat t j - (1 / T) * (hDot t i - ∑ j : ι, D i j * g (h t) j) * coordPartial i H (h t))
    + ψ t i * correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i)
theorem correlatedFactorizedAdjointSusyLagrangian_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedFactorizedAdjointSusyLagrangian (A := A) D H g T =
    fun h hDot hHat ψ psiBar psiBarDot t ↦ ∑ i, (algebraMap ℝ A (hHat t i *
    correlatedForwardNoise D H g h hDot t i - T * hHat t i * ∑ j, D i j * hHat t j - (1 / T) *
    (hDot t i - ∑ j, D i j * g (h t) j) * coordPartial i H (h t)) + ψ t i *
    correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i) := (rfl)
@[simp, grind =] theorem correlatedFactorizedAdjointSusyLagrangian_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) :
    correlatedFactorizedAdjointSusyLagrangian D H g T h hDot hHat ψ psiBar psiBarDot t = ∑ i : ι,
    (algebraMap ℝ A (hHat t i * correlatedForwardNoise D H g h hDot t i - T * hHat t i * ∑ j,
    D i j * hHat t j - (1 / T) * (hDot t i - ∑ j, D i j * g (h t) j) * coordPartial i H (h t)) +
    ψ t i * correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i) := (rfl)

/-- Correlated Onsager–Machlup supersymmetric Lagrangian (Footnote 7, line 1319):
$\mathcal{L}_{\mathrm{OM}}(t) = \frac{1}{4T} \eta^T D^{-1} \eta - \bar{\Psi} \eta' \Psi$. -/
noncomputable def correlatedOnsagerMachlupLagrangian (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A)
    (t : ℝ) : A := ∑ i : ι, (algebraMap ℝ A (correlatedForwardNoise D H g h hDot t i *
  (∑ j : ι, D⁻¹ i j * correlatedForwardNoise D H g h hDot t j) / (4 * T)) -
  psiBar t i * correlatedForwardFrechetOp D H g h ψ ψDot t i)
theorem correlatedOnsagerMachlupLagrangian_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedOnsagerMachlupLagrangian (A := A) D H g T = fun h
    hDot ψ ψDot psiBar t ↦ ∑ i, (algebraMap ℝ A (correlatedForwardNoise D H g h hDot t i * (∑ j,
    D⁻¹ i j * correlatedForwardNoise D H g h hDot t j) / (4 * T)) - psiBar t i *
    correlatedForwardFrechetOp D H g h ψ ψDot t i) := (rfl)
@[simp, grind =] theorem correlatedOnsagerMachlupLagrangian_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) :
    correlatedOnsagerMachlupLagrangian D H g T h hDot ψ ψDot psiBar t = ∑ i : ι, (algebraMap ℝ A
    (correlatedForwardNoise D H g h hDot t i * (∑ j, D⁻¹ i j *
    correlatedForwardNoise D H g h hDot t j) / (4 * T)) - psiBar t i *
    correlatedForwardFrechetOp D H g h ψ ψDot t i) := (rfl)

/-- Correlated adjoint Onsager–Machlup supersymmetric Lagrangian (Footnote 7, line 1323):
$\mathbb{L}_{\mathrm{OM}}^\dagger(t) =
\frac{1}{4T} \bar{\eta}^T D^{-1} \bar{\eta} + \Psi \bar{\eta}' \bar{\Psi}$. -/
noncomputable def correlatedFactorizedAdjointOMLagrangian (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A)
    (t : ℝ) : A := ∑ i : ι, (algebraMap ℝ A (correlatedRevAdjointNoise D H g h hDot t i *
  (∑ j : ι, D⁻¹ i j * correlatedRevAdjointNoise D H g h hDot t j) / (4 * T)) +
  ψ t i * correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i)
theorem correlatedFactorizedAdjointOMLagrangian_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedFactorizedAdjointOMLagrangian (A := A) D H g T = fun
    h hDot ψ psiBar psiBarDot t ↦ ∑ i, (algebraMap ℝ A (correlatedRevAdjointNoise D H g h hDot t i
    * (∑ j, D⁻¹ i j * correlatedRevAdjointNoise D H g h hDot t j) / (4 * T)) + ψ t i *
    correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i) := (rfl)
@[simp, grind =] theorem correlatedFactorizedAdjointOMLagrangian_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) :
    correlatedFactorizedAdjointOMLagrangian D H g T h hDot ψ psiBar psiBarDot t = ∑ i : ι,
    (algebraMap ℝ A (correlatedRevAdjointNoise D H g h hDot t i * (∑ j, D⁻¹ i j *
    correlatedRevAdjointNoise D H g h hDot t j) / (4 * T)) + ψ t i *
    correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i) := (rfl)

/-- In the reversible limit $g = 0$, symmetric $D$ commuting with the Schwarz-symmetric
Hessian of $\mathcal{H}$ gives `correlatedSusyLagrangian = correlatedAdjointSusyLagrangian`. -/
theorem correlated_reversible_susyLagrangian_eq_adjoint {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {H : (ι → ℝ) → ℝ} (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ)
    (hH1 : ∀ j k : ι,
      DifferentiableAt ℝ (fun u : ℝ ↦ coordPartial k H (Function.update (h t) j u)) (h t j))
    (hSchwarz : ∀ i j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t))
    (hComm : D * Matrix.of (fun j k ↦ coordPartial j (coordPartial k H) (h t)) =
      Matrix.of (fun j k ↦ coordPartial j (coordPartial k H) (h t)) * D) :
    correlatedSusyLagrangian D H 0 T h hDot hHat ψ ψDot psiBar t =
      correlatedAdjointSusyLagrangian D H 0 T h hDot hHat ψ ψDot psiBar t := by
  simp only [correlatedSusyLagrangian_apply, correlatedAdjointSusyLagrangian_apply, Pi.zero_apply,
    mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
  simp only [correlatedForwardFrechetOp_apply, correlatedAdjointTransposeFrechetOp_apply,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [coordPartial_correlatedLangevinDrift D H 0 (h t) i j (hH1 j)
      (fun _ ↦ differentiableAt_const 0), Pi.zero_apply, coordPartial_const, add_zero, mul_neg,
    Finset.sum_neg_distrib, neg_smul, neg_neg]
  have hij := congr_fun (congr_fun hComm i) j
  simp only [Matrix.mul_apply, Matrix.of_apply] at hij
  congr 1; exact (Finset.sum_congr rfl fun k _ ↦ by rw [hSchwarz j k]).trans
    (hij.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hD.apply j k, mul_comm]))

private lemma correlated_opt_quad {D : Matrix ι ι ℝ} (hD_det : IsUnit D.det) {T : ℝ} (hT : T ≠ 0)
    (η : ι → ℝ) :
    (∑ i : ι, (((1 / (2 * T)) * ∑ j : ι, D⁻¹ i j * η j) * η i -
      T * ((1 / (2 * T)) * ∑ j : ι, D⁻¹ i j * η j) *
        ∑ j : ι, D i j * ((1 / (2 * T)) * ∑ k : ι, D⁻¹ j k * η k))) =
      (1 / (4 * T)) * ∑ i : ι, η i * ∑ j : ι, D⁻¹ i j * η j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (∑ j, D i j * ((1 / (2 * T)) * ∑ k, D⁻¹ j k * η k)) = (1 / (2 * T)) * η i from by
    rw [← sum_mul_inv_eq hD_det i η, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  field_simp [hT]; ring

/-- Optimal-response reduction from `correlatedSusyLagrangian` to
`correlatedOnsagerMachlupLagrangian` at $\hat{h}^{\mathrm{opt}} = \frac{1}{2T} D^{-1}\eta$. -/
theorem correlatedSusyLagrangian_optimal_response {D : Matrix ι ι ℝ} (hD_det : IsUnit D.det)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) {T : ℝ} (hT : T ≠ 0) (h hDot : ℝ → ι → ℝ)
    (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) :
    correlatedSusyLagrangian D H g T h hDot
        (fun s i ↦ (1 / (2 * T)) * ∑ j : ι, D⁻¹ i j * correlatedForwardNoise D H g h hDot s j)
        ψ ψDot psiBar t =
      correlatedOnsagerMachlupLagrangian D H g T h hDot ψ ψDot psiBar t := by
  simp only [correlatedSusyLagrangian_apply, correlatedOnsagerMachlupLagrangian_apply,
    Finset.sum_sub_distrib]
  congr 1; rw [← map_sum, ← map_sum, correlated_opt_quad hD_det hT, Finset.mul_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Optimal-response reduction from `correlatedFactorizedAdjointSusyLagrangian` to
`correlatedFactorizedAdjointOMLagrangian` at
$\hat{h}^{\mathrm{opt}} = \frac{1}{2T} D^{-1}\eta$. -/
theorem correlatedFactorizedAdjointSusyLagrangian_optimal_response {D : Matrix ι ι ℝ}
    (hD : D.IsSymm) (hD_det : IsUnit D.det) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) {T : ℝ}
    (hT : T ≠ 0) (h hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) :
    correlatedFactorizedAdjointSusyLagrangian D H g T h hDot
        (fun s i ↦ (1 / (2 * T)) * ∑ j : ι, D⁻¹ i j * correlatedForwardNoise D H g h hDot s j)
        ψ psiBar psiBarDot t =
      correlatedFactorizedAdjointOMLagrangian D H g T h hDot ψ psiBar psiBarDot t := by
  simp only [correlatedFactorizedAdjointSusyLagrangian_apply,
    correlatedFactorizedAdjointOMLagrangian_apply, Finset.sum_add_distrib]
  congr 1; rw [← map_sum, ← map_sum]; congr 1
  let u i := hDot t i - ∑ j, D i j * g (h t) j; let v i := coordPartial i H (h t)
  let a i := ∑ j, D i j * v j; let w i := ∑ j, D⁻¹ i j * u j
  have hη (i : ι) : correlatedForwardNoise D H g h hDot t i = a i + u i := by
    simp only [a, u, v, correlatedForwardNoise_apply, correlatedLangevinDrift_apply, mul_add,
      mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  have hηb (i : ι) : correlatedRevAdjointNoise D H g h hDot t i = a i - u i := by
    simp only [a, u, v, correlatedRevAdjointNoise_apply, mul_add, Finset.sum_add_distrib]; ring
  have hp (i : ι) : (∑ j, D⁻¹ i j * (a j + u j)) = v i + w i := by
    simp only [mul_add, Finset.sum_add_distrib, a, w, sum_inv_mul_eq hD_det]
  have hm (i : ι) : (∑ j, D⁻¹ i j * (a j - u j)) = v i - w i := by
    simp only [mul_sub, Finset.sum_sub_distrib, a, w, sum_inv_mul_eq hD_det]
  have haw : (∑ i, a i * w i) = ∑ i, u i * v i := by
    simp only [w, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sum_inv_mul_eq hD_det j v, Finset.mul_sum]; dsimp only [a]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(inv_isSymm_of_isSymm hD hD_det).apply j i]; ring
  have hS1 : (∑ i, correlatedForwardNoise D H g h hDot t i *
      ∑ j, D⁻¹ i j * correlatedForwardNoise D H g h hDot t j) -
      (∑ i, correlatedRevAdjointNoise D H g h hDot t i *
        ∑ j, D⁻¹ i j * correlatedRevAdjointNoise D H g h hDot t j) = 4 * ∑ i, u i * v i := by
    rw [← Finset.sum_sub_distrib]
    calc _ = ∑ i, (2 * (a i * w i) + 2 * (u i * v i)) := Finset.sum_congr rfl fun i _ ↦ by
          simp_rw [hη, hηb]; rw [hp i, hm i]; ring
      _ = 4 * ∑ i, u i * v i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, haw]; ring
  rw [Finset.sum_sub_distrib, correlated_opt_quad hD_det hT, eq_add_of_sub_eq hS1,
    ← Finset.sum_div]
  simp_rw [mul_assoc (1 / T), ← Finset.mul_sum]; field_simp [hT]; ring
end CorrelatedOperatorsAndLagrangians
end CorrelatedFormalism

/-! ### 3. Correlated-noise BRST, PS₁, PS₂, and PS_OM invariances -/
section CorrelatedSymmetries
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Ring A] [Algebra ℝ A]

/-- General first-order Grassmann variation of `correlatedSusyLagrangian`. -/
noncomputable def correlatedSusyLagrangianVariation (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar dh dhDot dhHat dψ dψDot dpsiBar : ℝ → ι → A) (t : ℝ) : A := ∑ i,
  (dhHat t i * algebraMap ℝ A (correlatedForwardNoise D H g h hDot t i) +
    algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i) (h t))) - algebraMap ℝ A T * (dhHat t i * algebraMap ℝ A
    (∑ j, D i j * hHat t j) + algebraMap ℝ A (hHat t i) * ∑ j, algebraMap ℝ A (D i j) *
    dhHat t j) - dpsiBar t i * correlatedForwardFrechetOp D H g h ψ ψDot t i - psiBar t i *
    (dψDot t i - ∑ j, ((∑ k, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i)) (h t))) * ψ t j + algebraMap ℝ A (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i) (h t)) * dψ t j)))
theorem correlatedSusyLagrangianVariation_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedSusyLagrangianVariation (A := A) D H g T = fun h
    hDot hHat ψ ψDot psiBar dh dhDot dhHat dψ dψDot dpsiBar t ↦ ∑ i, (dhHat t i * algebraMap ℝ A
    (correlatedForwardNoise D H g h hDot t i) + algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j,
    dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i) (h t))) -
    algebraMap ℝ A T * (dhHat t i * algebraMap ℝ A (∑ j, D i j * hHat t j) + algebraMap ℝ A
    (hHat t i) * ∑ j, algebraMap ℝ A (D i j) * dhHat t j) - dpsiBar t i *
    correlatedForwardFrechetOp D H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j, ((∑ k, dh t k
    * algebraMap ℝ A (coordPartial k (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i))
    (h t))) * ψ t j + algebraMap ℝ A (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i)
    (h t)) * dψ t j))) := (rfl)
@[simp, grind =] theorem correlatedSusyLagrangianVariation_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar dh dhDot dhHat dψ dψDot dpsiBar : ℝ → ι → A) (t : ℝ) :
    correlatedSusyLagrangianVariation D H g T h hDot hHat ψ ψDot psiBar dh dhDot dhHat dψ dψDot
      dpsiBar t = ∑ i, (dhHat t i * algebraMap ℝ A (correlatedForwardNoise D H g h hDot t i) +
    algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i) (h t))) - algebraMap ℝ A T * (dhHat t i * algebraMap ℝ A
    (∑ j, D i j * hHat t j) + algebraMap ℝ A (hHat t i) * ∑ j, algebraMap ℝ A (D i j) *
    dhHat t j) - dpsiBar t i * correlatedForwardFrechetOp D H g h ψ ψDot t i - psiBar t i *
    (dψDot t i - ∑ j, ((∑ k, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i)) (h t))) * ψ t j + algebraMap ℝ A (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i) (h t)) * dψ t j))) := (rfl)

/-- BRST variation ($\delta h_i = \varepsilon \Psi_i, \delta \hat{h}_i = 0,
\delta \bar{\Psi}_i = \varepsilon \hat{h}_i, \delta \Psi_i = 0$) of
`correlatedSusyLagrangian`. -/
noncomputable def correlatedBrstVariationSusyLagrangian (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A)
    (eps : A) (t : ℝ) : A := correlatedSusyLagrangianVariation D H g T h hDot hHat ψ ψDot psiBar
  (fun s i ↦ eps * ψ s i) (fun s i ↦ eps * ψDot s i) 0 0 0
  (fun s i ↦ eps * algebraMap ℝ A (hHat s i)) t
theorem correlatedBrstVariationSusyLagrangian_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedBrstVariationSusyLagrangian (A := A) D H g T =
    fun h hDot hHat ψ ψDot psiBar eps t ↦ correlatedSusyLagrangianVariation D H g T h hDot hHat ψ
    ψDot psiBar (fun s i ↦ eps * ψ s i) (fun s i ↦ eps * ψDot s i) 0 0 0
    (fun s i ↦ eps * algebraMap ℝ A (hHat s i)) t := (rfl)
@[simp, grind =] theorem correlatedBrstVariationSusyLagrangian_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) :
    correlatedBrstVariationSusyLagrangian D H g T h hDot hHat ψ ψDot psiBar eps t =
    correlatedSusyLagrangianVariation D H g T h hDot hHat ψ ψDot psiBar (fun s i ↦ eps * ψ s i)
    (fun s i ↦ eps * ψDot s i) 0 0 0 (fun s i ↦ eps * algebraMap ℝ A (hHat s i)) t := (rfl)

/-- Pointwise BRST supersymmetry invariance of `correlatedSusyLagrangian`
(Section 6, line 1270). -/
theorem correlatedBrstVariationSusyLagrangian_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ)
    (hψ : ∀ i : ι, ψ t i ∈ 𝒜 1) (hSchwarz : ∀ i j k : ι,
      coordPartial k (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i)) (h t) =
      coordPartial j (coordPartial k (fun y ↦ correlatedLangevinDrift D H g y i)) (h t)) :
    correlatedBrstVariationSusyLagrangian D H g T h hDot hHat ψ ψDot psiBar eps t = 0 := by
  rw [correlatedBrstVariationSusyLagrangian_apply, correlatedSusyLagrangianVariation_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h2 := sum_odd_hessian_second_var_eq_zero _ (fun j k ↦ hSchwarz i j k) eps (ψ t) hψ
  simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add, sub_zero, add_zero, Finset.sum_mul,
    Finset.sum_const_zero, h2, correlatedForwardFrechetOp_apply, Algebra.smul_def, mul_sub]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [Algebra.commutes (hHat t i) eps,
    mul_assoc (eps * algebraMap ℝ A (hHat t i)), ← Algebra.commutes _ (ψ t x), ← mul_assoc],
    Algebra.commutes (hHat t i) eps]; abel

/-- General first-order Grassmann variation of `correlatedOnsagerMachlupLagrangian`. -/
noncomputable def correlatedOnsagerMachlupLagrangianVariation (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ ψDot psiBar dh dhDot dψ dψDot dpsiBar : ℝ → ι → A) (t : ℝ) : A := ∑ i,
  (algebraMap ℝ A (1 / (4 * T)) * ((dhDot t i - ∑ j, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ correlatedLangevinDrift D H g y i) (h t))) * algebraMap ℝ A (∑ j, D⁻¹ i j *
    correlatedForwardNoise D H g h hDot t j) + algebraMap ℝ A (correlatedForwardNoise D H g h
    hDot t i) * ∑ j, algebraMap ℝ A (D⁻¹ i j) * (dhDot t j - ∑ k, dh t k * algebraMap ℝ A
    (coordPartial k (fun y ↦ correlatedLangevinDrift D H g y j) (h t)))) - dpsiBar t i *
    correlatedForwardFrechetOp D H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j, ((∑ k,
    dh t k * algebraMap ℝ A (coordPartial k (coordPartial j (fun y ↦ correlatedLangevinDrift D H g
    y i)) (h t))) * ψ t j + algebraMap ℝ A (coordPartial j (fun y ↦ correlatedLangevinDrift D H g
    y i) (h t)) * dψ t j)))
theorem correlatedOnsagerMachlupLagrangianVariation_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedOnsagerMachlupLagrangianVariation (A := A) D H g T =
    fun h hDot ψ ψDot psiBar dh dhDot dψ dψDot dpsiBar t ↦ ∑ i, (algebraMap ℝ A (1 / (4 * T)) *
    ((dhDot t i - ∑ j, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ correlatedLangevinDrift D
    H g y i) (h t))) * algebraMap ℝ A (∑ j, D⁻¹ i j * correlatedForwardNoise D H g h hDot t j) +
    algebraMap ℝ A (correlatedForwardNoise D H g h hDot t i) * ∑ j, algebraMap ℝ A (D⁻¹ i j) *
    (dhDot t j - ∑ k, dh t k * algebraMap ℝ A (coordPartial k (fun y ↦ correlatedLangevinDrift D H
    g y j) (h t)))) - dpsiBar t i * correlatedForwardFrechetOp D H g h ψ ψDot t i - psiBar t i *
    (dψDot t i - ∑ j, ((∑ k, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i)) (h t))) * ψ t j + algebraMap ℝ A (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i) (h t)) * dψ t j))) := (rfl)
@[simp, grind =] theorem correlatedOnsagerMachlupLagrangianVariation_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ ψDot psiBar dh dhDot dψ dψDot dpsiBar : ℝ → ι → A) (t : ℝ) :
    correlatedOnsagerMachlupLagrangianVariation D H g T h hDot ψ ψDot psiBar dh dhDot dψ dψDot
      dpsiBar t = ∑ i, (algebraMap ℝ A (1 / (4 * T)) * ((dhDot t i - ∑ j, dh t j * algebraMap ℝ A
    (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i) (h t))) * algebraMap ℝ A (∑ j,
    D⁻¹ i j * correlatedForwardNoise D H g h hDot t j) + algebraMap ℝ A (correlatedForwardNoise D H
    g h hDot t i) * ∑ j, algebraMap ℝ A (D⁻¹ i j) * (dhDot t j - ∑ k, dh t k * algebraMap ℝ A
    (coordPartial k (fun y ↦ correlatedLangevinDrift D H g y j) (h t)))) - dpsiBar t i *
    correlatedForwardFrechetOp D H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j, ((∑ k,
    dh t k * algebraMap ℝ A (coordPartial k (coordPartial j (fun y ↦ correlatedLangevinDrift D H g
    y i)) (h t))) * ψ t j + algebraMap ℝ A (coordPartial j (fun y ↦ correlatedLangevinDrift D H g
    y i) (h t)) * dψ t j))) := (rfl)

/-- Correlated BRST variation ($\delta h_i = \varepsilon \Psi_i$,
$\delta \bar{\Psi}_i = \frac{\varepsilon}{2T}(D^{-1}\eta)_i$, $\delta \Psi_i = 0$) of
`correlatedOnsagerMachlupLagrangian` (Footnote 7, line 1325). -/
noncomputable def correlatedBrstVariationOnsagerMachlup (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (eps : A)
    (t : ℝ) : A := correlatedOnsagerMachlupLagrangianVariation D H g T h hDot ψ ψDot psiBar
  (fun s i ↦ eps * ψ s i) (fun s i ↦ eps * ψDot s i) 0 0
  (fun s i ↦ eps * algebraMap ℝ A ((1 / (2 * T)) * ∑ j : ι,
    D⁻¹ i j * correlatedForwardNoise D H g h hDot s j)) t
theorem correlatedBrstVariationOnsagerMachlup_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedBrstVariationOnsagerMachlup (A := A) D H g T = fun h
    hDot ψ ψDot psiBar eps t ↦ correlatedOnsagerMachlupLagrangianVariation D H g T h hDot ψ ψDot
    psiBar (fun s i ↦ eps * ψ s i) (fun s i ↦ eps * ψDot s i) 0 0 (fun s i ↦ eps * algebraMap ℝ A
    ((1 / (2 * T)) * ∑ j, D⁻¹ i j * correlatedForwardNoise D H g h hDot s j)) t := (rfl)
@[simp, grind =] theorem correlatedBrstVariationOnsagerMachlup_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) :
    correlatedBrstVariationOnsagerMachlup D H g T h hDot ψ ψDot psiBar eps t =
    correlatedOnsagerMachlupLagrangianVariation D H g T h hDot ψ ψDot psiBar (fun s i ↦ eps * ψ s
    i) (fun s i ↦ eps * ψDot s i) 0 0 (fun s i ↦ eps * algebraMap ℝ A ((1 / (2 * T)) * ∑ j, D⁻¹
    i j * correlatedForwardNoise D H g h hDot s j)) t := (rfl)

/-- Pointwise BRST supersymmetry invariance of the correlated Onsager–Machlup Lagrangian
$\delta_{\mathrm{BRST}} \mathcal{L}_{\mathrm{OM}}^{(D)}(t) = 0$ (Footnote 7, line 1325). -/
theorem correlatedBrstVariationOnsagerMachlup_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {D : Matrix ι ι ℝ} (hD : D.IsSymm) (hD_det : IsUnit D.det)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) {T : ℝ} (hT : T ≠ 0) (h hDot : ℝ → ι → ℝ)
    (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) (hψ : ∀ i : ι, ψ t i ∈ 𝒜 1)
    (hSchwarz : ∀ i j k : ι,
      coordPartial k (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i)) (h t) =
      coordPartial j (coordPartial k (fun y ↦ correlatedLangevinDrift D H g y i)) (h t)) :
    correlatedBrstVariationOnsagerMachlup D H g T h hDot ψ ψDot psiBar eps t = 0 := by
  rw [correlatedBrstVariationOnsagerMachlup_apply,
    correlatedOnsagerMachlupLagrangianVariation_apply]
  let F i := correlatedForwardFrechetOp D H g h ψ ψDot t i
  let η i := correlatedForwardNoise D H g h hDot t i
  let Dinvη i := ∑ j, D⁻¹ i j * η j
  have hdη (i : ι) : eps * ψDot t i - ∑ j, (eps * ψ t j) * algebraMap ℝ A (coordPartial j
      (fun y ↦ correlatedLangevinDrift D H g y i) (h t)) = eps * F i := by
    simp only [F, correlatedForwardFrechetOp_apply, mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_assoc eps, Algebra.commutes]
  have h2nd (i : ι) := sum_odd_hessian_second_var_eq_zero _ (fun j k ↦ hSchwarz i j k) eps (ψ t) hψ
  simp only [Pi.zero_apply, mul_zero, add_zero, hdη, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hterm2 : (∑ i, algebraMap ℝ A (1 / (4 * T)) * (algebraMap ℝ A (η i) * ∑ j,
      algebraMap ℝ A (D⁻¹ i j) * (eps * F j))) = ∑ i, algebraMap ℝ A (1 / (4 * T)) *
      ((eps * F i) * algebraMap ℝ A (Dinvη i)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      dot_alg_symm_left_swap D⁻¹ (inv_isSymm_of_isSymm hD hD_det) η (fun j ↦ eps * F j)]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ Algebra.commutes (Dinvη i) (eps * F i))
  have hterm3 : (∑ i, psiBar t i * (0 - ∑ j, (∑ k, (eps * ψ t k) * algebraMap ℝ A (coordPartial k
      (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i)) (h t))) * ψ t j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp only [zero_sub, Finset.sum_mul, h2nd i, neg_zero, mul_zero]
  rw [hterm3, sub_zero, hterm2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← mul_add (algebraMap ℝ A (1 / (4 * T))), ← two_mul,
    ← mul_assoc (algebraMap ℝ A (1 / (4 * T))), show algebraMap ℝ A (1 / (4 * T)) * (2 : A) =
      algebraMap ℝ A ((1 / (2 * T)) : ℝ) from by
        rw [show (2 : A) = algebraMap ℝ A (2 : ℝ) from (map_ofNat (algebraMap ℝ A) 2).symm,
          ← map_mul]; congr 1; field_simp [hT]; norm_num,
    ← mul_assoc (algebraMap ℝ A (1 / (2 * T))),
    ← mul_assoc (algebraMap ℝ A (1 / (2 * T))) eps, Algebra.commutes (1 / (2 * T)) eps,
    mul_assoc eps, mul_assoc eps, mul_assoc (algebraMap ℝ A (1 / (2 * T))) (F i),
    ← Algebra.commutes (Dinvη i) (F i), ← mul_assoc (algebraMap ℝ A (1 / (2 * T))),
    ← map_mul, ← mul_assoc eps, sub_self]

/-- General first-order Grassmann variation of `correlatedFactorizedAdjointSusyLagrangian`. -/
noncomputable def correlatedFactorizedAdjointSusyLagrangianVariation (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot dh dhDot dhHat dψ dpsiBar dpsiBarDot : ℝ → ι → A) (t : ℝ) : A := ∑ i,
  (dhHat t i * algebraMap ℝ A (correlatedForwardNoise D H g h hDot t i) +
    algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦
    correlatedLangevinDrift D H g y i) (h t))) - algebraMap ℝ A T * (dhHat t i * algebraMap ℝ A
    (∑ j, D i j * hHat t j) + algebraMap ℝ A (hHat t i) * ∑ j, algebraMap ℝ A (D i j) *
    dhHat t j) - algebraMap ℝ A (1 / T) * ((dhDot t i - ∑ k, algebraMap ℝ A (D i k) * ∑ j,
    dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ g y k) (h t))) * algebraMap ℝ A (coordPartial
    i H (h t)) + algebraMap ℝ A (hDot t i - ∑ k, D i k * g (h t) k) * ∑ j, dh t j * algebraMap ℝ A
    (coordPartial j (coordPartial i H) (h t))) + dψ t i * correlatedRevAdjointFrechetOp D H g h
    psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i + ∑ j, ((∑ m, dh t m * algebraMap ℝ A
    (coordPartial m (fun y ↦ ∑ k, D i k * (coordPartial j (coordPartial k H) y + coordPartial j
    (fun z ↦ g z k) y)) (h t))) * psiBar t j + algebraMap ℝ A (∑ k, D i k * (coordPartial j
    (coordPartial k H) (h t) + coordPartial j (fun y ↦ g y k) (h t))) * dpsiBar t j)))
theorem correlatedFactorizedAdjointSusyLagrangianVariation_def (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    correlatedFactorizedAdjointSusyLagrangianVariation (A := A) D H g T = fun h hDot hHat ψ
    psiBar psiBarDot dh dhDot dhHat dψ dpsiBar dpsiBarDot t ↦ ∑ i, (dhHat t i * algebraMap ℝ A
    (correlatedForwardNoise D H g h hDot t i) + algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j,
    dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i) (h t))) -
    algebraMap ℝ A T * (dhHat t i * algebraMap ℝ A (∑ j, D i j * hHat t j) + algebraMap ℝ A
    (hHat t i) * ∑ j, algebraMap ℝ A (D i j) * dhHat t j) - algebraMap ℝ A (1 / T) * ((dhDot t i -
    ∑ k, algebraMap ℝ A (D i k) * ∑ j, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ g y k)
    (h t))) * algebraMap ℝ A (coordPartial i H (h t)) + algebraMap ℝ A (hDot t i - ∑ k, D i k *
    g (h t) k) * ∑ j, dh t j * algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) +
    dψ t i * correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i
    + ∑ j, ((∑ m, dh t m * algebraMap ℝ A (coordPartial m (fun y ↦ ∑ k, D i k * (coordPartial j
    (coordPartial k H) y + coordPartial j (fun z ↦ g z k) y)) (h t))) * psiBar t j +
    algebraMap ℝ A (∑ k, D i k * (coordPartial j (coordPartial k H) (h t) +
    coordPartial j (fun y ↦ g y k) (h t))) * dpsiBar t j))) := (rfl)
@[simp, grind =] theorem correlatedFactorizedAdjointSusyLagrangianVariation_apply
    (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot dh dhDot dhHat dψ dpsiBar dpsiBarDot : ℝ → ι → A) (t : ℝ) :
    correlatedFactorizedAdjointSusyLagrangianVariation D H g T h hDot hHat ψ psiBar psiBarDot dh
      dhDot dhHat dψ dpsiBar dpsiBarDot t = ∑ i, (dhHat t i * algebraMap ℝ A
    (correlatedForwardNoise D H g h hDot t i) + algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j,
    dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ correlatedLangevinDrift D H g y i) (h t))) -
    algebraMap ℝ A T * (dhHat t i * algebraMap ℝ A (∑ j, D i j * hHat t j) + algebraMap ℝ A
    (hHat t i) * ∑ j, algebraMap ℝ A (D i j) * dhHat t j) - algebraMap ℝ A (1 / T) * ((dhDot t i -
    ∑ k, algebraMap ℝ A (D i k) * ∑ j, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ g y k)
    (h t))) * algebraMap ℝ A (coordPartial i H (h t)) + algebraMap ℝ A (hDot t i - ∑ k, D i k *
    g (h t) k) * ∑ j, dh t j * algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) +
    dψ t i * correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i
    + ∑ j, ((∑ m, dh t m * algebraMap ℝ A (coordPartial m (fun y ↦ ∑ k, D i k * (coordPartial j
    (coordPartial k H) y + coordPartial j (fun z ↦ g z k) y)) (h t))) * psiBar t j +
    algebraMap ℝ A (∑ k, D i k * (coordPartial j (coordPartial k H) (h t) +
    coordPartial j (fun y ↦ g y k) (h t))) * dpsiBar t j))) := (rfl)

/-- Correlated $\mathrm{PS}_1$ variation (Section 6, line 1338) of
`correlatedFactorizedAdjointSusyLagrangian`. -/
noncomputable def correlatedPs1VariationFactorizedAdjointSusy (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) : A :=
  correlatedFactorizedAdjointSusyLagrangianVariation D H g T h hDot hHat ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i) (fun s i ↦ eps * algebraMap ℝ A T *
    psiBarDot s i) (fun s i ↦ eps * ∑ k, algebraMap ℝ A (D⁻¹ i k) * (psiBarDot s k - ∑ j, (∑ l,
    D k l * coordPartial j (fun y ↦ g y l) (h s)) • psiBar s j)) (fun s i ↦ eps * ∑ k,
    algebraMap ℝ A (D⁻¹ i k) * algebraMap ℝ A (hDot s k - ∑ l, D k l * g (h s) l - T * ∑ l,
    D k l * hHat s l)) 0 0 t
theorem correlatedPs1VariationFactorizedAdjointSusy_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedPs1VariationFactorizedAdjointSusy (A := A) D H g T =
    fun h hDot hHat ψ psiBar psiBarDot eps t ↦ correlatedFactorizedAdjointSusyLagrangianVariation
    D H g T h hDot hHat ψ psiBar psiBarDot (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
    (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i) (fun s i ↦ eps * ∑ k, algebraMap ℝ A
    (D⁻¹ i k) * (psiBarDot s k - ∑ j, (∑ l, D k l * coordPartial j (fun y ↦ g y l) (h s)) •
    psiBar s j)) (fun s i ↦ eps * ∑ k, algebraMap ℝ A (D⁻¹ i k) * algebraMap ℝ A (hDot s k -
    ∑ l, D k l * g (h s) l - T * ∑ l, D k l * hHat s l)) 0 0 t := (rfl)
@[simp, grind =] theorem correlatedPs1VariationFactorizedAdjointSusy_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) :
    correlatedPs1VariationFactorizedAdjointSusy D H g T h hDot hHat ψ psiBar psiBarDot eps t =
    correlatedFactorizedAdjointSusyLagrangianVariation D H g T h hDot hHat ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i) (fun s i ↦ eps * algebraMap ℝ A T *
    psiBarDot s i) (fun s i ↦ eps * ∑ k, algebraMap ℝ A (D⁻¹ i k) * (psiBarDot s k - ∑ j, (∑ l,
    D k l * coordPartial j (fun y ↦ g y l) (h s)) • psiBar s j)) (fun s i ↦ eps * ∑ k,
    algebraMap ℝ A (D⁻¹ i k) * algebraMap ℝ A (hDot s k - ∑ l, D k l * g (h s) l - T * ∑ l,
    D k l * hHat s l)) 0 0 t := (rfl)

/-- Correlated $\mathrm{PS}_2$ variation (Section 6, line 1362) of
`correlatedFactorizedAdjointSusyLagrangian`. -/
noncomputable def correlatedPs2VariationFactorizedAdjointSusy (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) : A :=
  correlatedFactorizedAdjointSusyLagrangianVariation D H g T h hDot hHat ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i) (fun s i ↦ eps * algebraMap ℝ A T *
    psiBarDot s i) (fun s i ↦ eps * ∑ j, coordPartial j (coordPartial i H) (h s) • psiBar s j)
    (fun s i ↦ -eps * ∑ k, algebraMap ℝ A (D⁻¹ i k) * algebraMap ℝ A
      (∑ l, D k l * coordPartial l H (h s) - T * ∑ l, D k l * hHat s l)) 0 0 t
theorem correlatedPs2VariationFactorizedAdjointSusy_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedPs2VariationFactorizedAdjointSusy (A := A) D H g T =
    fun h hDot hHat ψ psiBar psiBarDot eps t ↦ correlatedFactorizedAdjointSusyLagrangianVariation
    D H g T h hDot hHat ψ psiBar psiBarDot (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
    (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i) (fun s i ↦ eps * ∑ j, coordPartial j
    (coordPartial i H) (h s) • psiBar s j) (fun s i ↦ -eps * ∑ k, algebraMap ℝ A (D⁻¹ i k) *
    algebraMap ℝ A (∑ l, D k l * coordPartial l H (h s) - T * ∑ l, D k l * hHat s l)) 0 0 t :=
  (rfl)
@[simp, grind =] theorem correlatedPs2VariationFactorizedAdjointSusy_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) :
    correlatedPs2VariationFactorizedAdjointSusy D H g T h hDot hHat ψ psiBar psiBarDot eps t =
    correlatedFactorizedAdjointSusyLagrangianVariation D H g T h hDot hHat ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i) (fun s i ↦ eps * algebraMap ℝ A T *
    psiBarDot s i) (fun s i ↦ eps * ∑ j, coordPartial j (coordPartial i H) (h s) • psiBar s j)
    (fun s i ↦ -eps * ∑ k, algebraMap ℝ A (D⁻¹ i k) * algebraMap ℝ A
      (∑ l, D k l * coordPartial l H (h s) - T * ∑ l, D k l * hHat s l)) 0 0 t := (rfl)

private lemma correlated_factorized_pre_algebra {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {D : Matrix ι ι ℝ} (hD : D.IsSymm) {H : (ι → ℝ) → ℝ}
    {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) (dhHat dψ : ℝ → ι → A)
    (dhHat0 dψ0 : ι → A) (hdhHat : ∀ i, dhHat t i = eps * dhHat0 i)
    (hdψ : ∀ i, dψ t i = eps * dψ0 i) (hpsiBar : ∀ i, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ j k,
      DifferentiableAt ℝ (fun u ↦ coordPartial k H (Function.update (h t) j u)) (h t j))
    (hg1 : ∀ j k, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) k) (h t j))
    (hSchwarz : ∀ i j m, coordPartial m (fun y ↦ ∑ k, D i k *
      (coordPartial j (coordPartial k H) y + coordPartial j (fun z ↦ g z k) y)) (h t) =
      coordPartial j (fun y ↦ ∑ k, D i k * (coordPartial m (coordPartial k H) y +
        coordPartial m (fun z ↦ g z k) y)) (h t)) :
    let XH k := ∑ j : ι, algebraMap ℝ A (coordPartial j (coordPartial k H) (h t)) * psiBar t j
    let Xg k := ∑ j : ι, algebraMap ℝ A (coordPartial j (fun y ↦ g y k) (h t)) * psiBar t j
    let u i := hDot t i - ∑ k : ι, D i k * g (h t) k; let Dhat i := ∑ k : ι, D i k * hHat t k
    let DH i := ∑ k : ι, D i k * coordPartial k H (h t)
    let Y i := psiBarDot t i - ∑ k : ι, algebraMap ℝ A (D i k) * Xg k
    correlatedFactorizedAdjointSusyLagrangianVariation D H g T h hDot hHat ψ psiBar psiBarDot
      (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
      (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i) dhHat dψ 0 0 t =
    eps * (∑ i, dhHat0 i * algebraMap ℝ A (u i - 2 * (T * Dhat i) + DH i) + ∑ i, (algebraMap ℝ A
      (T * hHat t i) * psiBarDot t i + algebraMap ℝ A (T * Dhat i) * (XH i - Xg i)) - ∑ i,
      (algebraMap ℝ A (coordPartial i H (h t)) * Y i + algebraMap ℝ A (u i) * XH i) +
      ∑ i, dψ0 i * (-Y i + ∑ k, algebraMap ℝ A (D i k) * XH k)) := by
  intro XH Xg u Dhat DH Y; rw [correlatedFactorizedAdjointSusyLagrangianVariation_apply]
  have hquad : (∑ i, algebraMap ℝ A T * (dhHat t i * algebraMap ℝ A (Dhat i) +
      algebraMap ℝ A (hHat t i) * ∑ j, algebraMap ℝ A (D i j) * dhHat t j)) =
      ∑ i, dhHat t i * algebraMap ℝ A (2 * (T * Dhat i)) := by
    have hswap : (∑ i, algebraMap ℝ A T * (algebraMap ℝ A (hHat t i) * ∑ j, algebraMap ℝ A
        (D i j) * dhHat t j)) =
        ∑ i, algebraMap ℝ A T * (dhHat t i * algebraMap ℝ A (Dhat i)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Dhat]; simp_rw [map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; rw [← hD.apply i j, Algebra.commutes (D j i) (dhHat t j), ← mul_assoc,
        Algebra.commutes (hHat t i) (dhHat t j), mul_assoc, ← map_mul, mul_comm (hHat t i),
        map_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Algebra.commutes T (dhHat t i),
      mul_assoc (dhHat t i), ← map_mul, ← mul_add, ← map_add, ← two_mul, mul_comm (2 : ℝ)]
  have hterm2 (i : ι) : algebraMap ℝ A (hHat t i) * (eps * algebraMap ℝ A T * psiBarDot t i -
      ∑ j, (eps * algebraMap ℝ A T * psiBar t j) * algebraMap ℝ A (coordPartial j (fun y ↦
      correlatedLangevinDrift D H g y i) (h t))) = eps * (algebraMap ℝ A (T * hHat t i) *
      psiBarDot t i) + eps * (algebraMap ℝ A (T * hHat t i) * ∑ k, algebraMap ℝ A (D i k) *
      (XH k - Xg k)) := by
    simp_rw [coordPartial_correlatedLangevinDrift D H g (h t) i _ (hH1 _) (hg1 _)]
    rw [show (∑ j, (eps * algebraMap ℝ A T * psiBar t j) * algebraMap ℝ A (∑ k, D i k *
        (-coordPartial j (coordPartial k H) (h t) + coordPartial j (fun y ↦ g y k) (h t)))) =
        (eps * algebraMap ℝ A T) * ∑ k, algebraMap ℝ A (D i k) * (-XH k + Xg k) from by
      simp only [map_sum, map_mul, map_add, map_neg, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [XH, Xg, mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      refine congr_arg₂ (· + ·) (congr_arg Neg.neg ?_) ?_ <;>
        (refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← map_mul,
          mul_assoc (eps * algebraMap ℝ A T), ← Algebra.commutes _ (psiBar t j), map_mul,
          mul_assoc (algebraMap ℝ A (D i k))]),
      ← mul_sub, ← mul_assoc (algebraMap ℝ A _), Algebra.commutes (hHat t i) (eps * _),
      mul_assoc (eps * _), mul_assoc eps, ← mul_assoc (algebraMap ℝ A T), ← map_mul]
    rw [mul_sub, mul_sub, sub_eq_add_neg]; congr 1
    rw [← mul_neg, ← mul_neg, ← Finset.sum_neg_distrib]; congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_neg]; congr 1; abel
  have hterm3 (i : ι) : algebraMap ℝ A (1 / T) * ((eps * algebraMap ℝ A T * psiBarDot t i - ∑ k,
      algebraMap ℝ A (D i k) * ∑ j, (eps * algebraMap ℝ A T * psiBar t j) * algebraMap ℝ A
      (coordPartial j (fun y ↦ g y k) (h t))) * algebraMap ℝ A (coordPartial i H (h t)) +
      algebraMap ℝ A (hDot t i - ∑ k, D i k * g (h t) k) * ∑ j, (eps * algebraMap ℝ A T *
      psiBar t j) * algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) =
      eps * (algebraMap ℝ A (coordPartial i H (h t)) * Y i + algebraMap ℝ A (u i) * XH i) := by
    rw [sum_epsT_bar_mul, show (∑ k, algebraMap ℝ A (D i k) * ∑ j, (eps * algebraMap ℝ A T *
        psiBar t j) * algebraMap ℝ A (coordPartial j (fun y ↦ g y k) (h t))) =
        (eps * algebraMap ℝ A T) * ∑ k, algebraMap ℝ A (D i k) * Xg k from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [sum_epsT_bar_mul, ← mul_assoc, Algebra.commutes (D i k), mul_assoc]]
    dsimp only [Y, XH, Xg, u]; rw [← mul_sub, mul_add, invT_cancel_left hT,
      Algebra.commutes (hDot t i - _), invT_cancel_left hT, ← mul_add]
  have hT_swap : (∑ i, eps * (algebraMap ℝ A (T * hHat t i) * ∑ k, algebraMap ℝ A (D i k) *
      (XH k - Xg k))) = eps * ∑ k, algebraMap ℝ A (T * Dhat k) * (XH k - Xg k) := by
    rw [← Finset.mul_sum, dot_alg_symm_left_swap D hD _ (fun k ↦ XH k - Xg k)]
    exact congr_arg (eps * ·) (Finset.sum_congr rfl fun _ _ ↦ by
      congr 2; simp only [Dhat, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hnoise : (∑ i, dhHat t i * algebraMap ℝ A (correlatedForwardNoise D H g h hDot t i)) -
      (∑ i, dhHat t i * algebraMap ℝ A (2 * (T * Dhat i))) =
      eps * ∑ i, dhHat0 i * algebraMap ℝ A (u i - 2 * (T * Dhat i) + DH i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdhHat, mul_assoc eps, mul_assoc eps, ← mul_sub, ← mul_sub (dhHat0 i), ← map_sub]
    congr 3; simp only [u, Dhat, DH, correlatedForwardNoise_apply, correlatedLangevinDrift_apply,
      mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  have hrev (i : ι) : dψ t i * correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i =
      eps * (dψ0 i * (-Y i + ∑ k, algebraMap ℝ A (D i k) * XH k)) := by
    rw [hdψ, mul_assoc eps, correlatedRevAdjointFrechetOp_apply]; congr 1
    rw [show (∑ j, (∑ k, D i k * (coordPartial j (coordPartial k H) (h t) +
        coordPartial j (fun y ↦ g y k) (h t))) • psiBar t j) = ∑ k, algebraMap ℝ A (D i k) *
        (XH k + Xg k) from by
      simp_rw [Algebra.smul_def, map_sum, map_mul, map_add, mul_add, Finset.sum_mul, add_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]; simp_rw [mul_assoc]]
    simp only [Y, neg_sub, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib]; abel
  simp only [Pi.zero_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero fun i _ ↦ factorized_second_var_zero _ (fun j m ↦ hSchwarz i j m) _
      (eps * algebraMap ℝ A T) (ψ t i) (psiBar t) hpsiBar, add_zero, hquad]
  simp_rw [hterm2, hterm3, hrev, Finset.sum_add_distrib]
  rw [hT_swap, add_sub_right_comm, hnoise, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [← mul_add, ← mul_sub]; congr 1; simp only [Finset.sum_add_distrib]

/-- Pointwise $\mathrm{PS}_1$ supersymmetry invariance of
`correlatedFactorizedAdjointSusyLagrangian` (Section 6, line 1338). -/
theorem correlatedPs1VariationFactorizedAdjointSusy_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {D : Matrix ι ι ℝ} (hD : D.IsSymm) (hD_det : IsUnit D.det)
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ j k,
      DifferentiableAt ℝ (fun u ↦ coordPartial k H (Function.update (h t) j u)) (h t j))
    (hg1 : ∀ j k, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) k) (h t j))
    (hSchwarz : ∀ i j m, coordPartial m (fun y ↦ ∑ k, D i k *
      (coordPartial j (coordPartial k H) y + coordPartial j (fun z ↦ g z k) y)) (h t) =
      coordPartial j (fun y ↦ ∑ k, D i k * (coordPartial m (coordPartial k H) y +
        coordPartial m (fun z ↦ g z k) y)) (h t)) :
    correlatedPs1VariationFactorizedAdjointSusy D H g T h hDot hHat ψ psiBar psiBarDot eps t =
      0 := by
  let XH k := ∑ j, algebraMap ℝ A (coordPartial j (coordPartial k H) (h t)) * psiBar t j
  let Xg k := ∑ j, algebraMap ℝ A (coordPartial j (fun y ↦ g y k) (h t)) * psiBar t j
  let u i := hDot t i - ∑ k, D i k * g (h t) k; let Dhat i := ∑ k, D i k * hHat t k
  let DH i := ∑ k, D i k * coordPartial k H (h t); let v i := u i - T * Dhat i
  let Y i := psiBarDot t i - ∑ k, algebraMap ℝ A (D i k) * Xg k
  rw [correlatedPs1VariationFactorizedAdjointSusy_apply, correlated_factorized_pre_algebra hD hT h
    hDot hHat ψ psiBar psiBarDot eps t _ _ (fun i ↦ ∑ k, algebraMap ℝ A (D⁻¹ i k) * Y k)
    (fun i ↦ algebraMap ℝ A (∑ k, D⁻¹ i k * v k)) (fun i ↦ by
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; dsimp only [Y, Xg]; congr 1
      simp_rw [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm) (fun i ↦ by dsimp only [v, u, Dhat]; simp_rw [← map_mul, ← map_sum])
    hpsiBar hH1 hg1 hSchwarz]
  refine (congr_arg (eps * ·) ?_).trans (mul_zero eps)
  have hTeq (i : ι) : T * Dhat i = ∑ l, D i l * (T * hHat t l) := by
    simp only [Dhat, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvsum (i : ι) : u i - 2 * (T * Dhat i) + DH i =
      v i + DH i - ∑ l, D i l * (T * hHat t l) := by dsimp only [v]; linarith [hTeq i]
  have h1 : (∑ i, (∑ k, algebraMap ℝ A (D⁻¹ i k) * Y k) * algebraMap ℝ A (u i - 2 * (T * Dhat i)
      + DH i)) = (∑ k, algebraMap ℝ A (∑ i, D⁻¹ k i * v i) * Y k) + (∑ k, algebraMap ℝ A
      (coordPartial k H (h t)) * Y k) - ∑ k, algebraMap ℝ A (T * hHat t k) * Y k := by
    simp_rw [hvsum, map_sub, map_add, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [dot_alg_inv_right hD hD_det Y v, dot_inv_D_mul_D hD hD_det Y _,
      dot_inv_D_mul_D hD hD_det Y _]
  have h4 : (∑ i, algebraMap ℝ A (∑ k, D⁻¹ i k * v k) * (-Y i + ∑ k, algebraMap ℝ A (D i k) *
      XH k)) = -(∑ i, algebraMap ℝ A (∑ k, D⁻¹ i k * v k) * Y i) +
      ∑ l, algebraMap ℝ A (v l) * XH l := by
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [dot_alg_symm_left_swap D hD _ XH]
    exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [sum_mul_inv_eq hD_det])
  have hTY := dot_alg_symm_left_swap D hD (fun i ↦ T * hHat t i) Xg
  simp_rw [show ∀ k, (∑ i, D k i * (T * hHat t i)) = T * Dhat k from fun k ↦ (hTeq k).symm]
    at hTY
  rw [h1, h4]; simp only [Y, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hTY]
  simp only [v, u, Dhat, XH, Xg, map_sub, sub_mul, Finset.sum_sub_distrib]; abel

/-- Pointwise $\mathrm{PS}_2$ supersymmetry invariance of
`correlatedFactorizedAdjointSusyLagrangian` (Section 6, line 1362). -/
theorem correlatedPs2VariationFactorizedAdjointSusy_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {D : Matrix ι ι ℝ} (hD : D.IsSymm) (hD_det : IsUnit D.det)
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ j k,
      DifferentiableAt ℝ (fun u ↦ coordPartial k H (Function.update (h t) j u)) (h t j))
    (hg1 : ∀ j k, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) k) (h t j))
    (hSchwarz : ∀ i j m, coordPartial m (fun y ↦ ∑ k, D i k *
      (coordPartial j (coordPartial k H) y + coordPartial j (fun z ↦ g z k) y)) (h t) =
      coordPartial j (fun y ↦ ∑ k, D i k * (coordPartial m (coordPartial k H) y +
        coordPartial m (fun z ↦ g z k) y)) (h t)) :
    correlatedPs2VariationFactorizedAdjointSusy D H g T h hDot hHat ψ psiBar psiBarDot eps t =
      0 := by
  let XH k := ∑ j, algebraMap ℝ A (coordPartial j (coordPartial k H) (h t)) * psiBar t j
  let Xg k := ∑ j, algebraMap ℝ A (coordPartial j (fun y ↦ g y k) (h t)) * psiBar t j
  let H1 i := coordPartial i H (h t); let DH i := ∑ k, D i k * H1 k
  let Dhat i := ∑ k, D i k * hHat t k; let u i := hDot t i - ∑ k, D i k * g (h t) k
  rw [correlatedPs2VariationFactorizedAdjointSusy_apply, correlated_factorized_pre_algebra hD hT h
    hDot hHat ψ psiBar psiBarDot eps t _ _ XH (fun i ↦ -algebraMap ℝ A (H1 i - T * hHat t i))
    (fun i ↦ by simp [XH, Algebra.smul_def]) (fun i ↦ by
      rw [neg_mul, ← mul_neg]; congr 1; simp_rw [← map_mul, ← map_sum]; congr 2
      rw [Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib,
        sum_inv_mul_eq hD_det, ← sum_inv_mul_eq hD_det i (hHat t), Finset.mul_sum]
      exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)) hpsiBar hH1 hg1 hSchwarz]
  refine (congr_arg (eps * ·) ?_).trans (mul_zero eps)
  have hswap := dot_alg_symm_left_swap D hD (fun i ↦ H1 i - T * hHat t i) (fun k ↦ XH k + Xg k)
  simp_rw [show ∀ k, (∑ i, D k i * (H1 i - T * hHat t i)) = DH k - T * Dhat k from fun k ↦ by
    simp only [DH, Dhat, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    exact congr_arg₂ (· - ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by ring)] at hswap
  rw [Finset.sum_congr rfl (f := fun i ↦ XH i * algebraMap ℝ A (u i - 2 * (T * Dhat i) + DH i))
      fun i _ ↦ (Algebra.commutes _ (XH i)).symm,
    show (∑ i, (-algebraMap ℝ A (H1 i - T * hHat t i)) * (-(psiBarDot t i - ∑ k,
        algebraMap ℝ A (D i k) * Xg k) + ∑ k, algebraMap ℝ A (D i k) * XH k)) =
      ∑ i, (algebraMap ℝ A (H1 i - T * hHat t i) * psiBarDot t i -
        algebraMap ℝ A (H1 i - T * hHat t i) * ∑ k, algebraMap ℝ A (D i k) * (XH k + Xg k))
      from Finset.sum_congr rfl fun i _ ↦ by
        simp only [neg_sub, mul_add, mul_sub, neg_mul, Finset.sum_add_distrib]; abel,
    Finset.sum_sub_distrib, hswap]
  simp only [u, mul_sub, mul_add, map_sub, map_add, sub_mul, add_mul, map_mul, two_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [dot_alg_symm_left_swap D hD (fun i ↦ coordPartial i H (h t)) Xg]
  dsimp only [H1, DH, Dhat, XH, Xg]; abel

/-- General first-order Grassmann variation of `correlatedFactorizedAdjointOMLagrangian`. -/
noncomputable def correlatedFactorizedAdjointOMLagrangianVariation (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot dh dhDot dψ dpsiBar dpsiBarDot : ℝ → ι → A) (t : ℝ) : A := ∑ i,
  (algebraMap ℝ A (1 / (4 * T)) * (((-dhDot t i + ∑ j, dh t j * algebraMap ℝ A (∑ k, D i k *
    (coordPartial j (coordPartial k H) (h t) + coordPartial j (fun y ↦ g y k) (h t)))) *
    algebraMap ℝ A (∑ j, D⁻¹ i j * correlatedRevAdjointNoise D H g h hDot t j)) + algebraMap ℝ A
    (correlatedRevAdjointNoise D H g h hDot t i) * ∑ j, algebraMap ℝ A (D⁻¹ i j) * (-dhDot t j +
    ∑ m, dh t m * algebraMap ℝ A (∑ k, D j k * (coordPartial m (coordPartial k H) (h t) +
    coordPartial m (fun y ↦ g y k) (h t))))) + dψ t i * correlatedRevAdjointFrechetOp D H g h
    psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i + ∑ j, ((∑ m, dh t m * algebraMap ℝ A
    (coordPartial m (fun y ↦ ∑ k, D i k * (coordPartial j (coordPartial k H) y + coordPartial j
    (fun z ↦ g z k) y)) (h t))) * psiBar t j + algebraMap ℝ A (∑ k, D i k * (coordPartial j
    (coordPartial k H) (h t) + coordPartial j (fun y ↦ g y k) (h t))) * dpsiBar t j)))
theorem correlatedFactorizedAdjointOMLagrangianVariation_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    correlatedFactorizedAdjointOMLagrangianVariation (A := A) D H g T = fun h hDot ψ psiBar
    psiBarDot dh dhDot dψ dpsiBar dpsiBarDot t ↦ ∑ i, (algebraMap ℝ A (1 / (4 * T)) * (((-dhDot
    t i + ∑ j, dh t j * algebraMap ℝ A (∑ k, D i k * (coordPartial j (coordPartial k H) (h t) +
    coordPartial j (fun y ↦ g y k) (h t)))) * algebraMap ℝ A (∑ j, D⁻¹ i j *
    correlatedRevAdjointNoise D H g h hDot t j)) + algebraMap ℝ A (correlatedRevAdjointNoise D H g
    h hDot t i) * ∑ j, algebraMap ℝ A (D⁻¹ i j) * (-dhDot t j + ∑ m, dh t m * algebraMap ℝ A (∑ k,
    D j k * (coordPartial m (coordPartial k H) (h t) + coordPartial m (fun y ↦ g y k) (h t))))) +
    dψ t i * correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i
    + ∑ j, ((∑ m, dh t m * algebraMap ℝ A (coordPartial m (fun y ↦ ∑ k, D i k * (coordPartial j
    (coordPartial k H) y + coordPartial j (fun z ↦ g z k) y)) (h t))) * psiBar t j +
    algebraMap ℝ A (∑ k, D i k * (coordPartial j (coordPartial k H) (h t) +
    coordPartial j (fun y ↦ g y k) (h t))) * dpsiBar t j))) := (rfl)
@[simp, grind =] theorem correlatedFactorizedAdjointOMLagrangianVariation_apply
    (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot dh dhDot dψ dpsiBar dpsiBarDot : ℝ → ι → A) (t : ℝ) :
    correlatedFactorizedAdjointOMLagrangianVariation D H g T h hDot ψ psiBar psiBarDot dh dhDot dψ
      dpsiBar dpsiBarDot t = ∑ i, (algebraMap ℝ A (1 / (4 * T)) * (((-dhDot t i + ∑ j, dh t j *
    algebraMap ℝ A (∑ k, D i k * (coordPartial j (coordPartial k H) (h t) + coordPartial j
    (fun y ↦ g y k) (h t)))) * algebraMap ℝ A (∑ j, D⁻¹ i j * correlatedRevAdjointNoise D H g h
    hDot t j)) + algebraMap ℝ A (correlatedRevAdjointNoise D H g h hDot t i) * ∑ j, algebraMap ℝ A
    (D⁻¹ i j) * (-dhDot t j + ∑ m, dh t m * algebraMap ℝ A (∑ k, D j k * (coordPartial m
    (coordPartial k H) (h t) + coordPartial m (fun y ↦ g y k) (h t))))) + dψ t i *
    correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i + ∑ j,
    ((∑ m, dh t m * algebraMap ℝ A (coordPartial m (fun y ↦ ∑ k, D i k * (coordPartial j
    (coordPartial k H) y + coordPartial j (fun z ↦ g z k) y)) (h t))) * psiBar t j +
    algebraMap ℝ A (∑ k, D i k * (coordPartial j (coordPartial k H) (h t) +
    coordPartial j (fun y ↦ g y k) (h t))) * dpsiBar t j))) := (rfl)

/-- Correlated $\mathrm{PS}_{\mathrm{OM}}$ variation (Footnote 7, lines 1329–1331):
$\delta h = \varepsilon T\bar{\Psi}, \delta \Psi = -\frac{\varepsilon}{2} D^{-1}\bar{\eta},
\delta \bar{\Psi} = 0$ of `correlatedFactorizedAdjointOMLagrangian`. -/
noncomputable def correlatedPsOMVariationFactorizedAdjointOM (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A)
    (eps : A) (t : ℝ) : A :=
  correlatedFactorizedAdjointOMLagrangianVariation D H g T h hDot ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i) (fun s i ↦ eps * algebraMap ℝ A T *
    psiBarDot s i) (fun s i ↦ -eps * algebraMap ℝ A (1 / 2 : ℝ) * algebraMap ℝ A (∑ j, D⁻¹ i j *
    correlatedRevAdjointNoise D H g h hDot s j)) 0 0 t
theorem correlatedPsOMVariationFactorizedAdjointOM_def (D : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) : correlatedPsOMVariationFactorizedAdjointOM (A := A) D H g T =
    fun h hDot ψ psiBar psiBarDot eps t ↦ correlatedFactorizedAdjointOMLagrangianVariation D H g T
    h hDot ψ psiBar psiBarDot (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i) (fun s i ↦ eps *
    algebraMap ℝ A T * psiBarDot s i) (fun s i ↦ -eps * algebraMap ℝ A (1 / 2 : ℝ) *
    algebraMap ℝ A (∑ j, D⁻¹ i j * correlatedRevAdjointNoise D H g h hDot s j)) 0 0 t := (rfl)
@[simp, grind =] theorem correlatedPsOMVariationFactorizedAdjointOM_apply (D : Matrix ι ι ℝ)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) :
    correlatedPsOMVariationFactorizedAdjointOM D H g T h hDot ψ psiBar psiBarDot eps t =
    correlatedFactorizedAdjointOMLagrangianVariation D H g T h hDot ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i) (fun s i ↦ eps * algebraMap ℝ A T *
    psiBarDot s i) (fun s i ↦ -eps * algebraMap ℝ A (1 / 2 : ℝ) * algebraMap ℝ A (∑ j, D⁻¹ i j *
    correlatedRevAdjointNoise D H g h hDot s j)) 0 0 t := (rfl)

/-- Pointwise $\mathrm{PS}_{\mathrm{OM}}$ supersymmetry invariance of
`correlatedFactorizedAdjointOMLagrangian` (Footnote 7, lines 1329–1332). -/
theorem correlatedPsOMVariationFactorizedAdjointOM_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {D : Matrix ι ι ℝ} (hD : D.IsSymm) (hD_det : IsUnit D.det)
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) {T : ℝ} (hT : T ≠ 0) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hSchwarz : ∀ i j m, coordPartial m (fun y ↦ ∑ k, D i k *
      (coordPartial j (coordPartial k H) y + coordPartial j (fun z ↦ g z k) y)) (h t) =
      coordPartial j (fun y ↦ ∑ k, D i k * (coordPartial m (coordPartial k H) y +
        coordPartial m (fun z ↦ g z k) y)) (h t)) :
    correlatedPsOMVariationFactorizedAdjointOM D H g T h hDot ψ psiBar psiBarDot eps t = 0 := by
  rw [correlatedPsOMVariationFactorizedAdjointOM_apply,
    correlatedFactorizedAdjointOMLagrangianVariation_apply]
  let R i := correlatedRevAdjointFrechetOp D H g h psiBar psiBarDot t i
  let ηbar i := correlatedRevAdjointNoise D H g h hDot t i
  let Dinv_η i := ∑ j, D⁻¹ i j * ηbar j
  have hshift (i : ι) : -(eps * algebraMap ℝ A T * psiBarDot t i) + ∑ j,
      (eps * algebraMap ℝ A T * psiBar t j) * algebraMap ℝ A (∑ k, D i k *
        (coordPartial j (coordPartial k H) (h t) + coordPartial j (fun y ↦ g y k) (h t))) =
      (eps * algebraMap ℝ A T) * R i := by
    dsimp only [R]; rw [correlatedRevAdjointFrechetOp_apply, mul_add, mul_neg, Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Algebra.smul_def, Algebra.commutes _ (psiBar t _), ← mul_assoc])
  simp only [Pi.zero_apply, Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun i _ ↦ factorized_second_var_zero _ (fun j m ↦ hSchwarz i j m) _
      (eps * algebraMap ℝ A T) (ψ t i) (psiBar t) hpsiBar, add_zero]
  simp_rw [hshift, mul_add (algebraMap ℝ A (1 / (4 * T))), Finset.sum_add_distrib]
  rw [show (∑ i, algebraMap ℝ A (1 / (4 * T)) * (algebraMap ℝ A (ηbar i) * ∑ j, algebraMap ℝ A
      (D⁻¹ i j) * ((eps * algebraMap ℝ A T) * R j))) = ∑ i, algebraMap ℝ A (1 / (4 * T)) *
      (((eps * algebraMap ℝ A T) * R i) * algebraMap ℝ A (Dinv_η i)) from by
        rw [← Finset.mul_sum, ← Finset.mul_sum,
          dot_alg_symm_left_swap D⁻¹ (inv_isSymm_of_isSymm hD hD_det) ηbar _]
        exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦
          Algebra.commutes (Dinv_η _) ((eps * algebraMap ℝ A T) * R _)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← mul_add (algebraMap ℝ A (1 / (4 * T))), ← two_mul,
    ← mul_assoc (algebraMap ℝ A (1 / (4 * T))), show algebraMap ℝ A (1 / (4 * T)) * (2 : A) =
      algebraMap ℝ A (1 / 2 : ℝ) * algebraMap ℝ A (1 / T) from by
        rw [show (2 : A) = algebraMap ℝ A (2 : ℝ) from (map_ofNat (algebraMap ℝ A) 2).symm,
          ← map_mul, ← map_mul]; congr 1; field_simp [hT]; norm_num,
    mul_assoc (algebraMap ℝ A (1 / 2 : ℝ)), invT_cancel_left hT,
    ← mul_assoc (algebraMap ℝ A (1 / 2 : ℝ)), Algebra.commutes (1 / 2 : ℝ) eps, mul_assoc eps]
  simp only [neg_mul, mul_assoc]; abel
end CorrelatedSymmetries

/-! ### 4. Correlated-noise Berezin–Lebesgue modified FDRs and `K = 3` witness -/
section CorrelatedModifiedFDRs

/-- **Correlated-noise first modified FDR** (Eq. 29, L1378) in discrete-time Berezin–Lebesgue
path integrals for symmetric invertible diffusion matrix $D$:
$\langle h_{p_1} u_q \rangle = T \langle h_{p_1} (D \hat{h})_q \rangle -
T \langle \bar{\Psi}_{p_1} (D \Psi)_q \rangle^\dagger$. -/
theorem correlated_modified_fdr_driving {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) (hD_det : D.det ≠ 0) {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (p₁ q : Fin K)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + ∑ j, D p j * gradH v j) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K D u gradH h).det)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K ((hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K (((T : ℂ) •
      (grassmannConjGen K p₁ * grassmannGen K p₂)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K ((hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K (((T : ℂ) •
      (grassmannConjGen K p₁ * grassmannGen K p₂)) * corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ p₂ r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ p₂ r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrSusyWeight K D T (fun v p ↦ u v p + ∑ j, D p j * gradH v j))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) =
      (T : ℂ) • pathExpectation K
          (corrSusyWeight K D T (fun v p ↦ u v p + ∑ j, D p j * gradH v j))
          (fun h k ↦ hAlg K p₁ h k * ∑ p₂ : Fin K, (D q p₂ : ℂ) • hHatAlg K p₂ h k) -
        (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH) (fun _ _ ↦
          grassmannConjGen K p₁ * ∑ p₂ : Fin K, (D q p₂ : ℂ) • grassmannGen K p₂) := by
  have h1 := omWeight_bridge_bosonic D T u gradH hDetEq (fun h _ ↦ (h p₁ : ℂ) * (u h q : ℂ))
  have h2 := omWeight_bridge_bosonic D T u gradH hDetEq
    (fun h k ↦ (h p₁ : ℂ) * ∑ p₂ : Fin K, (D q p₂ : ℂ) * (Complex.I * (k p₂ : ℂ)))
  have hw := pathExpectation_corrPs1_ward_mul_D hD hD_det hT p₁ q hu hgradH hu₂ hgradH₂ hSchwarz_u
    hSchwarz_gradH hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  simp only [hAlg_def, hHatAlg_def, Algebra.smul_def, ← map_mul, ← map_sum] at hw ⊢
  rw [h1, h2]; exact hw

/-- **Correlated-noise second modified FDR** (Eq. 30, L1388) in discrete-time Berezin–Lebesgue
path integrals: $\langle h_{p_1} (\nabla \mathcal{H})_{p_2} \rangle =
T \langle h_{p_1} \hat{h}_{p_2} \rangle + T \langle \bar{\Psi}_{p_1} \Psi_{p_2} \rangle^\dagger$.
-/
theorem correlated_modified_fdr_potential {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) {T : ℝ} (hT : T ≠ 0) {u gradH : (Fin K → ℝ) → Fin K → ℝ} (p₁ p₂ : Fin K)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + ∑ j, D p j * gradH v j) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K D u gradH h).det)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K ((hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K (((T : ℂ) •
      (grassmannConjGen K p₁ * grassmannGen K p₂)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K ((hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K (((T : ℂ) •
      (grassmannConjGen K p₁ * grassmannGen K p₂)) * corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrSusyWeight K D T (fun v p ↦ u v p + ∑ j, D p j * gradH v j))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K
          (corrSusyWeight K D T (fun v p ↦ u v p + ∑ j, D p j * gradH v j))
          (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) +
        (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
          (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) := by
  have h1 := omWeight_bridge_bosonic D T u gradH hDetEq (fun h _ ↦ (h p₁ : ℂ) * (gradH h p₂ : ℂ))
  have h2 := omWeight_bridge_bosonic D T u gradH hDetEq
    (fun h k ↦ (h p₁ : ℂ) * (Complex.I * (k p₂ : ℂ)))
  have hw := pathExpectation_corrPs2_ward hD hT p₁ p₂ hu hgradH hu₂ hgradH₂ hSchwarz_u
    hSchwarz_gradH hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  simp only [hAlg_def, hHatAlg_def, ← map_mul] at hw ⊢
  rw [h1, h2]; exact hw

/-- **Correlated adjoint Grassmann causality propagation** (L1398). -/
theorem correlated_causal_grassmann_correlator_eq_zero {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ)
    (T : ℝ) (u gradH : (Fin K → ℝ) → Fin K → ℝ) (timeIdx : Fin K → ℕ)
    (hTri : ∀ h r q', timeIdx r < timeIdx q' → corrAdjSusyMat K D u gradH h r q' = 0)
    (hDet : ∀ h, (corrAdjSusyMat K D u gradH h).det ≠ 0) {p₁ q : Fin K}
    (hlt : ∀ p₂ : Fin K, D q p₂ ≠ 0 → timeIdx p₂ < timeIdx p₁) :
    pathExpectation K (corrAdjSusyWeight K D T u gradH) (fun _ _ ↦
      grassmannConjGen K p₁ * ∑ p₂ : Fin K, (D q p₂ : ℂ) • grassmannGen K p₂) = 0 := by
  have hber (h k : Fin K → ℝ) : berezinIntegral K ((grassmannConjGen K p₁ *
        ∑ p₂ : Fin K, (D q p₂ : ℂ) • grassmannGen K p₂) *
      corrAdjSusyWeight K D T u gradH h k) = 0 := by
    simp_rw [Finset.mul_sum, mul_smul_comm, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
    refine Finset.sum_eq_zero fun p₂ _ ↦ ?_
    by_cases hdq : D q p₂ = 0
    · simp [hdq]
    · rw [corrAdjSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
        berezinIntegral_conjGen_mul_gen_exp_quadratic]
      let B := corrAdjSusyMat K D u gradH h
      have hBlock : B.BlockTriangular (OrderDual.toDual ∘ timeIdx) := fun r s hrs ↦ hTri h r s hrs
      let : Invertible B.det := invertibleOfNonzero (hDet h)
      let : Invertible B := Matrix.invertibleOfDetInvertible B
      have hinv : B⁻¹ p₂ p₁ = 0 :=
        (Matrix.blockTriangular_inv_of_blockTriangular hBlock) (i := p₂) (j := p₁) (hlt p₂ hdq)
      have hadj : B.adjugate = B.det • B⁻¹ := by
        rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ (hDet h), one_smul]
      change (D q p₂ : ℂ) • (Complex.exp (-corrAdjSusyBos K D T u gradH h k) •
        (B.adjugate p₂ p₁)) = 0
      rw [hadj, Matrix.smul_apply, hinv, smul_zero, smul_zero, smul_zero]
  simp only [pathExpectation_def, pathIntegral_def, hber, integral_zero]

/-- **Causal correlated first modified FDR** (Eq. 29 + causality, L1398). -/
theorem correlated_modified_fdr_driving_of_causal {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) (hD_det : D.det ≠ 0) {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (timeIdx : Fin K → ℕ)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + ∑ j, D p j * gradH v j) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K D u gradH h).det)
    (hTri : ∀ h r q', timeIdx r < timeIdx q' → corrAdjSusyMat K D u gradH h r q' = 0)
    (hDet : ∀ h, (corrAdjSusyMat K D u gradH h).det ≠ 0)
    {p₁ q : Fin K} (hlt : ∀ p₂ : Fin K, D q p₂ ≠ 0 → timeIdx p₂ < timeIdx p₁)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K ((hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K (((T : ℂ) •
      (grassmannConjGen K p₁ * grassmannGen K p₂)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K ((hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K (((T : ℂ) •
      (grassmannConjGen K p₁ * grassmannGen K p₂)) * corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ p₂ r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ p₂ r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrSusyWeight K D T (fun v p ↦ u v p + ∑ j, D p j * gradH v j))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) =
      (T : ℂ) • pathExpectation K
          (corrSusyWeight K D T (fun v p ↦ u v p + ∑ j, D p j * gradH v j))
          (fun h k ↦ hAlg K p₁ h k * ∑ p₂ : Fin K, (D q p₂ : ℂ) • hHatAlg K p₂ h k) := by
  rw [correlated_modified_fdr_driving hD hD_det hT p₁ q hDetEq hu hgradH hu₂ hgradH₂ hSchwarz_u
      hSchwarz_gradH hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP,
    correlated_causal_grassmann_correlator_eq_zero D T u gradH timeIdx hTri hDet hlt,
    smul_zero, sub_zero]

/-- **Causal correlated second modified FDR** (Eq. 30 + causality, L1398). -/
theorem correlated_modified_fdr_potential_of_causal {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) {T : ℝ} (hT : T ≠ 0) {u gradH : (Fin K → ℝ) → Fin K → ℝ}
    (timeIdx : Fin K → ℕ)
    (hDetEq : ∀ h, (corrSusyMat K (fun v p ↦ u v p + ∑ j, D p j * gradH v j) h).det =
      Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat K D u gradH h).det)
    (hTri : ∀ h r q', timeIdx r < timeIdx q' → corrAdjSusyMat K D u gradH h r q' = 0)
    (hDet : ∀ h, (corrAdjSusyMat K D u gradH h).det ≠ 0)
    {p₁ p₂ : Fin K} (hlt : timeIdx p₂ < timeIdx p₁)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K ((hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K (((T : ℂ) •
      (grassmannConjGen K p₁ * grassmannGen K p₂)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K ((hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K (((T : ℂ) •
      (grassmannConjGen K p₁ * grassmannGen K p₂)) * corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrSusyWeight K D T (fun v p ↦ u v p + ∑ j, D p j * gradH v j))
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K
          (corrSusyWeight K D T (fun v p ↦ u v p + ∑ j, D p j * gradH v j))
          (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) := by
  rw [correlated_modified_fdr_potential hD hT p₁ p₂ hDetEq hu hgradH hu₂ hgradH₂ hSchwarz_u
      hSchwarz_gradH hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP,
    adjoint_causal_grassmann_eq_zero D T u gradH timeIdx hTri hDet hlt, smul_zero, add_zero]

/-- **Correlated Schwinger–Dyson noise-response identity** in discrete-time Berezin–Lebesgue
path integrals: $\langle h_{p_1} (\eta_q(h) - 2T \sum_r D_{qr} \hat{h}_r) \rangle = 0$. -/
theorem correlated_schwinger_dyson_identity {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) (T : ℝ) (η : (Fin K → ℝ) → Fin K → ℝ) (p₁ q : Fin K)
    (hKIBP : IsKIBPAdmissible K (fun h k ↦ hAlg K p₁ h k * corrSusyWeight K D T η h k)) :
    pathExpectation K (corrSusyWeight K D T η) (fun h k ↦ hAlg K p₁ h k *
      (algebraMap ℂ (ComplexGrassmannAlgebra K) (η h q : ℂ) -
        (2 * T) • ∑ r : Fin K, (D q r : ℂ) • hHatAlg K r h k)) = 0 :=
  pathExpectation_corrSchwingerDyson hD T η p₁ q hKIBP

/-- Unconditional $K = 3$ correlated-noise Berezin–Lebesgue witness for symmetric non-diagonal
$D = \begin{pmatrix} 2 & 1 & 0 \\ 1 & 2 & 0 \\ 0 & 0 & 1 \end{pmatrix}$. -/
theorem correlated_modified_fdr_witness :
    let D : Matrix (Fin 3) (Fin 3) ℝ := !![(2 : ℝ), 1, 0; 1, 2, 0; 0, 0, 1]
    let u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![-h 0 - 2 * h 2, 0, h 0 + h 2]
    let gradH : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 2, h 1, h 0 + 2 * h 2]
    let timeIdx : Fin 3 → ℕ := ![0, 0, 1]
    let η : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v p ↦ u v p + ∑ j, D p j * gradH v j
    let W := corrSusyWeight 3 D 1 η
    D.IsSymm ∧ D.det ≠ 0 ∧ (∀ p₂ : Fin 3, D 0 p₂ ≠ 0 → timeIdx p₂ < timeIdx 2) ∧
    (∀ h r q', timeIdx r < timeIdx q' → corrAdjSusyMat 3 D u gradH h r q' = 0) ∧
    (∀ h, (corrAdjSusyMat 3 D u gradH h).det ≠ 0) ∧ pathExpectation 3 W 1 ≠ 0 ∧
    (pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (u h 0 : ℂ)) =
      (1 : ℂ) • pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        ∑ p₂ : Fin 3, (D 0 p₂ : ℂ) • hHatAlg 3 p₂ h k) ∧
      pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (u h 0 : ℂ)) ≠ 0) ∧
    (pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (gradH h 0 : ℂ)) =
      (1 : ℂ) • pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k * hHatAlg 3 0 h k) ∧
      pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (gradH h 0 : ℂ)) ≠ 0) ∧
    (grassmannConjGen 3 2 * ∑ p₂ : Fin 3, (D 0 p₂ : ℂ) • grassmannGen 3 p₂ ≠ 0 ∧
      pathExpectation 3 (corrAdjSusyWeight 3 D 1 u gradH)
        (fun _ _ ↦ grassmannConjGen 3 2 * ∑ p₂ : Fin 3, (D 0 p₂ : ℂ) • grassmannGen 3 p₂) = 0) ∧
    (pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
      (algebraMap ℂ (ComplexGrassmannAlgebra 3) (η h 0 : ℂ) -
        (2 * (1 : ℝ)) • ∑ r : Fin 3, (D 0 r : ℂ) • hHatAlg 3 r h k)) = 0) := by
  intro D u gradH timeIdx η W
  obtain ⟨hD, hD_det, hlt, hTri, hDet, hDetEq, hZ_ne, hu0_ne, hg0_ne, hgrass_ne,
    ⟨hu_diff, hg_diff, hu_diff2, hg_diff2, hSchwarz_u, hSchwarz_gradH⟩,
    hs2, hs3, hhibp, hhibp2, hkibp1, hkibp2, hksd⟩ := fin3_corr_witness_setup
  obtain ⟨_, _, hu_int, hg_int⟩ := fin3_corr_witness_extra
  refine ⟨hD, hD_det, hlt, hTri, hDet, hZ_ne,
    ⟨correlated_modified_fdr_driving_of_causal hD hD_det one_ne_zero timeIdx hDetEq hTri hDet hlt
      hu_diff hg_diff hu_diff2 hg_diff2 hSchwarz_u hSchwarz_gradH
      (fun p₂ h ↦ (hu_int p₂).1 h) (fun p₂ h ↦ (hs2 p₂).1 h) (fun p₂ h ↦ (hs3 p₂).1 h)
      (fun p₂ ↦ (hu_int p₂).2) (fun p₂ ↦ (hs2 p₂).2) (fun p₂ ↦ (hs3 p₂).2)
      hhibp hkibp1, hu0_ne⟩,
    ⟨correlated_modified_fdr_potential_of_causal hD one_ne_zero timeIdx hDetEq hTri hDet
      (hlt 0 (by simp)) hu_diff hg_diff hu_diff2 hg_diff2 hSchwarz_u hSchwarz_gradH
      (hg_int.1) (hs2 0).1 (hs3 0).1 (hg_int.2) (hs2 0).2 (hs3 0).2
      hhibp2 hkibp2, hg0_ne⟩,
    ⟨hgrass_ne, correlated_causal_grassmann_correlator_eq_zero D 1 u gradH timeIdx hTri hDet hlt⟩,
    correlated_schwinger_dyson_identity hD 1 η 2 0 hksd⟩

/-- Explicit non-trivial witness of exterior-algebra Grassmann cancellation on
`ExteriorAlgebra ℝ (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ))`. -/
theorem correlated_ward_exterior_witness :
    let M := ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ); let Q : QuadraticForm ℝ M := 0
    let V : Submodule ℝ (ExteriorAlgebra ℝ M) :=
      LinearMap.ker (contractLeft (Q := Q) (LinearMap.fst ℝ ℝ _))
    let ε : ExteriorAlgebra ℝ M := ExteriorAlgebra.ι ℝ ((1 : ℝ), 0, 0)
    let ψ : Fin 2 → ExteriorAlgebra ℝ M := fun i ↦ ExteriorAlgebra.ι ℝ (0, Pi.single i (1 : ℝ), 0)
    let psiBar : Fin 2 → ExteriorAlgebra ℝ M :=
      fun i ↦ ExteriorAlgebra.ι ℝ (0, 0, Pi.single i (1 : ℝ))
    (∀ a b : ExteriorAlgebra ℝ M, a ∈ V → b ∈ V → ε * a = ε * b → a = b) ∧
    (∀ r : ℝ, algebraMap ℝ (ExteriorAlgebra ℝ M) r ∈ V) ∧
    (∀ i j : Fin 2, psiBar i * ψ j ∈ V) ∧ ε * ψ 0 ≠ 0 := by
  intro M Q V ε ψ psiBar; let φ : Module.Dual ℝ M := LinearMap.fst ℝ ℝ _
  have hc a (ha : a ∈ V) : contractLeft (Q := Q) φ (ε * a) = a := by
    rw [LinearMap.mem_ker] at ha
    rw [contractLeft_ι_mul, show φ (1, 0, 0) = 1 from rfl, one_smul, ha, mul_zero, sub_zero]
  refine ⟨fun a b ha hb hab ↦ ?_, fun _ ↦ ?_, fun i j ↦ ?_, fun h0 ↦ ?_⟩
  · have h := congr_arg (contractLeft (Q := Q) φ) hab; rwa [hc a ha, hc b hb] at h
  · rw [LinearMap.mem_ker, contractLeft_algebraMap]
  · rw [LinearMap.mem_ker, contractLeft_ι_mul, contractLeft_ι,
      show φ (0, 0, Pi.single i 1) = 0 from rfl, show φ (0, Pi.single j 1, 0) = 0 from rfl,
      zero_smul, map_zero, mul_zero, sub_zero]
  · have h := congr_arg (contractLeft (Q := Q) φ) h0
    rw [hc (ψ 0) (by rw [LinearMap.mem_ker, contractLeft_ι]; rfl), map_zero] at h
    have h1 : contractLeft (Q := Q) ((LinearMap.proj (0 : Fin 2)).comp
        ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ ℝ _))) (ψ 0) = 1 := by
      rw [contractLeft_ι]
      change algebraMap ℝ (ExteriorAlgebra ℝ M)
        ((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0) = 1; simp
    rw [h, map_zero] at h1; exact zero_ne_one h1

/-- Unconditional $K = 3$ correlated-noise Berezin–Lebesgue stochastic witness with non-constant
field $h_2$ ($\langle h_2^2 \rangle \neq 0$, $\langle h_2 \rangle = 0$), nonzero partition
function, nonzero Grassmann correlator, causal modified FDRs (Eqs. 29–30), and Schwinger–Dyson
identity. -/
theorem correlated_modified_fdr_stochastic_witness :
    let D : Matrix (Fin 3) (Fin 3) ℝ := !![(2 : ℝ), 1, 0; 1, 2, 0; 0, 0, 1]
    let u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![-h 0 - 2 * h 2, 0, h 0 + h 2]
    let gradH : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 2, h 1, h 0 + 2 * h 2]
    let η : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v p ↦ u v p + ∑ j, D p j * gradH v j
    let W := corrSusyWeight 3 D 1 η
    D.IsSymm ∧ D.det ≠ 0 ∧ pathExpectation 3 W 1 ≠ 0 ∧
    (pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k * hAlg 3 2 h k) ≠ 0 ∧
      pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k) = 0) ∧
    grassmannConjGen 3 2 * ∑ p₂ : Fin 3, (D 0 p₂ : ℂ) • grassmannGen 3 p₂ ≠ 0 ∧
    (pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (u h 0 : ℂ)) =
      (1 : ℂ) • pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        ∑ p₂ : Fin 3, (D 0 p₂ : ℂ) • hHatAlg 3 p₂ h k) ∧
      pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (u h 0 : ℂ)) ≠ 0) ∧
    (pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (gradH h 0 : ℂ)) =
      (1 : ℂ) • pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k * hHatAlg 3 0 h k) ∧
      pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (gradH h 0 : ℂ)) ≠ 0) ∧
    (pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
      (algebraMap ℂ (ComplexGrassmannAlgebra 3) (η h 0 : ℂ) -
        (2 * (1 : ℝ)) • ∑ r : Fin 3, (D 0 r : ℂ) • hHatAlg 3 r h k)) = 0) := by
  intro D u gradH η W
  obtain ⟨hD, hD_det, _, _, _, hZ_ne, hfdr1, hfdr2, ⟨hgrass_ne, _⟩, hsd⟩ :=
    correlated_modified_fdr_witness
  obtain ⟨hsq_ne, hmean, _, _⟩ := fin3_corr_witness_extra
  exact ⟨hD, hD_det, hZ_ne, ⟨hsq_ne, hmean⟩, hgrass_ne, hfdr1, hfdr2, hsd⟩

end CorrelatedModifiedFDRs
end Papers.arxiv_2101_08766
