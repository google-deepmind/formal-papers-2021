module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06355.SimpleAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Variance

/-!
# Outer-Bound and Reverse-LRT Counterexamples for `arXiv:2104.06355v1`

This module formalizes exact refutations (under standard Lean axioms only) of the false
outer-bound inclusions in Theorem 1 (Eq. (25)) and Example 1 (Eq. (99)) from
Sections 1, 3, and 5 of M. V. Burnashev, *"On Minimax Detection of Gaussian Stochastic Sequences
and Gaussian Stationary Signals"* (`arXiv:2104.06355v1`):

* Refutation of Theorem 1 (Eq. (25) outer inclusions) and Example 1 (Eq. (99))
  via `M_n = 2 I_n` and `V_n = ν₂ I_n` (`klScalarDiv ν₂ = klScalarDiv 2`, `0 < ν₂ < 1`).
* Refutation of the reverse LRT inclusion `ℳ_n^{LR}(M_n) ⊆ {V : I_n + V⁻¹ - M_n⁻¹ > 0, f ≤ ...}`
  via `M_n = diag(1/2, 2, ..., 2)` and `V_n = diag(1, 2, ..., 2)`.

Convexity, literal Theorem 2, and literal Proposition 1 counterexamples continue in
`Papers/arxiv_2104_06355/ConvexityAndLiteralRefutations.lean`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. Shared scalar, diagonal, matrix-block, and Gaussian norm-squared helpers -/

theorem klScalarDiv_pos {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) : 0 < klScalarDiv c :=
  lt_of_le_of_ne (klScalarDiv_nonneg hc) (fun h ↦ hne ((klScalarDiv_eq_zero_iff hc).mp h.symm))

theorem inv_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, hd _, Matrix.one_apply]

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hc

theorem inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem posDef_one_add_smul_inv_sub {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 0 < 1 + b⁻¹ - a⁻¹) :
    (1 + (b • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (a • 1)⁻¹).PosDef := by
  have heq : 1 + (b • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (a • 1)⁻¹ =
      (1 + b⁻¹ - a⁻¹) • 1 := by
    rw [inv_smul_one hb, inv_smul_one ha]
    ext i j; by_cases hij : i = j <;> simp [hij]
  exact heq ▸ posDef_smul_one h

theorem fFactor_smul_one (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < 1 + b * (1 - a⁻¹)) :
    fFactor (a • (1 : Matrix (Fin n) (Fin n) ℝ)) (b • 1) =
      √(a / (1 + b * (1 - a⁻¹))) ^ n := by
  have hB : 1 + (b • (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 - (a • 1)⁻¹) =
      (1 + b * (1 - a⁻¹)) • 1 := by
    rw [inv_smul_one ha.ne', Matrix.smul_mul, Matrix.one_mul]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [fFactor_def, hB, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, mul_one,
    Fintype.card_fin, ← Real.rpow_natCast a n, ← Real.rpow_natCast (1 + b * (1 - a⁻¹)) n,
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, mul_comm (n : ℝ) (1 / 2 : ℝ),
    Real.rpow_mul ha.le, Real.rpow_mul hb.le, Real.rpow_natCast, Real.rpow_natCast, ← div_pow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_div ha.le]

theorem not_posDef_of_entry_nonpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (i₀ : Fin n) (hi : A i₀ i₀ ≤ 0) : ¬ A.PosDef := by
  intro hpd
  let x : Fin n → ℝ := Pi.single i₀ 1
  have hx : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 i₀
  have hpos := ((Matrix.posDef_iff_dotProduct_mulVec).mp hpd).2 hx
  have hval : star x ⬝ᵥ A.mulVec x = A i₀ i₀ := by
    simp [x, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, mul_ite]
  linarith

theorem two_mul_klDivOne_smul_one (n : ℕ) {c : ℝ} (hc : 0 < c) :
    2 * klDivOne (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) * klScalarDiv c := by
  rw [klDivOne_eq_closed_form (posDef_smul_one hc), inv_smul_one hc.ne', Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin, Real.log_pow, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, klScalarDiv_def]
  ring

theorem eigInvSubOnePowerSum_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 ≤ eigInvSubOnePowerSum 2 A := by
  rw [eigInvSubOnePowerSum_eq hA]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem eigInvSubOnePowerSum_two_eq_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : eigInvSubOnePowerSum 2 M = ((M⁻¹ - 1) ^ 2).trace := by
  rw [eigInvSubOnePowerSum_eq hM]
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hM.1.eigenvectorUnitary.prop
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hM.1.eigenvectorUnitary.prop
  have hM_eq : M = U * Matrix.diagonal hM.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hM.1.spectral_theorem
  have hMinv_eq : M⁻¹ = U * Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have hD_inv : Matrix.diagonal hM.1.eigenvalues *
        Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j <;> simp [hij, (hM.eigenvalues_pos _).ne', Matrix.one_apply]
    calc M * (U * Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal hM.1.eigenvalues * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹)) * Uᴴ := by
          nth_rw 1 [hM_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul', Matrix.mul_one, hD_inv, Matrix.mul_one, hU_mul]
  let d : Fin n → ℝ := fun i ↦ (hM.1.eigenvalues i)⁻¹ - 1
  have hdiff_eq : M⁻¹ - 1 = U * Matrix.diagonal d * Uᴴ := by
    rw [hMinv_eq, show (1 : Matrix (Fin n) (Fin n) ℝ) = U * 1 * Uᴴ from by
        rw [Matrix.mul_one, hU_mul], ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [d, hij]
  have hsq_eq : (M⁻¹ - 1) ^ 2 = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᴴ := by
    rw [sq, hdiff_eq]
    calc (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
        = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  rw [hsq_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
    Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

theorem eigInvSubOnePowerSum_two_smul_one (n : ℕ) {c : ℝ} (hc : 0 < c) :
    eigInvSubOnePowerSum 2 (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) * (c⁻¹ - 1) ^ 2 := by
  rw [eigInvSubOnePowerSum_two_eq_trace (posDef_smul_one hc), inv_smul_one hc.ne',
    show c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - 1 = (c⁻¹ - 1) • 1 from by rw [sub_smul, one_smul],
    sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem assumptionI_mono {Θ₁ Θ₂ : Type*}
    {M₁ : Θ₁ → ∀ n, Matrix (Fin n) (Fin n) ℝ} {L₁ : Θ₁ → ℝ}
    {M₂ : Θ₂ → ∀ n, Matrix (Fin n) (Fin n) ℝ} {L₂ : Θ₂ → ℝ}
    (hI : AssumptionI M₂ L₂)
    (hsub : ∀ θ₁ : Θ₁, ∃ θ₂ : Θ₂, (∀ n, M₁ θ₁ n = M₂ θ₂ n) ∧ L₁ θ₁ = L₂ θ₂) :
    AssumptionI M₁ L₁ := by
  rw [assumptionI_iff] at hI ⊢
  refine ⟨fun θ₁ ↦ let ⟨θ₂, _, hL⟩ := hsub θ₁; hL ▸ hI.1 θ₂,
    fun θ₁ n ↦ let ⟨θ₂, hM, _⟩ := hsub θ₁; hM n ▸ hI.2.1 θ₂ n,
    fun ε hε ↦ let ⟨N, hN⟩ := hI.2.2 ε hε; ⟨N, fun n hn θ₁ hpd ↦ ?_⟩⟩
  obtain ⟨θ₂, hM, hL⟩ := hsub θ₁
  have hpd₂ : (M₂ θ₂ n).PosDef := hM n ▸ hpd
  have heig : ∑ i : Fin n, klScalarDiv (hpd.1.eigenvalues i) =
      ∑ i : Fin n, klScalarDiv (hpd₂.1.eigenvalues i) := by
    have h1 := klDivOne_eq_sum_eigenvalues hpd
    have h2 := klDivOne_eq_sum_eigenvalues hpd₂
    have hkl : klDivOne (M₁ θ₁ n) = klDivOne (M₂ θ₂ n) := congrArg klDivOne (hM n)
    linarith
  rw [heig, hL]
  exact hN n hn θ₂ hpd₂

theorem assumptionI_comp {Θ₁ Θ₂ : Type*} {M : Θ₂ → ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {L : Θ₂ → ℝ} (hI : AssumptionI M L) (g : Θ₁ → Θ₂) :
    AssumptionI (fun θ n ↦ M (g θ) n) (fun θ ↦ L (g θ)) :=
  assumptionI_mono hI fun θ₁ ↦ ⟨g θ₁, fun _ ↦ rfl, rfl⟩

theorem assumptionII_mono {ℳ₁ ℳ₂ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hII : AssumptionII ℳ₂) (hsub : ∀ n, ℳ₁ n ⊆ ℳ₂ n) : AssumptionII ℳ₁ := by
  rw [assumptionII_def] at hII ⊢; rcases hII with ⟨δ, hδ, C, hC0, N, hN⟩
  exact ⟨δ, hδ, C, hC0, N, fun n hn A hA ↦ hN n hn A (hsub n hA)⟩

theorem assumptionI_singleton_smul_one {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) :
    AssumptionI (fun (_ : Unit) n ↦ c • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ klScalarDiv c) := by
  rw [assumptionI_iff]
  refine ⟨fun _ ↦ klScalarDiv_pos hc hne, fun _ _ ↦ posDef_smul_one hc, fun ε hε ↦ ⟨1, ?_⟩⟩
  intro n hn _ hM
  have hkl : ∑ i : Fin n, klScalarDiv (hM.1.eigenvalues i) =
      2 * klDivOne (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [klDivOne_eq_sum_eigenvalues hM]; ring
  rw [hkl, two_mul_klDivOne_smul_one n hc, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, abs_zero]; exact hε

theorem assumptionII_singleton_smul_one {c : ℝ} (hc : 0 < c) :
    AssumptionII (fun n ↦ {c • (1 : Matrix (Fin n) (Fin n) ℝ)}) := by
  rw [assumptionII_def]
  refine ⟨1, one_pos, (c⁻¹ - 1) ^ 2, sq_nonneg _, 1, fun n hn A hA ↦ ?_⟩
  subst hA; rw [show (1 + 1 : ℝ) = 2 by norm_num, eigInvSubOnePowerSum_two_smul_one n hc,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]

theorem two_mul_klDivOne_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    2 * klDivOne (Matrix.diagonal d) = ∑ i : Fin n, klScalarDiv (d i) := by
  have hlog : Real.log (Matrix.diagonal d).det = ∑ i : Fin n, Real.log (d i) := by
    rw [Matrix.det_diagonal, Real.log_prod fun i _ ↦ (hd i).ne']
  rw [klDivOne_eq_closed_form (Matrix.posDef_diagonal_iff.mpr hd), hlog,
    inv_diagonal (fun i ↦ (hd i).ne'), Matrix.trace_diagonal]
  simp only [klScalarDiv_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

theorem eigInvSubOnePowerSum_two_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    eigInvSubOnePowerSum 2 (Matrix.diagonal d) = ∑ i : Fin n, ((d i)⁻¹ - 1) ^ 2 := by
  have hsq : ((Matrix.diagonal d)⁻¹ - 1) ^ 2 = Matrix.diagonal (fun i ↦ ((d i)⁻¹ - 1) ^ 2) := by
    rw [inv_diagonal (fun i ↦ (hd i).ne'),
      show Matrix.diagonal (fun i ↦ (d i)⁻¹) - 1 = Matrix.diagonal (fun i ↦ (d i)⁻¹ - 1) from by
        ext i j; by_cases hij : i = j <;> simp [hij], sq, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  rw [eigInvSubOnePowerSum_two_eq_trace (Matrix.posDef_diagonal_iff.mpr hd), hsq,
    Matrix.trace_diagonal]

private lemma normSq_chebyshev_noiseLaw (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (noiseLaw n).real { y : EuclideanSpace ℝ (Fin n) | ε ≤ |‖y‖ ^ 2 - (n : ℝ)| } ≤
      2 * (n : ℝ) / ε ^ 2 := by
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have hmap_eq : (noiseLaw n).real { y : EuclideanSpace ℝ (Fin n) | ε ≤ |‖y‖ ^ 2 - (n : ℝ)| } =
      μ.real { x : Fin n → ℝ | ε ≤ |(∑ i : Fin n, (x i) ^ 2) - (n : ℝ)| } := by
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ |‖y‖ ^ 2 - (n : ℝ)|) := by fun_prop
    rw [noiseLaw_def, multivariateGaussian_one_eq_map_pi 0, measureReal_def]
    change (((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map (WithLp.toLp 2))
        ((fun y : EuclideanSpace ℝ (Fin n) ↦ |‖y‖ ^ 2 - (n : ℝ)|) ⁻¹' Set.Ici ε)).toReal = _
    rw [Measure.map_apply (by fun_prop) (hm measurableSet_Ici), measureReal_def]
    congr 2; ext x; simp [EuclideanSpace.norm_sq_eq]
  rw [hmap_eq]
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ (x i) ^ 2
  have hmp (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) μ (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
  have hint4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, pow_abs, Even.pow_abs (by decide : Even 4)] using
      (memLp_id_gaussianReal 4).integrable_norm_pow (by norm_num)
  have hmem_t : MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by continuity))]
    simpa [Real.norm_eq_abs, sq_abs, show (2 : ℕ) * 2 = 4 by rfl, ← pow_mul] using hint4
  have hX_mem (i : Fin n) : MemLp (X i) 2 μ := hmem_t.comp_measurePreserving (hmp i)
  have hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ := fun i j hij ↦
    ((iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1) (X := fun _ (t : ℝ) ↦ t)
      (fun _ ↦ measurable_id.aemeasurable)).indepFun hij).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hmean_t : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using integral_sq_gaussianReal 0 1
  have hvar_t : ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using integral_sub_pow_four_gaussianReal 0 1
    have hint2 : Integrable (fun t : ℝ ↦ 2 * t ^ 2) (gaussianReal 0 1) :=
      (hmem_t.integrable one_le_two).const_mul 2
    have hsub : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) (gaussianReal 0 1) := hint4.sub hint2
    rw [show (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 from by ext; ring,
      integral_add hsub (integrable_const 1), integral_sub hint4 hint2,
      integral_const_mul, integral_const, probReal_univ, one_smul, h4, hmean_t]; ring
  have hcoord (i : Fin n) : ∫ x, X i x ∂μ = 1 := by
    have h := integral_map (μ := μ) (φ := fun x : Fin n → ℝ ↦ x i) (f := fun t : ℝ ↦ t ^ 2)
      (measurable_pi_apply i).aemeasurable (continuous_pow 2).aestronglyMeasurable
    simpa [X, (hmp i).map_eq, hmean_t] using h.symm
  have hmean_sum : ∫ x, ∑ i : Fin n, X i x ∂μ = (n : ℝ) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hX_mem i).integrable one_le_two]; simp [hcoord]
  have hvar_coord (i : Fin n) : Var[X i; μ] = 2 := by
    rw [variance_eq_integral ((measurable_id.pow_const 2).comp
      (measurable_pi_apply i)).aemeasurable, hcoord i]
    have h := integral_map (μ := μ) (φ := fun x : Fin n → ℝ ↦ x i)
      (f := fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (measurable_pi_apply i).aemeasurable
      (((continuous_pow 2).sub continuous_const).pow 2).aestronglyMeasurable
    simpa [X, (hmp i).map_eq, hvar_t] using h.symm
  have hcheb := TauCeti.Probability.measure_weighted_coordinate_sum_sub_mean_ge
    (fun _ : Fin n ↦ (1 : ℝ)) hX_mem hindep hε
  simp only [one_mul, one_pow, hmean_sum, hvar_coord, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ) 2] at hcheb
  rw [measureReal_def]
  simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (n : ℝ) / ε ^ 2)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb

theorem tendsto_mu0_div_n_zero {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M n}))
    (hpd : ∀ n, (M n).PosDef) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * mu0 α (M n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N_up, hN_up⟩ := assumptionII_mu0_div_n_tendsto_zero hII
    (fun n _ h ↦ h ▸ hpd n) hα0 hα1 (ε / 2) (by linarith)
  obtain ⟨N_s, hN_s⟩ := Metric.tendsto_atTop.mp
    (tendsto_log_simpleMissProb_div_n hI hII hα0 hα1) (ε / 4) (by linarith)
  obtain ⟨N_kl, hN_kl⟩ := Metric.tendsto_atTop.mp
    (tendsto_stein_limit hI hII).1 (ε / 4) (by linarith)
  refine ⟨max (max N_up N_s) (max N_kl 1), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (le_trans (le_trans (le_max_right _ 1) (le_max_right _ _)) hn)
  have hup := hN_up n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) _ rfl
  have hs := hN_s n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hk := hN_kl n (le_trans (le_trans (le_max_left _ 1) (le_max_right _ _)) hn)
  rw [Real.dist_eq, abs_lt] at hs hk
  have hth3 := mul_le_mul_of_nonneg_left (theorem_3_upper hα0 hα1 (hpd n))
    (inv_nonneg.mpr hn_pos.le)
  rw [show (n : ℝ)⁻¹ * (-klDivOne (M n) + mu0 α (M n)) =
    -(n : ℝ)⁻¹ * klDivOne (M n) + (n : ℝ)⁻¹ * mu0 α (M n) from by ring] at hth3
  rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1, hk.1], by linarith⟩

/-! ### 2. Counterexample to Theorem 1 (Eq. (25)) and Example 1 (Eq. (99)) -/

/-- Existence of `0 < ν₂ < 1` matching the scalar Gaussian KL divergence at `2`. -/
theorem exists_klScalarDiv_eq_klScalarDiv_two :
    ∃ ν₂ : ℝ, 0 < ν₂ ∧ ν₂ < 1 ∧ klScalarDiv ν₂ = klScalarDiv 2 := by
  let x₀ : ℝ := Real.exp (-2)
  have hx₀_pos : 0 < x₀ := Real.exp_pos (-2)
  have hx₀_lt : x₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hx₀_kl : 1 < klScalarDiv x₀ := by
    have hinv : x₀⁻¹ = Real.exp 1 ^ 2 := by
      rw [show x₀ = (Real.exp 2)⁻¹ from Real.exp_neg 2, inv_inv,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [klScalarDiv_def, Real.log_exp, hinv]; nlinarith [Real.exp_one_gt_two]
  have h2_lt : klScalarDiv 2 < 1 := by rw [klScalarDiv_def]; linarith [Real.log_two_lt_d9]
  have hcont : ContinuousOn klScalarDiv (Set.Icc x₀ 1) := by
    rw [show klScalarDiv = fun x ↦ Real.log x + x⁻¹ - 1 from funext klScalarDiv_def]
    exact ((Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc x₀ 1) ↦
        (hx₀_pos.trans_le hx.1).ne').add
      (continuousOn_inv₀.mono fun x (hx : x ∈ Set.Icc x₀ 1) ↦
        (hx₀_pos.trans_le hx.1).ne')).sub continuousOn_const
  obtain ⟨ν₂, hmem, heq⟩ := intermediate_value_Icc' hx₀_lt.le hcont
    ⟨by linarith [klScalarDiv_one, klScalarDiv_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)],
      by linarith⟩
  have hne : ν₂ ≠ 1 := fun h1 ↦ by
    have := klScalarDiv_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    subst h1; linarith [klScalarDiv_one]
  exact ⟨ν₂, hx₀_pos.trans_le hmem.1, lt_of_le_of_ne hmem.2 hne, heq⟩

/-- Witness `ν₂ ∈ (0, 1)` satisfying `klScalarDiv ν₂ = klScalarDiv 2`. -/
def scalarDualVar : ℝ := Classical.choose exists_klScalarDiv_eq_klScalarDiv_two

theorem scalarDualVar_spec :
    0 < scalarDualVar ∧ scalarDualVar < 1 ∧ klScalarDiv scalarDualVar = klScalarDiv 2 :=
  Classical.choose_spec exists_klScalarDiv_eq_klScalarDiv_two

/-- Reference covariance sequence `M_n = 2 I_n` for the Theorem 1 / Example 1 counterexample. -/
def scalarCounterexampleM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • 1

theorem scalarCounterexampleM_def (n : ℕ) :
    scalarCounterexampleM n = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Matching-KL competitor `V_n = ν₂ I_n` (`0 < ν₂ < 1`) for the Theorem 1 / Example 1
counterexample. -/
def scalarCounterexampleV (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := scalarDualVar • 1

theorem scalarCounterexampleV_def (n : ℕ) :
    scalarCounterexampleV n = scalarDualVar • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

theorem scalarCounterexample_assumptions :
    AssumptionI (fun b : Bool ↦ fun n ↦
      if b then scalarCounterexampleM n else scalarCounterexampleV n) (fun _ ↦ klScalarDiv 2) ∧
    AssumptionII (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n}) ∧
    ∀ n, Commute (scalarCounterexampleM n) (scalarCounterexampleV n) := by
  have hν := scalarDualVar_spec
  have hI : AssumptionI (fun b : Bool ↦ fun n ↦
      if b then scalarCounterexampleM n else scalarCounterexampleV n)
      (fun _ ↦ klScalarDiv 2) := by
    rw [assumptionI_iff]
    refine ⟨fun _ ↦ klScalarDiv_pos (by norm_num) (by norm_num),
      fun b n ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact posDef_smul_one hν.1
        · exact posDef_smul_one (by norm_num),
      fun ε hε ↦ ⟨1, fun n hn b hApd ↦ ?_⟩⟩
    have hkl : ∑ i : Fin n, klScalarDiv (hApd.1.eigenvalues i) =
        2 * klDivOne (if b then scalarCounterexampleM n else scalarCounterexampleV n) := by
      rw [klDivOne_eq_sum_eigenvalues hApd]; ring
    rw [hkl]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [scalarCounterexampleV_def, two_mul_klDivOne_smul_one n hν.1, hν.2.2, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, abs_zero]; exact hε
    · rw [scalarCounterexampleM_def, two_mul_klDivOne_smul_one n (by norm_num), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, abs_zero]; exact hε
  have hII : AssumptionII (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n}) := by
    rw [assumptionII_def]
    refine ⟨1, one_pos, max ((2⁻¹ - 1 : ℝ) ^ 2) ((scalarDualVar⁻¹ - 1) ^ 2),
      le_max_of_le_left (sq_nonneg _), 1, fun n hn A hA ↦ ?_⟩
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    rcases hA with rfl | rfl
    · rw [scalarCounterexampleM_def, eigInvSubOnePowerSum_two_smul_one n (by norm_num),
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]; exact le_max_left _ _
    · rw [scalarCounterexampleV_def, eigInvSubOnePowerSum_two_smul_one n hν.1,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]; exact le_max_right _ _
  exact ⟨hI, hII, fun n ↦ by
    rw [scalarCounterexampleM_def, scalarCounterexampleV_def]
    simp [Commute, SemiconjBy, smul_smul, mul_comm]⟩

/-- The composite alternative `{2 I_n, ν₂ I_n}` satisfies `MinimaxRateClass` for `M_n = 2 I_n`
at every `0 < α < 1`. -/
theorem scalarCounterexample_minimaxRateClass {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MinimaxRateClass α scalarCounterexampleM
      (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n}) := by
  have hν := scalarDualVar_spec
  obtain ⟨hI, hII, _⟩ := scalarCounterexample_assumptions
  have hI_M : AssumptionI (fun _ : Unit ↦ scalarCounterexampleM) (fun _ ↦ klScalarDiv 2) :=
    assumptionI_comp hI (fun _ ↦ true)
  have hI_V : AssumptionI (fun _ : Unit ↦ scalarCounterexampleV) (fun _ ↦ klScalarDiv 2) :=
    assumptionI_comp hI (fun _ ↦ false)
  have hII_M := assumptionII_mono hII fun _ ↦ Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hII_V := assumptionII_mono hII fun _ _ h ↦
    (Set.mem_singleton_iff.mp h) ▸ Set.mem_insert_of_mem _ rfl
  have hM_pd : ∀ n, (scalarCounterexampleM n).PosDef :=
    fun n ↦ scalarCounterexampleM_def n ▸ posDef_smul_one (by norm_num)
  have hV_pd : ∀ n, (scalarCounterexampleV n).PosDef :=
    fun n ↦ scalarCounterexampleV_def n ▸ posDef_smul_one hν.1
  have hlimM := tendsto_log_simpleMissProb_div_n hI_M hII_M hα0 hα1
  let A₁ (n : ℕ) := acceptRegion (scalarCounterexampleM n)
    (klDivOne (scalarCounterexampleM n) - mu0 (α / 2) (scalarCounterexampleM n))
  let A₂ (n : ℕ) := acceptRegion (scalarCounterexampleV n)
    (klDivOne (scalarCounterexampleV n) - mu0 (α / 2) (scalarCounterexampleV n))
  let D : ∀ n, Set (EuclideanSpace ℝ (Fin n)) := fun n ↦ A₁ n ∩ A₂ n
  have hDα (n : ℕ) : falseAlarmProb (D n) ≤ α := by
    rw [falseAlarmProb_def, Set.compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    rw [← falseAlarmProb_def, ← falseAlarmProb_def]
    linarith [falseAlarmProb_acceptRegion_mu0_le (half_pos hα0) (by linarith)
      (scalarCounterexampleM n), falseAlarmProb_acceptRegion_mu0_le (half_pos hα0) (by linarith)
      (scalarCounterexampleV n)]
  have hkl_eq (n : ℕ) :
      klDivOne (scalarCounterexampleV n) = klDivOne (scalarCounterexampleM n) := by
    rw [scalarCounterexampleM_def, scalarCounterexampleV_def]
    have h1 := two_mul_klDivOne_smul_one n (by norm_num : (0 : ℝ) < 2)
    have h2 := two_mul_klDivOne_smul_one n hν.1; rw [hν.2.2] at h2; linarith
  have hupper_seq (n : ℕ) : minimaxMissProb α
      {scalarCounterexampleM n, scalarCounterexampleV n} ≤
      Real.exp (-klDivOne (scalarCounterexampleM n) +
        max (mu0 (α / 2) (scalarCounterexampleM n)) (mu0 (α / 2) (scalarCounterexampleV n))) := by
    refine (minimaxMissProb_le_missProb ⟨_, Set.mem_insert _ _⟩
      ((measurableSet_acceptRegion _ _).inter (measurableSet_acceptRegion _ _)) (hDα n)).trans ?_
    rw [missProb_def]; refine csSup_le ⟨_, _, Set.mem_insert _ _, rfl⟩ ?_
    rintro _ ⟨A, rfl | rfl, rfl⟩
    · have hm : missProbMatrix (D n) (scalarCounterexampleM n) ≤
          missProbMatrix (A₁ n) (scalarCounterexampleM n) := by
        rw [missProbMatrix_def, missProbMatrix_def]
        exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
      refine hm.trans ((missProbMatrix_acceptRegion_le_exp (hM_pd n) _).trans
        (Real.exp_le_exp.mpr ?_))
      linarith [le_max_left (mu0 (α / 2) (scalarCounterexampleM n))
        (mu0 (α / 2) (scalarCounterexampleV n))]
    · have hm : missProbMatrix (D n) (scalarCounterexampleV n) ≤
          missProbMatrix (A₂ n) (scalarCounterexampleV n) := by
        rw [missProbMatrix_def, missProbMatrix_def]
        exact measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      refine hm.trans ((missProbMatrix_acceptRegion_le_exp (hV_pd n) _).trans
        (Real.exp_le_exp.mpr ?_))
      rw [hkl_eq n]; linarith [le_max_right (mu0 (α / 2) (scalarCounterexampleM n))
        (mu0 (α / 2) (scalarCounterexampleV n))]
  have hlim_up : Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹ * klDivOne (scalarCounterexampleM n) +
      max ((n : ℝ)⁻¹ * mu0 (α / 2) (scalarCounterexampleM n))
        ((n : ℝ)⁻¹ * mu0 (α / 2) (scalarCounterexampleV n)))
      atTop (𝓝 (-(klScalarDiv 2) / 2)) := by
    have hm := (tendsto_mu0_div_n_zero hI_M hII_M hM_pd (half_pos hα0) (by linarith)).max
      (tendsto_mu0_div_n_zero hI_V hII_V hV_pd (half_pos hα0) (by linarith))
    rw [max_self] at hm; simpa using (tendsto_stein_limit hI_M hII_M).1.add hm
  rw [minimaxRateClass_def]
  refine ⟨fun _ ↦ Set.mem_insert _ _, by rintro n A (rfl | rfl) <;> [exact hM_pd n; exact hV_pd n],
    -(klScalarDiv 2) / 2, hlimM, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimM hlim_up ?_ ?_⟩
  · filter_upwards with n
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (simpleMissProb_pos hα0.le hα1 (hM_pd n))
      (simpleMissProb_le_minimaxMissProb hα0.le (Set.mem_insert _ _)))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  · filter_upwards with n
    have hmul := mul_le_mul_of_nonneg_left ((Real.log_le_log
      ((simpleMissProb_pos hα0.le hα1 (hM_pd n)).trans_le
        (simpleMissProb_le_minimaxMissProb hα0.le (Set.mem_insert _ _)))
      (hupper_seq n)).trans_eq (Real.log_exp _)) (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [mul_add, mul_max_of_nonneg _ _ (inv_nonneg.mpr (Nat.cast_nonneg n)),
      show (n : ℝ)⁻¹ * (-klDivOne (scalarCounterexampleM n)) =
        -(n : ℝ)⁻¹ * klDivOne (scalarCounterexampleM n) by ring] at hmul

private lemma acceptRegion_two_smul_one_eq (n : ℕ) (γ : ℝ) :
    acceptRegion ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) γ =
      { y : EuclideanSpace ℝ (Fin n) | ‖y‖ ^ 2 ≤ 2 * ((n : ℝ) * Real.log 2 - 2 * γ) } := by
  ext y; rw [acceptRegion_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq, llrFun_def]
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = (2 : ℝ) ^ n := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hinner : ⟪y, (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - 1).toEuclideanLin y⟫ =
      -(2⁻¹ : ℝ) * ‖y‖ ^ 2 := by
    have hmat : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - 1 = (-2⁻¹ : ℝ) • 1 := by
      rw [inv_smul_one (by norm_num), show (-2⁻¹ : ℝ) = 2⁻¹ - 1 by norm_num, sub_smul, one_smul]
    have htoLin : ((-2⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin y =
        (-2⁻¹ : ℝ) • y := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_smul, Matrix.toLin_one]; rfl
    rw [hmat, htoLin, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hdet, Real.log_pow, hinner]; constructor <;> intro h <;> linarith

/-- Under `M_n = 2 I_n` and `V_n = ν₂ I_n` (`0 < ν₂ < 1`), ANY level-`α` LRT acceptance region
sequence for `2 I_n` has miss probability under `Q_{V_n}` converging to `1`. -/
theorem scalarCounterexample_lrt_missProbMatrix_tendsto_one {α : ℝ} (hα1 : α < 1)
    {γ : ℕ → ℝ}
    (hγ : ∀ n, falseAlarmProb (acceptRegion (scalarCounterexampleM n) (γ n)) ≤ α) :
    Tendsto (fun n ↦ missProbMatrix (acceptRegion (scalarCounterexampleM n) (γ n))
      (scalarCounterexampleV n)) atTop (𝓝 1) := by
  have hν := scalarDualVar_spec
  let C : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) * Real.log 2 - 2 * γ n)
  have hacc (n : ℕ) : acceptRegion (scalarCounterexampleM n) (γ n) =
      { y : EuclideanSpace ℝ (Fin n) | ‖y‖ ^ 2 ≤ C n } :=
    scalarCounterexampleM_def n ▸ acceptRegion_two_smul_one_eq n (γ n)
  let δ : ℝ := (1 - scalarDualVar) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hν.2.1]
  let η : ℝ := (1 - scalarDualVar) / (2 * scalarDualVar)
  have hη : 0 < η := div_pos (by linarith [hν.2.1]) (by linarith [hν.1])
  have hratio : (1 - δ) / scalarDualVar = 1 + η := by
    dsimp [δ, η]; field_simp [hν.1.ne']; ring
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / (δ ^ 2 * (1 - α)))
  have hC_ge : ∀ n ≥ max N0 1, (1 - δ) * (n : ℝ) ≤ C n := by
    intro n hn; by_contra hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N0 1) hn)
    have hN0_lt : 2 / (δ ^ 2 * (1 - α)) < (n : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left N0 1) hn))
    have hC_lt : C n < (1 - δ) * (n : ℝ) := not_le.mp hlt
    have hsub : acceptRegion (scalarCounterexampleM n) (γ n) ⊆
        { y : EuclideanSpace ℝ (Fin n) | δ * (n : ℝ) ≤ |‖y‖ ^ 2 - (n : ℝ)| } := fun y hy ↦ by
      rw [hacc n, Set.mem_ofPred_eq] at hy
      change δ * (n : ℝ) ≤ |‖y‖ ^ 2 - (n : ℝ)|
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    have hsum := measureReal_add_measureReal_compl (μ := noiseLaw n)
      (measurableSet_acceptRegion (scalarCounterexampleM n) (γ n))
    simp only [probReal_univ] at hsum
    have hprob_ge : 1 - α ≤ (noiseLaw n).real (acceptRegion (scalarCounterexampleM n) (γ n)) := by
      have := hγ n; rw [falseAlarmProb_def] at this; linarith
    have hle := (hprob_ge.trans (measureReal_mono hsub (measure_ne_top _ _))).trans
      (normSq_chebyshev_noiseLaw n (mul_pos hδ hn_pos))
    rw [show 2 * (n : ℝ) / (δ * (n : ℝ)) ^ 2 = 2 / (δ ^ 2 * (n : ℝ)) from by
      field_simp [hn_pos.ne', hδ.ne']] at hle
    have h1 : 2 < (n : ℝ) * (δ ^ 2 * (1 - α)) :=
      (div_lt_iff₀ (mul_pos (sq_pos_of_ne_zero hδ.ne') (sub_pos.mpr hα1))).mp hN0_lt
    have hlt_1α : 2 / (δ ^ 2 * (n : ℝ)) < 1 - α :=
      (div_lt_iff₀ (mul_pos (sq_pos_of_ne_zero hδ.ne') hn_pos)).mpr (by linarith)
    linarith
  have htail : ∀ n ≥ max N0 1, 1 - 2 / (η ^ 2 * (n : ℝ)) ≤
      missProbMatrix (acceptRegion (scalarCounterexampleM n) (γ n))
        (scalarCounterexampleV n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N0 1) hn)
    have hCn := hC_ge n hn
    have hscale : (noiseLaw n).map (fun z : EuclideanSpace ℝ (Fin n) ↦ √scalarDualVar • z) =
        altLaw (scalarCounterexampleV n) := by
      have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian (ι := Fin n)
        0 Matrix.PosSemidef.one 0 (√scalarDualVar)
      simp only [smul_zero, add_zero, zero_add, Real.sq_sqrt hν.1.le] at hmap
      rw [noiseLaw_def, altLaw_def, scalarCounterexampleV_def, hmap]
    have hmiss_eq :
        missProbMatrix (acceptRegion (scalarCounterexampleM n) (γ n)) (scalarCounterexampleV n) =
          (noiseLaw n).real { z : EuclideanSpace ℝ (Fin n) | scalarDualVar * ‖z‖ ^ 2 ≤ C n } := by
      rw [missProbMatrix_def, ← hscale, measureReal_def,
        Measure.map_apply (by fun_prop) (measurableSet_acceptRegion _ _), measureReal_def]
      congr 2; ext z
      rw [Set.mem_preimage, hacc n, Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hν.1.le]
    have hcompl_sub : { z : EuclideanSpace ℝ (Fin n) | scalarDualVar * ‖z‖ ^ 2 ≤ C n }ᶜ ⊆
        { z : EuclideanSpace ℝ (Fin n) | η * (n : ℝ) ≤ |‖z‖ ^ 2 - (n : ℝ)| } := fun z hz ↦ by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      change η * (n : ℝ) ≤ |‖z‖ ^ 2 - (n : ℝ)|
      have h1 : (1 + η) * (n : ℝ) = (1 - δ) * (n : ℝ) / scalarDualVar := by rw [← hratio]; ring
      have h2 := div_le_div_of_nonneg_right hCn hν.1.le
      have h3 : C n / scalarDualVar < ‖z‖ ^ 2 := (div_lt_iff₀' hν.1).mpr hz
      exact le_trans (by linarith) (le_abs_self (‖z‖ ^ 2 - (n : ℝ)))
    have hmeas : MeasurableSet
        { z : EuclideanSpace ℝ (Fin n) | scalarDualVar * ‖z‖ ^ 2 ≤ C n } :=
      (measurable_const.mul (continuous_norm.measurable.pow_const 2)) measurableSet_Iic
    have hsum := measureReal_add_measureReal_compl (μ := noiseLaw n) hmeas
    simp only [probReal_univ] at hsum
    have hcheb := normSq_chebyshev_noiseLaw n (mul_pos hη hn_pos)
    rw [show 2 * (n : ℝ) / (η * (n : ℝ)) ^ 2 = 2 / (η ^ 2 * (n : ℝ)) from by
      field_simp [hn_pos.ne', hη.ne']] at hcheb
    linarith [hmiss_eq, hsum, (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans hcheb]
  have hlim_low : Tendsto (fun n : ℕ ↦ 1 - 2 / (η ^ 2 * (n : ℝ))) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ ↦ 2 / (η ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / η ^ 2)
      rw [mul_zero] at h0
      exact h0.congr fun n ↦ by dsimp; ring
    simpa using tendsto_const_nhds.sub ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds
    (eventually_atTop.mpr ⟨max N0 1, htail⟩)
    (Eventually.of_forall fun n ↦ missProbMatrix_le_one _ _)

/-- For any `0 < α < 1` and any level-`α` LRT threshold sequence `γ`, `LRTRateClass` fails for
`M_n = 2 I_n` against `{2 I_n, ν₂ I_n}`. -/
theorem scalarCounterexample_not_lrtRateClass {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {γ : ℕ → ℝ}
    (hγ : ∀ n, falseAlarmProb (acceptRegion (scalarCounterexampleM n) (γ n)) ≤ α) :
    ¬ LRTRateClass α scalarCounterexampleM
      (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n})
      (fun n ↦ acceptRegion (scalarCounterexampleM n) (γ n)) := by
  intro hlrt; rw [lrtRateClass_def] at hlrt; rcases hlrt with ⟨_, _, _, d, hlim_s, hlim_D⟩
  obtain ⟨hI, hII, _⟩ := scalarCounterexample_assumptions
  have hI_M := assumptionI_comp hI (fun _ : Unit ↦ true)
  have hII_M := assumptionII_mono hII fun _ ↦ Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hd_eq : d = -(klScalarDiv 2) / 2 :=
    tendsto_nhds_unique hlim_s (tendsto_log_simpleMissProb_div_n hI_M hII_M hα0 hα1)
  have hmiss_comp_1 : Tendsto (fun n ↦ missProb (acceptRegion (scalarCounterexampleM n) (γ n))
      {scalarCounterexampleM n, scalarCounterexampleV n}) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (scalarCounterexample_lrt_missProbMatrix_tendsto_one hα1 hγ) tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ missProbMatrix_le_missProb (Set.mem_insert_of_mem _ rfl))
      (Eventually.of_forall fun _ ↦ missProb_le_one _ _ ⟨_, Set.mem_insert _ _⟩)
  have hlog1 : Tendsto (fun n : ℕ ↦ Real.log (missProb (acceptRegion (scalarCounterexampleM n)
      (γ n)) {scalarCounterexampleM n, scalarCounterexampleV n})) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hmiss_comp_1
  rw [Real.log_one] at hlog1
  have hd_0 : d = 0 := tendsto_nhds_unique hlim_D
    (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog1)
  linarith [hd_eq, hd_0, klScalarDiv_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]

/-- Exponential growth of `fFactor (2 I_n) (ν₂ I_n) = (2 / √(2 + ν₂))^n` with `2 / √(2 + ν₂) > 1`,
showing `V_n ∉ {f ≤ e^{o(n)}}` despite `MinimaxRateClass`. -/
theorem scalarCounterexample_fFactor_exponential_growth :
    1 < 2 / √(2 + scalarDualVar) ∧
    (∀ n, (1 + (scalarCounterexampleV n)⁻¹ - (scalarCounterexampleM n)⁻¹).PosDef) ∧
    (∀ n, fFactor (scalarCounterexampleM n) (scalarCounterexampleV n) =
      (2 / √(2 + scalarDualVar)) ^ n) := by
  have hν := scalarDualVar_spec
  have hbase_gt : 1 < 2 / √(2 + scalarDualVar) := by
    have hsqrt_lt : √(2 + scalarDualVar) < 2 := by
      nth_rw 2 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by linarith [hν.1]) (by linarith [hν.2.1])
    exact (one_lt_div (Real.sqrt_pos.mpr (by linarith [hν.1]))).mpr hsqrt_lt
  refine ⟨hbase_gt, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [scalarCounterexampleM_def, scalarCounterexampleV_def]
    exact posDef_one_add_smul_inv_sub (by norm_num) hν.1.ne'
      (by have := inv_pos.mpr hν.1; linarith)
  · rw [scalarCounterexampleM_def, scalarCounterexampleV_def,
      fFactor_smul_one n (by norm_num : (0 : ℝ) < 2) (by linarith [hν.1])]
    rw [show 2 / (1 + scalarDualVar * (1 - (2 : ℝ)⁻¹)) = 2 ^ 2 / (2 + scalarDualVar) by
        field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]

/-- **Refutation of Theorem 1 (Eq. (25) outer) and Example 1 (Eq. (99))**:
Under all standing hypotheses (`AssumptionI`, `AssumptionII`, `Commute`, `0 < α < 1`),
`{2 I_n, ν₂ I_n}` belongs to `MinimaxRateClass` for `M_n = 2 I_n`, yet fails `LRTRateClass` for
every level-`α` LRT threshold sequence `γ` and has exponentially growing `fFactor`. -/
theorem theorem_1_outer_and_example_1_refuted {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    AssumptionI (fun b : Bool ↦ fun n ↦
      if b then scalarCounterexampleM n else scalarCounterexampleV n) (fun _ ↦ klScalarDiv 2) ∧
    AssumptionII (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n}) ∧
    (∀ n, Commute (scalarCounterexampleM n) (scalarCounterexampleV n)) ∧
    MinimaxRateClass α scalarCounterexampleM
      (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n}) ∧
    (∀ γ : ℕ → ℝ, (∀ n, falseAlarmProb (acceptRegion (scalarCounterexampleM n) (γ n)) ≤ α) →
      ¬ LRTRateClass α scalarCounterexampleM
        (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n})
        (fun n ↦ acceptRegion (scalarCounterexampleM n) (γ n))) ∧
    (1 < 2 / √(2 + scalarDualVar) ∧
      ∀ n, fFactor (scalarCounterexampleM n) (scalarCounterexampleV n) =
        (2 / √(2 + scalarDualVar)) ^ n) := by
  obtain ⟨hI, hII, hcomm⟩ := scalarCounterexample_assumptions
  obtain ⟨hbase, _, hf⟩ := scalarCounterexample_fFactor_exponential_growth
  exact ⟨hI, hII, hcomm, scalarCounterexample_minimaxRateClass hα0 hα1,
    fun _ hγ ↦ scalarCounterexample_not_lrtRateClass hα0 hα1 hγ, hbase, hf⟩

/-! ### 3. Counterexample to reverse LRT inclusion (Eq. (25)) -/

/-- Reference diagonal sequence `M_n = diag(1/2, 2, ..., 2)` for the reverse LRT inclusion
counterexample. -/
def diagCounterexampleM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n ↦ if i.val = 0 then (1 / 2 : ℝ) else 2)

theorem diagCounterexampleM_def (n : ℕ) :
    diagCounterexampleM n =
      Matrix.diagonal (fun i : Fin n ↦ if i.val = 0 then (1 / 2 : ℝ) else 2) := by rfl

/-- Competitor diagonal sequence `V_n = diag(1, 2, ..., 2)` belonging to `ℳ_n^{LR}(M_n)` while
violating `I_n + V_n⁻¹ - M_n⁻¹ > 0`. -/
def diagCounterexampleV (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n ↦ if i.val = 0 then (1 : ℝ) else 2)

theorem diagCounterexampleV_def (n : ℕ) :
    diagCounterexampleV n =
      Matrix.diagonal (fun i : Fin n ↦ if i.val = 0 then (1 : ℝ) else 2) := by rfl

private lemma diagCounterexampleM_pos (n : ℕ) (i : Fin n) :
    0 < (if i.val = 0 then (1 / 2 : ℝ) else 2) := by
  split_ifs <;> norm_num

private lemma diagCounterexampleV_pos (n : ℕ) (i : Fin n) :
    0 < (if i.val = 0 then (1 : ℝ) else 2) := by
  split_ifs <;> norm_num

theorem diagCounterexample_assumptions :
    AssumptionI (fun b : Bool ↦ fun n ↦
      if b then diagCounterexampleM n else diagCounterexampleV n) (fun _ ↦ klScalarDiv 2) ∧
    AssumptionII (fun n ↦ {diagCounterexampleM n, diagCounterexampleV n}) ∧
    ∀ n, Commute (diagCounterexampleM n) (diagCounterexampleV n) := by
  have hI : AssumptionI (fun b : Bool ↦ fun n ↦
      if b then diagCounterexampleM n else diagCounterexampleV n) (fun _ ↦ klScalarDiv 2) := by
    rw [assumptionI_iff]
    refine ⟨fun _ ↦ klScalarDiv_pos (by norm_num) (by norm_num),
      fun b n ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact Matrix.posDef_diagonal_iff.mpr (diagCounterexampleV_pos n)
        · exact Matrix.posDef_diagonal_iff.mpr (diagCounterexampleM_pos n),
      fun ε hε ↦ ?_⟩
    let K : ℝ := max |klScalarDiv (1 / 2) - klScalarDiv 2| |klScalarDiv 1 - klScalarDiv 2|
    obtain ⟨N0, hN0⟩ := exists_nat_gt (K / ε)
    refine ⟨max N0 1, fun n hn b hApd ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N0 1) hn)
    have hK_lt : K < (n : ℝ) * ε := (div_lt_iff₀ hε).mp
      (lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left N0 1) hn)))
    have hkl_sum : ∑ i : Fin n, klScalarDiv (hApd.1.eigenvalues i) =
        2 * klDivOne (if b then diagCounterexampleM n else diagCounterexampleV n) := by
      rw [klDivOne_eq_sum_eigenvalues hApd]; ring
    rw [hkl_sum]
    obtain ⟨m, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.succ_le_iff.mp (le_trans (le_max_right N0 1) hn)).ne'
    have hbound : ∀ {d : Fin (m + 1) → ℝ}, (∀ i, 0 < d i) →
        (d 0 = 1 / 2 ∨ d 0 = 1) → (∀ j : Fin m, d j.succ = 2) →
        |((m + 1 : ℕ) : ℝ)⁻¹ * (2 * klDivOne (Matrix.diagonal d)) - klScalarDiv 2| < ε :=
      fun {d} hd h0 hj ↦ by
      have hm_cast : (m : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [two_mul_klDivOne_diagonal hd, Fin.sum_univ_succ]
      simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_cast]
      rw [show ((m + 1 : ℕ) : ℝ)⁻¹ * (klScalarDiv (d 0) +
          (((m + 1 : ℕ) : ℝ) - 1) * klScalarDiv 2) - klScalarDiv 2 =
          ((m + 1 : ℕ) : ℝ)⁻¹ * (klScalarDiv (d 0) - klScalarDiv 2) from by
        field_simp [hn_pos.ne']; ring, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hle_K : |klScalarDiv (d 0) - klScalarDiv 2| ≤ K := by
        rcases h0 with h0 | h0 <;> rw [h0] <;> [exact le_max_left _ _; exact le_max_right _ _]
      exact (mul_le_mul_of_nonneg_left hle_K (inv_nonneg.mpr hn_pos.le)).trans_lt
        ((inv_mul_lt_iff₀ hn_pos).mpr hK_lt)
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact diagCounterexampleV_def _ ▸ hbound (diagCounterexampleV_pos _) (Or.inr rfl) fun _ ↦ rfl
    · exact diagCounterexampleM_def _ ▸ hbound (diagCounterexampleM_pos _) (Or.inl rfl) fun _ ↦ rfl
  have hII : AssumptionII (fun n ↦ {diagCounterexampleM n, diagCounterexampleV n}) := by
    rw [assumptionII_def]
    refine ⟨1, one_pos, 2, by norm_num, 1, fun n hn A hA ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.succ_le_iff.mp hn).ne'
    have hsum_le : ∀ {d : Fin (m + 1) → ℝ}, (∀ i, 0 < d i) →
        d 0 = 1 / 2 ∨ d 0 = 1 → (∀ j : Fin m, d j.succ = 2) →
        ((m + 1 : ℕ) : ℝ)⁻¹ * eigInvSubOnePowerSum 2 (Matrix.diagonal d) ≤ 2 :=
      fun {d} hd h0 hj ↦ by
      rw [eigInvSubOnePowerSum_two_diagonal hd, Fin.sum_univ_succ]
      have hhead : ((d 0)⁻¹ - 1) ^ 2 ≤ 1 := by rcases h0 with h0 | h0 <;> rw [h0] <;> norm_num
      have htail : ∑ j : Fin m, ((d j.succ)⁻¹ - 1) ^ 2 = (m : ℝ) * (1 / 4 : ℝ) := by
        simp [hj]; norm_num
      have hle : ((d 0)⁻¹ - 1) ^ 2 + (m : ℝ) * (1 / 4 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; push_cast; linarith
      rw [htail]; exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)).trans
        (by rw [mul_left_comm, inv_mul_cancel₀ hn_pos.ne', mul_one])
    rcases hA with rfl | rfl
    · exact diagCounterexampleM_def _ ▸ hsum_le (diagCounterexampleM_pos _) (Or.inl rfl) fun _ ↦ rfl
    · exact diagCounterexampleV_def _ ▸ hsum_le (diagCounterexampleV_pos _) (Or.inr rfl) fun _ ↦ rfl
  exact ⟨hI, hII, fun n ↦ by
    rw [diagCounterexampleM_def, diagCounterexampleV_def, Commute, SemiconjBy,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]⟩

/-- Under `M_n = diag(1/2, 2, ..., 2)` and `V_n = diag(1, 2, ..., 2)`, the canonical level-`α`
LRT acceptance region for `M_n` achieves `LRTRateClass` (and hence `MinimaxRateClass`) for
`{M_n, V_n}` at every `0 < α < 1`. -/
theorem diagCounterexample_lrtRateClass {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    LRTRateClass α diagCounterexampleM
      (fun n ↦ {diagCounterexampleM n, diagCounterexampleV n})
      (fun n ↦ acceptRegion (diagCounterexampleM n)
        (klDivOne (diagCounterexampleM n) - mu0 α (diagCounterexampleM n))) := by
  obtain ⟨hI, hII, _⟩ := diagCounterexample_assumptions
  have hI_M := assumptionI_comp hI (fun _ : Unit ↦ true)
  have hII_M := assumptionII_mono hII fun _ ↦ Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hM_pd : ∀ n, (diagCounterexampleM n).PosDef :=
    fun n ↦ diagCounterexampleM_def n ▸ Matrix.posDef_diagonal_iff.mpr (diagCounterexampleM_pos n)
  have hV_pd : ∀ n, (diagCounterexampleV n).PosDef :=
    fun n ↦ diagCounterexampleV_def n ▸ Matrix.posDef_diagonal_iff.mpr (diagCounterexampleV_pos n)
  let D : ∀ n, Set (EuclideanSpace ℝ (Fin n)) := fun n ↦ acceptRegion (diagCounterexampleM n)
    (klDivOne (diagCounterexampleM n) - mu0 α (diagCounterexampleM n))
  have hD : ∀ n, MeasurableSet (D n) ∧ falseAlarmProb (D n) ≤ α := fun n ↦
    ⟨measurableSet_acceptRegion _ _, falseAlarmProb_acceptRegion_mu0_le hα0 hα1 _⟩
  have hlim_s := tendsto_log_simpleMissProb_div_n hI_M hII_M hα0 hα1
  have hrpow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (2 : ℝ) ^ r ≤ 1 + r := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (sub_nonneg.mpr hr1) hr0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]; linarith
  let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 1)⁻¹
  have hr_bounds (n : ℕ) : 0 ≤ r n ∧ r n < 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])),
      sub_lt_self 1 (by positivity)⟩
  have hmissV_le (n : ℕ) (hn : 1 ≤ n) :
      missProbMatrix (D n) (diagCounterexampleV n) ≤
        Real.exp (-r n * (klDivOne (diagCounterexampleM n) - mu0 α (diagCounterexampleM n))) *
          ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have hch := missProbMatrix_acceptRegion_le_chernoff_diagonal (diagCounterexampleM_pos n)
      (diagCounterexampleV_pos n) (klDivOne (diagCounterexampleM n) - mu0 α (diagCounterexampleM n))
      (hr_bounds n).1 fun i ↦ by
        rcases hr_bounds n with ⟨hr0, hr1⟩; split_ifs <;> norm_num <;> linarith
    rw [← diagCounterexampleM_def, ← diagCounterexampleV_def] at hch
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.succ_le_iff.mp hn).ne'
    have ⟨hr0, hr1⟩ := hr_bounds (m + 1)
    have hhead : (1 / 2 : ℝ) ^ (r (m + 1) / 2) * (1 - r (m + 1) * ((1 / 2 : ℝ)⁻¹ - 1) * 1) ^
        (-1 / 2 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [show 1 - r (m + 1) * ((1 / 2 : ℝ)⁻¹ - 1) * 1 = (((m + 1 : ℕ) : ℝ) + 1)⁻¹ from by
          dsimp [r]; ring, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_inv]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith))
    have htail : (2 : ℝ) ^ (r (m + 1) / 2) *
        (1 - r (m + 1) * ((2 : ℝ)⁻¹ - 1) * 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
      rw [show 1 - r (m + 1) * ((2 : ℝ)⁻¹ - 1) * 2 = 1 + r (m + 1) from by ring,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by linarith)]
      have hsqrt := Real.rpow_le_rpow (by positivity) (hrpow_le hr0 hr1.le)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (by norm_num), mul_one_div] at hsqrt
      exact mul_inv_le_one_of_le₀ hsqrt (by positivity)
    have htail_nn : 0 ≤ (2 : ℝ) ^ (r (m + 1) / 2) *
        (1 - r (m + 1) * ((2 : ℝ)⁻¹ - 1) * 2) ^ (-1 / 2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _)
    refine hch.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
    exact (mul_le_mul hhead (Finset.prod_le_one₀ (fun _ _ ↦ htail_nn) fun _ _ ↦ htail)
      (Finset.prod_nonneg fun _ _ ↦ htail_nn) (by positivity)).trans_eq (mul_one _)
  have hkl_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * klDivOne (diagCounterexampleM n))
      atTop (𝓝 ((klScalarDiv 2) / 2)) := by
    have ht := (tendsto_stein_limit hI_M hII_M).1.neg; rw [neg_div, neg_neg] at ht; simpa using ht
  have hmu_lim := tendsto_mu0_div_n_zero hI_M hII_M hM_pd hα0 hα1
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))))
  have hlog_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (((n : ℝ) + 1) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa [mul_zero, neg_div] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
      (eventually_atTop.mpr ⟨1, fun n _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Real.log_nonneg (Real.one_le_rpow (by linarith) (by norm_num)))⟩) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ) + 1) ^ (1 / 2 : ℝ))
    have h2 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        show (2 : ℝ) * √(n : ℝ) = √(4 * (n : ℝ)) from by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
    calc (n : ℝ)⁻¹ * Real.log (((n : ℝ) + 1) ^ (1 / 2 : ℝ))
        ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr; linarith
      _ = 2 * (n : ℝ) ^ (-1 / 2 : ℝ) := by
          rw [← Real.rpow_neg_one (n : ℝ), show (-1 / 2 : ℝ) = -1 + 1 / 2 by norm_num,
            Real.rpow_add hn_pos]; ring
  let B : ℕ → ℝ := fun n ↦ Real.exp (-r n * (klDivOne (diagCounterexampleM n) -
    mu0 α (diagCounterexampleM n))) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)
  let A : ℕ → ℝ := fun n ↦ Real.exp (-klDivOne (diagCounterexampleM n) +
    mu0 α (diagCounterexampleM n))
  have hlim_B : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (B n))
      atTop (𝓝 (-(klScalarDiv 2) / 2)) := by
    rw [show (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (B n)) = fun n : ℕ ↦
        -r n * ((n : ℝ)⁻¹ * klDivOne (diagCounterexampleM n)) +
          r n * ((n : ℝ)⁻¹ * mu0 α (diagCounterexampleM n)) +
          (n : ℝ)⁻¹ * Real.log (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) from funext fun n ↦ by
      dsimp [B]; rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring]
    simpa [neg_div] using ((hr_lim.neg.mul hkl_lim).add (hr_lim.mul hmu_lim)).add hlog_lim
  have hlim_A : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (A n))
      atTop (𝓝 (-(klScalarDiv 2) / 2)) := by
    rw [show (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (A n)) = fun n : ℕ ↦
        -(n : ℝ)⁻¹ * klDivOne (diagCounterexampleM n) +
          (n : ℝ)⁻¹ * mu0 α (diagCounterexampleM n) from funext fun n ↦ by
      dsimp [A]; rw [Real.log_exp]; ring]
    simpa using (tendsto_stein_limit hI_M hII_M).1.add hmu_lim
  have hmp_low (n : ℕ) : simpleMissProb α (diagCounterexampleM n) ≤
      missProb (D n) {diagCounterexampleM n, diagCounterexampleV n} :=
    (simpleMissProb_le_missProbMatrix (hD n).1 (hD n).2).trans
      (missProbMatrix_le_missProb (Set.mem_insert _ _))
  have hlim_D : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      (missProb (D n) {diagCounterexampleM n, diagCounterexampleV n}))
      atTop (𝓝 (-(klScalarDiv 2) / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_s
      (by simpa [max_self] using hlim_A.max hlim_B) ?_ ?_
    · filter_upwards with n
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (simpleMissProb_pos hα0.le hα1 (hM_pd n)) (hmp_low n))
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hmp_pos : 0 < missProb (D n) {diagCounterexampleM n, diagCounterexampleV n} :=
        (simpleMissProb_pos hα0.le hα1 (hM_pd n)).trans_le (hmp_low n)
      have hsup :
          missProb (D n) {diagCounterexampleM n, diagCounterexampleV n} ≤ max (A n) (B n) := by
        rw [missProb_def]; refine csSup_le ⟨_, _, Set.mem_insert _ _, rfl⟩ ?_
        rintro _ ⟨M, rfl | rfl, rfl⟩
        · exact (missProbMatrix_acceptRegion_le_exp (hM_pd n) _).trans (le_max_left _ _)
        · exact (hmissV_le n hn).trans (le_max_right _ _)
      rcases le_max_iff.mp hsup with h | h
      · exact le_max_of_le_left (mul_le_mul_of_nonneg_left
          (Real.log_le_log hmp_pos h) (inv_nonneg.mpr (Nat.cast_nonneg n)))
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left
          (Real.log_le_log hmp_pos h) (inv_nonneg.mpr (Nat.cast_nonneg n)))
  rw [lrtRateClass_def]
  exact ⟨hD, fun _ ↦ Set.mem_insert _ _,
    by rintro n A (rfl | rfl) <;> [exact hM_pd n; exact hV_pd n],
    -(klScalarDiv 2) / 2, hlim_s, hlim_D⟩

/-- **Refutation of the reverse LRT inclusion in Theorem 1 (Eq. (25))**:
Under all standing hypotheses (`AssumptionI`, `AssumptionII`, `Commute`, `0 < α < 1`),
`{M_n, V_n}` with `M_n = diag(1/2, 2, ..., 2)` and `V_n = diag(1, 2, ..., 2)` belongs to
`LRTRateClass` (and `MinimaxRateClass`), yet for every `n ≥ 1`, `I_n + V_n⁻¹ - M_n⁻¹` fails to be
positive definite and `p_{V_n} / p_{M_n}` is not integrable under `P_{I_n}`. -/
theorem theorem_1_reverse_lrt_inclusion_refuted {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    AssumptionI (fun b : Bool ↦ fun n ↦
      if b then diagCounterexampleM n else diagCounterexampleV n) (fun _ ↦ klScalarDiv 2) ∧
    AssumptionII (fun n ↦ {diagCounterexampleM n, diagCounterexampleV n}) ∧
    (∀ n, Commute (diagCounterexampleM n) (diagCounterexampleV n)) ∧
    LRTRateClass α diagCounterexampleM
      (fun n ↦ {diagCounterexampleM n, diagCounterexampleV n})
      (fun n ↦ acceptRegion (diagCounterexampleM n)
        (klDivOne (diagCounterexampleM n) - mu0 α (diagCounterexampleM n))) ∧
    MinimaxRateClass α diagCounterexampleM
      (fun n ↦ {diagCounterexampleM n, diagCounterexampleV n}) ∧
    (∀ n ≥ 1, ¬ (1 + (diagCounterexampleV n)⁻¹ - (diagCounterexampleM n)⁻¹).PosDef ∧
      ¬ Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        multivariateGaussianPDFReal 0 (diagCounterexampleV n) y /
          multivariateGaussianPDFReal 0 (diagCounterexampleM n) y) (noiseLaw n)) := by
  obtain ⟨hI, hII, hcomm⟩ := diagCounterexample_assumptions
  have hlrt := diagCounterexample_lrtRateClass hα0 hα1
  refine ⟨hI, hII, hcomm, hlrt, hlrt.minimaxRateClass hα0.le hα1, fun n hn ↦ ?_⟩
  have hnot : ¬ (1 + (diagCounterexampleV n)⁻¹ - (diagCounterexampleM n)⁻¹).PosDef := by
    refine not_posDef_of_entry_nonpos ⟨0, hn⟩ ?_
    rw [diagCounterexampleM_def, diagCounterexampleV_def,
      inv_diagonal (fun i ↦ (diagCounterexampleM_pos n i).ne'),
      inv_diagonal (fun i ↦ (diagCounterexampleV_pos n i).ne')]; simp; norm_num
  exact ⟨hnot, not_integrable_pdfRatio_noiseLaw_of_not_posDef
    (diagCounterexampleM_def n ▸ Matrix.posDef_diagonal_iff.mpr (diagCounterexampleM_pos n))
    (diagCounterexampleV_def n ▸ Matrix.posDef_diagonal_iff.mpr (diagCounterexampleV_pos n)) hnot⟩

end Papers.arxiv_2104_06355

end
