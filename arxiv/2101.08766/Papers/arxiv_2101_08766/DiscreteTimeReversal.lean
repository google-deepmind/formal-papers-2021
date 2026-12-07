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

public import Papers.arxiv_2101_08766.DiscreteAdjointPathIntegral

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Onsager–Machlup Bridge, Gaussian `k`-Integration, and Time-Reversal Dualities

Finite-dimensional Berezin–Lebesgue calculus connecting forward and adjoint discrete-time SUSY
path integrals (`arXiv:2101.08766v4`):

1. **Onsager–Machlup bridge and Gaussian `k`-integration**:
   `omWeight_bridge_bosonic`, `omWeight_gaussian_k_integral`, `omWeight_gaussian_k_linear_integral`.
2. **Grassmann time-reversal invariance and `k`-contour shift**:
   `trGrassmannLin`, `det_trGrassmannLin`, `berezinIntegral_trGrassmannLin`,
   `map_trGrassmannLin_grassmannExp_quad`, `tr_contour_shift_cexp`,
   `tr_contour_shift_linear_mul_cexp`.
-/

public section

open scoped ExteriorAlgebra Matrix
open MeasureTheory Superalgebra CliffordAlgebra

namespace Papers.arxiv_2101_08766

section OMBridgeAndTR

/-- Pointwise Onsager–Machlup bosonic bridge: when `η_p = u_p + (D gradH)_p` and the forward and
adjoint Grassmann determinants balance `det M = exp(T⁻¹ ∑ u_p gradH_p) det B`, all
Grassmann-independent observables `f(h, k)` have equal forward and adjoint path expectations. -/
theorem omWeight_bridge_bosonic {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ)
    (hDetEq : ∀ h,
      (corrSusyMat K (fun v p ↦ u v p + ∑ q, D p q * gradH v q) h).det =
        Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
          (corrAdjSusyMat K D u gradH h).det)
    (f : (Fin K → ℝ) → (Fin K → ℝ) → ℂ) :
    pathExpectation K
        (corrSusyWeight K D T (fun v p ↦ u v p + ∑ q, D p q * gradH v q))
        (fun h k ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (f h k)) =
      pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (f h k)) := by
  let η : (Fin K → ℝ) → Fin K → ℝ := fun v p ↦ u v p + ∑ q, D p q * gradH v q
  have hpt (h k : Fin K → ℝ) :
      berezinIntegral K (algebraMap ℂ (ComplexGrassmannAlgebra K) (f h k) *
          corrSusyWeight K D T η h k) =
        berezinIntegral K (algebraMap ℂ (ComplexGrassmannAlgebra K) (f h k) *
          corrAdjSusyWeight K D T u gradH h k) := by
    rw [corrSusyWeight_eq_smul_exp, corrAdjSusyWeight_eq_smul_exp, ← Algebra.smul_def,
      ← Algebra.smul_def, map_smul, map_smul, map_smul, map_smul, berezinIntegral_exp_quadratic,
      berezinIntegral_exp_quadratic, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hDetEq h]
    have hbos : -corrAdjSusyBos K D T u gradH h k = -corrSusyBos K D T η h k +
        ((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ) := by
      dsimp only [η]; rw [corrAdjSusyBos_def, corrSusyBos_def]
      push_cast; ring
    rw [hbos, Complex.exp_add]; ring
  rw [pathExpectation_def, pathIntegral_def, pathExpectation_def, pathIntegral_def]
  exact integral_congr_ae (ae_of_all _ fun h ↦
    integral_congr_ae (ae_of_all _ fun k ↦ hpt h k))

private lemma diag_quad_sum {K : ℕ} (d k : Fin K → ℝ) :
    (∑ p : Fin K, ∑ q : Fin K, ((Matrix.diagonal d p q : ℝ) : ℂ) * (k p : ℂ) * (k q : ℂ)) =
      ∑ p : Fin K, (d p : ℂ) * (k p : ℂ) ^ 2 := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · simp [sq, mul_assoc]
  · intro q _ hq; simp [hq.symm]
  · intro h'; exact (h' (Finset.mem_univ p)).elim

/-- Expansion of `-corrSusyBos` for a diagonal diffusion matrix `Matrix.diagonal d`. -/
theorem neg_corrSusyBos_diag {K : ℕ} (d : Fin K → ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    -corrSusyBos K (Matrix.diagonal d) T η h k =
      -∑ p : Fin K, ((T : ℂ) * (d p : ℂ)) * (k p : ℂ) ^ 2 +
        ∑ p : Fin K, (-Complex.I * (η h p : ℂ)) * (k p : ℂ) := by
  simp only [corrSusyBos_def, diag_quad_sum, Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Exact Gaussian `k`-integration of `corrSusyWeight` for diagonal diffusion `D = diagonal d`
with `d p > 0` and `T > 0`, yielding the discrete Onsager–Machlup weight times `det M`. -/
theorem omWeight_gaussian_k_integral {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p)
    {T : ℝ} (hT : 0 < T) (η : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) :
    ∫ k : Fin K → ℝ, berezinIntegral K (corrSusyWeight K (Matrix.diagonal d) T η h k) =
      (∏ p : Fin K, (Real.pi / ((T : ℂ) * (d p : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (-(η h p : ℂ) ^ 2 / (4 * (T : ℂ) * (d p : ℂ)))) *
        (corrSusyMat K η h).det := by
  have hber (k : Fin K → ℝ) :
      berezinIntegral K (corrSusyWeight K (Matrix.diagonal d) T η h k) =
        Complex.exp (-∑ p : Fin K, ((T : ℂ) * (d p : ℂ)) * (k p : ℂ) ^ 2 +
          ∑ p : Fin K, (-Complex.I * (η h p : ℂ)) * (k p : ℂ)) *
          (corrSusyMat K η h).det := by
    rw [corrSusyWeight_eq_smul_exp, map_smul, berezinIntegral_exp_quadratic, smul_eq_mul,
      neg_corrSusyBos_diag]
  simp_rw [hber, integral_mul_const]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun p ↦ (T : ℂ) * (d p : ℂ))
    (fun p ↦ by simp [mul_pos hT (hd p)]) (fun p ↦ -Complex.I * (η h p : ℂ))]
  congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
  congr 2; rw [mul_pow, neg_sq, Complex.I_sq]; ring

/-- Integrability of `(k r : ℂ) * exp (-∑ b_p k_p^2 + ∑ (-i γ_p) k_p)` for `b_p > 0`. -/
theorem integrable_kr_cexp {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p)
    (γ : Fin K → ℝ) (r : Fin K) :
    Integrable (fun k : Fin K → ℝ ↦ (k r : ℂ) * Complex.exp (-∑ p : Fin K,
      (b p : ℂ) * (k p : ℂ) ^ 2 + ∑ p : Fin K, (-Complex.I * (γ p : ℂ)) * (k p : ℂ))) := by
  let G := fun k : Fin K → ℝ ↦ Complex.exp (-∑ p : Fin K,
    (b p : ℂ) * (k p : ℂ) ^ 2 + ∑ p : Fin K, (-Complex.I * (γ p : ℂ)) * (k p : ℂ))
  have hG_int : Integrable G :=
    GaussianFourier.integrable_cexp_neg_sum_mul_add (fun p ↦ by simp [hb p]) _
  let a : ℝ := b r / 2
  have ha : 0 < a := div_pos (hb r) two_pos
  let b' : Fin K → ℂ := fun p ↦ if p = r then (a : ℂ) else (b p : ℂ)
  have hb'_pos : ∀ p, 0 < (b' p).re := fun p ↦ by
    by_cases hp : p = r <;> simp [b', hp, ha, hb p]
  have hbd_int : Integrable (fun k ↦ ‖G k‖ + a⁻¹ *
      ‖Complex.exp (-∑ p, b' p * (k p : ℂ) ^ 2 + ∑ p, (-Complex.I * (γ p : ℂ)) * k p)‖) :=
    hG_int.norm.add ((GaussianFourier.integrable_cexp_neg_sum_mul_add hb'_pos _).norm.const_mul _)
  refine hbd_int.mono'
    ((Complex.ofRealCLM.continuous.comp (continuous_apply r)).aestronglyMeasurable.mul
      hG_int.aestronglyMeasurable) (ae_of_all _ fun k ↦ ?_)
  have him : (∑ p : Fin K, (-Complex.I * (γ p : ℂ)) * (k p : ℂ)).re = 0 := by
    rw [Complex.re_sum]; exact Finset.sum_eq_zero fun p _ ↦ by simp
  have hnormG : ‖G k‖ = Real.exp (-∑ p : Fin K, b p * (k p) ^ 2) := by
    dsimp only [G]; rw [Complex.norm_exp, Complex.add_re, Complex.neg_re, him, add_zero,
      Complex.re_sum]
    congr 2; exact Finset.sum_congr rfl fun p _ ↦ by simp [← Complex.ofReal_pow]
  have hnormG' : ‖Complex.exp (-∑ p, b' p * (k p : ℂ) ^ 2 +
      ∑ p, (-Complex.I * (γ p : ℂ)) * k p)‖ =
      Real.exp (-∑ p : Fin K, (if p = r then a else b p) * (k p) ^ 2) := by
    rw [Complex.norm_exp, Complex.add_re, Complex.neg_re, him, add_zero, Complex.re_sum]
    congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [b']; split_ifs <;> simp [← Complex.ofReal_pow]
  have hexp_diff : -∑ p : Fin K, b p * (k p) ^ 2 + a * (k r) ^ 2 =
      -∑ p : Fin K, (if p = r then a else b p) * (k p) ^ 2 := by
    have hs1 :=
      (Finset.add_sum_erase Finset.univ (fun p ↦ b p * (k p) ^ 2) (Finset.mem_univ r)).symm
    have hs2 : ∑ p : Fin K, (if p = r then a else b p) * (k p) ^ 2 =
        a * (k r) ^ 2 + ∑ p ∈ Finset.univ.erase r, b p * (k p) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_erase.mp hp).1]
    rw [hs1, hs2]; dsimp only [a]; ring
  have hkr_le : |k r| ≤ 1 + a⁻¹ * Real.exp (a * (k r) ^ 2) := by
    have h1 : a * (k r) ^ 2 + 1 ≤ Real.exp (a * (k r) ^ 2) := Real.add_one_le_exp _
    have h2 : (k r) ^ 2 ≤ a⁻¹ * Real.exp (a * (k r) ^ 2) := by
      rw [le_inv_mul_iff₀ ha]; linarith
    have h3 : |k r| ≤ 1 + (k r) ^ 2 := by
      by_cases hk1 : |k r| ≤ 1
      · linarith [sq_nonneg (k r)]
      · have hk1' : 1 ≤ |k r| := le_of_not_ge hk1
        have hsq : |k r| ≤ (k r) ^ 2 := by
          rw [← sq_abs (k r), sq]; exact le_mul_of_one_le_left (abs_nonneg _) hk1'
        linarith
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnormG, hnormG']
  calc |k r| * Real.exp (-∑ p, b p * (k p) ^ 2)
      ≤ (1 + a⁻¹ * Real.exp (a * (k r) ^ 2)) * Real.exp (-∑ p, b p * (k p) ^ 2) :=
        mul_le_mul_of_nonneg_right hkr_le (Real.exp_nonneg _)
    _ = Real.exp (-∑ p, b p * (k p) ^ 2) +
          a⁻¹ * Real.exp (-∑ p, (if p = r then a else b p) * (k p) ^ 2) := by
        rw [add_mul, one_mul, mul_assoc, ← Real.exp_add, add_comm (a * (k r) ^ 2), hexp_diff]

/-- First-moment Gaussian identity for `∫ k, (k r : ℂ) * exp (-∑ b_p k_p^2 + ∑ (-i γ_p) k_p)`. -/
theorem cexp_linear_moment {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p)
    (γ : Fin K → ℝ) (r : Fin K) :
    (∫ k : Fin K → ℝ, (k r : ℂ) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
        ∑ p : Fin K, (-Complex.I * (γ p : ℂ)) * (k p : ℂ))) =
      (-Complex.I * (γ r : ℂ) / (2 * (b r : ℂ))) *
        ∫ k : Fin K → ℝ, Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p : Fin K, (-Complex.I * (γ p : ℂ)) * (k p : ℂ)) := by
  let z1 : (Fin K → ℝ) → ℂ := fun v ↦ -∑ p, (b p : ℂ) * (v p : ℂ) ^ 2
  let z2 : (Fin K → ℝ) → ℂ := fun v ↦ ∑ p, (-Complex.I * (γ p : ℂ)) * (v p : ℂ)
  let G : (Fin K → ℝ) → ℂ := fun k ↦ Complex.exp (z1 k + z2 k)
  change (∫ k : Fin K → ℝ, (k r : ℂ) * G k) =
    (-Complex.I * (γ r : ℂ) / (2 * (b r : ℂ))) * ∫ k : Fin K → ℝ, G k
  have hG_int : Integrable G :=
    GaussianFourier.integrable_cexp_neg_sum_mul_add (fun p ↦ by simp [hb p]) _
  have hG_hfd (k : Fin K → ℝ) : HasFDerivAt G (Complex.exp (z1 k + z2 k) •
      (-(∑ p : Fin K, ((b p : ℂ) • (((2 : ℕ) • (k p : ℂ) ^ (2 - 1)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))))) +
        ∑ p : Fin K, ((-Complex.I * (γ p : ℂ)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))))) k := by
    have hk_fd (p : Fin K) : HasFDerivAt (fun v : Fin K → ℝ ↦ (v p : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)) k :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)).hasFDerivAt
    have hd1 : HasFDerivAt z1 (-(∑ p : Fin K, ((b p : ℂ) • (((2 : ℕ) • (k p : ℂ) ^ (2 - 1)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p)))))) k :=
      (HasFDerivAt.fun_sum fun p _ ↦ ((hk_fd p).pow 2).const_mul (b p : ℂ)).neg
    have hd2 : HasFDerivAt z2 (∑ p : Fin K, ((-Complex.I * (γ p : ℂ)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p)))) k :=
      HasFDerivAt.fun_sum fun p _ ↦ (hk_fd p).const_mul (-Complex.I * (γ p : ℂ))
    exact (hd1.add hd2).cexp
  have hG_diff (k : Fin K → ℝ) : DifferentiableAt ℝ G k := (hG_hfd k).differentiableAt
  have hG_fd (k : Fin K → ℝ) : fderiv ℝ G k (Pi.single r 1) =
      (-2 * (b r : ℂ) * (k r : ℂ) + (-Complex.I * (γ r : ℂ))) * G k := by
    rw [(hG_hfd k).fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      add_apply, neg_apply, sum_apply, sum_apply]
    have hproj (p : Fin K) : (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)) (Pi.single r 1) =
        if p = r then (1 : ℂ) else 0 := by
      simp [Pi.single_apply, apply_ite Complex.ofReal]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hproj, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [G]; norm_num; ring
  have hkG_int : Integrable (fun k ↦ (k r : ℂ) * G k) := integrable_kr_cexp hb γ r
  have hfd_rw : (fun k ↦ fderiv ℝ G k (Pi.single r 1)) =
      fun k ↦ (-2 * (b r : ℂ)) * ((k r : ℂ) * G k) + (-Complex.I * (γ r : ℂ)) * G k :=
    funext fun k ↦ by rw [hG_fd k]; ring
  have hd1 : Integrable (fun k ↦ (-2 * (b r : ℂ)) * ((k r : ℂ) * G k)) := hkG_int.const_mul _
  have hd2 : Integrable (fun k ↦ (-Complex.I * (γ r : ℂ)) * G k) := hG_int.const_mul _
  have hdG_int : Integrable (fun k ↦ fderiv ℝ G k (Pi.single r 1)) := by
    rw [hfd_rw]; exact hd1.add hd2
  have hibp := integral_fderiv_coord_eq_zero r hG_diff hG_int hdG_int
  rw [hfd_rw, integral_add hd1 hd2, integral_const_mul, integral_const_mul] at hibp
  have hbr0 : (b r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb r).ne'
  have hmul := eq_neg_of_add_eq_zero_left hibp
  field_simp [hbr0]; linear_combination -hmul

/-- Exact Gaussian `k`-integration of `hHat_r * corrSusyWeight` for diagonal diffusion `diagonal d`,
deriving the optimal Onsager–Machlup response substitution `hHat_r → η_r / (2 T d_r)`. -/
theorem omWeight_gaussian_k_linear_integral {K : ℕ} {d : Fin K → ℝ} (hd : ∀ p, 0 < d p)
    {T : ℝ} (hT : 0 < T) (η : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) (r : Fin K) :
    ∫ k : Fin K → ℝ, berezinIntegral K
        (hHatAlg K r h k * corrSusyWeight K (Matrix.diagonal d) T η h k) =
      ((η h r : ℂ) / (2 * (T : ℂ) * (d r : ℂ))) *
        ∫ k : Fin K → ℝ, berezinIntegral K (corrSusyWeight K (Matrix.diagonal d) T η h k) := by
  let b : Fin K → ℝ := fun p ↦ T * d p
  have hb : ∀ p, 0 < b p := fun p ↦ mul_pos hT (hd p)
  have hkr_eq := cexp_linear_moment hb (fun p ↦ η h p) r
  have hber1 (k : Fin K → ℝ) :
      berezinIntegral K (corrSusyWeight K (Matrix.diagonal d) T η h k) =
        Complex.exp (-∑ p, (b p : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p, (-Complex.I * (η h p : ℂ)) * (k p : ℂ)) * (corrSusyMat K η h).det := by
    rw [corrSusyWeight_eq_smul_exp, map_smul, berezinIntegral_exp_quadratic, smul_eq_mul,
      neg_corrSusyBos_diag]
    congr 2; congr 1; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by simp [b]
  have hber2 (k : Fin K → ℝ) :
      berezinIntegral K (hHatAlg K r h k * corrSusyWeight K (Matrix.diagonal d) T η h k) =
        Complex.I * ((k r : ℂ) * Complex.exp (-∑ p, (b p : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p, (-Complex.I * (η h p : ℂ)) * (k p : ℂ))) * (corrSusyMat K η h).det := by
    rw [hHatAlg_def, ← Algebra.smul_def, map_smul, smul_eq_mul, hber1 k]; ring
  simp_rw [hber2, hber1, integral_mul_const, integral_const_mul, hkr_eq]
  have hbr0 : (b r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb r).ne'
  have hTd0 : (T : ℂ) * (d r : ℂ) ≠ 0 := by simpa [b] using hbr0
  have hc_eq : Complex.I * (-Complex.I * (η h r : ℂ) / (2 * (b r : ℂ))) =
      (η h r : ℂ) / (2 * (T : ℂ) * (d r : ℂ)) := by
    have hb_eq : (b r : ℂ) = (T : ℂ) * (d r : ℂ) := by simp [b]
    rw [hb_eq]
    field_simp [hTd0]
    rw [Complex.I_sq]; ring
  rw [← mul_assoc Complex.I, hc_eq, mul_assoc]

/-- Grassmann time-reversal linear map on `Fin K ⊕ Fin K → ℂ` implementing
`Ψ_p ↦ -\bar{Ψ}_{rev p}` and `\bar{Ψ}_p ↦ Ψ_{rev p}`. -/
noncomputable def trGrassmannLin (K : ℕ) (rev : Equiv.Perm (Fin K)) :
    Module.End ℂ (Fin K ⊕ Fin K → ℂ) where
  toFun v
    | Sum.inl q => v (Sum.inr (rev.symm q))
    | Sum.inr q => -v (Sum.inl (rev.symm q))
  map_add' x y := by ext (q | q) <;> simp; ring
  map_smul' c x := by ext (q | q) <;> simp

@[simp]
theorem map_trGrassmannLin_gen (K : ℕ) (rev : Equiv.Perm (Fin K)) (p : Fin K) :
    ExteriorAlgebra.map (trGrassmannLin K rev) (grassmannGen K p) =
      -grassmannConjGen K (rev p) := by
  rw [grassmannGen_def, grassmannConjGen_def, ExteriorAlgebra.map_apply_ι, ← map_neg]
  congr 1; ext (q | q)
  · simp [trGrassmannLin]
  · simp only [trGrassmannLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Pi.single_apply]
    split_ifs with h1 h2 <;> simp_all [Equiv.symm_apply_eq]

@[simp]
theorem map_trGrassmannLin_conjGen (K : ℕ) (rev : Equiv.Perm (Fin K)) (p : Fin K) :
    ExteriorAlgebra.map (trGrassmannLin K rev) (grassmannConjGen K p) = grassmannGen K (rev p) := by
  rw [grassmannConjGen_def, grassmannGen_def, ExteriorAlgebra.map_apply_ι]
  congr 1; ext (q | q)
  · simp only [trGrassmannLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    split_ifs with h1 h2 <;> simp_all [Equiv.symm_apply_eq]
  · simp [trGrassmannLin]

/-- `trGrassmannLin K rev` has determinant `1`. -/
theorem det_trGrassmannLin (K : ℕ) (rev : Equiv.Perm (Fin K)) :
    LinearMap.det (trGrassmannLin K rev) = 1 := by
  let P : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i j ↦ if i = rev j then (1 : ℂ) else 0
  have hP_orth : Pᵀ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (rev i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, rev.injective.ne hij]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ (rev i))).elim
  have hP_det_sq : P.det * P.det = 1 := by
    have := congrArg Matrix.det hP_orth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin K ⊕ Fin K)) (Pi.basisFun ℂ (Fin K ⊕ Fin K))
      (trGrassmannLin K rev) = Matrix.fromBlocks 0 P (-P) 0 := by
    ext (i | i) (j | j) <;>
      simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, P, Matrix.of_apply, trGrassmannLin,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    · simp
    · split_ifs with h1 h2 <;> simp_all [Equiv.symm_apply_eq]
    · split_ifs with h1 h2 <;> simp_all [Equiv.symm_apply_eq]
    · simp
  have hfac : Matrix.fromBlocks (0 : Matrix (Fin K) (Fin K) ℂ) P (-P) 0 =
      Matrix.fromBlocks P 0 0 P * Matrix.fromBlocks 0 (1 : Matrix (Fin K) (Fin K) ℂ) (-1) 0 := by
    rw [Matrix.fromBlocks_multiply]; simp
  have hJ : Matrix.fromBlocks (0 : Matrix (Fin K) (Fin K) ℂ) (1 : Matrix (Fin K) (Fin K) ℂ)
        (-1 : Matrix (Fin K) (Fin K) ℂ) 0 =
      Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℂ) 1 0 1 *
        Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℂ) 0 (-1) 1 *
        Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℂ) 1 0 1 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; ext (i | i) (j | j) <;> simp
  have hdetJ : (Matrix.fromBlocks (0 : Matrix (Fin K) (Fin K) ℂ) 1
      (-1 : Matrix (Fin K) (Fin K) ℂ) 0).det = 1 := by
    simp [hJ]
  have hdet_mat := LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin K ⊕ Fin K)) (trGrassmannLin K rev)
  rw [← hdet_mat, hmat, hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, hdetJ, mul_one,
    hP_det_sq]

/-- Berezin integral invariance under `trGrassmannLin K rev`. -/
theorem berezinIntegral_trGrassmannLin (K : ℕ) (rev : Equiv.Perm (Fin K))
    (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K (ExteriorAlgebra.map (trGrassmannLin K rev) ω) = berezinIntegral K ω := by
  rw [berezinIntegral_map, det_trGrassmannLin, one_mul]

/-- Action of `trGrassmannLin` on a quadratic Grassmann exponential (Eq. 28). -/
theorem map_trGrassmannLin_grassmannExp_quad (K : ℕ) (rev : Equiv.Perm (Fin K))
    (B : Fin K → Fin K → ℂ) :
    ExteriorAlgebra.map (trGrassmannLin K rev)
      (grassmannExp K (∑ p : Fin K, ∑ q : Fin K,
        B p q • (grassmannConjGen K p * grassmannGen K q))) =
      grassmannExp K (∑ p' : Fin K, ∑ q' : Fin K,
        B (rev.symm q') (rev.symm p') • (grassmannConjGen K p' * grassmannGen K q')) := by
  rw [grassmannExp_def, grassmannExp_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, map_pow]
  congr 2
  rw [map_sum]
  calc (∑ p : Fin K, ExteriorAlgebra.map (trGrassmannLin K rev)
      (∑ q : Fin K, B p q • (grassmannConjGen K p * grassmannGen K q)))
      = ∑ p : Fin K, ∑ q : Fin K,
          B p q • (grassmannConjGen K (rev q) * grassmannGen K (rev p)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul, map_mul, map_trGrassmannLin_conjGen, map_trGrassmannLin_gen, mul_neg,
          grassmannGen_mul_grassmannConjGen, neg_neg]
    _ = ∑ q : Fin K, ∑ p : Fin K,
          B p q • (grassmannConjGen K (rev q) * grassmannGen K (rev p)) := Finset.sum_comm
    _ = ∑ p' : Fin K, ∑ p : Fin K,
          B p (rev.symm p') • (grassmannConjGen K p' * grassmannGen K (rev p)) :=
        Fintype.sum_equiv rev _ _ fun q ↦ by simp
    _ = ∑ p' : Fin K, ∑ q' : Fin K,
          B (rev.symm q') (rev.symm p') • (grassmannConjGen K p' * grassmannGen K q') :=
        Finset.sum_congr rfl fun p' _ ↦ Fintype.sum_equiv rev _ _ fun p ↦ by simp

/-- Gaussian contour shift in `k`: shifting `k_p ↦ k_p + i c_p` for real `c_p` leaves the
Gaussian `k`-integral invariant. -/
theorem tr_contour_shift_cexp {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p) (η c : Fin K → ℝ) :
    (∫ k : Fin K → ℝ, Complex.exp (-∑ p : Fin K,
        (b p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ)) ^ 2 -
        Complex.I * ∑ p : Fin K, (η p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ)))) =
      ∫ k : Fin K → ℝ, Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 -
        Complex.I * ∑ p : Fin K, (η p : ℂ) * (k p : ℂ)) := by
  have h1 (k : Fin K → ℝ) :
      Complex.exp (-∑ p : Fin K, (b p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ)) ^ 2 -
          Complex.I * ∑ p : Fin K, (η p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ))) =
        Complex.exp (∑ p : Fin K, ((b p : ℂ) * (c p : ℂ) ^ 2 + (η p : ℂ) * (c p : ℂ))) *
          Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
            ∑ p : Fin K, (-Complex.I * ((η p : ℂ) + 2 * (b p : ℂ) * (c p : ℂ))) * (k p : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; ring_nf; simp [Complex.I_sq]
  have h2 (k : Fin K → ℝ) :
      Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 -
          Complex.I * ∑ p : Fin K, (η p : ℂ) * (k p : ℂ)) =
        Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p : Fin K, (-Complex.I * (η p : ℂ)) * (k p : ℂ)) := by
    congr 1; rw [sub_eq_add_neg]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [h1, h2, integral_const_mul]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun p ↦ (b p : ℂ))
      (fun p ↦ by simp [hb p]),
    GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun p ↦ (b p : ℂ))
      (fun p ↦ by simp [hb p]),
    Finset.prod_mul_distrib, ← Complex.exp_sum, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  conv_rhs => rw [Finset.prod_mul_distrib]
  congr 1; rw [← Complex.exp_sum]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hb0 : (b p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb p).ne'
  rw [mul_pow, neg_sq, Complex.I_sq, mul_pow, neg_sq, Complex.I_sq]
  field_simp [hb0]; ring

/-- Gaussian contour shift in `k` with a linear factor `(k_r + i c_r)`: shifting `k ↦ k + i c`
leaves the first moment integral invariant. -/
theorem tr_contour_shift_linear_mul_cexp {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p)
    (η c : Fin K → ℝ) (r : Fin K) :
    (∫ k : Fin K → ℝ, ((k r : ℂ) + Complex.I * (c r : ℂ)) * Complex.exp (-∑ p : Fin K,
        (b p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ)) ^ 2 -
        Complex.I * ∑ p : Fin K, (η p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ)))) =
      ∫ k : Fin K → ℝ, (k r : ℂ) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 -
        Complex.I * ∑ p : Fin K, (η p : ℂ) * (k p : ℂ)) := by
  have h1 (k : Fin K → ℝ) :
      ((k r : ℂ) + Complex.I * (c r : ℂ)) * Complex.exp (-∑ p : Fin K,
          (b p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ)) ^ 2 -
          Complex.I * ∑ p : Fin K, (η p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ))) =
        Complex.exp (∑ p : Fin K, ((b p : ℂ) * (c p : ℂ) ^ 2 + (η p : ℂ) * (c p : ℂ))) *
          ((k r : ℂ) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
            ∑ p : Fin K, (-Complex.I * ((η p : ℂ) + 2 * (b p : ℂ) * (c p : ℂ))) * (k p : ℂ)) +
          (Complex.I * (c r : ℂ)) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
            ∑ p : Fin K, (-Complex.I * ((η p : ℂ) + 2 * (b p : ℂ) * (c p : ℂ))) * (k p : ℂ))) := by
    have hexp : Complex.exp (-∑ p : Fin K, (b p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ)) ^ 2 -
          Complex.I * ∑ p : Fin K, (η p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ))) =
        Complex.exp (∑ p : Fin K, ((b p : ℂ) * (c p : ℂ) ^ 2 + (η p : ℂ) * (c p : ℂ))) *
          Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
            ∑ p : Fin K, (-Complex.I * ((η p : ℂ) + 2 * (b p : ℂ) * (c p : ℂ))) * (k p : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; ring_nf; simp [Complex.I_sq]
    rw [hexp]; ring
  have h2 (k : Fin K → ℝ) :
      (k r : ℂ) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 -
          Complex.I * ∑ p : Fin K, (η p : ℂ) * (k p : ℂ)) =
        (k r : ℂ) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p : Fin K, (-Complex.I * (η p : ℂ)) * (k p : ℂ)) := by
    congr 2; rw [sub_eq_add_neg]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hshift := tr_contour_shift_cexp hb η c
  have hint_const : Integrable (fun k : Fin K → ℝ ↦
      Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
        ∑ p : Fin K, (-Complex.I * ((η p : ℂ) + 2 * (b p : ℂ) * (c p : ℂ))) * (k p : ℂ))) :=
    GaussianFourier.integrable_cexp_neg_sum_mul_add (fun p ↦ by simp [hb p]) _
  have hint_kr : Integrable (fun k : Fin K → ℝ ↦ (k r : ℂ) *
      Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
        ∑ p : Fin K, (-Complex.I * ((η p : ℂ) + 2 * (b p : ℂ) * (c p : ℂ))) * (k p : ℂ))) := by
    have heq_γ : (fun k : Fin K → ℝ ↦ (k r : ℂ) *
        Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p : Fin K, (-Complex.I * ((η p : ℂ) + 2 * (b p : ℂ) * (c p : ℂ))) * (k p : ℂ))) =
        fun k ↦ (k r : ℂ) * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p : Fin K, (-Complex.I * ((η p + 2 * b p * c p : ℝ) : ℂ)) * (k p : ℂ)) := by
      ext k; congr 3; refine Finset.sum_congr rfl fun p _ ↦ ?_; push_cast; ring
    rw [heq_γ]; exact integrable_kr_cexp hb _ r
  simp_rw [h1, h2, integral_const_mul, integral_add hint_kr (hint_const.const_mul _),
    integral_const_mul]
  have hm_lhs := cexp_linear_moment hb (fun p ↦ η p + 2 * b p * c p) r
  have hm_rhs := cexp_linear_moment hb η r
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hm_lhs
  rw [hm_lhs, hm_rhs, ← add_mul, show (-Complex.I * ((η r : ℂ) +
      2 * (b r : ℂ) * (c r : ℂ)) / (2 * (b r : ℂ)) + Complex.I * (c r : ℂ)) =
      -Complex.I * (η r : ℂ) / (2 * (b r : ℂ)) by
        have hb0 : (b r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb r).ne'
        field_simp [hb0]; ring, mul_left_comm]
  congr 1
  have h1' (k : Fin K → ℝ) :
      Complex.exp (-∑ p : Fin K, (b p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ)) ^ 2 -
          Complex.I * ∑ p : Fin K, (η p : ℂ) * ((k p : ℂ) + Complex.I * (c p : ℂ))) =
        Complex.exp (∑ p : Fin K, ((b p : ℂ) * (c p : ℂ) ^ 2 + (η p : ℂ) * (c p : ℂ))) *
          Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
            ∑ p : Fin K, (-Complex.I * ((η p : ℂ) + 2 * (b p : ℂ) * (c p : ℂ))) * (k p : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; ring_nf; simp [Complex.I_sq]
  have h2' (k : Fin K → ℝ) :
      Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 -
          Complex.I * ∑ p : Fin K, (η p : ℂ) * (k p : ℂ)) =
        Complex.exp (-∑ p : Fin K, (b p : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p : Fin K, (-Complex.I * (η p : ℂ)) * (k p : ℂ)) := by
    congr 1; rw [sub_eq_add_neg]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [h1', h2', integral_const_mul] at hshift
  exact hshift

/-- Gaussian `k`-integral equivalence between the adjoint and forward time-reversed bosonic
weights for unit diffusion `D = 1` and `T > 0`:
`∫ k, exp(-corrAdjSusyBos 1 T u gradH h k) = ∫ k, exp(-corrSusyBos 1 T ηRev (h ∘ rev) k)`
whenever `∑ p, (u h p - gradH h p)^2 = ∑ p, (ηRev (h ∘ rev) p)^2`. -/
theorem adjSusyBos_k_integral_eq_susyBos {K : ℕ} {T : ℝ} (hT : 0 < T)
    (u gradH ηRev : (Fin K → ℝ) → Fin K → ℝ) (rev : Equiv.Perm (Fin K))
    (hSumSq : ∀ h : Fin K → ℝ,
      (∑ p : Fin K, (u h p - gradH h p) ^ 2) =
        ∑ p : Fin K, (ηRev (h ∘ rev) p) ^ 2)
    (h : Fin K → ℝ) :
    (∫ k : Fin K → ℝ, Complex.exp (-corrAdjSusyBos K 1 T u gradH h k)) =
      ∫ k : Fin K → ℝ, Complex.exp (-corrSusyBos K 1 T ηRev (h ∘ rev) k) := by
  have hlhs_pt (k : Fin K → ℝ) :
      Complex.exp (-corrAdjSusyBos K 1 T u gradH h k) =
        Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)) *
          Complex.exp (-∑ p : Fin K, (T : ℂ) * (k p : ℂ) ^ 2 +
            ∑ p : Fin K, (-Complex.I * ((u h p : ℂ) + (gradH h p : ℂ))) * (k p : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [corrAdjSusyBos_def, Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hdiag : (∑ p : Fin K, ∑ q : Fin K,
        (if p = q then (1 : ℂ) else 0) * (k p : ℂ) * (k q : ℂ)) =
        ∑ p : Fin K, (k p : ℂ) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [sq]
    have hdiag' : (∑ p : Fin K, ∑ q : Fin K,
        (if p = q then (1 : ℂ) else 0) * (gradH h q : ℂ)) =
        ∑ p : Fin K, (gradH h p : ℂ) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero, ← sq, ← Finset.sum_add_distrib]
    rw [sub_eq_add_neg, neg_add, neg_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; ext p; ring
  have hrhs_pt (k : Fin K → ℝ) :
      Complex.exp (-corrSusyBos K 1 T ηRev (h ∘ rev) k) =
        Complex.exp (-∑ p : Fin K, (T : ℂ) * (k p : ℂ) ^ 2 +
          ∑ p : Fin K, (-Complex.I * (ηRev (h ∘ rev) p : ℂ)) * (k p : ℂ)) := by
    congr 1
    simp only [corrSusyBos_def, Matrix.one_apply]
    have hdiag : (∑ p : Fin K, ∑ q : Fin K,
        (((if p = q then (1 : ℝ) else 0) : ℝ) : ℂ) * (k p : ℂ) * (k q : ℂ)) =
        ∑ p : Fin K, (k p : ℂ) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hs : (∑ q : Fin K, (((if p = q then (1 : ℝ) else 0) : ℝ) : ℂ) * (k p : ℂ) *
          (k q : ℂ)) = (k p : ℂ) ^ 2 := by
        rw [Finset.sum_eq_single p]
        · simp [sq]
        · intro q _ hq; simp [hq.symm]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      exact hs
    rw [hdiag, neg_add, add_comm, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hlhs_pt, hrhs_pt, integral_const_mul]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun _ : Fin K ↦ (T : ℂ))
      (fun _ ↦ by simp [hT]) (fun p ↦ -Complex.I * ((u h p : ℂ) + (gradH h p : ℂ))),
    GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun _ : Fin K ↦ (T : ℂ))
      (fun _ ↦ by simp [hT]) (fun p ↦ -Complex.I * (ηRev (h ∘ rev) p : ℂ)),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← mul_assoc (Complex.exp _) (∏ _, _), mul_comm (Complex.exp _), mul_assoc,
    ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hsum_c : (∑ p : Fin K, (-Complex.I * ((u h p : ℂ) + (gradH h p : ℂ))) ^ 2 / (4 * (T : ℂ))) +
      ((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ) =
      ∑ p : Fin K, (-Complex.I * (ηRev (h ∘ rev) p : ℂ)) ^ 2 / (4 * (T : ℂ)) := by
    have hsq1 : (∑ p : Fin K, (-(u h p : ℂ) ^ 2 - (gradH h p : ℂ) ^ 2 +
        2 * (u h p : ℂ) * (gradH h p : ℂ)) / (4 * (T : ℂ))) =
        ∑ p : Fin K, (-((u h p : ℂ) - (gradH h p : ℂ)) ^ 2) / (4 * (T : ℂ)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    have hl : (∑ p : Fin K, (-Complex.I * ((u h p : ℂ) + (gradH h p : ℂ))) ^ 2 / (4 * (T : ℂ))) +
        ((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ) =
        ∑ p : Fin K, (-((u h p : ℂ) - (gradH h p : ℂ)) ^ 2) / (4 * (T : ℂ)) := by
      rw [← hsq1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_pow, neg_sq, Complex.I_sq]
      field_simp [hT0]; ring
    have hr : (∑ p : Fin K, (-Complex.I * (ηRev (h ∘ rev) p : ℂ)) ^ 2 / (4 * (T : ℂ))) =
        ∑ p : Fin K, (-(ηRev (h ∘ rev) p : ℂ) ^ 2) / (4 * (T : ℂ)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_pow, neg_sq, Complex.I_sq]; ring
    have hsum_cast : (∑ p : Fin K, ((u h p : ℂ) - (gradH h p : ℂ)) ^ 2) =
        ∑ p : Fin K, (ηRev (h ∘ rev) p : ℂ) ^ 2 := by
      have hc := congrArg Complex.ofReal (hSumSq h)
      simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_sub] using hc
    rw [hl, hr]
    simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, hsum_cast]
  rw [add_comm ((T : ℂ)⁻¹ * _), hsum_c]

/-- **Grassmann time-reversal correlator duality** (Eq. 28, L1220–1240): combining
`berezinIntegral_trGrassmannLin`, `map_trGrassmannLin_grassmannExp_quad`,
`adjSusyBos_k_integral_eq_susyBos`, and `volume_measurePreserving_piCongrLeft` on
`Fin K → ℝ` yields
$\langle \bar{\Psi}_{p_1} \Psi_{p_2} \rangle^\dagger =
-\langle \Psi_{\mathrm{rev}\,p_1} \bar{\Psi}_{\mathrm{rev}\,p_2} \rangle_{\tilde{S}}$. -/
theorem tr_berezin_grassmann_correlator {K : ℕ} {T : ℝ} (hT : 0 < T)
    (u gradH ηRev : (Fin K → ℝ) → Fin K → ℝ) (rev : Equiv.Perm (Fin K))
    (hSumSq : ∀ h : Fin K → ℝ,
      (∑ p : Fin K, (u h p - gradH h p) ^ 2) =
        ∑ p : Fin K, (ηRev (h ∘ rev) p) ^ 2)
    (hMat : ∀ (h : Fin K → ℝ) (p' q' : Fin K),
      corrAdjSusyMat K 1 u gradH h (rev.symm q') (rev.symm p') =
        corrSusyMat K ηRev (h ∘ rev) p' q')
    (p₁ p₂ : Fin K) :
    pathExpectation K (corrAdjSusyWeight K 1 T u gradH)
        (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) =
      -pathExpectation K (corrSusyWeight K 1 T ηRev)
        (fun _ _ ↦ grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) := by
  have hpt (h k : Fin K → ℝ) :
      berezinIntegral K ((grassmannConjGen K p₁ * grassmannGen K p₂) *
          corrAdjSusyWeight K 1 T u gradH h k) =
        (-Complex.exp (-corrAdjSusyBos K 1 T u gradH h k)) *
          berezinIntegral K ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) *
            grassmannExp K (∑ p' : Fin K, ∑ q' : Fin K,
              corrSusyMat K ηRev (h ∘ rev) p' q' •
                (grassmannConjGen K p' * grassmannGen K q'))) := by
    rw [corrAdjSusyWeight_eq_smul_exp, Algebra.mul_smul_comm, map_smul, smul_eq_mul,
      ← berezinIntegral_trGrassmannLin K rev,
      map_mul (ExteriorAlgebra.map (trGrassmannLin K rev)),
      map_mul (ExteriorAlgebra.map (trGrassmannLin K rev)),
      map_trGrassmannLin_conjGen, map_trGrassmannLin_gen, mul_neg, neg_mul]
    rw [map_trGrassmannLin_grassmannExp_quad K rev (fun r q ↦ corrAdjSusyMat K 1 u gradH h r q)]
    have hq_eq : (∑ p' : Fin K, ∑ q' : Fin K,
        corrAdjSusyMat K 1 u gradH h (rev.symm q') (rev.symm p') •
          (grassmannConjGen K p' * grassmannGen K q')) =
        ∑ p' : Fin K, ∑ q' : Fin K, corrSusyMat K ηRev (h ∘ rev) p' q' •
          (grassmannConjGen K p' * grassmannGen K q') :=
      Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ by rw [hMat h p' q']
    rw [hq_eq, map_neg]; ring
  have hk_int (h : Fin K → ℝ) :
      (∫ k : Fin K → ℝ, berezinIntegral K ((grassmannConjGen K p₁ * grassmannGen K p₂) *
          corrAdjSusyWeight K 1 T u gradH h k)) =
        -(∫ k : Fin K → ℝ, berezinIntegral K
          ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) *
            corrSusyWeight K 1 T ηRev (h ∘ rev) k)) := by
    simp_rw [hpt h, integral_mul_const, integral_neg, neg_mul,
      adjSusyBos_k_integral_eq_susyBos hT u gradH ηRev rev hSumSq h]
    congr 1
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [corrSusyWeight_eq_smul_exp, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  rw [pathExpectation_def, pathIntegral_def, pathExpectation_def, pathIntegral_def]
  simp_rw [hk_int]
  rw [integral_neg]
  congr 1
  have hmp := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin K ↦ ℝ) rev).symm
  have hcomp := hmp.integral_comp' (g := fun v : Fin K → ℝ ↦ ∫ k : Fin K → ℝ, berezinIntegral K
    ((grassmannGen K (rev p₁) * grassmannConjGen K (rev p₂)) * corrSusyWeight K 1 T ηRev v k))
  have hcoe (x : Fin K → ℝ) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ ℝ) rev).symm x = fun i ↦ x (rev i) := by
    ext i; simp [MeasurableEquiv.piCongrLeft]
  simpa only [Function.comp_def, hcoe] using hcomp

end OMBridgeAndTR

section GaussianAdmissibilityHelpers

/-- Integrability of `|v r|^m * exp(-∑ p, b p * (v p)^2)` on `Fin K → ℝ` for `b p > 0`, `m ≤ 4`. -/
theorem integrable_abs_pow_le_four_exp_neg_sum {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p)
    (r : Fin K) {m : ℕ} (hm : m ≤ 4) :
    Integrable (fun v : Fin K → ℝ ↦ |v r| ^ m * Real.exp (-∑ p : Fin K, b p * (v p) ^ 2)) := by
  let a : ℝ := b r / 2
  have ha : 0 < a := div_pos (hb r) two_pos
  have ha2 : 0 < a / 2 := half_pos ha
  let b' : Fin K → ℂ := fun p ↦ if p = r then (a : ℂ) else (b p : ℂ)
  have hb'_pos : ∀ p, 0 < (b' p).re := fun p ↦ by by_cases hp : p = r <;> simp [b', hp, ha, hb p]
  have h1 := (GaussianFourier.integrable_cexp_neg_sum_mul_add
    (b := fun p ↦ (b p : ℂ)) (fun p ↦ by simp [hb p]) 0).norm
  have h2 := ((GaussianFourier.integrable_cexp_neg_sum_mul_add hb'_pos 0).norm).const_mul
    ((a / 2)⁻¹ ^ 2)
  have h1_eq : ∀ v : Fin K → ℝ,
      ‖Complex.exp (-∑ p, (b p : ℂ) * (v p : ℂ) ^ 2 + ∑ p, (0 : Fin K → ℂ) p * (v p : ℂ))‖ =
        Real.exp (-∑ p, b p * (v p) ^ 2) := fun v ↦ by
    rw [Complex.norm_exp]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Complex.neg_re, Complex.re_sum]
    congr 2; exact Finset.sum_congr rfl fun p _ ↦ by simp [← Complex.ofReal_pow]
  have h2_eq : ∀ v : Fin K → ℝ,
      ‖Complex.exp (-∑ p, b' p * (v p : ℂ) ^ 2 + ∑ p, (0 : Fin K → ℂ) p * (v p : ℂ))‖ =
        Real.exp (-∑ p, (if p = r then a else b p) * (v p) ^ 2) := fun v ↦ by
    rw [Complex.norm_exp]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Complex.neg_re, Complex.re_sum]
    congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [b']; split_ifs <;> simp [← Complex.ofReal_pow]
  have hbd : ∀ v : Fin K → ℝ, |v r| ^ m * Real.exp (-∑ p, b p * (v p) ^ 2) ≤
      Real.exp (-∑ p, b p * (v p) ^ 2) +
        (a / 2)⁻¹ ^ 2 * Real.exp (-∑ p, (if p = r then a else b p) * (v p) ^ 2) := fun v ↦ by
    have hexp_diff : -∑ p, b p * (v p) ^ 2 + a * (v r) ^ 2 =
        -∑ p, (if p = r then a else b p) * (v p) ^ 2 := by
      have hs1 :=
        (Finset.add_sum_erase Finset.univ (fun p ↦ b p * (v p) ^ 2) (Finset.mem_univ r)).symm
      have hs2 : ∑ p, (if p = r then a else b p) * (v p) ^ 2 =
          a * (v r) ^ 2 + ∑ p ∈ Finset.univ.erase r, b p * (v p) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]; simp only [↓reduceIte]; congr 1
        exact Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_erase.mp hp).1]
      rw [hs1, hs2]; dsimp only [a]; ring
    have hsq : (v r) ^ 2 ≤ (a / 2)⁻¹ * Real.exp ((a / 2) * (v r) ^ 2) := by
      have := Real.add_one_le_exp ((a / 2) * (v r) ^ 2); rw [le_inv_mul_iff₀ ha2]; linarith
    have hq4 : (v r) ^ 4 ≤ (a / 2)⁻¹ ^ 2 * Real.exp (a * (v r) ^ 2) := by
      calc (v r) ^ 4 = ((v r) ^ 2) ^ 2 := by ring
        _ ≤ ((a / 2)⁻¹ * Real.exp ((a / 2) * (v r) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ = (a / 2)⁻¹ ^ 2 * Real.exp (a * (v r) ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hm_le : |v r| ^ m ≤ 1 + (v r) ^ 4 := by
      by_cases hvr : |v r| ≤ 1
      · have : |v r| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) hvr
        linarith [pow_nonneg (sq_nonneg (v r)) 2]
      · have hvr' : 1 ≤ |v r| := (not_le.mp hvr).le
        have : |v r| ^ m ≤ |v r| ^ 4 := pow_le_pow_right₀ hvr' hm
        rw [show |v r| ^ 4 = (v r) ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at this
        linarith
    calc |v r| ^ m * Real.exp (-∑ p, b p * (v p) ^ 2)
        ≤ (1 + (a / 2)⁻¹ ^ 2 * Real.exp (a * (v r) ^ 2)) * Real.exp (-∑ p, b p * (v p) ^ 2) :=
          mul_le_mul_of_nonneg_right (hm_le.trans (by linarith)) (Real.exp_nonneg _)
      _ = Real.exp (-∑ p, b p * (v p) ^ 2) +
            (a / 2)⁻¹ ^ 2 * Real.exp (-∑ p, (if p = r then a else b p) * (v p) ^ 2) := by
          rw [add_mul, one_mul, mul_assoc, ← Real.exp_add, add_comm (a * (v r) ^ 2), hexp_diff]
  refine (h1.add h2).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun v ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_nonneg _)),
    h1_eq v, h2_eq v]
  exact hbd v

/-- Integrability of `|v r|^m * exp(-∑ p, b p * (v p)^2)` on `Fin K → ℝ` for `b p > 0`, `m ≤ 2`. -/
theorem integrable_abs_pow_exp_neg_sum {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p)
    (r : Fin K) {m : ℕ} (hm : m ≤ 2) :
    Integrable (fun v : Fin K → ℝ ↦ |v r| ^ m * Real.exp (-∑ p : Fin K, b p * (v p) ^ 2)) :=
  integrable_abs_pow_le_four_exp_neg_sum hb r (hm.trans (by omega))


/-- Integrability of any function dominated by `C * (1 + ∑ p, (v p)^2) * exp(-b * ∑ p, (v p)^2)`
for `b > 0` on `Fin K → ℝ`. -/
theorem integrable_quad_cexp_fin {K : ℕ} {b : ℝ} (hb : 0 < b)
    {E : Type*} [NormedAddCommGroup E] {f : (Fin K → ℝ) → E}
    (hfm : AEStronglyMeasurable f volume) (C : ℝ)
    (hbound : ∀ v : Fin K → ℝ, ‖f v‖ ≤
      C * (1 + ∑ p : Fin K, (v p) ^ 2) * Real.exp (-b * ∑ p : Fin K, (v p) ^ 2)) :
    Integrable f := by
  have h0 : Integrable (fun v : Fin K → ℝ ↦ Real.exp (-∑ p : Fin K, b * (v p) ^ 2)) := by
    have hG := (GaussianFourier.integrable_cexp_neg_sum_mul_add
      (b := fun _ : Fin K ↦ (b : ℂ)) (fun _ ↦ by simp [hb]) 0).norm
    refine hG.congr (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [Complex.norm_exp]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Complex.neg_re,
      Complex.re_sum]
    congr 2; exact Finset.sum_congr rfl fun p _ ↦ by simp [← Complex.ofReal_pow]
  have hsum_s : ∀ s : Finset (Fin K), Integrable (fun v : Fin K → ℝ ↦
      ∑ r ∈ s, (v r) ^ 2 * Real.exp (-∑ p : Fin K, b * (v p) ^ 2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
      simp only [Finset.sum_insert hr]
      refine Integrable.add ?_ ih
      simpa [sq_abs] using integrable_abs_pow_exp_neg_sum (b := fun _ : Fin K ↦ b)
        (fun _ ↦ hb) r (m := 2) (le_refl 2)
  have hsum := hsum_s Finset.univ
  have hdom : Integrable (fun v : Fin K → ℝ ↦
      C * (1 + ∑ p : Fin K, (v p) ^ 2) * Real.exp (-b * ∑ p : Fin K, (v p) ^ 2)) := by
    have heq : (fun v : Fin K → ℝ ↦
        C * (1 + ∑ p : Fin K, (v p) ^ 2) * Real.exp (-b * ∑ p : Fin K, (v p) ^ 2)) =
        fun v ↦ C * (Real.exp (-∑ p : Fin K, b * (v p) ^ 2) +
          ∑ r : Fin K, (v r) ^ 2 * Real.exp (-∑ p : Fin K, b * (v p) ^ 2)) := by
      ext v
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← neg_mul]
      ring
    rw [heq]; exact (h0.add hsum).const_mul C
  exact hdom.mono' hfm (ae_of_all _ hbound)

/-- Operator norm bound for a continuous linear map out of `Fin K → ℝ` in terms of coordinate
evaluations `L (Pi.single r 1)`. -/
theorem clm_opNorm_le_sum_single {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (Fin K → ℝ) →L[ℝ] E) :
    ‖L‖ ≤ ∑ r : Fin K, ‖L (Pi.single r 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun v ↦ ?_
  have hv : v = ∑ r : Fin K, v r • Pi.single r (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hLv : L v = ∑ r : Fin K, v r • L (Pi.single r 1) := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  rw [hLv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v r) (norm_nonneg _)

/-- Continuity of a family of continuous linear maps `(Fin K → ℝ) →L[ℝ] ℂ` from coordinate
continuity on `Pi.single r 1`. -/
theorem continuous_clm_of_basis {K : ℕ} {X : Type*} [TopologicalSpace X]
    (L : X → (Fin K → ℝ) →L[ℝ] ℂ)
    (hL : ∀ r : Fin K, Continuous (fun x ↦ L x (Pi.single r 1))) :
    Continuous L := by
  have hrepr : L = fun x ↦ ∑ r : Fin K,
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r)).smulRight
        (L x (Pi.single r 1)) := by
    ext x v
    have hv : v = ∑ r : Fin K, v r • Pi.single r (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc L x v = L x (∑ r : Fin K, v r • Pi.single r 1) := by rw [← hv]
      _ = ∑ r : Fin K, v r • L x (Pi.single r 1) := by simp [map_sum, map_smul]
      _ = (∑ r : Fin K, (Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r)).smulRight
            (L x (Pi.single r 1))) v := by
          simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
          rfl
  have hterm (r : Fin K) : Continuous (fun x ↦
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r)).smulRight
        (L x (Pi.single r 1))) := by
    let φ : (Fin K → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r)
    let T : ℂ →ₗ[ℝ] ((Fin K → ℝ) →L[ℝ] ℂ) :=
      { toFun := φ.smulRight
        map_add' := fun a b ↦ by ext v; simp; ring
        map_smul' := fun r a ↦ by ext v; simp; ring }
    exact (LinearMap.continuous_of_finiteDimensional T).comp (hL r)
  rw [hrepr]
  suffices hs : ∀ s : Finset (Fin K), Continuous (fun x ↦ ∑ r ∈ s,
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r)).smulRight
        (L x (Pi.single r 1))) from hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert r s hr ih =>
    simp only [Finset.sum_insert hr]
    exact (hterm r).add ih

/-- Exact Gaussian second moment `∫ h, (h r)^2 exp(-∑ b_p h_p^2) = (2 b_r)⁻¹ ∫ h, exp(...)`. -/
theorem integral_sq_mul_cexp_diag {K : ℕ} {b : Fin K → ℝ} (hb : ∀ p, 0 < b p)
    (r : Fin K) :
    (∫ h : Fin K → ℝ, (h r : ℂ) ^ 2 * Complex.exp (-∑ p : Fin K, (b p : ℂ) * (h p : ℂ) ^ 2)) =
      (2 * (b r : ℂ))⁻¹ *
        ∫ h : Fin K → ℝ, Complex.exp (-∑ p : Fin K, (b p : ℂ) * (h p : ℂ) ^ 2) := by
  let G : (Fin K → ℝ) → ℂ := fun h ↦ Complex.exp (-∑ p, (b p : ℂ) * (h p : ℂ) ^ 2)
  let F : (Fin K → ℝ) → ℂ := fun h ↦ (h r : ℂ) * G h
  have hk_fd (h : Fin K → ℝ) (p : Fin K) : HasFDerivAt (fun v : Fin K → ℝ ↦ (v p : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)) h :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)).hasFDerivAt
  have hG_hfd (h : Fin K → ℝ) : HasFDerivAt G (Complex.exp (-∑ p, (b p : ℂ) * (h p : ℂ) ^ 2) •
      (-(∑ p : Fin K, ((b p : ℂ) • (((2 : ℕ) • (h p : ℂ) ^ (2 - 1)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))))))) h :=
    (HasFDerivAt.fun_sum fun p _ ↦ ((hk_fd h p).pow 2).const_mul (b p : ℂ)).neg.cexp
  have hF_hfd (h : Fin K → ℝ) : HasFDerivAt F
      ((h r : ℂ) • (Complex.exp (-∑ p, (b p : ℂ) * (h p : ℂ) ^ 2) •
        (-(∑ p : Fin K, ((b p : ℂ) • (((2 : ℕ) • (h p : ℂ) ^ (2 - 1)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))))))) +
        G h • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj r))) h :=
    (hk_fd h r).mul (hG_hfd h)
  have hF_fd (h : Fin K → ℝ) : fderiv ℝ F h (Pi.single r 1) =
      G h - (2 * (b r : ℂ)) * ((h r : ℂ) ^ 2 * G h) := by
    rw [(hF_hfd h).fderiv, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      neg_apply, sum_apply]
    have hproj (p : Fin K) : (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p)) (Pi.single r 1) =
        if p = r then (1 : ℂ) else 0 := by simp [Pi.single_apply, apply_ite Complex.ofReal]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hproj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [G]; norm_num; ring
  have hG_norm (h : Fin K → ℝ) : ‖G h‖ = Real.exp (-∑ p, b p * (h p) ^ 2) := by
    dsimp only [G]; rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum]
    congr 2; exact Finset.sum_congr rfl fun p _ ↦ by simp [← Complex.ofReal_pow]
  have hG_int : Integrable G := by
    simpa [G] using GaussianFourier.integrable_cexp_neg_sum_mul_add
      (b := fun p ↦ (b p : ℂ)) (fun p ↦ by simp [hb p]) 0
  have h1_int := integrable_abs_pow_exp_neg_sum hb r (m := 1) (by omega)
  have h2_int := integrable_abs_pow_exp_neg_sum hb r (m := 2) (by omega)
  have hF_int : Integrable F := by
    refine h1_int.mono'
      ((Complex.ofRealCLM.continuous.comp (continuous_apply r)).aestronglyMeasurable.mul
        hG_int.aestronglyMeasurable) (ae_of_all _ fun h ↦ ?_)
    dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hG_norm, pow_one]
  have hsq_int : Integrable (fun h ↦ (h r : ℂ) ^ 2 * G h) := by
    refine h2_int.mono'
      (((Complex.ofRealCLM.continuous.comp (continuous_apply r)).pow 2).aestronglyMeasurable.mul
        hG_int.aestronglyMeasurable) (ae_of_all _ fun h ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hG_norm]
  have hdF_int : Integrable (fun h ↦ fderiv ℝ F h (Pi.single r 1)) := by
    rw [funext hF_fd]; exact hG_int.sub (hsq_int.const_mul _)
  have hibp := integral_fderiv_coord_eq_zero r (fun h ↦ (hF_hfd h).differentiableAt) hF_int hdF_int
  rw [funext hF_fd, integral_sub hG_int (hsq_int.const_mul _), integral_const_mul] at hibp
  have hbr0 : (b r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb r).ne'
  have heq : (2 * (b r : ℂ)) * ∫ h, (h r : ℂ) ^ 2 * G h = ∫ h, G h :=
    (sub_eq_zero.mp hibp).symm
  field_simp [hbr0]; linear_combination heq

/-- Exact norm of `Complex.exp (-corrSusyBos K D T η h k)`. -/
theorem norm_cexp_neg_corrSusyBos (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    ‖Complex.exp (-corrSusyBos K D T η h k)‖ =
      Real.exp (-T * ∑ p : Fin K, ∑ q : Fin K, D p q * k p * k q) := by
  rw [Complex.norm_exp, Complex.neg_re, corrSusyBos_def, Complex.add_re]
  have hI : (Complex.I * ∑ p : Fin K, (k p : ℂ) * (η h p : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub]
    simp [← Complex.ofReal_sum, ← Complex.ofReal_mul]
  have hQ : ((T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ)).re =
      T * ∑ p : Fin K, ∑ q : Fin K, D p q * k p * k q := by
    simp [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [hI, zero_add, hQ, neg_mul]

/-- Exact norm of `Complex.exp (-corrAdjSusyBos K D T u gradH h k)`. -/
theorem norm_cexp_neg_corrAdjSusyBos (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    ‖Complex.exp (-corrAdjSusyBos K D T u gradH h k)‖ =
      Real.exp (-T * ∑ p : Fin K, ∑ q : Fin K, D p q * k p * k q +
        T⁻¹ * ∑ p : Fin K, u h p * gradH h p) := by
  rw [Complex.norm_exp, Complex.neg_re, corrAdjSusyBos_def, Complex.sub_re, Complex.add_re]
  have hI : (Complex.I * ∑ p : Fin K, (k p : ℂ) * ((u h p : ℂ) +
      ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ))).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub]
    simp [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  have hQ : ((T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ)).re =
      T * ∑ p : Fin K, ∑ q : Fin K, D p q * k p * k q := by
    simp [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hR : (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)).re =
      T⁻¹ * ∑ p : Fin K, u h p * gradH h p := by
    simp [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [hI, zero_add, hQ, hR]; ring_nf

/-- Constructor for `IsKIBPAdmissible` from quadratic Gaussian domination in `k`. -/
theorem isKIBPAdmissible_of_quad_bound {K : ℕ} {F : Superfield K}
    (hdiff : ∀ h k, DifferentiableAt ℝ (fun v ↦ berezinIntegral K (F h v)) k)
    (hcont : ∀ h, Continuous (fun v ↦ berezinIntegral K (F h v)))
    (hcont_d : ∀ h p, Continuous (fun v ↦ berezinIntegral K (dK K p F h v)))
    (hbound : ∀ h, ∃ C : ℝ, ∃ b > 0, ∀ v : Fin K → ℝ,
      ‖berezinIntegral K (F h v)‖ ≤
        C * (1 + ∑ q : Fin K, (v q) ^ 2) * Real.exp (-b * ∑ q : Fin K, (v q) ^ 2))
    (hbound_d : ∀ h p, ∃ C : ℝ, ∃ b > 0, ∀ v : Fin K → ℝ,
      ‖berezinIntegral K (dK K p F h v)‖ ≤
        C * (1 + ∑ q : Fin K, (v q) ^ 2) * Real.exp (-b * ∑ q : Fin K, (v q) ^ 2)) :
    IsKIBPAdmissible K F :=
  isKIBPAdmissible_mk hdiff
    (fun h ↦ let ⟨C, _, hb, hbd⟩ := hbound h
      integrable_quad_cexp_fin hb (hcont h).aestronglyMeasurable C hbd)
    (fun p h ↦ let ⟨C, _, hb, hbd⟩ := hbound_d h p
      integrable_quad_cexp_fin hb (hcont_d h p).aestronglyMeasurable C hbd)

/-- Constructor for `IsHIBPAdmissible` from local ball quadratic Gaussian domination in `k`. -/
theorem isHIBPAdmissible_of_quad_bound {K : ℕ} {F : Superfield K}
    (hdiff : ∀ u k, DifferentiableAt ℝ (fun u' ↦ berezinIntegral K (F u' k)) u)
    (hk_int : ∀ u, Integrable (fun k ↦ berezinIntegral K (F u k)))
    (hh_int : Integrable (fun h ↦ ∫ k, berezinIntegral K (F h k)))
    (hdH_int : ∀ p, Integrable (fun h ↦ ∫ k, berezinIntegral K (dH K p F h k)))
    (hcont : ∀ h r,
      Continuous (fun k ↦ fderiv ℝ (fun u' ↦ berezinIntegral K (F u' k)) h (Pi.single r 1))) :
    (∀ h₀ : Fin K → ℝ, ∃ C : ℝ, ∃ b > 0, ∀ u ∈ Metric.ball h₀ 1, ∀ k : Fin K → ℝ,
      ∀ r : Fin K, ‖fderiv ℝ (fun u' ↦ berezinIntegral K (F u' k)) u (Pi.single r 1)‖ ≤
        C * (1 + ∑ p : Fin K, (k p) ^ 2) * Real.exp (-b * ∑ p : Fin K, (k p) ^ 2)) →
    IsHIBPAdmissible K F := fun hdom ↦ by
  refine isHIBPAdmissible_of_dominated hdiff hk_int hh_int hdH_int
    (fun h ↦ (continuous_clm_of_basis _ (hcont h)).aestronglyMeasurable) fun h₀ ↦ ?_
  obtain ⟨C, b, hb, hbd⟩ := hdom h₀
  refine ⟨Metric.ball h₀ 1, Metric.ball_mem_nhds h₀ one_pos,
    fun k ↦ (K : ℝ) * max C 0 * (1 + ∑ p : Fin K, (k p) ^ 2) *
      Real.exp (-b * ∑ p : Fin K, (k p) ^ 2), ?_, fun k u hu ↦ ?_⟩
  · exact integrable_quad_cexp_fin hb (Continuous.aestronglyMeasurable (by fun_prop))
      ((K : ℝ) * max C 0) fun v ↦ by
        have he := Real.exp_nonneg (-b * ∑ p : Fin K, (v p) ^ 2)
        have hs : 0 ≤ 1 + ∑ p : Fin K, (v p) ^ 2 := by positivity
        have hnn : 0 ≤ (K : ℝ) * max C 0 * (1 + ∑ p : Fin K, (v p) ^ 2) *
            Real.exp (-b * ∑ p : Fin K, (v p) ^ 2) := by positivity
        rw [Real.norm_of_nonneg hnn]
  · refine (clm_opNorm_le_sum_single _).trans ?_
    have he := Real.exp_nonneg (-b * ∑ p : Fin K, (k p) ^ 2)
    have hs : 0 ≤ 1 + ∑ p : Fin K, (k p) ^ 2 := by positivity
    calc ∑ r : Fin K, ‖fderiv ℝ (fun u' ↦ berezinIntegral K (F u' k)) u (Pi.single r 1)‖
        ≤ ∑ _r : Fin K, max C 0 * (1 + ∑ p : Fin K, (k p) ^ 2) *
            Real.exp (-b * ∑ p : Fin K, (k p) ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ (hbd u hu k r).trans (by
            gcongr; exact le_max_left C 0)
      _ = (K : ℝ) * max C 0 * (1 + ∑ p : Fin K, (k p) ^ 2) *
            Real.exp (-b * ∑ p : Fin K, (k p) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_abs_mul_le {K : ℕ} (v : Fin K → ℝ) :
    (1 + ∑ q : Fin K, |v q|) ^ 2 ≤ 2 * (K + 1 : ℝ) * (1 + ∑ q : Fin K, (v q) ^ 2) := by
  have hcs : 2 * (∑ q : Fin K, |v q|) ^ 2 ≤ 2 * (K : ℝ) * ∑ q : Fin K, (v q) ^ 2 := by
    have hsum_bd : ∑ p : Fin K, ∑ q : Fin K, 2 * |v p| * |v q| ≤
        ∑ p : Fin K, ∑ q : Fin K, ((v p) ^ 2 + (v q) ^ 2) := by
      refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
      rw [← sq_abs (v p), ← sq_abs (v q)]
      nlinarith [sq_nonneg (|v p| - |v q|)]
    have hl : ∑ p : Fin K, ∑ q : Fin K, 2 * |v p| * |v q| = 2 * (∑ q : Fin K, |v q|) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hr : ∑ p : Fin K, ∑ q : Fin K, ((v p) ^ 2 + (v q) ^ 2) =
        2 * (K : ℝ) * ∑ q : Fin K, (v q) ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  have h1 : (1 + ∑ q : Fin K, |v q|) ^ 2 ≤ 2 * (1 + (∑ q : Fin K, |v q|) ^ 2) := by
    nlinarith [sq_nonneg (1 - ∑ q : Fin K, |v q|)]
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hsq : 0 ≤ ∑ q : Fin K, (v q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma continuous_finset_sum_of {K : ℕ} {E : Type*} [NormedAddCommGroup E]
    (s : Finset (Fin K)) (f : Fin K → (Fin K → ℝ) → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun w : Fin K → ℝ ↦ ∑ i ∈ s, f i w := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s' hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_corrSusyBos_k {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) :
    Continuous fun w : Fin K → ℝ ↦ -corrSusyBos K D T η h w := by
  simp_rw [corrSusyBos_def]
  refine Continuous.neg (Continuous.add ?_ ?_)
  · refine continuous_const.mul (continuous_finset_sum_of Finset.univ _ fun p _ ↦ ?_)
    exact (Complex.continuous_ofReal.comp (continuous_apply p)).mul continuous_const
  · refine continuous_const.mul (continuous_finset_sum_of Finset.univ _ fun p _ ↦ ?_)
    refine continuous_finset_sum_of Finset.univ _ fun q _ ↦ ?_
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply p))).mul
      (Complex.continuous_ofReal.comp (continuous_apply q))

/-- Generic `IsKIBPAdmissible` helper for symmetric `D` with `D ≥ dmin * I > 0` and `T > 0` when
`berezinIntegral K (F h v)` is `(a h + ∑ q, b h q * (v q : ℂ)) * exp (-corrSusyBos K D T η h v)`. -/
theorem isKIBPAdmissible_of_affine_k_corrSusyBos {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) {T : ℝ} (hT : 0 < T) {dmin : ℝ} (hdmin : 0 < dmin)
    (hD_pos : ∀ v : Fin K → ℝ, dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, D p q * v p * v q)
    (η : (Fin K → ℝ) → Fin K → ℝ) (F : Superfield K)
    (a : (Fin K → ℝ) → ℂ) (b : (Fin K → ℝ) → Fin K → ℂ)
    (hF : ∀ h v, berezinIntegral K (F h v) =
      (a h + ∑ q : Fin K, b h q * (v q : ℂ)) * Complex.exp (-corrSusyBos K D T η h v)) :
    IsKIBPAdmissible K F := by
  have hk_fd (v : Fin K → ℝ) (q : Fin K) :
      HasFDerivAt (fun w : Fin K → ℝ ↦ (w q : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q)) v :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q)).hasFDerivAt
  have hbos_hfd (h v : Fin K → ℝ) : HasFDerivAt (fun w ↦ -corrSusyBos K D T η h w)
      (-(Complex.I • ∑ p : Fin K, (η h p : ℂ) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p)) +
        (T : ℂ) • ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) •
          ((v p : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q)) +
           (v q : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))))) v := by
    have h1 : HasFDerivAt (fun w ↦ Complex.I * ∑ p : Fin K, (w p : ℂ) * (η h p : ℂ))
        (Complex.I • ∑ p : Fin K, (η h p : ℂ) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))) v := by
      have ht1 (p : Fin K) : HasFDerivAt (fun w : Fin K → ℝ ↦ (w p : ℂ) * (η h p : ℂ))
          ((η h p : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p))) v :=
        ((hk_fd v p).const_mul (η h p : ℂ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ mul_comm _ _)
      have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ ht1 p
      exact (hs.const_mul Complex.I).congr_fderiv (by ext u; simp [smul_eq_mul])
    have ht (p q : Fin K) : HasFDerivAt (fun w ↦ (D p q : ℂ) * (w p : ℂ) * (w q : ℂ))
        ((D p q : ℂ) • ((v p : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q)) +
          (v q : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p)))) v := by
      have hm := ((hk_fd v p).const_mul (D p q : ℂ)).mul (hk_fd v q)
      refine hm.congr_fderiv (by ext u; simp [smul_eq_mul]; ring)
    have h2_inner (p : Fin K) :
        HasFDerivAt (fun w : Fin K → ℝ ↦ ∑ q : Fin K, (D p q : ℂ) * (w p : ℂ) * (w q : ℂ))
          (∑ q : Fin K, (D p q : ℂ) •
            ((v p : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q)) +
             (v q : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p)))) v :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ ht p q
    have h2 : HasFDerivAt (fun w : Fin K → ℝ ↦ (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K,
        (D p q : ℂ) * (w p : ℂ) * (w q : ℂ))
        ((T : ℂ) • ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) •
          ((v p : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q)) +
           (v q : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj p)))) v := by
      have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ h2_inner p
      exact (hs.const_mul (T : ℂ)).congr_fderiv (by ext u; simp)
    exact (h1.add h2).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp only [corrSusyBos_def]; rfl)
  have hF_diff (h v : Fin K → ℝ) :
      DifferentiableAt ℝ (fun w ↦ berezinIntegral K (F h w)) v := by
    have hp : HasFDerivAt (fun w ↦ a h + ∑ q : Fin K, b h q * (w q : ℂ))
        (∑ q : Fin K, b h q • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q))) v :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hk_fd v q).const_mul (b h q)).const_add
        (a h)
    exact ((hp.mul (hbos_hfd h v).cexp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ hF h w)).differentiableAt
  have hd_eq (h : Fin K → ℝ) (p : Fin K) (v : Fin K → ℝ) :
      berezinIntegral K (dK K p F h v) =
        (b h p - (a h + ∑ q : Fin K, b h q * (v q : ℂ)) *
          (Complex.I * (η h p : ℂ) + 2 * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (v q : ℂ))) *
          Complex.exp (-corrSusyBos K D T η h v) := by
    have hp : HasFDerivAt (fun w ↦ a h + ∑ q : Fin K, b h q * (w q : ℂ))
        (∑ q : Fin K, b h q • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q))) v :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hk_fd v q).const_mul (b h q)).const_add
        (a h)
    have hF_hfd := (hp.mul (hbos_hfd h v).cexp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ hF h w)
    rw [berezinIntegral_dK, hF_hfd.fderiv]
    have hD_swap : (∑ x : Fin K, (D x p : ℂ) * (v x : ℂ)) =
        ∑ q : Fin K, (D p q : ℂ) * (v q : ℂ) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hD.apply x p]
    simp only [add_apply, smul_apply, neg_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Pi.single_apply, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hD_sum : (∑ x : Fin K, ∑ x_1 : Fin K, (D x x_1 : ℂ) *
        ((if x_1 = p then (v x : ℂ) else 0) + (if x = p then (v x_1 : ℂ) else 0))) =
        2 * ∑ q : Fin K, (D p q : ℂ) * (v q : ℂ) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [show (∑ x : Fin K, ∑ x_1 : Fin K,
          (D x x_1 : ℂ) * (if x_1 = p then (v x : ℂ) else 0)) =
          ∑ q : Fin K, (D p q : ℂ) * (v q : ℂ) by
        simp [mul_ite, mul_zero, Finset.sum_ite_eq', hD_swap]]
      rw [Finset.sum_comm, two_mul]; congr 1
      exact Finset.sum_congr rfl fun x_1 _ ↦ by simp [mul_ite, mul_zero, Finset.sum_ite_eq']
    rw [hD_sum]; ring
  have hnorm_exp (h v : Fin K → ℝ) :
      ‖Complex.exp (-corrSusyBos K D T η h v)‖ ≤
        Real.exp (-(T * dmin) * ∑ q : Fin K, (v q) ^ 2) := by
    rw [norm_cexp_neg_corrSusyBos]
    exact Real.exp_le_exp.mpr (by nlinarith [hD_pos v])
  have hcont_lin (c : ℂ) (d : Fin K → ℂ) :
      Continuous fun w : Fin K → ℝ ↦ c + ∑ q : Fin K, d q * (w q : ℂ) :=
    continuous_const.add (continuous_finset_sum_of Finset.univ _ fun q _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply q)))
  have hcont_exp (h : Fin K → ℝ) :
      Continuous fun w : Fin K → ℝ ↦ Complex.exp (-corrSusyBos K D T η h w) :=
    Complex.continuous_exp.comp (continuous_corrSusyBos_k D T η h)
  have hpoly1_bd (h v : Fin K → ℝ) :
      ‖a h + ∑ q : Fin K, b h q * (v q : ℂ)‖ ≤
        (‖a h‖ + ∑ q : Fin K, ‖b h q‖) * (1 + ∑ q : Fin K, |v q|) := by
    have h1 : ‖a h + ∑ q : Fin K, b h q * (v q : ℂ)‖ ≤
        ‖a h‖ + ∑ q : Fin K, ‖b h q‖ * |v q| :=
      (norm_add_le _ _).trans (add_le_add (le_refl _) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun q _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])))
    have hsum_le : ∑ q : Fin K, ‖b h q‖ * |v q| ≤
        (‖a h‖ + ∑ q : Fin K, ‖b h q‖) * ∑ q : Fin K, |v q| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hle := Finset.single_le_sum (fun r (_ : r ∈ Finset.univ) ↦ norm_nonneg (b h r))
        (Finset.mem_univ q)
      linarith [norm_nonneg (a h)]
    linarith [show ‖a h‖ ≤ (‖a h‖ + ∑ q : Fin K, ‖b h q‖) * 1 by
      nlinarith [Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ norm_nonneg (b h q)]]
  refine isKIBPAdmissible_of_quad_bound hF_diff
    (fun h ↦ by simp_rw [hF h]; exact (hcont_lin _ _).mul (hcont_exp h))
    (fun h p ↦ by
      simp_rw [hd_eq h p]
      exact (continuous_const.sub ((hcont_lin (a h) (b h)).mul
        (continuous_const.add (continuous_const.mul
          (continuous_finset_sum_of Finset.univ _ fun q _ ↦
            continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply q))))))).mul
        (hcont_exp h))
    (fun h ↦ ⟨(‖a h‖ + ∑ q : Fin K, ‖b h q‖) * (K + 1 : ℝ), T * dmin, mul_pos hT hdmin,
      fun v ↦ ?_⟩)
    (fun h p ↦ ?_)
  · rw [hF, norm_mul]
    have hq : 1 + ∑ q : Fin K, |v q| ≤ 1 + ∑ q : Fin K, (1 + (v q) ^ 2) := by
      gcongr with q; nlinarith [sq_abs (v q), sq_nonneg (|v q| - 1)]
    have hq2 : 1 + ∑ q : Fin K, (1 + (v q) ^ 2) = (K + 1 : ℝ) + ∑ q : Fin K, (v q) ^ 2 := by
      simp [Finset.sum_add_distrib, Finset.card_univ]; ring
    have hbd1 : ‖a h + ∑ q : Fin K, b h q * (v q : ℂ)‖ ≤
        ((‖a h‖ + ∑ q : Fin K, ‖b h q‖) * (K + 1 : ℝ)) * (1 + ∑ q : Fin K, (v q) ^ 2) := by
      have hsq : 0 ≤ ∑ q : Fin K, (v q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ha_nn : 0 ≤ ‖a h‖ + ∑ q : Fin K, ‖b h q‖ := by positivity
      calc ‖a h + ∑ q : Fin K, b h q * (v q : ℂ)‖
          ≤ (‖a h‖ + ∑ q : Fin K, ‖b h q‖) * ((K + 1 : ℝ) + ∑ q : Fin K, (v q) ^ 2) :=
            (hpoly1_bd h v).trans (mul_le_mul_of_nonneg_left (hq.trans hq2.le) ha_nn)
        _ ≤ (‖a h‖ + ∑ q : Fin K, ‖b h q‖) * ((K + 1 : ℝ) * (1 + ∑ q : Fin K, (v q) ^ 2)) := by
            have hK1 : (1 : ℝ) ≤ K + 1 := by linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
            gcongr; nlinarith
        _ = _ := by ring
    exact mul_le_mul hbd1 (hnorm_exp h v) (norm_nonneg _) (by positivity)
  · let M1 := ‖a h‖ + ∑ q : Fin K, ‖b h q‖
    let M2 := |η h p| + 2 * T * ∑ q : Fin K, |D p q|
    refine ⟨(‖b h p‖ + M1 * M2 * (2 * (K + 1 : ℝ))), T * dmin, mul_pos hT hdmin, fun v ↦ ?_⟩
    rw [hd_eq, norm_mul]
    have hpoly2 : ‖Complex.I * (η h p : ℂ) +
        2 * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (v q : ℂ)‖ ≤
        M2 * (1 + ∑ q : Fin K, |v q|) := by
      have h1 : ‖Complex.I * (η h p : ℂ) +
          2 * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (v q : ℂ)‖ ≤
          |η h p| + 2 * T * ∑ q : Fin K, |D p q| * |v q| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
            Real.norm_of_nonneg hT.le]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦
            by rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs])) (by positivity)
      have hsum_le : ∑ q : Fin K, |D p q| * |v q| ≤
          (∑ q : Fin K, |D p q|) * ∑ q : Fin K, |v q| := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun r _ ↦ abs_nonneg (v r)) (Finset.mem_univ q)) (abs_nonneg _)
      have hS_nn : 0 ≤ ∑ q : Fin K, |v q| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hD_nn : 0 ≤ ∑ q : Fin K, |D p q| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [abs_nonneg (η h p), hT]
    have hsub : ‖b h p - (a h + ∑ q : Fin K, b h q * (v q : ℂ)) * (Complex.I * (η h p : ℂ) +
        2 * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (v q : ℂ))‖ ≤
        (‖b h p‖ + M1 * M2 * (2 * (K + 1 : ℝ))) * (1 + ∑ q : Fin K, (v q) ^ 2) := by
      have h1 := norm_sub_le (b h p) ((a h + ∑ q : Fin K, b h q * (v q : ℂ)) *
        (Complex.I * (η h p : ℂ) + 2 * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (v q : ℂ)))
      rw [norm_mul] at h1
      have hmul := mul_le_mul (hpoly1_bd h v) hpoly2 (norm_nonneg _) (by positivity)
      have hprod := mul_le_mul_of_nonneg_left (sum_abs_mul_le v) (by positivity : 0 ≤ M1 * M2)
      have hsq : 0 ≤ ∑ q : Fin K, (v q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb_le : ‖b h p‖ ≤ ‖b h p‖ * (1 + ∑ q : Fin K, (v q) ^ 2) :=
        le_mul_of_one_le_right (norm_nonneg _) (by linarith)
      linarith [h1, hmul, hprod, hb_le]
    exact (mul_le_mul hsub (hnorm_exp h v) (norm_nonneg _) (by positivity))

/-- Generic `IsKIBPAdmissible` helper for `corrAdjSusyBos K D T u gradH` when
`berezinIntegral K (F h v) = (a h + ∑ q, b h q * (v q : ℂ)) * exp (-corrAdjSusyBos ...)`. -/
theorem isKIBPAdmissible_of_affine_k_corrAdjSusyBos {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) {T : ℝ} (hT : 0 < T) {dmin : ℝ} (hdmin : 0 < dmin)
    (hD_pos : ∀ v : Fin K → ℝ, dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, D p q * v p * v q)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (F : Superfield K)
    (a : (Fin K → ℝ) → ℂ) (b : (Fin K → ℝ) → Fin K → ℂ)
    (hF : ∀ h v, berezinIntegral K (F h v) =
      (a h + ∑ q : Fin K, b h q * (v q : ℂ)) * Complex.exp (-corrAdjSusyBos K D T u gradH h v)) :
    IsKIBPAdmissible K F := by
  let c : (Fin K → ℝ) → ℂ := fun h ↦
    Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ))
  let η : (Fin K → ℝ) → Fin K → ℝ := fun w p ↦ u w p + ∑ q : Fin K, D p q * gradH w q
  refine isKIBPAdmissible_of_affine_k_corrSusyBos hD hT hdmin hD_pos η F
    (fun h ↦ c h * a h) (fun h q ↦ c h * b h q) fun h v ↦ ?_
  have hexp : Complex.exp (-corrAdjSusyBos K D T u gradH h v) =
      c h * Complex.exp (-corrSusyBos K D T η h v) := by
    rw [← Complex.exp_add]; congr 1
    simp only [corrAdjSusyBos_def, corrSusyBos_def, η, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul]
    ring
  rw [hF h v, hexp]
  have hsum : ∑ q : Fin K, (c h * b h q) * (v q : ℂ) = c h * ∑ q : Fin K, b h q * (v q : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum]; ring

/-- Generic `IsHIBPAdmissible` helper for `corrSusyBos K D T η` when
`berezinIntegral K (F h k) = a h * Complex.exp (-corrSusyBos K D T η h k)` with `C¹` `a, η`. -/
theorem isHIBPAdmissible_of_factor_corrSusyBos {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    {T : ℝ} (hT : 0 < T) {dmin : ℝ} (hdmin : 0 < dmin)
    (hD_pos : ∀ v : Fin K → ℝ, dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, D p q * v p * v q)
    (η : (Fin K → ℝ) → Fin K → ℝ) (F : Superfield K) (a : (Fin K → ℝ) → ℂ)
    (hF : ∀ h k, berezinIntegral K (F h k) = a h * Complex.exp (-corrSusyBos K D T η h k))
    (ha_diff : ∀ h, DifferentiableAt ℝ a h)
    (ha_cont : ∀ r, Continuous fun h ↦ fderiv ℝ a h (Pi.single r 1))
    (hη_diff : ∀ h p, DifferentiableAt ℝ (fun u ↦ η u p) h)
    (hη_cont : ∀ p r, Continuous fun h ↦ fderiv ℝ (fun u ↦ η u p) h (Pi.single r 1))
    (hh_int : Integrable (fun h ↦ ∫ k, berezinIntegral K (F h k)))
    (hdH_int : ∀ p, Integrable (fun h ↦ ∫ k, berezinIntegral K (dH K p F h k))) :
    IsHIBPAdmissible K F := by
  have hη_c_hfd (u : Fin K → ℝ) (p : Fin K) :
      HasFDerivAt (fun v ↦ (η v p : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) u)) u :=
    Complex.ofRealCLM.hasFDerivAt.comp u (hη_diff u p).hasFDerivAt
  have hF_hfd (u k : Fin K → ℝ) : HasFDerivAt (fun u' ↦ berezinIntegral K (F u' k))
      ((a u * Complex.exp (-corrSusyBos K D T η u k)) •
          (-(Complex.I • ∑ p : Fin K, (k p : ℂ) •
            (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) u)))) +
        Complex.exp (-corrSusyBos K D T η u k) • fderiv ℝ a u) u := by
    have hbos : HasFDerivAt (fun u' ↦ -corrSusyBos K D T η u' k)
        (-(Complex.I • ∑ p : Fin K, (k p : ℂ) •
          (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) u)))) u := by
      have h1 : HasFDerivAt (fun u' ↦ Complex.I * ∑ p : Fin K, (k p : ℂ) * (η u' p : ℂ))
          (Complex.I • ∑ p : Fin K, (k p : ℂ) •
            (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ η v p) u))) u := by
        have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
          (hη_c_hfd u p).const_mul (k p : ℂ)
        exact hs.const_mul Complex.I
      let c0 : ℂ := (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ)
      have hconst : HasFDerivAt (fun _ : Fin K → ℝ ↦ c0) (0 : (Fin K → ℝ) →L[ℝ] ℂ) u :=
        hasFDerivAt_const c0 u
      have hadd := (h1.add hconst).neg
      simp only [add_zero] at hadd
      exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' ↦ by
        simp only [corrSusyBos_def, c0, Pi.neg_apply, Pi.add_apply])
    have hmul := (ha_diff u).hasFDerivAt.mul hbos.cexp
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' ↦ hF u' k)).congr_fderiv
      ?_
    ext v; simp [smul_eq_mul]; ring
  have hfd_eq (u k : Fin K → ℝ) (idx : Fin K) :
      fderiv ℝ (fun u' ↦ berezinIntegral K (F u' k)) u (Pi.single idx 1) =
        (fderiv ℝ a u (Pi.single idx 1) - a u * Complex.I * ∑ p : Fin K, (k p : ℂ) *
          (fderiv ℝ (fun v ↦ η v p) u (Pi.single idx 1) : ℂ)) *
          Complex.exp (-corrSusyBos K D T η u k) := by
    rw [(hF_hfd u k).fderiv]
    simp only [add_apply, smul_apply, neg_apply, sum_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  have hnorm_exp (u k : Fin K → ℝ) :
      ‖Complex.exp (-corrSusyBos K D T η u k)‖ ≤
        Real.exp (-(T * dmin) * ∑ p : Fin K, (k p) ^ 2) := by
    rw [norm_cexp_neg_corrSusyBos]
    exact Real.exp_le_exp.mpr (by nlinarith [hD_pos k])
  have hk_int : ∀ u, Integrable (fun k ↦ berezinIntegral K (F u k)) := fun u ↦ by
    refine integrable_quad_cexp_fin (mul_pos hT hdmin) ?_ ‖a u‖ fun k ↦ ?_
    · simp_rw [hF u]
      exact Continuous.aestronglyMeasurable
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_corrSusyBos_k D T η u)))
    · rw [hF u k, norm_mul]
      have ha_le : ‖a u‖ ≤ ‖a u‖ * (1 + ∑ p : Fin K, (k p) ^ 2) :=
        le_mul_of_one_le_right (norm_nonneg _)
          (by linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg (k p)])
      exact mul_le_mul ha_le (hnorm_exp u k) (norm_nonneg _) (by positivity)
  have hcont_k (h : Fin K → ℝ) (idx : Fin K) :
      Continuous fun k : Fin K → ℝ ↦ fderiv ℝ (fun u' ↦ berezinIntegral K (F u' k)) h
        (Pi.single idx 1) := by
    simp_rw [fun k ↦ hfd_eq h k idx]
    have hsum_k : Continuous fun k : Fin K → ℝ ↦ ∑ p : Fin K, (k p : ℂ) *
        (fderiv ℝ (fun v ↦ η v p) h (Pi.single idx 1) : ℂ) :=
      continuous_finset_sum_of Finset.univ _ fun p _ ↦
        (Complex.continuous_ofReal.comp (continuous_apply p)).mul continuous_const
    exact (continuous_const.sub (continuous_const.mul hsum_k)).mul
      (Complex.continuous_exp.comp (continuous_corrSusyBos_k D T η h))
  refine isHIBPAdmissible_of_quad_bound (fun u k ↦ (hF_hfd u k).differentiableAt)
    hk_int hh_int hdH_int hcont_k fun h₀ ↦ ?_
  let Mfn : (Fin K → ℝ) → ℝ := fun u ↦ ∑ r : Fin K,
    (‖fderiv ℝ a u (Pi.single r 1)‖ +
      ‖a u‖ * ∑ p : Fin K, |fderiv ℝ (fun v ↦ η v p) u (Pi.single r 1)|)
  have ha_cont0 : Continuous a := continuous_iff_continuousAt.mpr fun h ↦ (ha_diff h).continuousAt
  have hMfn_cont : Continuous Mfn := by
    refine continuous_finset_sum_of Finset.univ _ fun r _ ↦ (ha_cont r).norm.add ?_
    exact ha_cont0.norm.mul (continuous_finset_sum_of Finset.univ _ fun p _ ↦ (hη_cont p r).abs)
  obtain ⟨C, hC⟩ := (isCompact_closedBall h₀ 1).exists_bound_of_continuousOn hMfn_cont.continuousOn
  refine ⟨2 * max C 0, T * dmin, mul_pos hT hdmin, fun u hu k r ↦ ?_⟩
  have hu' : u ∈ Metric.closedBall h₀ 1 := Metric.ball_subset_closedBall hu
  have hCu : Mfn u ≤ C := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC u hu')
  have hM_le : Mfn u ≤ max C 0 := hCu.trans (le_max_left C 0)
  have hterm_le : ‖fderiv ℝ a u (Pi.single r 1)‖ +
      ‖a u‖ * ∑ p : Fin K, |fderiv ℝ (fun v ↦ η v p) u (Pi.single r 1)| ≤ max C 0 :=
    (Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
      (Finset.mem_univ r)).trans hM_le
  have h1 : ‖fderiv ℝ a u (Pi.single r 1)‖ ≤ max C 0 :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) hterm_le
  have h2 : ‖a u‖ * ∑ p : Fin K, |fderiv ℝ (fun v ↦ η v p) u (Pi.single r 1)| ≤ max C 0 :=
    le_trans (le_add_of_nonneg_left (norm_nonneg _)) hterm_le
  rw [hfd_eq u k r, norm_mul]
  have hsq_nn : 0 ≤ ∑ q : Fin K, (k q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpoly : ‖fderiv ℝ a u (Pi.single r 1) - a u * Complex.I * ∑ p : Fin K, (k p : ℂ) *
      (fderiv ℝ (fun v ↦ η v p) u (Pi.single r 1) : ℂ)‖ ≤
      2 * max C 0 * (1 + ∑ q : Fin K, (k q) ^ 2) := by
    have htri : ‖fderiv ℝ a u (Pi.single r 1) - a u * Complex.I * ∑ p : Fin K, (k p : ℂ) *
        (fderiv ℝ (fun v ↦ η v p) u (Pi.single r 1) : ℂ)‖ ≤
        ‖fderiv ℝ a u (Pi.single r 1)‖ +
          ‖a u‖ * ∑ p : Fin K, |k p| * |fderiv ℝ (fun v ↦ η v p) u (Pi.single r 1)| := by
      refine (norm_sub_le _ _).trans (add_le_add (le_refl _) ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
        by rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs])) (norm_nonneg _)
    have hk_le (p : Fin K) : |k p| ≤ 1 + ∑ q : Fin K, (k q) ^ 2 := by
      have hv1 : |k p| ≤ 1 + (k p) ^ 2 := by nlinarith [sq_abs (k p), sq_nonneg (|k p| - 1)]
      have hle : (k p) ^ 2 ≤ ∑ q : Fin K, (k q) ^ 2 :=
        Finset.single_le_sum (fun q _ ↦ sq_nonneg (k q)) (Finset.mem_univ p)
      linarith
    have hsum_bd : ‖a u‖ * ∑ p : Fin K, |k p| * |fderiv ℝ (fun v ↦ η v p) u (Pi.single r 1)| ≤
        (‖a u‖ * ∑ p : Fin K, |fderiv ℝ (fun v ↦ η v p) u (Pi.single r 1)|) *
          (1 + ∑ q : Fin K, (k q) ^ 2) := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ ↦ by
        rw [mul_comm |k p|]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk_le p) (abs_nonneg _))
          (norm_nonneg _)
    have h1' : ‖fderiv ℝ a u (Pi.single r 1)‖ ≤ max C 0 * (1 + ∑ q : Fin K, (k q) ^ 2) :=
      h1.trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
    have h2' := hsum_bd.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
    linarith
  exact mul_le_mul hpoly (hnorm_exp u k) (norm_nonneg _) (by positivity)


/-- Generic `IsHIBPAdmissible` helper for `corrAdjSusyBos K D T u gradH` when
`berezinIntegral K (F h k) = a h * Complex.exp (-corrAdjSusyBos K D T u gradH h k)`. -/
theorem isHIBPAdmissible_of_factor_corrAdjSusyBos {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    {T : ℝ} (hT : 0 < T) {dmin : ℝ} (hdmin : 0 < dmin)
    (hD_pos : ∀ v : Fin K → ℝ, dmin * ∑ p : Fin K, (v p) ^ 2 ≤
      ∑ p : Fin K, ∑ q : Fin K, D p q * v p * v q)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (F : Superfield K) (a : (Fin K → ℝ) → ℂ)
    (hF : ∀ h k, berezinIntegral K (F h k) =
      a h * Complex.exp (-corrAdjSusyBos K D T u gradH h k))
    (ha_diff : ∀ h, DifferentiableAt ℝ a h)
    (ha_cont : ∀ r, Continuous fun h ↦ fderiv ℝ a h (Pi.single r 1))
    (hu_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hu_cont : ∀ p r, Continuous fun h ↦ fderiv ℝ (fun v ↦ u v p) h (Pi.single r 1))
    (hg_diff : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hg_cont : ∀ p r, Continuous fun h ↦ fderiv ℝ (fun v ↦ gradH v p) h (Pi.single r 1))
    (hh_int : Integrable (fun h ↦ ∫ k, berezinIntegral K (F h k)))
    (hdH_int : ∀ p, Integrable (fun h ↦ ∫ k, berezinIntegral K (dH K p F h k))) :
    IsHIBPAdmissible K F := by
  let c : (Fin K → ℝ) → ℂ := fun h ↦
    Complex.exp (((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ))
  let η : (Fin K → ℝ) → Fin K → ℝ := fun w p ↦ u w p + ∑ q : Fin K, D p q * gradH w q
  have hc_hfd (h : Fin K → ℝ) : HasFDerivAt c
      (c h • (((T : ℂ)⁻¹) • ∑ p : Fin K,
        ((u h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ gradH v p) h)) +
         (gradH h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ u v p) h))))) h := by
    have ht (p : Fin K) : HasFDerivAt (fun w ↦ (u w p : ℂ) * (gradH w p : ℂ))
        ((u h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ gradH v p) h)) +
         (gradH h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ u v p) h))) h :=
      (Complex.ofRealCLM.hasFDerivAt.comp h (hu_diff h p).hasFDerivAt).mul
        (Complex.ofRealCLM.hasFDerivAt.comp h (hg_diff h p).hasFDerivAt)
    exact ((HasFDerivAt.fun_sum fun p _ ↦ ht p).const_mul ((T : ℂ)⁻¹)).cexp
  have ha'_hfd (h : Fin K → ℝ) : HasFDerivAt (fun w ↦ a w * c w)
      (a h • (c h • (((T : ℂ)⁻¹) • ∑ p : Fin K,
        ((u h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ gradH v p) h)) +
         (gradH h p : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ (fun v ↦ u v p) h))))) +
       c h • fderiv ℝ a h) h :=
    (ha_diff h).hasFDerivAt.mul (hc_hfd h)
  have hη_hfd (h : Fin K → ℝ) (p : Fin K) : HasFDerivAt (fun w ↦ η w p)
      (fderiv ℝ (fun v ↦ u v p) h +
        ∑ q : Fin K, D p q • fderiv ℝ (fun v ↦ gradH v q) h) h :=
    (hu_diff h p).hasFDerivAt.add
      (HasFDerivAt.fun_sum fun q _ ↦ (hg_diff h q).hasFDerivAt.const_mul (D p q))
  have ha_cont0 : Continuous a := continuous_iff_continuousAt.mpr fun h ↦ (ha_diff h).continuousAt
  have hu_cont0 (p : Fin K) : Continuous fun h ↦ u h p :=
    continuous_iff_continuousAt.mpr fun h ↦ (hu_diff h p).continuousAt
  have hg_cont0 (p : Fin K) : Continuous fun h ↦ gradH h p :=
    continuous_iff_continuousAt.mpr fun h ↦ (hg_diff h p).continuousAt
  have hc_cont : Continuous c := by
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      exact ((Complex.continuous_ofReal.comp (hu_cont0 p)).mul
        (Complex.continuous_ofReal.comp (hg_cont0 p))).add ih
  refine isHIBPAdmissible_of_factor_corrSusyBos hT hdmin hD_pos η F (fun h ↦ a h * c h)
    (fun h k ↦ ?_) (fun h ↦ (ha'_hfd h).differentiableAt) (fun r ↦ ?_)
    (fun h p ↦ (hη_hfd h p).differentiableAt) (fun p r ↦ ?_) hh_int hdH_int
  · have hexp : Complex.exp (-corrAdjSusyBos K D T u gradH h k) =
        c h * Complex.exp (-corrSusyBos K D T η h k) := by
      rw [← Complex.exp_add]; congr 1
      simp only [corrAdjSusyBos_def, corrSusyBos_def, η, Complex.ofReal_add, Complex.ofReal_sum,
        Complex.ofReal_mul]
      ring
    rw [hF h k, hexp]; ring
  · have hfd (h : Fin K → ℝ) : fderiv ℝ (fun w ↦ a w * c w) h (Pi.single r 1) =
        c h * fderiv ℝ a h (Pi.single r 1) +
        a h * c h * ((T : ℂ)⁻¹) * ∑ p : Fin K,
          ((u h p : ℂ) * (fderiv ℝ (fun v ↦ gradH v p) h (Pi.single r 1) : ℂ) +
           (gradH h p : ℂ) * (fderiv ℝ (fun v ↦ u v p) h (Pi.single r 1) : ℂ)) := by
      rw [(ha'_hfd h).fderiv]
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      ring
    simp_rw [hfd]
    refine (hc_cont.mul (ha_cont r)).add (((ha_cont0.mul hc_cont).mul continuous_const).mul ?_)
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      exact (((Complex.continuous_ofReal.comp (hu_cont0 p)).mul
          (Complex.continuous_ofReal.comp (hg_cont p r))).add
        ((Complex.continuous_ofReal.comp (hg_cont0 p)).mul
          (Complex.continuous_ofReal.comp (hu_cont p r)))).add ih
  · have hfd (h : Fin K → ℝ) : fderiv ℝ (fun w ↦ η w p) h (Pi.single r 1) =
        fderiv ℝ (fun v ↦ u v p) h (Pi.single r 1) +
        ∑ q : Fin K, D p q * fderiv ℝ (fun v ↦ gradH v q) h (Pi.single r 1) := by
      rw [(hη_hfd h p).fderiv]
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul]
    simp_rw [hfd]
    refine (hu_cont p r).add ?_
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert q s hq ih =>
      simp only [Finset.sum_insert hq]
      exact (continuous_const.mul (hg_cont q r)).add ih

end GaussianAdmissibilityHelpers

end Papers.arxiv_2101_08766


