module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Michael Perlmutter, Nada
   Sissouno, Aditya Viswanathan, "Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably
   Accurate and Noise Robust Numerical Inversion of Spectrogram Measurements", arXiv:2106.02517,
   https://arxiv.org/abs/2106.02517, DOI: https://doi.org/10.1007/s00041-022-09988-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02517.DoubleAliasing

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Sharp Wigner Error Bound Under Compactly Supported Masks

Formalization of the sharp `O((1/s)^k + (1/r)^k)` Frobenius-norm error bound for the Wigner
discretization error under compactly supported `C^k` (`k ≥ 2`) masks in *Phase Retrieval for
$L^2([-\pi,\pi])$ via the Provably Accurate and Noise Robust Numerical Inversion of Spectrogram
Measurements* (`arXiv:2106.02517`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_02517.frobNorm_wignerTransform_sub_le_of_compact_sharp`: sharp bound
  `‖W_{K,L}((Y - T')_{K,L})‖_F ≤ C_{f,m} ((1/s)^k + (1/r)^k) + (K L)^{-1/2} ‖η_{K,L}‖_F`.

## Source correspondence

* `arXiv_main.tex`: Section 3.2 (sharp `ℓ²`-averaged analysis of
  `Z - T` and `T - T'` improving `frobNorm_wignerTransform_sub_le_of_compact` to order `k`).

## Formalization notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory

namespace Papers.arxiv_2106_02517

/-! ### 1. Auxiliary Bounds and Periodic Approximation Tools -/

section Helpers

private lemma odd_of_dvd {d K : ℕ} (hd : Odd d) (hK : K ∣ d) : Odd K := by
  obtain ⟨m, rfl⟩ := hK; exact (Nat.odd_mul.mp hd).1

private lemma neg_pi_lt_pi : -Real.pi < Real.pi := by linarith [Real.pi_pos]

private lemma mul_div_inj_centeredRange {d K : ℕ} (hd : Odd d) (hK : K ∣ d) :
    Function.Injective (fun k : centeredRange K ↦ k.1 * ((d / K : ℕ) : ℤ)) := by
  have hq : 0 < d / K := Nat.div_pos (Nat.le_of_dvd hd.pos hK) (odd_of_dvd hd hK).pos
  exact fun _ _ h ↦ Subtype.ext (mul_right_cancel₀ (Int.natCast_ne_zero.mpr hq.ne') h)

private lemma norm_ofReal_sq_sub (a b : ℝ) : ‖((a : ℂ) - (b : ℂ))‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma abs_norm_sq_sub_le (z w : ℂ) {M : ℝ} (hM : ‖z‖ + ‖w‖ ≤ M) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ M * ‖z - w‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖w‖)]
  exact mul_le_mul hM (abs_norm_sub_norm_le z w) (abs_nonneg _) (hM.trans' (by positivity))

private lemma norm_le_two_mul_of_proj {k : ℕ} {g : ℝ → ℂ} {C x : ℝ}
    (hP : ‖fourierProj (centeredRange 2) g x‖ ≤ C)
    (herr : ‖g x - fourierProj (centeredRange 2) g x‖ ≤ C * ((2 : ℝ)⁻¹) ^ (k - 1)) :
    ‖g x‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hP
  have h1 : ‖g x - fourierProj (centeredRange 2) g x‖ ≤ C :=
    herr.trans (mul_le_of_le_one_right hC (pow_le_one₀ (by positivity) (by norm_num)))
  have htri := norm_add_le (fourierProj (centeredRange 2) g x)
    (g x - fourierProj (centeredRange 2) g x)
  rw [add_sub_cancel] at htri; linarith

private lemma compact_uniform_bound_on_Icc {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℂ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) :
    ∃ C_f : ℝ, 0 < C_f ∧ (∀ (A : Finset ℤ) (x : ℝ), ‖fourierProj A f x‖ ≤ C_f) ∧
      (∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖f x‖ ≤ 2 * C_f) := by
  obtain ⟨C_f, hCf_pos, hPf_bound, hf_err⟩ := fourierProj_uniform_bound hk hf (.inr hf_supp)
  exact ⟨C_f, hCf_pos, hPf_bound, fun x hx ↦
    norm_le_two_mul_of_proj (hPf_bound (centeredRange 2) x) (hf_err (n := 2) le_rfl x hx)⟩

private lemma periodizeMask_uniform_bound_sharp {k : ℕ} (hk : 2 ≤ k) {m_tilde : ℝ → ℂ}
    {b : ℝ} (hm : ContDiff ℝ k m_tilde) (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) :
    ContDiff ℝ k (periodizeMask m_tilde) ∧ ∃ C_m : ℝ, 0 < C_m ∧
      (∀ (A : Finset ℤ) (y : ℝ), ‖fourierProj A (periodizeMask m_tilde) y‖ ≤ C_m) ∧
      (∀ y : ℝ, ‖periodizeMask m_tilde y‖ ≤ 2 * C_m) := by
  let m : ℝ → ℂ := periodizeMask m_tilde
  have hm_cd : ContDiff ℝ k m := periodizeMask_contDiff hm hm_supp
  have hm_per : Function.Periodic m (2 * Real.pi) := periodizeMask_periodic m_tilde
  obtain ⟨C_m, hCm_pos, hPm_bound, hm_err⟩ := fourierProj_uniform_bound hk hm_cd (.inl hm_per)
  refine ⟨hm_cd, C_m, hCm_pos, hPm_bound, fun y ↦ ?_⟩
  let q : ℤ := Int.floor ((y + Real.pi) / (2 * Real.pi))
  let y₀ : ℝ := y - (q : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (q : ℝ) * (2 * Real.pi) ≤ y + Real.pi := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have h2 : y + Real.pi < ((q : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have hy₀ : y₀ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
  have hm_eq : m y = m y₀ := by
    rw [show y = y₀ + q • (2 * Real.pi) by dsimp [y₀]; rw [zsmul_eq_mul]; ring]
    exact hm_per.zsmul q y₀
  change ‖m y‖ ≤ 2 * C_m; rw [hm_eq]
  exact norm_le_two_mul_of_proj (hPm_bound (centeredRange 2) y₀) (hm_err (n := 2) le_rfl y₀ hy₀)

private lemma intervalL2Sq_sub_fourierProj_compact_le {k : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ k f)
    (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) :
    ∃ C_fL2 : ℝ, 0 < C_fL2 ∧ ∀ {s : ℕ}, 2 ≤ s →
      intervalL2Sq (fun x ↦ f x - fourierProj (centeredRange s) f x) ≤
        C_fL2 * ((s : ℝ)⁻¹) ^ (2 * k) := by
  have hIoo := support_subset_Ioo_of_continuous_of_support_Icc hf.continuous hf_supp
  obtain ⟨C_fL2, hCfL2_pos, hbound⟩ := intervalL2Sq_sub_fourierProj_le_pow_two_k_of_periodic
    (periodizeMask_contDiff hf hIoo) (periodizeMask_periodic f)
  refine ⟨C_fL2, hCfL2_pos, fun {s} hs ↦ ?_⟩
  have hproj_eq : fourierProj (centeredRange s) (periodizeMask f) =
      fourierProj (centeredRange s) f := by
    ext x; simp only [fourierProj_apply, fourierCoeffPi_periodizeMask_eq hf.continuous hf_supp]
  rw [show intervalL2Sq (fun x ↦ f x - fourierProj (centeredRange s) f x) = intervalL2Sq (fun x ↦
      periodizeMask f x - fourierProj (centeredRange s) (periodizeMask f) x) by
    rw [intervalL2Sq_def, intervalL2Sq_def]; refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le neg_pi_lt_pi.le] at hx
    rw [periodizeMask_eq_self_on_Icc le_rfl hIoo hx, hproj_eq]]
  exact hbound hs

private lemma intervalL2Sq_mul_le {u v : ℝ → ℂ} {C : ℝ} (hu : Continuous u) (hv : Continuous v)
    (hb : ∀ x, ‖u x‖ ≤ C) : intervalL2Sq (fun x ↦ u x * v x) ≤ C ^ 2 * intervalL2Sq v := by
  rw [intervalL2Sq_def, intervalL2Sq_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on neg_pi_lt_pi.le
    (((hu.mul hv).norm.pow 2).intervalIntegrable _ _)
    (((hv.norm.pow 2).const_mul _).intervalIntegrable _ _) fun x _ ↦ ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by have := hb x; nlinarith [norm_nonneg (u x)]) (sq_nonneg _)

private lemma avg_frobNorm_le_of_row_sum_sq {d K L : ℕ} (hd : Odd d) (hK : K ∣ d) (hL : L ∣ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ ℓ' : centeredRange L,
      ∑ k' : centeredRange K, ‖subsampleMatrix hK hL M k' ℓ'‖ ^ 2 ≤ B) :
    (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL M) ≤ Real.sqrt B := by
  have hK_odd := odd_of_dvd hd hK; have hL_odd := odd_of_dvd hd hL
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_odd.pos
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_odd.pos
  have hcardL : Fintype.card (centeredRange L) = L := by
    simpa using card_centeredRange_of_odd hL_odd
  refine (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (frobNorm_nonneg _))
    (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, frobNorm_sq,
    Finset.sum_comm, Real.sq_sqrt hB]
  calc ((K : ℝ) * L)⁻¹ * ∑ ℓ' : centeredRange L,
        ∑ k' : centeredRange K, ‖subsampleMatrix hK hL M k' ℓ'‖ ^ 2
      ≤ ((K : ℝ) * L)⁻¹ * ∑ _ℓ' : centeredRange L, B := by gcongr with ℓ' _; exact hrow ℓ'
    _ = (K : ℝ)⁻¹ * B := by
        rw [Finset.sum_const, Finset.card_univ, hcardL, nsmul_eq_mul]
        field_simp [hK_pos.ne', hL_pos.ne']
    _ ≤ 1 * B := by gcongr; exact inv_le_one_of_one_le₀ (by exact_mod_cast hK_odd.pos : (1 : ℝ) ≤ K)
    _ = B := one_mul _

end Helpers

/-! ### 2. Part A: Sharp `ℓ²`-Averaged Bound for `Z - T` -/

section PartA

private lemma entry_norm_measZ_sub_measT_le {f m : ℝ → ℂ} {C_f C_m : ℝ} (hCf : 0 < C_f)
    (hf_cont : Continuous f) (hm_cont : Continuous m)
    (hf_bound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖f x‖ ≤ 2 * C_f)
    (hPf_bound : ∀ (A : Finset ℤ) (x : ℝ), ‖fourierProj A f x‖ ≤ C_f)
    (hm_bound : ∀ y : ℝ, ‖m y‖ ≤ 2 * C_m)
    (hPm_bound : ∀ (A : Finset ℤ) (y : ℝ), ‖fourierProj A m y‖ ≤ C_m)
    {d s r : ℕ} (ω ℓ : centeredRange d) :
    let t : ℝ := 2 * Real.pi * (ℓ.1 : ℝ) / d
    let g : ℝ → ℂ := fun x ↦ f x * m (x - t)
    let h : ℝ → ℂ := fun x ↦
      fourierProj (centeredRange s) f x * fourierProj (centeredRange r) m (x - t)
    ‖(measZ f m d - measT f m d s r) ω ℓ‖ ≤
      20 * Real.pi ^ 2 * C_f * C_m * ‖fourierCoeffPi (fun x ↦ g x - h x) ω.1‖ := by
  intro t g h; rw [Matrix.sub_apply, measZ_apply, measT_apply, norm_ofReal_sq_sub]
  let I₁ : ℂ := ∫ x in (-Real.pi)..Real.pi, g x * Complex.exp (-Complex.I * (ω.1 : ℝ) * x)
  let I₂ : ℂ := ∫ x in (-Real.pi)..Real.pi, h x * Complex.exp (-Complex.I * (ω.1 : ℝ) * x)
  have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
  have hI₁_le : ‖I₁‖ ≤ 8 * Real.pi * C_f * C_m :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * C_f * C_m) fun x hx ↦ by
      rw [Set.uIoc_of_le neg_pi_lt_pi.le] at hx
      rw [norm_mul, show -Complex.I * (ω.1 : ℝ) * x = ((-(ω.1 * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]
      exact (mul_le_mul (hf_bound x ⟨hx.1.le, hx.2⟩) (hm_bound _) (norm_nonneg _)
        (by linarith)).trans_eq (by ring)).trans (by rw [hlen]; exact le_of_eq (by ring))
  have hI₂_le : ‖I₂‖ ≤ 2 * Real.pi * C_f * C_m :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_f * C_m) fun x _ ↦ by
      rw [norm_mul, show -Complex.I * (ω.1 : ℝ) * x = ((-(ω.1 * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]
      exact mul_le_mul (hPf_bound _ x) (hPm_bound _ (x - t)) (norm_nonneg _) hCf.le).trans
      (by rw [hlen]; exact le_of_eq (by ring))
  have hg_cont : Continuous g := hf_cont.mul (hm_cont.comp (continuous_id.sub continuous_const))
  have hh_cont : Continuous h := (fourierProj_continuous _ f).mul
    ((fourierProj_continuous _ m).comp (continuous_id.sub continuous_const))
  have hg_int : IntervalIntegrable (fun x ↦ g x * Complex.exp (-Complex.I * (ω.1 : ℝ) * x))
      volume (-Real.pi) Real.pi := (hg_cont.mul (by fun_prop)).intervalIntegrable _ _
  have hh_int : IntervalIntegrable (fun x ↦ h x * Complex.exp (-Complex.I * (ω.1 : ℝ) * x))
      volume (-Real.pi) Real.pi := (hh_cont.mul (by fun_prop)).intervalIntegrable _ _
  have hdiff : I₁ - I₂ = (2 * Real.pi : ℂ) * fourierCoeffPi (fun x ↦ g x - h x) ω.1 := by
    dsimp only [I₁, I₂]
    rw [← intervalIntegral.integral_sub hg_int hh_int, fourierCoeffPi_def,
      show ∫ x in (-Real.pi)..Real.pi, (g x * Complex.exp (-Complex.I * (ω.1 : ℝ) * x) -
          h x * Complex.exp (-Complex.I * (ω.1 : ℝ) * x)) = ∫ x in (-Real.pi)..Real.pi,
        (g x - h x) * Complex.exp (-Complex.I * (ω.1 : ℂ) * x) by
        exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; ring,
      ← mul_assoc, one_div, mul_inv_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]
  calc |‖I₁‖ ^ 2 - ‖I₂‖ ^ 2| ≤ (10 * Real.pi * C_f * C_m) * ‖I₁ - I₂‖ :=
        abs_norm_sq_sub_le I₁ I₂ (by linarith)
    _ = 20 * Real.pi ^ 2 * C_f * C_m * ‖fourierCoeffPi (fun x ↦ g x - h x) ω.1‖ := by
        rw [hdiff, norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring

private lemma intervalL2Sq_prod_sub_proj_le {k : ℕ} {f m : ℝ → ℂ} {C_f C_m C_fL2 C_mL2 : ℝ}
    (hf_cont : Continuous f) (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hPf_bound : ∀ (A : Finset ℤ) (x : ℝ), ‖fourierProj A f x‖ ≤ C_f)
    (hm_bound : ∀ y : ℝ, ‖m y‖ ≤ 2 * C_m)
    (hf_L2 : ∀ {s : ℕ}, 2 ≤ s → intervalL2Sq (fun x ↦ f x - fourierProj (centeredRange s) f x) ≤
      C_fL2 * ((s : ℝ)⁻¹) ^ (2 * k))
    (hm_L2 : ∀ {r : ℕ}, 2 ≤ r → intervalL2Sq (fun y ↦ m y - fourierProj (centeredRange r) m y) ≤
      C_mL2 * ((r : ℝ)⁻¹) ^ (2 * k))
    {s r : ℕ} (hs : 2 ≤ s) (hr : 2 ≤ r) (t : ℝ) :
    intervalL2Sq (fun x ↦ f x * m (x - t) -
        fourierProj (centeredRange s) f x * fourierProj (centeredRange r) m (x - t)) ≤
      8 * C_m ^ 2 * C_fL2 * ((s : ℝ)⁻¹) ^ (2 * k) +
        2 * C_f ^ 2 * C_mL2 * ((r : ℝ)⁻¹) ^ (2 * k) := by
  let u₁ : ℝ → ℂ := fun x ↦ m (x - t) * (f x - fourierProj (centeredRange s) f x)
  let u₂ : ℝ → ℂ := fun x ↦
    fourierProj (centeredRange s) f x * (m (x - t) - fourierProj (centeredRange r) m (x - t))
  have hm_t : Continuous fun x ↦ m (x - t) := hm_cont.comp (continuous_id.sub continuous_const)
  have hf_d : Continuous fun x ↦ f x - fourierProj (centeredRange s) f x :=
    hf_cont.sub (fourierProj_continuous _ f)
  have hm_td : Continuous fun x ↦ m (x - t) - fourierProj (centeredRange r) m (x - t) :=
    (hm_cont.sub (fourierProj_continuous _ m)).comp (continuous_id.sub continuous_const)
  have hu₁ : Continuous u₁ := hm_t.mul hf_d
  have hu₂ : Continuous u₂ := (fourierProj_continuous _ f).mul hm_td
  rw [show (fun x ↦ f x * m (x - t) - fourierProj (centeredRange s) f x *
      fourierProj (centeredRange r) m (x - t)) = fun x ↦ u₁ x + u₂ x by
    ext x; dsimp only [u₁, u₂]; ring]
  have hadd := intervalL2Sq_add_le ((hu₁.norm.pow 2).intervalIntegrable (-Real.pi) Real.pi)
    ((hu₂.norm.pow 2).intervalIntegrable (-Real.pi) Real.pi)
    (((hu₁.add hu₂).norm.pow 2).intervalIntegrable (-Real.pi) Real.pi)
  have hL2_1 : intervalL2Sq u₁ ≤ 4 * C_m ^ 2 * (C_fL2 * ((s : ℝ)⁻¹) ^ (2 * k)) := by
    have hmul := intervalL2Sq_mul_le hm_t hf_d (fun x ↦ hm_bound (x - t))
    rw [show (2 * C_m) ^ 2 = 4 * C_m ^ 2 by ring] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (hf_L2 hs) (by positivity))
  have hL2_2 : intervalL2Sq u₂ ≤ C_f ^ 2 * (C_mL2 * ((r : ℝ)⁻¹) ^ (2 * k)) := by
    have hmul := intervalL2Sq_mul_le (fourierProj_continuous (centeredRange s) f) hm_td
      (fun x ↦ hPf_bound _ x)
    have hper_diff : Function.Periodic (fun y ↦ m y - fourierProj (centeredRange r) m y)
        (2 * Real.pi) := hm_per.sub (fourierProj_periodic (centeredRange r) m)
    rw [intervalL2Sq_comp_sub hper_diff t] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (hm_L2 hr) (by positivity))
  linarith

private lemma partA_row_sum_sq_le {k : ℕ} {f m : ℝ → ℂ} {C_f C_m C_fL2 C_mL2 : ℝ}
    (hCf : 0 < C_f) (hf_cont : Continuous f) (hm_cont : Continuous m)
    (hm_per : Function.Periodic m (2 * Real.pi))
    (hf_bound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖f x‖ ≤ 2 * C_f)
    (hPf_bound : ∀ (A : Finset ℤ) (x : ℝ), ‖fourierProj A f x‖ ≤ C_f)
    (hm_bound : ∀ y : ℝ, ‖m y‖ ≤ 2 * C_m)
    (hPm_bound : ∀ (A : Finset ℤ) (y : ℝ), ‖fourierProj A m y‖ ≤ C_m)
    (hf_L2 : ∀ {s : ℕ}, 2 ≤ s → intervalL2Sq (fun x ↦ f x - fourierProj (centeredRange s) f x) ≤
      C_fL2 * ((s : ℝ)⁻¹) ^ (2 * k))
    (hm_L2 : ∀ {r : ℕ}, 2 ≤ r → intervalL2Sq (fun y ↦ m y - fourierProj (centeredRange r) m y) ≤
      C_mL2 * ((r : ℝ)⁻¹) ^ (2 * k))
    {d r s K L : ℕ} (hd : Odd d) (hK : K ∣ d) (hL : L ∣ d) (hs : 2 ≤ s) (hr : 2 ≤ r)
    (ℓ' : centeredRange L) :
    let B_L2 : ℝ := max (8 * C_m ^ 2 * C_fL2) (2 * C_f ^ 2 * C_mL2)
    ∑ k' : centeredRange K, ‖subsampleMatrix hK hL (measZ f m d - measT f m d s r) k' ℓ'‖ ^ 2 ≤
      200 * Real.pi ^ 3 * C_f ^ 2 * C_m ^ 2 * B_L2 *
        (((s : ℝ)⁻¹) ^ (2 * k) + ((r : ℝ)⁻¹) ^ (2 * k)) := by
  intro B_L2
  let ℓ : centeredRange d := ⟨ℓ'.1 * ((d / L : ℕ) : ℤ), mul_div_mem_centeredRange hL ℓ'.2⟩
  let t : ℝ := 2 * Real.pi * (ℓ.1 : ℝ) / d
  let diff : ℝ → ℂ := fun x ↦ f x * m (x - t) -
    fourierProj (centeredRange s) f x * fourierProj (centeredRange r) m (x - t)
  have hdiff_cont : Continuous diff := (hf_cont.mul (hm_cont.comp
    (continuous_id.sub continuous_const))).sub ((fourierProj_continuous _ f).mul
    ((fourierProj_continuous _ m).comp (continuous_id.sub continuous_const)))
  have hrow_term : ∀ k' : centeredRange K, ‖subsampleMatrix hK hL (measZ f m d -
        measT f m d s r) k' ℓ'‖ ^ 2 ≤ (20 * Real.pi ^ 2 * C_f * C_m) ^ 2 *
      ‖fourierCoeffPi diff (k'.1 * ((d / K : ℕ) : ℤ))‖ ^ 2 := fun k' ↦ by
    let ω : centeredRange d := ⟨k'.1 * ((d / K : ℕ) : ℤ), mul_div_mem_centeredRange hK k'.2⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (entry_norm_measZ_sub_measT_le hCf hf_cont hm_cont
      hf_bound hPf_bound hm_bound hPm_bound (d := d) (s := s) (r := r) ω ℓ) 2).trans_eq
      (by ring)
  have hsum_fc : ∑ k' : centeredRange K, ‖fourierCoeffPi diff (k'.1 * ((d / K : ℕ) : ℤ))‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * intervalL2Sq diff := by
    have hle := (summable_norm_sq_fourierCoeffPi hdiff_cont).sum_le_tsum (Finset.image
      (fun k' : centeredRange K ↦ k'.1 * ((d / K : ℕ) : ℤ)) Finset.univ) fun _ _ ↦ sq_nonneg _
    rw [Finset.sum_image (fun x _ y _ h ↦ mul_div_inj_centeredRange hd hK h),
      tsum_norm_sq_fourierCoeffPi_eq hdiff_cont] at hle
    simpa using hle
  have hL2_le : intervalL2Sq diff ≤ B_L2 * (((s : ℝ)⁻¹) ^ (2 * k) + ((r : ℝ)⁻¹) ^ (2 * k)) := by
    have hb := intervalL2Sq_prod_sub_proj_le hf_cont hm_cont hm_per hPf_bound hm_bound hf_L2 hm_L2
      hs hr t
    have hs_nn : 0 ≤ ((s : ℝ)⁻¹) ^ (2 * k) := by positivity
    have hr_nn : 0 ≤ ((r : ℝ)⁻¹) ^ (2 * k) := by positivity
    nlinarith [le_max_left (8 * C_m ^ 2 * C_fL2) (2 * C_f ^ 2 * C_mL2),
      le_max_right (8 * C_m ^ 2 * C_fL2) (2 * C_f ^ 2 * C_mL2)]
  calc _ ≤ (20 * Real.pi ^ 2 * C_f * C_m) ^ 2 *
          ∑ k' : centeredRange K, ‖fourierCoeffPi diff (k'.1 * ((d / K : ℕ) : ℤ))‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k' _ ↦ hrow_term k'
    _ ≤ (20 * Real.pi ^ 2 * C_f * C_m) ^ 2 *
          ((2 * Real.pi)⁻¹ * (B_L2 * (((s : ℝ)⁻¹) ^ (2 * k) + ((r : ℝ)⁻¹) ^ (2 * k)))) := by
        gcongr; exact hsum_fc.trans (mul_le_mul_of_nonneg_left hL2_le (by positivity))
    _ = 200 * Real.pi ^ 3 * C_f ^ 2 * C_m ^ 2 * B_L2 *
          (((s : ℝ)⁻¹) ^ (2 * k) + ((r : ℝ)⁻¹) ^ (2 * k)) := by
        field_simp [Real.pi_ne_zero]; ring

private lemma partA_frobNorm_le {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ} {b : ℝ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hm : ContDiff ℝ k m_tilde) (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ {d r s K L : ℕ}, Odd d → 2 ≤ s → 2 ≤ r →
      ∀ (hK : K ∣ d) (hL : L ∣ d),
      (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ *
        frobNorm (subsampleMatrix hK hL
          (measZ f (periodizeMask m_tilde) d - measT f (periodizeMask m_tilde) d s r)) ≤
        C_A * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) := by
  let m : ℝ → ℂ := periodizeMask m_tilde
  obtain ⟨C_f, hCf_pos, hPf_bound, hf_bound⟩ := compact_uniform_bound_on_Icc hk hf hf_supp
  obtain ⟨hm_cd, C_m, _, hPm_bound, hm_bound⟩ := periodizeMask_uniform_bound_sharp hk hm hm_supp
  obtain ⟨C_fL2, _, hf_L2⟩ := intervalL2Sq_sub_fourierProj_compact_le hf hf_supp
  obtain ⟨C_mL2, _, hm_L2⟩ :=
    intervalL2Sq_sub_fourierProj_le_pow_two_k_of_periodic hm_cd (periodizeMask_periodic m_tilde)
  let B_L2 : ℝ := max (8 * C_m ^ 2 * C_fL2) (2 * C_f ^ 2 * C_mL2)
  let B_A : ℝ := 200 * Real.pi ^ 3 * C_f ^ 2 * C_m ^ 2 * B_L2
  have hBA_pos : 0 < B_A := by
    have hBL2 : 0 < B_L2 := lt_of_lt_of_le (by positivity) (le_max_left _ _); positivity
  refine ⟨Real.sqrt B_A, Real.sqrt_pos.mpr hBA_pos, fun {d r s K L} hd hs hr hK hL ↦ ?_⟩
  have hrow := partA_row_sum_sq_le hCf_pos hf.continuous hm_cd.continuous
    (periodizeMask_periodic m_tilde) hf_bound hPf_bound hm_bound hPm_bound hf_L2 hm_L2
    hd hK hL hs hr
  have hpow_sq : ((s : ℝ)⁻¹) ^ (2 * k) + ((r : ℝ)⁻¹) ^ (2 * k) ≤
      (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) ^ 2 := by
    rw [show ((s : ℝ)⁻¹) ^ (2 * k) = (((s : ℝ)⁻¹) ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k],
      show ((r : ℝ)⁻¹) ^ (2 * k) = (((r : ℝ)⁻¹) ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k]]
    nlinarith [show (0 : ℝ) ≤ ((s : ℝ)⁻¹) ^ k by positivity,
      show (0 : ℝ) ≤ ((r : ℝ)⁻¹) ^ k by positivity]
  calc (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ *
        frobNorm (subsampleMatrix hK hL (measZ f m d - measT f m d s r))
      ≤ Real.sqrt (B_A * (((s : ℝ)⁻¹) ^ (2 * k) + ((r : ℝ)⁻¹) ^ (2 * k))) :=
        avg_frobNorm_le_of_row_sum_sq hd hK hL _ (by positivity) hrow
    _ ≤ Real.sqrt (B_A * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpow_sq hBA_pos.le)
    _ = Real.sqrt B_A * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) := by
        rw [Real.sqrt_mul hBA_pos.le, Real.sqrt_sq (by positivity)]

end PartA

/-! ### 3. Part B: Sharp `ℓ²`-Averaged Bound for `T - T'` -/

section PartB

section FourierSeries

local instance instTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma fourierCoeffPi_eq_addCircle_fourierCoeff
    (g : ℝ → ℂ) (hper : Function.Periodic g (2 * Real.pi)) (n : ℤ) :
    fourierCoeffPi g n = fourierCoeff hper.lift n := by
  have heq : (fun x : ℝ ↦ hper.lift (x : AddCircle (2 * Real.pi))) = g := funext fun _ ↦ rfl
  rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (a := -Real.pi) (f := hper.lift) n, heq,
    fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi),
    fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
    show -Real.pi + 2 * Real.pi = Real.pi by ring, show Real.pi - -Real.pi = 2 * Real.pi by ring]

private lemma summable_int_of_abs_pow_le {f : ℤ → ℝ} (C : ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hf0 : ∀ n, 0 ≤ f n) (hbd : ∀ n : ℤ, n ≠ 0 → f n ≤ C * (|(n : ℝ)| ^ k)⁻¹) :
    Summable f := by
  have hpow := Real.summable_one_div_nat_pow.mpr (by omega : 1 < k); simp only [one_div] at hpow
  have hsucc := (hpow.mul_left C).comp_injective Nat.succ_injective
  have hpos : Summable (fun m : ℕ ↦ f (m : ℤ)) := (summable_nat_add_iff 1).mp
    (Summable.of_nonneg_of_le (fun _ ↦ hf0 _) (fun m ↦ by
      have h := hbd ((m + 1 : ℕ) : ℤ) (by omega)
      rwa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (m + 1) : (0 : ℝ) ≤ _)] at h) hsucc)
  have hneg : Summable (fun m : ℕ ↦ f (-(m : ℤ))) := (summable_nat_add_iff 1).mp
    (Summable.of_nonneg_of_le (fun _ ↦ hf0 _) (fun m ↦ by
      have h := hbd (-((m + 1 : ℕ) : ℤ)) (by omega)
      rwa [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (m + 1) : (0 : ℝ) ≤ _)] at h) hsucc)
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private lemma summable_norm_fourierCoeffPi_of_contDiff {g : ℝ → ℂ} {k : ℕ} (hk : 2 ≤ k)
    (hg : ContDiff ℝ k g) (hper : Function.Periodic g (2 * Real.pi)) :
    Summable (fun n : ℤ ↦ ‖fourierCoeffPi g n‖) := by
  obtain ⟨C, _, hdecay⟩ := exists_abs_pow_mul_norm_fourierCoeffPi_le_of_periodic hg hper
  exact summable_int_of_abs_pow_le C hk (fun _ ↦ norm_nonneg _) fun n hn ↦
    (le_mul_inv_iff₀ (pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) k)).mpr
      (by simpa [mul_comm] using hdecay n)

private lemma hasSum_fourierSeries_of_contDiff {g : ℝ → ℂ} {k : ℕ} (hk : 2 ≤ k)
    (hg : ContDiff ℝ k g) (hper : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    HasSum (fun n : ℤ ↦ fourierCoeffPi g n * Complex.exp (Complex.I * n * x)) (g x) := by
  let G : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hg.continuous⟩
  have hsumm : Summable (fourierCoeff G) := Summable.of_norm <| by
    change Summable fun n ↦ ‖fourierCoeff hper.lift n‖
    simpa only [← fourierCoeffPi_eq_addCircle_fourierCoeff g hper] using
      summable_norm_fourierCoeffPi_of_contDiff hk hg hper
  refine (has_pointwise_sum_fourier_series_of_summable hsumm
    (x : AddCircle (2 * Real.pi))).congr_fun fun n ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, show fourierCoeff G n = fourierCoeffPi g n from
    (fourierCoeffPi_eq_addCircle_fourierCoeff g hper n).symm]
  congr 2; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp

end FourierSeries

private noncomputable def tailCoeff (m : ℝ → ℂ) (r : ℕ) (n : ℤ) : ℂ :=
  if n ∈ centeredRange r then 0 else fourierCoeffPi m n

private lemma hasSum_vecZ_sub_vecY {k : ℕ} (hk : 2 ≤ k) {m : ℝ → ℂ} (hm : ContDiff ℝ k m)
    (hper : Function.Periodic m (2 * Real.pi)) (d r : ℕ) (p : ℤ) :
    HasSum (fun n : ℤ ↦ tailCoeff m r n *
        Complex.exp (Complex.I * n * ((2 * Real.pi * (p : ℝ) / d : ℝ) : ℂ)))
      (vecZ m d p - vecY m d r p) := by
  have hsub := (centeredRange r).hasSum_iff_compl.mp
    (hasSum_fourierSeries_of_contDiff hk hm hper (2 * Real.pi * (p : ℝ) / d))
  rw [← vecZ_apply m d p, ← fourierProj_apply, ← vecY_apply m d r p] at hsub
  refine ((@Subtype.val_injective ℤ (fun n ↦ n ∉ centeredRange r)).hasSum_iff
    (f := fun n : ℤ ↦ tailCoeff m r n *
      Complex.exp (Complex.I * n * ((2 * Real.pi * (p : ℝ) / d : ℝ) : ℂ))) fun n hn ↦ ?_).mp
    (hsub.congr_fun fun n ↦ by
      dsimp only [Function.comp_apply, tailCoeff]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h n.2])
  have hmem : n ∈ centeredRange r := by_contra fun hnot ↦ hn ⟨⟨n, hnot⟩, rfl⟩
  simp [tailCoeff, hmem]

private lemma dftVec_vecZ_sub_vecY_eq_tsum {k : ℕ} (hk : 2 ≤ k) {m : ℝ → ℂ}
    (hm : ContDiff ℝ k m) (hper : Function.Periodic m (2 * Real.pi))
    {d : ℕ} (hd : Odd d) (r : ℕ) (a : ℤ) :
    dftVec d (fun p ↦ vecZ m d p - vecY m d r p) a =
      ∑' j : ℤ, tailCoeff m r (a + j * (d : ℤ)) ∧
    Summable (fun j : ℤ ↦ ‖tailCoeff m r (a + j * (d : ℤ))‖) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  let φ : ℤ → ℤ := fun j ↦ a + j * (d : ℤ)
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd.pos.ne') (add_left_cancel h)
  have hsum_d : HasSum (fun n : ℤ ↦ if (d : ℤ) ∣ (n - a) then tailCoeff m r n else 0)
      (dftVec d (fun p ↦ vecZ m d p - vecY m d r p) a) := by
    have hp : ∀ p ∈ centeredRange d, HasSum (fun n : ℤ ↦ tailCoeff m r n *
          Complex.exp (2 * Real.pi * Complex.I * ((n - a : ℤ) : ℂ) * p / d))
        ((vecZ m d p - vecY m d r p) * Complex.exp (-2 * Real.pi * Complex.I * a * p / d)) :=
      fun p _ ↦ ((hasSum_vecZ_sub_vecY hk hm hper d r p).mul_right _).congr_fun fun n ↦ by
        rw [mul_assoc (tailCoeff m r n), ← Complex.exp_add]; congr 2; push_cast; ring
    have hsum_fin := (hasSum_sum hp).mul_left (d : ℂ)⁻¹; rw [← dftVec_apply] at hsum_fin
    refine hsum_fin.congr_fun fun n ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm, sum_centeredRange_cexp_eq_ite hd (n - a)]
    split_ifs <;> [rw [inv_mul_cancel₀ hd_ne, mul_one]; simp]
  have houtside : ∀ n ∉ Set.range φ,
      (if (d : ℤ) ∣ (n - a) then tailCoeff m r n else 0) = 0 := fun n hn ↦
    ite_eq_right_iff.mpr fun ⟨j, hj⟩ ↦ False.elim <| hn ⟨j, by dsimp [φ]; linarith⟩
  have hhas_j : HasSum (fun j : ℤ ↦ tailCoeff m r (a + j * (d : ℤ)))
      (dftVec d (fun p ↦ vecZ m d p - vecY m d r p) a) :=
    ((hφ_inj.hasSum_iff houtside).mpr hsum_d).congr_fun fun j ↦ by simp [φ]
  refine ⟨hhas_j.tsum_eq.symm, ?_⟩
  exact ((summable_norm_fourierCoeffPi_of_contDiff hk hm hper).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ by dsimp [tailCoeff]; split_ifs <;> simp)).comp_injective
    hφ_inj

private noncomputable def sharpWeight (k : ℕ) (j : ℤ) : ℝ :=
  if j = 0 then 1 else (|(j : ℝ)| ^ k)⁻¹

private lemma sharpWeight_nonneg (k : ℕ) (j : ℤ) : 0 ≤ sharpWeight k j := by
  dsimp [sharpWeight]; split_ifs <;> positivity

private lemma summable_sharpWeight_sq {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun j : ℤ ↦ sharpWeight k j ^ 2) := by
  refine summable_int_of_abs_pow_le 1 (k := 2 * k) (by omega) (fun _ ↦ sq_nonneg _) fun j hj ↦ ?_
  simp only [sharpWeight, hj, ↓reduceIte, inv_pow, ← pow_mul, mul_comm k 2, one_mul, le_rfl]

private lemma tsum_sharpWeight_sq_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < ∑' j : ℤ, sharpWeight k j ^ 2 := by
  have h1 : (1 : ℝ) = sharpWeight k 0 ^ 2 := by simp [sharpWeight]
  linarith [(summable_sharpWeight_sq hk).le_tsum 0 (fun j _ ↦ sq_nonneg (sharpWeight k j))]

private lemma norm_tailCoeff_alias_le {k d r : ℕ} (hd : Odd d) (hr : Odd r) (hr2 : 2 ≤ r)
    (hrd : r ≤ d) (m : ℝ → ℂ) {a : ℤ} (ha : a ∈ centeredRange d) (j : ℤ) :
    ‖tailCoeff m r (a + j * (d : ℤ))‖ ≤
      (2 : ℝ) ^ k * ((r : ℝ)⁻¹) ^ k * sharpWeight k j *
        (|((a + j * (d : ℤ) : ℤ) : ℝ)| ^ k * ‖fourierCoeffPi m (a + j * (d : ℤ))‖) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases h0 : j = 0 ∧ a ∈ centeredRange r
  · rw [show tailCoeff m r (a + j * (d : ℤ)) = 0 by
      simp only [h0.1, zero_mul, add_zero, tailCoeff, h0.2, ↓reduceIte], norm_zero]
    have := sharpWeight_nonneg k j; positivity
  · have htail_le : ‖tailCoeff m r (a + j * (d : ℤ))‖ ≤ ‖fourierCoeffPi m (a + j * (d : ℤ))‖ := by
      dsimp [tailCoeff]; split_ifs <;> simp
    let jw : ℤ := if j = 0 then 1 else |j|
    have hjw_eq : (|(jw : ℝ)| ^ k)⁻¹ = sharpWeight k j := by
      by_cases hj : j = 0 <;> simp [jw, sharpWeight, hj, abs_abs]
    have hjw_pos : (0 : ℝ) < |(jw : ℝ)| := by by_cases hj : j = 0 <;> simp [jw, hj, abs_pos]
    have hkey : jw * (r : ℤ) ≤ 2 * |a + j * (d : ℤ)| := by
      by_cases hj : j = 0
      · have har : a ∉ centeredRange r := fun h ↦ h0 ⟨hj, h⟩
        have hnot := (mem_centeredRange_iff_abs_of_odd hr).not.mp har
        have h1 : |2 * a| = 2 * |a| := by rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
        simp only [jw, hj, ↓reduceIte, one_mul, zero_mul, add_zero]; omega
      · have h2a : 2 * |a| ≤ (d : ℤ) - 1 := by
          have ha' := (mem_centeredRange_iff_abs_of_odd hd).mp ha
          rwa [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at ha'
        have hj1 : 1 ≤ |j| := Int.one_le_abs hj
        have htri : |j| * (d : ℤ) - |a| ≤ |a + j * (d : ℤ)| := by
          have h := abs_sub_abs_le_abs_sub (j * (d : ℤ)) (-a)
          rwa [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d),
            add_comm (j * (d : ℤ)) a] at h
        have hjd := mul_le_mul_of_nonneg_left (by exact_mod_cast hrd : (r : ℤ) ≤ d) (abs_nonneg j)
        have hstep : |j| * (d : ℤ) ≤ (2 * |j| - 1) * (d : ℤ) := by nlinarith [Int.natCast_nonneg d]
        simp only [jw, hj, ↓reduceIte]; linarith
    have hkey_r : |(jw : ℝ)| * (r : ℝ) ≤ 2 * |((a + j * (d : ℤ) : ℤ) : ℝ)| := by
      have hjw_nn : 0 ≤ jw := by by_cases hj : j = 0 <;> simp [jw, hj]
      exact_mod_cast (by rwa [abs_of_nonneg hjw_nn] : |jw| * (r : ℤ) ≤ _)
    have hone_le : 1 ≤ 2 * (r : ℝ)⁻¹ * (|(jw : ℝ)|)⁻¹ * |((a + j * (d : ℤ) : ℤ) : ℝ)| := by
      calc (1 : ℝ) = (|(jw : ℝ)| * r) * ((r : ℝ)⁻¹ * (|(jw : ℝ)|)⁻¹) := by
            field_simp [hjw_pos.ne', hr_pos.ne']
        _ ≤ (2 * |((a + j * (d : ℤ) : ℤ) : ℝ)|) * ((r : ℝ)⁻¹ * (|(jw : ℝ)|)⁻¹) := by gcongr
        _ = _ := by ring
    have hpow_le : 1 ≤ (2 : ℝ) ^ k * ((r : ℝ)⁻¹) ^ k * sharpWeight k j *
        |((a + j * (d : ℤ) : ℤ) : ℝ)| ^ k := by
      rw [← hjw_eq]; simpa [mul_pow, inv_pow] using pow_le_pow_left₀ zero_le_one hone_le k
    calc ‖tailCoeff m r (a + j * (d : ℤ))‖ ≤ 1 * ‖fourierCoeffPi m (a + j * (d : ℤ))‖ := by
          simpa using htail_le
      _ ≤ ((2 : ℝ) ^ k * ((r : ℝ)⁻¹) ^ k * sharpWeight k j *
            |((a + j * (d : ℤ) : ℤ) : ℝ)| ^ k) * ‖fourierCoeffPi m (a + j * (d : ℤ))‖ := by gcongr
      _ = _ := by ring

private lemma sq_tsum_mul_le_tsum_sq_mul_tsum_sq {u v : ℤ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hv : ∀ j, 0 ≤ v j) (hu2 : Summable fun j ↦ u j ^ 2) (hv2 : Summable fun j ↦ v j ^ 2) :
    Summable (fun j ↦ u j * v j) ∧
      (∑' j, u j * v j) ^ 2 ≤ (∑' j, u j ^ 2) * (∑' j, v j ^ 2) := by
  have hsumm : Summable (fun j ↦ u j * v j) := ((hu2.add hv2).div_const 2).of_nonneg_of_le
    (fun j ↦ mul_nonneg (hu j) (hv j)) fun j ↦ by nlinarith [sq_nonneg (u j - v j)]
  have hU_nn : 0 ≤ ∑' j, u j ^ 2 := tsum_nonneg fun j ↦ sq_nonneg (u j)
  have htsum := Real.tsum_le_of_sum_le (fun j ↦ mul_nonneg (hu j) (hv j)) fun F ↦
    Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq F u v).trans (mul_le_mul
      (hu2.sum_le_tsum F fun _ _ ↦ sq_nonneg _) (hv2.sum_le_tsum F fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hU_nn))
  refine ⟨hsumm, (pow_le_pow_left₀ (tsum_nonneg fun j ↦ mul_nonneg (hu j) (hv j)) htsum 2).trans_eq
    (Real.sq_sqrt (mul_nonneg hU_nn (tsum_nonneg fun j ↦ sq_nonneg (v j))))⟩

private def centeredProdIntEquiv {d : ℕ} (hd : Odd d) : centeredRange d × ℤ ≃ ℤ where
  toFun p := p.1.1 + p.2 * (d : ℤ)
  invFun n := (⟨modCentered d n, modCentered_mem hd.pos n⟩, (n - modCentered d n) / (d : ℤ))
  left_inv p := by
    have hmc : modCentered d (p.1.1 + p.2 * (d : ℤ)) = p.1.1 :=
      (modCentered_eq_iff_modeq hd p.1.2 _).mpr (Int.modEq_iff_dvd.mpr ⟨-p.2, by ring⟩)
    ext
    · exact hmc
    · dsimp only
      rw [hmc, add_sub_cancel_left, Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr hd.pos.ne')]
  right_inv n := by
    dsimp only
    rw [Int.ediv_mul_cancel (Int.modEq_iff_dvd.mp (modCentered_modeq d n)), add_sub_cancel]

private lemma sum_norm_sq_dftVec_vecZ_sub_vecY_le {k : ℕ} (hk : 2 ≤ k) {m : ℝ → ℂ}
    (hm : ContDiff ℝ k m) (hper : Function.Periodic m (2 * Real.pi)) {d r : ℕ} (hd : Odd d)
    (hr : Odd r) (hr2 : 2 ≤ r) (hrd : r ≤ d) :
    ∑ a ∈ centeredRange d, ‖dftVec d (fun p ↦ vecZ m d p - vecY m d r p) a‖ ^ 2 ≤
      2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) *
        ((2 * Real.pi)⁻¹ * intervalL2Sq (iteratedDeriv k m)) * ((r : ℝ)⁻¹) ^ (2 * k) := by
  have hhas_sob := hasSum_pow_two_mul_norm_sq_fourierCoeffPi hm hper
  let G : ℤ → ℝ := fun n ↦ (n : ℝ) ^ (2 * k) * ‖fourierCoeffPi m n‖ ^ 2
  have hG_eq : ∀ n : ℤ, (|(n : ℝ)| ^ k * ‖fourierCoeffPi m n‖) ^ 2 = G n := fun n ↦ by
    dsimp only [G]; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
  have hrow : ∀ a ∈ centeredRange d, ‖dftVec d (fun p ↦ vecZ m d p - vecY m d r p) a‖ ^ 2 ≤
      (2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) * ((r : ℝ)⁻¹) ^ (2 * k)) *
        ∑' j : ℤ, G (a + j * (d : ℤ)) := fun a ha ↦ by
    obtain ⟨hdft_eq, hsumm_j⟩ := dftVec_vecZ_sub_vecY_eq_tsum hk hm hper hd r a
    let φ : ℤ → ℤ := fun j ↦ a + j * (d : ℤ)
    have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦
      mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd.pos.ne') (add_left_cancel h)
    let v : ℤ → ℝ := fun j ↦ |((φ j : ℤ) : ℝ)| ^ k * ‖fourierCoeffPi m (φ j)‖
    obtain ⟨huv_sum, hcs⟩ := sq_tsum_mul_le_tsum_sq_mul_tsum_sq (sharpWeight_nonneg k)
      (fun j ↦ mul_nonneg (pow_nonneg (abs_nonneg _) k) (norm_nonneg _))
      (summable_sharpWeight_sq hk)
      ((hhas_sob.summable.comp_injective hφ_inj).congr fun j ↦ (hG_eq (φ j)).symm)
    have hnorm_le : ‖dftVec d (fun p ↦ vecZ m d p - vecY m d r p) a‖ ≤
        (2 : ℝ) ^ k * ((r : ℝ)⁻¹) ^ k * ∑' j : ℤ, sharpWeight k j * v j := by
      rw [hdft_eq]; refine (norm_tsum_le_tsum_norm hsumm_j).trans ?_; rw [← tsum_mul_left]
      refine hsumm_j.tsum_le_tsum (fun j ↦ ?_) (huv_sum.mul_left _)
      simpa only [mul_assoc] using norm_tailCoeff_alias_le hd hr hr2 hrd m ha j
    calc _ ≤ ((2 : ℝ) ^ k * ((r : ℝ)⁻¹) ^ k * ∑' j : ℤ, sharpWeight k j * v j) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (2 : ℝ) ^ (2 * k) * ((r : ℝ)⁻¹) ^ (2 * k) * (∑' j : ℤ, sharpWeight k j * v j) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
      _ ≤ (2 : ℝ) ^ (2 * k) * ((r : ℝ)⁻¹) ^ (2 * k) *
            ((∑' j : ℤ, sharpWeight k j ^ 2) * ∑' j : ℤ, v j ^ 2) := by gcongr
      _ = (2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) * ((r : ℝ)⁻¹) ^ (2 * k)) *
            ∑' j : ℤ, G (a + j * (d : ℤ)) := by rw [tsum_congr fun j ↦ hG_eq (φ j)]; ring
  let e := centeredProdIntEquiv hd
  have hsum_prod : Summable (fun p : centeredRange d × ℤ ↦ G (e p)) :=
    (Equiv.summable_iff e).mpr hhas_sob.summable
  have ht : ∑' p : centeredRange d × ℤ, G (e p) =
      ∑ a ∈ centeredRange d, ∑' j : ℤ, G (a + j * (d : ℤ)) := by
    rw [hsum_prod.tsum_prod' fun a ↦ hhas_sob.summable.comp_injective fun j₁ j₂ h ↦
      mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd.pos.ne') (add_left_cancel h), tsum_fintype]
    exact Finset.sum_coe_sort (centeredRange d) (fun a ↦ ∑' j : ℤ, G (a + j * (d : ℤ)))
  calc _ ≤ (2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) * ((r : ℝ)⁻¹) ^ (2 * k)) *
          ∑ a ∈ centeredRange d, ∑' j : ℤ, G (a + j * (d : ℤ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hrow
    _ = 2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) *
          ((2 * Real.pi)⁻¹ * intervalL2Sq (iteratedDeriv k m)) * ((r : ℝ)⁻¹) ^ (2 * k) := by
        rw [← ht, Equiv.tsum_eq e G, hhas_sob.tsum_eq]; ring

private lemma norm_dftVec_mul_circShift_le {d : ℕ} (hd : Odd d) {u v : ℤ → ℂ} {C_u C_v : ℝ}
    (hCu : 0 ≤ C_u) (hu : ∀ p, ‖u p‖ ≤ C_u) (hv : ∀ q, ‖v q‖ ≤ C_v) (s ω : ℤ) :
    ‖dftVec d (fun p ↦ u p * circShift d s v p) ω‖ ≤ C_u * C_v := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  rw [dftVec_apply, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ p ∈ centeredRange d, ‖u p * circShift d s v p *
      Complex.exp (-2 * Real.pi * Complex.I * ω * p / d)‖ ≤ C_u * C_v := fun p _ ↦ by
    rw [norm_mul, norm_mul, show (-2 * Real.pi * Complex.I * ω * p / d : ℂ) =
        ((-2 * Real.pi * (ω : ℝ) * (p : ℝ) / d : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, circShift_apply]
    exact mul_le_mul (hu p) (hv _) (norm_nonneg _) hCu
  have hs_le : ‖∑ p ∈ centeredRange d, u p * circShift d s v p *
      Complex.exp (-2 * Real.pi * Complex.I * ω * p / d)‖ ≤ (d : ℝ) * (C_u * C_v) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum hterm).trans_eq
      (by simp [card_centeredRange_of_odd hd])
  calc (d : ℝ)⁻¹ * _ ≤ (d : ℝ)⁻¹ * ((d : ℝ) * (C_u * C_v)) := by gcongr
    _ = C_u * C_v := by field_simp [hd_pos.ne']

private lemma partB_row_sum_sq_le {k : ℕ} (hk : 2 ≤ k) {f m : ℝ → ℂ} {C_f C_m : ℝ}
    (hCf : 0 < C_f) (hm : ContDiff ℝ k m) (hper : Function.Periodic m (2 * Real.pi))
    (hPf_bound : ∀ (A : Finset ℤ) (x : ℝ), ‖fourierProj A f x‖ ≤ C_f)
    (hPm_bound : ∀ (A : Finset ℤ) (y : ℝ), ‖fourierProj A m y‖ ≤ C_m)
    (hm_bound : ∀ y : ℝ, ‖m y‖ ≤ 2 * C_m)
    {d r s K L : ℕ} (hd : Odd d) (hr : Odd r) (hr2 : 2 ≤ r) (hrd : r ≤ d) (hK : K ∣ d)
    (hL : L ∣ d) (ℓ' : centeredRange L) :
    let I_mk : ℝ := (2 * Real.pi)⁻¹ * intervalL2Sq (iteratedDeriv k m) + 1
    ∑ k' : centeredRange K, ‖subsampleMatrix hK hL
        (measTPrime (vecX f d s) (vecY m d r) d - measTPrime (vecX f d s) (vecZ m d) d)
        k' ℓ'‖ ^ 2 ≤
      (12 * Real.pi ^ 2 * C_f ^ 2 * C_m) ^ 2 *
        (2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) * I_mk) * ((r : ℝ)⁻¹) ^ (2 * k) := by
  intro I_mk
  let ℓ : centeredRange d := ⟨ℓ'.1 * ((d / L : ℕ) : ℤ), mul_div_mem_centeredRange hL ℓ'.2⟩
  let v : ℤ → ℂ := fun q ↦ vecZ m d q - vecY m d r q
  let g : ℤ → ℂ := fun p ↦ vecX f d s p * circShift d (-ℓ.1) v p
  have hentry : ∀ k' : centeredRange K, ‖subsampleMatrix hK hL
        (measTPrime (vecX f d s) (vecY m d r) d - measTPrime (vecX f d s) (vecZ m d) d)
        k' ℓ'‖ ^ 2 ≤
      (12 * Real.pi ^ 2 * C_f * C_m) ^ 2 * ‖dftVec d g (k'.1 * ((d / K : ℕ) : ℤ))‖ ^ 2 := by
    intro k'
    let ω : centeredRange d := ⟨k'.1 * ((d / K : ℕ) : ℤ), mul_div_mem_centeredRange hK k'.2⟩
    let U := dftVec d (fun p ↦ vecX f d s p * circShift d (-ℓ.1) (vecY m d r) p) ω.1
    let U' := dftVec d (fun p ↦ vecX f d s p * circShift d (-ℓ.1) (vecZ m d) p) ω.1
    have hU_le : ‖U‖ ≤ C_f * C_m := norm_dftVec_mul_circShift_le hd hCf.le
      (fun p ↦ by rw [vecX_apply]; exact hPf_bound _ _)
      (fun q ↦ by rw [vecY_apply]; exact hPm_bound _ _) (-ℓ.1) ω.1
    have hU'_le : ‖U'‖ ≤ C_f * (2 * C_m) := norm_dftVec_mul_circShift_le hd hCf.le
      (fun p ↦ by rw [vecX_apply]; exact hPf_bound _ _)
      (fun q ↦ by rw [vecZ_apply]; exact hm_bound _) (-ℓ.1) ω.1
    have hdiff_eq : U' - U = dftVec d g ω.1 := by
      dsimp only [U', U, g, v]
      rw [dftVec_apply, dftVec_apply, dftVec_apply, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp only [circShift_apply]; ring
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (b := 12 * Real.pi ^ 2 * C_f * C_m * ‖dftVec d g ω.1‖) ?_ 2).trans_eq (by ring)
    rw [subsampleMatrix_apply, Matrix.sub_apply, measTPrime_apply, measTPrime_apply,
      norm_ofReal_sq_sub]
    change |4 * Real.pi ^ 2 * ‖U‖ ^ 2 - 4 * Real.pi ^ 2 * ‖U'‖ ^ 2| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2),
      abs_sub_comm (‖U‖ ^ 2) (‖U'‖ ^ 2)]
    exact (mul_le_mul_of_nonneg_left
      (abs_norm_sq_sub_le U' U (M := 3 * C_f * C_m) (by linarith))
      (by positivity)).trans_eq (by rw [hdiff_eq]; ring)
  have hsum_inj : ∑ k' : centeredRange K, ‖dftVec d g (k'.1 * ((d / K : ℕ) : ℤ))‖ ^ 2 ≤
      ∑ ω ∈ centeredRange d, ‖dftVec d g ω‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun ω ↦ ‖dftVec d g ω‖ ^ 2)
      (fun a _ b _ h ↦ mul_div_inj_centeredRange hd hK h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun k' _ ↦ mul_div_mem_centeredRange hK k'.2)
      (fun _ _ _ ↦ sq_nonneg _)
  have hplanch : ∑ ω ∈ centeredRange d, ‖dftVec d g ω‖ ^ 2 ≤
      C_f ^ 2 * ∑ a ∈ centeredRange d, ‖dftVec d v a‖ ^ 2 := by
    rw [sum_norm_sq_dftVec hd g, sum_norm_sq_dftVec hd v, ← sum_norm_sq_circShift hd (-ℓ.1) v,
      mul_left_comm (C_f ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
    dsimp only [g]; rw [norm_mul, mul_pow, vecX_apply]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hPf_bound _ _) 2) (sq_nonneg _)
  have htail' : ∑ a ∈ centeredRange d, ‖dftVec d v a‖ ^ 2 ≤
      2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) * I_mk * ((r : ℝ)⁻¹) ^ (2 * k) := by
    have hW_nn : 0 ≤ ∑' j : ℤ, sharpWeight k j ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    have hI_le : (2 * Real.pi)⁻¹ * intervalL2Sq (iteratedDeriv k m) ≤ I_mk := by
      dsimp only [I_mk]; linarith
    exact (sum_norm_sq_dftVec_vecZ_sub_vecY_le hk hm hper hd hr hr2 hrd).trans (by gcongr)
  calc _ ≤ (12 * Real.pi ^ 2 * C_f * C_m) ^ 2 *
          ∑ k' : centeredRange K, ‖dftVec d g (k'.1 * ((d / K : ℕ) : ℤ))‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k' _ ↦ hentry k'
    _ ≤ (12 * Real.pi ^ 2 * C_f * C_m) ^ 2 * (C_f ^ 2 *
          (2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) * I_mk * ((r : ℝ)⁻¹) ^ (2 * k))) := by
        gcongr
        exact hsum_inj.trans (hplanch.trans (mul_le_mul_of_nonneg_left htail' (sq_nonneg _)))
    _ = (12 * Real.pi ^ 2 * C_f ^ 2 * C_m) ^ 2 *
          (2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) * I_mk) * ((r : ℝ)⁻¹) ^ (2 * k) := by
        ring

private lemma partB_frobNorm_le {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ} {b : ℝ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hm : ContDiff ℝ k m_tilde) (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ {d r s K L : ℕ}, Odd d → Odd r → 2 ≤ r → r ≤ d →
      ∀ (hK : K ∣ d) (hL : L ∣ d),
      (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ *
        frobNorm (subsampleMatrix hK hL
          (measTPrime (vecX f d s) (vecY (periodizeMask m_tilde) d r) d -
            measTPrime (vecX f d s) (vecZ (periodizeMask m_tilde) d) d)) ≤
        C_B * ((r : ℝ)⁻¹) ^ k := by
  let m : ℝ → ℂ := periodizeMask m_tilde
  obtain ⟨C_f, hCf_pos, hPf_bound, _⟩ := compact_uniform_bound_on_Icc hk hf hf_supp
  obtain ⟨hm_cd, C_m, _, hPm_bound, hm_bound⟩ := periodizeMask_uniform_bound_sharp hk hm hm_supp
  let I_mk : ℝ := (2 * Real.pi)⁻¹ * intervalL2Sq (iteratedDeriv k m) + 1
  let B_B : ℝ := (12 * Real.pi ^ 2 * C_f ^ 2 * C_m) ^ 2 *
    (2 ^ (2 * k) * (∑' j : ℤ, sharpWeight k j ^ 2) * I_mk)
  have hBB_pos : 0 < B_B := by
    have := intervalL2Sq_nonneg (iteratedDeriv k m); have := tsum_sharpWeight_sq_pos hk
    dsimp [B_B, I_mk]; positivity
  refine ⟨Real.sqrt B_B, Real.sqrt_pos.mpr hBB_pos, fun {d r s K L} hd hr hr2 hrd hK hL ↦ ?_⟩
  have hrow := partB_row_sum_sq_le hk hCf_pos hm_cd (periodizeMask_periodic m_tilde)
    hPf_bound hPm_bound hm_bound hd hr hr2 hrd hK hL (s := s)
  calc (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL
          (measTPrime (vecX f d s) (vecY m d r) d - measTPrime (vecX f d s) (vecZ m d) d))
      ≤ Real.sqrt (B_B * ((r : ℝ)⁻¹) ^ (2 * k)) :=
        avg_frobNorm_le_of_row_sum_sq hd hK hL _ (by positivity) hrow
    _ = Real.sqrt B_B * ((r : ℝ)⁻¹) ^ k := by
        rw [show ((r : ℝ)⁻¹) ^ (2 * k) = (((r : ℝ)⁻¹) ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k],
          Real.sqrt_mul hBB_pos.le, Real.sqrt_sq (by positivity)]

end PartB

/-! ### 4. Main Sharp Frobenius Error Bound -/

/-- Sharp Frobenius bound on the Wigner-transformed error `Y - T'` under a compactly supported
`C^k` (`k ≥ 2`) mask, improving the `(k - 1)` exponent of
`frobNorm_wignerTransform_sub_le_of_compact` to `k`. -/
theorem frobNorm_wignerTransform_sub_le_of_compact_sharp {k : ℕ} (hk : 2 ≤ k)
    {f m_tilde : ℝ → ℂ} {a b : ℝ} (hf : ContDiff ℝ k f)
    (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hf_a : Function.support f ⊆ Set.Ioo (-a) a) (hm : ContDiff ℝ k m_tilde)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (hb : b ≤ Real.pi)
    (hab : a + b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s K L : ℕ},
      Odd d → Odd r → Odd s → r + s < d → 2 ≤ s → 2 ≤ r →
      ∀ (hK : K ∣ d) (hL : L ∣ d) {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f m_tilde d + η →
      frobNorm (wignerTransform K L (subsampleMatrix hK hL
        (Y - measTPrime (vecX f d s) (vecZ m_tilde d) d))) ≤
        C_fm * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) +
          (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL η) := by
  obtain ⟨C_A, hCA_pos, hA⟩ := partA_frobNorm_le hk hf hf_supp hm hm_supp
  obtain ⟨C_B, hCB_pos, hB⟩ := partB_frobNorm_le hk hf hf_supp hm hm_supp
  refine ⟨C_A + C_B, by positivity, fun {d r s K L} hd hr hs hrs hs2 hr2 hK hL {Y η} hY ↦ ?_⟩
  let m : ℝ → ℂ := periodizeMask m_tilde
  have hK_odd := odd_of_dvd hd hK; have hL_odd := odd_of_dvd hd hL
  let Z := measZ f m d; let T := measT f m d s r; let T' := measTPrime (vecX f d s) (vecZ m d) d
  have hZ_eq : measZ f m_tilde d = Z := measZ_eq_periodizeMask hf_a hm_supp hab hd
  have hT_eq : T = measTPrime (vecX f d s) (vecY m d r) d := measT_eq_measTPrime hd hr hs hrs f m
  have hT'_eq : T' = measTPrime (vecX f d s) (vecZ m_tilde d) d :=
    measTPrime_vecZ_periodizeMask_eq hb hm_supp hd (vecX f d s)
  have hsplit : Y - measTPrime (vecX f d s) (vecZ m_tilde d) d = (Z - T) + (T - T') + η := by
    rw [hY, hZ_eq, ← hT'_eq]; abel
  have hA_bound := hA hd hs2 hr2 hK hL
  have hB_bound := hB hd hr hr2 (by omega : r ≤ d) hK hL (s := s); rw [← hT_eq] at hB_bound
  have hB_bound' : C_B * ((r : ℝ)⁻¹) ^ k ≤ C_B * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) := by
    nlinarith [hCB_pos.le, show (0 : ℝ) ≤ ((s : ℝ)⁻¹) ^ k by positivity]
  calc frobNorm (wignerTransform K L (subsampleMatrix hK hL
          (Y - measTPrime (vecX f d s) (vecZ m_tilde d) d)))
      = frobNorm (wignerTransform K L (subsampleMatrix hK hL (Z - T)) +
          wignerTransform K L (subsampleMatrix hK hL (T - T')) +
          wignerTransform K L (subsampleMatrix hK hL η)) := by
        rw [hsplit, subsampleMatrix_add, subsampleMatrix_add,
          wignerTransform_add, wignerTransform_add]
    _ ≤ frobNorm (wignerTransform K L (subsampleMatrix hK hL (Z - T))) +
          frobNorm (wignerTransform K L (subsampleMatrix hK hL (T - T'))) +
          frobNorm (wignerTransform K L (subsampleMatrix hK hL η)) :=
        (frobNorm_add_le _ _).trans (add_le_add (frobNorm_add_le _ _) le_rfl)
    _ = (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL (Z - T)) +
          (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL (T - T')) +
          (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL η) := by
        simp only [frobNorm_wignerTransform_eq hK_odd hL_odd]
    _ ≤ (C_A + C_B) * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) +
          (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL η) := by linarith

end Papers.arxiv_2106_02517
