module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Weighted unary-binary
   trees, Hex-trees, marked ordered trees, and related structures", arXiv:2106.14782 (v2),
   https://arxiv.org/abs/2106.14782. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2106_14782.RegisterSingularExpansion

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Asymptotic Average Horton–Strahler Numbers for Unary-Binary Trees and Hex-Trees

Singularity analysis coefficient transfer, uniform Pochhammer domination across imaginary Mellin
poles, Theorem 1 (average Horton–Strahler register number of $a$-weighted unary-binary trees), its
binary ($a = 0$) and Hex-tree ($a = 1$) specializations, and disproof of the unsimplified
$-\sqrt{A}$ oscillatory prefactor in `main.tex:622, 628`, from Section 3 (*Asymptotic evaluation*,
lines 597–633) of Helmut Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered trees,
and related structures"* (`arXiv:2106.14782v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_14782.poleAlpha`,
  `Papers.arxiv_2106_14782.oscTaylorTerm`,
  `Papers.arxiv_2106_14782.ubTotalRegister_sub_model_isLittleO`,
  `Papers.arxiv_2106_14782.ubAverageRegister`,
  `Papers.arxiv_2106_14782.ubRegisterMainTerm`,
  `Papers.arxiv_2106_14782.ubAverageRegister_asymptotic`.
* `Papers.arxiv_2106_14782.binaryTotalRegister`,
  `Papers.arxiv_2106_14782.binaryAverageRegister`,
  `Papers.arxiv_2106_14782.binaryAverageRegister_asymptotic`.
* `Papers.arxiv_2106_14782.hexTotalRegister`,
  `Papers.arxiv_2106_14782.hexAverageRegister`,
  `Papers.arxiv_2106_14782.hexAverageRegister_asymptotic`.
* `Papers.arxiv_2106_14782.prodingerLine628Term`,
  `Papers.arxiv_2106_14782.prodingerLine628OscSum_eq`,
  `Papers.arxiv_2106_14782.not_tendsto_sub_prodingerLine628_zero`.

## Source correspondence

Anchored to Section 3 (*Asymptotic evaluation*, lines 597–633) of
`main.tex`:
* Term-by-term normalization (lines 605–623): `ubTotalRegister_sub_model_isLittleO`,
  `tendsto_oscCoeff_div_denom`.
* Repaired Theorem 1 (lines 625–632): `ubAverageRegister_asymptotic`,
  `binaryAverageRegister_asymptotic`, `hexAverageRegister_asymptotic`.

## Formalization Notes

* Section 3, lines 621–622 and Theorem 1, lines 628–629: When normalizing the oscillatory residue
  $\frac{2}{\log 2}\Gamma(\chi_k)\zeta(\chi_k) A^{(1-\chi_k)/2} [z^n](1 - z A)^{(1-\chi_k)/2}$ by
  $-\sqrt{A}[z^n]\sqrt{1 - z A} = +\sqrt{A} A^n (-s_n) \sim +\frac{\sqrt{A} A^n}{2\sqrt{\pi}
  n^{3/2}}$, line 622 introduces a spurious minus sign and multiplies by $\sqrt{A}$ instead of
  dividing by $\sqrt{A}$ ($A^{(1-\chi_k)/2} / \sqrt{A} = A^{-\chi_k/2}$), producing
  $-\frac{4\sqrt{\pi A}}{\log 2}$ in line 628 (`prodingerLine628Term`) and omitting the phase shift
  $-\log_4 A$ in $\psi(\log_4(n / A))$ on line 629. Since $1 + \sqrt{a + 4} > 0$ and $\psi$ is
  non-constant of period $1$, `not_tendsto_sub_prodingerLine628_zero` refutes convergence to $0$
  against `prodingerLine628Term`; `ubAverageRegister_asymptotic` proves the exact $o(1)$ formula.
-/

public section

namespace Papers.arxiv_2106_14782

open Asymptotics BinaryTree Combinatorics.Analytic Filter Finset PowerSeries Set
open scoped Topology Real Asymptotics

/-! ### Uniform Pochhammer domination across imaginary Mellin poles -/

/-- Shifted imaginary Mellin exponent $\alpha_k = (\chi_k - 1)/2$ governing the oscillatory
singular terms $(1 - (a + 4) z)^{-\alpha_k}$. -/
noncomputable def poleAlpha (k : {k : ℤ // k ≠ 0}) : ℂ :=
  (dyadicMellinPole k.1 - 1) / 2

/-- Definitional expansion of `poleAlpha`. -/
theorem poleAlpha_def (k : {k : ℤ // k ≠ 0}) :
    poleAlpha k = (dyadicMellinPole k.1 - 1) / 2 := by rfl

private lemma poleAlpha_re_im (k : {k : ℤ // k ≠ 0}) :
    (poleAlpha k).re = -1 / 2 ∧
      (poleAlpha k).im = Real.pi * (k.1 : ℝ) / Real.log 2 := by
  rw [poleAlpha_def, dyadicMellinPole_def]
  have hl2 : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hrew : (2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) / (Real.log 2 : ℂ) - 1) / 2 =
      ((-1 / 2 : ℝ) : ℂ) + ((Real.pi * (k.1 : ℝ) / Real.log 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [hl2]; ring
  rw [hrew]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  exact ⟨by ring, by ring⟩

private lemma poleAlpha_ne_neg_nat (k : {k : ℤ // k ≠ 0}) (m : ℕ) :
    poleAlpha k ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  rw [(poleAlpha_re_im k).1, Complex.neg_re, Complex.natCast_re] at hre
  have h2 : (2 * m : ℕ) = 1 := by exact_mod_cast (by linarith : 2 * (m : ℝ) = 1)
  omega

private lemma tendsto_norm_multichoose_poleAlpha_div (k : {k : ℤ // k ≠ 0}) :
    Tendsto (fun n : ℕ ↦ ‖Ring.multichoose (poleAlpha k) n‖ / (-sqrtOneSubCoeff n))
      atTop (𝓝 (2 * Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖)) := by
  have hΓ_ne : Complex.Gamma (poleAlpha k) ≠ 0 := Complex.Gamma_ne_zero (poleAlpha_ne_neg_nat k)
  have hΓ_pos : 0 < ‖Complex.Gamma (poleAlpha k)‖ := norm_pos_iff.mpr hΓ_ne
  have hev_ne : ∀ᶠ n : ℕ in atTop,
      (n : ℂ) ^ (poleAlpha k - 1) / Complex.Gamma (poleAlpha k) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc_ne : (n : ℂ) ^ (poleAlpha k - 1) ≠ 0 :=
      fun h0 ↦ hn_ne ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    exact div_ne_zero hc_ne hΓ_ne
  have hmc1 := ((isEquivalent_iff_tendsto_one hev_ne).mp
    (Complex.isEquivalent_multichoose (poleAlpha_ne_neg_nat k))).norm
  rw [norm_one] at hmc1
  have hs_ne : ∀ᶠ n : ℕ in atTop,
      1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n _; positivity
  have hs_lim := (isEquivalent_iff_tendsto_one hs_ne).mp neg_sqrtOneSubCoeff_isEquivalent
  have hinv_s := tendsto_const_nhds (x := (2 * Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖))
    |>.div hs_lim one_ne_zero
  rw [div_one] at hinv_s
  have hprod := hmc1.mul hinv_s
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hre : (poleAlpha k - 1).re = -3 / 2 := by
    rw [Complex.sub_re, (poleAlpha_re_im k).1, Complex.one_re]; ring
  have hcpow_norm : ‖(n : ℂ) ^ (poleAlpha k - 1)‖ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      hre, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le]
  have hs_pos : 0 < -sqrtOneSubCoeff n := neg_sqrtOneSubCoeff_pos hn
  have hn32_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp only [Pi.div_apply]
  rw [norm_div, norm_div, hcpow_norm]
  field_simp [hΓ_pos.ne', hs_pos.ne', hn32_ne, hpi_ne]

private lemma norm_multichoose_poleAlpha_div_le (k : {k : ℤ // k ≠ 0}) {n : ℕ} (hn : 1 ≤ n) :
    ‖Ring.multichoose (poleAlpha k) n‖ / (-sqrtOneSubCoeff n) ≤
      2 * Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖ := by
  let r : ℕ → ℝ := fun m ↦
    ‖Ring.multichoose (poleAlpha k) (m + 1)‖ / (-sqrtOneSubCoeff (m + 1))
  have hmono : Monotone r := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hmc_step : Ring.multichoose (poleAlpha k) (m + 2) =
        Ring.multichoose (poleAlpha k) (m + 1) *
          ((poleAlpha k + ((m + 1 : ℕ) : ℂ)) / ((m + 2 : ℕ) : ℂ)) := by
      rw [Ring.multichoose_eq_prod_range_div_factorial,
        Ring.multichoose_eq_prod_range_div_factorial,
        Finset.prod_range_succ, Nat.factorial_succ]
      push_cast; field_simp; ring
    have hs_rec := sqrtOneSubCoeff_recurrence (m + 1)
    have hs1_pos := neg_sqrtOneSubCoeff_pos (Nat.succ_pos m)
    have hs2_pos := neg_sqrtOneSubCoeff_pos (Nat.succ_pos (m + 1))
    have hs_step : -sqrtOneSubCoeff (m + 2) =
        (-sqrtOneSubCoeff (m + 1)) * (((m : ℝ) + 1 - 1 / 2) / ((m : ℝ) + 2)) := by
      field_simp [hm1_pos.ne']
      push_cast at hs_rec; linarith
    have hre_le : (m : ℝ) + 1 - 1 / 2 ≤ ‖poleAlpha k + ((m + 1 : ℕ) : ℂ)‖ := by
      have h1 := Complex.re_le_norm (poleAlpha k + ((m + 1 : ℕ) : ℂ))
      rw [Complex.add_re, (poleAlpha_re_im k).1, Complex.natCast_re, Nat.cast_add,
        Nat.cast_one] at h1
      linarith
    have h2_pos : (0 : ℝ) < (m : ℝ) + 1 - 1 / 2 := by linarith
    have hnorm_m2 : ‖((m + 2 : ℕ) : ℂ)‖ = (m : ℝ) + 2 := by
      rw [Complex.norm_natCast]; push_cast; ring
    dsimp [r]
    rw [hmc_step, norm_mul, norm_div, hnorm_m2, hs_step]
    have hrat_eq : ‖Ring.multichoose (poleAlpha k) (m + 1)‖ *
          (‖poleAlpha k + ((m + 1 : ℕ) : ℂ)‖ / ((m : ℝ) + 2)) /
          ((-sqrtOneSubCoeff (m + 1)) * (((m : ℝ) + 1 - 1 / 2) / ((m : ℝ) + 2))) =
        (‖Ring.multichoose (poleAlpha k) (m + 1)‖ / (-sqrtOneSubCoeff (m + 1))) *
          (‖poleAlpha k + ((m + 1 : ℕ) : ℂ)‖ / ((m : ℝ) + 1 - 1 / 2)) := by
      field_simp [hm1_pos.ne', hs1_pos.ne', h2_pos.ne']
    rw [hrat_eq]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div h2_pos).mpr hre_le)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlim_shift : Tendsto (fun M : ℕ ↦ r (M + m)) atTop
      (𝓝 (2 * Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖)) := by
    have h1 : Tendsto r atTop
        (𝓝 (2 * Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖)) :=
      (tendsto_norm_multichoose_poleAlpha_div k).comp (tendsto_add_atTop_nat 1)
    exact h1.comp (tendsto_add_atTop_nat m)
  exact ge_of_tendsto hlim_shift (Eventually.of_forall fun M ↦ hmono (Nat.le_add_left m M))

/-! ### Power series expansion of `analyticOscSum` near `0` -/

private lemma hasFPowerSeriesOnBall_of_hasSum_ball'
    {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ y : ℂ, ‖y‖ < R → HasSum (fun n : ℕ ↦ c n * y ^ n) (f y)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
    ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < R := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'
    have hs := hsum (r' : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg r'.2] using hr'_lt)
    have hbd : Tendsto (fun n : ℕ ↦ ‖c n * (r' : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ ‖c n * (r' : ℂ) ^ n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖c n * (r' : ℂ) ^ n‖ ≤ C := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖c k * (r' : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right (1 : ℝ) _)
      · have hdist := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        exact hdist.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.2] using hle
  · have hy_lt : ‖y‖ < R := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hR] at hy
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hsum y hy_lt

/-- Individual `[z^n]` Taylor coefficient of the `k`-th Mellin oscillatory term in
`analyticOscSum a` (`main.tex:595, 621`). -/
noncomputable def oscTaylorTerm (a : ℕ) (k : {k : ℤ // k ≠ 0}) (n : ℕ) : ℂ :=
  ((2 / Real.log 2 : ℝ) : ℂ) *
    (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
      ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
      Ring.multichoose (poleAlpha k) n * ((a : ℂ) + 4) ^ n)

/-- Definitional expansion of `oscTaylorTerm`. -/
theorem oscTaylorTerm_def (a : ℕ) (k : {k : ℤ // k ≠ 0}) (n : ℕ) :
    oscTaylorTerm a k n =
      ((2 / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
          ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
          Ring.multichoose (poleAlpha k) n * ((a : ℂ) + 4) ^ n) := by rfl

private lemma norm_cpow_half_one_sub_pole (a : ℕ) (k : {k : ℤ // k ≠ 0}) :
    ‖((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2)‖ = Real.sqrt ((a : ℝ) + 4) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hcast : ((a : ℂ) + 4) = (A : ℂ) := by dsimp [A]; push_cast; rfl
  have hre : ((1 - dyadicMellinPole k.1) / 2).re = 1 / 2 := by
    have h1 : (1 - dyadicMellinPole k.1) / 2 = -poleAlpha k := by rw [poleAlpha_def]; ring
    rw [h1, Complex.neg_re, (poleAlpha_re_im k).1]; ring
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hA_pos, hre, Real.sqrt_eq_rpow]

private lemma norm_oscTaylorTerm_le_uniform (a : ℕ) :
    ∃ K : {k : ℤ // k ≠ 0} → ℝ, Summable K ∧ (∀ k, 0 ≤ K k) ∧
      ∀ k n, ‖oscTaylorTerm a k n‖ ≤ K k * ((a : ℝ) + 4) ^ n := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨_, _, _, _, _, hsum_reg⟩ := summable_norm_registerPeriodicCoeff
  obtain ⟨_, _, _, _, hsec0⟩ := summable_norm_dyadicOscillatoryTerm_of_arg_le
    (le_refl (0 : ℝ)) (by positivity : (0 : ℝ) < Real.pi / 2)
  have h1_sec := (hsec0 (by simp : 0 < (1 : ℂ).re) (by simp : |(1 : ℂ).arg| ≤ 0)).2
  let K₀ : {k : ℤ // k ≠ 0} → ℝ := fun k ↦
    (2 * Real.sqrt A / Real.log 2) *
      ‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
        (1 : ℂ) ^ (-dyadicMellinPole k.1)‖
  let K₁ : {k : ℤ // k ≠ 0} → ℝ := fun k ↦
    (Real.sqrt A / 2) *
      ‖((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma (poleAlpha k))‖
  have hsum_K : Summable fun k ↦ K₀ k + K₁ k :=
    (h1_sec.mul_left _).add ((hsum_reg.congr fun _ ↦ rfl).mul_left _)
  refine ⟨fun k ↦ K₀ k + K₁ k, hsum_K, fun k ↦ add_nonneg (by positivity) (by positivity),
    fun k n ↦ ?_⟩
  have hA_pow : ‖((a : ℂ) + 4) ^ n‖ = A ^ n := by
    rw [show ((a : ℂ) + 4) = (A : ℂ) by dsimp [A]; push_cast; rfl,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA_pos]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [oscTaylorTerm_def]
    dsimp [K₀]
    rw [Ring.multichoose_eq_prod_range_div_factorial, Finset.prod_range_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, mul_one,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_cpow_half_one_sub_pole, pow_zero, mul_one, Complex.one_cpow, mul_one]
    have hK1_nn : 0 ≤ K₁ k := by dsimp [K₁]; positivity
    dsimp [A] at hK1_nn ⊢
    linarith [show 2 / Real.log 2 *
        (‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖ *
          Real.sqrt ((a : ℝ) + 4)) =
      2 * Real.sqrt ((a : ℝ) + 4) / Real.log 2 *
        ‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖ by ring]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hs_pos := neg_sqrtOneSubCoeff_pos hn1
    have hs_half : -sqrtOneSubCoeff n ≤ 1 / 2 := by
      have hb := (n_rpow_mul_neg_sqrtOneSubCoeff_bounds hn1).1
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      nlinarith
    have hmc_le := norm_multichoose_poleAlpha_div_le k hn1
    have hΓ_pos : 0 < ‖Complex.Gamma (poleAlpha k)‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero (poleAlpha_ne_neg_nat k))
    have hmc_abs : ‖Ring.multichoose (poleAlpha k) n‖ ≤
        Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖ := by
      rw [div_le_iff₀ hs_pos] at hmc_le
      calc ‖Ring.multichoose (poleAlpha k) n‖
        _ ≤ 2 * Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖ * (1 / 2) :=
            hmc_le.trans (mul_le_mul_of_nonneg_left hs_half (by positivity))
        _ = Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖ := by ring
    have hK1_eq : K₁ k = (Real.sqrt A / 2) *
        ((4 * Real.sqrt Real.pi / Real.log 2) *
          (‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖ /
            ‖Complex.Gamma (poleAlpha k)‖)) := by
      dsimp [K₁]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_div]
    have hmain : ‖oscTaylorTerm a k n‖ ≤ K₁ k * A ^ n := by
      rw [oscTaylorTerm_def, hK1_eq, norm_mul, norm_mul, norm_mul, norm_mul, hA_pow,
        norm_cpow_half_one_sub_pole, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      dsimp [A]
      have h1 : 2 / Real.log 2 *
          (‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖ *
            Real.sqrt ((a : ℝ) + 4) * ‖Ring.multichoose (poleAlpha k) n‖ * ((a : ℝ) + 4) ^ n) ≤
          2 / Real.log 2 *
            (‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖ *
              Real.sqrt ((a : ℝ) + 4) *
              (Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖) * ((a : ℝ) + 4) ^ n) := by
        gcongr
      refine h1.trans_eq ?_
      field_simp [hlog2_pos.ne', hΓ_pos.ne']; ring
    have hK0_nn : 0 ≤ K₀ k * A ^ n := mul_nonneg (by dsimp [K₀]; positivity) (by positivity)
    linarith [show (K₀ k + K₁ k) * A ^ n = K₀ k * A ^ n + K₁ k * A ^ n by ring]

private lemma hasFPowerSeriesOnBall_analyticOscSum (a : ℕ) :
    HasFPowerSeriesOnBall (analyticOscSum a)
      (.ofScalars ℂ fun n : ℕ ↦ ∑' k : {k : ℤ // k ≠ 0}, oscTaylorTerm a k n)
      0 (ENNReal.ofReal (ubRadius a / 2)) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hR_pos : 0 < ubRadius a / 2 := half_pos (ubRadius_pos a)
  obtain ⟨K, hsum_K, hK_nn, hbd⟩ := norm_oscTaylorTerm_le_uniform a
  refine hasFPowerSeriesOnBall_of_hasSum_ball' hR_pos fun z hz ↦ ?_
  have hzA_lt : A * ‖z‖ < 1 / 2 := by
    have h1 : ‖z‖ * 2 < ubRadius a := (lt_div_iff₀ zero_lt_two).mp hz
    rw [ubRadius_def, show (a : ℝ) + 4 = A from rfl, inv_eq_one_div, lt_div_iff₀ hA_pos] at h1
    linarith
  let F : {k : ℤ // k ≠ 0} × ℕ → ℂ := fun kn ↦ oscTaylorTerm a kn.1 kn.2 * z ^ kn.2
  have hgeom : Summable fun n : ℕ ↦ (A * ‖z‖) ^ n :=
    summable_geometric_of_lt_one (by positivity) (hzA_lt.trans (by norm_num))
  have hmaj : Summable fun kn : {k : ℤ // k ≠ 0} × ℕ ↦ K kn.1 * (A * ‖z‖) ^ kn.2 :=
    hsum_K.mul_of_nonneg hgeom hK_nn (fun _ ↦ pow_nonneg (by positivity) _)
  have hF_sum : Summable F := .of_norm_bounded hmaj fun ⟨k, n⟩ ↦ by
    dsimp [F]
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd k n) (pow_nonneg (norm_nonneg z) n)
  have hz_div_eb : z / (ubRadius a : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
      norm_div, ubRadius_def, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hA_pos), div_inv_eq_mul, mul_comm]
    exact hzA_lt.trans (by norm_num)
  have hrow : ∀ k : {k : ℤ // k ≠ 0},
      (∑' n : ℕ, F (k, n)) = ((2 / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
          ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
          (1 - z / (ubRadius a : ℂ)) ^ ((1 - dyadicMellinPole k.1) / 2)) := by
    intro k
    have hfps := (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose
      (poleAlpha k)).hasSum hz_div_eb
    rw [zero_add, one_div, ← Complex.cpow_neg,
      show -poleAlpha k = (1 - dyadicMellinPole k.1) / 2 by rw [poleAlpha_def]; ring] at hfps
    have hmul_sum := hfps.mul_left (((2 / Real.log 2 : ℝ) : ℂ) *
      (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
        ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2)))
    rw [← mul_assoc, ← hmul_sum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp [F]
    rw [oscTaylorTerm_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hz_pow : (z / (ubRadius a : ℂ)) ^ n = ((a : ℂ) + 4) ^ n * z ^ n := by
      rw [ubRadius_def, Complex.ofReal_inv, div_inv_eq_mul]
      push_cast; rw [mul_pow, mul_comm]
    rw [hz_pow]; ring
  have hprod_eq : (∑' kn : {k : ℤ // k ≠ 0} × ℕ, F kn) = analyticOscSum a z := by
    rw [hF_sum.tsum_prod, analyticOscSum_def, ← tsum_mul_left]
    exact tsum_congr hrow
  have hswap : Summable fun nk : ℕ × {k : ℤ // k ≠ 0} ↦ F (nk.2, nk.1) :=
    hF_sum.comp_injective (Equiv.prodComm _ _).injective
  have hcol_sum := hswap.prod.hasSum
  have heq_tot : (∑' nk : ℕ × {k : ℤ // k ≠ 0}, F (nk.2, nk.1)) = analyticOscSum a z := by
    rw [← hprod_eq]
    exact (Equiv.prodComm ℕ {k : ℤ // k ≠ 0}).tsum_eq F
  rw [← hswap.tsum_prod, heq_tot] at hcol_sum
  refine hcol_sum.congr_fun fun n ↦ ?_
  dsimp [F]; rw [tsum_mul_right]

private lemma iteratedDeriv_ubSingularModel_div_factorial (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (ubSingularModel a) 0 / (n.factorial : ℂ) =
      (((Real.sqrt ((a : ℝ) + 4) / (2 * Real.log 2)) * ((a : ℝ) + 4) ^ n * sqrtLogCoeff n +
        (ubLinearCoeff a * Real.sqrt ((a : ℝ) + 4)) *
          ((a : ℝ) + 4) ^ n * sqrtOneSubCoeff n : ℝ) : ℂ) +
        ∑' k : {k : ℤ // k ≠ 0}, oscTaylorTerm a k n := by
  have hn0 : n ≠ 0 := by omega
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  set cL : ℂ := ((Real.sqrt ((a : ℝ) + 4) / (2 * Real.log 2) : ℝ) : ℂ)
  set cS : ℂ := ((ubLinearCoeff a * Real.sqrt ((a : ℝ) + 4) : ℝ) : ℂ)
  let g₁ : ℂ → ℂ := fun _ ↦ 2
  let g₂ : ℂ → ℂ := fun z ↦ cL * sqrtMulLogFunc (((a : ℂ) + 4) * z)
  let g₃ : ℂ → ℂ := fun z ↦ cS * (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ)
  have hdiv_eq : ∀ z : ℂ, z / (ubRadius a : ℂ) = ((a : ℂ) + 4) * z := fun z ↦ by
    rw [ubRadius_def, Complex.ofReal_inv, div_inv_eq_mul]; push_cast; ring
  have hmodel_eq : ubSingularModel a = ((g₁ + g₂) + g₃) + analyticOscSum a := by
    ext z
    simp only [Pi.add_apply, g₁, g₂, g₃, ubSingularModel_def, hdiv_eq, cL, cS]
  have han_sq : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ (1 / 2 : ℂ)) 0 := by
    refine (DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball) 0
      (Metric.mem_ball_self zero_lt_one)
    refine ((differentiableOn_const 1).sub differentiableOn_id).cpow_const fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    change 1 - w ∈ Complex.slitPlane
    exact Complex.mem_slitPlane_iff.mpr (Or.inl
      (by rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]))
  have han_ml : AnalyticAt ℂ sqrtMulLogFunc 0 := by
    have hlog_ball : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.log (1 - w)) (Metric.ball 0 1) := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hslit : 1 - w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl
        (by rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]))
      simpa [Function.comp_def] using
        (((Complex.hasDerivAt_log hslit).comp w
          ((hasDerivAt_id w).const_sub (1 : ℂ))).differentiableAt).differentiableWithinAt
    have hsq_ball : DifferentiableOn ℂ (fun w : ℂ ↦ (1 - w) ^ (1 / 2 : ℂ))
        (Metric.ball 0 1) := by
      refine ((differentiableOn_const 1).sub differentiableOn_id).cpow_const fun w hw ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      change 1 - w ∈ Complex.slitPlane
      exact Complex.mem_slitPlane_iff.mpr (Or.inl
        (by rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]))
    exact (((hsq_ball.mul hlog_ball).congr fun z _ ↦ by
      rw [sqrtMulLogFunc_def, Pi.mul_apply]).analyticOnNhd Metric.isOpen_ball) 0
      (Metric.mem_ball_self zero_lt_one)
  have han_lin : AnalyticAt ℂ (fun z : ℂ ↦ ((a : ℂ) + 4) * z) 0 :=
    analyticAt_const.fun_mul analyticAt_id
  have hg₁_an : AnalyticAt ℂ g₁ 0 := analyticAt_const
  have hg₂_an : AnalyticAt ℂ g₂ 0 :=
    analyticAt_const.fun_mul (han_ml.comp_of_eq han_lin (mul_zero _))
  have hg₃_an : AnalyticAt ℂ g₃ 0 :=
    analyticAt_const.fun_mul (han_sq.comp_of_eq han_lin (mul_zero _))
  have hfps_osc := hasFPowerSeriesOnBall_analyticOscSum a
  have hosc_an : AnalyticAt ℂ (analyticOscSum a) 0 := hfps_osc.analyticAt
  have hid : iteratedDeriv n (ubSingularModel a) 0 =
      iteratedDeriv n g₁ 0 + iteratedDeriv n g₂ 0 +
        iteratedDeriv n g₃ 0 + iteratedDeriv n (analyticOscSum a) 0 := by
    rw [hmodel_eq,
      iteratedDeriv_add (((hg₁_an.add hg₂_an).add hg₃_an).contDiffAt) hosc_an.contDiffAt,
      iteratedDeriv_add ((hg₁_an.add hg₂_an).contDiffAt) hg₃_an.contDiffAt,
      iteratedDeriv_add hg₁_an.contDiffAt hg₂_an.contDiffAt]
  have hd₁ : iteratedDeriv n g₁ 0 / (n.factorial : ℂ) = 0 := by
    dsimp [g₁]; rw [iteratedDeriv_const]; simp [hn0]
  have hd₂ : iteratedDeriv n g₂ 0 / (n.factorial : ℂ) =
      cL * ((a : ℂ) + 4) ^ n * (sqrtLogCoeff n : ℂ) := by
    dsimp [g₂]
    rw [iteratedDeriv_const_mul_field, mul_div_assoc, ← coeff_analyticJetAtZero,
      coeff_analyticJetAtZero_comp_const_mul han_ml, coeff_analyticJetAtZero,
      iteratedDeriv_sqrtMulLogFunc_real]
    ring
  have hd₃ : iteratedDeriv n g₃ 0 / (n.factorial : ℂ) =
      cS * ((a : ℂ) + 4) ^ n * (sqrtOneSubCoeff n : ℂ) := by
    dsimp [g₃]
    rw [iteratedDeriv_const_mul_field, mul_div_assoc, ← coeff_analyticJetAtZero,
      coeff_analyticJetAtZero_comp_const_mul han_sq, coeff_analyticJetAtZero,
      iteratedDeriv_one_sub_cpow_half]
    ring
  have hd₄ : iteratedDeriv n (analyticOscSum a) 0 / (n.factorial : ℂ) =
      ∑' k : {k : ℤ // k ≠ 0}, oscTaylorTerm a k n := by
    have hfac := hfps_osc.factorial_smul 1 n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hfn]
  rw [hid, add_div, add_div, add_div, hd₁, zero_add, hd₂, hd₃, hd₄]
  dsimp [cL, cS]; push_cast; ring

/-! ### Coefficient transfer and oscillatory limit -/

/-- Subleading $o(n^{-3/2} (a + 4)^n)$ remainder between `ubTotalRegister a n` and the exact Taylor
coefficients of `ubSingularModel a` (`main.tex:593–596`). -/
theorem ubTotalRegister_sub_model_isLittleO (a : ℕ) :
    (fun n : ℕ ↦ (ubTotalRegister a n : ℂ) -
      ((((Real.sqrt ((a : ℝ) + 4) / (2 * Real.log 2)) * ((a : ℝ) + 4) ^ n * sqrtLogCoeff n +
        (ubLinearCoeff a * Real.sqrt ((a : ℝ) + 4)) *
          ((a : ℝ) + 4) ^ n * sqrtOneSubCoeff n : ℝ) : ℂ) +
        ∑' k : {k : ℤ // k ≠ 0}, oscTaylorTerm a k n)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-3 / 2 : ℝ) * ((a : ℝ) + 4) ^ n := by
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  let E : ℂ → ℂ := fun z ↦ analyticTotalRegister a z - ubSingularModel a z
  have hE_diff : DifferentiableOn ℂ E D :=
    (differentiableOn_analyticTotalRegister a).sub (differentiableOn_ubSingularModel a)
  have hE_lo : E =o[𝓝[D] (ubRadius a : ℂ)]
      fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (-(-1 / 2 : ℝ)) :=
    (analyticTotalRegister_local_expansion a).congr_right fun _ ↦ by norm_num
  have htrans := isLittleO_iteratedDeriv_div_factorial_of_deltaDomain
    (ubDeltaAngle_pos a) (ubDeltaAngle_lt_pi_div_two a) (one_lt_ubDeltaOuter a)
    (ubRadius_ne_zero a) hE_diff (-1 / 2 : ℝ) hE_lo
  have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos a).le
    ((ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos))
  have h0D : (0 : ℂ) ∈ D := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain
      ((ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos))
      (zero_lt_one.trans (one_lt_ubDeltaOuter a))
  have han1 : AnalyticAt ℂ (analyticTotalRegister a) 0 :=
    ((differentiableOn_analyticTotalRegister a).analyticOnNhd hopen) 0 h0D
  have han2 : AnalyticAt ℂ (ubSingularModel a) 0 :=
    ((differentiableOn_ubSingularModel a).analyticOnNhd hopen) 0 h0D
  refine htrans.congr' ?_ (Eventually.of_forall fun n ↦ ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    change iteratedDeriv n (analyticTotalRegister a - ubSingularModel a) 0 / (n.factorial : ℂ) = _
    rw [iteratedDeriv_sub han1.contDiffAt han2.contDiffAt, sub_div,
      iteratedDeriv_analyticTotalRegister_div_factorial,
      iteratedDeriv_ubSingularModel_div_factorial a hn]
  · dsimp only
    have hA_pos : (0 : ℝ) < (a : ℝ) + 4 := by positivity
    rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num, ubRadius_def, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), inv_pow, inv_inv]

private lemma norm_exp_two_pi_I_mul_int_real (k : ℤ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  have hrew : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma tendsto_oscTerm_sub_fourier (a : ℕ) (k : {k : ℤ // k ≠ 0}) :
    Tendsto (fun n : ℕ ↦
      oscTaylorTerm a k n /
        ((Real.sqrt ((a : ℝ) + 4) * ((a : ℝ) + 4) ^ n * (-sqrtOneSubCoeff n) : ℝ) : ℂ) -
      ((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma (poleAlpha k) *
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) *
            (Real.logb 4 ((n : ℝ) / ((a : ℝ) + 4)) : ℂ)))) atTop (𝓝 0) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C_reg, _, κ, _, hbd_reg, _⟩ := summable_norm_registerPeriodicCoeff
  have hΓ_ne : Complex.Gamma (poleAlpha k) ≠ 0 := Complex.Gamma_ne_zero (poleAlpha_ne_neg_nat k)
  have hev_ne : ∀ᶠ n : ℕ in atTop,
      (n : ℂ) ^ (poleAlpha k - 1) / Complex.Gamma (poleAlpha k) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (fun h0 ↦ hn_ne ((Complex.cpow_eq_zero_iff _ _).mp h0).1) hΓ_ne
  have hmc1 := (isEquivalent_iff_tendsto_one hev_ne).mp
    (Complex.isEquivalent_multichoose (poleAlpha_ne_neg_nat k))
  have hs_ne : ∀ᶠ n : ℕ in atTop,
      1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n _; positivity
  have hs1 := (isEquivalent_iff_tendsto_one hs_ne).mp neg_sqrtOneSubCoeff_isEquivalent
  have hrat_one : Tendsto (fun n : ℕ ↦
      Ring.multichoose (poleAlpha k) n /
          ((n : ℂ) ^ (poleAlpha k - 1) / Complex.Gamma (poleAlpha k)) /
        (((-sqrtOneSubCoeff n /
          (1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))) : ℝ) : ℂ)))
      atTop (𝓝 1) := by
    have hsC : Tendsto (fun n : ℕ ↦
        (((-sqrtOneSubCoeff n /
          (1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))) : ℝ) : ℂ)))
        atTop (𝓝 1) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hs1
      rw [Complex.ofReal_one] at h
      exact h.congr fun _ ↦ by simp only [Function.comp_apply, Pi.div_apply]
    have hdiv := hmc1.div hsC one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ by simp only [Pi.div_apply]
  have hsub_zero : Tendsto (fun n : ℕ ↦
      ‖Ring.multichoose (poleAlpha k) n /
          ((n : ℂ) ^ (poleAlpha k - 1) / Complex.Gamma (poleAlpha k)) /
        (((-sqrtOneSubCoeff n /
          (1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))) : ℝ) : ℂ)) - 1‖ *
        (C_reg * Real.exp (-κ * |(k.1 : ℝ)|))) atTop (𝓝 0) := by
    simpa using ((hrat_one.sub_const (1 : ℂ)).norm).mul_const _
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hsub_zero.eventually (gt_mem_nhds hε)] with n hn hz_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_neC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_neC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hs_pos := neg_sqrtOneSubCoeff_pos hn
  have hexp_eq : ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
      (n : ℂ) ^ (poleAlpha k - 1) =
      (Real.sqrt A : ℂ) * ((((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) *
          (Real.logb 4 ((n : ℝ) / A) : ℂ)) := by
    have hcastA : ((a : ℂ) + 4) = (A : ℂ) := by dsimp [A]; push_cast; rfl
    have hlogA : Complex.log (A : ℂ) = (Real.log A : ℂ) := (Complex.ofReal_log hA_pos.le).symm
    have hlogn : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hcastA, Complex.cpow_def_of_ne_zero hA_neC, hlogA,
      Complex.cpow_def_of_ne_zero hn_neC, hlogn,
      show (Real.sqrt A : ℂ) = Complex.exp ((Real.log A / 2 : ℝ) : ℂ) by
        rw [← Complex.ofReal_exp, ← Real.log_sqrt hA_pos.le,
          Real.exp_log (Real.sqrt_pos.mpr hA_pos)],
      show ((((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) =
        Complex.exp ((-3 / 2 * Real.log (n : ℝ) : ℝ) : ℂ) by
        rw [← Complex.ofReal_exp, ← Real.rpow_neg hn_pos.le,
          Real.rpow_def_of_pos hn_pos]; congr 2; ring,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [poleAlpha_def, dyadicMellinPole_def, ← Real.log_div_log, hlog4,
      Real.log_div hn_pos.ne' hA_pos.ne']
    have hl2C : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
    push_cast; field_simp [hl2C]; ring
  set R_n : ℂ := Ring.multichoose (poleAlpha k) n /
      ((n : ℂ) ^ (poleAlpha k - 1) / Complex.Gamma (poleAlpha k)) /
    (((-sqrtOneSubCoeff n /
      (1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))) : ℝ) : ℂ))
  have hFnk : oscTaylorTerm a k n / ((Real.sqrt A * A ^ n * (-sqrtOneSubCoeff n) : ℝ) : ℂ) -
      ((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma (poleAlpha k) *
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) *
            (Real.logb 4 ((n : ℝ) / A) : ℂ))) =
      (((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma (poleAlpha k)) *
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) *
          (Real.logb 4 ((n : ℝ) / A) : ℂ))) * (R_n - 1) := by
    rw [oscTaylorTerm_def]
    have hcastA_pow : ((a : ℂ) + 4) ^ n = ((A ^ n : ℝ) : ℂ) := by dsimp [A]; push_cast; rfl
    rw [hcastA_pow]
    have hc1 : (n : ℂ) ^ (poleAlpha k - 1) ≠ 0 :=
      fun h0 ↦ hn_neC ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    have hsC_ne : (sqrtOneSubCoeff n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (neg_ne_zero.mp hs_pos.ne')
    have hsA_ne : (Real.sqrt A : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA_pos).ne'
    have hApow_ne : ((A ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hn32_ne : (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hl2C : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
    have hexp_mul : ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
        Ring.multichoose (poleAlpha k) n =
        (((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) * (n : ℂ) ^ (poleAlpha k - 1)) *
          (Ring.multichoose (poleAlpha k) n / (n : ℂ) ^ (poleAlpha k - 1)) := by
      field_simp [hc1]
    have hsub1 : ((2 / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) *
          ((a : ℂ) + 4) ^ ((1 - dyadicMellinPole k.1) / 2) *
          Ring.multichoose (poleAlpha k) n * ((A ^ n : ℝ) : ℂ)) /
        ((Real.sqrt A * A ^ n * (-sqrtOneSubCoeff n) : ℝ) : ℂ) =
      (((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma (poleAlpha k)) *
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) *
          (Real.logb 4 ((n : ℝ) / A) : ℂ))) * R_n := by
      dsimp [R_n]
      rw [mul_assoc (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)),
        hexp_mul, hexp_eq]
      push_cast; field_simp [hc1, hΓ_ne, hsC_ne, hsA_ne, hApow_ne, hn32_ne, hpi_ne, hl2C]
      ring
    rw [hsub1]; ring
  rw [dist_zero_right, hFnk, norm_mul, norm_mul,
    norm_exp_two_pi_I_mul_int_real k.1 (Real.logb 4 ((n : ℝ) / A)), mul_one, mul_comm]
  exact (mul_le_mul_of_nonneg_left (hbd_reg k) (norm_nonneg _)).trans_lt hz_lt

private lemma tendsto_oscCoeff_div_denom (a : ℕ) :
    Tendsto (fun n : ℕ ↦
      (∑' k : {k : ℤ // k ≠ 0}, oscTaylorTerm a k n) /
        ((Real.sqrt ((a : ℝ) + 4) * ((a : ℝ) + 4) ^ n * (-sqrtOneSubCoeff n) : ℝ) : ℂ) -
      (registerPeriodicPsi (Real.logb 4 ((n : ℝ) / ((a : ℝ) + 4))) : ℂ))
      atTop (𝓝 0) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨C_reg, _, κ, hκ_pos, hbd_reg, hsum_reg⟩ := summable_norm_registerPeriodicCoeff
  let F : ℕ → {k : ℤ // k ≠ 0} → ℂ := fun n k ↦
    oscTaylorTerm a k n / ((Real.sqrt A * A ^ n * (-sqrtOneSubCoeff n) : ℝ) : ℂ) -
      ((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma (poleAlpha k) *
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) *
            (Real.logb 4 ((n : ℝ) / A) : ℂ)))
  have hmaj : Summable fun k : {k : ℤ // k ≠ 0} ↦ 2 * C_reg * Real.exp (-κ * |(k.1 : ℝ)|) := by
    have hnat : Summable fun m : ℕ ↦ Real.exp (-κ * (m : ℝ)) :=
      (summable_geometric_of_lt_one (Real.exp_pos (-κ)).le
        (Real.exp_lt_one_iff.mpr (by linarith))).congr
        fun m ↦ by rw [← Real.exp_nat_mul]; ring_nf
    have hZ : Summable (fun z : ℤ ↦ Real.exp (-κ * |(z : ℝ)|)) :=
      Summable.of_nat_of_neg
        (hnat.congr fun m ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])
        (hnat.congr fun m ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])
    exact ((hZ.mul_left (2 * C_reg)).comp_injective Subtype.val_injective).congr fun _ ↦ rfl
  have hbound : ∀ᶠ n : ℕ in atTop,
      ∀ k : {k : ℤ // k ≠ 0}, ‖F n k‖ ≤ 2 * C_reg * Real.exp (-κ * |(k.1 : ℝ)|) := by
    filter_upwards [eventually_ge_atTop 1] with n hn k
    have hs_pos := neg_sqrtOneSubCoeff_pos hn
    have hmc_le := norm_multichoose_poleAlpha_div_le k hn
    have h1 : ‖oscTaylorTerm a k n /
        ((Real.sqrt A * A ^ n * (-sqrtOneSubCoeff n) : ℝ) : ℂ)‖ ≤
        C_reg * Real.exp (-κ * |(k.1 : ℝ)|) := by
      rw [oscTaylorTerm_def]
      have hA_pow : ‖((a : ℂ) + 4) ^ n‖ = A ^ n := by
        rw [show ((a : ℂ) + 4) = (A : ℂ) by dsimp [A]; push_cast; rfl,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA_pos]
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, hA_pow,
        norm_cpow_half_one_sub_pole, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hA_pos) (by positivity)) hs_pos)]
      dsimp [A]
      have hrew_lhs : 2 / Real.log 2 *
          (‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖ *
            Real.sqrt ((a : ℝ) + 4) * ‖Ring.multichoose (poleAlpha k) n‖ * ((a : ℝ) + 4) ^ n) /
          (Real.sqrt ((a : ℝ) + 4) * ((a : ℝ) + 4) ^ n * -sqrtOneSubCoeff n) =
          (2 / Real.log 2 *
            ‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖) *
            (‖Ring.multichoose (poleAlpha k) n‖ / (-sqrtOneSubCoeff n)) := by
        have hsA : Real.sqrt ((a : ℝ) + 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hAp : ((a : ℝ) + 4) ^ n ≠ 0 := (pow_pos (by positivity) n).ne'
        field_simp [hsA, hAp, hs_pos.ne']
      rw [hrew_lhs]
      have hm1 := mul_le_mul_of_nonneg_left hmc_le
        (by positivity : 0 ≤ 2 / Real.log 2 *
          ‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖)
      have heq_reg : (2 / Real.log 2 *
          ‖Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1)‖) *
          (2 * Real.sqrt Real.pi / ‖Complex.Gamma (poleAlpha k)‖) =
          ‖((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
            (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
              Complex.Gamma (poleAlpha k))‖ := by
        symm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_div]
        ring
      exact (hm1.trans_eq heq_reg).trans (by simpa [poleAlpha_def] using hbd_reg k)
    have h2 : ‖((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma (poleAlpha k) *
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) *
            (Real.logb 4 ((n : ℝ) / A) : ℂ)))‖ ≤
        C_reg * Real.exp (-κ * |(k.1 : ℝ)|) := by
      rw [← mul_assoc, norm_mul,
        norm_exp_two_pi_I_mul_int_real k.1 (Real.logb 4 ((n : ℝ) / A)), mul_one]
      simpa [poleAlpha_def] using hbd_reg k
    dsimp [F]
    exact (norm_sub_le _ _).trans (by linarith)
  have htann := tendsto_tsum_of_dominated_convergence hmaj (tendsto_oscTerm_sub_fourier a) hbound
  rw [tsum_zero] at htann
  refine htann.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  obtain ⟨K, hsum_K, _, hbd_K⟩ := norm_oscTaylorTerm_le_uniform a
  have hs1 : Summable fun k : {k : ℤ // k ≠ 0} ↦ oscTaylorTerm a k n :=
    .of_norm_bounded (hsum_K.mul_right (A ^ n)) fun k ↦ hbd_K k n
  have hs2 : Summable fun k : {k : ℤ // k ≠ 0} ↦
      ((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma (poleAlpha k) *
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) *
            (Real.logb 4 ((n : ℝ) / A) : ℂ))) :=
    .of_norm_bounded hsum_reg fun k ↦ by
      rw [← mul_assoc, norm_mul,
        norm_exp_two_pi_I_mul_int_real k.1 (Real.logb 4 ((n : ℝ) / A)), mul_one, poleAlpha_def]
  rw [registerPeriodicPsi_coe_eq_tsum, ← tsum_mul_left, ← tsum_div_const]
  simp only [← poleAlpha_def, show (a : ℝ) + 4 = A from rfl]
  rw [← (hs1.div_const _).tsum_sub hs2]

/-! ### Repaired Theorem 1 and specializations (`main.tex:625–632`) -/

/-- Average Horton–Strahler register number over all `a`-weighted unary-binary trees with `n`
internal nodes. -/
noncomputable def ubAverageRegister (a n : ℕ) : ℝ :=
  (ubTotalRegister a n : ℝ) / (unaryBinaryCount a n : ℝ)

/-- Definitional expansion of `ubAverageRegister`. -/
theorem ubAverageRegister_def (a n : ℕ) :
    ubAverageRegister a n = (ubTotalRegister a n : ℝ) / (unaryBinaryCount a n : ℝ) := by rfl

/-- Explicit asymptotic main term for `ubAverageRegister a n`:
$$\log_4 n - \frac{\gamma}{2\log 2} - \frac{1}{\log 2} + \frac{3}{2} + \frac{\log \pi}{\log 2}
  - \frac{\log(a + 4)}{2\log 2} + \psi\bigl(\log_4(n / (a + 4))\bigr).$$ -/
noncomputable def ubRegisterMainTerm (a n : ℕ) : ℝ :=
  Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
    1 / Real.log 2 + 3 / 2 + Real.log Real.pi / Real.log 2 -
    Real.log ((a : ℝ) + 4) / (2 * Real.log 2) +
    registerPeriodicPsi (Real.logb 4 ((n : ℝ) / ((a : ℝ) + 4)))

/-- Definitional expansion of `ubRegisterMainTerm`. -/
theorem ubRegisterMainTerm_def (a n : ℕ) :
    ubRegisterMainTerm a n =
      Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
        1 / Real.log 2 + 3 / 2 + Real.log Real.pi / Real.log 2 -
        Real.log ((a : ℝ) + 4) / (2 * Real.log 2) +
        registerPeriodicPsi (Real.logb 4 ((n : ℝ) / ((a : ℝ) + 4))) := by rfl

private lemma registerPeriodicPsi_bounded : ∃ B : ℝ, ∀ x : ℝ, |registerPeriodicPsi x| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1)
    |>.exists_bound_of_continuousOn continuous_registerPeriodicPsi.continuousOn
  have hper_int : ∀ (x : ℝ) (m : ℤ), registerPeriodicPsi (x + (m : ℝ)) =
      registerPeriodicPsi x := by
    intro x m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, registerPeriodicPsi_add_one, ih]
    | pred k ih =>
      have h1 := registerPeriodicPsi_add_one (x + ↑(-(k : ℤ) - 1))
      push_cast at h1 ih ⊢
      rw [show x + (-(k : ℝ) - 1) + 1 = x + -(k : ℝ) by ring] at h1
      exact h1.symm.trans ih
  refine ⟨B, fun x ↦ ?_⟩
  have hfx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have heq := hper_int (Int.fract x) ⌊x⌋
  rw [Int.fract_add_floor] at heq
  rw [heq, ← Real.norm_eq_abs]
  exact hB (Int.fract x) hfx

private lemma tendsto_ubAverageRegister_sub_div_denom (a : ℕ)
    (hD0_lim : Tendsto (fun n : ℕ ↦
      (ubTotalRegister a n : ℝ) /
        (Real.sqrt ((a : ℝ) + 4) * ((a : ℝ) + 4) ^ n * (-sqrtOneSubCoeff n)) -
      ubRegisterMainTerm a n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ubAverageRegister a n -
        (ubTotalRegister a n : ℝ) /
          (Real.sqrt ((a : ℝ) + 4) * ((a : ℝ) + 4) ^ n * (-sqrtOneSubCoeff n))) atTop (𝓝 0) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let D₀ : ℕ → ℝ := fun n ↦ Real.sqrt A * A ^ n * (-sqrtOneSubCoeff n)
  obtain ⟨B_psi, hB_psi⟩ := registerPeriodicPsi_bounded
  obtain ⟨C_cnt, hC_cnt⟩ := (unaryBinaryCount_sub_sqrtOneSubCoeff_isBigO a).bound
  set C_rat : ℝ := 2 * Real.sqrt Real.pi * (|C_cnt| + 1) / Real.sqrt A
  have h12 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by
      simp only [Function.comp_apply]; congr 1; norm_num
  have hrat_zero : Tendsto (fun n : ℕ ↦ C_rat * (n : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa using h12.const_mul C_rat
  set C_const : ℝ := |Real.eulerMascheroniConstant / (2 * Real.log 2)| +
    |1 / Real.log 2| + 3 / 2 + |Real.log Real.pi / Real.log 2| +
    |Real.log A / (2 * Real.log 2)| + |B_psi| + 1
  have hfin_lim : Tendsto (fun n : ℕ ↦
      (4 / Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) + C_const) *
        (2 * C_rat * (n : ℝ) ^ (-1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h14 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
        simp only [Function.comp_apply]; congr 1; norm_num
    have hcomb := (h14.const_mul (8 * C_rat / Real.log 4)).add
      (h12.const_mul (2 * C_const * C_rat))
    rw [mul_zero, mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrp : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) = (n : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc (8 * C_rat / Real.log 4) * (n : ℝ) ^ (-1 / 4 : ℝ) +
          (2 * C_const * C_rat) * (n : ℝ) ^ (-1 / 2 : ℝ)
      _ = (8 * C_rat / Real.log 4) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ)) +
            (2 * C_const * C_rat) * (n : ℝ) ^ (-1 / 2 : ℝ) := by rw [hrp]
      _ = (4 / Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) + C_const) *
            (2 * C_rat * (n : ℝ) ^ (-1 / 2 : ℝ)) := by ring
  refine squeeze_zero_norm' ?_ hfin_lim
  filter_upwards [eventually_ge_atTop 1, hC_cnt,
    hrat_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (Metric.tendsto_nhds.mp hD0_lim 1 zero_lt_one)] with n hn hz_cnt hz_half hz_D0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos := neg_sqrtOneSubCoeff_pos hn
  have hD0_pos : 0 < D₀ n := by dsimp [D₀]; positivity
  have hcnt_pos : (0 : ℝ) < unaryBinaryCount a n := Nat.cast_pos.mpr (unaryBinaryCount_pos a n)
  have hD0_ge : (Real.sqrt A / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-3 / 2 : ℝ) * A ^ n ≤
      D₀ n := by
    have hb := (n_rpow_mul_neg_sqrtOneSubCoeff_bounds hn).2.1
    dsimp [D₀]
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le,
      div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff n) := by
      linarith
    calc Real.sqrt A * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * A ^ n
      _ = Real.sqrt A * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * A ^ n * 1 := (mul_one _).symm
      _ ≤ Real.sqrt A * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * A ^ n *
            (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff n)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.sqrt A * A ^ n * -sqrtOneSubCoeff n * (2 * Real.sqrt Real.pi) := by
          have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [hn32]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hz_cnt
  have hdiff_div : |(unaryBinaryCount a n : ℝ) - D₀ n| / D₀ n ≤
      C_rat * (n : ℝ) ^ (-1 / 2 : ℝ) := by
    have hnum_le : |(unaryBinaryCount a n : ℝ) - D₀ n| ≤
        (|C_cnt| + 1) * (n : ℝ) ^ (-2 : ℝ) * A ^ n :=
      hz_cnt.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_cnt]) (by positivity))
    calc |(unaryBinaryCount a n : ℝ) - D₀ n| / D₀ n
      _ ≤ ((|C_cnt| + 1) * (n : ℝ) ^ (-2 : ℝ) * A ^ n) /
            ((Real.sqrt A / (2 * Real.sqrt Real.pi)) * (n : ℝ) ^ (-3 / 2 : ℝ) * A ^ n) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hD0_ge
      _ = C_rat * ((n : ℝ) ^ (-2 : ℝ) / (n : ℝ) ^ (-3 / 2 : ℝ)) := by
          dsimp [C_rat]
          have hAp : A ^ n ≠ 0 := (pow_pos hA_pos n).ne'
          have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hAp, hsA, hpi]
      _ = C_rat * (n : ℝ) ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_sub hn_pos]; norm_num
  have hcnt_ge : D₀ n / 2 ≤ (unaryBinaryCount a n : ℝ) := by
    have hlt : |(unaryBinaryCount a n : ℝ) - D₀ n| < D₀ n / 2 := by
      have h1 := (div_lt_iff₀ hD0_pos).mp (hdiff_div.trans_lt hz_half)
      linarith
    linarith [(abs_lt.mp hlt).1]
  have hrat_cnt : |(unaryBinaryCount a n : ℝ) - D₀ n| / (unaryBinaryCount a n : ℝ) ≤
      2 * C_rat * (n : ℝ) ^ (-1 / 2 : ℝ) := by
    calc |(unaryBinaryCount a n : ℝ) - D₀ n| / (unaryBinaryCount a n : ℝ)
      _ ≤ |(unaryBinaryCount a n : ℝ) - D₀ n| / (D₀ n / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hD0_pos) hcnt_ge
      _ = 2 * (|(unaryBinaryCount a n : ℝ) - D₀ n| / D₀ n) := by ring
      _ ≤ 2 * (C_rat * (n : ℝ) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_div zero_le_two
      _ = 2 * C_rat * (n : ℝ) ^ (-1 / 2 : ℝ) := by ring
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogb_le : |Real.logb 4 n| ≤ 4 / Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hnn : 0 ≤ Real.logb 4 n :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlog4_pos.le
    rw [abs_of_nonneg hnn, ← Real.log_div_log]
    have hq : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4))]
    rw [Real.log_rpow hn_pos] at hq
    rw [div_le_iff₀ hlog4_pos]
    calc Real.log n
      _ ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      _ = 4 / Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log 4 := by field_simp [hlog4_pos.ne']
  have hmain_le : |(ubTotalRegister a n : ℝ) / D₀ n| ≤
      4 / Real.log 4 * (n : ℝ) ^ (1 / 4 : ℝ) + C_const := by
    rw [Real.dist_eq, sub_zero] at hz_D0
    have htri1 : |(ubTotalRegister a n : ℝ) / D₀ n| ≤ |ubRegisterMainTerm a n| + 1 := by
      linarith [abs_sub_abs_le_abs_sub ((ubTotalRegister a n : ℝ) / D₀ n) (ubRegisterMainTerm a n)]
    have htri2 : |ubRegisterMainTerm a n| ≤ |Real.logb 4 n| +
        (|Real.eulerMascheroniConstant / (2 * Real.log 2)| +
          |1 / Real.log 2| + 3 / 2 + |Real.log Real.pi / Real.log 2| +
          |Real.log A / (2 * Real.log 2)| + |B_psi|) := by
      rw [ubRegisterMainTerm_def]
      have hp := hB_psi (Real.logb 4 ((n : ℝ) / A))
      have hb_le : B_psi ≤ |B_psi| := le_abs_self B_psi
      linarith [abs_add_le (Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
          1 / Real.log 2 + 3 / 2 + Real.log Real.pi / Real.log 2 -
          Real.log A / (2 * Real.log 2))
        (registerPeriodicPsi (Real.logb 4 ((n : ℝ) / A))),
        abs_sub (Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
          1 / Real.log 2 + 3 / 2 + Real.log Real.pi / Real.log 2)
          (Real.log A / (2 * Real.log 2)),
        abs_add_le (Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
          1 / Real.log 2 + 3 / 2) (Real.log Real.pi / Real.log 2),
        abs_add_le (Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
          1 / Real.log 2) (3 / 2 : ℝ),
        abs_sub (Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2)) (1 / Real.log 2),
        abs_sub (Real.logb 4 n) (Real.eulerMascheroniConstant / (2 * Real.log 2)),
        show |(3 / 2 : ℝ)| = 3 / 2 by norm_num]
    dsimp [C_const]; linarith
  have hid_alg : ubAverageRegister a n - (ubTotalRegister a n : ℝ) / D₀ n =
      ((ubTotalRegister a n : ℝ) / D₀ n) *
        ((D₀ n - (unaryBinaryCount a n : ℝ)) / (unaryBinaryCount a n : ℝ)) := by
    rw [ubAverageRegister_def]
    field_simp [hD0_pos.ne', hcnt_pos.ne']
  rw [Real.norm_eq_abs, hid_alg, abs_mul, abs_div (D₀ n - (unaryBinaryCount a n : ℝ)),
    abs_sub_comm, abs_of_pos hcnt_pos]
  exact mul_le_mul hmain_le hrat_cnt (by positivity) (by positivity)

/-- Asymptotic average Horton–Strahler register number of `a`-weighted unary-binary trees of size
`n`: `ubAverageRegister a n = ubRegisterMainTerm a n + o(1)` as `n → ∞`. -/
theorem ubAverageRegister_asymptotic (a : ℕ) :
    Tendsto (fun n : ℕ ↦ ubAverageRegister a n - ubRegisterMainTerm a n) atTop (𝓝 0) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D₀ : ℕ → ℝ := fun n ↦ Real.sqrt A * A ^ n * (-sqrtOneSubCoeff n)
  have hrem_lo := ubTotalRegister_sub_model_isLittleO a
  have hrem_div : Tendsto (fun n : ℕ ↦
      ((ubTotalRegister a n : ℂ) -
        ((((Real.sqrt A / (2 * Real.log 2)) * A ^ n * sqrtLogCoeff n +
          (ubLinearCoeff a * Real.sqrt A) * A ^ n * sqrtOneSubCoeff n : ℝ) : ℂ) +
          ∑' k : {k : ℤ // k ≠ 0}, oscTaylorTerm a k n)) / (D₀ n : ℂ))
      atTop (𝓝 0) := by
    have hd_bigO : (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 2 : ℝ) * A ^ n) =O[atTop]
        fun n : ℕ ↦ (D₀ n : ℂ) := by
      refine Asymptotics.IsBigO.of_bound (2 * Real.sqrt Real.pi / Real.sqrt A) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hs_pos := neg_sqrtOneSubCoeff_pos hn
      have hb := (n_rpow_mul_neg_sqrtOneSubCoeff_bounds hn).2.1
      rw [Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by dsimp [D₀]; positivity)]
      dsimp [D₀]
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le,
        div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hA_pos)]
      have h2 : ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 2 * Real.sqrt Real.pi * (-sqrtOneSubCoeff n) := by
        rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith
      calc ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * A ^ n * Real.sqrt A
        _ ≤ (2 * Real.sqrt Real.pi * (-sqrtOneSubCoeff n)) * A ^ n * Real.sqrt A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
              (by positivity)
        _ = 2 * Real.sqrt Real.pi * (Real.sqrt A * A ^ n * -sqrtOneSubCoeff n) := by ring
    exact (hrem_lo.trans_isBigO hd_bigO).tendsto_div_nhds_zero
  have hlog_term : Tendsto (fun n : ℕ ↦
      (sqrtLogCoeff n / (-sqrtOneSubCoeff n)) / (2 * Real.log 2) - Real.logb 4 n)
      atTop (𝓝 ((Real.eulerMascheroniConstant + 2 * Real.log 2 - 2) / (2 * Real.log 2))) := by
    have ht := tendsto_sqrtLogCoeff_div_neg_sqrtOneSubCoeff_sub_log.div_const (2 * Real.log 2)
    refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [← Real.log_div_log, hlog4, sub_div]
  have hD0_lim : Tendsto (fun n : ℕ ↦
      (ubTotalRegister a n : ℝ) / D₀ n - ubRegisterMainTerm a n) atTop (𝓝 0) := by
    have hosc_re : Tendsto (fun n : ℕ ↦
        ((∑' k : {k : ℤ // k ≠ 0}, oscTaylorTerm a k n) / (D₀ n : ℂ)).re -
          registerPeriodicPsi (Real.logb 4 ((n : ℝ) / A))) atTop (𝓝 0) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_oscCoeff_div_denom a)
      rw [Complex.zero_re] at h
      exact h.congr fun n ↦ by
        simp only [Function.comp_apply, Complex.sub_re, Complex.ofReal_re]
        rfl
    have hrem_re : Tendsto (fun n : ℕ ↦
        (((ubTotalRegister a n : ℂ) -
          ((((Real.sqrt A / (2 * Real.log 2)) * A ^ n * sqrtLogCoeff n +
            (ubLinearCoeff a * Real.sqrt A) * A ^ n * sqrtOneSubCoeff n : ℝ) : ℂ) +
            ∑' k : {k : ℤ // k ≠ 0}, oscTaylorTerm a k n)) / (D₀ n : ℂ)).re) atTop (𝓝 0) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp hrem_div
      rw [Complex.zero_re] at h
      exact h
    have hcomb := (hrem_re.add (hlog_term.sub_const
      ((Real.eulerMascheroniConstant + 2 * Real.log 2 - 2) / (2 * Real.log 2)))).add hosc_re
    rw [sub_self, add_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs_pos := neg_sqrtOneSubCoeff_pos hn
    have hs_ne : sqrtOneSubCoeff n ≠ 0 := neg_ne_zero.mp hs_pos.ne'
    have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have hAp_ne : A ^ n ≠ 0 := (pow_pos hA_pos n).ne'
    have hl2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    have hdiv_c : ∀ z : ℂ, (z / (D₀ n : ℂ)).re = z.re / D₀ n := fun z ↦ by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_mul_inv,
        mul_comm]
    rw [hdiv_c]
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
    rw [sub_div, add_div, ← hdiv_c, ubRegisterMainTerm_def, ubLinearCoeff_def]
    dsimp [D₀, A]
    field_simp [hs_ne, hsA_ne, hAp_ne, hl2_ne]; ring
  have hsum := (tendsto_ubAverageRegister_sub_div_denom a hD0_lim).add hD0_lim
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by ring

/-! ### Binary (`a = 0`) and Hex-tree (`a = 1`) specializations -/

/-- Total Horton–Strahler register sum over planar binary trees of size `n` (Section 2). -/
def binaryTotalRegister (n : ℕ) : ℕ :=
  ∑ t ∈ treesOfNumNodesEq n, hortonStrahler t

@[simp] theorem binaryTotalRegister_eq_ubTotalRegister_zero (n : ℕ) :
    binaryTotalRegister n = ubTotalRegister 0 n := by
  have hle : ∀ t : BinaryTree Unit, hortonStrahler t ≤ t.numNodes := fun t ↦ by
    have h2 := two_pow_hortonStrahler_le_numNodes_add_one t
    have hlt : hortonStrahler t < 2 ^ hortonStrahler t := Nat.lt_two_pow_self
    omega
  rw [binaryTotalRegister, (ubTotalRegister_eq_sums 0 n).1]
  have hfib := Finset.sum_fiberwise_of_maps_to (g := hortonStrahler) (f := hortonStrahler)
    (s := treesOfNumNodesEq n) (t := Finset.range (n + 1)) fun t ht ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((hle t).trans (mem_treesOfNumNodesEq.mp ht).le))
  rw [← hfib]
  have hterm : ∀ p, (∑ x ∈ {x ∈ treesOfNumNodesEq n | hortonStrahler x = p}, hortonStrahler x) =
      p * ubRegCount 0 n p := fun p ↦ by
    have hser : binaryRegSeries ℤ p = ubRegSeries ℤ 0 p := by
      rw [ubRegSeries_eq_explicit, unaryBinaryParam_zero, binaryRegSeries_eq_explicit]
    have hcnt : binaryRegCount n p = ubRegCount 0 n p := by
      have hc := congrArg (coeff n) hser
      simp only [coeff_binaryRegSeries, coeff_ubRegSeries, Nat.cast_inj] at hc
      exact hc
    rw [← hcnt, binaryRegCount_def, mul_comm p, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ ht ↦ (Finset.mem_filter.mp ht).2
  simp_rw [hterm]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]; simp

/-- Average Horton–Strahler register number over planar binary trees with `n` internal nodes
(Flajolet–Raoult–Vuillemin / Kemp, `main.tex:89`). -/
noncomputable def binaryAverageRegister (n : ℕ) : ℝ :=
  (binaryTotalRegister n : ℝ) / (catalan n : ℝ)

@[simp] theorem binaryAverageRegister_eq_ubAverageRegister_zero (n : ℕ) :
    binaryAverageRegister n = ubAverageRegister 0 n := by
  rw [binaryAverageRegister, ubAverageRegister_def, binaryTotalRegister_eq_ubTotalRegister_zero,
    unaryBinaryCount_zero_left]

/-- Classical Flajolet–Raoult–Vuillemin / Kemp binary-tree register asymptotic (`a = 0`, `A = 4`,
where $\psi(\log_4(n / 4)) = \psi(\log_4 n - 1) = \psi(\log_4 n)$ by period $1$):
$$\mathrm{binaryAverageRegister}(n) = \log_4 n - \frac{\gamma}{2\log 2} - \frac{1}{\log 2}
  + \frac{1}{2} + \frac{\log \pi}{\log 2} + \psi(\log_4 n) + o(1).$$ -/
theorem binaryAverageRegister_asymptotic :
    Tendsto (fun n : ℕ ↦ binaryAverageRegister n -
      (Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
        1 / Real.log 2 + 1 / 2 + Real.log Real.pi / Real.log 2 +
        registerPeriodicPsi (Real.logb 4 n))) atTop (𝓝 0) := by
  refine (ubAverageRegister_asymptotic 0).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hdiv4 : Real.logb 4 ((n : ℝ) / ((0 : ℕ) + 4)) = Real.logb 4 n - 1 := by
    rw [Nat.cast_zero, zero_add, ← Real.log_div_log, ← Real.log_div_log,
      Real.log_div hn_pos.ne' (by norm_num),
      sub_div, div_self (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]
  have hpsi : registerPeriodicPsi (Real.logb 4 n - 1) = registerPeriodicPsi (Real.logb 4 n) := by
    have h1 := registerPeriodicPsi_add_one (Real.logb 4 n - 1)
    rw [sub_add_cancel] at h1
    exact h1.symm
  rw [binaryAverageRegister_eq_ubAverageRegister_zero, ubRegisterMainTerm_def, hdiv4, hpsi,
    Nat.cast_zero, zero_add, hlog4]
  field_simp [hlog2_ne]; ring

/-- Total Horton–Strahler register sum over Hex-trees of size `n` (`a = 1`, `main.tex:89–90`). -/
def hexTotalRegister (n : ℕ) : ℕ :=
  ∑ h ∈ hexTreesOfNumNodesEq n, hexHortonStrahler h

@[simp] theorem hexTotalRegister_eq_ubTotalRegister_one (n : ℕ) :
    hexTotalRegister n = ubTotalRegister 1 n := by
  rw [hexTotalRegister, (ubTotalRegister_eq_sums 1 n).1]
  have hle : ∀ h : HexTree, hexHortonStrahler h ≤ HexTree.numNodes h := fun h ↦ by
    rw [hexHortonStrahler_def, ← numNodes_hexTreeEquivUnaryBinary]
    exact ubHortonStrahler_le_numNodes _
  have hfib := Finset.sum_fiberwise_of_maps_to (g := hexHortonStrahler) (f := hexHortonStrahler)
    (s := hexTreesOfNumNodesEq n) (t := Finset.range (n + 1))
    fun h hh ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((hle h).trans (mem_hexTreesOfNumNodesEq.mp hh).le))
  rw [← hfib]
  have hterm : ∀ p, (∑ x ∈ {x ∈ hexTreesOfNumNodesEq n | hexHortonStrahler x = p},
      hexHortonStrahler x) = p * ubRegCount 1 n p := fun p ↦ by
    have hcard : #{x ∈ hexTreesOfNumNodesEq n | hexHortonStrahler x = p} = ubRegCount 1 n p := by
      rw [ubRegCount_def]
      refine Finset.card_bij (fun h _ ↦ hexTreeEquivUnaryBinary h) ?_ ?_ ?_
      · intro h hh
        refine Finset.mem_filter.mpr ⟨mem_ubTreesOfNumNodesEq.mpr
          ((numNodes_hexTreeEquivUnaryBinary h).trans
            (mem_hexTreesOfNumNodesEq.mp (Finset.mem_filter.mp hh).1)), ?_⟩
        rw [← hexHortonStrahler_def]
        exact (Finset.mem_filter.mp hh).2
      · exact fun _ _ _ _ heq ↦ hexTreeEquivUnaryBinary.injective heq
      · intro u hu
        refine ⟨hexTreeEquivUnaryBinary.symm u, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          hexTreeEquivUnaryBinary.apply_symm_apply u⟩
        · rw [mem_hexTreesOfNumNodesEq, ← numNodes_hexTreeEquivUnaryBinary,
            hexTreeEquivUnaryBinary.apply_symm_apply]
          exact mem_ubTreesOfNumNodesEq.mp (Finset.mem_filter.mp hu).1
        · rw [hexHortonStrahler_def, hexTreeEquivUnaryBinary.apply_symm_apply]
          exact (Finset.mem_filter.mp hu).2
    rw [← hcard, mul_comm p, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ ht ↦ (Finset.mem_filter.mp ht).2
  simp_rw [hterm]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]; simp

/-- Average Horton–Strahler register number over all Hex-trees with `n` nodes (`main.tex:89–90`).
-/
noncomputable def hexAverageRegister (n : ℕ) : ℝ :=
  (hexTotalRegister n : ℝ) / (hexTreeCount n : ℝ)

@[simp] theorem hexAverageRegister_eq_ubAverageRegister_one (n : ℕ) :
    hexAverageRegister n = ubAverageRegister 1 n := by
  simp [hexAverageRegister, ubAverageRegister_def]

/-- Asymptotic average Horton–Strahler number of Hex-trees (`a = 1`, `A = 5`). -/
theorem hexAverageRegister_asymptotic :
    Tendsto (fun n : ℕ ↦ hexAverageRegister n -
      (Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
        1 / Real.log 2 + 3 / 2 + Real.log Real.pi / Real.log 2 -
        Real.log 5 / (2 * Real.log 2) +
        registerPeriodicPsi (Real.logb 4 ((n : ℝ) / 5)))) atTop (𝓝 0) := by
  refine (ubAverageRegister_asymptotic 1).congr fun n ↦ ?_
  rw [hexAverageRegister_eq_ubAverageRegister_one, ubRegisterMainTerm_def]
  norm_num

/-! ### Disproof of the literal $-\sqrt{A}$ oscillatory formula in `main.tex:628` -/

/-- The literal formula displayed at `main.tex:627–628`, containing the sign-inverted and
$\sqrt{A}$-multiplied oscillatory prefactor $-\sqrt{a + 4}\, \psi(\log_4(n / (a + 4)))$. -/
noncomputable def prodingerLine628Term (a n : ℕ) : ℝ :=
  Real.logb 4 n - Real.eulerMascheroniConstant / (2 * Real.log 2) -
    1 / Real.log 2 + 3 / 2 + Real.log Real.pi / Real.log 2 -
    Real.log ((a : ℝ) + 4) / (2 * Real.log 2) -
    Real.sqrt ((a : ℝ) + 4) * registerPeriodicPsi (Real.logb 4 ((n : ℝ) / ((a : ℝ) + 4)))

/-- Exact identification of the complex Mellin Fourier series written in `main.tex:628` (`n ≥ 1`):
$$\frac{4\sqrt{\pi A}}{\log 2} \sum_{k \ne 0} \frac{\Gamma(\chi_k)\zeta(\chi_k)}
  {\Gamma((\chi_k - 1)/2)} A^{-\chi_k / 2} n^{\chi_k / 2}
  = \sqrt{A}\, \psi\bigl(\log_4(n / A)\bigr).$$ -/
theorem prodingerLine628OscSum_eq (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((4 * Real.sqrt (Real.pi * ((a : ℝ) + 4)) / Real.log 2 : ℝ) : ℂ) *
      (∑' k : {k : ℤ // k ≠ 0},
        Complex.Gamma (dyadicMellinPole k.1) * riemannZeta (dyadicMellinPole k.1) /
          Complex.Gamma ((dyadicMellinPole k.1 - 1) / 2) *
          (((a : ℂ) + 4) ^ (-dyadicMellinPole k.1 / 2) *
            (n : ℂ) ^ (dyadicMellinPole k.1 / 2))) =
      (Real.sqrt ((a : ℝ) + 4) : ℂ) *
        (registerPeriodicPsi (Real.logb 4 ((n : ℝ) / ((a : ℝ) + 4))) : ℂ) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  rw [registerPeriodicPsi_coe_eq_tsum, Real.sqrt_mul Real.pi_pos.le,
    show ((4 * (Real.sqrt Real.pi * Real.sqrt A) / Real.log 2 : ℝ) : ℂ) =
      (Real.sqrt A : ℂ) * ((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) by push_cast; ring,
    mul_assoc]
  congr 2
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hcastA : ((a : ℂ) + 4) = (A : ℂ) := by dsimp [A]; push_cast; rfl
  have hA_neC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hn_neC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogA : Complex.log (A : ℂ) = (Real.log A : ℂ) := (Complex.ofReal_log hA_pos.le).symm
  have hlogn : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  rw [hcastA, Complex.cpow_def_of_ne_zero hA_neC, hlogA,
    Complex.cpow_def_of_ne_zero hn_neC, hlogn, ← Complex.exp_add]
  congr 1
  rw [dyadicMellinPole_def, ← Real.log_div_log, hlog4, Real.log_div hn_pos.ne' hA_pos.ne']
  have hl2C : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
  push_cast; field_simp [hl2C]; ring

/-- Disproof of the literal `main.tex:628` asymptotic (`Erratum 2`): for every `a : ℕ`,
`ubAverageRegister a n - prodingerLine628Term a n` does **not** tend to `0` as `n → ∞`. -/
theorem not_tendsto_sub_prodingerLine628_zero (a : ℕ) :
    ¬ Tendsto (fun n : ℕ ↦ ubAverageRegister a n - prodingerLine628Term a n) atTop (𝓝 0) := by
  intro hbad
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hcoef_pos : 0 < 1 + Real.sqrt A := by positivity
  have hdiff := hbad.sub (ubAverageRegister_asymptotic a)
  rw [sub_zero] at hdiff
  have hpsi_zero : Tendsto
      (fun n : ℕ ↦ registerPeriodicPsi (Real.logb 4 ((n : ℝ) / A))) atTop (𝓝 0) := by
    have hdiv := hdiff.div_const (1 + Real.sqrt A)
    rw [zero_div] at hdiv
    refine hdiv.congr fun n ↦ ?_
    have hsub : (ubAverageRegister a n - prodingerLine628Term a n) -
        (ubAverageRegister a n - ubRegisterMainTerm a n) =
        (1 + Real.sqrt A) * registerPeriodicPsi (Real.logb 4 ((n : ℝ) / A)) := by
      rw [ubRegisterMainTerm_def, prodingerLine628Term]; dsimp [A]; ring
    rw [hsub, mul_div_cancel_left₀ _ hcoef_pos.ne']
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, registerPeriodicPsi x₀ ≠ 0 := by
    obtain ⟨x₁, x₂, hne⟩ := registerPeriodicPsi_nonconstant
    by_cases h1 : registerPeriodicPsi x₁ = 0
    · exact ⟨x₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨x₁, h1⟩
  set ε₀ : ℝ := |registerPeriodicPsi x₀| / 2
  have hε₀_pos : 0 < ε₀ := half_pos (abs_pos.mpr hx₀)
  obtain ⟨δ, hδ_pos, hcont⟩ := Metric.continuousAt_iff.mp
    (continuous_registerPeriodicPsi.continuousAt (x := x₀)) ε₀ hε₀_pos
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpsi_zero ε₀ hε₀_pos
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpow4 : Tendsto (fun M : ℕ ↦ A * (4 : ℝ) ^ (x₀ + (M : ℝ))) atTop atTop := by
    have hp : Tendsto (fun M : ℕ ↦ (4 : ℝ) ^ M) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hmul := Tendsto.const_mul_atTop
      (mul_pos hA_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) x₀)) hp
    refine hmul.congr fun M ↦ ?_
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, mul_assoc]
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hpow4
    (max 1 (max (N₀ : ℝ) (2 / (δ * Real.log 4))))).exists
  set X : ℝ := A * (4 : ℝ) ^ (x₀ + (M : ℝ))
  have hX_ge1 : 1 ≤ X := (le_max_left _ _).trans hM
  have hX_pos : 0 < X := zero_lt_one.trans_le hX_ge1
  have hX_N₀ : (N₀ : ℝ) ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hX_δ : 2 / (δ * Real.log 4) ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  set n : ℕ := Nat.ceil X
  have hn_ge_X : X ≤ (n : ℝ) := Nat.le_ceil X
  have hn_lt : (n : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_pos.le
  have hn_pos : (0 : ℝ) < n := hX_pos.trans_le hn_ge_X
  have hn_N₀ : N₀ ≤ n := by exact_mod_cast hX_N₀.trans hn_ge_X
  have hsmall := hN₀ n hn_N₀
  rw [Real.dist_eq, sub_zero] at hsmall
  have hper_nat : ∀ (y : ℝ) (k : ℕ),
      registerPeriodicPsi (y + (k : ℝ)) = registerPeriodicPsi y := by
    intro y k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, registerPeriodicPsi_add_one, ih]
  set y : ℝ := Real.logb 4 ((n : ℝ) / A) - (M : ℝ)
  have hy_eq : registerPeriodicPsi (Real.logb 4 ((n : ℝ) / A)) = registerPeriodicPsi y := by
    have h1 := hper_nat y M
    dsimp [y] at h1
    rwa [sub_add_cancel] at h1
  have hy_dist : |y - x₀| < δ := by
    have hy_sub : y - x₀ = Real.log ((n : ℝ) / X) / Real.log 4 := by
      dsimp [y, X]
      rw [Real.logb, Real.log_div hn_pos.ne' hA_pos.ne',
        Real.log_div hn_pos.ne' hX_pos.ne',
        Real.log_mul hA_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow (by norm_num)]
      field_simp [hlog4_pos.ne']; ring
    have hrat_ge1 : 1 ≤ (n : ℝ) / X := (one_le_div hX_pos).mpr hn_ge_X
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / X) := Real.log_nonneg hrat_ge1
    have hlog_le : Real.log ((n : ℝ) / X) ≤ 1 / X := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hX_pos)
      have h2 : (n : ℝ) / X - 1 < 1 / X := by
        rw [div_sub_one hX_pos.ne', div_lt_div_iff_of_pos_right hX_pos]
        linarith
      linarith
    have hinv_le : 1 / X ≤ δ * Real.log 4 / 2 := by
      have h1 := (div_le_iff₀ (by positivity : 0 < δ * Real.log 4)).mp hX_δ
      rw [div_le_iff₀ hX_pos, div_mul_eq_mul_div, le_div_iff₀ zero_lt_two]
      linarith
    rw [hy_sub, abs_of_nonneg (div_nonneg hlog_nn hlog4_pos.le), div_lt_iff₀ hlog4_pos]
    have hhalf : δ * Real.log 4 / 2 < δ * Real.log 4 := half_lt_self (by positivity)
    linarith
  have hnear := hcont (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at hnear
  have hbig : ε₀ < |registerPeriodicPsi y| := by
    have htri := abs_sub_abs_le_abs_sub (registerPeriodicPsi x₀) (registerPeriodicPsi y)
    rw [abs_sub_comm] at htri
    dsimp [ε₀] at hnear ⊢
    linarith
  rw [hy_eq] at hsmall
  linarith

end Papers.arxiv_2106_14782
