module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad Latifi Jebelli, "Lattice
   models and super telescoping formula", arXiv:2108.07770 (v2),
   https://arxiv.org/abs/2108.07770. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07770.SuperTelescoping
public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Gaussian Free Field Measure and Intermediate Sequence Moments

Formalizes the multi-index calculus and Gaussian free field (GFF) moment calculations in
Appendix I of `main.tex` (`arXiv:2108.07770v2`):

* Multi-index notation $p!$, $|p|$, $\deg(p)$, and finite degree classes (`main.tex:776`).
* Radial polar-coordinate angular vanishing lemma `integral_radial_mul_pow_mul_conj_pow`.
* Complex Gaussian coordinate measure `complexGaussianCoord` and GFF infinite product measure
  $d\nu_\beta$ (`gffMeasure`, `main.tex:861-879`, Equation `\ref{eq:dnu_dist}` and
  `\ref{eq:fn_moments}`).
* Formal exponential series $e^{-f(z)} = 1 + \sum_{n=1}^\infty x_n z^n$ and
  $e^{f(z)} = 1 + \sum_{n=1}^\infty y_n z^n$, multi-index moment formula (`eq:xn_moments`,
  `eq:xn_moments_short`), and variance identity
  $E[x_n x_n^*] = \binom{\beta^{-1} + n - 1}{n}$ (`main.tex:882-925`).

## Main declarations

* `Papers.arxiv_2108_07770.multiFactorial`, `Papers.arxiv_2108_07770.multiAbs`,
  `Papers.arxiv_2108_07770.multiDeg`, `Papers.arxiv_2108_07770.seqPow`,
  `Papers.arxiv_2108_07770.degClass`
* `Papers.arxiv_2108_07770.integral_radial_mul_pow_mul_conj_pow`
* `Papers.arxiv_2108_07770.complexGaussianCoord`, `Papers.arxiv_2108_07770.gffMeasure`,
  `Papers.arxiv_2108_07770.integral_gffMeasure_seqPow_mul_conj`,
  `Papers.arxiv_2108_07770.integral_gffMeasure_seqPow_mul_conj_ne_witness`
* `Papers.arxiv_2108_07770.fSeries`, `Papers.arxiv_2108_07770.xSeq`,
  `Papers.arxiv_2108_07770.ySeq`, `Papers.arxiv_2108_07770.ySeq_eq_sum_degClass`,
  `Papers.arxiv_2108_07770.integral_xSeq_seqPow_mul_conj`,
  `Papers.arxiv_2108_07770.integral_xSeq_mul_conj_self`

## Source correspondence

* `main.tex:776`: `multiFactorial`, `multiAbs`, `multiDeg`, `seqPow`.
* `main.tex:861-880` (`eq:dnu_dist`, `eq:fn_moments`): `complexGaussianCoord`, `gffMeasure`,
  `complexGaussianCoord_eq_withDensity`, `integral_gffMeasure_seqPow_mul_conj`.
* `main.tex:882-925` (`eq:xn_moments`, `eq:xn_moments_short`): `fSeries`, `xSeq`, `ySeq`,
  `ySeq_eq_sum_degClass`, `measurePreserving_neg_gffMeasure`, `integral_xSeq_seqPow_mul_conj`,
  `integral_xSeq_seqPow_mul_conj_poly`, `integral_xSeq_mul_conj_self`.

## Formalization Notes

At `main.tex:878` (`eq:fn_moments`), the right-hand side omits the Kronecker delta factor
$\delta_{p, q}$ (writing $\prod_{n \ge 1} \frac{p(n)!}{(n\beta)^{p(n)}}$ without specifying
$p = q$); when $p \ne q$ the expectation vanishes (`integral_gffMeasure_seqPow_mul_conj_ne_witness`
at $p = \delta_1, q = 0$). Also at `main.tex:916` (`eq:xn_moments_short`), the lower index $k = 1$
omits $k = 0$ for $p = q = 0$ (when $p = q = 0$, $E[1] = 1 = \beta^0$).
-/

public section

namespace Papers.arxiv_2108_07770

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

/-! ### Section 1: Multi-index Notation and Degree Classes (`main.tex:776`) -/

/-- Finite set of positive integers `1, ..., n` in `ℕ+`. -/
@[expose] def pnatRange (n : ℕ) : Finset ℕ+ :=
  (Finset.range n).map ⟨Nat.succPNat, fun _ _ h ↦ Nat.succ_inj.mp (congrArg PNat.val h)⟩

/-- Definitional unfolding of `pnatRange`. -/
theorem pnatRange_def (n : ℕ) :
    pnatRange n =
      (Finset.range n).map ⟨Nat.succPNat, fun _ _ h ↦ Nat.succ_inj.mp (congrArg PNat.val h)⟩ :=
  rfl

@[simp]
theorem mem_pnatRange_iff {n : ℕ} {j : ℕ+} : j ∈ pnatRange n ↔ (j : ℕ) ≤ n := by
  rw [pnatRange_def, Finset.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  · intro hjn
    refine ⟨(j : ℕ) - 1, Finset.mem_range.mpr (by have hj := j.pos; omega), ?_⟩
    apply PNat.coe_injective
    have hj := j.pos
    change ((j : ℕ) - 1) + 1 = (j : ℕ)
    omega

/-- Multi-index factorial $p! = \prod_{j \ge 1} p(j)!$ (`main.tex:776`). -/
@[expose] def multiFactorial (p : ℕ+ →₀ ℕ) : ℕ :=
  p.prod fun _ k ↦ k.factorial

/-- Definitional unfolding of `multiFactorial`. -/
theorem multiFactorial_def (p : ℕ+ →₀ ℕ) :
    multiFactorial p = p.prod fun _ k ↦ k.factorial := rfl

@[simp]
theorem multiFactorial_zero : multiFactorial 0 = 1 := by simp [multiFactorial_def]

@[simp]
theorem multiFactorial_single (j : ℕ+) (k : ℕ) :
    multiFactorial (Finsupp.single j k) = k.factorial := by
  rw [multiFactorial_def]
  exact Finsupp.prod_single_index (Nat.factorial_zero)

theorem multiFactorial_pos (p : ℕ+ →₀ ℕ) : 0 < multiFactorial p := by
  rw [multiFactorial_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

theorem multiFactorial_eq_prod_of_subset {p : ℕ+ →₀ ℕ} {s : Finset ℕ+} (hs : p.support ⊆ s) :
    multiFactorial p = ∏ j ∈ s, (p j).factorial := by
  rw [multiFactorial_def]
  exact Finsupp.prod_of_support_subset p hs _ (fun _ _ ↦ Nat.factorial_zero)

/-- Multi-index weight $|p| = \sum_{j \ge 1} p(j)$ (`main.tex:776`). -/
@[expose] def multiAbs (p : ℕ+ →₀ ℕ) : ℕ :=
  p.sum fun _ k ↦ k

/-- Definitional unfolding of `multiAbs`. -/
theorem multiAbs_def (p : ℕ+ →₀ ℕ) : multiAbs p = p.sum fun _ k ↦ k := rfl

@[simp] theorem multiAbs_zero : multiAbs 0 = 0 := by simp [multiAbs_def]

@[simp]
theorem multiAbs_single (j : ℕ+) (k : ℕ) : multiAbs (Finsupp.single j k) = k := by
  rw [multiAbs_def]; exact Finsupp.sum_single_index rfl

theorem multiAbs_add (p q : ℕ+ →₀ ℕ) : multiAbs (p + q) = multiAbs p + multiAbs q := by
  simp only [multiAbs_def]
  exact Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

/-- Multi-index degree $\mathrm{deg}(p) = \sum_{j \ge 1} j p(j)$ (`main.tex:776`). -/
@[expose] def multiDeg (p : ℕ+ →₀ ℕ) : ℕ :=
  p.sum fun j k ↦ (j : ℕ) * k

/-- Definitional unfolding of `multiDeg`. -/
theorem multiDeg_def (p : ℕ+ →₀ ℕ) : multiDeg p = p.sum fun j k ↦ (j : ℕ) * k := rfl

@[simp] theorem multiDeg_zero : multiDeg 0 = 0 := by simp [multiDeg_def]

@[simp]
theorem multiDeg_single (j : ℕ+) (k : ℕ) :
    multiDeg (Finsupp.single j k) = (j : ℕ) * k := by
  rw [multiDeg_def]; exact Finsupp.sum_single_index (mul_zero _)

theorem multiDeg_add (p q : ℕ+ →₀ ℕ) : multiDeg (p + q) = multiDeg p + multiDeg q := by
  simp only [multiDeg_def]
  exact Finsupp.sum_add_index (fun _ _ ↦ mul_zero _) (fun _ _ _ _ ↦ mul_add _ _ _)

theorem multiAbs_le_multiDeg (p : ℕ+ →₀ ℕ) : multiAbs p ≤ multiDeg p := by
  rw [multiAbs_def, multiDeg_def, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact Nat.le_mul_of_pos_left (p j) j.2

/-- Multi-index monomial $f^p = \prod_{j \ge 1} f(j)^{p(j)}$ (`main.tex:878, 898`). -/
@[expose] def seqPow (f : ℕ+ → ℂ) (p : ℕ+ →₀ ℕ) : ℂ :=
  p.prod fun j k ↦ f j ^ k

/-- Definitional unfolding of `seqPow`. -/
theorem seqPow_def (f : ℕ+ → ℂ) (p : ℕ+ →₀ ℕ) : seqPow f p = p.prod fun j k ↦ f j ^ k := rfl

@[simp] theorem seqPow_zero (f : ℕ+ → ℂ) : seqPow f 0 = 1 := by simp [seqPow_def]

@[simp]
theorem seqPow_single (f : ℕ+ → ℂ) (j : ℕ+) (k : ℕ) :
    seqPow f (Finsupp.single j k) = f j ^ k := by
  rw [seqPow_def]; exact Finsupp.prod_single_index (pow_zero _)

theorem seqPow_add (f : ℕ+ → ℂ) (p q : ℕ+ →₀ ℕ) :
    seqPow f (p + q) = seqPow f p * seqPow f q := by
  rw [seqPow_def, seqPow_def, seqPow_def]
  exact Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)

theorem seqPow_neg (f : ℕ+ → ℂ) (p : ℕ+ →₀ ℕ) :
    seqPow (-f) p = (-1 : ℂ) ^ multiAbs p * seqPow f p := by
  rw [seqPow_def, seqPow_def, multiAbs_def, Finsupp.prod, Finsupp.prod, Finsupp.sum]
  have h1 : (-1 : ℂ) ^ (∑ j ∈ p.support, p j) = ∏ j ∈ p.support, (-1 : ℂ) ^ p j := by
    induction p.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, pow_add, ih, Finset.prod_insert ha]
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Pi.neg_apply, neg_eq_neg_one_mul, mul_pow]

theorem seqPow_eq_prod_of_subset (f : ℕ+ → ℂ) {p : ℕ+ →₀ ℕ} {s : Finset ℕ+} (hs : p.support ⊆ s) :
    seqPow f p = ∏ j ∈ s, f j ^ p j := by
  rw [seqPow_def]
  exact Finsupp.prod_of_support_subset p hs _ (fun _ _ ↦ pow_zero _)

/-- Restriction of `g : ℕ+ → ℕ` to `s : Finset ℕ+` as a finitely supported multi-index. -/
@[expose] noncomputable def ofPiFinset (s : Finset ℕ+) (g : ℕ+ → ℕ) : ℕ+ →₀ ℕ :=
  Finsupp.onFinset s (fun j ↦ if j ∈ s then g j else 0) fun j hj ↦ by
    by_contra hnot
    exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)

@[simp]
lemma ofPiFinset_apply (s : Finset ℕ+) (g : ℕ+ → ℕ) (j : ℕ+) :
    ofPiFinset s g j = if j ∈ s then g j else 0 := rfl

/-- Finite set of all multi-indices $J : \mathbb{N}^+ \to_0 \mathbb{N}$ of degree `n`. -/
@[expose] noncomputable def degClass (n : ℕ) : Finset (ℕ+ →₀ ℕ) :=
  ((Finset.range (n + 1)).biUnion fun d ↦
    (Finset.piAntidiag (pnatRange n) d).image (ofPiFinset (pnatRange n))).filter
    fun J ↦ multiDeg J = n

/-- Definitional unfolding of `degClass`. -/
theorem degClass_def (n : ℕ) :
    degClass n = ((Finset.range (n + 1)).biUnion fun d ↦
      (Finset.piAntidiag (pnatRange n) d).image (ofPiFinset (pnatRange n))).filter
      fun J ↦ multiDeg J = n := rfl

@[simp]
theorem mem_degClass_iff {n : ℕ} {J : ℕ+ →₀ ℕ} :
    J ∈ degClass n ↔ multiDeg J = n := by
  classical
  rw [degClass_def, Finset.mem_filter]
  constructor
  · exact And.right
  · intro hdeg
    have hsub : J.support ⊆ pnatRange n := fun j hj ↦ by
      rw [mem_pnatRange_iff]
      have hpos : 1 ≤ J j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hterm : (j : ℕ) * J j ≤ multiDeg J :=
        Finset.single_le_sum (fun (i : ℕ+) _ ↦ Nat.zero_le ((i : ℕ) * J i)) hj
      nlinarith
    refine ⟨Finset.mem_biUnion.mpr ⟨multiAbs J, ?_, Finset.mem_image.mpr ⟨J, ?_, ?_⟩⟩, hdeg⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le ((multiAbs_le_multiDeg J).trans hdeg.le)
    · rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun j hj ↦ hsub (Finsupp.mem_support_iff.mpr hj)⟩
      rw [multiAbs_def, Finsupp.sum]
      exact (Finset.sum_subset hsub (fun j _ hjnot ↦ Finsupp.notMem_support_iff.mp hjnot)).symm
    · ext j
      simp only [ofPiFinset_apply, mem_pnatRange_iff]
      split_ifs with hj
      · rfl
      · by_contra hne
        exact hj (mem_pnatRange_iff.mp (hsub (Finsupp.mem_support_iff.mpr (Ne.symm hne))))

theorem support_subset_pnatRange_of_mem_degClass {n : ℕ} {J : ℕ+ →₀ ℕ} (hJ : J ∈ degClass n) :
    J.support ⊆ pnatRange n := by
  intro j hj
  rw [mem_pnatRange_iff]
  have hdeg := mem_degClass_iff.mp hJ
  have hpos : 1 ≤ J j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hterm : (j : ℕ) * J j ≤ multiDeg J :=
    Finset.single_le_sum (fun (i : ℕ+) _ ↦ Nat.zero_le ((i : ℕ) * J i)) hj
  nlinarith

/-! ### Section 2: Polar-Coordinate Radial Vanishing & GFF Measure (`main.tex:861-880`) -/

private lemma integral_exp_int_mul_I {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in -π..π, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
  let c : ℂ := (k : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  let F : ℝ → ℂ := fun θ ↦ c⁻¹ * Complex.exp (c * (θ : ℂ))
  have hF : ∀ θ ∈ Set.uIcc (-π) π,
      HasDerivAt F (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
    have hexp := hlin.cexp.const_mul c⁻¹
    convert hexp using 1
    dsimp only [c]
    rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    ring_nf
  have hcont : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      volume (-π) π :=
    ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousOn
      ).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
  have hper : Complex.exp (c * (π : ℂ)) = Complex.exp (c * ((-π : ℝ) : ℂ)) := by
    rw [show c * (π : ℂ) = c * ((-π : ℝ) : ℂ) + k * (2 * π * Complex.I) by
      simp only [c, Complex.ofReal_neg]; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  simp [F, hper]

private lemma polarCoord_symm_pow_mul_conj_pow {r θ : ℝ} (_hr : 0 < r) (a b : ℕ) :
    let z := Complex.polarCoord.symm (r, θ)
    z ^ a * (starRingEnd ℂ z) ^ b =
      ((r ^ (a + b) : ℝ) : ℂ) * Complex.exp (((a : ℤ) - (b : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
  dsimp only
  have hz : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  have hconj : starRingEnd ℂ (Complex.polarCoord.symm (r, θ)) =
      (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  rw [hconj, hz, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  · push_cast; rfl
  · congr 1
    push_cast
    ring

/-- **Radial symmetry vanishing**: for any radial weight `w : ℝ → ℝ` on `ℂ` such that
`z ↦ (w ‖z‖ : ℂ) * z^a * conj(z)^b` is Lebesgue integrable and `a ≠ b`, its integral over `ℂ`
is `0`. -/
theorem integral_radial_mul_pow_mul_conj_pow {w : ℝ → ℝ} {a b : ℕ} (hab : a ≠ b)
    (hint : Integrable (fun z : ℂ ↦ (w ‖z‖ : ℂ) * (z ^ a * (starRingEnd ℂ z) ^ b)) volume) :
    ∫ z : ℂ, (w ‖z‖ : ℂ) * (z ^ a * (starRingEnd ℂ z) ^ b) = 0 := by
  have hp := hint.comp_complexPolarCoord_symm
  rw [← Complex.integral_comp_polarCoord_symm]
  rw [_root_.polarCoord_target, Measure.volume_eq_prod] at hp ⊢
  rw [setIntegral_prod _ hp]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
  have hr_pos : 0 < r := Set.mem_Ioi.mp hr
  have hθ : (fun θ : ℝ ↦ r • ((w ‖Complex.polarCoord.symm (r, θ)‖ : ℂ) *
      (Complex.polarCoord.symm (r, θ) ^ a *
        (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ b))) =
      fun θ : ℝ ↦ ((r * w r * r ^ (a + b) : ℝ) : ℂ) *
        Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    ext θ
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos, polarCoord_symm_pow_mul_conj_pow hr_pos,
      Complex.real_smul]
    push_cast; ring
  have hk : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
  rw [hθ, MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    integral_exp_int_mul_I hk, mul_zero]

private lemma sqrt_image_Ioi : Real.sqrt '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioi]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Real.sqrt_pos.mpr hu,
    fun hx ↦ ⟨x ^ 2, sq_pos_of_pos hx, Real.sqrt_sq hx.le⟩⟩

private lemma sqrt_injOn_Ioi : Set.InjOn Real.sqrt (Set.Ioi (0 : ℝ)) := fun x hx y hy h ↦ by
  have h2 := congrArg (· ^ 2) h
  rwa [Real.sq_sqrt (Set.mem_Ioi.mp hx).le, Real.sq_sqrt (Set.mem_Ioi.mp hy).le] at h2

private lemma hasDerivWithinAt_sqrt_Ioi {u : ℝ} (hu : u ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt Real.sqrt ((2 * √u)⁻¹) (Set.Ioi 0) u := by
  simpa only [one_div] using (Real.hasDerivAt_sqrt (Set.mem_Ioi.mp hu).ne').hasDerivWithinAt

/-- Radial Lebesgue integral over `ℂ` of a function of `‖z‖ ^ 2`:
$\int_{\mathbb{C}} \varphi(|z|^2)\,d\lambda(z) = \pi \int_0^\infty \varphi(u)\,du$. -/
theorem lintegral_radial_sq_eq {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z : ℂ, φ (‖z‖ ^ 2) = ENNReal.ofReal π * ∫⁻ u in Set.Ioi (0 : ℝ), φ u := by
  rw [← Complex.lintegral_comp_polarCoord_symm, _root_.polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  simp_rw [smul_eq_mul]
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal r * φ (r ^ 2)
  have hg : Measurable g :=
    measurable_id.ennreal_ofReal.mul (hφ.comp (measurable_id.pow_const 2))
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * φ (‖Complex.polarCoord.symm p‖ ^ 2)) := by
    simp_rw [Complex.norm_polarCoord_symm, sq_abs]
    exact measurable_fst.ennreal_ofReal.mul (hφ.comp (measurable_fst.pow_const 2))
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hr_eq : Set.EqOn (fun r ↦ ∫⁻ θ in Set.Ioo (-π) π,
      ENNReal.ofReal r * φ (‖Complex.polarCoord.symm (r, θ)‖ ^ 2))
      (fun r ↦ ENNReal.ofReal (2 * π) * g r) (Set.Ioi 0) := fun r hr ↦ by
    dsimp only [g]
    have hconst : ∀ θ ∈ Set.Ioo (-π) π,
        ENNReal.ofReal r * φ (‖Complex.polarCoord.symm (r, θ)‖ ^ 2) =
          ENNReal.ofReal r * φ (r ^ 2) := fun θ _ ↦ by
      rw [Complex.norm_polarCoord_symm, abs_of_pos (Set.mem_Ioi.mp hr)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hconst, setLIntegral_const, Real.volume_Ioo,
      show π - -π = 2 * π by ring, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hr_eq, lintegral_const_mul _ hg]
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi (fun u hu ↦ hasDerivWithinAt_sqrt_Ioi hu) sqrt_injOn_Ioi g
  rw [sqrt_image_Ioi] at hsub
  rw [hsub]
  have hu_eq : Set.EqOn (fun u : ℝ ↦ ENNReal.ofReal |(2 * √u)⁻¹| * g √u)
      (fun u : ℝ ↦ ENNReal.ofReal (2⁻¹ : ℝ) * φ u) (Set.Ioi 0) := fun u hu ↦ by
    dsimp only [g]
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hsq : 0 < √u := Real.sqrt_pos.mpr hu_pos
    rw [abs_of_pos (inv_pos.mpr (by positivity)), Real.sq_sqrt hu_pos.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
    congr 2; field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hu_eq,
    lintegral_const_mul _ hφ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- Radial integrability equivalence over `ℂ` for functions of `‖z‖ ^ 2`. -/
theorem integrable_radial_sq_iff {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    Integrable (fun z : ℂ ↦ f (‖z‖ ^ 2)) volume ↔ IntegrableOn f (Set.Ioi (0 : ℝ)) := by
  have hf_c : StronglyMeasurable (fun z : ℂ ↦ f (‖z‖ ^ 2)) :=
    hf.comp_measurable (by fun_prop)
  have hl : (∫⁻ z : ℂ, ‖f (‖z‖ ^ 2)‖ₑ) =
      ENNReal.ofReal π * ∫⁻ u in Set.Ioi (0 : ℝ), ‖f u‖ₑ :=
    lintegral_radial_sq_eq hf.eNorm
  simp only [Integrable, IntegrableOn, HasFiniteIntegral, hl]
  refine ⟨fun ⟨_, hfin⟩ ↦ ⟨hf.aestronglyMeasurable.restrict, ?_⟩,
    fun ⟨_, hfin⟩ ↦ ⟨hf_c.aestronglyMeasurable, ?_⟩⟩
  · have hpi_pos : (0 : ℝ≥0∞) < ENNReal.ofReal π := ENNReal.ofReal_pos.mpr Real.pi_pos
    by_contra htop
    have htop' : ∫⁻ u in Set.Ioi (0 : ℝ), ‖f u‖ₑ = ∞ := by simpa [lt_top_iff_ne_top] using htop
    rw [htop', ENNReal.mul_top hpi_pos.ne'] at hfin
    exact lt_irrefl ∞ hfin
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- Radial Bochner integral over `ℂ` of a function of `‖z‖ ^ 2`:
$\int_{\mathbb{C}} f(|z|^2)\,d\lambda(z) = \pi \int_0^\infty f(u)\,du$. -/
theorem integral_radial_sq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : StronglyMeasurable f) :
    ∫ z : ℂ, f (‖z‖ ^ 2) = π • ∫ u in Set.Ioi (0 : ℝ), f u := by
  by_cases hint : IntegrableOn f (Set.Ioi (0 : ℝ))
  · have hintC : Integrable (fun z : ℂ ↦ f (‖z‖ ^ 2)) volume :=
      (integrable_radial_sq_iff hf).mpr hint
    have hp := hintC.comp_complexPolarCoord_symm
    rw [← Complex.integral_comp_polarCoord_symm (fun z : ℂ ↦ f (‖z‖ ^ 2))]
    rw [_root_.polarCoord_target, Measure.volume_eq_prod] at hp ⊢
    rw [IntegrableOn, ← Measure.prod_restrict] at hp
    rw [← Measure.prod_restrict, integral_prod _ hp]
    have hr_eq : Set.EqOn (fun r : ℝ ↦ ∫ θ in Set.Ioo (-π) π,
        r • f (‖Complex.polarCoord.symm (r, θ)‖ ^ 2))
        (fun r : ℝ ↦ (2 * π) • (r • f (r ^ 2))) (Set.Ioi 0) := fun r hr ↦ by
      dsimp only
      have hr_pos : 0 < r := Set.mem_Ioi.mp hr
      have hconst : Set.EqOn (fun θ : ℝ ↦ r • f (‖Complex.polarCoord.symm (r, θ)‖ ^ 2))
          (fun _ ↦ r • f (r ^ 2)) (Set.Ioo (-π) π) := fun θ _ ↦ by
        dsimp only; rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
      rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, Measure.real_def,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
        show π - -π = 2 * π by ring]
    rw [setIntegral_congr_fun measurableSet_Ioi hr_eq, integral_smul]
    have hsub := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
      measurableSet_Ioi (fun u hu ↦ hasDerivWithinAt_sqrt_Ioi hu) sqrt_injOn_Ioi
      (fun r ↦ r • f (r ^ 2))
    rw [sqrt_image_Ioi] at hsub
    rw [hsub]
    have hu_eq : Set.EqOn (fun u : ℝ ↦ |(2 * √u)⁻¹| • (√u • f (√u ^ 2)))
        (fun u : ℝ ↦ (2⁻¹ : ℝ) • f u) (Set.Ioi 0) := fun u hu ↦ by
      dsimp only
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hsq : 0 < √u := Real.sqrt_pos.mpr hu_pos
      rw [abs_of_pos (inv_pos.mpr (by positivity)), Real.sq_sqrt hu_pos.le, smul_smul]
      congr 1; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hu_eq, integral_smul, smul_smul]
    congr 1; ring
  · have hnotC : ¬ Integrable (fun z : ℂ ↦ f (‖z‖ ^ 2)) volume :=
      fun h ↦ hint ((integrable_radial_sq_iff hf).mp h)
    rw [integral_undef hnotC, integral_undef hint, smul_zero]

/-- Single-coordinate complex Gaussian distribution $(c / \pi) e^{-c |z|^2}\,d\lambda(z)$ for
$c > 0$, defined as the pushforward of `stdComplexGaussianMeasure` by $z \mapsto (\sqrt{c})^{-1} z$.
-/
@[expose] noncomputable def complexGaussianCoord (c : ℝ) : Measure ℂ :=
  stdComplexGaussianMeasure.map (fun z : ℂ ↦ ((√c)⁻¹ : ℝ) • z)

/-- Definitional unfolding of `complexGaussianCoord`. -/
theorem complexGaussianCoord_def (c : ℝ) :
    complexGaussianCoord c = stdComplexGaussianMeasure.map (fun z : ℂ ↦ ((√c)⁻¹ : ℝ) • z) := rfl

instance isProbabilityMeasure_complexGaussianCoord (c : ℝ) :
    IsProbabilityMeasure (complexGaussianCoord c) := by
  rw [complexGaussianCoord_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma measurableEquivRealProd_smul (a : ℝ) (z : ℂ) :
    Complex.measurableEquivRealProd (a • z) =
      Prod.map (a * ·) (a * ·) (Complex.measurableEquivRealProd z) := by
  ext <;> simp

private lemma prod_map_prod_eq {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] (μ₁ : Measure α₁) (μ₂ : Measure α₂)
    [SFinite μ₂] {f : α₁ → β₁} {g : α₂ → β₂} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (μ₁.prod μ₂).map (Prod.map f g) = (μ₁.map f).prod (μ₂.map g) := by
  symm
  exact Measure.prod_eq fun s t hs ht ↦ by
    rw [Measure.map_apply (hf.prodMap hg) (hs.prod ht), Measure.map_apply hf hs,
      Measure.map_apply hg ht]
    have hpre : Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by
      ext p; simp [Prod.map]
    rw [hpre, Measure.prod_prod]

private lemma map_withDensity_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (he : MeasurePreserving e μ ν) (f : β → ℝ≥0∞) :
    (μ.withDensity (f ∘ e)).map e = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  simp only [Function.comp_def]
  exact he.setLIntegral_comp_preimage_emb e.measurableEmbedding f s

/-- Explicit Lebesgue-density presentation of `complexGaussianCoord c` for $c > 0$
(`main.tex:864`, `eq:dnu_dist`):
$d(\mathrm{complexGaussianCoord}\;c)(z) = \frac{c}{\pi} e^{-c |z|^2}\,d\lambda(z)$. -/
theorem complexGaussianCoord_eq_withDensity {c : ℝ} (hc : 0 < c) :
    complexGaussianCoord c =
      volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((c / π) * Real.exp (-c * ‖z‖ ^ 2)) := by
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd
  have he : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  apply e.measurableEmbedding.map_injective
  have hmap_lhs : (complexGaussianCoord c).map e =
      ((stdComplexGaussianMeasure.map e).map (Prod.map ((√c)⁻¹ * ·) ((√c)⁻¹ * ·))) := by
    rw [complexGaussianCoord_def, Measure.map_map e.measurable (by fun_prop),
      Measure.map_map (by fun_prop) e.measurable]
    congr 1; funext z; exact measurableEquivRealProd_smul _ z
  have hreim : stdComplexGaussianMeasure.map e =
      (gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
    rw [show ⇑e = fun z : ℂ ↦ (z.re, z.im) from rfl]
    exact map_re_im_stdComplexGaussianMeasure
  have hv_pos : 0 < (2 * c)⁻¹ := by positivity
  let v : ℝ≥0 := ⟨(2 * c)⁻¹, hv_pos.le⟩
  have hv_coe : (v : ℝ) = (2 * c)⁻¹ := rfl
  have hv_ne : v ≠ 0 := Subtype.ext_iff.not.mpr hv_pos.ne'
  have hvar : NNReal.mk (((√c)⁻¹) ^ 2) (sq_nonneg _) * (2⁻¹ : ℝ≥0) = v := by
    ext
    change (((√c)⁻¹) ^ 2) * (2⁻¹ : ℝ) = (v : ℝ)
    rw [hv_coe, inv_pow, Real.sq_sqrt hc.le]; ring
  rw [hmap_lhs, hreim, prod_map_prod_eq _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, mul_zero, hvar, gaussianReal_of_var_ne_zero _ hv_ne,
    prod_withDensity (measurable_gaussianPDF 0 v) (measurable_gaussianPDF 0 v)]
  have hdens : (fun z : ℂ ↦ ENNReal.ofReal ((c / π) * Real.exp (-c * ‖z‖ ^ 2))) =
      (fun p : ℝ × ℝ ↦ gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) ∘ e := by
    funext z
    simp only [Function.comp_def, gaussianPDF, e, Complex.measurableEquivRealProd_apply]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal, sub_zero, hv_coe]
    have hsqrt : √(2 * π * (2 * c)⁻¹) * √(2 * π * (2 * c)⁻¹) = π / c := by
      rw [Real.mul_self_sqrt (by positivity)]; field_simp
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [mul_mul_mul_comm, ← mul_inv, hsqrt, ← Real.exp_add, hnorm, inv_div]
    congr 2; field_simp; ring
  rw [hdens, ← Measure.volume_eq_prod]
  exact (map_withDensity_of_measurePreserving e he
    (fun p : ℝ × ℝ ↦ gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2)).symm

/-- Coordinate negation leaves `complexGaussianCoord c` invariant for every `c : ℝ`. -/
theorem complexGaussianCoord_map_neg (c : ℝ) :
    (complexGaussianCoord c).map (fun z : ℂ ↦ -z) = complexGaussianCoord c := by
  by_cases hc : 0 < c
  · rw [complexGaussianCoord_eq_withDensity hc]
    let eNeg : ℂ ≃ᵐ ℂ := (Homeomorph.neg ℂ).toMeasurableEquiv
    have heNeg : MeasurePreserving eNeg volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℂ)
    have hdens : (fun z : ℂ ↦ ENNReal.ofReal ((c / π) * Real.exp (-c * ‖z‖ ^ 2))) =
        (fun z : ℂ ↦ ENNReal.ofReal ((c / π) * Real.exp (-c * ‖z‖ ^ 2))) ∘ eNeg := by
      funext z; simp [eNeg]
    nth_rw 1 [hdens]
    exact map_withDensity_of_measurePreserving eNeg heNeg _
  · have hsqrt : √c = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hc)
    rw [complexGaussianCoord_def, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext z; simp [hsqrt]

private lemma complexGaussianCoord_integrable_norm_sq_pow (c : ℝ) (k : ℕ) :
    Integrable (fun z : ℂ ↦ (‖z‖ ^ 2) ^ k) (complexGaussianCoord c) := by
  rw [complexGaussianCoord_def]
  have hmeas : Measurable (fun z : ℂ ↦ (‖z‖ ^ 2) ^ k) := by fun_prop
  rw [integrable_map_measure hmeas.aestronglyMeasurable (by fun_prop)]
  have hscale : ((fun z : ℂ ↦ (‖z‖ ^ 2) ^ k) ∘ fun z : ℂ ↦ ((√c)⁻¹ : ℝ) • z) =
      fun z : ℂ ↦ (((√c)⁻¹ ^ 2) ^ k) * (‖z‖ ^ 2) ^ k := by
    funext z; dsimp only [Function.comp_def]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hscale]
  refine Integrable.const_mul ?_ _
  have hexp : Integrable (fun u : ℝ ↦ u ^ k) (expMeasure 1) :=
    TauCeti.Probability.integrable_pow_expMeasure one_pos k
  rw [← map_norm_sq_stdComplexGaussianMeasure, integrable_map_measure (by fun_prop) (by fun_prop)]
    at hexp
  exact hexp

/-- Every mixed monomial $z^a (\bar z)^b$ is integrable under `complexGaussianCoord c`. -/
theorem integrable_pow_mul_conj_pow_complexGaussianCoord (c : ℝ) (a b : ℕ) :
    Integrable (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) (complexGaussianCoord c) := by
  refine ((integrable_const (1 : ℝ)).add
    (complexGaussianCoord_integrable_norm_sq_pow c (a + b))).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · exact le_add_of_le_of_nonneg (pow_le_one₀ (norm_nonneg z) hz) (by positivity)
  · have hle : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    have hpow : ‖z‖ ^ (a + b) ≤ (‖z‖ ^ 2) ^ (a + b) :=
      pow_le_pow_left₀ (norm_nonneg z) hle (a + b)
    exact le_add_of_nonneg_of_le zero_le_one hpow

/-- Mixed moments of `complexGaussianCoord c` ($c > 0$):
$\int_{\mathbb{C}} z^a (\bar z)^b\,d\nu = \delta_{a,b} \frac{a!}{c^a}$ (`main.tex:875`). -/
theorem integral_pow_mul_conj_pow_complexGaussianCoord {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    ∫ z : ℂ, z ^ a * (starRingEnd ℂ z) ^ b ∂complexGaussianCoord c =
      if a = b then ((a.factorial : ℂ) / (c : ℂ) ^ a) else 0 := by
  split_ifs with hab
  · subst hab
    have heq : (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ a) =
        fun z : ℂ ↦ (((‖z‖ ^ 2) ^ a : ℝ) : ℂ) := by
      funext z
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
    rw [heq, complexGaussianCoord_def, integral_map (by fun_prop) (by fun_prop)]
    have hscale : (fun z : ℂ ↦ (((‖((√c)⁻¹ : ℝ) • z‖ ^ 2) ^ a : ℝ) : ℂ)) =
        fun z : ℂ ↦ ((c⁻¹ ^ a : ℝ) : ℂ) * (((‖z‖ ^ 2) ^ a : ℝ) : ℂ) := by
      funext z
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hc.le, mul_pow,
        Complex.ofReal_mul]
    rw [hscale, integral_const_mul, integral_complex_ofReal]
    have hexp : ∫ z : ℂ, (‖z‖ ^ 2) ^ a ∂stdComplexGaussianMeasure = (a.factorial : ℝ) := by
      have h := integral_map (μ := stdComplexGaussianMeasure) (φ := fun z : ℂ ↦ ‖z‖ ^ 2)
        (f := fun u : ℝ ↦ u ^ a) (by fun_prop) (by fun_prop)
      rw [map_norm_sq_stdComplexGaussianMeasure, TauCeti.Probability.integral_pow_expMeasure
        one_pos a, one_pow, div_one] at h
      exact h.symm
    rw [hexp, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_pow, div_eq_mul_inv, mul_comm]
  · rw [complexGaussianCoord_eq_withDensity hc, TauCeti.Probability.integral_withDensity_ofReal
      (by fun_prop) (ae_of_all _ fun z ↦ by positivity)]
    let w : ℝ → ℝ := fun r ↦ (c / π) * Real.exp (-c * r ^ 2)
    have hsimp : (fun z : ℂ ↦ ((c / π) * Real.exp (-c * ‖z‖ ^ 2)) •
        (z ^ a * (starRingEnd ℂ z) ^ b)) =
        fun z : ℂ ↦ (w ‖z‖ : ℂ) * (z ^ a * (starRingEnd ℂ z) ^ b) := by
      funext z; rw [Complex.real_smul]
    rw [hsimp]
    have hint : Integrable (fun z : ℂ ↦ (w ‖z‖ : ℂ) * (z ^ a * (starRingEnd ℂ z) ^ b)) volume := by
      have hi := integrable_pow_mul_conj_pow_complexGaussianCoord c a b
      rw [complexGaussianCoord_eq_withDensity hc,
        TauCeti.Probability.integrable_withDensity_ofReal_iff (by fun_prop)
          (ae_of_all _ fun z ↦ by positivity)] at hi
      simpa only [← hsimp] using hi
    exact integral_radial_mul_pow_mul_conj_pow hab hint

/-! ### Section 3: Gaussian Free Field Infinite Product Measure (`main.tex:861-880`) -/

/-- The Gaussian free field infinite product measure
$d\nu_\beta = \prod_{n=1}^\infty \frac{n\beta}{\pi} e^{-n\beta |f_n|^2}\,d\lambda(f_n)$
(`main.tex:864`, `\ref{eq:dnu_dist}`). -/
noncomputable def gffMeasure (β : ℝ) : Measure (ℕ+ → ℂ) :=
  Measure.infinitePi fun n : ℕ+ ↦ complexGaussianCoord ((n : ℝ) * β)

/-- Definitional unfolding of `gffMeasure`. -/
theorem gffMeasure_def (β : ℝ) :
    gffMeasure β = Measure.infinitePi fun n : ℕ+ ↦ complexGaussianCoord ((n : ℝ) * β) := (rfl)

instance isProbabilityMeasure_gffMeasure (β : ℝ) : IsProbabilityMeasure (gffMeasure β) := by
  rw [gffMeasure_def]; infer_instance

/-- Coordinatewise negation $f \mapsto -f$ preserves `gffMeasure β`. -/
theorem measurePreserving_neg_gffMeasure (β : ℝ) :
    MeasurePreserving (fun f : ℕ+ → ℂ ↦ -f) (gffMeasure β) (gffMeasure β) := by
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun f : ℕ+ → ℂ ↦ -f) = fun f n ↦ -f n from rfl, gffMeasure_def,
    Measure.infinitePi_map_pi (fun n : ℕ+ ↦ complexGaussianCoord ((n : ℝ) * β))
      (f := fun (_ : ℕ+) (z : ℂ) ↦ -z) (fun (_ : ℕ+) ↦ measurable_neg)]
  congr 1; funext n; exact complexGaussianCoord_map_neg ((n : ℝ) * β)

private lemma seqPow_mul_conj_eq_restrict (p q : ℕ+ →₀ ℕ) (f : ℕ+ → ℂ) :
    seqPow f p * starRingEnd ℂ (seqPow f q) =
      ∏ n : ↥(p.support ∪ q.support),
        ((p.support ∪ q.support).restrict f n ^ p n.1 *
          (starRingEnd ℂ ((p.support ∪ q.support).restrict f n)) ^ q n.1) := by
  let s : Finset ℕ+ := p.support ∪ q.support
  rw [seqPow_eq_prod_of_subset f Finset.subset_union_left,
    seqPow_eq_prod_of_subset f Finset.subset_union_right, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [map_pow]; rfl

/-- Every multi-index monomial $f^p (f^q)^*$ is integrable with respect to `gffMeasure β`. -/
theorem integrable_gffMeasure_seqPow_mul_conj (β : ℝ) (p q : ℕ+ →₀ ℕ) :
    Integrable (fun f : ℕ+ → ℂ ↦ seqPow f p * starRingEnd ℂ (seqPow f q)) (gffMeasure β) := by
  let s : Finset ℕ+ := p.support ∪ q.support
  simp_rw [seqPow_mul_conj_eq_restrict p q]
  let g : (Π n : s, ℂ) → ℂ := fun x ↦ ∏ n : s, (x n ^ p n.1 * (starRingEnd ℂ (x n)) ^ q n.1)
  change Integrable (g ∘ s.restrict) (gffMeasure β)
  refine Integrable.comp_measurable ?_ (Finset.measurable_restrict s)
  rw [gffMeasure_def, Measure.infinitePi_map_restrict]
  exact Integrable.fintype_prod fun n : s ↦
    integrable_pow_mul_conj_pow_complexGaussianCoord ((n.1 : ℝ) * β) (p n.1) (q n.1)

private lemma prod_factorial_div_eq (β : ℂ) (p : ℕ+ →₀ ℕ) :
    (p.prod fun n k ↦ (k.factorial : ℂ) / (((n : ℂ) * β) ^ k)) =
      (multiFactorial p : ℂ) / ((∏ n ∈ p.support, (n : ℂ) ^ p n) * β ^ multiAbs p) := by
  rw [Finsupp.prod, multiFactorial_def, Finsupp.prod, multiAbs_def, Finsupp.sum]
  simp_rw [mul_pow]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Nat.cast_prod,
    Finset.prod_pow_eq_pow_sum]

/-- Multi-index moment formula for the Gaussian free field (`main.tex:878`, `\ref{eq:fn_moments}`,
restoring the Kronecker delta $\delta_{p, q}$): for $\beta > 0$,
$$E\left[f^p (f^q)^*\right] = \delta_{p,q} \prod_{n \ge 1} \frac{p(n)!}{(n\beta)^{p(n)}}.$$ -/
theorem integral_gffMeasure_seqPow_mul_conj {β : ℝ} (hβ : 0 < β) (p q : ℕ+ →₀ ℕ) :
    ∫ f : ℕ+ → ℂ, seqPow f p * starRingEnd ℂ (seqPow f q) ∂gffMeasure β =
      if p = q then p.prod fun n k ↦ (k.factorial : ℂ) / (((n : ℂ) * (β : ℂ)) ^ k) else 0 := by
  let s : Finset ℕ+ := p.support ∪ q.support
  simp_rw [seqPow_mul_conj_eq_restrict p q]
  let g : (Π n : s, ℂ) → ℂ := fun x ↦ ∏ n : s, (x n ^ p n.1 * (starRingEnd ℂ (x n)) ^ q n.1)
  change ∫ f : ℕ+ → ℂ, g (s.restrict f) ∂gffMeasure β = _
  have hint := integral_restrict_infinitePi
    (fun n : ℕ+ ↦ complexGaussianCoord ((n : ℝ) * β)) (s := s) (f := g)
    (by fun_prop : Measurable g).aestronglyMeasurable
  rw [gffMeasure_def, hint]
  dsimp only [g]
  rw [integral_fintype_prod_eq_prod
    (fun (n : s) (z : ℂ) ↦ z ^ p n.1 * (starRingEnd ℂ z) ^ q n.1)]
  have hprod : (∏ n : s, ∫ z : ℂ, z ^ p n.1 * (starRingEnd ℂ z) ^ q n.1
      ∂complexGaussianCoord ((n.1 : ℝ) * β)) =
      ∏ n : s, if p n.1 = q n.1 then ((p n.1).factorial : ℂ) / (((n.1 : ℂ) * (β : ℂ)) ^ p n.1)
      else 0 := by
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hmul : (((n.1 : ℕ) : ℂ) * (β : ℂ)) = (((((n.1 : ℕ) : ℝ) * β : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hmul]
    exact integral_pow_mul_conj_pow_complexGaussianCoord
      (mul_pos (Nat.cast_pos.mpr n.1.2) hβ) (p n.1) (q n.1)
  rw [hprod]
  split_ifs with hpq
  · subst hpq
    simp only [↓reduceIte]
    rw [Finsupp.prod, Finset.prod_coe_sort s
      (fun a : ℕ+ ↦ ((p a).factorial : ℂ) / (((a : ℂ) * (β : ℂ)) ^ p a))]
    refine (Finset.prod_subset Finset.subset_union_left fun n _ hn ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.mp hn]
    simp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ+, p n ≠ q n := by
      by_contra h; exact hpq (Finsupp.ext fun n ↦ not_ne_iff.mp fun hne ↦ h ⟨n, hne⟩)
    have hns : n ∈ s := by
      by_contra hnot
      have h1 : p n = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_left _ h)
      have h2 : q n = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_right _ h)
      exact hn (h1.trans h2.symm)
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨n, hns⟩ : s)) (ite_eq_right hn)

/-- Corollary in factorial/product normal form matching `main.tex:905`. -/
theorem integral_gffMeasure_seqPow_mul_conj_prod {β : ℝ} (hβ : 0 < β) (p q : ℕ+ →₀ ℕ) :
    ∫ f : ℕ+ → ℂ, seqPow f p * starRingEnd ℂ (seqPow f q) ∂gffMeasure β =
      if p = q then
        (multiFactorial p : ℂ) /
          ((∏ n ∈ p.support, (n : ℂ) ^ p n) * (β : ℂ) ^ multiAbs p)
      else 0 := by
  rw [integral_gffMeasure_seqPow_mul_conj hβ p q]
  split_ifs with hpq
  · exact prod_factorial_div_eq (β : ℂ) p
  · rfl

/-- Discrepancy witness for `main.tex:878` (`eq:fn_moments`): when $p = \delta_1$ and $q = 0$, the
true expectation $E[f_1]$ is $0$ whereas the literal right-hand side omitting $\delta_{p, q}$
evaluates to $\beta^{-1} \neq 0$. -/
theorem integral_gffMeasure_seqPow_mul_conj_ne_witness {β : ℝ} (hβ : 0 < β) :
    let p : ℕ+ →₀ ℕ := Finsupp.single 1 1
    let q : ℕ+ →₀ ℕ := 0
    (∫ f : ℕ+ → ℂ, seqPow f p * starRingEnd ℂ (seqPow f q) ∂gffMeasure β = 0) ∧
      (p.prod fun n k ↦ (k.factorial : ℂ) / (((n : ℂ) * (β : ℂ)) ^ k)) = (β : ℂ)⁻¹ ∧
      (p.prod fun n k ↦ (k.factorial : ℂ) / (((n : ℂ) * (β : ℂ)) ^ k)) ≠ 0 := by
  intro p q
  have hint : ∫ f : ℕ+ → ℂ, seqPow f p * starRingEnd ℂ (seqPow f q) ∂gffMeasure β = 0 := by
    rw [integral_gffMeasure_seqPow_mul_conj hβ p q, ite_eq_right]
    intro h
    have h1 := DFunLike.congr_fun h 1
    simp [p, q] at h1
  have hprod : (p.prod fun n k ↦ (k.factorial : ℂ) / (((n : ℂ) * (β : ℂ)) ^ k)) = (β : ℂ)⁻¹ := by
    simp [p]
  exact ⟨hint, hprod, by rw [hprod]; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')⟩

/-! ### Section 4: Formal Exponential Sequences $x_n$ and $y_n$ (`main.tex:882-899`) -/

/-- Formal power series $f(z) = \sum_{n=1}^\infty f_n z^n$ attached to `f : ℕ+ → ℂ`
(`main.tex:813, 882`). -/
@[expose] noncomputable def fSeries (f : ℕ+ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if h : 0 < n then f ⟨n, h⟩ else 0

/-- Definitional unfolding of `fSeries`. -/
theorem fSeries_def (f : ℕ+ → ℂ) :
    fSeries f = PowerSeries.mk fun n ↦ if h : 0 < n then f ⟨n, h⟩ else 0 := rfl

@[simp]
theorem coeff_fSeries_zero (f : ℕ+ → ℂ) : PowerSeries.coeff 0 (fSeries f) = 0 := by
  simp [fSeries_def]

@[simp]
theorem constantCoeff_fSeries (f : ℕ+ → ℂ) : PowerSeries.constantCoeff (fSeries f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fSeries_zero]

@[simp]
theorem coeff_fSeries_pnat (f : ℕ+ → ℂ) (j : ℕ+) :
    PowerSeries.coeff (j : ℕ) (fSeries f) = f j := by
  rw [fSeries_def, PowerSeries.coeff_mk]
  have hj : 0 < (j : ℕ) := j.2
  split_ifs
  rfl

@[simp]
theorem fSeries_neg (f : ℕ+ → ℂ) : fSeries (-f) = -fSeries f := by
  ext n
  rw [fSeries_def, fSeries_def, map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : 0 < n
  · split_ifs; rfl
  · simp [hn]

/-- Intermediate sequence $\{x_n\}_{n \ge 0}$ defined by $e^{-f(z)} = 1 + \sum_{n=1}^\infty x_n z^n$
(`main.tex:809, 885`). -/
@[expose] noncomputable def xSeq (f : ℕ+ → ℂ) (n : ℕ) : ℂ :=
  PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (-fSeries f))

/-- Definitional unfolding of `xSeq`. -/
theorem xSeq_def (f : ℕ+ → ℂ) (n : ℕ) :
    xSeq f n = PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (-fSeries f)) := rfl

/-- Auxiliary exponential sequence $\{y_n\}_{n \ge 0}$ defined by
$e^{f(z)} = 1 + \sum_{n=1}^\infty y_n z^n$ (`main.tex:889`). -/
@[expose] noncomputable def ySeq (f : ℕ+ → ℂ) (n : ℕ) : ℂ :=
  PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (fSeries f))

/-- Definitional unfolding of `ySeq`. -/
theorem ySeq_def (f : ℕ+ → ℂ) (n : ℕ) :
    ySeq f n = PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (fSeries f)) := rfl

@[simp]
theorem xSeq_neg (f : ℕ+ → ℂ) (n : ℕ) : xSeq (-f) n = ySeq f n := by
  rw [xSeq_def, ySeq_def, fSeries_neg, neg_neg]

@[simp]
theorem ySeq_neg (f : ℕ+ → ℂ) (n : ℕ) : ySeq (-f) n = xSeq f n := by
  rw [ySeq_def, xSeq_def, fSeries_neg]

@[simp]
theorem xSeq_zero (f : ℕ+ → ℂ) : xSeq f 0 = 1 := by
  rw [xSeq_def, PowerSeries.coeff_zero_eq_constantCoeff]
  change MvPowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (-fSeries f)) = 1
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (by rw [map_neg]; change -(PowerSeries.constantCoeff (fSeries f)) = 0
        rw [constantCoeff_fSeries, neg_zero])]
  simp

@[simp]
theorem ySeq_zero (f : ℕ+ → ℂ) : ySeq f 0 = 1 := by
  rw [ySeq_def, PowerSeries.coeff_zero_eq_constantCoeff]
  change MvPowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (fSeries f)) = 1
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_fSeries f)]
  simp

private lemma coeff_C_mul_X_pow (c : ℂ) (m n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ m) = if m = n then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : m = n
  · simp [h]
  · simp [h, Ne.symm h]

private lemma coe_trunc_fSeries (f : ℕ+ → ℂ) (n : ℕ) :
    ((PowerSeries.trunc (n + 1) (fSeries f) : Polynomial ℂ) : PowerSeries ℂ) =
      ∑ j ∈ pnatRange n, PowerSeries.C (f j) * PowerSeries.X ^ (j : ℕ) := by
  rw [PowerSeries.trunc_apply, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
    coeff_fSeries_zero, Polynomial.monomial_zero_right, zero_add]
  change Polynomial.coeToPowerSeries.ringHom
    (∑ k ∈ Finset.Ico 1 (n + 1),
      Polynomial.monomial k (PowerSeries.coeff k (fSeries f))) = _
  rw [map_sum, Finset.sum_Ico_eq_sum_range, pnatRange_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change Polynomial.coeToPowerSeries.ringHom
      (Polynomial.monomial (1 + k) (PowerSeries.coeff (1 + k) (fSeries f))) =
    PowerSeries.C (f (Nat.succPNat k)) * PowerSeries.X ^ ((Nat.succPNat k : ℕ+) : ℕ)
  have hpk : 1 + k = ((Nat.succPNat k : ℕ+) : ℕ) := by change 1 + k = k + 1; omega
  rw [hpk, coeff_fSeries_pnat, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp_rw [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [Polynomial.coe_C, Polynomial.coe_X]

private lemma coeff_fSeries_pow (f : ℕ+ → ℂ) (d n : ℕ) :
    PowerSeries.coeff n (fSeries f ^ d) =
      ∑ k ∈ (Finset.piAntidiag (pnatRange n) d).filter
          (fun k ↦ ∑ j ∈ pnatRange n, (j : ℕ) * k j = n),
        (Nat.multinomial (pnatRange n) k : ℂ) * ∏ j ∈ pnatRange n, f j ^ k j := by
  rw [← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self n) (f := fSeries f ^ d),
    ← PowerSeries.trunc_trunc_pow (fSeries f) (n + 1) d,
    PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self n), coe_trunc_fSeries f n,
    Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (∏ j ∈ pnatRange n,
      (PowerSeries.C (f j) * PowerSeries.X ^ (j : ℕ)) ^ k j) =
      PowerSeries.C (∏ j ∈ pnatRange n, f j ^ k j) *
        PowerSeries.X ^ (∑ j ∈ pnatRange n, (j : ℕ) * k j) := by
    simp_rw [mul_pow, ← map_pow PowerSeries.C, ← pow_mul, Finset.prod_mul_distrib,
      ← map_prod PowerSeries.C, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc, ← map_natCast PowerSeries.C, ← map_mul PowerSeries.C,
    coeff_C_mul_X_pow]

private lemma coeff_fSeries_pow_eq_zero_of_lt {f : ℕ+ → ℂ} {d n : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (fSeries f ^ d) = 0 := by
  rw [coeff_fSeries_pow]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
  have hsum : d ≤ ∑ j ∈ pnatRange n, (j : ℕ) * k j := by
    rw [← hk.1.1]
    exact Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (k j) j.2
  omega

/-- Multi-index expansion of $y_n$ (`main.tex:898`):
$y_n = \sum_{J \in \mathcal{D}_n} \frac{1}{J!} f^J$. -/
theorem ySeq_eq_sum_degClass (f : ℕ+ → ℂ) (n : ℕ) :
    ySeq f n = ∑ J ∈ degClass n, (multiFactorial J : ℂ)⁻¹ * seqPow f J := by
  have hsubst : PowerSeries.HasSubst (fSeries f) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_fSeries f)
  rw [ySeq_def, PowerSeries.coeff_subst' hsubst]
  have hsup : (Function.support fun d : ℕ ↦
      PowerSeries.coeff d (PowerSeries.exp ℂ) • PowerSeries.coeff n (fSeries f ^ d)) ⊆
      Finset.range (n + 1) := fun d hd ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    apply hd
    dsimp only
    rw [coeff_fSeries_pow_eq_zero_of_lt (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsup]
  have hstep (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp ℂ) •
      PowerSeries.coeff n (fSeries f ^ d) =
      ∑ k ∈ (Finset.piAntidiag (pnatRange n) d).filter
          (fun k ↦ ∑ j ∈ pnatRange n, (j : ℕ) * k j = n),
        (∏ j ∈ pnatRange n, ((k j).factorial : ℂ))⁻¹ * ∏ j ∈ pnatRange n, f j ^ k j := by
    rw [PowerSeries.coeff_exp, smul_eq_mul, coeff_fSeries_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
    have hspec : (∏ j ∈ pnatRange n, ((k j).factorial : ℂ)) *
        (Nat.multinomial (pnatRange n) k : ℂ) = (d.factorial : ℂ) := by
      exact_mod_cast (by rw [← hk.1.1]; exact Nat.multinomial_spec (pnatRange n) k)
    have hfac : ((algebraMap ℚ ℂ) (1 / (d.factorial : ℚ))) *
        (Nat.multinomial (pnatRange n) k : ℂ) =
        (∏ j ∈ pnatRange n, ((k j).factorial : ℂ))⁻¹ := by
      have h1 : (algebraMap ℚ ℂ) (1 / (d.factorial : ℚ)) = (d.factorial : ℂ)⁻¹ := by
        simp [one_div]
      have hd0 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hm0 : (Nat.multinomial (pnatRange n) k : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
      have hp0 : (∏ j ∈ pnatRange n, ((k j).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [h1, ← hspec]; field_simp
    rw [← mul_assoc, hfac]
  simp_rw [hstep]
  trans ∑ x ∈ (Finset.range (n + 1)).sigma (fun d ↦
      (Finset.piAntidiag (pnatRange n) d).filter
        (fun k ↦ ∑ j ∈ pnatRange n, (j : ℕ) * k j = n)),
      (∏ j ∈ pnatRange n, ((x.2 j).factorial : ℂ))⁻¹ * ∏ j ∈ pnatRange n, f j ^ x.2 j
  · exact Finset.sum_sigma' (Finset.range (n + 1))
      (fun d ↦ (Finset.piAntidiag (pnatRange n) d).filter
        (fun k ↦ ∑ j ∈ pnatRange n, (j : ℕ) * k j = n))
      (fun _ k ↦ (∏ j ∈ pnatRange n, ((k j).factorial : ℂ))⁻¹ * ∏ j ∈ pnatRange n, f j ^ k j)
  refine Finset.sum_nbij'
    (fun x ↦ ofPiFinset (pnatRange n) x.2)
    (fun J ↦ ⟨multiAbs J, ⇑J⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, k⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hk⟩
    rcases Finset.mem_filter.mp hk with ⟨_, hdegk⟩
    have hsupk : (ofPiFinset (pnatRange n) k).support ⊆ pnatRange n := fun j hj ↦ by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hj) (by simp [ofPiFinset_apply, hnot])
    rw [mem_degClass_iff, multiDeg_def,
      Finsupp.sum_of_support_subset _ hsupk _ (fun _ _ ↦ mul_zero _)]
    calc ∑ j ∈ pnatRange n, (j : ℕ) * ofPiFinset (pnatRange n) k j
        = ∑ j ∈ pnatRange n, (j : ℕ) * k j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [ofPiFinset_apply, hj]
      _ = n := hdegk
  · intro J hJ
    have hsub := support_subset_pnatRange_of_mem_degClass hJ
    have hdeg := mem_degClass_iff.mp hJ
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((multiAbs_le_multiDeg J).trans hdeg.le)),
      Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun j hj ↦
        hsub (Finsupp.mem_support_iff.mpr hj)⟩, ?_⟩⟩
    · rw [multiAbs_def, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl)]
    · rw [multiDeg_def, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ mul_zero _)] at hdeg
      exact hdeg
  · rintro ⟨d, k⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hk⟩
    rcases Finset.mem_filter.mp hk with ⟨hkpi, _⟩
    rcases Finset.mem_piAntidiag.mp hkpi with ⟨hsum, hsupp⟩
    have hsub : (ofPiFinset (pnatRange n) k).support ⊆ pnatRange n := fun j hj ↦ by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hj) (by simp [ofPiFinset_apply, hnot])
    ext
    · simp only
      rw [multiAbs_def, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl)]
      exact (Finset.sum_congr rfl fun j hj ↦ by simp [ofPiFinset_apply, hj]).trans hsum
    · simp only [heq_eq_eq]
      funext j
      simp only [ofPiFinset_apply]
      split_ifs with hj
      · rfl
      · exact (not_imp_comm.mp (hsupp j) hj).symm
  · intro J hJ
    have hsub := support_subset_pnatRange_of_mem_degClass hJ
    ext j
    simp only [ofPiFinset_apply]
    split_ifs with hj
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hj (hsub h)).symm
  · rintro ⟨d, k⟩ hx
    have hsub : (ofPiFinset (pnatRange n) k).support ⊆ pnatRange n := fun j hj ↦ by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hj) (by simp [ofPiFinset_apply, hnot])
    rw [multiFactorial_eq_prod_of_subset hsub, seqPow_eq_prod_of_subset f hsub, Nat.cast_prod]
    congr 1
    · congr 1; exact Finset.prod_congr rfl fun j hj ↦ by simp [ofPiFinset_apply, hj]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [ofPiFinset_apply, hj]

/-- Multi-index expansion of $x_n = (-1)^* y_n$:
$x_n = \sum_{J \in \mathcal{D}_n} (-1)^{|J|} \frac{1}{J!} f^J$. -/
theorem xSeq_eq_sum_degClass (f : ℕ+ → ℂ) (n : ℕ) :
    xSeq f n = ∑ J ∈ degClass n,
      (-1 : ℂ) ^ multiAbs J * (multiFactorial J : ℂ)⁻¹ * seqPow f J := by
  rw [← ySeq_neg f n, ySeq_eq_sum_degClass (-f) n]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [seqPow_neg]; ring

/-! ### Section 5: Moments of $\{x_n\}$ and GFF Variance Identity (`main.tex:901-925`) -/

/-- Tuple of degree-matched multi-indices $(J_{n, r})$ with $n \in \mathrm{supp}(p)$ and
$1 \le r \le p(n)$, indexing the multi-index product in `eq:xn_moments` (`main.tex:901-913`). -/
@[expose] noncomputable def degTuple (p : ℕ+ →₀ ℕ) : Type :=
  (x : (n : p.support) × Fin (p n.1)) → ↥(degClass (x.1.1 : ℕ))

noncomputable instance (p : ℕ+ →₀ ℕ) : Fintype (degTuple p) :=
  inferInstanceAs (Fintype ((x : (n : p.support) × Fin (p n.1)) → ↥(degClass (x.1.1 : ℕ))))

/-- Total multi-index $\sum_{n, r} J_{n, r}$ associated to `J : degTuple p`. -/
@[expose] noncomputable def sumFam {p : ℕ+ →₀ ℕ} (J : degTuple p) : ℕ+ →₀ ℕ :=
  ∑ x : (n : p.support) × Fin (p n.1), (J x).1

/-- Product of factorials $\prod_{n, r} J_{n, r}!$ associated to `J : degTuple p`. -/
@[expose] noncomputable def prodFactorialFam {p : ℕ+ →₀ ℕ} (J : degTuple p) : ℕ :=
  ∏ x : (n : p.support) × Fin (p n.1), multiFactorial (J x).1

private lemma seqPow_sum {ι : Type*} (f : ℕ+ → ℂ) (s : Finset ι) (g : ι → ℕ+ →₀ ℕ) :
    seqPow f (∑ i ∈ s, g i) = ∏ i ∈ s, seqPow f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, seqPow_add, ih, Finset.prod_insert hi]

private lemma multiDeg_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ+ →₀ ℕ) :
    multiDeg (∑ i ∈ s, g i) = ∑ i ∈ s, multiDeg (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, multiDeg_add, ih, Finset.sum_insert hi]

private lemma multiDeg_sumFam {p : ℕ+ →₀ ℕ} (J : degTuple p) :
    multiDeg (sumFam J) = multiDeg p := by
  rw [sumFam, multiDeg_sum]
  have h1 : ∑ x : (n : p.support) × Fin (p n.1), multiDeg (J x).1 =
      ∑ n : p.support, ∑ _r : Fin (p n.1), (n.1 : ℕ) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    exact mem_degClass_iff.mp (J ⟨n, r⟩).2
  rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm (p _)]
  have h2 : ∑ n : p.support, (n.1 : ℕ) * p n.1 = ∑ n ∈ p.support, (n : ℕ) * p n :=
    Finset.sum_coe_sort p.support (fun x : ℕ+ ↦ (x : ℕ) * p x)
  rw [h2, multiDeg_def, Finsupp.sum]

private lemma seqPow_ySeq_eq_sum_degTuple (f : ℕ+ → ℂ) (p : ℕ+ →₀ ℕ) :
    seqPow (fun n : ℕ+ ↦ ySeq f n) p =
      ∑ J : degTuple p, ((prodFactorialFam J : ℂ)⁻¹) * seqPow f (sumFam J) := by
  rw [seqPow_def, Finsupp.prod, ← Finset.prod_coe_sort p.support]
  simp_rw [ySeq_eq_sum_degClass f]
  have hpow : (∏ n : p.support,
      (∑ J ∈ degClass (n.1 : ℕ), (multiFactorial J : ℂ)⁻¹ * seqPow f J) ^ p n.1) =
      ∏ x : (n : p.support) × Fin (p n.1),
        ∑ J : ↥(degClass (x.1.1 : ℕ)), (multiFactorial J.1 : ℂ)⁻¹ * seqPow f J.1 := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hsum : (∑ J ∈ degClass (n.1 : ℕ), (multiFactorial J : ℂ)⁻¹ * seqPow f J) =
        ∑ J : ↥(degClass (n.1 : ℕ)), (multiFactorial J.1 : ℂ)⁻¹ * seqPow f J.1 :=
      (Finset.sum_coe_sort (degClass (n.1 : ℕ))
        (fun J : ℕ+ →₀ ℕ ↦ (multiFactorial J : ℂ)⁻¹ * seqPow f J)).symm
    rw [hsum]; exact (Fin.prod_const (p n.1) _).symm
  rw [hpow, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  dsimp only [prodFactorialFam, sumFam]
  rw [Finset.prod_mul_distrib, seqPow_sum, Nat.cast_prod, ← Finset.prod_inv_distrib]

private lemma seqPow_ySeq_mul_conj_eq_sum (f : ℕ+ → ℂ) (p q : ℕ+ →₀ ℕ) :
    seqPow (fun n : ℕ+ ↦ ySeq f n) p * starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ ySeq f m) q) =
      ∑ x : degTuple p × degTuple q,
        (((prodFactorialFam x.1 : ℂ) * (prodFactorialFam x.2 : ℂ))⁻¹) *
          (seqPow f (sumFam x.1) * starRingEnd ℂ (seqPow f (sumFam x.2))) := by
  rw [seqPow_ySeq_eq_sum_degTuple f p, seqPow_ySeq_eq_sum_degTuple f q, map_sum,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨J, K⟩ _ ↦ ?_
  simp only [map_mul, map_inv₀, map_natCast, mul_inv]
  ring

/-- Polynomial coefficient $a(p, q, k)$ in `eq:xn_moments_short` (`main.tex:919`). -/
@[expose] noncomputable def xnMomentCoeff (p q : ℕ+ →₀ ℕ) (k : ℕ) : ℂ :=
  ∑ x : degTuple p × degTuple q with
    sumFam x.1 = sumFam x.2 ∧ multiAbs (sumFam x.1) = k,
    ((prodFactorialFam x.1 : ℂ) * (prodFactorialFam x.2 : ℂ))⁻¹ *
      ((multiFactorial (sumFam x.1) : ℂ) /
        (∏ u ∈ (sumFam x.1).support, (u : ℂ) ^ (sumFam x.1) u))

/-- Integrability of any monomial $y^p (y^q)^*$ under `gffMeasure β`. -/
theorem integrable_ySeq_seqPow_mul_conj (β : ℝ) (p q : ℕ+ →₀ ℕ) :
    Integrable (fun f : ℕ+ → ℂ ↦
      seqPow (fun n : ℕ+ ↦ ySeq f n) p *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ ySeq f m) q)) (gffMeasure β) := by
  simp_rw [seqPow_ySeq_mul_conj_eq_sum]
  exact integrable_finsetSum _ fun x _ ↦
    (integrable_gffMeasure_seqPow_mul_conj β (sumFam x.1) (sumFam x.2)).const_mul _

/-- Integrability of any monomial $x^p (x^q)^*$ under `gffMeasure β`. -/
theorem integrable_xSeq_seqPow_mul_conj (β : ℝ) (p q : ℕ+ →₀ ℕ) :
    Integrable (fun f : ℕ+ → ℂ ↦
      seqPow (fun n : ℕ+ ↦ xSeq f n) p *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ xSeq f m) q)) (gffMeasure β) := by
  have heq : (fun f : ℕ+ → ℂ ↦
      seqPow (fun n : ℕ+ ↦ xSeq f n) p *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ xSeq f m) q)) =
      (fun f : ℕ+ → ℂ ↦
        seqPow (fun n : ℕ+ ↦ ySeq f n) p *
          starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ ySeq f m) q)) ∘ (fun f : ℕ+ → ℂ ↦ -f) := by
    funext f; simp only [Function.comp_def, ySeq_neg]
  rw [heq]
  exact ((measurePreserving_neg_gffMeasure β).integrable_comp_emb
    (MeasurableEquiv.neg (ℕ+ → ℂ)).measurableEmbedding).mpr
    (integrable_ySeq_seqPow_mul_conj β p q)

/-- Distribution invariance between $\{x_n\}$ and $\{y_n\}$ at the level of all monomial
moments (`main.tex:892`). -/
theorem integral_xSeq_eq_integral_ySeq (β : ℝ) (p q : ℕ+ →₀ ℕ) :
    (∫ f : ℕ+ → ℂ, seqPow (fun n : ℕ+ ↦ xSeq f n) p *
      starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ xSeq f m) q) ∂gffMeasure β) =
      ∫ f : ℕ+ → ℂ, seqPow (fun n : ℕ+ ↦ ySeq f n) p *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ ySeq f m) q) ∂gffMeasure β := by
  let g : (ℕ+ → ℂ) → ℂ := fun f ↦
    seqPow (fun n : ℕ+ ↦ ySeq f n) p * starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ ySeq f m) q)
  have heq : (fun f : ℕ+ → ℂ ↦
      seqPow (fun n : ℕ+ ↦ xSeq f n) p *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ xSeq f m) q)) = fun f ↦ g (-f) := by
    funext f; simp only [g, ySeq_neg]
  rw [heq]
  exact (measurePreserving_neg_gffMeasure β).integral_comp
    (MeasurableEquiv.neg (ℕ+ → ℂ)).measurableEmbedding g

/-- Multi-index moment formula for $\{x_n\}$ (`main.tex:901-913`, `\ref{eq:xn_moments}`):
for $\beta > 0$ and multi-indices $p, q$,
$$E[x^p (x^q)^*] = \sum_{\sum J = \sum K}
\frac{1}{(\prod J!)(\prod K!)}
\frac{(\sum J)!}{\prod_u u^{(\sum J)(u)}} \beta^{-|\sum J|}.$$ -/
theorem integral_xSeq_seqPow_mul_conj {β : ℝ} (hβ : 0 < β) (p q : ℕ+ →₀ ℕ) :
    ∫ f : ℕ+ → ℂ, seqPow (fun n : ℕ+ ↦ xSeq f n) p *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ xSeq f m) q) ∂gffMeasure β =
      ∑ x : degTuple p × degTuple q with sumFam x.1 = sumFam x.2,
        ((prodFactorialFam x.1 : ℂ) * (prodFactorialFam x.2 : ℂ))⁻¹ *
          ((multiFactorial (sumFam x.1) : ℂ) /
            ((∏ u ∈ (sumFam x.1).support, (u : ℂ) ^ (sumFam x.1) u) *
              (β : ℂ) ^ multiAbs (sumFam x.1))) := by
  rw [integral_xSeq_eq_integral_ySeq]
  simp_rw [seqPow_ySeq_mul_conj_eq_sum]
  rw [integral_finsetSum _ fun x _ ↦
    (integrable_gffMeasure_seqPow_mul_conj β (sumFam x.1) (sumFam x.2)).const_mul _]
  simp_rw [integral_const_mul, integral_gffMeasure_seqPow_mul_conj_prod hβ, mul_ite, mul_zero,
    ← Finset.sum_filter]

/-- Polynomial form of `integral_xSeq_seqPow_mul_conj` in $\beta^{-1}$ (`main.tex:916`,
`\ref{eq:xn_moments_short}`, summing from `k = 0` to `deg(p)`). -/
theorem integral_xSeq_seqPow_mul_conj_poly {β : ℝ} (hβ : 0 < β) (p q : ℕ+ →₀ ℕ) :
    ∫ f : ℕ+ → ℂ, seqPow (fun n : ℕ+ ↦ xSeq f n) p *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ xSeq f m) q) ∂gffMeasure β =
      ∑ k ∈ Finset.range (multiDeg p + 1), xnMomentCoeff p q k * (β : ℂ)⁻¹ ^ k := by
  rw [integral_xSeq_seqPow_mul_conj hβ p q]
  have hpart : ∀ x ∈ Finset.univ.filter (fun x : degTuple p × degTuple q ↦ sumFam x.1 = sumFam x.2),
      multiAbs (sumFam x.1) ∈ Finset.range (multiDeg p + 1) := fun x _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, ← multiDeg_sumFam x.1]
    exact multiAbs_le_multiDeg (sumFam x.1)
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [xnMomentCoeff, Finset.sum_mul]
  have hfilt : (Finset.univ.filter fun x : degTuple p × degTuple q ↦
        sumFam x.1 = sumFam x.2).filter (fun x ↦ multiAbs (sumFam x.1) = k) =
      Finset.univ.filter fun x : degTuple p × degTuple q ↦
        sumFam x.1 = sumFam x.2 ∧ multiAbs (sumFam x.1) = k := by
    ext x; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hk : multiAbs (sumFam x.1) = k := (Finset.mem_filter.mp hx).2.2
  rw [hk, div_eq_mul_inv, mul_inv, inv_pow]; ring

/-- For `p ≠ 0`, `xnMomentCoeff p q 0 = 0`, so the polynomial sum in `\ref{eq:xn_moments_short}`
runs over `k ∈ Finset.Icc 1 (multiDeg p)`. -/
theorem integral_xSeq_seqPow_mul_conj_poly_of_ne_zero {β : ℝ} (hβ : 0 < β) {p : ℕ+ →₀ ℕ}
    (hp : p ≠ 0) (q : ℕ+ →₀ ℕ) :
    ∫ f : ℕ+ → ℂ, seqPow (fun n : ℕ+ ↦ xSeq f n) p *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ xSeq f m) q) ∂gffMeasure β =
      ∑ k ∈ Finset.Icc 1 (multiDeg p), xnMomentCoeff p q k * (β : ℂ)⁻¹ ^ k := by
  have hdeg_pos : 0 < multiDeg p := by
    obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.mpr hp
    have h1 : 1 ≤ p n := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hn)
    have hle : (n : ℕ) * p n ≤ multiDeg p :=
      Finset.single_le_sum (f := fun i : ℕ+ ↦ (i : ℕ) * p i) (fun _ _ ↦ Nat.zero_le _) hn
    have hnp : 0 < (n : ℕ) := n.2
    nlinarith
  have hc0 : xnMomentCoeff p q 0 = 0 := by
    rw [xnMomentCoeff]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    exfalso
    have h0 : multiAbs (sumFam x.1) = 0 := (Finset.mem_filter.mp hx).2.2
    have hsum0 : sumFam x.1 = 0 := by
      ext j
      by_contra hj
      have hj1 : 1 ≤ sumFam x.1 j := Nat.pos_of_ne_zero hj
      have hle : sumFam x.1 j ≤ multiAbs (sumFam x.1) := by
        rw [multiAbs_def, Finsupp.sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
      omega
    have hdeg0 := multiDeg_sumFam x.1
    rw [hsum0, multiDeg_zero] at hdeg0
    omega
  rw [integral_xSeq_seqPow_mul_conj_poly hβ p q, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), hc0, zero_mul, zero_add]
  refine Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-- Discrepancy witness for `main.tex:916` (`eq:xn_moments_short`): for `p = q = 0`,
$E[x^0 (x^0)^*] = 1$ whereas the literal sum starting at $k = 1$ is empty (`0`). -/
theorem integral_xSeq_zero_witness (β : ℝ) :
    (∫ f : ℕ+ → ℂ, seqPow (fun n : ℕ+ ↦ xSeq f n) 0 *
        starRingEnd ℂ (seqPow (fun m : ℕ+ ↦ xSeq f m) 0) ∂gffMeasure β = 1) ∧
      (∑ k ∈ Finset.Icc 1 (multiDeg (0 : ℕ+ →₀ ℕ)),
        xnMomentCoeff 0 0 k * (β : ℂ)⁻¹ ^ k) = 0 := by
  have := isProbabilityMeasure_gffMeasure β
  simp

private noncomputable def degDenom (J : ℕ+ →₀ ℕ) : ℕ :=
  multiFactorial J * ∏ j ∈ J.support, (j : ℕ) ^ J j

private lemma degDenom_pos (J : ℕ+ →₀ ℕ) : 0 < degDenom J := by
  rw [degDenom]
  refine mul_pos (multiFactorial_pos J) (Finset.prod_pos fun j _ ↦ pow_pos j.2 _)

private noncomputable def degTerm (c : ℂ) (J : ℕ+ →₀ ℕ) : ℂ :=
  c ^ multiAbs J / (degDenom J : ℂ)

private noncomputable def gffDegSum (c : ℂ) (n : ℕ) : ℂ :=
  ∑ J ∈ degClass n, degTerm c J

private lemma degDenom_add_single (K : ℕ+ →₀ ℕ) (j : ℕ+) :
    degDenom (K + Finsupp.single j 1) = (j : ℕ) * (K j + 1) * degDenom K := by
  classical
  let s : Finset ℕ+ := insert j K.support
  have hKs : K.support ⊆ s := Finset.subset_insert j K.support
  have hJs : (K + Finsupp.single j (1 : ℕ)).support ⊆ s :=
    Finsupp.support_add.trans (Finset.union_subset hKs
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self j _))))
  have hj_mem : j ∈ s := Finset.mem_insert_self j _
  have hval : (K + Finsupp.single j (1 : ℕ)) j = K j + 1 := by simp
  have hoff : ∀ i ∈ s.erase j, (K + Finsupp.single j (1 : ℕ)) i = K i := fun i hi ↦ by
    rw [Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right fun h ↦ (Finset.mem_erase.mp hi).1 h.symm, add_zero]
  have hfac : multiFactorial (K + Finsupp.single j (1 : ℕ)) = (K j + 1) * multiFactorial K := by
    rw [multiFactorial_eq_prod_of_subset hJs, multiFactorial_eq_prod_of_subset hKs,
      ← Finset.mul_prod_erase s _ hj_mem, ← Finset.mul_prod_erase s _ hj_mem, hval,
      Nat.factorial_succ, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hoff i hi]
  have hpow : (∏ i ∈ (K + Finsupp.single j (1 : ℕ)).support,
        (i : ℕ) ^ (K + Finsupp.single j (1 : ℕ)) i) =
      (j : ℕ) * ∏ i ∈ K.support, (i : ℕ) ^ K i := by
    rw [Finset.prod_subset hJs (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]),
      Finset.prod_subset hKs (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]),
      ← Finset.mul_prod_erase s (fun i ↦ (i : ℕ) ^ (K + Finsupp.single j (1 : ℕ)) i) hj_mem,
      ← Finset.mul_prod_erase s (fun i ↦ (i : ℕ) ^ K i) hj_mem, hval, pow_succ', mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hoff i hi]
  dsimp only [degDenom]; rw [hfac, hpow]; ring

private lemma mul_degTerm_add_single (c : ℂ) (K : ℕ+ →₀ ℕ) (j : ℕ+) :
    ((j : ℕ) * (K j + 1) : ℂ) * degTerm c (K + Finsupp.single j 1) = c * degTerm c K := by
  rw [degTerm, degTerm, multiAbs_add, multiAbs_single, pow_succ', degDenom_add_single]
  have hdn : (degDenom K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (degDenom_pos K).ne'
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.2.ne'
  have hk0 : ((K j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  push_cast
  field_simp

private lemma natCast_mul_gffDegSum (c : ℂ) (n : ℕ) :
    (n : ℂ) * gffDegSum c n = c * ∑ m ∈ Finset.range n, gffDegSum c m := by
  have h1 : (n : ℂ) * gffDegSum c n =
      ∑ J ∈ degClass n, ∑ j ∈ J.support, ((j : ℕ) * J j : ℂ) * degTerm c J := by
    rw [gffDegSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hdeg := mem_degClass_iff.mp hJ
    conv_lhs => rw [← hdeg, multiDeg_def, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
  rw [h1, Finset.sum_sigma']
  have h2 : ∑ x ∈ (degClass n).sigma Finsupp.support,
        ((x.2 : ℕ) * x.1 x.2 : ℂ) * degTerm c x.1 =
      ∑ y ∈ (pnatRange n).sigma (fun j ↦ degClass (n - (j : ℕ))), c * degTerm c y.2 := by
    refine Finset.sum_nbij'
      (fun x ↦ ⟨x.2, x.1 - Finsupp.single x.2 1⟩)
      (fun y ↦ ⟨y.2 + Finsupp.single y.1 1, y.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨J, j⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hJ, hj⟩
      dsimp only at hJ hj
      have hdeg := mem_degClass_iff.mp hJ
      have hj_pos : 1 ≤ J j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hj_le : (j : ℕ) ≤ n := by
        have hle : (j : ℕ) * J j ≤ multiDeg J :=
          Finset.single_le_sum (f := fun i : ℕ+ ↦ (i : ℕ) * J i) (fun _ _ ↦ Nat.zero_le _) hj
        nlinarith
      refine Finset.mem_sigma.mpr ⟨mem_pnatRange_iff.mpr hj_le, ?_⟩
      dsimp only; rw [mem_degClass_iff]
      have heq : (J - Finsupp.single j 1) + Finsupp.single j 1 = J := by
        ext i; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with hji <;> [subst hji; skip] <;> omega
      have hadd := congrArg multiDeg heq
      rw [multiDeg_add, multiDeg_single, mul_one, hdeg] at hadd; omega
    · rintro ⟨j, K⟩ hy
      rcases Finset.mem_sigma.mp hy with ⟨hj, hK⟩
      dsimp only at hj hK
      have hj_le := mem_pnatRange_iff.mp hj
      have hK_deg := mem_degClass_iff.mp hK
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · dsimp only; rw [mem_degClass_iff, multiDeg_add, multiDeg_single, mul_one, hK_deg]; omega
      · dsimp only; simp
    · rintro ⟨J, j⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hj⟩
      dsimp only at hj
      have hj_pos : 1 ≤ J j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hJ' : (J - Finsupp.single j 1) + Finsupp.single j 1 = J := by
        ext i; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with hji <;> [subst hji; skip] <;> omega
      exact Sigma.ext hJ' (heq_of_eq rfl)
    · rintro ⟨j, K⟩ _
      have hK' : (K + Finsupp.single j 1) - Finsupp.single j 1 = K := by
        ext i; simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs <;> omega
      exact Sigma.ext rfl (heq_of_eq hK')
    · rintro ⟨J, j⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hj⟩
      dsimp only at hj
      have hj_pos : 1 ≤ J j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      let K := J - Finsupp.single j 1
      have hKJ : K + Finsupp.single j 1 = J := by
        ext i; simp only [K, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with hji <;> [subst hji; skip] <;> omega
      have hjv : (K + Finsupp.single j (1 : ℕ)) j = K j + 1 := by simp
      dsimp only; conv_lhs => rw [← hKJ, hjv]
      rw [Nat.cast_add, Nat.cast_one]
      exact mul_degTerm_add_single c K j
  rw [h2, ← Finset.sum_sigma' (s := pnatRange n) (t := fun j ↦ degClass (n - (j : ℕ)))
    (f := fun _ K ↦ c * degTerm c K)]
  simp_rw [← Finset.mul_sum]
  change c * ∑ a ∈ pnatRange n, gffDegSum c (n - (a : ℕ)) = _
  congr 1
  rw [pnatRange_def, Finset.sum_map, ← Finset.sum_range_reflect (gffDegSum c) n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  change gffDegSum c (n - (k + 1)) = gffDegSum c (n - 1 - k)
  congr 1; omega

private lemma natCast_mul_multichoose (c : ℂ) : ∀ m : ℕ,
    ((m + 1 : ℕ) : ℂ) * Ring.multichoose c (m + 1) =
      c * ∑ k ∈ Finset.range (m + 1), Ring.multichoose c k
  | 0 => by simp
  | m + 1 => by
    have hpoch (r : ℕ) : ((r : ℕ).factorial : ℂ) * Ring.multichoose c r =
        (_root_.ascPochhammer ℕ r).smeval c := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer c r
    have hstep : ((m + 2 : ℕ) : ℂ) * Ring.multichoose c (m + 2) =
        (c + ((m + 1 : ℕ) : ℂ)) * Ring.multichoose c (m + 1) := by
      have hfac0 : ((m + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1 := hpoch (m + 1)
      have h2 := hpoch (m + 2)
      rw [Nat.factorial_succ (m + 1), Nat.cast_mul, mul_assoc,
        _root_.ascPochhammer_succ_right, Polynomial.smeval_mul] at h2
      have heval : (Polynomial.X + ((m + 1 : ℕ) : Polynomial ℕ)).smeval c =
          c + ((m + 1 : ℕ) : ℂ) := by
        simp [Polynomial.smeval_add, Polynomial.smeval_natCast]
      rw [heval, ← h1] at h2
      apply mul_left_cancel₀ hfac0
      linear_combination h2
    have hsum : ∑ k ∈ Finset.range (m + 2), Ring.multichoose c k =
        (∑ k ∈ Finset.range (m + 1), Ring.multichoose c k) + Ring.multichoose c (m + 1) :=
      Finset.sum_range_succ _ (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega, hsum, mul_add, ← natCast_mul_multichoose c m, hstep]
    ring

private lemma gffDegSum_eq_multichoose (c : ℂ) (n : ℕ) :
    gffDegSum c n = Ring.multichoose c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hd0 : degClass 0 = {0} := by
        ext J; rw [mem_degClass_iff, Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
        ext j
        by_contra hj
        have h1 : 1 ≤ J j := Nat.pos_of_ne_zero hj
        have hle : (j : ℕ) * J j ≤ multiDeg J :=
          Finset.single_le_sum (f := fun i : ℕ+ ↦ (i : ℕ) * J i) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hj)
        have hmul : (j : ℕ) * J j = 0 := by omega
        rcases Nat.mul_eq_zero.mp hmul with h0 | h0
        · exact j.2.ne' h0
        · omega
      simp [gffDegSum, hd0, degTerm, degDenom]
    | succ m =>
      have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      apply mul_left_cancel₀ hm0
      rw [natCast_mul_gffDegSum c (m + 1), natCast_mul_multichoose]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ ih k (Finset.mem_range.mp hk)

/-- **GFF intermediate-sequence variance identity** (`main.tex:924`): for every real $\beta > 0$
and $n \in \mathbb{N}$,
$$E[x_n x_n^*] = \binom{\beta^{-1} + n - 1}{n}.$$ -/
theorem integral_xSeq_mul_conj_self {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ f : ℕ+ → ℂ, xSeq f n * starRingEnd ℂ (xSeq f n) ∂gffMeasure β =
      Ring.choose ((β : ℂ)⁻¹ + (n : ℂ) - 1) n := by
  let g : (ℕ+ → ℂ) → ℂ := fun f ↦ ySeq f n * starRingEnd ℂ (ySeq f n)
  have heq : (fun f : ℕ+ → ℂ ↦ xSeq f n * starRingEnd ℂ (xSeq f n)) = fun f ↦ g (-f) := by
    funext f; simp only [g, ySeq_neg]
  rw [heq, (measurePreserving_neg_gffMeasure β).integral_comp
    (MeasurableEquiv.neg (ℕ+ → ℂ)).measurableEmbedding g]
  dsimp only [g]
  simp_rw [ySeq_eq_sum_degClass]
  have hprod (f : ℕ+ → ℂ) :
      (∑ J ∈ degClass n, (multiFactorial J : ℂ)⁻¹ * seqPow f J) *
        starRingEnd ℂ (∑ K ∈ degClass n, (multiFactorial K : ℂ)⁻¹ * seqPow f K) =
      ∑ J ∈ degClass n, ∑ K ∈ degClass n,
        ((multiFactorial J : ℂ)⁻¹ * (multiFactorial K : ℂ)⁻¹) *
          (seqPow f J * starRingEnd ℂ (seqPow f K)) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp only [map_mul, map_inv₀, map_natCast]
    ring
  simp_rw [hprod]
  rw [integral_finsetSum _ fun J _ ↦ integrable_finsetSum _ fun K _ ↦
    (integrable_gffMeasure_seqPow_mul_conj β J K).const_mul _]
  calc ∑ J ∈ degClass n, ∫ f : ℕ+ → ℂ, ∑ K ∈ degClass n,
        ((multiFactorial J : ℂ)⁻¹ * (multiFactorial K : ℂ)⁻¹) *
          (seqPow f J * starRingEnd ℂ (seqPow f K)) ∂gffMeasure β
      = ∑ J ∈ degClass n, ∑ K ∈ degClass n,
          ((multiFactorial J : ℂ)⁻¹ * (multiFactorial K : ℂ)⁻¹) *
            ∫ f : ℕ+ → ℂ, seqPow f J * starRingEnd ℂ (seqPow f K) ∂gffMeasure β := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [integral_finsetSum _ fun K _ ↦
          (integrable_gffMeasure_seqPow_mul_conj β J K).const_mul _]
        simp_rw [integral_const_mul]
    _ = ∑ J ∈ degClass n, degTerm (β : ℂ)⁻¹ J := by
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        simp_rw [integral_gffMeasure_seqPow_mul_conj_prod hβ]
        rw [Finset.sum_eq_single J (fun K _ hKJ ↦ by simp [hKJ.symm]) (fun h ↦ absurd hJ h)]
        rw [ite_eq_left rfl, degTerm, degDenom]
        have hmf : (multiFactorial J : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (multiFactorial_pos J).ne'
        push_cast; rw [inv_pow, div_eq_mul_inv, mul_inv]; field_simp
    _ = Ring.choose ((β : ℂ)⁻¹ + (n : ℂ) - 1) n := by
        rw [← gffDegSum, gffDegSum_eq_multichoose, Ring.multichoose_eq]

end Papers.arxiv_2108_07770
