module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04296.Defs
public import PaperLib.Probability.AntiConcentration.KolmogorovRogozin
public import PaperLib.Probability.Concentration.FeigeSmallDeviation
import PaperLib.Geometry.GeometricFlow.ShiftedCurvature
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Scaling and Lower-Tail Inequalities for Elementary Symmetric Polynomials (`arXiv:2111.04296`)

This module establishes the foundational inequalities needed in the proof of Theorem 2.4 of
Yaskov (*Electron. Commun. Probab.* **28**, 2023, `arXiv:2111.04296`):
Maclaurin's inequality comparing `(S_n^{(d)} / n.choose d)^(1/d)` with `S_n / n`, the
nondegeneracy criterion `P {Z = 1} < 1` for unit-mean variables, elementary logarithmic and
convergence-in-probability helpers, and the Kolmogorov–Rogozin–Feige argument proving `d^2 = o(n)`
from any of conditions `(i)`, `(ii)`, or `(iii)`.

## Main declarations

* `Papers.arxiv_2111_04296.elemSymmRV_one`: identity `S_n^{(1)} = ∑ k < n, Z k`.
* `Papers.arxiv_2111_04296.maclaurin_esymm_le`,
  `Papers.arxiv_2111_04296.maclaurin_esymm_one_ge`: Maclaurin inequalities for `S_n^{(d)}`.
* `Papers.arxiv_2111_04296.nondegenerate_of_mean_eq_one_of_prob_lt_one`: nondegeneracy from
  unit mean and `P {Z = 1} < 1`.
* `Papers.arxiv_2111_04296.identDistrib_measureReal_preimage`,
  `Papers.arxiv_2111_04296.tendstoInMeasure_one_iff`: measure-probability and
  convergence-in-probability helpers.
* `Papers.arxiv_2111_04296.exists_lower_tail_of_nondegenerate`: uniform `1/26` lower tail for
  `S_n - n < -γ √n` via Kolmogorov–Rogozin and Feige small-deviation inequalities.
* `Papers.arxiv_2111_04296.subseq_d_sq_div_tendsto_zero_of_iv`,
  `Papers.arxiv_2111_04296.subseq_iv_of_i`, `Papers.arxiv_2111_04296.iv_of_ii`,
  `Papers.arxiv_2111_04296.d_sq_div_tendsto_zero_of_iii`: `d^2 = o(n)` implications.

## Source correspondence

* `main.tex`:
  * Theorem 2.4 (lines 151–159): scaling preliminaries and `(iv)`.
  * Proof of Theorem 2.4 (equation (8), lines 282–295): `d^2 = o(n)` from `(i)`, `(ii)`, `(iii)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-! ### Maclaurin inequality and nondegeneracy criterion -/

private lemma elemSymmRV_eq_elemSymmCurv {Ω : Type*} (n d : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    elemSymmRV n d Z ω =
      PaperLib.Geometry.GeometricFlow.elemSymmCurv d (fun k : Fin n ↦ Z k.1 ω) := by
  rw [elemSymmRV_apply, Finset.esymm_map_val, PaperLib.Geometry.GeometricFlow.elemSymmCurv_def]

lemma elemSymmRV_one {Ω : Type*} (n : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    elemSymmRV n 1 Z ω = ∑ k ∈ Finset.range n, Z k ω := by
  rw [elemSymmRV_apply, Finset.esymm_map_val, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ Z k ω) n

/-- General Maclaurin inequality for normalized elementary symmetric polynomials of nonnegative
reals: `(S_n^{(t)}(z) / n.choose t) ^ (1 / t) ≤ (S_n^{(s)}(z) / n.choose s) ^ (1 / s)` whenever
`1 ≤ s ≤ t ≤ n`. -/
theorem maclaurin_esymm_le {n s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) (htn : t ≤ n) {z : ℕ → ℝ}
    (hz : ∀ k < n, 0 ≤ z k) :
    (elemSymmRV n t (fun k (_ : Unit) ↦ z k) () / (n.choose t : ℝ)) ^ (1 / (t : ℝ)) ≤
      (elemSymmRV n s (fun k (_ : Unit) ↦ z k) () / (n.choose s : ℝ)) ^ (1 / (s : ℝ)) := by
  let κ : Fin n → ℝ := fun k ↦ z k.1
  have hκ : ∀ i : Fin n, 0 ≤ κ i := fun i ↦ hz i.1 i.isLt
  have hmac :=
    PaperLib.Geometry.GeometricFlow.maclaurin_normElemSymm (n := n) (s := s) (t := t) hs1 hst htn hκ
  rw [PaperLib.Geometry.GeometricFlow.normElemSymm_def,
    PaperLib.Geometry.GeometricFlow.normElemSymm_def,
    ← elemSymmRV_eq_elemSymmCurv n t (fun k (_ : Unit) ↦ z k) (),
    ← elemSymmRV_eq_elemSymmCurv n s (fun k (_ : Unit) ↦ z k) ()] at hmac
  exact hmac

/-- Maclaurin's inequality for normalized elementary symmetric polynomials of nonnegative reals:
`(S_n^{(d)}(z) / n.choose d) ^ (1 / d) ≤ (∑ k ∈ Finset.range n, z k) / n` whenever
`1 ≤ d ≤ n`. -/
theorem maclaurin_esymm_one_ge {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) {z : ℕ → ℝ}
    (hz : ∀ k < n, 0 ≤ z k) :
    (elemSymmRV n d (fun k (_ : Unit) ↦ z k) () / (n.choose d : ℝ)) ^ (1 / (d : ℝ)) ≤
      (∑ k ∈ Finset.range n, z k) / (n : ℝ) := by
  have h := maclaurin_esymm_le le_rfl hd1 hdn hz
  rwa [elemSymmRV_one, Nat.choose_one_right, Nat.cast_one, div_one, Real.rpow_one] at h

/-- A unit-mean real random variable `Z` satisfying `P {ω | Z ω = 1} < 1` is nondegenerate in the
sense that `0 < P {ω | Z ω ≠ c}` for every `c : ℝ`. -/
theorem nondegenerate_of_mean_eq_one_of_prob_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_mean : ∫ ω, Z ω ∂P = 1) (hZ_lt : P {ω | Z ω = 1} < 1) :
    ∀ c : ℝ, 0 < P {ω | Z ω ≠ c} := by
  intro c
  by_contra hle
  rw [not_lt, nonpos_iff_eq_zero] at hle
  have hae : Z =ᵐ[P] fun _ ↦ c := ae_iff.2 hle
  have hc : c = 1 := by
    calc
      c = ∫ _ω, c ∂P := by simp
      _ = ∫ ω, Z ω ∂P := (integral_congr_ae hae).symm
      _ = 1 := hZ_mean
  subst hc
  have hmeas_eq : MeasurableSet {ω : Ω | Z ω = 1} := measurableSet_eq_fun hZ_meas measurable_const
  have hcompl : {ω : Ω | Z ω ≠ 1} = {ω : Ω | Z ω = 1}ᶜ := by ext ω; simp
  have h1 : P {ω | Z ω = 1} = 1 := by
    have hprob := measure_compl hmeas_eq (measure_ne_top P _)
    rw [← hcompl, hle, measure_univ] at hprob
    have hadd := congrArg (· + P {ω | Z ω = 1}) hprob
    rw [zero_add,
      tsub_add_cancel_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)] at hadd
    exact hadd
  exact absurd h1 hZ_lt.ne

/-! ### Elementary scalar inequalities, `TendstoInMeasure`, and `IdentDistrib` helpers -/

lemma cos_nonneg_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ Real.cos x := by
  have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

lemma log_add_one_sub_div_le_small {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.log (1 + x) - x / (1 + x) - (3 / 4 : ℝ) * x ^ 2 / (1 + x) ≤ -(x ^ 2 / 36) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t / (1 + t) - (3 / 4 : ℝ) * t ^ 2 / (1 + t) +
    t ^ 2 / 36
  have hf_cont : ContinuousOn f (Icc 0 2) := by
    refine (((ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1]).sub
      (continuousOn_id.div (by fun_prop) fun t ht ↦ by linarith [ht.1])).sub
      ((continuousOn_const.mul (continuousOn_id.pow 2)).div (by fun_prop) fun t ht ↦ by
        linarith [ht.1])).add (by fun_prop)
  have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) 2),
      HasDerivAt f (t * (-16 - 23 * t + 2 * t ^ 2) / (36 * (1 + t) ^ 2)) t := by
    rw [interior_Icc]; intro t ht
    have hpos : 1 + t ≠ 0 := by linarith [ht.1]
    have h1p : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    have hd1 : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + t) ^ 2) t := by
      convert (hasDerivAt_id' t).fun_div h1p hpos using 1; field_simp [hpos]; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ (3 / 4 : ℝ) * s ^ 2 / (1 + s))
        ((3 / 4 : ℝ) * (2 * t + t ^ 2) / (1 + t) ^ 2) t := by
      convert (((hasDerivAt_id' t).fun_pow 2).const_mul (3 / 4 : ℝ)).fun_div h1p hpos using 1
      field_simp [hpos]; ring
    convert ((h1p.log hpos).fun_sub hd1 |>.fun_sub hd2).fun_add
      (((hasDerivAt_id' t).fun_pow 2).div_const 36) using 1
    field_simp [hpos]; ring
  have hanti : AntitoneOn f (Icc 0 2) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 2) hf_cont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hderiv t ht).deriv]; rw [interior_Icc] at ht
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.1, ht.2]) (by positivity)
  have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
  simp only [f, add_zero, Real.log_one, zero_div, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hle
  linarith

lemma log_add_one_sub_div_le_large {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.log (1 + x) - x / (1 + x) - (3 / 4 : ℝ) * x ^ 2 / (1 + x) ≤ -(x / 72) := by
  rcases le_or_gt x 2 with hx2 | hx2
  · have := log_add_one_sub_div_le_small (by linarith) hx2; nlinarith
  · let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t / (1 + t) - (3 / 4 : ℝ) * t ^ 2 / (1 + t) +
      t / 72
    have hh_cont : ContinuousOn h (Ici 2) := by
      refine (((ContinuousOn.log (by fun_prop) fun t ht ↦ by
          linarith [show (2 : ℝ) ≤ t from ht]).sub
        (continuousOn_id.div (by fun_prop) fun t ht ↦ by
          linarith [show (2 : ℝ) ≤ t from ht])).sub
        ((continuousOn_const.mul (continuousOn_id.pow 2)).div (by fun_prop) fun t ht ↦ by
          linarith [show (2 : ℝ) ≤ t from ht])).add (by fun_prop)
    have hderiv : ∀ t ∈ interior (Ici (2 : ℝ)),
        HasDerivAt h ((1 - 34 * t - 53 * t ^ 2) / (72 * (1 + t) ^ 2)) t := by
      rw [interior_Ici]; intro t ht
      have hpos : 1 + t ≠ 0 := by linarith [show (2 : ℝ) < t from ht]
      have h1p : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
      have hd1 : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + t) ^ 2) t := by
        convert (hasDerivAt_id' t).fun_div h1p hpos using 1; field_simp [hpos]; ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ (3 / 4 : ℝ) * s ^ 2 / (1 + s))
          ((3 / 4 : ℝ) * (2 * t + t ^ 2) / (1 + t) ^ 2) t := by
        convert (((hasDerivAt_id' t).fun_pow 2).const_mul (3 / 4 : ℝ)).fun_div h1p hpos using 1
        field_simp [hpos]; ring
      convert ((h1p.log hpos).fun_sub hd1 |>.fun_sub hd2).fun_add
        ((hasDerivAt_id' t).div_const (72 : ℝ)) using 1
      field_simp [hpos]; ring
    have hanti : AntitoneOn h (Ici 2) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 2) hh_cont
        (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hderiv t ht).deriv]; rw [interior_Ici] at ht
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [show (2 : ℝ) < t from ht])
          (by positivity)
    have h2 : h 2 ≤ 0 := by
      have := log_add_one_sub_div_le_small (x := 2) (by norm_num) le_rfl
      dsimp only [h]; linarith
    have hx_le := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx2.le) hx2.le
    dsimp only [h] at h2 hx_le; linarith

lemma zero_le_inv_sub_one_add_log {r : ℝ} (hr : 0 < r) :
    0 ≤ 1 / r - 1 + Real.log r := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
  rw [Real.log_inv, ← one_div] at h; linarith

lemma inv_sub_one_add_log_le {r : ℝ} (hr : 0 < r) :
    1 / r - 1 + Real.log r ≤ (r - 1) ^ 2 / r := by
  have h := Real.log_le_sub_one_of_pos hr
  have h2 : 1 / r - 1 + (r - 1) = (r - 1) ^ 2 / r := by field_simp [hr.ne']; ring
  linarith

lemma identDistrib_measureReal_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IdentDistrib X Y P P) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (X ⁻¹' s) = P.real (Y ⁻¹' s) := by
  rw [measureReal_def, measureReal_def, hXY.measure_mem_eq hs]

lemma tendstoInMeasure_zero_iff_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} :
    TendstoInMeasure P f atTop 0 ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0) := by
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]

lemma tendstoInMeasure_one_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} :
    TendstoInMeasure P f atTop 1 ↔ TendstoInMeasure P (fun n ω ↦ f n ω - 1) atTop 0 := by
  simp only [MeasureTheory.tendstoInMeasure_iff_norm, Pi.one_apply, Pi.zero_apply, sub_zero]

lemma tendstoInMeasure_comp_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {m : ℕ → ℕ}
    (hf : TendstoInMeasure P f atTop g) (hm : Tendsto m atTop atTop) :
    TendstoInMeasure P (fun l ω ↦ f (m l) ω) atTop g := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  exact (hf ε hε).comp hm

lemma tendstoInMeasure_zero_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hle : ∀ᶠ n in atTop, ∀ ω, |g n ω| ≤ |f n ω|) :
    TendstoInMeasure P g atTop 0 := by
  rw [tendstoInMeasure_zero_iff_measureReal] at hf ⊢
  intro ε hε
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hf ε hε)
  filter_upwards [hle] with n hn
  exact measureReal_mono fun ω (hω : ε ≤ |g n ω|) ↦ hω.trans (hn ω)

lemma tendstoInMeasure_zero_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω + g n ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_measureReal] at hf hg ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using (hf (ε / 2) (by linarith)).add (hg (ε / 2) (by linarith)))
  refine (measureReal_mono (s₁ := {ω | ε ≤ |f n ω + g n ω|})
    (s₂ := {ω | ε / 2 ≤ |f n ω|} ∪ {ω | ε / 2 ≤ |g n ω|}) fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _)
  by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  linarith [abs_add_le (f n ω) (g n ω), show ε ≤ |f n ω + g n ω| from hω]

lemma tendstoInMeasure_zero_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω - g n ω) atTop 0 := by
  simp_rw [sub_eq_add_neg]
  exact tendstoInMeasure_zero_add hf
    (tendstoInMeasure_zero_of_abs_le hg (Filter.Eventually.of_forall fun _ _ ↦ by simp))

lemma tendstoInMeasure_zero_const_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} (c : ℝ)
    (hf : TendstoInMeasure P f atTop 0) :
    TendstoInMeasure P (fun n ω ↦ c * f n ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_measureReal] at hf ⊢
  intro ε hε
  rcases eq_or_ne c 0 with rfl | hc
  · simp [not_le.2 hε]
  · simp_rw [show ∀ n, {ω | ε ≤ |c * f n ω|} = {ω | ε / |c| ≤ |f n ω|} from fun n ↦ by
      ext ω; simp only [mem_ofPred_eq, abs_mul, div_le_iff₀' (abs_pos.2 hc)]]
    exact hf (ε / |c|) (div_pos hε (abs_pos.2 hc))

lemma tendstoInMeasure_zero_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω * g n ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_measureReal] at hf hg ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using
      (hf √ε (Real.sqrt_pos.2 hε)).add (hg √ε (Real.sqrt_pos.2 hε)))
  refine (measureReal_mono (s₁ := {ω | ε ≤ |f n ω * g n ω|})
    (s₂ := {ω | √ε ≤ |f n ω|} ∪ {ω | √ε ≤ |g n ω|}) fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _)
  by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  have hm := mul_lt_mul'' hnot.1 hnot.2 (abs_nonneg _) (abs_nonneg _)
  rw [Real.mul_self_sqrt hε.le, ← abs_mul] at hm
  linarith [show ε ≤ |f n ω * g n ω| from hω]

lemma tendstoInMeasure_zero_mul_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 1) :
    TendstoInMeasure P (fun n ω ↦ f n ω * g n ω) atTop 0 := by
  have heq : (fun n ω ↦ f n ω * g n ω) = fun n ω ↦ f n ω * (g n ω - 1) + f n ω := by
    ext n ω; ring
  rw [heq]
  exact tendstoInMeasure_zero_add
    (tendstoInMeasure_zero_mul hf (tendstoInMeasure_one_iff.1 hg)) hf

lemma tendstoInMeasure_zero_div_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 1) :
    TendstoInMeasure P (fun n ω ↦ f n ω / g n ω) atTop 0 := by
  rw [tendstoInMeasure_one_iff, tendstoInMeasure_zero_iff_measureReal] at hg
  rw [tendstoInMeasure_zero_iff_measureReal] at hf ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using (hf (ε / 2) (by linarith)).add (hg (1 / 2) (by norm_num)))
  refine (measureReal_mono (s₁ := {ω | ε ≤ |f n ω / g n ω|})
    (s₂ := {ω | ε / 2 ≤ |f n ω|} ∪ {ω | 1 / 2 ≤ |g n ω - 1|}) fun ω hω ↦ ?_).trans
    (measureReal_union_le {ω | ε / 2 ≤ |f n ω|} {ω | 1 / 2 ≤ |g n ω - 1|})
  by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  have hg_ge : (1 / 2 : ℝ) < |g n ω| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (g n ω)
    rw [abs_one, abs_sub_comm] at this; linarith
  have hmul : |f n ω| / |g n ω| < ε :=
    (div_lt_iff₀ (show 0 < |g n ω| by linarith)).2 (by nlinarith [hnot.1, hg_ge])
  rw [← abs_div] at hmul; linarith [show ε ≤ |f n ω / g n ω| from hω]

lemma tendstoInMeasure_log_of_tendstoInMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 1) :
    TendstoInMeasure P (fun n ω ↦ Real.log (f n ω)) atTop 0 := by
  rw [tendstoInMeasure_one_iff, tendstoInMeasure_zero_iff_measureReal] at hf
  rw [tendstoInMeasure_zero_iff_measureReal]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhds_iff.1 <|
    (ContinuousAt.tendsto (Real.continuousAt_log one_ne_zero)).eventually
      (Metric.ball_mem_nhds (Real.log 1) hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hf δ hδ_pos)
  by_contra hlt
  have hlog := hδ_lt (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact not_le.1 hlt))
  change dist (Real.log (f n ω)) (Real.log 1) < ε at hlog
  rw [Real.log_one, Real.dist_eq, sub_zero] at hlog
  exact absurd (show ε ≤ |Real.log (f n ω)| from hω) (not_le.2 hlog)

lemma tendstoInMeasure_exp_of_tendstoInMeasure_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) :
    TendstoInMeasure P (fun n ω ↦ Real.exp (f n ω)) atTop 1 := by
  rw [tendstoInMeasure_one_iff, tendstoInMeasure_zero_iff_measureReal]
  rw [tendstoInMeasure_zero_iff_measureReal] at hf; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhds_iff.1 <|
    (Real.continuous_exp.continuousAt (x := 0)).eventually (Metric.ball_mem_nhds (Real.exp 0) hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (hf δ hδ_pos)
  by_contra hlt
  have hexp := hδ_lt (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact not_le.1 hlt))
  change dist (Real.exp (f n ω)) (Real.exp 0) < ε at hexp
  rw [Real.exp_zero, Real.dist_eq] at hexp
  exact absurd (show ε ≤ |Real.exp (f n ω) - 1| from hω) (not_le.2 hexp)

lemma tendstoInMeasure_zero_of_congr_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0)
    (hdiff : Tendsto (fun n ↦ P.real {ω | f n ω ≠ g n ω}) atTop (𝓝 0)) :
    TendstoInMeasure P g atTop 0 := by
  rw [tendstoInMeasure_zero_iff_measureReal] at hf ⊢; intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using (hf ε hε).add hdiff)
  refine (measureReal_mono (s₁ := {ω | ε ≤ |g n ω|})
    (s₂ := {ω | ε ≤ |f n ω|} ∪ {ω | f n ω ≠ g n ω}) fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _)
  by_cases heq : f n ω = g n ω
  · left; change ε ≤ |g n ω| at hω; change ε ≤ |f n ω|; rwa [heq]
  · right; exact heq

lemma tendstoInMeasure_zero_of_squeeze {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f l u : ℕ → Ω → ℝ}
    (hl : TendstoInMeasure P l atTop 0) (hu : TendstoInMeasure P u atTop 0)
    (hbound : ∀ᶠ n in atTop, ∀ ω, l n ω ≤ f n ω ∧ f n ω ≤ u n ω) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_zero_iff_measureReal] at hl hu ⊢; intro ε hε
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (hl (ε / 2) (by linarith)).add (hu (ε / 2) (by linarith)))
  filter_upwards [hbound] with n hn
  refine (measureReal_mono (s₁ := {ω | ε ≤ |f n ω|})
    (s₂ := {ω | ε / 2 ≤ |l n ω|} ∪ {ω | ε / 2 ≤ |u n ω|}) fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _)
  by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  have ⟨h1, h2⟩ := hn ω
  have : |f n ω| < ε / 2 :=
    abs_lt.2 ⟨by linarith [(abs_lt.1 hnot.1).1], by linarith [(abs_lt.1 hnot.2).2]⟩
  linarith [show ε ≤ |f n ω| from hω]

/-! ### Lévy concentration, Feige–Kolmogorov–Rogozin lower bound, and `d^2 = o(n)` -/

private lemma exists_levyConcInterval_lt_one_of_nondegenerate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nondeg : ∀ c : ℝ, 0 < P {ω | X ω ≠ c}) :
    ∃ L > 0, L ≤ 1 ∧ levyConcInterval X P L < 1 := by
  by_contra hnone; push Not at hnone
  have hfull : ∀ m : ℕ, levyConcInterval X P (1 / (m + 1 : ℝ)) = 1 := fun m ↦
    le_antisymm (levyConcInterval_le_one X P _)
      (hnone _ (by positivity) (div_le_self zero_le_one (by linarith)))
  have hbdd : ∀ r : ℝ, BddAbove (Set.range fun a : ℝ ↦ P.real {ω | X ω ∈ Set.Icc a (a + r)}) :=
    fun _ ↦ ⟨1, Set.forall_mem_range.2 fun _ ↦ measureReal_le_one⟩
  have hchoice : ∀ m : ℕ, ∃ t : ℝ,
      1 - 1 / (m + 2 : ℝ) < P.real {ω | |X ω - t| < 1 / (m + 1 : ℝ)} := fun m ↦ by
    let r : ℝ := 1 / (m + 1 : ℝ)
    have hr_pos : 0 < r := by positivity
    have hlt : 1 - 1 / (m + 2 : ℝ) < levyConcInterval X P r := by
      rw [hfull m]; linarith [show (0 : ℝ) < 1 / (m + 2 : ℝ) by positivity]
    rw [levyConcInterval_def] at hlt
    obtain ⟨a, ha⟩ := (lt_ciSup_iff (hbdd _)).1 hlt
    refine ⟨a + r / 2, lt_of_lt_of_le ha (measureReal_mono fun ω hω ↦ ?_)⟩
    simp only [Set.mem_Icc, Set.mem_ofPred_eq] at hω ⊢
    rw [abs_lt]
    exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  choose t ht using hchoice
  have hdiff_le : ∀ m₁ m₂ : ℕ, 2 ≤ m₁ → 2 ≤ m₂ →
      |t m₁ - t m₂| < 1 / (m₁ + 1 : ℝ) + 1 / (m₂ + 1 : ℝ) := by
    intro m₁ m₂ hm₁ hm₂
    let A₁ : Set Ω := {ω | |X ω - t m₁| < 1 / (m₁ + 1 : ℝ)}
    let A₂ : Set Ω := {ω | |X ω - t m₂| < 1 / (m₂ + 1 : ℝ)}
    have h1 : (2 / 3 : ℝ) < P.real A₁ := by
      have : 1 / (m₁ + 2 : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4 ≤ m₁ + 2))
      linarith [ht m₁]
    have h2 : (2 / 3 : ℝ) < P.real A₂ := by
      have : 1 / (m₂ + 2 : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4 ≤ m₂ + 2))
      linarith [ht m₂]
    have hne : (A₁ ∩ A₂).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hunion := measureReal_union (Set.disjoint_iff_inter_eq_empty.2 hempty)
        (measurableSet_lt (continuous_abs.measurable.comp (hX_meas.sub measurable_const))
          measurable_const) (μ := P)
      linarith [measureReal_le_one (μ := P) (s := A₁ ∪ A₂)]
    obtain ⟨ω, hω₁, hω₂⟩ := hne
    have htri : |t m₁ - t m₂| ≤ |X ω - t m₁| + |X ω - t m₂| := by
      simpa [abs_sub_comm (t m₁) (X ω), sub_add_sub_cancel] using
        abs_add_le (t m₁ - X ω) (X ω - t m₂)
    linarith [show |X ω - t m₁| < 1 / (m₁ + 1 : ℝ) from hω₁,
      show |X ω - t m₂| < 1 / (m₂ + 1 : ℝ) from hω₂]
  have hcauchy : CauchySeq t := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
    refine ⟨max N 2, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    have h1 : 1 / (m + 1 : ℝ) < ε / 2 := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : N + 1 ≤ m + 1))) hN
    have h2 : 1 / (n + 1 : ℝ) < ε / 2 := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : N + 1 ≤ n + 1))) hN
    exact (hdiff_le m n (le_trans (le_max_right _ _) hm)
      (le_trans (le_max_right _ _) hn)).trans (by linarith)
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hball_one : ∀ k : ℕ, P {ω | 1 / (k + 1 : ℝ) ≤ |X ω - c|} = 0 := fun k ↦ by
    let δ : ℝ := 1 / (k + 1 : ℝ)
    have hδ : 0 < δ := by positivity
    have hge1 : 1 ≤ P.real {ω | |X ω - c| < δ} := by
      have hev : ∀ᶠ m : ℕ in atTop, 1 - 1 / ((m : ℝ) + 2) ≤ P.real {ω | |X ω - c| < δ} := by
        have h1 : ∀ᶠ m : ℕ in atTop, |t m - c| < δ / 2 :=
          (Metric.tendsto_nhds.1 hc) (δ / 2) (by linarith)
        have h2 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < δ / 2 :=
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).eventually
            (gt_mem_nhds (by linarith))
        filter_upwards [h1, h2] with m hm1 hm2
        have hsub : {ω | |X ω - t m| < 1 / (m + 1 : ℝ)} ⊆ {ω | |X ω - c| < δ} := fun ω hω ↦ by
          have htri : |X ω - c| ≤ |X ω - t m| + |t m - c| := by
            simpa [sub_add_sub_cancel] using abs_add_le (X ω - t m) (t m - c)
          have hω' : |X ω - t m| < 1 / ((m : ℝ) + 1) := by
            simpa [Nat.cast_add, Nat.cast_one] using hω
          have hm2' : 1 / ((m : ℝ) + 1) < δ / 2 := by convert hm2 using 2
          exact lt_of_le_of_lt htri (by linarith)
        exact le_trans (by simpa using (ht m).le) (measureReal_mono hsub)
      have hlim : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      rw [sub_zero] at hlim
      exact le_of_tendsto hlim hev
    have hp_one : P {ω | |X ω - c| < δ} = 1 := by
      have := congrArg ENNReal.ofReal (le_antisymm measureReal_le_one hge1)
      rwa [ofReal_measureReal, ENNReal.ofReal_one] at this
    have hmeas_ball : MeasurableSet {ω | |X ω - c| < δ} :=
      measurableSet_lt (continuous_abs.measurable.comp (hX_meas.sub measurable_const))
        measurable_const
    rw [show {ω | δ ≤ |X ω - c|} = {ω | |X ω - c| < δ}ᶜ by ext ω; simp,
      measure_compl hmeas_ball (measure_ne_top P _), hp_one, measure_univ, tsub_self]
  have hunion : {ω | X ω ≠ c} = ⋃ k : ℕ, {ω | 1 / (k + 1 : ℝ) ≤ |X ω - c|} := by
    ext ω; simp only [mem_ofPred_eq, ne_eq, mem_iUnion]
    exact ⟨fun hne ↦ by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_sub_pos.2 hne); exact ⟨k, hk.le⟩,
      fun ⟨k, hk⟩ hEq ↦ by
        rw [hEq, sub_self, abs_zero] at hk
        linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]⟩
  have hzero : P {ω | X ω ≠ c} = 0 := by rw [hunion]; exact measure_iUnion_null hball_one
  exact absurd (hX_nondeg c) (by rw [hzero]; exact lt_irrefl _)

lemma exists_lower_tail_of_nondegenerate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c}) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ n ≥ N, (1 / 26 : ℝ) ≤
        P.real {ω | (∑ k ∈ Finset.range n, Z k ω) < (n : ℝ) - γ * Real.sqrt n} := by
  obtain ⟨L₀, hL₀_pos, hL₀_le, hq_lt⟩ :=
    exists_levyConcInterval_lt_one_of_nondegenerate (hZ_meas 0) hZ_nondeg
  let q := levyConcInterval (Z 0) P L₀
  have hq_sub_pos : 0 < 1 - q := sub_pos.2 hq_lt
  let C := ProbabilityTheory.kolmogorovRogozinConst
  have hC_pos : 0 < C := ProbabilityTheory.kolmogorovRogozinConst_pos
  let γ := L₀ * Real.sqrt (1 - q) / (52 * C)
  have hγ_pos : 0 < γ := by positivity
  let N := Nat.ceil ((2 / γ) ^ 2) + 1
  refine ⟨γ, hγ_pos, N, by omega, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h2_le : 2 ≤ γ * Real.sqrt n := (div_le_iff₀' hγ_pos).1 <| by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / γ)]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.2 (by omega)))
  have hfeige := ProbabilityTheory.feige_sum_nonneg_le_mean_add_one n hZ_indep
    (fun k _ ↦ hZ_meas k) (fun k _ ↦ Filter.Eventually.of_forall (hZ_nonneg k))
    (fun k _ ↦ (hZ_ident k).symm.integrable_iff.1 hZ_int)
    (fun k _ ↦ by rw [(hZ_ident k).integral_eq, hZ_mean])
  simp_rw [fun k ↦ (hZ_ident k).integral_eq, hZ_mean, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hfeige
  let L := γ * Real.sqrt n + 1
  have hsum_lam : ∑ k ∈ Finset.range n, L₀ ^ 2 * (1 - levyConcInterval (Z k) P L₀) =
      (n : ℝ) * (L₀ ^ 2 * (1 - q)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [(hZ_ident k).levyConcInterval_eq],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hkr_le := hZ_indep.levyConcInterval_sum_le_rpow_neg_half (Finset.range n)
    (fun k _ ↦ hZ_meas k) (by positivity : 0 < L) (l := fun _ ↦ L₀)
    (fun _ _ ↦ ⟨hL₀_pos, by dsimp only [L]; linarith⟩) (by rw [hsum_lam]; positivity)
  rw [hsum_lam] at hkr_le
  have hrpow_eq : ((n : ℝ) * (L₀ ^ 2 * (1 - q))) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt n * L₀ * Real.sqrt (1 - q))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_mul (sq_nonneg L₀), Real.sqrt_sq hL₀_pos.le,
      mul_assoc]
  have hkr_126 : levyConcInterval (fun ω ↦ ∑ k ∈ Finset.range n, Z k ω) P L ≤ 1 / 26 := by
    refine hkr_le.trans ?_; rw [hrpow_eq, ← div_eq_mul_inv]
    have h1 : C * L / (Real.sqrt n * L₀ * Real.sqrt (1 - q)) ≤
        C * (2 * γ * Real.sqrt n) / (Real.sqrt n * L₀ * Real.sqrt (1 - q)) := by
      gcongr; dsimp only [L]; linarith
    have h2 : C * (2 * γ * Real.sqrt n) / (Real.sqrt n * L₀ * Real.sqrt (1 - q)) = 1 / 26 := by
      dsimp only [γ]
      field_simp [(Real.sqrt_pos.2 hn_pos).ne', hL₀_pos.ne', (Real.sqrt_pos.2 hq_sub_pos).ne',
        hC_pos.ne']; ring
    linarith
  have hmid_le : P.real {ω | (n : ℝ) - γ * Real.sqrt n ≤ ∑ k ∈ Finset.range n, Z k ω ∧
      ∑ k ∈ Finset.range n, Z k ω ≤ (n : ℝ) + 1} ≤ 1 / 26 := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((measureReal_mem_Icc_le_levyConcInterval (fun ω ↦ ∑ k ∈ Finset.range n, Z k ω) P
        ((n : ℝ) - γ * Real.sqrt n) L).trans hkr_126)
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hω ⊢
    exact ⟨hω.1, by dsimp only [L]; linarith [hω.2]⟩
  have hcov : {ω | ∑ k ∈ Finset.range n, Z k ω ≤ (n : ℝ) + 1} ⊆
      {ω | ∑ k ∈ Finset.range n, Z k ω < (n : ℝ) - γ * Real.sqrt n} ∪
      {ω | (n : ℝ) - γ * Real.sqrt n ≤ ∑ k ∈ Finset.range n, Z k ω ∧
        ∑ k ∈ Finset.range n, Z k ω ≤ (n : ℝ) + 1} := fun ω hω ↦ by
    by_cases hlt : ∑ k ∈ Finset.range n, Z k ω < (n : ℝ) - γ * Real.sqrt n
    · exact Or.inl hlt
    · exact Or.inr ⟨not_lt.1 hlt, hω⟩
  have := (measureReal_mono (μ := P) hcov).trans (measureReal_union_le _ _)
  linarith

lemma subseq_d_sq_div_tendsto_zero_of_iv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c})
    {d m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ l, 1 ≤ m l)
    (hiv : ∀ ε : ℝ, 0 < ε → Tendsto (fun l ↦ P.real {ω |
        (d (m l) : ℝ) * ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1) < -ε})
      atTop (𝓝 0)) :
    Tendsto (fun l ↦ (d (m l) : ℝ) ^ 2 / (m l : ℝ)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ_pos, N, _, htail⟩ := exists_lower_tail_of_nondegenerate hZ_meas hZ_indep hZ_ident
    hZ_nonneg hZ_int hZ_mean hZ_nondeg
  rw [Metric.tendsto_nhds]; intro c hc; by_contra hnot
  have hfreq : ∃ᶠ l in atTop, c ≤ (d (m l) : ℝ) ^ 2 / (m l : ℝ) :=
    (not_eventually.1 hnot).mono fun l hl ↦ le_of_not_gt <| by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hl
  let ε := γ * Real.sqrt c
  have hev1 : ∀ᶠ l in atTop, N ≤ m l := hm_top.eventually (eventually_ge_atTop N)
  have hev2 : ∀ᶠ l in atTop,
      P.real {ω | (d (m l) : ℝ) * ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1) < -ε} <
        (1 / 26 : ℝ) :=
    (hiv ε (mul_pos hγ_pos (Real.sqrt_pos.2 hc))).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨l, hcl, hmN, hlt26⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
  have hm_pos_r : (0 : ℝ) < m l := Nat.cast_pos.2 (hm_pos l)
  have hd_ge : Real.sqrt c * Real.sqrt (m l) ≤ (d (m l) : ℝ) :=
    (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).1 <| by
      rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hm_pos_r.le]; exact (le_div_iff₀ hm_pos_r).1 hcl
  have hsub :
      {ω | (∑ k ∈ Finset.range (m l), Z k ω) < (m l : ℝ) - γ * Real.sqrt (m l)} ⊆
        {ω | (d (m l) : ℝ) * ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1) < -ε} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
    have h1 : (∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1 <
        -γ * Real.sqrt (m l) / (m l : ℝ) := by
      rw [div_sub_one hm_pos_r.ne', div_lt_div_iff_of_pos_right hm_pos_r]; linarith
    have hd_pos : 0 < (d (m l) : ℝ) :=
      lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hm_pos_r)) hd_ge
    have h2 := mul_lt_mul_of_pos_left h1 hd_pos
    have h3 : ε ≤ (d (m l) : ℝ) * (γ * Real.sqrt (m l) / (m l : ℝ)) := by
      calc ε = (Real.sqrt c * Real.sqrt (m l)) * (γ * Real.sqrt (m l) / (m l : ℝ)) := by
            dsimp only [ε]; field_simp [hm_pos_r.ne']; rw [Real.sq_sqrt hm_pos_r.le]
        _ ≤ _ := by gcongr
    linarith [show (d (m l) : ℝ) * (-γ * Real.sqrt (m l) / (m l : ℝ)) =
      -((d (m l) : ℝ) * (γ * Real.sqrt (m l) / (m l : ℝ))) by ring]
  linarith [(htail (m l) hmN).trans (measureReal_mono hsub)]

lemma subseq_iv_of_i
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    {d m : ℕ → ℕ} (hd_bounds : ∀ l, 1 ≤ d (m l) ∧ d (m l) ≤ m l)
    (hi : TendstoInMeasure P
      (fun l ω ↦ elemSymmRV (m l) (d (m l)) Z ω / ((m l).choose (d (m l)) : ℝ)) atTop 1) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun l ↦ P.real {ω |
        (d (m l) : ℝ) * ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1) < -ε})
      atTop (𝓝 0) := by
  intro ε hε
  rw [tendstoInMeasure_one_iff, tendstoInMeasure_zero_iff_measureReal] at hi
  let δ := 1 - Real.exp (-ε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun l ↦ measureReal_mono fun ω hω ↦ ?_)
    (hi δ (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))))
  simp only [mem_ofPred_eq] at hω ⊢
  have hd1 := (hd_bounds l).1; have hdn := (hd_bounds l).2
  have hch_pos : (0 : ℝ) < ((m l).choose (d (m l)) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hdn)
  have hS_nonneg : 0 ≤ elemSymmRV (m l) (d (m l)) Z ω / ((m l).choose (d (m l)) : ℝ) := by
    rw [elemSymmRV_apply, Finset.esymm_map_val]
    exact div_nonneg (Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun k _ ↦ hZ_nonneg k.1 ω)
      hch_pos.le
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · rw [← hS0, zero_sub, abs_neg, abs_one]; dsimp only [δ]; linarith [Real.exp_pos (-ε)]
  · have hmac := maclaurin_esymm_one_ge hd1 hdn (z := fun k ↦ Z k ω) (fun k _ ↦ hZ_nonneg k ω)
    have hunit : elemSymmRV (m l) (d (m l)) (fun k (_ : Unit) ↦ Z k ω) () =
        elemSymmRV (m l) (d (m l)) Z ω := by simp [elemSymmRV_apply]
    rw [hunit] at hmac
    have hd_rpos : (0 : ℝ) < (d (m l) : ℝ) := Nat.cast_pos.2 hd1
    have hpow_le : elemSymmRV (m l) (d (m l)) Z ω / ((m l).choose (d (m l)) : ℝ) ≤
        ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ)) ^ (d (m l) : ℝ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hS_nonneg _) hmac hd_rpos.le
      rwa [← Real.rpow_mul hS_nonneg, one_div_mul_cancel hd_rpos.ne', Real.rpow_one] at h1
    have hmean_nonneg : 0 ≤ (∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ ↦ hZ_nonneg k ω) (Nat.cast_nonneg _)
    have hexp_le : (∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) ≤
        Real.exp ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1) := by
      linarith [Real.add_one_le_exp ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1)]
    have hpow_exp : ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ)) ^ (d (m l) : ℝ) ≤
        Real.exp (-ε) := by
      calc ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ)) ^ (d (m l) : ℝ)
          ≤ (Real.exp ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1)) ^ (d (m l) : ℝ) :=
            Real.rpow_le_rpow hmean_nonneg hexp_le hd_rpos.le
        _ = Real.exp ((d (m l) : ℝ) * ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1)) := by
            rw [← Real.exp_mul, mul_comm]
        _ ≤ Real.exp (-ε) := Real.exp_le_exp.2 hω.le
    have hlt1 : elemSymmRV (m l) (d (m l)) Z ω / ((m l).choose (d (m l)) : ℝ) < 1 :=
      lt_of_le_of_lt (hpow_le.trans hpow_exp) (Real.exp_lt_one_iff.2 (by linarith))
    rw [abs_of_neg (sub_neg.2 hlt1), neg_sub]; dsimp only [δ]; linarith

lemma iv_of_ii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {d m : ℕ → ℕ}
    (hii : TendstoInMeasure P
      (fun l ω ↦ (d (m l) : ℝ) * ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1)) atTop 0) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun l ↦ P.real {ω |
        (d (m l) : ℝ) * ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1) < -ε})
      atTop (𝓝 0) := by
  intro ε hε; rw [tendstoInMeasure_zero_iff_measureReal] at hii
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun l ↦ measureReal_mono fun ω hω ↦ ?_)
    (hii ε hε)
  simp only [mem_ofPred_eq] at hω ⊢; rw [abs_of_neg (by linarith)]; linarith

lemma d_sq_div_tendsto_zero_of_iii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nonneg : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable Z P) (hZ_mean : ∫ ω, Z ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hiii1 : Tendsto (fun n ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z ω}, Z ω ∂P)
      atTop (𝓝 0))
    (hiii2 : Tendsto (fun n ↦
        ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}, Z ω ^ 2 ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have htail_zero : Tendsto
      (fun n : ℕ ↦ ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z ω}, Z ω ∂P) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ setIntegral_nonneg
      (measurableSet_lt measurable_const (measurable_const.mul hZ_meas))
      fun ω _ ↦ hZ_nonneg ω) ?_ hiii1
    filter_upwards [eventually_ge_atTop 1] with n hn1
    exact le_mul_of_one_le_left (setIntegral_nonneg
      (measurableSet_lt measurable_const (measurable_const.mul hZ_meas)) fun ω _ ↦ hZ_nonneg ω)
      (Nat.one_le_cast.2 (hd_bounds n hn1).1)
  have htrunc_one : Tendsto
      (fun n : ℕ ↦ ∫ ω in {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}, Z ω ∂P) atTop (𝓝 1) := by
    have heq : ∀ n : ℕ, ∫ ω in {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}, Z ω ∂P =
        1 - ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z ω}, Z ω ∂P := fun n ↦ by
      have hm1 : MeasurableSet {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)} :=
        measurableSet_le (measurable_const.mul hZ_meas) measurable_const
      have hcompl : {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}ᶜ = {ω | (n : ℝ) < (d n : ℝ) * Z ω} := by
        ext ω; simp [not_le]
      have hadd := integral_add_compl hm1 hZ_int
      rw [hcompl, hZ_mean] at hadd; linarith
    simp_rw [heq]; simpa only [sub_zero] using tendsto_const_nhds.sub htail_zero
  have hcs : ∀ n : ℕ, 1 ≤ n →
      (∫ ω in {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}, Z ω ∂P) ^ 2 ≤
        ∫ ω in {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}, Z ω ^ 2 ∂P := fun n hn1 ↦ by
    let S := {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}
    have hS : MeasurableSet S := measurableSet_le (measurable_const.mul hZ_meas) measurable_const
    have hd_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd_bounds n hn1).1
    have hnd_nn : 0 ≤ (n : ℝ) / (d n : ℝ) := by positivity
    have hZ2_int : IntegrableOn (fun ω ↦ Z ω ^ 2) S P :=
      (integrable_const (((n : ℝ) / (d n : ℝ)) ^ 2)).integrableOn.mono'
        (hZ_meas.pow_const 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem hS fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (sq_le_sq₀ (hZ_nonneg ω) hnd_nn).2 ((le_div_iff₀' hd_pos).2 hω))
    let c := ∫ ω in S, Z ω ∂P
    have h0 : 0 ≤ ∫ ω in S, (Z ω - c) ^ 2 ∂P := setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _
    have hsub_int : IntegrableOn (fun ω ↦ Z ω ^ 2 - 2 * c * Z ω) S P :=
      hZ2_int.sub (hZ_int.integrableOn.const_mul (2 * c))
    have hexp : ∫ ω in S, (Z ω - c) ^ 2 ∂P =
        (∫ ω in S, Z ω ^ 2 ∂P) - 2 * c * (∫ ω in S, Z ω ∂P) + c ^ 2 * P.real S := by
      have heq : (fun ω ↦ (Z ω - c) ^ 2) = fun ω ↦ (Z ω ^ 2 - 2 * c * Z ω) + c ^ 2 := by
        ext ω; ring
      rw [heq, integral_add hsub_int integrableOn_const,
        integral_sub hZ2_int (hZ_int.integrableOn.const_mul (2 * c)), integral_const_mul,
        setIntegral_const, smul_eq_mul, mul_comm (P.real S)]
    rw [hexp] at h0
    have hP_le : P.real S ≤ 1 := measureReal_le_one
    nlinarith [sq_nonneg c]
  have hsqrt2_lt : (1 / √2 : ℝ) < 1 :=
    (div_lt_one (Real.sqrt_pos.2 (by norm_num))).2 (Real.lt_sqrt_of_sq_lt (by norm_num))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa using hiii2.const_mul 2)
  filter_upwards
    [htrunc_one.eventually (lt_mem_nhds hsqrt2_lt), eventually_ge_atTop 1] with n hn hn1
  have hS_nn : 0 ≤ ∫ ω in {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}, Z ω ∂P :=
    setIntegral_nonneg (measurableSet_le (measurable_const.mul hZ_meas) measurable_const)
      fun ω _ ↦ hZ_nonneg ω
  have h12 : (1 / 2 : ℝ) ≤ (∫ ω in {ω | (d n : ℝ) * Z ω ≤ (n : ℝ)}, Z ω ∂P) ^ 2 := by
    have hsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [← hsq]; exact (sq_le_sq₀ (by positivity) hS_nn).2 hn.le
  have hle_int := h12.trans (hcs n hn1)
  nlinarith [show (0 : ℝ) ≤ (d n : ℝ) ^ 2 / (n : ℝ) by positivity]

end Papers.arxiv_2111_04296
