module
/-
Source paper attribution (adapted work):
  Title: "A unified explicit form for difference formulas for fractional and
    classical derivatives"
  Authors: W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera
  Source: arXiv:2105.12997 (v1), https://arxiv.org/abs/2105.12997
  Copyright © 2021 W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided
    without warranties — see Section 5 disclaimer of warranties).
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted
    and modified from the source preprint above; this adaptation does not imply
    endorsement by the original authors.
-/

public import Mathlib.Analysis.Fourier.Inversion
public import Papers.arxiv_2105_12997.FractionalDefs

/-!
# Fourier Characterization and Asymptotic Expansion for Shifted Grünwald-Type Approximations

Formalizes Proposition 1 of `arXiv:2105.12997v1` (Eqs. (11)–(12)):
1. Necessity (Eq. (11)): if a weight sequence $w$ approximates the left or right
   Riemann–Liouville fractional derivative of order $\alpha > 0$ to order $p$ on smooth $L^1$
   functions (witnessed on `cutoffExp`), its normalized exponential symbol satisfies
   $G(h) = h^{-\alpha} W(\mathrm{e}^{-h})\mathrm{e}^{rh} = 1 + O(h^p)$ as $h \to 0^+$.
2. Integration by parts for angular Fourier transforms of iterated derivatives and polynomial
   Fourier decay bounds in $C^K(\mathbb{R}) \cap W^{K,1}(\mathbb{R})$.
3. Sufficiency and full asymptotic error expansion (Eq. (12)) via Fourier inversion:
   $$\Delta_{\pm h, p, r}^\alpha f(x) = {}^{RL}D_{x\mp}^\alpha f(x) +
     \sum_{l=p}^m h^l a_l \, {}^{RL}D_{x\mp}^{\alpha+l} f(x) + O(h^{m+1}) \quad (h \to 0^+).$$

## Main declarations

* `gtgNormalizedSymbol_isBigO_of_approximatesLeftOrderAt`,
  `gtgNormalizedSymbol_isBigO_of_approximatesRightOrderAt`: necessity of $G(h) - 1 = O(h^p)$.
* `angularFourier_iteratedDeriv`: integration-by-parts identity for `iteratedDeriv k f`.
* `gtaDiffLeft_asymptotic_expansion`, `gtaDiffRight_asymptotic_expansion`,
  `approximatesLeftOrderAt_of_symbol_bound`, `approximatesRightOrderAt_of_symbol_bound`:
  Fourier-inversion sufficiency and full asymptotic error expansion (Eq. (12)).

## Source correspondence

* `arXiv:2105.12997v1`, Section 2 (Proposition 1, Eqs. (11)–(12)).
-/

public section

open Asymptotics Complex Filter MeasureTheory NumericalAnalysis Set
open scoped Convolution ENNReal FourierTransform Topology

namespace Papers.arxiv_2105_12997

section PropOneFourier

/-- Necessity direction of Proposition 1 (Eq. (11)): if `w` is summable and approximates
`leftRLDeriv α` with order `p` at `cutoffExp` around `0`, then
`gtgNormalizedSymbol α r w h - 1 = O(h^p)` as `h → 0⁺`. -/
theorem gtgNormalizedSymbol_isBigO_of_approximatesLeftOrderAt {α r : ℝ} (hα : 0 < α)
    {p : ℕ} {w : ℕ → ℝ} (hw : Summable w)
    (hord : ApproximatesLeftOrderAt α r p w cutoffExp 0) :
    (fun h : ℝ ↦ gtgNormalizedSymbol α r w h - 1) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ p) := by
  have hrl : leftRLDeriv α cutoffExp 0 = 1 := leftRLDeriv_cutoffExp_zero hα
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ |r| * h < 1 := by
    refine Eventually.and self_mem_nhdsWithin ?_
    by_cases hr : |r| = 0
    · exact Eventually.of_forall fun _ ↦ by simp [hr]
    · have hrp : 0 < |r| := lt_of_le_of_ne (abs_nonneg r) (Ne.symm hr)
      filter_upwards [Ioo_mem_nhdsGT (div_pos zero_lt_one hrp)] with h hh
      have := (lt_div_iff₀' hrp).mp hh.2; linarith
  refine (approximatesLeftOrderAt_def α r p w cutoffExp 0 |>.mp hord).congr' ?_ EventuallyEq.rfl
  filter_upwards [hpos] with h ⟨hh, hrh⟩
  have hsum_h : Summable fun k : ℕ ↦ |w k| * (Real.exp (-h)) ^ k := by
    refine hw.abs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)))
  rw [gtaDiffLeft_cutoffExp_zero hh hrh hsum_h, hrl]

/-- Right-sided necessity direction of Proposition 1 via reflection duality. -/
theorem gtgNormalizedSymbol_isBigO_of_approximatesRightOrderAt {α r : ℝ} (hα : 0 < α)
    {p : ℕ} {w : ℕ → ℝ} (hw : Summable w)
    (hord : ApproximatesRightOrderAt α r p w (fun y ↦ cutoffExp (-y)) 0) :
    (fun h : ℝ ↦ gtgNormalizedSymbol α r w h - 1) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ p) := by
  rw [approximatesRightOrderAt_iff_left_comp_neg] at hord
  have hfn : (fun y : ℝ ↦ cutoffExp (- -y)) = cutoffExp := funext fun y ↦ by simp
  rw [hfn, neg_zero] at hord
  exact gtgNormalizedSymbol_isBigO_of_approximatesLeftOrderAt hα hw hord

private lemma contDiff_iteratedDeriv_of_le' {m k n : ℕ} {f : ℝ → ℝ} (h : m + k ≤ n)
    (hf : ContDiff ℝ n f) : ContDiff ℝ m (iteratedDeriv k f) := by
  induction k generalizing f n with
  | zero => simpa using hf.of_le (by exact_mod_cast h)
  | succ k ih =>
    obtain (_ | n) := n; · omega
    simpa [iteratedDeriv_succ'] using ih (n := n) (by omega) hf.deriv'

/-- Integration-by-parts identity for the angular Fourier transform of `iteratedDeriv k f`. -/
theorem angularFourier_iteratedDeriv {k : ℕ} {f : ℝ → ℝ} (hf_cd : ContDiff ℝ k f)
    (hf_int : ∀ j ≤ k, Integrable (iteratedDeriv j f) volume) (ω : ℝ) :
    angularFourier (fun x ↦ ((iteratedDeriv k f x : ℝ) : ℂ)) ω =
      (I * (ω : ℂ)) ^ k * angularFourier (fun x ↦ (f x : ℂ)) ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfk_cd : ContDiff ℝ 1 (iteratedDeriv k f) :=
      contDiff_iteratedDeriv_of_le' (by omega) hf_cd
    have hfk_int : Integrable (iteratedDeriv k f) volume := hf_int k (Nat.le_succ k)
    have hfk'_int : Integrable (deriv (iteratedDeriv k f)) volume := by
      simpa [iteratedDeriv_succ] using hf_int (k + 1) le_rfl
    let u : ℝ → ℂ := fun x ↦ exp (-(I * (ω : ℂ) * (x : ℂ)))
    let u' : ℝ → ℂ := fun x ↦ -(I * (ω : ℂ)) * exp (-(I * (ω : ℂ) * (x : ℂ)))
    let v : ℝ → ℂ := fun x ↦ ((iteratedDeriv k f x : ℝ) : ℂ)
    let v' : ℝ → ℂ := fun x ↦ ((deriv (iteratedDeriv k f) x : ℝ) : ℂ)
    have hu_d : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(I * (ω : ℂ) * (t : ℂ))) (-(I * (ω : ℂ))) x :=
        (((hasDerivAt_id x).ofReal_comp.const_mul (I * (ω : ℂ))).neg).congr_deriv (by simp)
      exact (Complex.hasDerivAt_exp (-(I * (ω : ℂ) * (x : ℂ)))).scomp x hlin
    have hv_d : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦
      ((hfk_cd.differentiable one_ne_zero x).hasDerivAt).ofReal_comp
    have hnorm_u : ∀ x : ℝ, ‖u x‖ = 1 := fun x ↦ by
      dsimp only [u]
      rw [show -(I * (ω : ℂ) * (x : ℂ)) = ((-ω * x : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_exp_ofReal_mul_I (-ω * x)
    have huv'_int : Integrable (u * v') volume := by
      have hv'_int : Integrable v' volume := ofRealCLM.integrable_comp hfk'_int
      refine hv'_int.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hv'_int.aestronglyMeasurable) ?_
      filter_upwards with x; simp only [Pi.mul_apply, norm_mul, hnorm_u x, one_mul, le_rfl]
    have hu'v_int : Integrable (u' * v) volume := by
      have hv_int : Integrable v volume := ofRealCLM.integrable_comp hfk_int
      refine (hv_int.norm.const_mul ‖-(I * (ω : ℂ))‖).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hv_int.aestronglyMeasurable) ?_
      filter_upwards with x
      simp only [Pi.mul_apply, u', u, norm_mul, hnorm_u x, mul_one, le_rfl]
    have huv_int : Integrable (u * v) volume := by
      have hv_int : Integrable v volume := ofRealCLM.integrable_comp hfk_int
      refine hv_int.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hv_int.aestronglyMeasurable) ?_
      filter_upwards with x; simp only [Pi.mul_apply, norm_mul, hnorm_u x, one_mul, le_rfl]
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ hu_d x) (fun x _ ↦ hv_d x) huv'_int hu'v_int huv_int
    have hstep : angularFourier (fun x ↦ ((iteratedDeriv (k + 1) f x : ℝ) : ℂ)) ω =
        (I * (ω : ℂ)) * angularFourier (fun x ↦ ((iteratedDeriv k f x : ℝ) : ℂ)) ω := by
      rw [angularFourier_def, angularFourier_def, ← integral_const_mul]
      have hlhs : (∫ x : ℝ, exp (-(I * (ω : ℂ) * (x : ℂ))) *
          ((iteratedDeriv (k + 1) f x : ℝ) : ℂ)) = ∫ x : ℝ, u x * v' x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [u, v', iteratedDeriv_succ]
      rw [hlhs, hibp, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [u', v]; ring
    rw [hstep, ih (hf_cd.of_le (by exact_mod_cast Nat.le_succ k))
      (fun j hj ↦ hf_int j (hj.trans (Nat.le_succ k))), pow_succ']; ring

private lemma norm_angularFourier_le_integral_norm (g : ℝ → ℂ) (ω : ℝ) :
    ‖angularFourier g ω‖ ≤ ∫ x : ℝ, ‖g x‖ := by
  rw [angularFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
    fun x ↦ ?_))
  dsimp only
  rw [norm_mul, show -(I * (ω : ℂ) * (x : ℂ)) = ((-ω * x : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

private lemma integrable_rpow_mul_angularFourier {K : ℕ} {f : ℝ → ℝ} (hf_cd : ContDiff ℝ K f)
    (hf_int : ∀ j ≤ K, Integrable (iteratedDeriv j f) volume) {s : ℝ} (hs0 : 0 ≤ s)
    (hsK : s + 1 < (K : ℝ)) :
    Integrable (fun ω : ℝ ↦ |ω| ^ s * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖) volume := by
  let M0 : ℝ := ∫ x : ℝ, ‖f x‖
  let MK : ℝ := ∫ x : ℝ, ‖iteratedDeriv K f x‖
  let C : ℝ := 2 ^ K * max M0 MK
  have hM0 : 0 ≤ M0 := integral_nonneg fun _ ↦ norm_nonneg _
  have hC : 0 ≤ C := by positivity
  have hcont : Continuous (fun ω : ℝ ↦ |ω| ^ s * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hs0).mul
      (continuous_angularFourier (ofRealCLM.integrable_comp (hf_int 0 (Nat.zero_le K)))).norm
  have hbound (ω : ℝ) :
      |ω| ^ s * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖ ≤ C * (1 + |ω|) ^ (s - (K : ℝ)) := by
    have h0 : ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖ ≤ M0 := by
      simpa [M0] using norm_angularFourier_le_integral_norm (fun x ↦ (f x : ℂ)) ω
    have hK : |ω| ^ K * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖ ≤ MK := by
      have h1 := norm_angularFourier_le_integral_norm
        (fun x ↦ ((iteratedDeriv K f x : ℝ) : ℂ)) ω
      rw [angularFourier_iteratedDeriv hf_cd hf_int ω, norm_mul, norm_pow, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      simpa [MK] using h1
    have h1w : 0 < 1 + |ω| := by linarith [abs_nonneg ω]
    have hw_le : |ω| ≤ 1 + |ω| := by linarith
    have hsub : (1 + |ω|) ^ (K : ℝ) * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖ ≤ C := by
      by_cases hw1 : |ω| ≤ 1
      · have hp : (1 + |ω|) ^ (K : ℝ) ≤ (2 : ℝ) ^ K := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow h1w.le (by linarith) (Nat.cast_nonneg K)
        calc (1 + |ω|) ^ (K : ℝ) * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖
            ≤ (2 : ℝ) ^ K * M0 := mul_le_mul hp h0 (norm_nonneg _) (by positivity)
          _ ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      · push Not at hw1
        have hp : (1 + |ω|) ^ (K : ℝ) ≤ (2 : ℝ) ^ K * |ω| ^ K := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.mul_rpow (by norm_num) (abs_nonneg ω)]
          exact Real.rpow_le_rpow h1w.le (by linarith) (Nat.cast_nonneg K)
        calc (1 + |ω|) ^ (K : ℝ) * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖
            ≤ ((2 : ℝ) ^ K * |ω| ^ K) * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖ :=
              mul_le_mul_of_nonneg_right hp (norm_nonneg _)
          _ = (2 : ℝ) ^ K * (|ω| ^ K * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖) := by ring
          _ ≤ (2 : ℝ) ^ K * MK := mul_le_mul_of_nonneg_left hK (by positivity)
          _ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hsp : |ω| ^ s ≤ (1 + |ω|) ^ s := Real.rpow_le_rpow (abs_nonneg ω) hw_le hs0
    have hsplit : (1 + |ω|) ^ s * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖ ≤
        C * (1 + |ω|) ^ (s - (K : ℝ)) := by
      have hrp : (1 + |ω|) ^ (K : ℝ) * (1 + |ω|) ^ (s - (K : ℝ)) = (1 + |ω|) ^ s := by
        rw [← Real.rpow_add h1w]; congr 1; ring
      have hposK : 0 < (1 + |ω|) ^ (K : ℝ) := Real.rpow_pos_of_pos h1w _
      refine le_of_mul_le_mul_left ?_ hposK
      calc (1 + |ω|) ^ (K : ℝ) * ((1 + |ω|) ^ s * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖)
          = (1 + |ω|) ^ s * ((1 + |ω|) ^ (K : ℝ) * ‖angularFourier (fun x ↦ (f x : ℂ)) ω‖) := by
            ring
        _ ≤ (1 + |ω|) ^ s * C := mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg h1w.le _)
        _ = C * ((1 + |ω|) ^ (K : ℝ) * (1 + |ω|) ^ (s - (K : ℝ))) := by rw [hrp]; ring
        _ = (1 + |ω|) ^ (K : ℝ) * (C * (1 + |ω|) ^ (s - (K : ℝ))) := by ring
    exact (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans hsplit
  have hint_dom : Integrable (fun ω : ℝ ↦ C * (1 + |ω|) ^ (s - (K : ℝ))) volume := by
    have h1 : Integrable (fun ω : ℝ ↦ (1 + |ω|) ^ (s - (K : ℝ))) volume := by
      have hpos1 : IntegrableOn (fun ω : ℝ ↦ (1 + |ω|) ^ (s - (K : ℝ))) (Ioi 1) volume := by
        have h_ir := (integrableOn_Ioi_rpow_iff (s := s - (K : ℝ)) (by norm_num : (0 : ℝ) < 2)).mpr
          (by linarith)
        have h_ind : Integrable ((Ioi (2 : ℝ)).indicator fun t ↦ t ^ (s - (K : ℝ))) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr h_ir
        have h_sh := (h_ind.comp_add_right 1).integrableOn (s := Ioi (1 : ℝ))
        refine h_sh.congr_fun (fun ω (hω : 1 < ω) ↦ ?_) measurableSet_Ioi
        have h2 : ω + 1 ∈ Ioi (2 : ℝ) := by simp only [Set.mem_Ioi]; linarith
        simp [Set.indicator_of_mem h2, abs_of_pos (zero_lt_one.trans hω), add_comm]
      have h01 : IntegrableOn (fun ω : ℝ ↦ (1 + |ω|) ^ (s - (K : ℝ))) (Ioc 0 1) volume := by
        have hc01 : ContinuousOn (fun ω : ℝ ↦ (1 + |ω|) ^ (s - (K : ℝ))) (Icc 0 1) :=
          (continuous_const.add continuous_abs).continuousOn.rpow_const
            fun ω _ ↦ Or.inl (by dsimp; linarith [abs_nonneg ω])
        exact hc01.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hpos : IntegrableOn (fun ω : ℝ ↦ (1 + |ω|) ^ (s - (K : ℝ))) (Ioi 0) volume := by
        rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h01.union hpos1
      have hpos_full : Integrable ((Ioi (0 : ℝ)).indicator
          fun ω ↦ (1 + |ω|) ^ (s - (K : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hpos
      have hneg : IntegrableOn (fun ω : ℝ ↦ (1 + |ω|) ^ (s - (K : ℝ))) (Iic 0) volume := by
        rw [integrableOn_Iic_iff_integrableOn_Iio]
        have h_sh := (hpos_full.comp_neg).integrableOn (s := Iio (0 : ℝ))
        refine h_sh.congr_fun (fun ω (hω : ω < 0) ↦ ?_) measurableSet_Iio
        have hneg0 : -ω ∈ Ioi (0 : ℝ) := by simp [hω]
        simp [Set.indicator_of_mem hneg0, abs_neg]
      rw [← integrableOn_univ, ← Iic_union_Ioi]
      exact hneg.union hpos
    exact h1.const_mul C
  exact hint_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) s) (norm_nonneg _))]
    exact hbound ω)

private lemma cpow_I_mul_mul_ofReal_pos {β h : ℝ} (hh : 0 < h) (ω : ℝ) :
    (I * ((ω * h : ℝ) : ℂ)) ^ (β : ℂ) = (I * (ω : ℂ)) ^ (β : ℂ) * (h : ℂ) ^ (β : ℂ) := by
  by_cases hω : ω = 0
  · subst hω; by_cases hβ : β = 0 <;> simp [hβ]
  · have h1 : I * ((ω * h : ℝ) : ℂ) = (I * (ω : ℂ)) * (h : ℂ) := by push_cast; ring
    have hz : I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr hω)
    have hh_ne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    have harg : -Real.pi < (I * (ω : ℂ)).arg + (h : ℂ).arg ∧
        (I * (ω : ℂ)).arg + (h : ℂ).arg ≤ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hh.le, add_zero]
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    rw [h1, Complex.cpow_def_of_ne_zero (mul_ne_zero hz hh_ne),
      Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hh_ne,
      ← Complex.exp_add, ← add_mul, Complex.log_mul hz hh_ne ⟨harg.1, harg.2⟩]

private lemma integrable_cexp_neg_I_mul_mul {g : ℝ → ℂ} (hg : Integrable g volume) (ω : ℝ) :
    Integrable (fun y : ℝ ↦ exp (-(I * (ω : ℂ) * (y : ℂ))) * g y) volume := by
  refine hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, show -(I * (ω : ℂ) * (y : ℂ)) = ((-ω * y : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

private lemma integrable_ofReal_comp' {g : ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (fun y : ℝ ↦ (g y : ℂ)) volume :=
  ofRealCLM.integrable_comp hg

private lemma setIntegral_Iio_rpow_eq_Ioi_sub' (β : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    (∫ η in Iio y, (y - η) ^ β * g η) = ∫ t in Ioi (0 : ℝ), t ^ β * g (y - t) := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self
      (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ s ^ β * g (y - s)) t) volume y]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  by_cases hη : η < y <;> simp [hη, show 0 < y - η ↔ η < y from sub_pos]

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y : ℝ ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun y : ℝ ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum' {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun y : ℝ ↦ ∑ i ∈ s, f i y) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun y : ℝ ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ y : ℝ, ∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y : ℝ, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Sufficiency and full asymptotic error expansion of Proposition 1 (Eq. (12)):
when `w` is summable and its exponential symbol matches `1 + ∑_{l=p}^m a_l z^l` to order `m + 1`
along the imaginary axis, `gtaDiffLeft α h r w f x` admits the exact asymptotic expansion in
terms of `leftRLDeriv (α + l) f x` with remainder `O(h^{m+1})` as `h → 0⁺`. -/
theorem gtaDiffLeft_asymptotic_expansion {α r : ℝ} (hα : 0 < α) {p m : ℕ} (hp : 1 ≤ p)
    (hpm : p ≤ m + 1) {w : ℕ → ℝ} (hw : Summable w) {a : ℕ → ℝ} (ha0 : a 0 = 1)
    (hal : ∀ l, 1 ≤ l → l < p → a l = 0) {C : ℝ}
    (hsym : ∀ ξ : ℝ,
      ‖(∑' k : ℕ, (w k : ℂ) * exp (-I * (ξ : ℂ) * (((k : ℝ) - r : ℝ) : ℂ))) -
          ∑ l ∈ Finset.range (m + 1), (a l : ℂ) * (I * (ξ : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ)‖ ≤
        C * |ξ| ^ (α + (m : ℝ) + 1))
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (m + (⌊α⌋₊ + 1) + 2) f)
    (hf_int : ∀ k ≤ m + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) (x : ℝ) :
    (fun h : ℝ ↦ gtaDiffLeft α h r w f x - leftRLDeriv α f x -
      ∑ l ∈ Finset.Icc p m, h ^ l * a l * leftRLDeriv (α + (l : ℝ)) f x) =O[𝓝[>] 0]
      (fun h : ℝ ↦ h ^ (m + 1)) := by
  let K : ℕ := m + (⌊α⌋₊ + 1) + 2
  have h1_cd : ContDiff ℝ 1 f := hf_cd.of_le (by exact_mod_cast (by omega : 1 ≤ K))
  have hf0_int : Integrable f volume := hf_int 0 (Nat.zero_le K)
  have hf'_int : Integrable (deriv f) volume := by
    simpa [iteratedDeriv_one] using hf_int 1 (by omega)
  have h_floor_le : ∀ l ≤ m, ⌊α + (l : ℝ)⌋₊ + 1 + 1 ≤ K := fun l hl ↦ by
    have hfl : ⌊α + (l : ℝ)⌋₊ = ⌊α⌋₊ + l := by
      simpa [add_comm] using Nat.floor_add_natCast hα.le l
    omega
  have h_rl_int : ∀ l ≤ m, Integrable (leftRLDeriv (α + (l : ℝ)) f) volume := fun l hl ↦
    integrable_leftRLDeriv (by positivity)
      (hf_cd.of_le (by exact_mod_cast (by have := h_floor_le l hl; omega)))
      (fun k hk ↦ hf_int k (by have := h_floor_le l hl; omega))
  have h_rl_cont : ∀ l ≤ m, Continuous (leftRLDeriv (α + (l : ℝ)) f) := fun l hl ↦ by
    rw [funext (leftRLDeriv_def (α + (l : ℝ)) f)]
    have hcd := (contDiff_weylRealIntegral (by positivity : 0 ≤ α + (l : ℝ))
      (hf_cd.of_le (by exact_mod_cast (by have := h_floor_le l hl; omega)))
      (fun k hk ↦ hf_int k (by have := h_floor_le l hl; omega))).continuous_iteratedDeriv
      (⌊α + (l : ℝ)⌋₊ + 1) le_rfl
    refine hcd.congr fun y ↦ ?_
    rw [iteratedDeriv_const_mul_field]
    congr 1
    exact (Filter.EventuallyEq.iteratedDeriv_eq (⌊α + (l : ℝ)⌋₊ + 1)
      (Eventually.of_forall fun z ↦
        setIntegral_Iio_rpow_eq_Ioi_sub'
          (((⌊α + (l : ℝ)⌋₊ + 1 : ℕ) : ℝ) - (α + (l : ℝ)) - 1) f z)).symm
  have h_gta_cont : ∀ h : ℝ, Continuous (gtaDiffLeft α h r w f) := fun h ↦ by
    let F : ℕ → ℝ → ℝ := fun k y ↦ w k * f (y - ((k : ℝ) - r) * h)
    have hcont : Continuous (fun y : ℝ ↦ ∑' k : ℕ, F k y) := by
      refine continuous_tsum (fun k ↦ (h1_cd.continuous.comp
        (continuous_id.sub continuous_const)).const_mul (w k))
        (hw.abs.mul_right (∫ t : ℝ, |deriv f t|)) fun k y ↦ ?_
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
      have hpt : |f (y - ((k : ℝ) - r) * h)| ≤ ∫ t : ℝ, |deriv f t| := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using
          abs_iteratedDeriv_le_integral_abs_succ (by omega : 0 < K) hf_cd hf_int
            (y - ((k : ℝ) - r) * h)
      exact mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
    have heq_gta : gtaDiffLeft α h r w f = fun y ↦ h ^ (-α) * ∑' k : ℕ, F k y :=
      funext fun y ↦ gtaDiffLeft_def α h r w f y
    rw [heq_gta]; exact continuous_const.mul hcont
  let M_int : ℝ := ∫ ω : ℝ, |ω| ^ (α + (m : ℝ) + 1) *
    ‖angularFourier (fun y ↦ (f y : ℂ)) ω‖
  have hM_int : Integrable (fun ω : ℝ ↦ |ω| ^ (α + (m : ℝ) + 1) *
      ‖angularFourier (fun y ↦ (f y : ℂ)) ω‖) volume := by
    refine integrable_rpow_mul_angularFourier hf_cd hf_int (by positivity) ?_
    have hfl : α < (⌊α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one α
    dsimp [K]; push_cast; linarith
  refine Asymptotics.isBigO_iff.mpr ⟨(2 * Real.pi)⁻¹ * (C * M_int), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  let Eh : ℝ → ℂ := fun y ↦ ((gtaDiffLeft α h r w f y - leftRLDeriv α f y -
    ∑ l ∈ Finset.Icc p m, h ^ l * a l * leftRLDeriv (α + (l : ℝ)) f y : ℝ) : ℂ)
  have hrl0_cont : Continuous (leftRLDeriv α f) := by
    simpa using h_rl_cont 0 (Nat.zero_le m)
  have hEh_cont : Continuous Eh := by
    have hsum_c : Continuous (fun y : ℝ ↦
        ∑ l ∈ Finset.Icc p m, h ^ l * a l * leftRLDeriv (α + (l : ℝ)) f y) :=
      continuous_finset_sum' _ fun l hl ↦
        (h_rl_cont l (Finset.mem_Icc.mp hl).2).const_mul _
    exact ofRealCLM.continuous.comp (((h_gta_cont h).sub hrl0_cont).sub hsum_c)
  have hrl0_int : Integrable (leftRLDeriv α f) volume := by
    simpa using h_rl_int 0 (Nat.zero_le m)
  have hEh_int : Integrable Eh volume := by
    have hsum_i : Integrable (fun y : ℝ ↦
        ∑ l ∈ Finset.Icc p m, h ^ l * a l * leftRLDeriv (α + (l : ℝ)) f y) volume :=
      integrable_finset_sum' _ fun l hl ↦
        (h_rl_int l (Finset.mem_Icc.mp hl).2).const_mul _
    exact integrable_ofReal_comp'
      (((integrable_gtaDiffLeft α h r hw h1_cd hf0_int hf'_int).sub hrl0_int).sub hsum_i)
  have hEh_four : ∀ ω : ℝ, angularFourier Eh ω =
      ((h : ℂ) ^ (-(α : ℂ))) *
        ((∑' k : ℕ, (w k : ℂ) * exp (-I * ((ω * h : ℝ) : ℂ) * (((k : ℝ) - r : ℝ) : ℂ))) -
          ∑ l ∈ Finset.range (m + 1), (a l : ℂ) * (I * ((ω * h : ℝ) : ℂ)) ^
            ((α + (l : ℝ) : ℝ) : ℂ)) *
        angularFourier (fun y ↦ (f y : ℂ)) ω := fun ω ↦ by
    have hlin1 : Eh = fun y ↦ (gtaDiffLeft α h r w f y : ℂ) -
        ((leftRLDeriv α f y : ℂ) + ∑ l ∈ Finset.Icc p m,
          ((h ^ l * a l : ℝ) : ℂ) * (leftRLDeriv (α + (l : ℝ)) f y : ℂ)) := by
      ext y; simp [Eh, sub_sub]
    have h_af_sub : ∀ g₁ g₂ : ℝ → ℂ, Integrable g₁ volume → Integrable g₂ volume →
        angularFourier (fun y ↦ g₁ y - g₂ y) ω = angularFourier g₁ ω - angularFourier g₂ ω := by
      intro g₁ g₂ hg₁ hg₂; simp only [angularFourier_def]
      rw [← integral_sub (integrable_cexp_neg_I_mul_mul hg₁ ω)
        (integrable_cexp_neg_I_mul_mul hg₂ ω)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    have h_af_sum : angularFourier (fun y ↦ (leftRLDeriv α f y : ℂ) +
        ∑ l ∈ Finset.Icc p m, ((h ^ l * a l : ℝ) : ℂ) *
          (leftRLDeriv (α + (l : ℝ)) f y : ℂ)) ω =
        ∑ l ∈ Finset.range (m + 1), ((h ^ l * a l : ℝ) : ℂ) *
          (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) *
          angularFourier (fun y ↦ (f y : ℂ)) ω := by
      have hterm_af : ∀ l ≤ m, angularFourier (fun y ↦ ((h ^ l * a l : ℝ) : ℂ) *
          (leftRLDeriv (α + (l : ℝ)) f y : ℂ)) ω =
          ((h ^ l * a l : ℝ) : ℂ) * (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) *
            angularFourier (fun y ↦ (f y : ℂ)) ω := fun l hl ↦ by
        have heq : angularFourier (fun y ↦ ((h ^ l * a l : ℝ) : ℂ) *
            (leftRLDeriv (α + (l : ℝ)) f y : ℂ)) ω =
            ((h ^ l * a l : ℝ) : ℂ) *
              angularFourier (fun y ↦ (leftRLDeriv (α + (l : ℝ)) f y : ℂ)) ω := by
          simp only [angularFourier_def, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
        rw [heq, angularFourier_leftRLDeriv (by positivity)
          (hf_cd.of_le (by exact_mod_cast (by have := h_floor_le l hl; omega)))
          (fun k hk ↦ hf_int k (by have := h_floor_le l hl; omega)) ω, mul_assoc]
      have hsum_ic : angularFourier (fun y ↦ ∑ l ∈ Finset.Icc p m,
          ((h ^ l * a l : ℝ) : ℂ) * (leftRLDeriv (α + (l : ℝ)) f y : ℂ)) ω =
          ∑ l ∈ Finset.Icc p m, ((h ^ l * a l : ℝ) : ℂ) *
            (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) *
            angularFourier (fun y ↦ (f y : ℂ)) ω := by
        simp only [angularFourier_def, Finset.mul_sum]
        rw [integral_finset_sum' _ fun l hl ↦
          integrable_cexp_neg_I_mul_mul
            ((integrable_ofReal_comp' (h_rl_int l (Finset.mem_Icc.mp hl).2)).const_mul _) ω]
        exact Finset.sum_congr rfl fun l hl ↦ by
          have := hterm_af l (Finset.mem_Icc.mp hl).2
          simpa [angularFourier_def, Finset.mul_sum] using this
      have hadd := h_af_sub (fun y ↦ (leftRLDeriv α f y : ℂ))
        (fun y ↦ -∑ l ∈ Finset.Icc p m, ((h ^ l * a l : ℝ) : ℂ) *
          (leftRLDeriv (α + (l : ℝ)) f y : ℂ))
        (integrable_ofReal_comp' hrl0_int)
        (Integrable.neg (integrable_finset_sum' _ fun l hl ↦
          (integrable_ofReal_comp' (h_rl_int l (Finset.mem_Icc.mp hl).2)).const_mul _))
      have hneg_af : angularFourier (fun y ↦ -∑ l ∈ Finset.Icc p m,
          ((h ^ l * a l : ℝ) : ℂ) * (leftRLDeriv (α + (l : ℝ)) f y : ℂ)) ω =
          -angularFourier (fun y ↦ ∑ l ∈ Finset.Icc p m,
            ((h ^ l * a l : ℝ) : ℂ) * (leftRLDeriv (α + (l : ℝ)) f y : ℂ)) ω := by
        simp only [angularFourier_def, mul_neg, integral_neg]
      have h0_af := hterm_af 0 (Nat.zero_le m)
      simp only [pow_zero, ha0, mul_one, ofReal_one, one_mul, Nat.cast_zero, add_zero] at h0_af
      have hsplit_r : ∑ l ∈ Finset.range (m + 1), ((h ^ l * a l : ℝ) : ℂ) *
          (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) ω =
          (I * (ω : ℂ)) ^ (α : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) ω +
          ∑ l ∈ Finset.Icc p m, ((h ^ l * a l : ℝ) : ℂ) *
            (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) ω := by
        have hsr := Finset.sum_range_add_sum_Ico
          (fun l ↦ ((h ^ l * a l : ℝ) : ℂ) * (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) *
            angularFourier (fun y ↦ (f y : ℂ)) ω) hpm
        have hsum_p : ∑ l ∈ Finset.range p, ((h ^ l * a l : ℝ) : ℂ) *
            (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) ω =
            (I * (ω : ℂ)) ^ (α : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) ω := by
          conv_lhs => rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp).symm]
          rw [Finset.sum_range_succ', Finset.sum_eq_zero fun l hl ↦ by
            have hlp := Finset.mem_range.mp hl
            rw [hal (l + 1) (by omega) (by omega)]; simp, zero_add]
          simp [ha0]
        have hico : Finset.Ico p (m + 1) = Finset.Icc p m := by ext k; simp
        rw [← hsr, hsum_p, hico]
      rw [hsplit_r]; convert hadd using 2
      · ext y; simp [sub_neg_eq_add]
      · rw [h0_af, hneg_af, hsum_ic, sub_neg_eq_add]
    rw [hlin1]
    rw [h_af_sub (fun y ↦ (gtaDiffLeft α h r w f y : ℂ))
      (fun y ↦ (leftRLDeriv α f y : ℂ) + ∑ l ∈ Finset.Icc p m,
        ((h ^ l * a l : ℝ) : ℂ) * (leftRLDeriv (α + (l : ℝ)) f y : ℂ))
      (integrable_ofReal_comp' (integrable_gtaDiffLeft α h r hw h1_cd hf0_int hf'_int))
      ((integrable_ofReal_comp' hrl0_int).add
        (integrable_finset_sum' _ fun l hl ↦
          (integrable_ofReal_comp' (h_rl_int l (Finset.mem_Icc.mp hl).2)).const_mul _)),
      angularFourier_gtaDiffLeft hh hw h1_cd hf0_int hf'_int ω, h_af_sum]
    have hterm_eq : ∑ l ∈ Finset.range (m + 1), ((h ^ l * a l : ℝ) : ℂ) *
        (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) ω =
        ((h : ℂ) ^ (-(α : ℂ))) * (∑ l ∈ Finset.range (m + 1),
          (a l : ℂ) * (I * ((ω * h : ℝ) : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ)) *
          angularFourier (fun y ↦ (f y : ℂ)) ω := by
      rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [cpow_I_mul_mul_ofReal_pos hh ω, ofReal_mul, ofReal_pow,
        show ((h : ℂ) ^ ((α + (l : ℝ) : ℝ) : ℂ)) = (h : ℂ) ^ (α : ℂ) * (h : ℂ) ^ l by
          rw [ofReal_add, ofReal_natCast, Complex.cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),
            Complex.cpow_natCast]]
      have hcancel : (h : ℂ) ^ (-(α : ℂ)) * (h : ℂ) ^ (α : ℂ) = 1 := by
        rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'), neg_add_cancel, Complex.cpow_zero]
      calc ((h : ℂ) ^ l * (a l : ℂ)) * (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ)
          = (h : ℂ) ^ (-(α : ℂ)) * (h : ℂ) ^ (α : ℂ) * ((h : ℂ) ^ l * (a l : ℂ)) *
              (I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) := by rw [hcancel, one_mul]
        _ = (h : ℂ) ^ (-(α : ℂ)) * ((a l : ℂ) * ((I * (ω : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) *
              ((h : ℂ) ^ (α : ℂ) * (h : ℂ) ^ l))) := by ring
    rw [hterm_eq, ← sub_mul, ← mul_sub]
    congr 3; refine tsum_congr fun k ↦ ?_; congr 2; push_cast; ring
  have hEh_bound : ∀ ω : ℝ, ‖angularFourier Eh ω‖ ≤
      (C * h ^ (m + 1)) * (|ω| ^ (α + (m : ℝ) + 1) * ‖angularFourier (fun y ↦ (f y : ℂ)) ω‖) := by
    intro ω; rw [hEh_four ω, norm_mul, norm_mul, ← ofReal_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos hh, ofReal_re]
    have h1 := hsym (ω * h)
    rw [abs_mul, abs_of_pos hh, Real.mul_rpow (abs_nonneg ω) hh.le] at h1
    have hpow_eq : h ^ (-α) * (C * (|ω| ^ (α + (m : ℝ) + 1) * h ^ (α + (m : ℝ) + 1))) =
        (C * h ^ (m + 1)) * |ω| ^ (α + (m : ℝ) + 1) := by
      have hrp : h ^ (-α) * h ^ (α + (m : ℝ) + 1) = h ^ (m + 1) := by
        rw [← Real.rpow_add hh, show -α + (α + (m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      calc h ^ (-α) * (C * (|ω| ^ (α + (m : ℝ) + 1) * h ^ (α + (m : ℝ) + 1)))
          = C * (h ^ (-α) * h ^ (α + (m : ℝ) + 1)) * |ω| ^ (α + (m : ℝ) + 1) := by ring
        _ = (C * h ^ (m + 1)) * |ω| ^ (α + (m : ℝ) + 1) := by rw [hrp]
    calc h ^ (-α) * ‖_‖ * ‖angularFourier (fun y ↦ (f y : ℂ)) ω‖
        ≤ h ^ (-α) * (C * (|ω| ^ (α + (m : ℝ) + 1) * h ^ (α + (m : ℝ) + 1))) *
            ‖angularFourier (fun y ↦ (f y : ℂ)) ω‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hh.le _))
            (norm_nonneg _)
      _ = (C * h ^ (m + 1)) * (|ω| ^ (α + (m : ℝ) + 1) *
            ‖angularFourier (fun y ↦ (f y : ℂ)) ω‖) := by rw [hpow_eq]; ring
  have hFEh_int : Integrable (𝓕 Eh) volume := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hfeq : 𝓕 Eh = fun ξ : ℝ ↦ angularFourier Eh (2 * Real.pi * ξ) := funext fun ξ ↦ by
      rw [angularFourier_eq_fourier, mul_div_cancel_left₀ _ h2pi.ne']
    rw [hfeq]
    refine ((hM_int.const_mul (C * h ^ (m + 1))).comp_mul_left' h2pi.ne').mono'
      (continuous_angularFourier hEh_int |>.comp (continuous_const.mul continuous_id)
        |>.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ hEh_bound _)
  have hinv := congrFun (hEh_cont.fourierInv_fourier_eq hEh_int hFEh_int) x
  have hnorm_x : ‖Eh x‖ ≤ (2 * Real.pi)⁻¹ * (C * M_int) * h ^ (m + 1) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hchg := congr_arg (((2 * Real.pi)⁻¹ : ℂ) * ·) (Measure.integral_comp_mul_left
      (fun v : ℝ ↦ Complex.exp ((2 * Real.pi * v * x : ℝ) * I) * 𝓕 Eh v) (2 * Real.pi)⁻¹)
    simp only [abs_of_pos h2pi, Complex.real_smul, inv_inv] at hchg
    have h2pi_c : (2 * (Real.pi : ℂ))⁻¹ * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [← mul_assoc, h2pi_c, one_mul] at hchg
    have hrew : Eh x = (2 * Real.pi)⁻¹ *
        ∫ ω : ℝ, Complex.exp ((ω * x : ℝ) * I) * angularFourier Eh ω := by
      rw [← hinv, Real.fourierInv_eq']
      have hsm : (∫ v : ℝ, Complex.exp ((2 * Real.pi * inner ℝ v x : ℝ) * I) • 𝓕 Eh v) =
          ∫ v : ℝ, Complex.exp ((2 * Real.pi * v * x : ℝ) * I) * 𝓕 Eh v :=
        integral_congr_ae (Eventually.of_forall fun v ↦ by
          change Complex.exp ((2 * Real.pi * (x * v) : ℝ) * I) • 𝓕 Eh v = _
          rw [smul_eq_mul]; congr 2; push_cast; ring)
      rw [hsm, ← hchg]; congr 1
      · push_cast; rfl
      · refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp only [angularFourier_eq_fourier, div_eq_mul_inv]
        congr 1
        · congr 1; push_cast; field_simp
        · ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le)]
    calc (2 * Real.pi)⁻¹ * ‖∫ ω : ℝ, Complex.exp ((ω * x : ℝ) * I) * angularFourier Eh ω‖
        ≤ (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖Complex.exp ((ω * x : ℝ) * I) * angularFourier Eh ω‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr h2pi.le)
      _ = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖angularFourier Eh ω‖ := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only; rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (C * h ^ (m + 1)) * (|ω| ^ (α + (m : ℝ) + 1) *
            ‖angularFourier (fun y ↦ (f y : ℂ)) ω‖) :=
          mul_le_mul_of_nonneg_left (integral_mono (by
            refine (hM_int.const_mul (C * h ^ (m + 1))).mono'
              (continuous_angularFourier hEh_int).norm.aestronglyMeasurable
              (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hEh_bound ω)
            (hM_int.const_mul (C * h ^ (m + 1))) hEh_bound) (inv_nonneg.mpr h2pi.le)
      _ = (2 * Real.pi)⁻¹ * (C * M_int) * h ^ (m + 1) := by rw [integral_const_mul]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hh.le (m + 1))]
  dsimp only [Eh] at hnorm_x; rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_x
  simpa [mul_assoc] using hnorm_x

/-- Order-`p` left approximation corollary of Proposition 1 (Eq. (11)). -/
theorem approximatesLeftOrderAt_of_symbol_bound {α r : ℝ} (hα : 0 < α) {p : ℕ} (hp : 1 ≤ p)
    {w : ℕ → ℝ} (hw : Summable w) {C : ℝ}
    (hsym : ∀ ξ : ℝ,
      ‖(∑' k : ℕ, (w k : ℂ) * exp (-I * (ξ : ℂ) * (((k : ℝ) - r : ℝ) : ℂ))) -
          (I * (ξ : ℂ)) ^ (α : ℂ)‖ ≤ C * |ξ| ^ (α + (p : ℝ)))
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) f)
    (hf_int : ∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) (x : ℝ) :
    ApproximatesLeftOrderAt α r p w f x := by
  have hexp := gtaDiffLeft_asymptotic_expansion (p := p) (m := p - 1) hα hp (by omega) hw
    (a := fun l ↦ if l = 0 then 1 else 0) rfl (fun l hl1 hlp ↦ by simp [show l ≠ 0 by omega])
    (fun ξ ↦ by
      have hsum : ∑ l ∈ Finset.range ((p - 1) + 1),
          ((if l = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * (I * (ξ : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ) =
          (I * (ξ : ℂ)) ^ (α : ℂ) := by
        rw [Finset.sum_range_succ', Finset.sum_eq_zero fun l _ ↦ by simp, zero_add]; simp
      rw [hsum, Nat.cast_sub hp]; convert hsym ξ using 3; ring) hf_cd hf_int x
  have hzero : ∀ h : ℝ, ∑ l ∈ Finset.Icc p (p - 1),
      h ^ l * (if l = 0 then (1 : ℝ) else 0) * leftRLDeriv (α + (l : ℝ)) f x = 0 := fun h ↦ by
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  simp_rw [hzero, sub_zero] at hexp
  simpa [approximatesLeftOrderAt_def, Nat.sub_add_cancel hp] using hexp

/-- Right-sided asymptotic expansion (Eq. (12)) via reflection duality. -/
theorem gtaDiffRight_asymptotic_expansion {α r : ℝ} (hα : 0 < α) {p m : ℕ} (hp : 1 ≤ p)
    (hpm : p ≤ m + 1) {w : ℕ → ℝ} (hw : Summable w) {a : ℕ → ℝ} (ha0 : a 0 = 1)
    (hal : ∀ l, 1 ≤ l → l < p → a l = 0) {C : ℝ}
    (hsym : ∀ ξ : ℝ,
      ‖(∑' k : ℕ, (w k : ℂ) * exp (-I * (ξ : ℂ) * (((k : ℝ) - r : ℝ) : ℂ))) -
          ∑ l ∈ Finset.range (m + 1), (a l : ℂ) * (I * (ξ : ℂ)) ^ ((α + (l : ℝ) : ℝ) : ℂ)‖ ≤
        C * |ξ| ^ (α + (m : ℝ) + 1))
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (m + (⌊α⌋₊ + 1) + 2) f)
    (hf_int : ∀ k ≤ m + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) (x : ℝ) :
    (fun h : ℝ ↦ gtaDiffRight α h r w f x - rightRLDeriv α f x -
      ∑ l ∈ Finset.Icc p m, h ^ l * a l * rightRLDeriv (α + (l : ℝ)) f x) =O[𝓝[>] 0]
      (fun h : ℝ ↦ h ^ (m + 1)) := by
  let g : ℝ → ℝ := fun y ↦ f (-y)
  have hg_cd : ContDiff ℝ (m + (⌊α⌋₊ + 1) + 2) g := hf_cd.comp contDiff_neg
  have hg_int : ∀ k ≤ m + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k g) volume := fun k hk ↦ by
    have heq : iteratedDeriv k g = fun y ↦ (-1 : ℝ) ^ k * iteratedDeriv k f (-y) :=
      funext fun y ↦ by rw [iteratedDeriv_comp_neg, smul_eq_mul]
    rw [heq]; exact ((hf_int k hk).comp_neg).const_mul _
  simpa [gtaDiffRight_eq_gtaDiffLeft_comp_neg, rightRLDeriv_eq_leftRLDeriv_comp_neg, g] using
    gtaDiffLeft_asymptotic_expansion hα hp hpm hw ha0 hal hsym hg_cd hg_int (-x)

/-- Order-`p` right approximation corollary of Proposition 1 via reflection duality. -/
theorem approximatesRightOrderAt_of_symbol_bound {α r : ℝ} (hα : 0 < α) {p : ℕ} (hp : 1 ≤ p)
    {w : ℕ → ℝ} (hw : Summable w) {C : ℝ}
    (hsym : ∀ ξ : ℝ,
      ‖(∑' k : ℕ, (w k : ℂ) * exp (-I * (ξ : ℂ) * (((k : ℝ) - r : ℝ) : ℂ))) -
          (I * (ξ : ℂ)) ^ (α : ℂ)‖ ≤ C * |ξ| ^ (α + (p : ℝ)))
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) f)
    (hf_int : ∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2, Integrable (iteratedDeriv k f) volume) (x : ℝ) :
    ApproximatesRightOrderAt α r p w f x := by
  rw [approximatesRightOrderAt_iff_left_comp_neg]
  have hg_cd : ContDiff ℝ ((p - 1) + (⌊α⌋₊ + 1) + 2) (fun y ↦ f (-y)) := hf_cd.comp contDiff_neg
  have hg_int : ∀ k ≤ (p - 1) + (⌊α⌋₊ + 1) + 2,
      Integrable (iteratedDeriv k fun y ↦ f (-y)) volume := fun k hk ↦ by
    have heq : iteratedDeriv k (fun y ↦ f (-y)) =
        fun y ↦ (-1 : ℝ) ^ k * iteratedDeriv k f (-y) :=
      funext fun y ↦ by rw [iteratedDeriv_comp_neg, smul_eq_mul]
    rw [heq]; exact ((hf_int k hk).comp_neg).const_mul _
  exact approximatesLeftOrderAt_of_symbol_bound hα hp hw hsym hg_cd hg_int (-x)

end PropOneFourier

end Papers.arxiv_2105_12997
