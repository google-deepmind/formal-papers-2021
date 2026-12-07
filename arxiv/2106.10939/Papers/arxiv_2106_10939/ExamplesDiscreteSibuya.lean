module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Coalescent.DomainOfAttraction
public import PaperLib.Probability.Distributions.GeneralizedSibuya.Basic
public import Papers.arxiv_2106_10939.BetaRegime
public import Papers.arxiv_2106_10939.DiscreteRegime
public import TauCeti.Probability.Distributions.Levy.Transforms

import PaperLib.Probability.Distributions.ExponentiatedWeibull
import PaperLib.Probability.Moments.BinghamDoney
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2106_10939.KingmanRegime
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.GeneratingFunction
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Discrete-Tail Examples 4 and 5: Sibuya, $\alpha$-Stable, and Binomial-Type Laws

This module formalizes Examples 4 and 5 from Section 3 of Thierry Huillet
and Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher models*
(`arXiv:2106.10939v2`):

1. **Example 4 (Sibuya distribution and $\alpha$-stable remark)**: canonical `sibuyaRealMeasure α`
   ($\alpha \in (0, 1)$), exact PMF, PGF $f(s) = 1 - (1 - s)^\alpha$, Laplace transform
   $\psi(u) = 1 - (1 - \mathrm{e}^{-u})^\alpha$, Bingham–Doney `HasRegularTail` with
   $\ell \equiv \Gamma(1 - \alpha)^{-1}$, discrete $\mathrm{PD}(\alpha, 0)$-coalescent attraction
   with $c_N \to 1 - \alpha$, and the corresponding $\alpha$-stable Laplace transform theorem
   $\psi(u) = \mathrm{e}^{-u^\alpha}$ together with its explicit Lévy witness at $\alpha = 1 / 2$.
2. **Example 5 (Discrete PGF $f(s) = (b + 1)s + b((1 - s)^\alpha - 1)$)**: for $\alpha \in (1, 2)$
   and $b \in (0, 1 / (\alpha - 1)]$, explicit discrete law `example5NatMeasure α b`, exact PMF
   $p_1 = b + 1 - b\alpha$ and $p_k = b (-1)^k \binom{\alpha}{k}$ ($k \ge 2$), PGF, mean
   $\mu = b + 1$, Laplace transform asymptotics $\psi(u) - 1 + (b + 1)u \sim b u^\alpha$,
   Bingham–Doney `HasRegularTail` with $\ell \equiv b / (-\Gamma(1 - \alpha))$, and
   $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent attraction with
   $c_N \sim (\alpha - 1)\Gamma(\alpha + 1) b / ((b + 1)^\alpha N^{\alpha - 1})$.

See `Papers/arxiv_2106_10939/ExamplesDiscrete.lean` for Example 3 (Yule–Simon distribution).

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 3 (`\label{examples}`,
  Example 4 lines 674–697, Example 5 lines 698–716).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Nat Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics Polynomial

/-! ### 0. Shared Discrete Pushforward and Laplace Helpers -/

section Helpers

private lemma isProbabilityMeasure_map_natCast (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (Nat.cast : ℕ → ℝ)) :=
  ⟨by rw [Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma isIIDPosSeq_map_natCast {ν : Measure ℕ} [IsProbabilityMeasure ν] (h0 : ν {0} = 0) :
    IsIIDPosSeq (canonicalIIDMeasure (ν.map (Nat.cast : ℕ → ℝ))) canonicalIIDSeq := by
  have := isProbabilityMeasure_map_natCast ν
  refine isIIDPosSeq_canonicalIID (MeasurableEmbedding.natCast.ae_map_iff.mpr (ae_iff.mpr ?_))
  simpa only [show {k : ℕ | ¬ (0 : ℝ) < (k : ℝ)} = {0} by ext k; simp] using h0

private lemma laplaceX_canonicalIID_map_natCast (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (u : ℝ) :
    laplaceX (canonicalIIDMeasure (ν.map (Nat.cast : ℕ → ℝ))) canonicalIIDSeq u =
      TauCeti.Probability.pgf id ν (Real.exp (-u)) := by
  have := isProbabilityMeasure_map_natCast ν
  rw [laplaceX_apply]
  have h1 : (∫ ω, Real.exp (-u * canonicalIIDSeq 0 ω)
      ∂canonicalIIDMeasure (ν.map (Nat.cast : ℕ → ℝ))) =
      ∫ x, Real.exp (-u * x) ∂(ν.map (Nat.cast : ℕ → ℝ)) := by
    rw [canonicalIIDMeasure_def]
    simp_rw [canonicalIIDSeq_apply]
    conv_rhs => rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν.map (Nat.cast : ℕ → ℝ)) 0]
    have hm : Measurable (fun f : ℕ → ℝ ↦ f 0) := measurable_pi_apply 0
    have hf : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-u * x))
        ((Measure.infinitePi (fun _ : ℕ ↦ ν.map (Nat.cast : ℕ → ℝ))).map
          (fun f : ℕ → ℝ ↦ f 0)) := by fun_prop
    exact (integral_map hm.aemeasurable hf).symm
  rw [h1, MeasurableEmbedding.natCast.integral_map, TauCeti.Probability.pgf_def]
  refine integral_congr_ae (Eventually.of_forall fun k : ℕ ↦ ?_)
  dsimp only [id_eq]
  rw [← Real.exp_nat_mul, mul_comm (k : ℝ) (-u)]

private lemma tendsto_one_sub_exp_neg_div_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub (1 : ℝ)
    simpa using h1
  have hlim := hd.tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 fun _ (hu : _ ∈ Ioi (0 : ℝ)) ↦ hu.out.ne')
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun u (_ : u ∈ Ioi (0 : ℝ)) ↦ ?_)
  simp [smul_eq_mul, inv_mul_eq_div]

private lemma isEquivalent_one_sub_exp_neg_rpow {α : ℝ} (_hα : 0 < α) :
    (fun u : ℝ ↦ (1 - Real.exp (-u)) ^ α) ~[𝓝[>] (0 : ℝ)] (fun u : ℝ ↦ u ^ α) := by
  have hlim := tendsto_one_sub_exp_neg_div_nhdsGT_zero.rpow_const (p := α) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hlim
  refine isEquivalent_of_tendsto_one
    (hlim.congr' (eventually_mem_nhdsWithin.mono fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ ?_))
  dsimp only [Pi.div_apply]
  rw [← Real.div_rpow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hu.out]))) hu.out.le]

private lemma descPochhammer_int_smeval_eq_eval (x : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = (descPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.eval_mul, ih]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

end Helpers

/-! ### 1. Example 4: Sibuya Distribution and $\alpha$-Stable Remark (`main.tex:674–697`) -/

section SibuyaExample

/-- Real-valued classical Sibuya distribution with parameter $\alpha \in (0, 1)$, defined as the
pushforward of `ProbabilityTheory.genSibuyaMeasure 1 α` along `Nat.cast : ℕ → ℝ`. -/
noncomputable def sibuyaRealMeasure (α : ℝ) : Measure ℝ :=
  (ProbabilityTheory.genSibuyaMeasure 1 α).map (Nat.cast : ℕ → ℝ)

lemma sibuyaRealMeasure_def (α : ℝ) :
    sibuyaRealMeasure α = (ProbabilityTheory.genSibuyaMeasure 1 α).map (Nat.cast : ℕ → ℝ) := by
  rfl

/-- For $\alpha \in (0, 1)$, `sibuyaRealMeasure α` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_sibuyaRealMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (sibuyaRealMeasure α) := by
  have := ProbabilityTheory.isProbabilityMeasure_genSibuyaMeasure le_rfl hα0 (by simpa using hα1.le)
  exact isProbabilityMeasure_map_natCast (ProbabilityTheory.genSibuyaMeasure 1 α)

/-- For $\alpha \in (0, 1)$, the canonical i.i.d. coordinate sequence under `sibuyaRealMeasure α`
satisfies `IsIIDPosSeq`. -/
theorem isIIDPosSeq_sibuya {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsIIDPosSeq (canonicalIIDMeasure (sibuyaRealMeasure α)) canonicalIIDSeq := by
  have := ProbabilityTheory.isProbabilityMeasure_genSibuyaMeasure le_rfl hα0 (by simpa using hα1.le)
  refine isIIDPosSeq_map_natCast ?_
  simp

/-- **Example 4 PMF (binomial form)**:
$\mathbb{P}(X = k) = (-1)^{k - 1} \binom{\alpha}{k}$ for $\alpha \in (0, 1)$ and $k \ge 1$. -/
theorem sibuyaMeasure_real_singleton_eq_choose {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (ProbabilityTheory.genSibuyaMeasure 1 α).real {k} = (-1 : ℝ) ^ (k - 1) * Ring.choose α k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  rw [Measure.real_def, ProbabilityTheory.genSibuyaMeasure_singleton,
    ENNReal.toReal_ofReal
      (ProbabilityTheory.genSibuyaPMF_nonneg le_rfl hα0.le (by simpa using hα1.le) (m + 1)),
    Nat.add_sub_cancel, ProbabilityTheory.genSibuyaPMF_one_left_eq_choose]

/-- **Example 4 PMF (Gamma form)**:
$\mathbb{P}(X = k) = \alpha \Gamma(k - \alpha) / (\Gamma(1 - \alpha) k!)$ for $\alpha \in (0, 1)$
and $k \ge 1$. -/
theorem sibuyaMeasure_real_singleton_eq_gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (ProbabilityTheory.genSibuyaMeasure 1 α).real {k} =
      α * Real.Gamma ((k : ℝ) - α) / (Real.Gamma (1 - α) * (k.factorial : ℝ)) := by
  rw [Measure.real_def, ProbabilityTheory.genSibuyaMeasure_singleton,
    ENNReal.toReal_ofReal
      (ProbabilityTheory.genSibuyaPMF_nonneg le_rfl hα0.le (by simpa using hα1.le) k),
    ProbabilityTheory.genSibuyaPMF_eq_gamma le_rfl (by simpa using hα1) hk,
    Nat.cast_one, Real.Gamma_one, mul_one,
    show (1 : ℝ) + (k : ℝ) = ((k : ℝ) + 1) by ring,
    Real.Gamma_nat_eq_factorial]
  have harg : 1 - α + (k : ℝ) - 1 = (k : ℝ) - α := by ring
  rw [harg]
  ring

/-- **Example 4 PGF**: $f(s) = 1 - (1 - s)^\alpha$ for $s \in [0, 1]$ and $\alpha \in (0, 1)$. -/
theorem pgf_id_sibuyaMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (ProbabilityTheory.genSibuyaMeasure 1 α) s = 1 - (1 - s) ^ α := by
  have hpow := ProbabilityTheory.pow_mul_pgf_id_genSibuyaMeasure le_rfl
    (by simpa using hα0) (by simpa using hα1.le) (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  simpa using hpow

/-- **Example 4 Laplace transform**:
$\psi(u) = 1 - (1 - \mathrm{e}^{-u})^\alpha$ for $u \ge 0$ and $\alpha \in (0, 1)$. -/
theorem laplaceX_sibuya {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u : ℝ} (hu : 0 ≤ u) :
    laplaceX (canonicalIIDMeasure (sibuyaRealMeasure α)) canonicalIIDSeq u =
      1 - (1 - Real.exp (-u)) ^ α := by
  have := ProbabilityTheory.isProbabilityMeasure_genSibuyaMeasure le_rfl hα0 (by simpa using hα1.le)
  rw [sibuyaRealMeasure_def, laplaceX_canonicalIID_map_natCast]
  exact pgf_id_sibuyaMeasure hα0 hα1 ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

/-- **Example 4 Laplace asymptotic**: $1 - \psi(u) \sim u^\alpha$ as $u \to 0^+$ for
$\alpha \in (0, 1)$. -/
theorem isEquivalent_one_sub_laplaceX_sibuya {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun u : ℝ ↦ 1 -
      laplaceX (canonicalIIDMeasure (sibuyaRealMeasure α)) canonicalIIDSeq u) ~[𝓝[>] (0 : ℝ)]
      (fun u : ℝ ↦ u ^ α) := by
  refine (isEquivalent_one_sub_exp_neg_rpow hα0).congr_left
    (eventually_mem_nhdsWithin.mono fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ ?_)
  dsimp only
  rw [laplaceX_sibuya hα0 hα1 hu.out.le, sub_sub_cancel]

/-- **Example 4 regular-tail property via Bingham–Doney**: for $\alpha \in (0, 1)$, the canonical
Sibuya model satisfies `HasRegularTail` with index $\alpha$ and
$\ell \equiv \Gamma(1 - \alpha)^{-1}$. -/
theorem hasRegularTail_sibuya {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasRegularTail (canonicalIIDMeasure (sibuyaRealMeasure α)) canonicalIIDSeq α
      (fun _ ↦ (Real.Gamma (1 - α))⁻¹) := by
  have := isProbabilityMeasure_sibuyaRealMeasure hα0 hα1
  have hX := isIIDPosSeq_sibuya hα0 hα1
  have hprob_law : IsProbabilityMeasure
      (lawX (canonicalIIDMeasure (sibuyaRealMeasure α)) canonicalIIDSeq) :=
    hX.isProbabilityMeasure_lawX
  have hΓ : 0 < (Real.Gamma (1 - α))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  refine ⟨measurable_const, fun _ _ ↦ hΓ, isSlowlyVarying_const hΓ, ?_⟩
  have hlap : (fun u : ℝ ↦ 1 - ∫ x, Real.exp (-u * x)
      ∂lawX (canonicalIIDMeasure (sibuyaRealMeasure α)) canonicalIIDSeq) ~[𝓝[>] (0 : ℝ)]
      (fun u : ℝ ↦ (1 : ℝ) * u ^ α * (fun _ : ℝ ↦ (1 : ℝ)) u⁻¹) := by
    refine (isEquivalent_one_sub_laplaceX_sibuya hα0 hα1).congr'
      (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
    · dsimp only [Pi.sub_apply]
      rw [hX.laplaceX_eq_integral_lawX u]
      ring
    · simp
  have hbd := @ProbabilityTheory.isEquivalent_tail_rpow_of_one_sub_laplace
    (lawX (canonicalIIDMeasure (sibuyaRealMeasure α)) canonicalIIDSeq) hprob_law
    hX.lawX_Iio_zero α (1 : ℝ) hα1 zero_lt_one (fun _ ↦ (1 : ℝ))
    (isSlowlyVarying_const zero_lt_one) hlap
  refine hbd.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.sub_apply]
    rw [lawX_def, Measure.real_def, Measure.real_def,
      Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
    simp only [one_div, mul_comm]
    rw [one_mul]
    rfl
  · simp [mul_comm]

/-- **Example 4 coalescent regime**: for $\alpha \in (0, 1)$, the Sibuya model lies in the
discrete-time domain of attraction of the $\mathrm{PD}(\alpha, 0)$-coalescent and
$c_N \to 1 - \alpha$ as $N \to \infty$. -/
theorem sibuya_regime_Ioo_zero_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    InDiscreteDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (sibuyaRealMeasure α)) canonicalIIDSeq (N + 1))
        (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (sibuyaRealMeasure α))
        canonicalIIDSeq N) atTop (𝓝 (1 - α)) := by
  have := isProbabilityMeasure_sibuyaRealMeasure hα0 hα1
  have hX := isIIDPosSeq_sibuya hα0 hα1
  have ht := hasRegularTail_sibuya hα0 hα1
  exact ⟨hX.inDiscreteDomainOfAttraction_poissonDirichletZero_of_hasRegularTail hα0 hα1 ht,
    hX.tendsto_modelCoalescenceProb_of_hasRegularTail_Ioo_zero_one hα0 hα1 ht⟩

/-- **Example 4 ($\alpha$-stable remark, regular tail)**: for $\alpha \in (0, 1)$, any
`IsIIDPosSeq` with Laplace transform $\psi(u) = \mathrm{e}^{-u^\alpha}$ ($u \ge 0$) satisfies
`HasRegularTail μ X α (fun _ ↦ (Real.Gamma (1 - α))⁻¹)`. -/
theorem hasRegularTail_of_laplaceX_exp_neg_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hψ : ∀ u ≥ (0 : ℝ), laplaceX μ X u = Real.exp (-(u ^ α))) :
    HasRegularTail μ X α (fun _ ↦ (Real.Gamma (1 - α))⁻¹) := by
  have hprob_law : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  have hΓ : 0 < (Real.Gamma (1 - α))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  refine ⟨measurable_const, fun _ _ ↦ hΓ, isSlowlyVarying_const hΓ, ?_⟩
  have hrpow_tendsto : Tendsto (fun u : ℝ ↦ u ^ α) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_mem_nhdsWithin.mono fun u (hu : u ∈ Ioi (0 : ℝ)) ↦
        Real.rpow_pos_of_pos hu.out α⟩
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ α) 0 :=
      continuousAt_id.rpow_const (Or.inr hα0.le)
    simpa [Real.zero_rpow hα0.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hcomp : (fun u : ℝ ↦ 1 - Real.exp (-(u ^ α))) ~[𝓝[>] (0 : ℝ)] (fun u : ℝ ↦ u ^ α) := by
    have h1 := tendsto_one_sub_exp_neg_div_nhdsGT_zero.comp hrpow_tendsto
    refine isEquivalent_of_tendsto_one (h1.congr' (eventually_mem_nhdsWithin.mono
      fun u (_ : u ∈ Ioi (0 : ℝ)) ↦ rfl))
  have hlap : (fun u : ℝ ↦ 1 - ∫ x, Real.exp (-u * x) ∂lawX μ X) ~[𝓝[>] (0 : ℝ)]
      (fun u : ℝ ↦ (1 : ℝ) * u ^ α * (fun _ : ℝ ↦ (1 : ℝ)) u⁻¹) := by
    refine hcomp.congr' (eventually_mem_nhdsWithin.mono fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ ?_)
      (Eventually.of_forall fun u ↦ ?_)
    · dsimp only [Pi.sub_apply]
      rw [← hX.laplaceX_eq_integral_lawX u, hψ u hu.out.le]
      ring
    · simp
  have hbd := @ProbabilityTheory.isEquivalent_tail_rpow_of_one_sub_laplace
    (lawX μ X) hprob_law hX.lawX_Iio_zero α (1 : ℝ) hα1 zero_lt_one (fun _ : ℝ ↦ (1 : ℝ))
    (isSlowlyVarying_const zero_lt_one) hlap
  refine hbd.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.sub_apply]
    rw [lawX_def, Measure.real_def, Measure.real_def,
      Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
    simp only [one_div, mul_comm]
    rw [one_mul]
    rfl
  · simp [mul_comm]

/-- **Example 4 ($\alpha$-stable remark, coalescent regime)**: for $\alpha \in (0, 1)$, any
`IsIIDPosSeq` with Laplace transform $\psi(u) = \mathrm{e}^{-u^\alpha}$ ($u \ge 0$) lies in the
discrete-time domain of attraction of the $\mathrm{PD}(\alpha, 0)$-coalescent and satisfies
$c_N \to 1 - \alpha$ as $N \to \infty$. -/
theorem alphaStable_regime_Ioo_zero_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hψ : ∀ u ≥ (0 : ℝ), laplaceX μ X u = Real.exp (-(u ^ α))) :
    InDiscreteDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 (1 - α)) := by
  have ht := hasRegularTail_of_laplaceX_exp_neg_rpow hX hα0 hα1 hψ
  exact ⟨hX.inDiscreteDomainOfAttraction_poissonDirichletZero_of_hasRegularTail hα0 hα1 ht,
    hX.tendsto_modelCoalescenceProb_of_hasRegularTail_Ioo_zero_one hα0 hα1 ht⟩

/-- **Non-vacuity witness for the $\alpha$-stable remark**: the standard Lévy distribution
`TauCeti.Probability.levyMeasure 0 (1 / 2)` ($\alpha = 1 / 2$) satisfies
$\psi(u) = \mathrm{e}^{-\sqrt{u}}$ and lies in the discrete-time domain of attraction of the
$\mathrm{PD}(1 / 2, 0)$-coalescent with $c_N \to 1 / 2$. -/
theorem levyHalf_regime_Ioo_zero_one :
    InDiscreteDomainOfAttraction
        (fun N ↦ modelPhi
          (canonicalIIDMeasure (TauCeti.Probability.levyMeasure 0 (1 / 2))) canonicalIIDSeq (N + 1))
        (poissonDirichletZeroDiscreteCoalescentLaw (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb
        (canonicalIIDMeasure (TauCeti.Probability.levyMeasure 0 (1 / 2))) canonicalIIDSeq N)
        atTop (𝓝 (1 - (1 / 2 : ℝ))) := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have := TauCeti.Probability.isProbabilityMeasure_levyMeasure hc 0
  have hX : IsIIDPosSeq (canonicalIIDMeasure (TauCeti.Probability.levyMeasure 0 (1 / 2)))
      canonicalIIDSeq :=
    isIIDPosSeq_canonicalIID (TauCeti.Probability.ae_lt_levyMeasure 0 (1 / 2))
  refine alphaStable_regime_Ioo_zero_one hX hc (by norm_num) fun u hu ↦ ?_
  have hmgf := TauCeti.Probability.mgf_id_levyMeasure hc 0 (by linarith : -u ≤ 0)
  rw [hX.laplaceX_eq_integral_lawX u, lawX_canonicalIID]
  have hlap_mgf : (∫ x, Real.exp (-u * x) ∂TauCeti.Probability.levyMeasure 0 (1 / 2)) =
      mgf id (TauCeti.Probability.levyMeasure 0 (1 / 2)) (-u) := by
    simp [mgf]
  rw [hlap_mgf, hmgf, zero_mul, zero_sub, show -2 * (1 / 2 : ℝ) * -u = u by ring,
    Real.sqrt_eq_rpow]

end SibuyaExample

/-! ### 2. Example 5: Discrete Law with PGF $f(s) = (b + 1)s + b((1 - s)^\alpha - 1)$
(`main.tex:698–716`) -/

section Example5

/-- Probability mass function on $\mathbb{N}_0$ for Example 5 ($\alpha \in (1, 2)$,
$b \in (0, 1 / (\alpha - 1)]$): $p_0 = 0$, $p_1 = b + 1 - b\alpha$, and
$p_k = b (-1)^k \binom{\alpha}{k}$ for $k \ge 2$. -/
noncomputable def example5PMF (α b : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => b + 1 - b * α
  | k + 2 => b * ((-1 : ℝ) ^ (k + 2) * Ring.choose α (k + 2))

@[simp, grind =]
lemma example5PMF_zero (α b : ℝ) : example5PMF α b 0 = 0 := by rfl

@[simp, grind =]
lemma example5PMF_one (α b : ℝ) : example5PMF α b 1 = b + 1 - b * α := by rfl

@[simp, grind =]
lemma example5PMF_add_two (α b : ℝ) (k : ℕ) :
    example5PMF α b (k + 2) = b * ((-1 : ℝ) ^ (k + 2) * Ring.choose α (k + 2)) := by rfl

lemma example5PMF_of_two_le (α b : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    example5PMF α b k = b * ((-1 : ℝ) ^ k * Ring.choose α k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact example5PMF_add_two α b m

/-- Atomic measure on $\mathbb{N}$ associated with `example5PMF α b`. -/
noncomputable def example5NatMeasure (α b : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (example5PMF α b k) • Measure.dirac k

lemma example5NatMeasure_def (α b : ℝ) :
    example5NatMeasure α b =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (example5PMF α b k) • Measure.dirac k := by
  rfl

/-- Real-valued pushforward measure on $\mathbb{R}$ for Example 5. -/
noncomputable def example5RealMeasure (α b : ℝ) : Measure ℝ :=
  (example5NatMeasure α b).map (Nat.cast : ℕ → ℝ)

lemma example5RealMeasure_def (α b : ℝ) :
    example5RealMeasure α b = (example5NatMeasure α b).map (Nat.cast : ℕ → ℝ) := by
  rfl

/-- **Example 5 PMF (Gamma form)**: for $\alpha \in (1, 2)$ and $k \ge 2$,
$p_k = b \Gamma(k - \alpha) / (\Gamma(-\alpha) k!)$. -/
theorem example5PMF_eq_gamma {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {k : ℕ} (hk : 2 ≤ k) :
    example5PMF α b k = b * Real.Gamma ((k : ℝ) - α) / (Real.Gamma (-α) * (k.factorial : ℝ)) := by
  rw [example5PMF_of_two_le α b hk, Ring.choose_eq_smul, smul_eq_mul,
    descPochhammer_int_smeval_eq_eval, descPochhammer_eval_eq_prod_range]
  have hasc : ∀ n : ℕ, (ascPochhammer ℝ n).eval (-α) = ∏ j ∈ Finset.range n, (-α + (j : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, ih, Finset.prod_range_succ]
  have hprod : (-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, (α - (j : ℝ)) =
      (ascPochhammer ℝ k).eval (-α) := by
    rw [hasc k]
    have hneg : (-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, (α - (j : ℝ)) =
        ∏ j ∈ Finset.range k, ((-1 : ℝ) * (α - (j : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hneg]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have hne : ∀ m : ℕ, (-α : ℝ) ≠ -(m : ℝ) := fun m hm ↦ by
    have h1 : α = (m : ℝ) := by linarith
    rcases m with _ | _ | m
    · norm_num at h1; linarith
    · norm_num at h1; linarith
    · have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      linarith
  have hΓ : (-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, (α - (j : ℝ)) =
      Real.Gamma ((k : ℝ) - α) / Real.Gamma (-α) := by
    rw [hprod, ← Real.Gamma_add_nat_div_Gamma_eq (-α) hne (n := k),
      show -α + (k : ℝ) = (k : ℝ) - α by ring]
  calc b * ((-1 : ℝ) ^ k * ((k.factorial : ℝ)⁻¹ * ∏ j ∈ Finset.range k, (α - (j : ℝ))))
      = b * ((-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, (α - (j : ℝ))) / (k.factorial : ℝ) := by ring
    _ = b * (Real.Gamma ((k : ℝ) - α) / Real.Gamma (-α)) / (k.factorial : ℝ) := by rw [hΓ]
    _ = b * Real.Gamma ((k : ℝ) - α) / (Real.Gamma (-α) * (k.factorial : ℝ)) := by ring

/-- Nonnegativity of `example5PMF α b k` for $\alpha \in (1, 2)$ and
$b \in [0, 1 / (\alpha - 1)]$. -/
theorem example5PMF_nonneg {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1 / (α - 1)) (k : ℕ) : 0 ≤ example5PMF α b k := by
  rcases k with _ | _ | k
  · simp
  · rw [example5PMF_one]
    have hba : b * (α - 1) ≤ 1 := (le_div_iff₀ (sub_pos.mpr hα1)).mp hb1
    linarith
  · rw [example5PMF_eq_gamma hα1 hα2 (Nat.le_add_left 2 k)]
    have hΓ1α : Real.Gamma (1 - α) < 0 := by
      have h2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα2)
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring,
        Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne)] at h2
      nlinarith
    have hΓ_neg_α : 0 < Real.Gamma (-α) := by
      rw [show (1 : ℝ) - α = -α + 1 by ring, Real.Gamma_add_one (by linarith : -α ≠ 0)] at hΓ1α
      nlinarith
    have hΓkα : 0 < Real.Gamma (((k + 2 : ℕ) : ℝ) - α) := by
      refine Real.Gamma_pos_of_pos ?_
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
      linarith
    exact div_nonneg (mul_nonneg hb0 hΓkα.le) (mul_nonneg hΓ_neg_α.le (Nat.cast_nonneg _))

/-- Total mass unity: $\sum_{k=0}^\infty p_k = 1$ for $\alpha > 0$. -/
theorem hasSum_example5PMF_one {α b : ℝ} (hα : 0 < α) : HasSum (example5PMF α b) 1 := by
  have hs : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ (j + 1) * Ring.choose α (j + 2))
      (1 - (-1 : ℝ) ^ 0 * Ring.choose α 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (ProbabilityTheory.hasSum_sibuyaTerm_one hα)
    rwa [Finset.sum_range_one] at h0
  simp only [pow_zero, one_mul, Ring.choose_one_right] at hs
  have hs' := hs.neg.mul_left b
  have hs2 : HasSum (fun j : ℕ ↦ example5PMF α b (j + 2)) (b * (α - 1)) := by
    convert hs'.congr_fun (fun j ↦ ?_) using 1
    · ring
    · rw [example5PMF_add_two, pow_succ (-1 : ℝ) (j + 1)]
      ring
  rw [← hasSum_nat_add_iff' 2]
  rw [Finset.sum_range_succ, Finset.sum_range_one, example5PMF_zero, example5PMF_one, zero_add]
  convert hs2 using 1
  ring

/-- `example5NatMeasure α b` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_example5NatMeasure {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (α - 1)) :
    IsProbabilityMeasure (example5NatMeasure α b) where
  measure_univ := by
    have hsum := hasSum_example5PMF_one (b := b) (zero_lt_one.trans hα1)
    rw [example5NatMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (example5PMF_nonneg hα1 hα2 hb0 hb1) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]

/-- `example5RealMeasure α b` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_example5RealMeasure {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (α - 1)) :
    IsProbabilityMeasure (example5RealMeasure α b) := by
  have := isProbabilityMeasure_example5NatMeasure hα1 hα2 hb0 hb1
  exact isProbabilityMeasure_map_natCast (example5NatMeasure α b)

/-- Singleton mass of `example5NatMeasure α b`. -/
theorem example5NatMeasure_real_singleton {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (α - 1)) (k : ℕ) :
    (example5NatMeasure α b).real {k} = example5PMF α b k := by
  rw [Measure.real_def, example5NatMeasure_def, Measure.sum_apply _ (measurableSet_singleton k)]
  have hsingle : (∑' n : ℕ, (ENNReal.ofReal (example5PMF α b n) • Measure.dirac n) {k}) =
      ENNReal.ofReal (example5PMF α b k) := by
    rw [tsum_eq_single k fun n hn ↦ by
      simp [Measure.dirac_apply' _ (measurableSet_singleton k), hn]]
    simp
  rw [hsingle, ENNReal.toReal_ofReal (example5PMF_nonneg hα1 hα2 hb0 hb1 k)]

/-- The canonical i.i.d. sequence for `example5RealMeasure α b` satisfies `IsIIDPosSeq`. -/
theorem isIIDPosSeq_example5 {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (α - 1)) :
    IsIIDPosSeq (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq := by
  have := isProbabilityMeasure_example5NatMeasure hα1 hα2 hb0 hb1
  refine isIIDPosSeq_map_natCast ?_
  rw [example5NatMeasure_def, Measure.sum_apply _ (measurableSet_singleton 0)]
  rw [tsum_eq_single 0 fun n hn ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton 0), hn]]
  simp

/-- **Example 5 PGF**:
$f(s) = (b + 1)s + b((1 - s)^\alpha - 1)$ for $s \in [0, 1]$, $\alpha \in (1, 2)$, and
$b \in [0, 1 / (\alpha - 1)]$. -/
theorem pgf_id_example5NatMeasure {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (α - 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (example5NatMeasure α b) s =
      (b + 1) * s + b * ((1 - s) ^ α - 1) := by
  have := isProbabilityMeasure_example5NatMeasure hα1 hα2 hb0 hb1
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  rw [TauCeti.Probability.pgf_eq_tsum (example5NatMeasure α b) hs_abs]
  have hcongr : (fun n : ℕ ↦ (example5NatMeasure α b).real {n} * s ^ n) =
      fun n : ℕ ↦ example5PMF α b n * s ^ n :=
    funext fun n ↦ by rw [example5NatMeasure_real_singleton hα1 hα2 hb0 hb1 n]
  rw [hcongr]
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · simp only [one_pow, mul_one, sub_self]
    rw [(hasSum_example5PMF_one (b := b) (zero_lt_one.trans hα1)).tsum_eq,
      Real.zero_rpow (zero_lt_one.trans hα1).ne']
    ring
  · have hs_lt : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs1⟩
    have hbin : HasSum (fun j : ℕ ↦ Ring.choose α (j + 2) * (-1 : ℝ) ^ (j + 2) * s ^ (j + 2))
        ((1 - s) ^ α - (Ring.choose α 0 * (-1 : ℝ) ^ 0 * s ^ 0 +
          Ring.choose α 1 * (-1 : ℝ) ^ 1 * s ^ 1)) := by
      have h0 := (hasSum_nat_add_iff' 2).mpr (ProbabilityTheory.hasSum_choose_mul_neg_pow α hs_lt)
      rwa [Finset.sum_range_succ, Finset.sum_range_one] at h0
    simp only [Ring.choose_zero_right, pow_zero, mul_one, Ring.choose_one_right, pow_one] at hbin
    have hsum2 : HasSum (fun j : ℕ ↦ example5PMF α b (j + 2) * s ^ (j + 2))
        (b * ((1 - s) ^ α - (1 + α * (-1 : ℝ) * s))) := by
      refine (hbin.mul_left b).congr_fun fun j ↦ ?_
      rw [example5PMF_add_two]
      ring
    have hfull : HasSum (fun n : ℕ ↦ example5PMF α b n * s ^ n)
        ((b + 1) * s + b * ((1 - s) ^ α - 1)) := by
      rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one,
        example5PMF_zero, example5PMF_one, pow_zero, pow_one, zero_mul, zero_add]
      convert hsum2 using 1
      ring
    exact hfull.tsum_eq

/-- Integrability of $X_0$ under the Example 5 law for $\alpha \in (1, 2)$ and
$b \in [0, 1 / (\alpha - 1)]$. -/
theorem integrable_example5 {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (α - 1)) :
    Integrable (canonicalIIDSeq 0) (canonicalIIDMeasure (example5RealMeasure α b)) := by
  have := isProbabilityMeasure_example5RealMeasure hα1 hα2 hb0 hb1
  have := isProbabilityMeasure_example5NatMeasure hα1 hα2 hb0 hb1
  have hX := isIIDPosSeq_example5 hα1 hα2 hb0 hb1
  have hmap : (canonicalIIDMeasure (example5RealMeasure α b)).map (canonicalIIDSeq 0) =
      example5RealMeasure α b := by
    rw [canonicalIIDMeasure_def, canonicalIIDSeq_def, Measure.infinitePi_map_eval]
  change Integrable (id ∘ canonicalIIDSeq 0) (canonicalIIDMeasure (example5RealMeasure α b))
  rw [← integrable_map_measure measurable_id.aestronglyMeasurable (hX.measurable 0).aemeasurable,
    hmap, example5RealMeasure_def, MeasurableEmbedding.natCast.integrable_map_iff]
  rw [example5NatMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hs := ProbabilityTheory.hasSum_sibuyaTerm_one (sub_pos.mpr hα1)
  have hs' := hs.mul_left (b * α)
  rw [mul_one] at hs'
  have hsum2 : HasSum (fun j : ℕ ↦ example5PMF α b (j + 2) * ((j + 2 : ℕ) : ℝ)) (b * α) := by
    refine hs'.congr_fun fun j ↦ ?_
    rw [example5PMF_add_two, Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
      descPochhammer_int_smeval_eq_eval, descPochhammer_int_smeval_eq_eval,
      descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_add, pow_two]
    have hfac : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hfac, hj2]
  have hfull : HasSum (fun k : ℕ ↦ example5PMF α b k * (k : ℝ)) (b + 1) := by
    rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one,
      example5PMF_zero, example5PMF_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one]
    convert hsum2 using 1
    ring
  refine hfull.summable.congr fun k ↦ ?_
  rw [Function.comp_apply, id_eq, Real.norm_natCast,
    ENNReal.toReal_ofReal (example5PMF_nonneg hα1 hα2 hb0 hb1 k)]

/-- **Example 5 mean**: $\mu = \mathbb{E}[X_0] = b + 1$ for $\alpha \in (1, 2)$ and
$b \in [0, 1 / (\alpha - 1)]$. -/
theorem meanX_example5 {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (α - 1)) :
    meanX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq = b + 1 := by
  have := isProbabilityMeasure_example5RealMeasure hα1 hα2 hb0 hb1
  have := isProbabilityMeasure_example5NatMeasure hα1 hα2 hb0 hb1
  have hX := isIIDPosSeq_example5 hα1 hα2 hb0 hb1
  rw [meanX_def, show (∫ ω, canonicalIIDSeq 0 ω
      ∂canonicalIIDMeasure (example5RealMeasure α b)) =
      ∫ ω, id (canonicalIIDSeq 0 ω)
        ∂canonicalIIDMeasure (example5RealMeasure α b) from rfl,
    integral_comp_X_zero hX measurable_id, lawX_canonicalIID,
    example5RealMeasure_def, MeasurableEmbedding.natCast.integral_map, example5NatMeasure_def,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hs := ProbabilityTheory.hasSum_sibuyaTerm_one (sub_pos.mpr hα1)
  have hs' := hs.mul_left (b * α)
  rw [mul_one] at hs'
  have hsum2 : HasSum (fun j : ℕ ↦ example5PMF α b (j + 2) * ((j + 2 : ℕ) : ℝ)) (b * α) := by
    refine hs'.congr_fun fun j ↦ ?_
    rw [example5PMF_add_two, Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
      descPochhammer_int_smeval_eq_eval, descPochhammer_int_smeval_eq_eval,
      descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_add, pow_two]
    have hfac : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hfac, hj2]
  have hfull : HasSum (fun k : ℕ ↦ example5PMF α b k * (k : ℝ)) (b + 1) := by
    rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one,
      example5PMF_zero, example5PMF_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one]
    convert hsum2 using 1
    ring
  refine hfull.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_) |>.symm
  simp only [id_eq, smul_eq_mul,
    ENNReal.toReal_ofReal (example5PMF_nonneg hα1 hα2 hb0 hb1 k)]

/-- **Example 5 Laplace transform**:
$\psi(u) = (b + 1)\mathrm{e}^{-u} + b((1 - \mathrm{e}^{-u})^\alpha - 1)$ for $u \ge 0$,
$\alpha \in (1, 2)$, and $b \in [0, 1 / (\alpha - 1)]$. -/
theorem laplaceX_example5 {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / (α - 1)) {u : ℝ} (hu : 0 ≤ u) :
    laplaceX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq u =
      (b + 1) * Real.exp (-u) + b * ((1 - Real.exp (-u)) ^ α - 1) := by
  have := isProbabilityMeasure_example5NatMeasure hα1 hα2 hb0 hb1
  rw [example5RealMeasure_def, laplaceX_canonicalIID_map_natCast]
  exact pgf_id_example5NatMeasure hα1 hα2 hb0 hb1
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

/-- **Example 5 Laplace asymptotic**: $\psi(u) - 1 + (b + 1)u \sim b u^\alpha$ as $u \to 0^+$
for $\alpha \in (1, 2)$ and $b \in (0, 1 / (\alpha - 1)]$. -/
theorem isEquivalent_laplaceX_sub_linear_example5 {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 < b) (hb1 : b ≤ 1 / (α - 1)) :
    (fun u : ℝ ↦ laplaceX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq u -
        1 + (b + 1) * u) ~[𝓝[>] (0 : ℝ)]
      (fun u : ℝ ↦ b * u ^ α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have h1 : Tendsto (fun u : ℝ ↦ ((b + 1) * (Real.exp (-u) - 1 + u)) / (b * u ^ α))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow0 : Tendsto (fun u : ℝ ↦ ((b + 1) / b) * u ^ (2 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (2 - α)) 0 :=
        continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hα2).le)
      have h0 : Tendsto (fun u : ℝ ↦ u ^ (2 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hα2).ne'] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using h0.const_mul ((b + 1) / b)
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hu_pos : 0 < u := hu.1
    have hu_le : u ≤ 1 := hu.2.le
    have hexp_c := Complex.exp_bound_sq (0 : ℂ) ((-u : ℝ) : ℂ)
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos] using hu_le)
    simp only [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, norm_one, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hu_pos] at hexp_c
    have hexp_r : |Real.exp (-u) - 1 + u| ≤ u ^ 2 := by
      have hre : (Complex.exp ((-u : ℝ) : ℂ) - 1 - ((-u : ℝ) : ℂ)).re =
          Real.exp (-u) - 1 + u := by
        rw [← Complex.ofReal_exp]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        ring
      rw [← hre]
      exact (Complex.abs_re_le_norm _).trans hexp_c
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by positivity)
      (by linarith [Real.add_one_le_exp (-u)])) (mul_nonneg hb0.le (Real.rpow_nonneg hu_pos.le _)))]
    have hdiv_le : ((b + 1) * (Real.exp (-u) - 1 + u)) / (b * u ^ α) ≤
        ((b + 1) / b) * (u ^ 2 / u ^ α) := by
      have hnn : 0 ≤ Real.exp (-u) - 1 + u := by linarith [Real.add_one_le_exp (-u)]
      rw [← abs_of_nonneg hnn]
      calc ((b + 1) * |Real.exp (-u) - 1 + u|) / (b * u ^ α)
          ≤ ((b + 1) * u ^ 2) / (b * u ^ α) := by gcongr
        _ = ((b + 1) / b) * (u ^ 2 / u ^ α) := by ring
    refine hdiv_le.trans_eq ?_
    congr 1
    rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu_pos]
    congr 1
  have h2 : Tendsto (fun u : ℝ ↦ (b * (1 - Real.exp (-u)) ^ α) / (b * u ^ α))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlim := (isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono
      fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ (Real.rpow_pos_of_pos hu.out α).ne')).mp
      (isEquivalent_one_sub_exp_neg_rpow hα0)
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun u _ ↦ ?_)
    dsimp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ hb0.ne']
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine isEquivalent_of_tendsto_one (hsum.congr' (eventually_mem_nhdsWithin.mono
    fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ ?_))
  dsimp only [Pi.div_apply]
  rw [laplaceX_example5 hα1 hα2 hb0.le hb1 hu.out.le]
  ring

/-- **Example 5 regular-tail property via Bingham–Doney**: for $\alpha \in (1, 2)$ and
$b \in (0, 1 / (\alpha - 1)]$, the canonical Example 5 model satisfies `HasRegularTail` with index
$\alpha$ and $\ell \equiv b / (-\Gamma(1 - \alpha))$. -/
theorem hasRegularTail_example5 {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 < b) (hb1 : b ≤ 1 / (α - 1)) :
    HasRegularTail (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq α
      (fun _ ↦ b / (-Real.Gamma (1 - α))) := by
  have := isProbabilityMeasure_example5RealMeasure hα1 hα2 hb0.le hb1
  have hX := isIIDPosSeq_example5 hα1 hα2 hb0.le hb1
  have hprob_law : IsProbabilityMeasure
      (lawX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq) :=
    hX.isProbabilityMeasure_lawX
  have hΓ_pos : 0 < -Real.Gamma (1 - α) := by
    have h2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα2)
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring,
      Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne)] at h2
    nlinarith
  have hℓ_pos : 0 < b / (-Real.Gamma (1 - α)) := div_pos hb0 hΓ_pos
  refine ⟨measurable_const, fun _ _ ↦ hℓ_pos, isSlowlyVarying_const hℓ_pos, ?_⟩
  have hint_id : Integrable id
      (lawX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq) := by
    rw [lawX_canonicalIID]
    have hi := integrable_example5 hα1 hα2 hb0.le hb1
    have hmap : (canonicalIIDMeasure (example5RealMeasure α b)).map (canonicalIIDSeq 0) =
        example5RealMeasure α b := by
      rw [canonicalIIDMeasure_def, canonicalIIDSeq_def, Measure.infinitePi_map_eval]
    change Integrable (id ∘ canonicalIIDSeq 0) (canonicalIIDMeasure (example5RealMeasure α b)) at hi
    rwa [← integrable_map_measure measurable_id.aestronglyMeasurable
      (hX.measurable 0).aemeasurable, hmap] at hi
  have hmean : ∫ x : ℝ, x
      ∂lawX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq = b + 1 := by
    have hic := integral_comp_X_zero hX (g := id) measurable_id
    simp only [id_eq] at hic
    rw [← hic, ← meanX_def, meanX_example5 hα1 hα2 hb0.le hb1]
  have hlap : (fun u : ℝ ↦ (∫ x, Real.exp (-u * x)
      ∂lawX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq) - 1 +
      (∫ x, x ∂lawX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq) * u)
      ~[𝓝[>] (0 : ℝ)]
      (fun u : ℝ ↦ b * u ^ α * (fun _ : ℝ ↦ (1 : ℝ)) u⁻¹) := by
    refine (isEquivalent_laplaceX_sub_linear_example5 hα1 hα2 hb0 hb1).congr'
      (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
    · dsimp only [Pi.sub_apply]
      rw [hX.laplaceX_eq_integral_lawX u, hmean]
      ring
    · simp
  have hbd := @ProbabilityTheory.isEquivalent_tail_rpow_of_laplace_sub_linear
    (lawX (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq) hprob_law
    hX.lawX_Iio_zero α b hα1 hα2 hb0 hint_id (fun _ : ℝ ↦ (1 : ℝ))
    (isSlowlyVarying_const zero_lt_one) hlap
  refine hbd.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.sub_apply]
    rw [lawX_def, Measure.real_def, Measure.real_def,
      Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
    simp only [mul_comm]
    rw [one_mul]
    rfl
  · simp [mul_comm]

/-- **Example 5 coalescent regime**: for $\alpha \in (1, 2)$ and $b \in (0, 1 / (\alpha - 1)]$, the
canonical Example 5 model lies in the continuous-time domain of attraction of the
$\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent with
$c_N \sim \frac{(\alpha - 1) \Gamma(\alpha + 1) b}{(b + 1)^\alpha N^{\alpha - 1}}$ and
$c_N \to 0$. -/
theorem example5_regime_Ioo_one_two {α b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb0 : 0 < b) (hb1 : b ≤ 1 / (α - 1)) :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (example5RealMeasure α b)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (example5RealMeasure α b))
          canonicalIIDSeq (N + 1))
        (betaCoalescentLaw α) ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (example5RealMeasure α b))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ (α - 1) * Real.Gamma (α + 1) * b /
          ((b + 1) ^ α * (N : ℝ) ^ (α - 1)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (example5RealMeasure α b))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  have := isProbabilityMeasure_example5RealMeasure hα1 hα2 hb0.le hb1
  have hX := isIIDPosSeq_example5 hα1 hα2 hb0.le hb1
  have ht := hasRegularTail_example5 hα1 hα2 hb0 hb1
  refine ⟨hX.inContinuousDomainOfAttraction_beta_of_hasRegularTail ht hα1 hα2, ?_,
    hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo ht hα1 hα2⟩
  refine (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo ht hα1 hα2).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ ?_))
  have hΓ2α : Real.Gamma (2 - α) = (α - 1) * (-Real.Gamma (1 - α)) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne)]
    ring
  have hΓ1α_ne : -Real.Gamma (1 - α) ≠ 0 := by
    have h2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα2)
    rw [hΓ2α] at h2
    exact fun h ↦ by simp [h] at h2
  have hΓ1α_ne' : Real.Gamma (1 - α) ≠ 0 := neg_ne_zero.mp hΓ1α_ne
  rw [meanX_example5 hα1 hα2 hb0.le hb1, Real.rpow_neg (by positivity), hΓ2α]
  field_simp [hΓ1α_ne, hΓ1α_ne']

end Example5

end Papers.arxiv_2106_10939
