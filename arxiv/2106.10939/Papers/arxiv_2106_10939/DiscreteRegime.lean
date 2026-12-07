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
public import Papers.arxiv_2106_10939.WeightMoments
import PaperLib.Analysis.Asymptotics.KaramataInverse
import PaperLib.Probability.Moments.BinghamDoney
import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Independence.Integration

/-!
# Discrete-Time Coalescent Regimes ($\mathrm{PD}(\alpha, 0)$ and Star-Shaped)

This module formalizes parts `(v)` and `(vi)` of Theorem 1 of Thierry Huillet and
Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher models*
(`arXiv:2106.10939v2`):

* **Theorem 1(v) ($\alpha \in (0, 1)$, discrete-time $\mathrm{PD}(\alpha, 0)$-coalescent regime)**:
  existence of an asymptotic scaling sequence `a N` with
  `Real.Gamma (1 - α) * ℓ (a N) ~[atTop] (a N) ^ α / (N : ℝ)`, Laplace moment asymptotics
  `φ_k(u) ~[𝓝[>] 0] α * Real.Gamma ((k : ℝ) - α) * u ^ (α - (k : ℝ)) * ℓ u⁻¹`, Karamata
  reduction, convergence of all finite-sample collision probabilities
  `modelPhi μ X N j k → poissonDirichletZeroPhi α j k`, convergence `c_N → 1 - α`, and
  `InDiscreteDomainOfAttraction` to `poissonDirichletZeroDiscreteCoalescentLaw`.
* **Theorem 1(vi) ($\alpha = 0$, discrete-time star-shaped coalescent regime)**:
  weight-moment asymptotics `(N : ℝ) * ∫ ω, (simplicialWeight X N ⟨0, _⟩ ω) ^ p ∂μ → 1` for all
  `p > 0`, pair coalescence convergence `c_N → 1`, vanishing simultaneous-merger limits
  `modelPhi μ X N j k → 0` for `j ≥ 2`, and `InDiscreteDomainOfAttraction` to
  `starShapedDiscreteCoalescentLaw`.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2, Theorem 1(v)–(vi),
  lines 448–459; Section 4, lines 1178–1298 and 1439–1486.

## Formalization notes

None (uses the repaired uniform-bound Appendix Corollary 1 from
`Papers/arxiv_2106_10939/WeightMoments.lean`).
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-! ### 1. Common Measurability and Transition-Matrix Transfer Helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma measurable_laplaceX [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) :
    Measurable (laplaceX μ X) := by
  let hq : ℝ × Ω → ℝ := fun q ↦ Real.exp (-q.1 * X 0 q.2)
  have hq_meas : StronglyMeasurable (Function.uncurry fun u ω ↦ hq (u, ω)) :=
    ((measurable_fst.neg.mul ((hX.measurable 0).comp measurable_snd)).exp).stronglyMeasurable
  simpa only [laplaceX_def] using hq_meas.integral_prod_right.measurable

private lemma measurable_integral_pow_mul_exp [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (k : ℕ) : Measurable (fun u : ℝ ↦ ∫ ω, (X 0 ω) ^ k * Real.exp (-u * X 0 ω) ∂μ) := by
  let g : ℝ × Ω → ℝ := fun q ↦ (X 0 q.2) ^ k * Real.exp (-q.1 * X 0 q.2)
  have hg : StronglyMeasurable (Function.uncurry fun u ω ↦ g (u, ω)) :=
    ((((hX.measurable 0).comp measurable_snd).pow_const k).mul
      ((measurable_fst.neg.mul ((hX.measurable 0).comp measurable_snd)).exp)).stronglyMeasurable
  exact hg.integral_prod_right.measurable

private lemma antitoneOn_integral_pow_mul_exp [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (k : ℕ) :
    AntitoneOn (fun u : ℝ ↦ ∫ ω, (X 0 ω) ^ k * Real.exp (-u * X 0 ω) ∂μ) (Ioi 0) := by
  have : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  have h_eq : (fun u : ℝ ↦ ∫ ω, (X 0 ω) ^ k * Real.exp (-u * X 0 ω) ∂μ) =
      fun u : ℝ ↦ ∫ x, x ^ k * Real.exp (-u * x) ∂lawX μ X := funext fun u ↦ by
    have hm : Measurable (fun x : ℝ ↦ x ^ k * Real.exp (-u * x)) :=
      (continuous_pow k).measurable.mul (measurable_id.const_mul (-u)).exp
    rw [lawX_def]
    exact (integral_map (hX.measurable 0).aemeasurable hm.aestronglyMeasurable).symm
  rw [h_eq]
  exact antitoneOn_integral_pow_mul_exp_neg_mul hX.lawX_Iio_zero k

private lemma integral_pow_mul_exp_pos [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {u : ℝ} (hu : 0 < u) (k : ℕ) :
    0 < ∫ ω, (X 0 ω) ^ k * Real.exp (-u * X 0 ω) ∂μ := by
  have : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  have hm : Measurable (fun x : ℝ ↦ x ^ k * Real.exp (-u * x)) :=
    (continuous_pow k).measurable.mul (measurable_id.const_mul (-u)).exp
  have h_eq : ∫ ω, (X 0 ω) ^ k * Real.exp (-u * X 0 ω) ∂μ =
      ∫ x, x ^ k * Real.exp (-u * x) ∂lawX μ X := by
    rw [lawX_def]
    exact (integral_map (hX.measurable 0).aemeasurable hm.aestronglyMeasurable).symm
  rw [h_eq]
  exact integral_pow_mul_exp_neg_mul_pos hX.lawX_Iio_zero
    (by simp [hX.lawX_Ioi_zero]) hu k

private lemma modelPhi_zero [IsProbabilityMeasure μ] (_hX : IsIIDPosSeq μ X) {N : ℕ}
    (_hN : 1 ≤ N) (k : Fin 0 → ℕ) : modelPhi μ X N 0 k = 1 := by
  rw [modelPhi_of_le μ X (Nat.zero_le N) k, Nat.descFactorial_zero, Nat.cast_one, one_mul]
  simp

private lemma isCoalescentProbFamily_trunc [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N : ℕ} (hN : 1 ≤ N) :
    IsCoalescentProbFamily (fun j k ↦
      if j = 0 ∨ ∀ i, 1 ≤ k i then modelPhi μ X N j k else 0) := by
  have hΦ := isCoalescentProbFamily_modelPhi hX hN
  refine ⟨fun j k hk ↦ ?_, ?_, fun j σ k ↦ ?_, fun j k hk ↦ ?_⟩
  · simp only [show (j = 0 ∨ ∀ i, 1 ≤ k i) from Or.inr hk, ↓reduceIte]
    exact hΦ.nonneg j k hk
  · have hk1 : ∀ i : Fin 1, 1 ≤ (![1] : Fin 1 → ℕ) i := by intro i; fin_cases i; norm_num
    simp only [show (1 = 0 ∨ ∀ i : Fin 1, 1 ≤ (![1] : Fin 1 → ℕ) i) from Or.inr hk1, ↓reduceIte]
    exact hΦ.unit
  · have hiff : (∀ i : Fin j, 1 ≤ (k ∘ σ) i) ↔ ∀ i : Fin j, 1 ≤ k i :=
      ⟨fun h i ↦ by simpa [Function.comp_apply] using h (σ.symm i), fun h i ↦ h (σ i)⟩
    by_cases hj : j = 0 ∨ ∀ i, 1 ≤ k i
    · have hjσ : j = 0 ∨ ∀ i, 1 ≤ (k ∘ σ) i := hj.imp id hiff.mpr
      simp only [hjσ, hj, ↓reduceIte]
      exact hΦ.perm j σ k
    · have hjσ : ¬ (j = 0 ∨ ∀ i, 1 ≤ (k ∘ σ) i) := fun h ↦ hj (h.imp id hiff.mp)
      simp only [hjσ, hj, ↓reduceIte]
  · have hsnoc : ∀ i, 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) k 1 i :=
      Fin.lastCases (by simp) (fun i ↦ by simp [hk i])
    have hupd : ∀ i₀ i, 1 ≤ Function.update k i₀ (k i₀ + 1) i := fun i₀ i ↦ by
      by_cases h : i = i₀
      · subst h; simp
      · simp [h, hk i]
    have hupd' : ∀ i₀, j = 0 ∨ ∀ i, 1 ≤ Function.update k i₀ (k i₀ + 1) i :=
      fun i₀ ↦ Or.inr (hupd i₀)
    simp only [show (j = 0 ∨ ∀ i, 1 ≤ k i) from Or.inr hk,
      show (j + 1 = 0 ∨ ∀ i, 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) k 1 i) from Or.inr hsnoc,
      hupd', ↓reduceIte]
    exact hΦ.consistent j k hk

private lemma inDiscreteDomainOfAttraction_modelPhi_of_trunc
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {Φ₀ : (j : ℕ) → (Fin j → ℕ) → ℝ} (hΦ₀ : IsCoalescentProbFamily Φ₀)
    {limitLaw : ∀ (n : ℕ), 1 ≤ n → Measure (ℕ → FinPartition n)}
    (hlimLaw : ∀ n hn, limitLaw n hn = discreteCoalescentLaw Φ₀ hΦ₀ n hn)
    (hvalid0 : ∀ j k, j = 0 ∨ (∀ i, 1 ≤ k i) →
      Tendsto (fun N ↦ modelPhi μ X (N + 1) j k) atTop (𝓝 (Φ₀ j k)))
    (hΦ₀_zero : ∀ j k, ¬ (j = 0 ∨ (∀ i, 1 ≤ k i)) → Φ₀ j k = 0) :
    InDiscreteDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1)) limitLaw := by
  let Φ' : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ := fun N j k ↦
    if j = 0 ∨ ∀ i, 1 ≤ k i then modelPhi μ X (N + 1) j k else 0
  have hvalid' : ∀ᶠ N in atTop, IsCoalescentProbFamily (Φ' N) :=
    Eventually.of_forall fun N ↦ isCoalescentProbFamily_trunc hX (Nat.le_add_left 1 N)
  have hlim' : ∀ j (k : Fin j → ℕ), Tendsto (fun N ↦ Φ' N j k) atTop (𝓝 (Φ₀ j k)) := by
    intro j k
    by_cases hk : j = 0 ∨ ∀ i, 1 ≤ k i
    · simp only [Φ', hk, ↓reduceIte]
      exact hvalid0 j k hk
    · simp only [Φ', hk, ↓reduceIte, hΦ₀_zero j k hk]
      exact tendsto_const_nhds
  have hdoa' := inDiscreteDomainOfAttraction_discreteCoalescentLaw hΦ₀ hvalid' hlim'
  refine ⟨Eventually.of_forall fun N ↦ isCoalescentProbFamily_modelPhi hX (Nat.le_add_left 1 N),
    fun n hn ↦ by rw [hlimLaw n hn]; infer_instance, fun n hn _ ↦ ?_⟩
  have hinst : IsProbabilityMeasure (discreteCoalescentLaw Φ₀ hΦ₀ n hn) := inferInstance
  have hconv' := hdoa'.2.2 n hn
  have hlaw_pt : ((fun n hn ↦ discreteCoalescentLaw Φ₀ hΦ₀ n hn) n hn).toProbabilityMeasure =
      (limitLaw n hn).toProbabilityMeasure := by
    congr 1; exact (hlimLaw n hn).symm
  rw [hlaw_pt] at hconv'
  refine hconv'.congr' (Eventually.of_forall fun N ↦ ?_)
  have hmat_eq : coalescentTransitionMatrix (Φ' N) n =
      coalescentTransitionMatrix (modelPhi μ X (N + 1)) n := by
    ext π π'
    rw [coalescentTransitionMatrix_apply, coalescentTransitionMatrix_apply]
    split_ifs with hle
    · have h1 : ∀ i, 1 ≤ FinPartition.mergerSizes π π' i := FinPartition.one_le_mergerSizes hle
      dsimp only [Φ']
      simp only [show (π'.numBlocks = 0 ∨ ∀ i, 1 ≤ FinPartition.mergerSizes π π' i) from Or.inr h1,
        ↓reduceIte]
    · rfl
  have hd_eq :
      discreteCoalescentLaw (Φ' N) (isCoalescentProbFamily_trunc hX (Nat.le_add_left 1 N)) n hn =
      discreteCoalescentLaw (modelPhi μ X (N + 1))
        (isCoalescentProbFamily_modelPhi hX (Nat.le_add_left 1 N)) n hn := by
    simp only [discreteCoalescentLaw_def]
    generalize (isCoalescentProbFamily_trunc hX
      (Nat.le_add_left 1 N)).isStochasticMatrix_coalescentTransitionMatrix hn = h₁
    generalize (isCoalescentProbFamily_modelPhi hX
      (Nat.le_add_left 1 N)).isStochasticMatrix_coalescentTransitionMatrix hn = h₂
    revert h₁
    generalize hM₁ : coalescentTransitionMatrix (Φ' N) n = M₁
    intro h₁
    revert h₂
    generalize hM₂ : coalescentTransitionMatrix (modelPhi μ X (N + 1)) n = M₂
    intro h₂
    have hM : M₁ = M₂ := hM₁.symm.trans (hmat_eq.trans hM₂)
    subst hM
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [ancestralDiscreteProbMeasure_coe_of_valid
      (isCoalescentProbFamily_trunc hX (Nat.le_add_left 1 N)) hn,
    ancestralDiscreteProbMeasure_coe_of_valid
      (isCoalescentProbFamily_modelPhi hX (Nat.le_add_left 1 N)) hn,
    hd_eq]

end Helpers

/-! ### 2. Theorem 1(v): Discrete-Time $\mathrm{PD}(\alpha, 0)$ Regime ($0 < \alpha < 1$) -/

section PoissonDirichletZeroRegime

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma isEquivalent_one_sub_laplaceX [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {α : ℝ} (hα1 : α < 1) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) :
    (fun u : ℝ ↦ 1 - laplaceX μ X u) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ Real.Gamma (1 - α) * ℓ u⁻¹ * u ^ α) := by
  have : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  have heq := isEquivalent_one_sub_laplace_of_tail_rpow hX.lawX_Iio_zero hα1 ht.measurable
    ht.slowlyVarying (ht.lawX_tail_equiv hX)
  refine (heq.congr_left (Eventually.of_forall fun u ↦ ?_)).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun u ↦ by ring))
  rw [hX.laplaceX_eq_integral_lawX]

private lemma isEquivalent_integral_pow_mul_exp_X [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun u : ℝ ↦ ∫ ω, (X 0 ω) ^ k * Real.exp (-u * X 0 ω) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ α * Real.Gamma ((k : ℝ) - α) * u ^ (α - (k : ℝ)) * ℓ u⁻¹) := by
  have : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  have heq := isEquivalent_integral_pow_mul_exp_of_tail_rpow hX.lawX_Iio_zero hα0 hα1
    ht.measurable ht.slowlyVarying (ht.lawX_tail_equiv hX) hk
  refine heq.congr_left (Eventually.of_forall fun u ↦ ?_)
  have hm : Measurable (fun x : ℝ ↦ x ^ k * Real.exp (-u * x)) :=
    (continuous_pow k).measurable.mul (measurable_id.const_mul (-u)).exp
  change (∫ x : ℝ, x ^ k * Real.exp (-u * x) ∂lawX μ X) =
    ∫ ω : Ω, (X 0 ω) ^ k * Real.exp (-u * X 0 ω) ∂μ
  rw [lawX_def]
  exact integral_map (hX.measurable 0).aemeasurable hm.aestronglyMeasurable

/-- Existence of a scaling sequence `(a N)` with `0 < a N`, `a N → ∞`, and
$\Gamma(1 - \alpha) \ell(a_N) \sim a_N^\alpha / N$ for `0 < α < 1`. -/
theorem IsIIDPosSeq.exists_seq_gamma_mul_isEquivalent_div_of_hasRegularTail
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) :
    ∃ a : ℕ → ℝ, (∀ N, 0 < a N) ∧ Tendsto a atTop atTop ∧
      (fun N : ℕ ↦ Real.Gamma (1 - α) * ℓ (a N)) ~[atTop]
        (fun N ↦ (a N) ^ α / (N : ℝ)) := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1 / (1 - laplaceX μ X x⁻¹)
  have h1sub_pos : ∀ u > (0 : ℝ), 0 < 1 - laplaceX μ X u := fun u hu ↦ by
    have hlt := hX.strictAntiOn_laplaceX le_rfl hu.le hu
    rw [laplaceX_zero] at hlt
    linarith
  have hf_eq : (fun x : ℝ ↦ f x) ~[atTop]
      (fun x ↦ x ^ α / (Real.Gamma (1 - α) * ℓ x)) := by
    have heq0 := (isEquivalent_one_sub_laplaceX hX hα1 ht).comp_tendsto
      tendsto_inv_atTop_nhdsGT_zero
    have heq1 := heq0.inv
    refine (heq1.congr_left ?_).trans (EventuallyEq.isEquivalent ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply, Pi.inv_apply, f]
      simp only [not_le.mpr hx, ↓reduceIte, one_div]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply, Pi.inv_apply]
      rw [inv_inv, Real.inv_rpow hx.le, mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
      ring
  have hf_rv : IsRegularlyVarying f α :=
    ((ht.slowlyVarying.const_mul (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))).inv.rpow_mul α |>.congr
      (Eventually.of_forall fun x ↦ by dsimp only; ring)).of_isEquivalent hf_eq
  have hf_mono : MonotoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    dsimp only [f]
    simp only [not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
    refine one_div_le_one_div_of_le (h1sub_pos y⁻¹ (inv_pos.mpr hy)) ?_
    have hlap : laplaceX μ X x⁻¹ ≤ laplaceX μ X y⁻¹ :=
      hX.strictAntiOn_laplaceX.antitoneOn (inv_pos.mpr hy).le (inv_pos.mpr hx).le
        (inv_anti₀ hx hxy)
    linarith
  obtain ⟨hg_top, hg_inv⟩ := hf_rv.isAsymptoticInverseAtTop_generalizedInverse hα0 hf_mono
  let g := generalizedInverse f
  have hN_top : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha_top : Tendsto (fun N : ℕ ↦ g (N : ℝ)) atTop atTop := hg_top.comp hN_top
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ha_top.eventually (eventually_gt_atTop 0))
  let a : ℕ → ℝ := fun N ↦ if N < N₀ then 1 else g (N : ℝ)
  have ha_pos : ∀ N, 0 < a N := fun N ↦ by
    dsimp only [a]
    split_ifs with h
    · exact zero_lt_one
    · exact hN₀ N (not_lt.mp h)
  have ha_eq : a =ᶠ[atTop] fun N : ℕ ↦ g (N : ℝ) :=
    (eventually_ge_atTop N₀).mono fun N hN ↦ by
      dsimp only [a]
      simp only [not_lt.mpr hN, ↓reduceIte]
  have ha_top' : Tendsto a atTop atTop := ha_top.congr' ha_eq.symm
  have hcomp_f : (fun N : ℕ ↦ f (a N)) ~[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
    have h1 := hg_inv.comp_tendsto hN_top
    refine h1.congr_left ?_
    filter_upwards [ha_eq] with N hN
    dsimp only [Function.comp_apply, id_eq]
    rw [hN]
  have hcomp_rhs : (fun N : ℕ ↦ f (a N)) ~[atTop]
      (fun N ↦ (a N) ^ α / (Real.Gamma (1 - α) * ℓ (a N))) :=
    hf_eq.comp_tendsto ha_top'
  have heq_div : (fun N : ℕ ↦ (a N) ^ α / (Real.Gamma (1 - α) * ℓ (a N))) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ)) := hcomp_rhs.symm.trans hcomp_f
  have hdiv_step : (fun N : ℕ ↦ (a N) ^ α / ((a N) ^ α / (Real.Gamma (1 - α) * ℓ (a N)))) ~[atTop]
      (fun N : ℕ ↦ (a N) ^ α / (N : ℝ)) :=
    (Asymptotics.IsEquivalent.refl (u := fun N : ℕ ↦ (a N) ^ α) (l := atTop)).div heq_div
  have h1 : (fun N : ℕ ↦ Real.Gamma (1 - α) * ℓ (a N)) ~[atTop]
      (fun N : ℕ ↦ (a N) ^ α / (N : ℝ)) := by
    refine hdiv_step.congr_left ?_
    filter_upwards [eventually_gt_atTop 0] with N _
    have hapow : (a N) ^ α ≠ 0 := (Real.rpow_pos_of_pos (ha_pos N) α).ne'
    have hℓ0 : Real.Gamma (1 - α) * ℓ (a N) ≠ 0 :=
      (mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)) (ht.pos (a N) (ha_pos N))).ne'
    field_simp [hapow, hℓ0]
  exact ⟨a, ha_pos, ha_top', h1⟩

private lemma tendsto_mul_one_sub_laplaceX [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    {a : ℕ → ℝ} (ha_pos : ∀ N, 0 < a N) (ha_top : Tendsto a atTop atTop)
    (ha_asy : (fun N : ℕ ↦ Real.Gamma (1 - α) * ℓ (a N)) ~[atTop]
      (fun N ↦ (a N) ^ α / (N : ℝ))) (j : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - j : ℕ) : ℝ) * (1 - laplaceX μ X (a N)⁻¹)) atTop (𝓝 1) := by
  have hinv_gt : Tendsto (fun N : ℕ ↦ (a N)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp ha_top
  have h1sub : (fun N : ℕ ↦ 1 - laplaceX μ X (a N)⁻¹) ~[atTop]
      (fun N : ℕ ↦ Real.Gamma (1 - α) * ℓ (a N) * (a N) ^ (-α)) := by
    have h := (isEquivalent_one_sub_laplaceX hX hα1 ht).comp_tendsto hinv_gt
    refine h.congr_right (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [inv_inv, Real.inv_rpow (ha_pos N).le, Real.rpow_neg (ha_pos N).le]
  have hN_sub : (fun N : ℕ ↦ ((N - j : ℕ) : ℝ)) ~[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) - (j : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun N : ℕ ↦ 1 - (j : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hlim
      refine hlim.congr' ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hN0]
    refine h1.congr' ((eventually_ge_atTop j).mono fun N hN ↦ ?_)
    dsimp only [Pi.div_apply]
    rw [Nat.cast_sub hN]
  have hprod := hN_sub.mul
    (h1sub.trans (ha_asy.mul (IsEquivalent.refl (u := fun N ↦ (a N) ^ (-α)))))
  refine (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mp ?_
  refine hprod.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ha0 : (a N) ^ α * (a N) ^ (-α) = 1 := by
    rw [← Real.rpow_add (ha_pos N), add_neg_cancel, Real.rpow_zero]
  dsimp only [Pi.mul_apply, Function.const_apply]
  calc (N : ℝ) * ((a N) ^ α / (N : ℝ) * (a N) ^ (-α))
      = ((N : ℝ) / (N : ℝ)) * ((a N) ^ α * (a N) ^ (-α)) := by ring
    _ = 1 := by rw [div_self hN0, ha0, mul_one]

private lemma isRegularlyVaryingAtZero_prod_integral_pow_mul_exp [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) {j : ℕ} {k : Fin j → ℕ} (hk : ∀ i, 1 ≤ k i) :
    IsRegularlyVaryingAtZero
      (fun u : ℝ ↦ ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-u * X 0 ω) ∂μ)
      ((j : ℝ) * α - ∑ i : Fin j, (k i : ℝ)) := by
  let φ_i : Fin j → ℝ → ℝ := fun i u ↦ ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-u * X 0 ω) ∂μ
  let φ : ℝ → ℝ := fun u ↦ ∏ i : Fin j, φ_i i u
  have h_eq : φ ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ (∏ i : Fin j, α * Real.Gamma ((k i : ℝ) - α)) *
        u ^ ((j : ℝ) * α - ∑ i : Fin j, (k i : ℝ)) * (ℓ u⁻¹) ^ j) := by
    have hprod := Asymptotics.IsEquivalent.finsetProd (s := (Finset.univ : Finset (Fin j)))
      fun i _ ↦ isEquivalent_integral_pow_mul_exp_X hX hα0 hα1 ht (hk i)
    refine hprod.trans
      (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_))
    have hpow : ∀ s : Finset (Fin j),
        (∏ i ∈ s, u ^ (α - (k i : ℝ))) = u ^ (∑ i ∈ s, (α - (k i : ℝ))) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add hu]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow Finset.univ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hc_pos : 0 < ∏ i : Fin j, α * Real.Gamma ((k i : ℝ) - α) :=
    Finset.prod_pos fun i _ ↦ by
      have hki : 0 < (k i : ℝ) - α := by
        have : (1 : ℝ) ≤ (k i : ℝ) := Nat.one_le_cast.mpr (hk i)
        linarith
      exact mul_pos hα0 (Real.Gamma_pos_of_pos hki)
  have hℓj : IsSlowlyVarying (fun x : ℝ ↦ (∏ i : Fin j, α * Real.Gamma ((k i : ℝ) - α)) *
      (ℓ x) ^ j) :=
    (ht.slowlyVarying.rpow_const (j : ℝ) |>.congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ Real.rpow_natCast (ℓ x) j)).const_mul hc_pos
  have hrv_top : IsRegularlyVarying
      (fun x : ℝ ↦ (∏ i : Fin j, α * Real.Gamma ((k i : ℝ) - α)) *
        (x⁻¹) ^ ((j : ℝ) * α - ∑ i : Fin j, (k i : ℝ)) * (ℓ x) ^ j)
      (-((j : ℝ) * α - ∑ i : Fin j, (k i : ℝ))) := by
    have h1 := hℓj.rpow_mul (-((j : ℝ) * α - ∑ i : Fin j, (k i : ℝ)))
    refine h1.congr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
    ring
  have hrv_zero : IsRegularlyVaryingAtZero
      (fun u ↦ (∏ i : Fin j, α * Real.Gamma ((k i : ℝ) - α)) *
        u ^ ((j : ℝ) * α - ∑ i : Fin j, (k i : ℝ)) * (ℓ u⁻¹) ^ j)
      ((j : ℝ) * α - ∑ i : Fin j, (k i : ℝ)) := by
    rw [isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv]
    simpa only [inv_inv] using hrv_top
  exact hrv_zero.of_isEquivalent h_eq

private lemma karamata_reduction_Ioo_PD [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    {a : ℕ → ℝ} (ha_pos : ∀ N, 0 < a N) (ha_top : Tendsto a atTop atTop)
    (ha_asy : (fun N : ℕ ↦ Real.Gamma (1 - α) * ℓ (a N)) ~[atTop]
      (fun N ↦ (a N) ^ α / (N : ℝ)))
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ δ > (0 : ℝ), ∀ {k : Fin j → ℕ}, (∀ i, 1 ≤ k i) →
      (fun N : ℕ ↦ modelPhi μ X N j k) ~[atTop]
        (fun N : ℕ ↦
          ((N : ℝ) ^ j * (∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) /
            (Real.Gamma (∑ i : Fin j, (k i : ℝ)) * (a N) ^ (∑ i : Fin j, k i))) *
          ∫ t in Ioo (0 : ℝ) (δ * a N),
            t ^ ((j : ℝ) * α - 1) * (laplaceX μ X (t / a N)) ^ (N - j)) := by
  let g_psi : ℝ → ℝ := fun u ↦ 1 - laplaceX μ X u
  have hg_rv : IsRegularlyVaryingAtZero g_psi α := by
    have hℓ0 : IsSlowlyVaryingAtZero (fun u : ℝ ↦ Real.Gamma (1 - α) * ℓ u⁻¹) :=
      isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp
        (ht.slowlyVarying.const_mul (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)))
    have hrpow : IsRegularlyVaryingAtZero (fun u : ℝ ↦ u ^ α) α := by
      rw [isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv]
      refine (isRegularlyVarying_rpow (-α)).congr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only; rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
    have hbase : IsRegularlyVaryingAtZero (fun u : ℝ ↦ Real.Gamma (1 - α) * ℓ u⁻¹ * u ^ α) α := by
      rw [isRegularlyVaryingAtZero_iff]
      refine ⟨(hℓ0.eventually_pos.and (eventually_mem_nhdsWithin)).mono fun u ⟨hℓ, hu⟩ ↦
        mul_pos hℓ (Real.rpow_pos_of_pos hu _), fun c hc ↦ ?_⟩
      have hlim := (hℓ0.tendsto_div hc).mul (hrpow.tendsto_div hc)
      rw [one_mul] at hlim
      exact hlim.congr fun u ↦ (mul_div_mul_comm _ _ _ _).symm
    exact hbase.of_isEquivalent (isEquivalent_one_sub_laplaceX hX hα1 ht)
  obtain ⟨A, hA_pos, x₀, hx₀_pos, hg_pos_loc, hg_pot⟩ :=
    hg_rv.hasPotterBoundAtZero (measurable_const.sub (measurable_laplaceX hX))
      (α / 2) (half_pos hα0)
  let δ : ℝ := min 1 x₀
  have hδ_pos : 0 < δ := lt_min zero_lt_one hx₀_pos
  have hδ_le_x₀ : δ ≤ x₀ := min_le_right 1 x₀
  refine ⟨δ, hδ_pos, fun {k} hk ↦ ?_⟩
  let K : ℕ := ∑ i : Fin j, k i
  let K' : ℝ := ∑ i : Fin j, (k i : ℝ)
  have hKK' : K' = (K : ℝ) := by simp [K', K]
  let ρ : ℝ := (j : ℝ) * α - K'
  let c₁ : ℝ := 1 / (2 * A)
  have hc₁_pos : 0 < c₁ := by positivity
  have hNj_lim := tendsto_mul_one_sub_laplaceX hX hα0 hα1 ht ha_pos ha_top ha_asy j
  have hpot_tail : ∀ᶠ N in atTop, ∀ t : ℝ, 1 ≤ t → t < δ * a N →
      (laplaceX μ X (t / a N)) ^ (N - j) ≤ Real.exp (-c₁ * t ^ (α / 2)) := by
    filter_upwards [ha_top.eventually (eventually_ge_atTop δ⁻¹),
      hNj_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N haδ hNj t ht1 htδ
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have haN : 0 < a N := ha_pos N
    have h1a_mem : (a N)⁻¹ ∈ Ioc 0 x₀ :=
      ⟨inv_pos.mpr haN, ((inv_le_comm₀ haN hδ_pos).mpr haδ).trans hδ_le_x₀⟩
    have hta_mem : t / a N ∈ Ioc 0 x₀ :=
      ⟨div_pos ht0 haN, ((div_le_iff₀ haN).mpr htδ.le).trans hδ_le_x₀⟩
    have hp := hg_pot (t / a N) hta_mem (a N)⁻¹ h1a_mem
    have hrat : (a N)⁻¹ / (t / a N) = t⁻¹ := by field_simp [haN.ne', ht0.ne']
    rw [hrat, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
      max_rpow_eq_of_le_one (inv_pos.mpr ht0) (inv_le_one_of_one_le₀ ht1) (half_pos hα0),
      Real.rpow_neg (inv_pos.mpr ht0).le, Real.inv_rpow ht0.le, inv_inv] at hp
    have hpow_comb : t ^ (-α) * t ^ (α / 2) = t ^ (-(α / 2)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hga_le : g_psi (a N)⁻¹ ≤ A * t ^ (-(α / 2)) * g_psi (t / a N) :=
      (div_le_iff₀ (hg_pos_loc _ hta_mem)).mp
        (hp.trans_eq (by rw [mul_assoc, hpow_comb]))
    have hg_low : t ^ (α / 2) / A * g_psi (a N)⁻¹ ≤ g_psi (t / a N) := by
      have hmul := mul_le_mul_of_nonneg_left hga_le
        (div_nonneg (Real.rpow_nonneg ht0.le (α / 2)) hA_pos.le)
      have htpow : t ^ (α / 2) * t ^ (-(α / 2)) = 1 := by
        rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
      have hcancel : (t ^ (α / 2) / A) * (A * t ^ (-(α / 2)) * g_psi (t / a N)) =
          g_psi (t / a N) := by
        calc (t ^ (α / 2) / A) * (A * t ^ (-(α / 2)) * g_psi (t / a N))
            = (A / A) * (t ^ (α / 2) * t ^ (-(α / 2))) * g_psi (t / a N) := by ring
          _ = g_psi (t / a N) := by rw [div_self hA_pos.ne', htpow, one_mul, one_mul]
      linarith
    have hNj_low : c₁ * t ^ (α / 2) ≤ ((N - j : ℕ) : ℝ) * g_psi (t / a N) := by
      have h1 := mul_le_mul_of_nonneg_left hg_low (Nat.cast_nonneg (N - j))
      have h2 := mul_le_mul_of_nonneg_right hNj
        (div_nonneg (Real.rpow_nonneg ht0.le (α / 2)) hA_pos.le)
      have h_eq : c₁ * t ^ (α / 2) = 1 / 2 * (t ^ (α / 2) / A) := by dsimp only [c₁]; ring
      linarith
    have hψ_exp : laplaceX μ X (t / a N) ≤ Real.exp (-g_psi (t / a N)) := by
      simpa [g_psi, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-g_psi (t / a N))
    calc (laplaceX μ X (t / a N)) ^ (N - j)
        ≤ (Real.exp (-g_psi (t / a N))) ^ (N - j) :=
          pow_le_pow_left₀ (hX.laplaceX_pos (div_pos ht0 haN).le).le hψ_exp _
      _ = Real.exp (-(((N - j : ℕ) : ℝ) * g_psi (t / a N))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-c₁ * t ^ (α / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hpow_lim : Tendsto (fun N : ℕ ↦ (laplaceX μ X (a N)⁻¹) ^ (N - j)) atTop
      (𝓝 (Real.exp (-1))) := by
    have h_shift : Tendsto (fun m : ℕ ↦ (1 + (-(1 - laplaceX μ X (a (m + j))⁻¹))) ^ m)
        atTop (𝓝 (Real.exp (-1))) := by
      refine Real.tendsto_one_add_pow_exp_of_tendsto ?_
      refine ((hNj_lim.neg).comp (tendsto_add_atTop_nat j)).congr fun m ↦ ?_
      dsimp only [Function.comp_apply]; rw [Nat.add_sub_cancel]; ring
    rw [← tendsto_add_atTop_iff_nat j]
    exact h_shift.congr fun m ↦ by rw [Nat.add_sub_cancel]; ring_nf
  have hjα_pos : 0 < (j : ℝ) * α := mul_pos (by exact_mod_cast hj) hα0
  let η₁ : ℝ := (j : ℝ) * α / 2
  let η₂ : ℝ := α / 2
  have hη₁ : 0 < η₁ := half_pos hjα_pos
  have hη₂ : 0 < η₂ := half_pos hα0
  have hlow_int : IntegrableOn (fun t : ℝ ↦ t ^ ((j : ℝ) * α - η₁ - 1)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by dsimp only [η₁]; linarith))
  have hhigh_int : IntegrableOn (fun t : ℝ ↦ t ^ ((j : ℝ) * α + η₂ - 1) *
      Real.exp (-c₁ * t ^ (α / 2))) (Ioi 1) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by dsimp only [η₂]; linarith)
      (half_pos hα0) hc₁_pos).mono_set (Ioi_subset_Ioi zero_le_one)
  let C_low : ℝ := ∫ t in Ioc (0 : ℝ) 1, t ^ ((j : ℝ) * α - η₁ - 1)
  let C_high : ℝ := ∫ t in Ioi (1 : ℝ), t ^ ((j : ℝ) * α + η₂ - 1) * Real.exp (-c₁ * t ^ (α / 2))
  let c₀ : ℝ := Real.exp (-1) / (2 * ((j : ℝ) * α))
  have hc₀_pos : 0 < c₀ := div_pos (Real.exp_pos _) (mul_pos two_pos hjα_pos)
  let C : ℝ := max C_low C_high / c₀
  have hC_nn : 0 ≤ C := div_nonneg (le_max_of_le_left
    (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _)) hc₀_pos.le
  let fN : ℕ → ℝ → ℝ := fun N t ↦
    (Ioo (0 : ℝ) (δ * a N)).indicator
      (fun s ↦ s ^ (K' - 1) * (laplaceX μ X (s / a N)) ^ (N - j)) t
  have hf_meas : ∀ N, Measurable (fN N) := fun N ↦
    ((measurable_id.pow_const (K' - 1)).mul
      (((measurable_laplaceX hX).comp (measurable_id.div_const (a N))).pow_const (N - j))).indicator
      measurableSet_Ioo
  have hfN_nn : ∀ N t, 0 < t → 0 ≤ fN N t := fun N t _ ↦
    indicator_nonneg (fun s (hs : s ∈ Ioo 0 (δ * a N)) ↦ mul_nonneg (Real.rpow_nonneg hs.1.le _)
      (pow_nonneg (hX.laplaceX_pos (div_pos hs.1 (ha_pos N)).le).le _)) t
  have h_pow_Ioc : ∀ (N : ℕ) (γ : ℝ) {t : ℝ}, 0 < t →
      t ^ γ * fN N t ≤ t ^ (γ + K' - 1) := fun N γ {t} ht0 ↦ by
    dsimp only [fN]
    by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
    · rw [Set.indicator_of_mem hm]
      have hpow : t ^ γ * t ^ (K' - 1) = t ^ (γ + K' - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [← mul_assoc, hpow]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _)
        (pow_le_one₀ (hX.laplaceX_pos (div_pos ht0 (ha_pos N)).le).le
          (hX.laplaceX_le_one (div_pos ht0 (ha_pos N)).le))
    · rw [Set.indicator_of_notMem hm, mul_zero]; exact Real.rpow_nonneg ht0.le _
  have h_pow_Ioi : ∀ (N : ℕ) (γ : ℝ),
      (∀ t : ℝ, 1 ≤ t → t < δ * a N →
        (laplaceX μ X (t / a N)) ^ (N - j) ≤ Real.exp (-c₁ * t ^ (α / 2))) →
      ∀ {t : ℝ}, 1 < t →
        t ^ γ * fN N t ≤ t ^ (γ + K' - 1) * Real.exp (-c₁ * t ^ (α / 2)) :=
    fun N γ hN_pot {t} ht1 ↦ by
      have ht0 : 0 < t := zero_lt_one.trans ht1
      dsimp only [fN]
      by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
      · rw [Set.indicator_of_mem hm]
        have hpow : t ^ γ * t ^ (K' - 1) = t ^ (γ + K' - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        rw [← mul_assoc, hpow]
        exact mul_le_mul_of_nonneg_left (hN_pot t ht1.le hm.2) (Real.rpow_nonneg ht0.le _)
      · rw [Set.indicator_of_notMem hm, mul_zero]
        exact mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le
  have hbase_ge : ∀ᶠ N in atTop, c₀ ≤ ∫ t in Ioi (0 : ℝ), t ^ ρ * fN N t ∧
      IntegrableOn (fun t ↦ t ^ ρ * fN N t) (Ioi 0) volume := by
    filter_upwards [ha_top.eventually (eventually_ge_atTop δ⁻¹), hpot_tail,
      hpow_lim.eventually (le_mem_nhds (by linarith [Real.exp_pos (-1)] :
        Real.exp (-1) / 2 < Real.exp (-1)))] with N haδ hN_pot hpow_ge
    have haN : 0 < a N := ha_pos N
    have h1_le_δa : 1 ≤ δ * a N := (inv_le_iff_one_le_mul₀' hδ_pos).mp haδ
    have hf_int_01 : IntegrableOn (fun t ↦ t ^ ρ * fN N t) (Ioc 0 1) volume := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (j : ℝ) * α - 1))).mono'
        ((measurable_id.pow_const ρ).mul (hf_meas N)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hfN_nn N t ht.1))]
      simpa only [ρ, sub_add_cancel] using h_pow_Ioc N ρ ht.1
    have hf_int_1inf : IntegrableOn (fun t ↦ t ^ ρ * fN N t) (Ioi 1) volume := by
      have hdom : IntegrableOn (fun t : ℝ ↦ t ^ ((j : ℝ) * α - 1) *
          Real.exp (-c₁ * t ^ (α / 2))) (Ioi 1) volume :=
        (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < (j : ℝ) * α - 1)
          (half_pos hα0) hc₁_pos).mono_set (Ioi_subset_Ioi zero_le_one)
      refine hdom.mono' ((measurable_id.pow_const ρ).mul (hf_meas N)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht1 : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (hfN_nn N t ht0))]
      simpa only [ρ, sub_add_cancel] using h_pow_Ioi N ρ hN_pot ht1
    have hf_int_full : IntegrableOn (fun t ↦ t ^ ρ * fN N t) (Ioi 0) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hf_int_01.union hf_int_1inf
    have hlow_01 : c₀ ≤ ∫ t in Ioo (0 : ℝ) 1, t ^ ρ * fN N t := by
      have h_int_pow : ∫ t in Ioo (0 : ℝ) 1, t ^ ((j : ℝ) * α - 1) = 1 / ((j : ℝ) * α) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith : -1 < (j : ℝ) * α - 1)),
          show (j : ℝ) * α - 1 + 1 = (j : ℝ) * α by ring,
          Real.zero_rpow hjα_pos.ne', Real.one_rpow, sub_zero, one_div]
      have hmono := setIntegral_mono_on
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (j : ℝ) * α - 1))).mono_set
          Ioo_subset_Ioc_self |>.const_mul (Real.exp (-1) / 2))
        (hf_int_01.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        have hm : t ∈ Ioo (0 : ℝ) (δ * a N) := ⟨ht0, ht.2.trans_le h1_le_δa⟩
        dsimp only [fN]; rw [Set.indicator_of_mem hm]
        have hpow : t ^ ρ * t ^ (K' - 1) = t ^ ((j : ℝ) * α - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; dsimp only [ρ]; ring
        rw [← mul_assoc, hpow]
        have hψ_ge : (laplaceX μ X (a N)⁻¹) ^ (N - j) ≤ (laplaceX μ X (t / a N)) ^ (N - j) := by
          refine pow_le_pow_left₀ (hX.laplaceX_pos (inv_pos.mpr haN).le).le ?_ _
          refine hX.strictAntiOn_laplaceX.antitoneOn (div_pos ht0 haN).le
            (inv_pos.mpr haN).le ?_
          rw [div_le_iff₀ haN, inv_mul_cancel₀ haN.ne']; exact ht.2.le
        calc (Real.exp (-1) / 2) * t ^ ((j : ℝ) * α - 1)
            ≤ (laplaceX μ X (a N)⁻¹) ^ (N - j) * t ^ ((j : ℝ) * α - 1) :=
              mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg ht0.le _)
          _ ≤ (laplaceX μ X (t / a N)) ^ (N - j) * t ^ ((j : ℝ) * α - 1) :=
              mul_le_mul_of_nonneg_right hψ_ge (Real.rpow_nonneg ht0.le _)
          _ = t ^ ((j : ℝ) * α - 1) * (laplaceX μ X (t / a N)) ^ (N - j) := by ring
      rw [MeasureTheory.integral_const_mul, h_int_pow] at hmono
      have hc₀_eq : Real.exp (-1) / 2 * (1 / ((j : ℝ) * α)) = c₀ := by dsimp only [c₀]; ring
      rw [hc₀_eq] at hmono
      exact hmono
    have hsub_int : ∫ t in Ioo (0 : ℝ) 1, t ^ ρ * fN N t ≤
        ∫ t in Ioi (0 : ℝ), t ^ ρ * fN N t :=
      setIntegral_mono_set hf_int_full
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht0 : 0 < t) ↦
          mul_nonneg (Real.rpow_nonneg ht0.le _) (hfN_nn N t ht0))
        (Eventually.of_forall fun _ ht ↦ ht.1)
    exact ⟨hlow_01.trans hsub_int, hf_int_full⟩
  have hmom_low : ∀ᶠ N in atTop,
      IntegrableOn (fun t ↦ t ^ (ρ - η₁) * fN N t) (Ioc 0 1) volume ∧
      ∫ t in Ioc 0 1, t ^ (ρ - η₁) * fN N t ≤ C * ∫ t in Ioi 0, t ^ ρ * fN N t := by
    filter_upwards [hbase_ge] with N ⟨hc₀_le, _⟩
    have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ (ρ - η₁) * fN N t ≤ t ^ ((j : ℝ) * α - η₁ - 1) :=
      fun t ht ↦ by
        simpa only [ρ, show (j : ℝ) * α - K' - η₁ + K' - 1 = (j : ℝ) * α - η₁ - 1 by ring] using
          h_pow_Ioc N (ρ - η₁) ht.1
    have hint_loc : IntegrableOn (fun t ↦ t ^ (ρ - η₁) * fN N t) (Ioc 0 1) volume := by
      refine hlow_int.mono'
        ((measurable_id.pow_const (ρ - η₁)).mul (hf_meas N)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hfN_nn N t ht.1))]
      exact hpt t ht
    refine ⟨hint_loc, (setIntegral_mono_on hint_loc hlow_int measurableSet_Ioc hpt).trans ?_⟩
    have hClow_le : C_low ≤ C * c₀ := by
      dsimp only [C]; rw [div_mul_cancel₀ _ hc₀_pos.ne']; exact le_max_left _ _
    exact hClow_le.trans (mul_le_mul_of_nonneg_left hc₀_le hC_nn)
  have hmom_high : ∀ᶠ N in atTop,
      IntegrableOn (fun t ↦ t ^ (ρ + η₂) * fN N t) (Ioi 1) volume ∧
      ∫ t in Ioi 1, t ^ (ρ + η₂) * fN N t ≤ C * ∫ t in Ioi 0, t ^ ρ * fN N t := by
    filter_upwards [hbase_ge, hpot_tail] with N ⟨hc₀_le, _⟩ hN_pot
    have hpt : ∀ t ∈ Ioi (1 : ℝ),
        t ^ (ρ + η₂) * fN N t ≤ t ^ ((j : ℝ) * α + η₂ - 1) * Real.exp (-c₁ * t ^ (α / 2)) :=
      fun t (ht1 : 1 < t) ↦ by
        simpa only [ρ, show (j : ℝ) * α - K' + η₂ + K' - 1 = (j : ℝ) * α + η₂ - 1 by ring] using
          h_pow_Ioi N (ρ + η₂) hN_pot ht1
    have hint_loc : IntegrableOn (fun t ↦ t ^ (ρ + η₂) * fN N t) (Ioi 1) volume := by
      refine hhigh_int.mono'
        ((measurable_id.pow_const (ρ + η₂)).mul (hf_meas N)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht1 : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (hfN_nn N t ht0))]
      exact hpt t ht1
    refine ⟨hint_loc, (setIntegral_mono_on hint_loc hhigh_int measurableSet_Ioi hpt).trans ?_⟩
    have hChigh_le : C_high ≤ C * c₀ := by
      dsimp only [C]; rw [div_mul_cancel₀ _ hc₀_pos.ne']; exact le_max_right _ _
    exact hChigh_le.trans (mul_le_mul_of_nonneg_left hc₀_le hC_nn)
  let φ : ℝ → ℝ := fun u ↦ ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-u * X 0 ω) ∂μ
  have hφ_rv : IsRegularlyVaryingAtZero φ ρ :=
    isRegularlyVaryingAtZero_prod_integral_pow_mul_exp hX hα0 hα1 ht hk
  have hφ_meas : Measurable φ :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_integral_pow_mul_exp hX (k i)
  have hφ_bdd : ∀ x₁ ∈ Ioc (0 : ℝ) δ, BddAbove ((fun u ↦ |φ u|) '' Icc x₁ δ) :=
    fun x₁ hx₁ ↦ ⟨φ x₁, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ by
      have hu0 : 0 < u := hx₁.1.trans_le hu.1
      dsimp only [φ]
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
        (integral_pow_mul_exp_pos hX hu0 (k i)).le)]
      exact Finset.prod_le_prod₀ (fun i _ ↦ (integral_pow_mul_exp_pos hX hu0 (k i)).le) fun i _ ↦
        antitoneOn_integral_pow_mul_exp hX (k i) hx₁.1 hu0 hu.1⟩
  have hkar := (hφ_rv.isEquivalent_integral_mul_seq_of_cutoff hφ_meas hφ_bdd
    (tendsto_inv_atTop_nhdsGT_zero.comp ha_top)
    (Eventually.of_forall fun N t _ ↦ indicator_nonneg (fun s (hs : s ∈ Ioo 0 (δ * a N)) ↦
      mul_nonneg (Real.rpow_nonneg hs.1.le _)
        (pow_nonneg (hX.laplaceX_pos (div_pos hs.1 (ha_pos N)).le).le _)) t)
    (Eventually.of_forall fun N t _ hR ↦ by
      dsimp only [fN, Function.comp_apply] at hR ⊢
      have hgt : δ * a N < t := by rwa [inv_mul_eq_div, lt_div_iff₀ (ha_pos N)] at hR
      exact Set.indicator_of_notMem (fun (hm : t ∈ Ioo 0 (δ * a N)) ↦ hm.2.not_ge hgt.le) _)
    zero_lt_one hη₁ hη₂ hmom_low hmom_high).2
  have hcov_int : ∀ N : ℕ,
      (∫ u in Ioo (0 : ℝ) δ, u ^ (K' - 1) * (laplaceX μ X u) ^ (N - j) * φ u) =
      (a N) ^ (-K') * ∫ t in Ioi (0 : ℝ), φ ((a N)⁻¹ * t) * fN N t := fun N ↦ by
    have haN : 0 < a N := ha_pos N
    let G : ℝ → ℝ := (Ioo (0 : ℝ) δ).indicator
      (fun u ↦ u ^ (K' - 1) * (laplaceX μ X u) ^ (N - j) * φ u)
    have hLHS : (∫ u in Ioo (0 : ℝ) δ, u ^ (K' - 1) * (laplaceX μ X u) ^ (N - j) * φ u) =
        ∫ u in Ioi (0 : ℝ), G u := by
      have hinter : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) δ = Ioo (0 : ℝ) δ :=
        inter_eq_right.mpr fun _ hu ↦ hu.1
      rw [← hinter, ← setIntegral_indicator measurableSet_Ioo]
    have hcov_G := integral_comp_mul_left_Ioi' (g := G) 0 (inv_pos.mpr haN)
    rw [mul_zero, smul_eq_mul] at hcov_G
    rw [hLHS, ← hcov_G, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_
    dsimp only [G, fN]
    have hmem : (a N)⁻¹ * t ∈ Ioo (0 : ℝ) δ ↔ t ∈ Ioo (0 : ℝ) (δ * a N) := by
      simp only [mem_Ioo, inv_mul_eq_div, div_pos_iff_of_pos_right haN, div_lt_iff₀ haN]
    by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
    · rw [Set.indicator_of_mem (hmem.mpr hm), Set.indicator_of_mem hm,
        Real.mul_rpow (inv_pos.mpr haN).le ht0.le, Real.inv_rpow haN.le,
        Real.rpow_sub haN, Real.rpow_one, Real.rpow_neg haN.le, inv_div, inv_mul_eq_div]
      field_simp [haN.ne', (Real.rpow_pos_of_pos haN K').ne']
    · simp only [Set.indicator_of_notMem (mt hmem.mp hm), Set.indicator_of_notMem hm, mul_zero]
  have hcov_rhs : ∀ N : ℕ, (∫ t in Ioi (0 : ℝ), t ^ ρ * fN N t) =
      ∫ t in Ioo (0 : ℝ) (δ * a N), t ^ ((j : ℝ) * α - 1) * (laplaceX μ X (t / a N)) ^ (N - j) :=
    fun N ↦ by
      have hinter : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) (δ * a N) = Ioo (0 : ℝ) (δ * a N) :=
        inter_eq_right.mpr fun _ hm ↦ hm.1
      rw [← hinter, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_
      dsimp only [fN]
      by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, ← mul_assoc, ← Real.rpow_add ht0]
        congr 2; dsimp only [ρ]; ring
      · simp only [Set.indicator_of_notMem hm, mul_zero]
  have hdesc_eq : (fun N : ℕ ↦ (Nat.descFactorial N j : ℝ)) ~[atTop] (fun N : ℕ ↦ (N : ℝ) ^ j) := by
    have h_prod : ∀ N : ℕ, j ≤ N → (Nat.descFactorial N j : ℝ) =
        ∏ i : Fin j, ((N : ℝ) - (i : ℝ)) := fun N hjN ↦ by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_sub (lt_of_lt_of_le i.2 hjN).le]
    have h1 : (fun N : ℕ ↦ ∏ i : Fin j, ((N : ℝ) - (i : ℝ))) ~[atTop]
        (fun N : ℕ ↦ ∏ _i : Fin j, (N : ℝ)) :=
      Asymptotics.IsEquivalent.finsetProd fun i _ ↦
        (Asymptotics.IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ)) (l := atTop)).add_isLittleO
          ((isLittleO_const_id_atTop (-(i : ℝ))).comp_tendsto tendsto_natCast_atTop_atTop)
    refine (EventuallyEq.isEquivalent ((eventually_ge_atTop j).mono h_prod)).trans
      (h1.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ by simp)))
  have hpref : (fun N : ℕ ↦ (Nat.descFactorial N j : ℝ) / Real.Gamma K' * (a N) ^ (-K')) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ j / (Real.Gamma K' * (a N) ^ K)) := by
    refine ((hdesc_eq.div (IsEquivalent.refl (u := fun _ ↦ Real.Gamma K'))).mul
      (IsEquivalent.refl (u := fun N ↦ (a N) ^ (-K')))).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ ?_))
    dsimp only [Pi.mul_apply, Pi.div_apply]
    rw [Real.rpow_neg (ha_pos N).le, hKK', Real.rpow_natCast]; ring
  refine (hX.isEquivalent_modelPhi_Ioo hj hk hδ_pos).trans
    (((hpref.mul hkar).congr_left (Eventually.of_forall fun N ↦ ?_)).congr_right
      (Eventually.of_forall fun N ↦ ?_))
  · simp only [Pi.mul_apply, Function.comp_apply, φ]
    rw [hcov_int N]; ring
  · simp only [Pi.mul_apply, Function.comp_apply]
    rw [hcov_rhs N]
    dsimp only [φ, K', K]
    ring

private lemma tendsto_integral_Ioo_PD_of_eq [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    {a : ℕ → ℝ} (ha_pos : ∀ N, 0 < a N) (ha_top : Tendsto a atTop atTop)
    (ha_asy : (fun N : ℕ ↦ Real.Gamma (1 - α) * ℓ (a N)) ~[atTop]
      (fun N ↦ (a N) ^ α / (N : ℝ)))
    {δ : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (h_red : (fun N : ℕ ↦ modelPhi μ X N j (fun _ ↦ 1)) ~[atTop]
      (fun N : ℕ ↦
        ((N : ℝ) ^ j * (∏ _i : Fin j, ∫ ω, (X 0 ω) ^ 1 * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) /
          (Real.Gamma (∑ _i : Fin j, (1 : ℝ)) * (a N) ^ (∑ _i : Fin j, (1 : ℕ)))) *
        ∫ t in Ioo (0 : ℝ) (δ * a N), t ^ ((j : ℝ) * α - 1) * (laplaceX μ X (t / a N)) ^ (N - j)))
    (hlim_ones : Tendsto (fun N : ℕ ↦ modelPhi μ X N j (fun _ ↦ 1)) atTop (𝓝 (α ^ (j - 1)))) :
    (fun N : ℕ ↦ ∫ t in Ioo (0 : ℝ) (δ * a N),
      t ^ ((j : ℝ) * α - 1) * (laplaceX μ X (t / a N)) ^ (N - j)) ~[atTop]
      (fun _ ↦ Real.Gamma (j : ℝ) / α) := by
  have hinv_gt : Tendsto (fun N : ℕ ↦ (a N)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp ha_top
  have hφ1 : (fun N : ℕ ↦ ∫ ω, (X 0 ω) ^ 1 * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) ~[atTop]
      (fun N ↦ α * Real.Gamma (1 - α) * (a N) ^ (1 - α) * ℓ (a N)) := by
    have h := (isEquivalent_integral_pow_mul_exp_X hX hα0 hα1 ht (k := 1) le_rfl).comp_tendsto
      hinv_gt
    refine h.congr_right (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Nat.cast_one, inv_inv, Real.inv_rpow (ha_pos N).le, ← Real.rpow_neg (ha_pos N).le,
      neg_sub]
  have hprod1 : (fun N : ℕ ↦
      (N : ℝ) ^ j * (∏ _i : Fin j, ∫ ω, (X 0 ω) ^ 1 * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) /
        (Real.Gamma (∑ _i : Fin j, (1 : ℝ)) * (a N) ^ (∑ _i : Fin j, (1 : ℕ)))) ~[atTop]
      (fun _ : ℕ ↦ α ^ j / Real.Gamma (j : ℝ)) := by
    have hprod_N : (fun N : ℕ ↦
        (N : ℝ) * (∫ ω, (X 0 ω) ^ 1 * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) / a N) ~[atTop]
        (fun _ : ℕ ↦ α) := by
      have h_num := ((IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ)) (l := atTop)).mul hφ1).trans
        (((IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ) * α * (a N) ^ (1 - α))
          (l := atTop)).mul ha_asy).congr_left (Eventually.of_forall fun N ↦ by
            dsimp only [Pi.mul_apply]; ring))
      refine (h_num.div (IsEquivalent.refl (u := a))).congr_right
        ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have haN : a N ≠ 0 := (ha_pos N).ne'
      have hapow : (a N) ^ (1 - α) * (a N) ^ α = a N := by
        rw [← Real.rpow_add (ha_pos N), sub_add_cancel, Real.rpow_one]
      dsimp only [Pi.div_apply, Pi.mul_apply]
      calc ((N : ℝ) * α * (a N) ^ (1 - α) * ((a N) ^ α / (N : ℝ))) / a N
          = α * ((N : ℝ) / (N : ℝ)) * (((a N) ^ (1 - α) * (a N) ^ α) / a N) := by ring
        _ = α := by rw [div_self hN0, hapow, div_self haN, mul_one, mul_one]
    have hdiv := (hprod_N.pow j).div (IsEquivalent.refl (u := fun _ : ℕ ↦ Real.Gamma (j : ℝ)))
    refine (hdiv.congr_left (Eventually.of_forall fun N ↦ ?_)).congr_right
      (Eventually.of_forall fun _ ↦ rfl)
    have hsum1 : ∑ _i : Fin j, (1 : ℝ) = (j : ℝ) := by simp
    have hsum1N : ∑ _i : Fin j, (1 : ℕ) = j := by simp
    dsimp only [Pi.div_apply, Pi.pow_apply]
    rw [hsum1, hsum1N]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, mul_pow]
    ring
  have hΓj_ne : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by exact_mod_cast hj)).ne'
  have hI_eq := (h_red.symm.trans
    ((isEquivalent_const_iff_tendsto (pow_ne_zero (j - 1) hα0.ne')).mpr hlim_ones)).div hprod1
  refine (hI_eq.congr_right (Eventually.of_forall fun _ ↦ ?_)).congr_left
    ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
  · have hpow_α : α ^ j = α * α ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ']
    dsimp only [Pi.div_apply, Function.const_apply]
    rw [hpow_α]
    field_simp [hα0.ne', hΓj_ne, pow_ne_zero (j - 1) hα0.ne']
  · have hpref_ne : (N : ℝ) ^ j *
        (∏ _i : Fin j, ∫ ω, (X 0 ω) ^ 1 * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) /
        (Real.Gamma (∑ _i : Fin j, (1 : ℝ)) * (a N) ^ (∑ _i : Fin j, (1 : ℕ))) ≠ 0 := by
      have hsum1 : ∑ _i : Fin j, (1 : ℝ) = (j : ℝ) := by simp
      refine div_ne_zero (mul_ne_zero (pow_ne_zero j (Nat.cast_ne_zero.mpr hN.ne')) ?_)
        (mul_ne_zero (by rw [hsum1]; exact hΓj_ne) (pow_ne_zero _ (ha_pos N).ne'))
      exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        (integral_pow_mul_exp_pos hX (inv_pos.mpr (ha_pos N)) 1).ne'
    dsimp only [Pi.div_apply]
    exact mul_div_cancel_left₀ _ hpref_ne

private lemma tendsto_modelPhi_step_PD [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    {a : ℕ → ℝ} (ha_pos : ∀ N, 0 < a N) (ha_top : Tendsto a atTop atTop)
    (ha_asy : (fun N : ℕ ↦ Real.Gamma (1 - α) * ℓ (a N)) ~[atTop]
      (fun N ↦ (a N) ^ α / (N : ℝ)))
    {δ : ℝ} {j : ℕ} (hj : 1 ≤ j) {k : Fin j → ℕ} (hk : ∀ i, 1 ≤ k i)
    (h_red : (fun N : ℕ ↦ modelPhi μ X N j k) ~[atTop]
      (fun N : ℕ ↦
        ((N : ℝ) ^ j * (∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) /
          (Real.Gamma (∑ i : Fin j, (k i : ℝ)) * (a N) ^ (∑ i : Fin j, k i))) *
        ∫ t in Ioo (0 : ℝ) (δ * a N),
          t ^ ((j : ℝ) * α - 1) * (laplaceX μ X (t / a N)) ^ (N - j)))
    (hI : (fun N : ℕ ↦ ∫ t in Ioo (0 : ℝ) (δ * a N),
        t ^ ((j : ℝ) * α - 1) * (laplaceX μ X (t / a N)) ^ (N - j)) ~[atTop]
      (fun _ ↦ Real.Gamma (j : ℝ) / α)) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N j k) atTop (𝓝 (poissonDirichletZeroPhi α j k)) := by
  have hinv_gt : Tendsto (fun N : ℕ ↦ (a N)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp ha_top
  have hφi : ∀ i : Fin j,
      (fun N : ℕ ↦ ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) ~[atTop]
        (fun N ↦ α * Real.Gamma ((k i : ℝ) - α) * (a N) ^ ((k i : ℝ) - α) * ℓ (a N)) :=
    fun i ↦ ((isEquivalent_integral_pow_mul_exp_X hX hα0 hα1 ht (hk i)).comp_tendsto
      hinv_gt).congr_right (Eventually.of_forall fun N ↦ by
        dsimp only [Function.comp_apply]
        rw [inv_inv, Real.inv_rpow (ha_pos N).le, ← Real.rpow_neg (ha_pos N).le, neg_sub])
  have hprod_φ : (fun N : ℕ ↦ ∏ i : Fin j,
      ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) ~[atTop]
      (fun N ↦ (α ^ j * ∏ i : Fin j, Real.Gamma ((k i : ℝ) - α)) *
        (a N) ^ ((∑ i : Fin j, (k i : ℝ)) - (j : ℝ) * α) * (ℓ (a N)) ^ j) := by
    refine (Asymptotics.IsEquivalent.finsetProd (s := (Finset.univ : Finset (Fin j)))
      fun i _ ↦ hφi i).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ ?_))
    have hpow_a : (∏ i : Fin j, (a N) ^ ((k i : ℝ) - α)) =
        (a N) ^ (∑ i : Fin j, ((k i : ℝ) - α)) := by
      have hgen : ∀ s : Finset (Fin j),
          (∏ i ∈ s, (a N) ^ ((k i : ℝ) - α)) = (a N) ^ (∑ i ∈ s, ((k i : ℝ) - α)) := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons x s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add (ha_pos N)]
      exact hgen Finset.univ
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow_a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hG1α : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  have hK_pos : 0 < ∑ i : Fin j, (k i : ℝ) := lt_of_lt_of_le
    (zero_lt_one.trans_le (Nat.one_le_cast.mpr (hk ⟨0, hj⟩)))
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (⟨0, hj⟩ : Fin j)))
  have hGK : Real.Gamma (∑ i : Fin j, (k i : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hK_pos).ne'
  have hpref : (fun N : ℕ ↦
      (N : ℝ) ^ j * (∏ i : Fin j,
        ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-(a N)⁻¹ * X 0 ω) ∂μ) /
        (Real.Gamma (∑ i : Fin j, (k i : ℝ)) * (a N) ^ (∑ i : Fin j, k i))) ~[atTop]
      (fun _ : ℕ ↦ α ^ j *
        (∏ i : Fin j, Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α)) /
        Real.Gamma (∑ i : Fin j, (k i : ℝ))) := by
    have hnum := ((IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ) ^ j)
      (l := atTop)).mul hprod_φ).trans
      (((IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ) ^ j *
        (α ^ j * (∏ i : Fin j, Real.Gamma ((k i : ℝ) - α)) / Real.Gamma (1 - α) ^ j) *
        (a N) ^ ((∑ i : Fin j, (k i : ℝ)) - (j : ℝ) * α))
        (l := atTop)).mul (ha_asy.pow j)).congr_left (Eventually.of_forall fun N ↦ by
          dsimp only [Pi.mul_apply, Pi.pow_apply]; rw [mul_pow]
          have hGpow : Real.Gamma (1 - α) ^ j ≠ 0 := pow_ne_zero _ hG1α
          field_simp [hGpow]))
    refine (hnum.div (IsEquivalent.refl (u := fun N : ℕ ↦
      Real.Gamma (∑ i : Fin j, (k i : ℝ)) * (a N) ^ (∑ i : Fin j, k i)))).congr_right
      ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have haN : 0 < a N := ha_pos N
    have hsum_cast : (∑ i : Fin j, (k i : ℝ)) = ((∑ i : Fin j, k i : ℕ) : ℝ) := by push_cast; rfl
    have hapow : (a N) ^ ((∑ i : Fin j, (k i : ℝ)) - (j : ℝ) * α) *
        ((a N) ^ α) ^ j = (a N) ^ (∑ i : Fin j, k i) := by
      rw [← Real.rpow_natCast ((a N) ^ α) j, ← Real.rpow_mul haN.le, ← Real.rpow_add haN,
        ← Real.rpow_natCast (a N) (∑ i : Fin j, k i), hsum_cast]
      congr 1; ring_nf
    dsimp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ((N : ℝ) ^ j *
          (α ^ j * (∏ i : Fin j, Real.Gamma ((k i : ℝ) - α)) / Real.Gamma (1 - α) ^ j) *
          (a N) ^ ((∑ i : Fin j, (k i : ℝ)) - (j : ℝ) * α) *
          (((a N) ^ α) ^ j / (N : ℝ) ^ j)) /
          (Real.Gamma (∑ i : Fin j, (k i : ℝ)) * (a N) ^ (∑ i : Fin j, k i))
        = (α ^ j * ((∏ i : Fin j, Real.Gamma ((k i : ℝ) - α)) / Real.Gamma (1 - α) ^ j) /
            Real.Gamma (∑ i : Fin j, (k i : ℝ))) *
          (((N : ℝ) ^ j / (N : ℝ) ^ j) *
            ((a N) ^ ((∑ i : Fin j, (k i : ℝ)) - (j : ℝ) * α) * ((a N) ^ α) ^ j /
              (a N) ^ (∑ i : Fin j, k i))) := by ring
      _ = α ^ j * ((∏ i : Fin j, Real.Gamma ((k i : ℝ) - α)) / Real.Gamma (1 - α) ^ j) /
            Real.Gamma (∑ i : Fin j, (k i : ℝ)) := by
          rw [div_self (pow_ne_zero j hN0), hapow, div_self (pow_ne_zero _ haN.ne'),
            mul_one, mul_one]
  have hPD_val : poissonDirichletZeroPhi α j k =
      α ^ (j - 1) * (Real.Gamma (j : ℝ) / Real.Gamma (∑ i : Fin j, (k i : ℝ))) *
        ∏ i : Fin j, Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α) := by
    rw [poissonDirichletZeroPhi_def]; simp [show j ≠ 0 by omega, hk]
  have hPD_eq : (fun N : ℕ ↦ modelPhi μ X N j k) ~[atTop]
      (fun _ : ℕ ↦ poissonDirichletZeroPhi α j k) := by
    refine h_red.trans
      ((hpref.mul hI).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ ?_)))
    rw [hPD_val]
    have hjpow : α ^ j = α * α ^ (j - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ']
    dsimp only [Pi.mul_apply]; rw [hjpow]; field_simp [hα0.ne', hGK]
  have hPD_ne : poissonDirichletZeroPhi α j k ≠ 0 := by
    rw [hPD_val]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα0.ne') (div_ne_zero
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hj)).ne' hGK)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (Real.Gamma_pos_of_pos (by
      have : (1 : ℝ) ≤ (k i : ℝ) := Nat.one_le_cast.mpr (hk i)
      linarith)).ne' hG1α
  exact (isEquivalent_const_iff_tendsto hPD_ne).mp hPD_eq

private lemma tendsto_modelPhi_of_induction_PD [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ)
    {a : ℕ → ℝ} (ha_pos : ∀ N, 0 < a N) (ha_top : Tendsto a atTop atTop)
    (ha_asy : (fun N : ℕ ↦ Real.Gamma (1 - α) * ℓ (a N)) ~[atTop]
      (fun N ↦ (a N) ^ α / (N : ℝ))) :
    ∀ j : ℕ, 1 ≤ j → ∀ k : Fin j → ℕ, (∀ i, 1 ≤ k i) →
      Tendsto (fun N : ℕ ↦ modelPhi μ X N j k) atTop
        (𝓝 (poissonDirichletZeroPhi α j k)) := by
  intro j
  induction j with
  | zero => intro hj; exact False.elim (by omega)
  | succ m ih =>
    rcases m with _ | m
    · intro _ k hk
      obtain ⟨δ, _, hred⟩ := karamata_reduction_Ioo_PD hX hα0 hα1 ht ha_pos ha_top ha_asy
        (j := 1) le_rfl
      have hones_lim : Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 (fun _ ↦ 1)) atTop
          (𝓝 (α ^ (1 - 1))) := by
        rw [Nat.sub_self, pow_zero]
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
        have hunit := (isCoalescentProbFamily_modelPhi hX hN).unit
        rw [show (fun _ : Fin 1 ↦ 1) = ![1] from funext fun i ↦ by fin_cases i; rfl]
        exact hunit.symm
      have hI := tendsto_integral_Ioo_PD_of_eq hX hα0 hα1 ht ha_pos ha_top ha_asy (j := 1)
        (δ := δ) le_rfl (by simpa only [Nat.cast_one] using hred (fun _ ↦ le_rfl)) hones_lim
      exact tendsto_modelPhi_step_PD hX hα0 hα1 ht ha_pos ha_top ha_asy le_rfl hk (hred hk) hI
    · intro _ k hk
      let j := m + 1
      have hj1 : 1 ≤ j := by omega
      obtain ⟨δ, _, hred⟩ := karamata_reduction_Ioo_PD hX hα0 hα1 ht ha_pos ha_top ha_asy
        (j := j + 1) (by omega)
      have hcons_lim : Tendsto (fun N : ℕ ↦ modelPhi μ X N (j + 1) (fun _ ↦ 1)) atTop
          (𝓝 (α ^ j)) := by
        have hih_ones := ih hj1 (fun _ : Fin j ↦ 1) (fun _ ↦ le_rfl)
        let k2 : Fin j → ℕ := Function.update (fun _ : Fin j ↦ 1) ⟨0, hj1⟩ 2
        have hk2 : ∀ i, 1 ≤ k2 i := fun i ↦ by
          dsimp only [k2]
          by_cases hi : i = ⟨0, hj1⟩
          · subst hi; rw [Function.update_self]; norm_num
          · rw [Function.update_of_ne hi]
        have hih_k2 := ih hj1 k2 hk2
        have hpd_ones : poissonDirichletZeroPhi α j (fun _ : Fin j ↦ 1) = α ^ (j - 1) := by
          rw [poissonDirichletZeroPhi_def]
          simp [show j ≠ 0 by omega,
            div_self (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne',
            div_self (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hj1)).ne']
        have hpd_k2 : poissonDirichletZeroPhi α j k2 = α ^ (j - 1) * (1 - α) / (j : ℝ) := by
          have h1α : 0 < 1 - α := sub_pos.mpr hα1
          have hG1α : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
          have hsum_k2 : ∑ i : Fin j, (k2 i : ℝ) = (j : ℝ) + 1 := by
            have he := Finset.add_sum_erase (Finset.univ : Finset (Fin j))
              (fun i ↦ (k2 i : ℝ)) (Finset.mem_univ ⟨0, hj1⟩)
            have hk20 : (k2 ⟨0, hj1⟩ : ℝ) = 2 := by simp [k2]
            have herase : ∑ x ∈ Finset.univ.erase ⟨0, hj1⟩, (k2 x : ℝ) = (j : ℝ) - 1 := by
              have hterm1 : ∀ x ∈ Finset.univ.erase ⟨0, hj1⟩, (k2 x : ℝ) = 1 := fun x hx ↦ by
                dsimp only [k2]
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hx), Nat.cast_one]
              rw [Finset.sum_congr rfl hterm1, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one, Nat.cast_sub hj1, Nat.cast_one]
            linarith
          have hprod_k2 : (∏ i : Fin j, Real.Gamma ((k2 i : ℝ) - α) / Real.Gamma (1 - α)) =
              1 - α := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hj1⟩)]
            have hk20 : Real.Gamma ((k2 ⟨0, hj1⟩ : ℝ) - α) / Real.Gamma (1 - α) = 1 - α := by
              simp only [k2, Function.update_self, Nat.cast_ofNat]
              rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne',
                mul_div_cancel_right₀ _ hG1α]
            have herase : ∏ x ∈ Finset.univ.erase ⟨0, hj1⟩,
                Real.Gamma ((k2 x : ℝ) - α) / Real.Gamma (1 - α) = 1 :=
              Finset.prod_eq_one fun x hx ↦ by
                have hne : x ≠ ⟨0, hj1⟩ := Finset.ne_of_mem_erase hx
                dsimp only [k2]; rw [Function.update_of_ne hne, Nat.cast_one, div_self hG1α]
            rw [hk20, herase, mul_one]
          rw [poissonDirichletZeroPhi_def]
          simp only [show j ≠ 0 by omega, hk2, forall_const, ↓reduceIte, hsum_k2, hprod_k2]
          have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
          rw [Real.Gamma_add_one hj_pos.ne']
          field_simp [hj_pos.ne', (Real.Gamma_pos_of_pos hj_pos).ne']
        rw [hpd_ones] at hih_ones
        rw [hpd_k2] at hih_k2
        have hsub := hih_ones.sub (hih_k2.const_mul (j : ℝ))
        have hlim_val : α ^ (j - 1) - (j : ℝ) * (α ^ (j - 1) * (1 - α) / (j : ℝ)) = α ^ j := by
          have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hjpow : α ^ j = α * α ^ (j - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
          rw [hjpow]; field_simp [hj0]; ring
        rw [hlim_val] at hsub
        refine hsub.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
        have hΦ := isCoalescentProbFamily_modelPhi hX hN
        have hcons := hΦ.consistent j (fun _ : Fin j ↦ 1) (fun _ ↦ le_rfl)
        have hsnoc_eq : Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin j ↦ 1) 1 =
            fun _ : Fin (j + 1) ↦ 1 := by
          ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
        have hperm_sum : ∑ i : Fin j, modelPhi μ X N j
            (Function.update (fun _ : Fin j ↦ 1) i ((fun _ : Fin j ↦ 1) i + 1)) =
            (j : ℝ) * modelPhi μ X N j k2 := by
          have hterm : ∀ i : Fin j, modelPhi μ X N j
              (Function.update (fun _ : Fin j ↦ 1) i (1 + 1)) =
              modelPhi μ X N j k2 := fun i ↦ by
            let σ : Equiv.Perm (Fin j) := Equiv.swap ⟨0, hj1⟩ i
            rw [← hΦ.perm j σ (Function.update (fun _ : Fin j ↦ 1) i (1 + 1))]
            congr 1; ext x
            dsimp only [Function.comp_apply, k2, σ]
            by_cases hx : x = ⟨0, hj1⟩
            · subst hx; simp
            · have hx_ne : Equiv.swap ⟨0, hj1⟩ i x ≠ i := fun h ↦ hx
                ((Equiv.swap ⟨0, hj1⟩ i).injective
                  (h.trans (Equiv.swap_apply_left (⟨0, hj1⟩ : Fin j) i).symm))
              rw [Function.update_of_ne hx_ne, Function.update_of_ne hx]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hcons, hsnoc_eq, hperm_sum]; ring
      have hI := tendsto_integral_Ioo_PD_of_eq hX hα0 hα1 ht ha_pos ha_top ha_asy (j := j + 1)
        (δ := δ) (by omega) (by simpa only [Nat.cast_one] using hred (fun _ ↦ le_rfl))
        (by simpa only [Nat.add_sub_cancel] using hcons_lim)
      exact tendsto_modelPhi_step_PD hX hα0 hα1 ht ha_pos ha_top ha_asy (by omega) hk
        (hred hk) hI

/-- **Theorem 1(v) (collision probability limits)**: when
`HasRegularTail μ X α ℓ` holds with $0 < \alpha < 1$,
$\Phi_j^{(N)}(k_1, \dots, k_j) \to \Phi_j^{\mathrm{PD}(\alpha, 0)}(k_1, \dots, k_j)$ as
$N \to \infty$ for all $j \ge 1$ and $k_1, \dots, k_j \ge 1$. -/
theorem IsIIDPosSeq.tendsto_modelPhi_of_hasRegularTail_Ioo_zero_one [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) {j : ℕ} (hj : 1 ≤ j) {k : Fin j → ℕ}
    (hk : ∀ i, 1 ≤ k i) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N j k) atTop (𝓝 (poissonDirichletZeroPhi α j k)) := by
  obtain ⟨a, ha_pos, ha_top, ha_asy⟩ :=
    hX.exists_seq_gamma_mul_isEquivalent_div_of_hasRegularTail hα0 hα1 ht
  exact tendsto_modelPhi_of_induction_PD hX hα0 hα1 ht ha_pos ha_top ha_asy j hj k hk

/-- **Theorem 1(v) (pair coalescence limit)**: when `HasRegularTail μ X α ℓ` holds with
$0 < \alpha < 1$, $c_N \to 1 - \alpha$ as $N \to \infty$. -/
theorem IsIIDPosSeq.tendsto_modelCoalescenceProb_of_hasRegularTail_Ioo_zero_one
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) :
    Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 (1 - α)) := by
  have h1 := hX.tendsto_modelPhi_of_hasRegularTail_Ioo_zero_one hα0 hα1 ht (j := 1) le_rfl
    (k := ![2]) (fun i ↦ by fin_cases i; norm_num)
  rw [poissonDirichletZeroPhi_pair hα1] at h1
  exact h1.congr fun N ↦ (modelCoalescenceProb_eq_modelPhi μ X N).symm

/-- **Theorem 1(v) (`\label{main}`(v))**: when `HasRegularTail μ X α ℓ` holds with
$0 < \alpha < 1$, the generalized Wright–Fisher model lies in the discrete-time domain of attraction
of the Poisson–Dirichlet $\mathrm{PD}(\alpha, 0)$-coalescent. -/
theorem IsIIDPosSeq.inDiscreteDomainOfAttraction_poissonDirichletZero_of_hasRegularTail
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) :
    InDiscreteDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
      (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1) := by
  refine inDiscreteDomainOfAttraction_modelPhi_of_trunc hX
    (isCoalescentProbFamily_poissonDirichletZeroPhi hα0 hα1) (fun _ _ ↦ rfl)
    (fun j k hjk ↦ ?_) (fun j k hjk ↦ ?_)
  · rcases eq_or_ne j 0 with rfl | hj0
    · refine tendsto_const_nhds.congr fun N ↦ ?_
      have h0 : poissonDirichletZeroPhi α 0 k = 1 := by simp [poissonDirichletZeroPhi_def]
      rw [h0, modelPhi_zero hX (Nat.le_add_left 1 N) k]
    · have hk : ∀ i, 1 ≤ k i := hjk.resolve_left hj0
      exact (hX.tendsto_modelPhi_of_hasRegularTail_Ioo_zero_one hα0 hα1 ht
        (Nat.pos_of_ne_zero hj0) hk).comp (tendsto_add_atTop_nat 1)
  · push Not at hjk
    rw [poissonDirichletZeroPhi_def]
    simp only [hjk.1, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h ↦
      absurd h (not_forall.mpr (hjk.2.imp fun i hi ↦ not_le.mpr hi))

end PoissonDirichletZeroRegime

/-! ### 3. Theorem 1(vi): Boundary Case $\alpha = 0$ (Discrete-Time Star-Shaped Coalescent) -/

section StarShapedRegime

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma integrable_simplicialWeight_rpow [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ (simplicialWeight X N ⟨0, hN⟩ ω) ^ p) μ := by
  have hW := isExchangeableSimplexWeights_simplicialWeight hX hN
  refine Integrable.of_bound
    (((hW.measurable ⟨0, hN⟩).pow_const p).aestronglyMeasurable) 1 ?_
  filter_upwards [hW.bounds_ae] with ω hω
  have hb := hω.1 ⟨0, hN⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hb.1 p)]
  exact Real.rpow_le_one hb.1 hb.2 hp.le

/-- **Theorem 1(vi) weight-moment limit**: when `HasRegularTail μ X 0 ℓ`, for every $p > 0$,
$N \mathbb{E}[W_1^p] \to 1$ as $N \to \infty$. -/
theorem IsIIDPosSeq.tendsto_mul_integral_pow_simplicialWeight_of_hasRegularTail_zero
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 0 ℓ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) *
      if h : 1 ≤ N then ∫ ω, (simplicialWeight X N ⟨0, h⟩ ω) ^ p ∂μ else 0)
      atTop (𝓝 1) := by
  have htop : ennrealMean μ X = ⊤ := ennrealMean_eq_top_of_hasRegularTail_lt_one hX ht zero_lt_one
  obtain ⟨N₀, q, hq0, hq1, hdec⟩ :=
    hX.exists_prob_sum_Ico_one_le_pow zero_lt_one (htop ▸ ENNReal.ofReal_lt_top)
  let S' : ℕ → Ω → ℝ := fun N ω ↦ ∑ i ∈ Finset.Ico 1 N, X i ω
  let I_tail : ℝ → ℕ → ℝ := fun r N ↦
    ∫ x in Ioi (N : ℝ), (∫ ω, (X 0 ω / (X 0 ω + x)) ^ r ∂μ) ∂(μ.map (S' N))
  let I_ell : ℕ → ℝ := fun N ↦ ∫ x in Ioi (N : ℝ), ℓ x ∂(μ.map (S' N))
  have h_decomp : ∀ {r : ℝ}, 0 < r → ∀ {N : ℕ}, (hN : 1 ≤ N) →
      (∫ ω, (simplicialWeight X N ⟨0, hN⟩ ω) ^ r ∂μ) =
        (∫ ω in {ω | S' N ω ≤ (N : ℝ)},
          (simplicialWeight X N ⟨0, hN⟩ ω) ^ r ∂μ) + I_tail r N := fun {r} hr {N} hN ↦ by
    let A : Set Ω := {ω | S' N ω ≤ (N : ℝ)}
    have hS'_meas : Measurable (S' N) := Finset.measurable_sum _ fun i _ ↦ hX.measurable i
    rw [← integral_add_compl (hS'_meas measurableSet_Iic)
      (integrable_simplicialWeight_rpow hX hN hr)]
    congr 1
    have hind : IndepFun (X 0) (S' N) μ := by
      have hS'_id : S' N = fun ω ↦ ∑ i ∈ Finset.Ico 1 (1 + (N - 1)), X i ω := by
        rw [Nat.add_sub_cancel' hN]
      rw [hS'_id]; exact hX.indepFun_zero_sum_Ico (N - 1)
    have hmap_prod : μ.map (fun ω ↦ (X 0 ω, S' N ω)) = (lawX μ X).prod (μ.map (S' N)) := by
      rw [lawX_def]
      exact (indepFun_iff_map_prod_eq_prod_map_map
        (hX.measurable 0).aemeasurable hS'_meas.aemeasurable).mp hind
    have hprob_law : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
    have hprob_S' : IsProbabilityMeasure (μ.map (S' N)) :=
      ⟨by rw [Measure.map_apply hS'_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let F : ℝ × ℝ → ℝ := fun q ↦ (q.1 / (q.1 + q.2)) ^ r
    have hF_meas : Measurable F :=
      (measurable_fst.div (measurable_fst.add measurable_snd)).pow_const r
    have hX_ae : ∀ᵐ x ∂(lawX μ X), 0 ≤ x := by
      rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp]; exact hX.lawX_Iio_zero
    have hS'_nn : ∀ᵐ ω ∂μ, 0 ≤ S' N ω :=
      ((eventually_all_finset (Finset.Ico 1 N)).mpr fun i _ ↦ hX.nonneg_ae_all i).mono
        fun ω hω ↦ Finset.sum_nonneg hω
    have hS'_map_ae : ∀ᵐ y ∂(μ.map (S' N)), 0 ≤ y := by
      rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = (Ici (0 : ℝ))ᶜ from rfl,
        Measure.map_apply hS'_meas measurableSet_Ici.compl]
      exact ae_iff.mp hS'_nn
    have hF_int : Integrable F ((lawX μ X).prod ((μ.map (S' N)).restrict (Ioi (N : ℝ)))) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
      have hprod_ae :
          ∀ᵐ q : ℝ × ℝ ∂((lawX μ X).prod ((μ.map (S' N)).restrict (Ioi (N : ℝ)))),
            0 ≤ q.1 ∧ 0 ≤ q.2 :=
        (Measure.ae_prod_iff_ae_ae
          ((measurableSet_le measurable_const measurable_fst).inter
            (measurableSet_le measurable_const measurable_snd))).mpr
          (hX_ae.mono fun _ hx ↦
            (ae_restrict_of_ae hS'_map_ae).mono fun _ hy ↦ ⟨hx, hy⟩)
      filter_upwards [hprod_ae] with ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only [F]
      have hle : x / (x + y) ≤ 1 := (eq_or_lt_of_le (add_nonneg hx hy)).elim
        (fun h0 ↦ by rw [← h0, div_zero]; exact zero_le_one)
        (fun hpos ↦ (div_le_one hpos).mpr (le_add_of_nonneg_right hy))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hx (add_nonneg hx hy)) r)]
      exact Real.rpow_le_one (div_nonneg hx (add_nonneg hx hy)) hle hr.le
    have hLHS_map : ∫ ω in {ω | S' N ω ≤ (N : ℝ)}ᶜ, (simplicialWeight X N ⟨0, hN⟩ ω) ^ r ∂μ =
        ∫ q in univ ×ˢ Ioi (N : ℝ), F q ∂((lawX μ X).prod (μ.map (S' N))) := by
      have hpre : ((fun ω ↦ (X 0 ω, S' N ω)) ⁻¹' (univ ×ˢ Ioi (N : ℝ))) =
          {ω | S' N ω ≤ (N : ℝ)}ᶜ := by
        ext ω; simp
      have hcongr_ω : ∀ ω, (simplicialWeight X N ⟨0, hN⟩ ω) ^ r = F (X 0 ω, S' N ω) :=
        fun ω ↦ by
          dsimp only [F]
          rw [simplicialWeight_apply, partialSum_apply,
            ← Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) hN, Finset.sum_range_one]
      simp_rw [hcongr_ω]
      rw [← hpre, ← setIntegral_map (MeasurableSet.univ.prod measurableSet_Ioi)
        hF_meas.aestronglyMeasurable ((hX.measurable 0).prodMk hS'_meas).aemeasurable, hmap_prod]
    rw [show ({ω | S' N ω ≤ (N : ℝ)}ᶜ : Set Ω) = (S' N ⁻¹' Iic (N : ℝ))ᶜ from rfl] at hLHS_map
    rw [hLHS_map]
    dsimp only [I_tail]
    rw [← Measure.prod_restrict univ (Ioi (N : ℝ)), Measure.restrict_univ,
      integral_prod_symm F hF_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [lawX_def]
    exact integral_map (hX.measurable 0).aemeasurable
      ((measurable_id.div (measurable_id.add measurable_const)).pow_const r).aestronglyMeasurable
  have h_err_lim : ∀ {r : ℝ}, 0 < r → Tendsto (fun N : ℕ ↦ (N : ℝ) *
      if h : 1 ≤ N then ∫ ω in {ω | S' N ω ≤ (N : ℝ)},
        (simplicialWeight X N ⟨0, h⟩ ω) ^ r ∂μ else 0) atTop (𝓝 0) := fun {r} hr ↦ by
    have hgeom : Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ N) atTop (𝓝 0) := by
      simpa only [pow_one] using
        tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rwa [abs_of_nonneg hq0.le])
    refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) ?_ hgeom
    · by_cases hN : 1 ≤ N
      · simp only [hN, ↓reduceDIte]
        have hW := isExchangeableSimplexWeights_simplicialWeight hX hN
        exact mul_nonneg (Nat.cast_nonneg N) (setIntegral_nonneg_of_ae
          (hW.bounds_ae.mono fun ω hω ↦ Real.rpow_nonneg (hω.1 ⟨0, hN⟩).1 r))
      · simp [hN]
    · filter_upwards [eventually_gt_atTop (max 0 N₀)] with N hN
      have hN1 : 1 ≤ N := by omega
      simp only [hN1, ↓reduceDIte]
      have hW := isExchangeableSimplexWeights_simplicialWeight hX hN1
      have h1 : ∫ ω in {ω | S' N ω ≤ (N : ℝ)}, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ r ∂μ ≤
          ∫ _ in {ω | S' N ω ≤ (N : ℝ)}, (1 : ℝ) ∂μ :=
        setIntegral_mono_ae_restrict (integrable_simplicialWeight_rpow hX hN1 hr).integrableOn
          (integrableOn_const (hs := measure_ne_top _ _))
          (ae_restrict_of_ae (hW.bounds_ae.mono fun ω hω ↦
            Real.rpow_le_one (hω.1 ⟨0, hN1⟩).1 (hω.1 ⟨0, hN1⟩).2 hr.le))
      rw [setIntegral_const, smul_eq_mul, mul_one] at h1
      have hdecN := hdec N ((le_max_right 0 N₀).trans_lt hN)
      rw [one_mul] at hdecN
      exact mul_le_mul_of_nonneg_left (h1.trans hdecN) (Nat.cast_nonneg N)
  have hS'_prob : ∀ N, IsProbabilityMeasure (μ.map (S' N)) := fun N ↦
    ⟨by rw [Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ hX.measurable i)
      MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hg_int_prob : ∀ {r : ℝ}, 0 < r → ∀ {x : ℝ}, 0 < x →
      Integrable (fun ω ↦ (X 0 ω / (X 0 ω + x)) ^ r) μ := fun {r} hr {x} hx ↦ by
    refine Integrable.of_bound
      (((hX.measurable 0).div ((hX.measurable 0).add measurable_const)).pow_const
        r).aestronglyMeasurable 1 ?_
    filter_upwards [hX.nonneg_ae_all 0] with ω hω
    have hle : X 0 ω / (X 0 ω + x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hω (by linarith)) r)]
    exact Real.rpow_le_one (div_nonneg hω (by linarith)) hle hr.le
  have hg_pos : ∀ {r : ℝ}, 0 < r → ∀ {x : ℝ}, 0 < x →
      0 < ∫ ω, (X 0 ω / (X 0 ω + x)) ^ r ∂μ := fun {r} hr {x} hx ↦ by
    refine (integral_pos_iff_support_of_nonneg_ae
      ((hX.nonneg_ae_all 0).mono fun ω hω ↦ Real.rpow_nonneg (div_nonneg hω (by linarith)) r)
      (hg_int_prob hr hx)).mpr ?_
    have hsub : {ω | 0 < X 0 ω} ⊆ Function.support (fun ω ↦ (X 0 ω / (X 0 ω + x)) ^ r) :=
      fun ω (hω : 0 < X 0 ω) ↦ (Real.rpow_pos_of_pos (div_pos hω (add_pos hω hx)) r).ne'
    have h1 : μ {ω | 0 < X 0 ω} = 1 :=
      measure_univ (μ := μ) ▸ measure_congr (ae_eq_univ.mpr hX.pos_ae)
    exact lt_of_lt_of_le (h1 ▸ zero_lt_one) (measure_mono hsub)
  have hg_le_one : ∀ {r : ℝ}, 0 < r → ∀ {x : ℝ}, 0 < x →
      ∫ ω, (X 0 ω / (X 0 ω + x)) ^ r ∂μ ≤ 1 := fun {r} hr {x} hx ↦ by
    refine (integral_mono_ae (hg_int_prob hr hx) (integrable_const 1) ?_).trans (by simp)
    filter_upwards [hX.nonneg_ae_all 0] with ω hω
    exact Real.rpow_le_one (div_nonneg hω (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith)) hr.le
  have hg_meas : ∀ {r : ℝ}, Measurable (fun x : ℝ ↦ ∫ ω, (X 0 ω / (X 0 ω + x)) ^ r ∂μ) :=
    fun {r} ↦ ((((hX.measurable 0).comp measurable_snd).div
      (((hX.measurable 0).comp measurable_snd).add measurable_fst)).pow_const
      r).stronglyMeasurable.integral_prod_right.measurable
  have hI_tail_int : ∀ {r : ℝ}, 0 < r → ∀ N : ℕ, 1 ≤ N →
      IntegrableOn (fun x : ℝ ↦ ∫ ω, (X 0 ω / (X 0 ω + x)) ^ r ∂μ) (Ioi (N : ℝ))
        (μ.map (S' N)) := fun {r} hr N hN ↦ by
    have := hS'_prob N
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (N : ℝ) < x)
    have hx0 : 0 < x := (Nat.cast_pos.mpr hN).trans hx
    rw [Real.norm_of_nonneg (hg_pos hr hx0).le]; exact hg_le_one hr hx0
  have hI_ell_int : ∀ᶠ N : ℕ in atTop, IntegrableOn ℓ (Ioi (N : ℝ)) (μ.map (S' N)) := by
    have hlem1 := hX.isEquivalent_integral_div_add_rpow le_rfl ht zero_lt_one
    have hlim : Tendsto (fun x : ℝ ↦ (∫ ω, (X 0 ω / (X 0 ω + x)) ^ (1 : ℝ) ∂μ) / ℓ x)
        atTop (𝓝 1) :=
      (isEquivalent_iff_tendsto_one
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (ht.pos x hx).ne')).mp
        (hlem1.trans (EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
          simp [Real.Gamma_one])))
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
      (hlim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))))
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge X₀
    filter_upwards [eventually_ge_atTop (max 1 N₁)] with N hN
    have := hS'_prob N
    have hNX₀ : X₀ ≤ (N : ℝ) := hN₁.trans (by exact_mod_cast (le_max_right 1 N₁).trans hN)
    refine Integrable.of_bound ht.measurable.aestronglyMeasurable 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (N : ℝ) < x)
    have ⟨hx0, hx_gt⟩ := hX₀ x (hNX₀.trans hx.le)
    rw [Real.norm_of_nonneg (ht.pos x hx0).le]
    have h1 : (1 / 2 : ℝ) * ℓ x < ∫ ω, (X 0 ω / (X 0 ω + x)) ^ (1 : ℝ) ∂μ :=
      (lt_div_iff₀ (ht.pos x hx0)).mp hx_gt
    linarith [hg_le_one zero_lt_one hx0]
  have h_bound_ratio : ∀ {r : ℝ}, 0 < r → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ᶠ N : ℕ in atTop,
        (1 - ε) * I_ell N ≤ I_tail r N ∧ I_tail r N ≤ (1 + ε) * I_ell N :=
    fun {r} hr {ε} hε0 hε1 ↦ by
      have hlem2 := hX.isEquivalent_integral_div_add_rpow le_rfl ht hr
      have hlim : Tendsto (fun x : ℝ ↦ (∫ ω, (X 0 ω / (X 0 ω + x)) ^ r ∂μ) / ℓ x)
          atTop (𝓝 1) :=
        (isEquivalent_iff_tendsto_one
          ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (ht.pos x hx).ne')).mp
          (hlem2.trans (EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
            simp [Real.Gamma_one, div_self (Real.Gamma_pos_of_pos hr).ne'])))
      obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
        (hlim.eventually (Ioo_mem_nhds (by linarith : 1 - ε < 1) (by linarith : 1 < 1 + ε))))
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge X₁
      filter_upwards [eventually_ge_atTop (max 1 N₁), hI_ell_int] with N hN hℓ_int
      have hN1 : 1 ≤ N := (le_max_left 1 N₁).trans hN
      have hNX₁ : X₁ ≤ (N : ℝ) := hN₁.trans (by exact_mod_cast (le_max_right 1 N₁).trans hN)
      have hint_g := hI_tail_int hr N hN1
      have h_low := setIntegral_mono_on (hℓ_int.const_mul (1 - ε)) hint_g measurableSet_Ioi
        fun x (hx : (N : ℝ) < x) ↦ by
          have ⟨hx0, hrat⟩ := hX₁ x (hNX₁.trans hx.le)
          exact (le_div_iff₀ (ht.pos x hx0)).mp hrat.1.le
      have h_high := setIntegral_mono_on hint_g (hℓ_int.const_mul (1 + ε)) measurableSet_Ioi
        fun x (hx : (N : ℝ) < x) ↦ by
          have ⟨hx0, hrat⟩ := hX₁ x (hNX₁.trans hx.le)
          exact (div_le_iff₀ (ht.pos x hx0)).mp hrat.2.le
      rw [MeasureTheory.integral_const_mul] at h_low h_high
      exact ⟨h_low, h_high⟩
  have h_I_tail_one_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) * I_tail 1 N) atTop (𝓝 1) := by
    have h_eq : (fun N : ℕ ↦ (N : ℝ) * I_tail 1 N) =ᶠ[atTop]
        (fun N : ℕ ↦ 1 - (N : ℝ) * if h : 1 ≤ N then
          ∫ ω in {ω | S' N ω ≤ (N : ℝ)}, (simplicialWeight X N ⟨0, h⟩ ω) ^ (1 : ℝ) ∂μ else 0) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hW1 : (N : ℝ) * ∫ ω, (simplicialWeight X N ⟨0, hN⟩ ω) ^ (1 : ℝ) ∂μ = 1 := by
        simp_rw [Real.rpow_one, integral_simplicialWeight_eq_one_div hX hN ⟨0, hN⟩]
        field_simp [hN0]
      have hdec1 := congrArg ((N : ℝ) * ·) (h_decomp zero_lt_one hN)
      rw [hW1, mul_add] at hdec1
      simp only [hN, ↓reduceDIte]; linarith
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (h_err_lim zero_lt_one)
    rw [sub_zero] at hsub
    exact hsub.congr' h_eq.symm
  have hI_ell_pos : ∀ᶠ N : ℕ in atTop, 0 < I_ell N := by
    filter_upwards [eventually_gt_atTop 0,
      h_I_tail_one_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      h_bound_ratio zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)] with
      N hN hIt_pos ⟨_, hup⟩
    have hIt_pos' : 0 < I_tail 1 N := (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hN)).mp hIt_pos
    linarith
  have h_equiv_ell : ∀ {r : ℝ}, 0 < r → (fun N : ℕ ↦ I_tail r N) ~[atTop] I_ell := fun {r} hr ↦ by
    refine isEquivalent_of_tendsto_one (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    let δ := min (ε / 2) (1 / 2 : ℝ)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hI_ell_pos.and (h_bound_ratio hr hδ0 hδ1))
    refine ⟨N₁, fun N hN ↦ ?_⟩
    have ⟨hpos, hlo, hhi⟩ := hN₁ N hN
    rw [Real.dist_eq, abs_lt]
    have hlo' : 1 - δ ≤ I_tail r N / I_ell N := (le_div_iff₀ hpos).mpr hlo
    have hhi' : I_tail r N / I_ell N ≤ 1 + δ := (div_le_iff₀ hpos).mpr hhi
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    dsimp only [Pi.div_apply]
    exact ⟨by linarith, by linarith⟩
  have hI_ell_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) * I_ell N) atTop (𝓝 1) := by
    have hIt1_ne : ∀ᶠ N : ℕ in atTop, I_tail 1 N ≠ 0 :=
      (h_I_tail_one_lim.eventually (eventually_ne_nhds one_ne_zero)).mono fun N h h0 ↦ by
        simp [h0] at h
    have h_ratio := (isEquivalent_iff_tendsto_one hIt1_ne).mp (h_equiv_ell zero_lt_one).symm
    have hmul := h_I_tail_one_lim.mul h_ratio
    rw [mul_one] at hmul
    refine hmul.congr' (hIt1_ne.mono fun N hne ↦ ?_)
    dsimp only [Pi.div_apply]; field_simp [hne]
  have hI_tail_p_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) * I_tail p N) atTop (𝓝 1) := by
    have h_ratio := (isEquivalent_iff_tendsto_one
      (hI_ell_pos.mono fun _ h ↦ h.ne')).mp (h_equiv_ell hp)
    have hmul := hI_ell_lim.mul h_ratio
    rw [mul_one] at hmul
    refine hmul.congr' (hI_ell_pos.mono fun N hpos ↦ ?_)
    dsimp only [Pi.div_apply]; field_simp [hpos.ne']
  have hsum_lim := (h_err_lim hp).add hI_tail_p_lim
  rw [zero_add] at hsum_lim
  refine hsum_lim.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  simp only [hN, ↓reduceDIte]; rw [h_decomp hp hN, mul_add]

/-- **Theorem 1(vi) (pair coalescence limit)**: when `HasRegularTail μ X 0 ℓ`,
$c_N \to 1$ as $N \to \infty$. -/
theorem IsIIDPosSeq.tendsto_modelCoalescenceProb_of_hasRegularTail_zero [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 0 ℓ) :
    Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 1) := by
  have h2 := hX.tendsto_mul_integral_pow_simplicialWeight_of_hasRegularTail_zero ht
    (p := 2) zero_lt_two
  refine h2.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  simp only [hN, ↓reduceDIte, Real.rpow_two]
  exact (modelCoalescenceProb_eq_mul_integral_sq μ X hN).symm

/-- **Theorem 1(vi) (collision probability limits)**: when `HasRegularTail μ X 0 ℓ`,
$\Phi_j^{(N)}(k_1, \dots, k_j) \to \Phi_j^{\mathrm{star}}(k_1, \dots, k_j)$ as $N \to \infty$
for all $j \ge 1$ and $k_1, \dots, k_j \ge 1$. -/
theorem IsIIDPosSeq.tendsto_modelPhi_of_hasRegularTail_zero [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 0 ℓ)
    {j : ℕ} (hj : 1 ≤ j) {k : Fin j → ℕ} (hk : ∀ i, 1 ≤ k i) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N j k) atTop (𝓝 (starShapedPhi j k)) := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · rw [starShapedPhi_one (hk 0)]
    have hlim := hX.tendsto_mul_integral_pow_simplicialWeight_of_hasRegularTail_zero ht
      (Nat.cast_pos.mpr (hk 0))
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    simp only [hN, ↓reduceDIte]
    rw [modelPhi_of_le μ X hN k, Nat.descFactorial_one]
    simp_rw [Fin.prod_univ_one]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.rpow_natCast]; rfl
  · have hj2' : 2 ≤ j := hj2
    rw [starShapedPhi_of_two_le hj2' k]
    have hlim0 : Tendsto (fun N : ℕ ↦ 1 - modelCoalescenceProb μ X N) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (hX.tendsto_modelCoalescenceProb_of_hasRegularTail_zero ht)
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact (isCoalescentProbFamily_modelPhi hX hN).nonneg j k hk
    · filter_upwards [eventually_ge_atTop 2] with N hN2
      have hN1 : 1 ≤ N := by omega
      have hΦ := isCoalescentProbFamily_modelPhi hX hN1
      have hmono : modelPhi μ X N j k ≤ modelPhi μ X N 2 ![1, 1] :=
        modelPhi_mono hX hN1 hj2' (fun i ↦ by fin_cases i <;> norm_num) hk
          (fun i ↦ by fin_cases i <;> exact hk _)
      have hcons := hΦ.consistent 1 ![1] (fun i ↦ by fin_cases i; norm_num)
      have hsnoc : Fin.snoc (α := fun _ ↦ ℕ) (![1] : Fin 1 → ℕ) 1 = ![1, 1] := by
        ext i; fin_cases i <;> rfl
      have hupd : ∑ i : Fin 1, modelPhi μ X N 1 (Function.update ![1] i (![1] i + 1)) =
          modelCoalescenceProb μ X N := by
        rw [Fin.sum_univ_one, modelCoalescenceProb_eq_modelPhi]
        congr 1; ext i; fin_cases i; rfl
      rw [hΦ.unit, hsnoc, hupd] at hcons
      linarith

/-- **Theorem 1(vi) (`\label{main}`(vi))**: when `HasRegularTail μ X 0 ℓ`, the generalized
Wright–Fisher model lies in the discrete-time domain of attraction of the discrete-time
star-shaped coalescent. -/
theorem IsIIDPosSeq.inDiscreteDomainOfAttraction_starShaped_of_hasRegularTail
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 0 ℓ) :
    InDiscreteDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
      starShapedDiscreteCoalescentLaw := by
  refine inDiscreteDomainOfAttraction_modelPhi_of_trunc hX isCoalescentProbFamily_starShapedPhi
    (fun _ _ ↦ rfl) (fun j k hjk ↦ ?_) (fun j k hjk ↦ ?_)
  · rcases eq_or_ne j 0 with rfl | hj0
    · refine tendsto_const_nhds.congr fun N ↦ ?_
      have h0 : starShapedPhi 0 k = 1 := by simp [starShapedPhi_def]
      rw [h0, modelPhi_zero hX (Nat.le_add_left 1 N) k]
    · have hk : ∀ i, 1 ≤ k i := hjk.resolve_left hj0
      exact (hX.tendsto_modelPhi_of_hasRegularTail_zero ht (Nat.pos_of_ne_zero hj0) hk).comp
        (tendsto_add_atTop_nat 1)
  · push Not at hjk
    rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
    · exact absurd (Nat.lt_one_iff.mp hj0) hjk.1
    · obtain ⟨i, hi⟩ := hjk.2
      fin_cases i
      have hk0 : k 0 < 1 := by simpa using hi
      simp [starShapedPhi_def]
      omega
    · exact starShapedPhi_of_two_le hj2 k

end StarShapedRegime

end Papers.arxiv_2106_10939
