module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayan Al-Nahhas, Mohanad Obeed, Anas
   Chaaban, Md. Jahangir Hossain, "RIS-Aided Cell-Free Massive MIMO: Performance Analysis and
   Competitiveness", arXiv:2105.02986 (v2), https://arxiv.org/abs/2105.02986. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02986.DownlinkDefs

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

/-!
# Appendix A Second- and Fourth-Moment Evaluations for Downlink Conjugate Beamforming

This module evaluates the second-order and fourth-order proper complex Gaussian channel-estimate
moments underlying Theorem 1 / Eq. (12) and Appendix A (Eqs. (17)–(20)) of `arXiv:2105.02986v2`,
both for the exact
Section II cascaded RIS channel model (retaining cross-AP covariance terms $c_{m,m',k}$ for
$m \ne m'$) and for spatially uncorrelated / mutually independent channels, all proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.02986».memLp_channel_of_hasLaw_joint`,
  `Papers.«arxiv-2105.02986».memLp_estimate_of_hasLaw_joint`,
  `Papers.«arxiv-2105.02986».memLp_mul_star_of_hasLaw_joint`,
  `Papers.«arxiv-2105.02986».integral_norm_sq_estimate_of_hasLaw_joint`,
  `Papers.«arxiv-2105.02986».integral_mul_star_of_hasLaw_joint`,
  `Papers.«arxiv-2105.02986».integral_four_of_hasLaw_joint`:
  $L^2$ integrability, second-order moments, and proper-complex Wick fourth-order mixed moments for
  any jointly proper complex Gaussian channel-and-estimate pair $(g, \hat{g})$.
* `Papers.«arxiv-2105.02986».integral_norm_sq_estimate_eq_mmseEstimateVar`,
  `Papers.«arxiv-2105.02986».desiredSignalGain_eq_of_jointLaw`,
  `Papers.«arxiv-2105.02986».norm_sq_desiredSignalGain_eq_of_jointLaw`,
  `Papers.«arxiv-2105.02986».integral_norm_sq_beamformingUncertainty_eq_of_jointLaw`,
  `Papers.«arxiv-2105.02986».integral_norm_sq_beamformingUncertainty_eq_of_cov_eq_zero`,
  `Papers.«arxiv-2105.02986».integral_norm_sq_multiUserInterference_eq_of_jointLaw`,
  `Papers.«arxiv-2105.02986».integral_norm_sq_multiUserInterference_eq_of_cov_eq_zero`,
  `Papers.«arxiv-2105.02986».sum_beamforming_and_interference_eq_of_jointLaw`:
  closed-form evaluations of $\mathbb{E}[\|\hat{g}_{m,k}\|^2]$, $\mathcal{D}_k$,
  $\|\mathcal{D}_k\|^2$, $\mathbb{E}[\|\mathcal{B}_k\|^2]$, $\mathbb{E}[\|\mathcal{U}_{kk'}\|^2]$
  ($k' \ne k$), and their combined variance sum for `jointChannelEstimateCov`, together with
  zero-covariance reductions when $c_{m,m',k} = 0$ ($m \ne m'$).
* `Papers.«arxiv-2105.02986».integral_norm_sq_estimate_eq_of_independentJointLaw`,
  `Papers.«arxiv-2105.02986».desiredSignalGain_eq_of_independentJointLaw`,
  `Papers.«arxiv-2105.02986».norm_sq_desiredSignalGain_eq_of_independentJointLaw`,
  `Papers.«arxiv-2105.02986».integral_norm_sq_beamformingUncertainty_eq_of_independentJointLaw`,
  `Papers.«arxiv-2105.02986».integral_norm_sq_multiUserInterference_eq_of_independentJointLaw`,
  `Papers.«arxiv-2105.02986».sum_beamforming_and_interference_eq_of_independentJointLaw`:
  counterparts for mutually independent channels governed by `jointIndependentChannelEstimateCov`.

## Source correspondence

* Appendix A (`ICC_B_arxiv.tex`, lines 280–310, Eqs. (17)–(20)) and Section IV (Theorem 1,
  Eq. (12)): all declarations in this module, proved under standard Lean axioms.

## Formalization notes

In Appendix A (Eqs. (18) and (20)), shared RIS-to-user Rayleigh fading channels
induce cross-AP covariance $c_{m,m',k}$ for $m \ne m'$. This contributes exact off-diagonal
cross-AP terms in `integral_norm_sq_beamformingUncertainty_eq_of_jointLaw` and
`integral_norm_sq_multiUserInterference_eq_of_jointLaw` that vanish when $c_{m,m',k} = 0$
(`integral_norm_sq_beamformingUncertainty_eq_of_cov_eq_zero` and
`integral_norm_sq_multiUserInterference_eq_of_cov_eq_zero`); see
`README.md#formalization-notes`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### General `MemLp`, 2nd-moment, and 4th-moment API for proper complex Gaussian `(g, gHat)` -/

private lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Every true channel coordinate $g_{m,k}$ of a jointly proper complex Gaussian pair $(g, \hat{g})$
belongs to $L^2(P)$. -/
theorem memLp_channel_of_hasLaw_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (m : Fin M) (k : Fin K) : MemLp (g m k) 2 P :=
  hjoint.memLp_fun_comp
    (memLp_apply_properComplexGaussianMeasure 0 C (Sum.inl (m, k)) 2 (by simp))

/-- Every channel estimate coordinate $\hat{g}_{m,k}$ of a jointly proper complex Gaussian pair
$(g, \hat{g})$ belongs to $L^2(P)$. -/
theorem memLp_estimate_of_hasLaw_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (m : Fin M) (k : Fin K) : MemLp (gHat m k) 2 P :=
  hjoint.memLp_fun_comp
    (memLp_apply_properComplexGaussianMeasure 0 C (Sum.inr (m, k)) 2 (by simp))

/-- Every conjugate-beamforming product $g_{m,k} \hat{g}_{m',k'}^*$ of a jointly proper complex
Gaussian pair $(g, \hat{g})$ belongs to $L^2(P)$. -/
theorem memLp_mul_star_of_hasLaw_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (m : Fin M) (k : Fin K) (m' : Fin M) (k' : Fin K) :
    MemLp (fun ω ↦ g m k ω * star (gHat m' k' ω)) 2 P := by
  let i : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inl (m, k)
  let j : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inr (m', k')
  have hf_lp : MemLp (fun z : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ ↦ z i * star (z j)) 2
      (properComplexGaussianMeasure 0 C) := by
    rw [memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous fun z : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ ↦
        z i * star (z j)).aestronglyMeasurable]
    have hi4 : Integrable (fun z : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ ↦ ‖z i‖ ^ 4)
        (properComplexGaussianMeasure 0 C) :=
      (memLp_apply_properComplexGaussianMeasure 0 C i 4 (by simp)).integrable_norm_pow
        (by norm_num)
    have hj4 : Integrable (fun z : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ ↦ ‖z j‖ ^ 4)
        (properComplexGaussianMeasure 0 C) :=
      (memLp_apply_properComplexGaussianMeasure 0 C j 4 (by simp)).integrable_norm_pow
        (by norm_num)
    refine ((hi4.fun_add hj4).div_const 2).mono'
      (by fun_prop : Continuous fun z : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ ↦
        ‖z i * star (z j)‖ ^ 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_star, mul_pow]
    linarith [sq_nonneg (‖z i‖ ^ 2 - ‖z j‖ ^ 2),
      show (‖z i‖ ^ 2 - ‖z j‖ ^ 2) ^ 2 =
        ‖z i‖ ^ 4 - 2 * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) + ‖z j‖ ^ 4 by ring]
  exact hjoint.memLp_fun_comp hf_lp

/-- Mean squared modulus $\mathbb{E}[\|\hat{g}_{m,k}\|^2]$ of a channel estimate coordinate under
a positive-semidefinite proper complex Gaussian joint law. -/
theorem integral_norm_sq_estimate_of_hasLaw_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    (hC : C.PosSemidef) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (m : Fin M) (k : Fin K) :
    ∫ ω, ‖gHat m k ω‖ ^ 2 ∂P = (C (Sum.inr (m, k)) (Sum.inr (m, k))).re := by
  let j : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inr (m, k)
  let f : (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) → ℝ :=
    fun z ↦ ‖z j - (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) j‖ ^ 2
  have hf : AEStronglyMeasurable f (properComplexGaussianMeasure 0 C) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  simpa [f, j, Function.comp_def] using
    (hjoint.integral_comp hf).trans (integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC j)

/-- Cross-moment $\mathbb{E}[g_{m,k} \hat{g}_{m',k'}^*]$ of a channel coordinate and conjugated
estimate coordinate under a positive-semidefinite proper complex Gaussian joint law. -/
theorem integral_mul_star_of_hasLaw_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    (hC : C.PosSemidef) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (m : Fin M) (k : Fin K) (m' : Fin M) (k' : Fin K) :
    ∫ ω, g m k ω * star (gHat m' k' ω) ∂P = C (Sum.inl (m, k)) (Sum.inr (m', k')) := by
  let i : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inl (m, k)
  let j : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inr (m', k')
  let f : (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) → ℂ :=
    fun z ↦ (z i - (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) i) *
      star (z j - (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) j)
  have hf : AEStronglyMeasurable f (properComplexGaussianMeasure 0 C) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  simpa [f, i, j, Function.comp_def] using
    (hjoint.integral_comp hf).trans (integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j)

/-- Proper-complex Wick fourth-moment identity
$\mathbb{E}[(g_{m,k} \hat{g}_{m,k'}^*)\overline{(g_{m',k} \hat{g}_{m',k'}^*)}]$ for any
positive-semidefinite proper complex Gaussian joint law of $(g, \hat{g})$. -/
theorem integral_four_of_hasLaw_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    (hC : C.PosSemidef) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (m m' : Fin M) (k k' : Fin K) :
    ∫ ω, (g m k ω * star (gHat m k' ω)) * star (g m' k ω * star (gHat m' k' ω)) ∂P =
      C (Sum.inl (m, k)) (Sum.inr (m, k')) * C (Sum.inr (m', k')) (Sum.inl (m', k)) +
        C (Sum.inl (m, k)) (Sum.inl (m', k)) * C (Sum.inr (m', k')) (Sum.inr (m, k')) := by
  let i : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inl (m, k)
  let j : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inr (m, k')
  let k₀ : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inr (m', k')
  let l₀ : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inl (m', k)
  let a : Fin 2 → ((Fin M × Fin K) ⊕ (Fin M × Fin K)) := ![i, k₀]
  let b : Fin 2 → ((Fin M × Fin K) ⊕ (Fin M × Fin K)) := ![j, l₀]
  let f : (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) → ℂ := fun z ↦
    (∏ r : Fin 2, (z (a r) - (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) (a r))) *
      (∏ r : Fin 2, star (z (b r) - (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) (b r)))
  have hf : AEStronglyMeasurable f (properComplexGaussianMeasure 0 C) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  have heq :
      (fun ω ↦ (g m k ω * star (gHat m k' ω)) * star (g m' k ω * star (gHat m' k' ω))) =
        f ∘ fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
          (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω) := by
    funext ω
    simp only [f, Function.comp_apply, Fin.prod_univ_two]
    change (g m k ω * star (gHat m k' ω)) * star (g m' k ω * star (gHat m' k' ω)) =
      (g m k ω - 0) * (gHat m' k' ω - 0) * (star (gHat m k' ω - 0) * star (g m' k ω - 0))
    simp only [sub_zero, star_mul', star_star]; ring
  rw [heq, hjoint.integral_comp hf,
    integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure 0 hC a b]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases h01 (σ 0) with h0 | h0 <;> rcases h01 (σ 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · left; ext x; fin_cases x <;> simp [h0, h1]
    · right; ext x; fin_cases x <;> simp [h0, h1]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  rw [hperm, Finset.sum_pair (by intro h; have := Equiv.congr_fun h 0; simp at this)]
  simp only [Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rfl

/-! ### Internal quadratic-sum and centered fourth-moment helpers -/

private lemma integral_norm_sq_sum_eq_sum_re {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (X : ι → Ω → ℂ) (hX : ∀ i ∈ s, MemLp (X i) 2 P) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P =
      ∑ i ∈ s, ∑ j ∈ s, (∫ ω, X i ω * star (X j ω) ∂P).re := by
  have hpt : ∀ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (X i ω * star (X j ω)).re := fun ω ↦ by
    rw [norm_sq_eq_re_mul_star, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
  have hint_ij : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ X i ω * star (X j ω)) P :=
    fun i hi j hj ↦ (hX i hi).integrable_mul (hX j hj).star
  have hint_re : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ (X i ω * star (X j ω)).re) P :=
    fun i hi j hj ↦ Complex.reCLM.integrable_comp (hint_ij i hi j hj)
  simp_rw [hpt]
  rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hint_re i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s fun j hj ↦ hint_re i hi j hj]
  exact Finset.sum_congr rfl fun j hj ↦ Complex.reCLM.integral_comp_comm (hint_ij i hi j hj)

private lemma integral_centered_four_of_hasLaw_joint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    (hC : C.PosSemidef) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (m m' : Fin M) (k : Fin K) :
    ∫ ω, (g m k ω * star (gHat m k ω) - ∫ ω', g m k ω' * star (gHat m k ω') ∂P) *
        star (g m' k ω * star (gHat m' k ω) - ∫ ω', g m' k ω' * star (gHat m' k ω') ∂P) ∂P =
      C (Sum.inl (m, k)) (Sum.inl (m', k)) * C (Sum.inr (m', k)) (Sum.inr (m, k)) := by
  have : IsProbabilityMeasure P := hjoint.isProbabilityMeasure
  let Y : Fin M → Ω → ℂ := fun n ω ↦ g n k ω * star (gHat n k ω)
  let μ : Fin M → ℂ := fun n ↦ ∫ ω', Y n ω' ∂P
  have hY_lp : ∀ n, MemLp (Y n) 2 P := fun n ↦ memLp_mul_star_of_hasLaw_joint hjoint n k n k
  have h1 : Integrable (fun ω ↦ Y m ω * star (Y m' ω)) P :=
    (hY_lp m).integrable_mul (hY_lp m').star
  have h2 : Integrable (fun ω ↦ Y m ω * star (μ m')) P :=
    ((hY_lp m).integrable one_le_two).mul_const (star (μ m'))
  have h3 : Integrable (fun ω ↦ μ m * star (Y m' ω)) P :=
    ((hY_lp m').star.integrable one_le_two).const_mul (μ m)
  have h4 : Integrable (fun _ : Ω ↦ μ m * star (μ m')) P := integrable_const _
  have h12 : Integrable (fun ω ↦ Y m ω * star (Y m' ω) - Y m ω * star (μ m')) P := h1.sub h2
  have h123 : Integrable (fun ω ↦
      (Y m ω * star (Y m' ω) - Y m ω * star (μ m')) - μ m * star (Y m' ω)) P := h12.sub h3
  have hexp : (fun ω ↦ (Y m ω - μ m) * star (Y m' ω - μ m')) =
      fun ω ↦ ((Y m ω * star (Y m' ω) - Y m ω * star (μ m')) - μ m * star (Y m' ω)) +
        μ m * star (μ m') := by funext ω; rw [star_sub]; ring
  change ∫ ω, (Y m ω - μ m) * star (Y m' ω - μ m') ∂P = _
  rw [hexp, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2, integral_mul_const,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hstar_int : ∫ ω, star (Y m' ω) ∂P = star (μ m') := integral_conj
  have hμ_eq : ∀ n, μ n = C (Sum.inl (n, k)) (Sum.inr (n, k)) :=
    fun n ↦ integral_mul_star_of_hasLaw_joint hC hjoint n k n k
  have hstar_μ : star (μ m') = C (Sum.inr (m', k)) (Sum.inl (m', k)) := by
    rw [hμ_eq m']; exact hC.isHermitian.apply (Sum.inr (m', k)) (Sum.inl (m', k))
  rw [hstar_int, show ∫ ω, Y m ω ∂P = μ m from rfl]
  have hfour := integral_four_of_hasLaw_joint hC hjoint m m' k k
  change ∫ ω, Y m ω * star (Y m' ω) ∂P = _ at hfour
  rw [hfour, ← hμ_eq m, ← hstar_μ]; ring

private lemma integral_norm_sq_beamformingUncertainty_of_hasLaw_joint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    (hC : C.PosSemidef) {pd : ℝ} (hpd : 0 ≤ pd) (η : Fin M → Fin K → ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (k : Fin K) :
    ∫ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 ∂P =
      pd * ∑ m : Fin M, ∑ m' : Fin M, Real.sqrt (η m k) * Real.sqrt (η m' k) *
        (C (Sum.inl (m, k)) (Sum.inl (m', k)) * C (Sum.inr (m', k)) (Sum.inr (m, k))).re := by
  have : IsProbabilityMeasure P := hjoint.isProbabilityMeasure
  let Y : Fin M → Ω → ℂ := fun m ω ↦ g m k ω * star (gHat m k ω)
  let μ : Fin M → ℂ := fun m ↦ ∫ ω', Y m ω' ∂P
  let X : Fin M → Ω → ℂ := fun m ω ↦ (Real.sqrt (η m k) : ℂ) * (Y m ω - μ m)
  have hY_lp : ∀ m, MemLp (Y m) 2 P := fun m ↦ memLp_mul_star_of_hasLaw_joint hjoint m k m k
  have hX_lp : ∀ m ∈ (Finset.univ : Finset (Fin M)), MemLp (X m) 2 P :=
    fun m _ ↦ ((hY_lp m).sub (memLp_const (μ m))).const_mul (Real.sqrt (η m k) : ℂ)
  have hB_eq : ∀ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 =
      pd * ‖∑ m : Fin M, X m ω‖ ^ 2 := by
    intro ω
    have hsum_int :
        ∫ ω', (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω' * star (gHat m k ω')) ∂P =
          ∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * μ m := by
      have hint_m : ∀ m ∈ (Finset.univ : Finset (Fin M)),
          Integrable (fun ω' ↦ (Real.sqrt (η m k) : ℂ) * g m k ω' * star (gHat m k ω')) P := by
        intro m _
        simpa [Y, mul_assoc] using
          ((hY_lp m).integrable one_le_two).const_mul (Real.sqrt (η m k) : ℂ)
      rw [integral_finsetSum Finset.univ hint_m]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simpa [Y, μ, mul_assoc] using integral_const_mul ((Real.sqrt (η m k) : ℂ)) (Y m)
    have hinner :
        (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) -
            ∫ ω', (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω' * star (gHat m k ω')) ∂P =
          ∑ m : Fin M, X m ω := by
      rw [hsum_int, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by simp only [X, Y]; ring
    rw [beamformingUncertainty_apply, hinner, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hpd]
  simp_rw [hB_eq]
  rw [integral_const_mul, integral_norm_sq_sum_eq_sum_re Finset.univ X hX_lp]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  have hterm : (fun ω ↦ X m ω * star (X m' ω)) =
      fun ω ↦ ((Real.sqrt (η m k) * Real.sqrt (η m' k) : ℝ) : ℂ) *
        ((Y m ω - μ m) * star (Y m' ω - μ m')) := by
    funext ω; simp only [X, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hterm, integral_const_mul, integral_centered_four_of_hasLaw_joint hC hjoint m m' k,
    Complex.re_ofReal_mul]

private lemma integral_norm_sq_multiUserInterference_of_hasLaw_joint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    (hC : C.PosSemidef) {pd : ℝ} (hpd : 0 ≤ pd) (η : Fin M → Fin K → ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (k k' : Fin K) (hcross0 : ∀ m, C (Sum.inl (m, k)) (Sum.inr (m, k')) = 0) :
    ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P =
      pd * ∑ m : Fin M, ∑ m' : Fin M, Real.sqrt (η m k') * Real.sqrt (η m' k') *
        (C (Sum.inl (m, k)) (Sum.inl (m', k)) * C (Sum.inr (m', k')) (Sum.inr (m, k'))).re := by
  let X : Fin M → Ω → ℂ := fun m ω ↦ (Real.sqrt (η m k') : ℂ) * (g m k ω * star (gHat m k' ω))
  have hX_lp : ∀ m ∈ (Finset.univ : Finset (Fin M)), MemLp (X m) 2 P :=
    fun m _ ↦ (memLp_mul_star_of_hasLaw_joint hjoint m k m k').const_mul (Real.sqrt (η m k') : ℂ)
  have hU_eq : ∀ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 =
      pd * ‖∑ m : Fin M, X m ω‖ ^ 2 := fun ω ↦ by
    rw [multiUserInterference_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hpd]
    simp only [X, mul_assoc]
  simp_rw [hU_eq]
  rw [integral_const_mul, integral_norm_sq_sum_eq_sum_re Finset.univ X hX_lp]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  have hterm : (fun ω ↦ X m ω * star (X m' ω)) =
      fun ω ↦ ((Real.sqrt (η m k') * Real.sqrt (η m' k') : ℝ) : ℂ) *
        ((g m k ω * star (gHat m k' ω)) * star (g m' k ω * star (gHat m' k' ω))) := by
    funext ω; simp only [X, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hterm, integral_const_mul, integral_four_of_hasLaw_joint hC hjoint m m' k k',
    hcross0 m, zero_mul, zero_add, Complex.re_ofReal_mul]

/-! ### Appendix A moment evaluations for `jointChannelEstimateCov` -/

private lemma eval_jointChannelEstimateCov_quad {M K S N : ℕ} (τc : ℕ)
    {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc : ℝ} (hpc : 0 ≤ pc) (pd : ℝ) {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    (k k' : Fin K) :
    pd * (∑ m : Fin M, ∑ m' : Fin M, Real.sqrt (η m k') * Real.sqrt (η m' k') *
        (jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inl (m, k)) (Sum.inl (m', k)) *
          jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inr (m', k')) (Sum.inr (m, k'))).re) =
      pd * (∑ m : Fin M, η m k' * totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) *
          mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k'))) +
        pd * ∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
          (τc : ℝ) * pc * Real.sqrt (η m k') * Real.sqrt (η m' k') *
            mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
            mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m') Θ (βd m' k')) *
            (totalChannelCov β₂ h₁ Θ βd m m' k *
              star (totalChannelCov β₂ h₁ Θ βd m m' k')).re := by
  have hsplit : ∀ m : Fin M,
      (∑ m' : Fin M, Real.sqrt (η m k') * Real.sqrt (η m' k') *
          (jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inl (m, k)) (Sum.inl (m', k)) *
            jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inr (m', k')) (Sum.inr (m, k'))).re) =
        (η m k' * totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) *
            mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k'))) +
          ∑ m' ∈ Finset.univ.erase m,
            (τc : ℝ) * pc * Real.sqrt (η m k') * Real.sqrt (η m' k') *
              mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
              mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m') Θ (βd m' k')) *
              (totalChannelCov β₂ h₁ Θ βd m m' k *
                star (totalChannelCov β₂ h₁ Θ βd m m' k')).re := by
    intro m; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]; congr 1
    · rw [Real.mul_self_sqrt (hη m k'), jointChannelEstimateCov_inl_inl,
        jointChannelEstimateCov_inr_inr_self τc hβ₂ h₁ Θ hβd hpc (m, k')]
      simp only [↓reduceIte, totalChannelCov_self, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    · refine Finset.sum_congr rfl fun m' hm' ↦ ?_
      have hne : (m', k') ≠ (m, k') := fun h ↦
        (Finset.ne_of_mem_erase hm') (congrArg Prod.fst h)
      rw [jointChannelEstimateCov_inl_inl, jointChannelEstimateCov_inr_inr]
      simp only [↓reduceIte, hne, add_zero, ← star_totalChannelCov β₂ h₁ Θ βd m m' k']
      let w := mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m') Θ (βd m' k')) *
        mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) * ((τc : ℝ) * pc)
      have hre : (totalChannelCov β₂ h₁ Θ βd m m' k *
          ((w : ℂ) * star (totalChannelCov β₂ h₁ Θ βd m m' k'))).re =
          w * (totalChannelCov β₂ h₁ Θ βd m m' k *
            star (totalChannelCov β₂ h₁ Θ βd m m' k')).re := by
        rw [show totalChannelCov β₂ h₁ Θ βd m m' k *
            ((w : ℂ) * star (totalChannelCov β₂ h₁ Θ βd m m' k')) =
          (w : ℂ) * (totalChannelCov β₂ h₁ Θ βd m m' k *
            star (totalChannelCov β₂ h₁ Θ βd m m' k')) by ring]
        exact Complex.re_ofReal_mul _ _
      change Real.sqrt (η m k') * Real.sqrt (η m' k') *
          (totalChannelCov β₂ h₁ Θ βd m m' k *
            ((w : ℂ) * star (totalChannelCov β₂ h₁ Θ βd m m' k'))).re = _
      rw [hre]; dsimp only [w]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]

/-- Mean squared modulus $\mathbb{E}[\|\hat{g}_{m,k}\|^2] = \gamma_{m,k}$ of the MMSE channel
estimate under `jointChannelEstimateCov`. -/
theorem integral_norm_sq_estimate_eq_mmseEstimateVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K S N : ℕ} (τc : ℕ) {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc : ℝ} (hpc : 0 ≤ pc)
    {g gHat : Fin M → Fin K → Ω → ℂ} (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    (m : Fin M) (k : Fin K) :
    ∫ ω, ‖gHat m k ω‖ ^ 2 ∂P =
      mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) := by
  rw [integral_norm_sq_estimate_of_hasLaw_joint hC hjoint m k,
    jointChannelEstimateCov_inr_inr_self τc hβ₂ h₁ Θ hβd hpc (m, k), Complex.ofReal_re]

/-- Closed-form desired signal gain $\mathcal{D}_k = \sqrt{p_d} \sum_{m=1}^M \eta_{m,k}^{1/2}
\gamma_{m,k}$ (Eq. (17)) under `jointChannelEstimateCov`. -/
theorem desiredSignalGain_eq_of_jointLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K S N : ℕ} (τc : ℕ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) {pc : ℝ} (hpc : 0 ≤ pc) (pd : ℝ) (η : Fin M → Fin K → ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ} (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    (k : Fin K) :
    desiredSignalGain P pd η g gHat k =
      ((Real.sqrt pd * ∑ m : Fin M, Real.sqrt (η m k) *
        mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) : ℝ) : ℂ) := by
  have : IsProbabilityMeasure P := hjoint.isProbabilityMeasure
  rw [desiredSignalGain_apply]
  have hint : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω ↦ (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) P := fun m _ ↦ by
    simpa [mul_assoc] using
      ((memLp_mul_star_of_hasLaw_joint hjoint m k m k).integrable one_le_two).const_mul
        (Real.sqrt (η m k) : ℂ)
  rw [integral_finsetSum Finset.univ hint]
  simp only [mul_assoc, integral_const_mul, integral_mul_star_of_hasLaw_joint hC hjoint,
    jointChannelEstimateCov_inl_inr_self τc β₂ h₁ Θ βd hpc, Complex.ofReal_mul, Complex.ofReal_sum]

/-- Squared desired signal power $\|\mathcal{D}_k\|^2 = p_d (\sum_{m=1}^M \eta_{m,k}^{1/2}
\gamma_{m,k})^2$ (Eq. (17)) under `jointChannelEstimateCov`. -/
theorem norm_sq_desiredSignalGain_eq_of_jointLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K S N : ℕ} (τc : ℕ) (β₂ : Fin S → Fin K → ℝ)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (βd : Fin M → Fin K → ℝ) {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd) (η : Fin M → Fin K → ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ} (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    (k : Fin K) :
    ‖desiredSignalGain P pd η g gHat k‖ ^ 2 =
      pd * (∑ m : Fin M, Real.sqrt (η m k) *
        mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k))) ^ 2 := by
  rw [desiredSignalGain_eq_of_jointLaw τc β₂ h₁ Θ βd hpc pd η hC hjoint k,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hpd]

/-- Exact closed-form evaluation of the beamforming uncertainty variance
$\mathbb{E}[\|\mathcal{B}_k\|^2]$ (Eq. (18)) in the cascaded RIS channel model, including the
cross-AP correlation sum over $m' \ne m$. -/
theorem integral_norm_sq_beamformingUncertainty_eq_of_jointLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K S N : ℕ} (τc : ℕ) {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    (k : Fin K) :
    ∫ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 ∂P =
      pd * (∑ m : Fin M, η m k *
          mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) *
          totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) +
        pd * ∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
          (τc : ℝ) * pc * Real.sqrt (η m k) * Real.sqrt (η m' k) *
            mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) *
            mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m') Θ (βd m' k)) *
            ‖totalChannelCov β₂ h₁ Θ βd m m' k‖ ^ 2 := by
  rw [integral_norm_sq_beamformingUncertainty_of_hasLaw_joint hC hpd η hjoint k,
    eval_jointChannelEstimateCov_quad τc hβ₂ h₁ Θ hβd hpc pd hη k k]
  have h1 : (∑ m : Fin M, η m k * totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) *
      mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k))) =
      ∑ m : Fin M, η m k *
        mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) *
        totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h1]; congr 2
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [← norm_sq_eq_re_mul_star]

/-- When all distinct-AP channel covariances vanish ($c_{m,m',k} = 0$ for $m \ne m'$), the
beamforming uncertainty variance reduces to
$p_d \sum_{m=1}^M \eta_{m,k} \gamma_{m,k} \rho_{m,k}$ (Eq. (18)). -/
theorem integral_norm_sq_beamformingUncertainty_eq_of_cov_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K S N : ℕ} (τc : ℕ) {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    (k : Fin K) (hcov0 : ∀ m m', m ≠ m' → totalChannelCov β₂ h₁ Θ βd m m' k = 0) :
    ∫ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 ∂P =
      pd * ∑ m : Fin M, η m k *
        mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) *
        totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) := by
  rw [integral_norm_sq_beamformingUncertainty_eq_of_jointLaw τc hβ₂ h₁ Θ hβd hpc hpd hη hC hjoint k]
  have hoff : (∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
      (τc : ℝ) * pc * Real.sqrt (η m k) * Real.sqrt (η m' k) *
        mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) *
        mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m') Θ (βd m' k)) *
        ‖totalChannelCov β₂ h₁ Θ βd m m' k‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun m' hm' ↦ ?_
    rw [hcov0 m m' (Finset.ne_of_mem_erase hm').symm, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [hoff, mul_zero, add_zero]

/-- Exact closed-form evaluation of the multi-user interference power
$\mathbb{E}[\|\mathcal{U}_{kk'}\|^2]$ (Eqs. (19)–(20)) for $k' \ne k$ in the
cascaded RIS channel model, including the cross-AP correlation sum over $m' \ne m$. -/
theorem integral_norm_sq_multiUserInterference_eq_of_jointLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K S N : ℕ} (τc : ℕ) {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    (k k' : Fin K) (hk' : k' ≠ k) :
    ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P =
      pd * (∑ m : Fin M, η m k' *
          totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) *
          mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k'))) +
        pd * ∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
          (τc : ℝ) * pc * Real.sqrt (η m k') * Real.sqrt (η m' k') *
            mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
            mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m') Θ (βd m' k')) *
            (totalChannelCov β₂ h₁ Θ βd m m' k *
              star (totalChannelCov β₂ h₁ Θ βd m m' k')).re := by
  rw [integral_norm_sq_multiUserInterference_of_hasLaw_joint hC hpd η hjoint k k' fun m ↦ by
      simp [jointChannelEstimateCov_inl_inr, hk'.symm],
    eval_jointChannelEstimateCov_quad τc hβ₂ h₁ Θ hβd hpc pd hη k k']

/-- When all distinct-AP channel covariances at user $k$ vanish ($c_{m,m',k} = 0$ for $m \ne m'$),
the multi-user interference power for $k' \ne k$ reduces to
$p_d \sum_{m=1}^M \eta_{m,k'} \rho_{m,k} \gamma_{m,k'}$ (Eq. (20)). -/
theorem integral_norm_sq_multiUserInterference_eq_of_cov_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K S N : ℕ} (τc : ℕ) {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    (k k' : Fin K) (hk' : k' ≠ k)
    (hcov0 : ∀ m m', m ≠ m' → totalChannelCov β₂ h₁ Θ βd m m' k = 0) :
    ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P =
      pd * ∑ m : Fin M, η m k' *
        totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) *
        mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) := by
  rw [integral_norm_sq_multiUserInterference_eq_of_jointLaw τc hβ₂ h₁ Θ hβd hpc hpd hη hC hjoint
    k k' hk']
  have hoff : (∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
      (τc : ℝ) * pc * Real.sqrt (η m k') * Real.sqrt (η m' k') *
        mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
        mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m') Θ (βd m' k')) *
        (totalChannelCov β₂ h₁ Θ βd m m' k *
          star (totalChannelCov β₂ h₁ Θ βd m m' k')).re) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun m' hm' ↦ ?_
    rw [hcov0 m m' (Finset.ne_of_mem_erase hm').symm, zero_mul, Complex.zero_re, mul_zero]
  rw [hoff, mul_zero, add_zero]

/-- Combined sum
$\mathbb{E}[\|\mathcal{B}_k\|^2] + \sum_{k' \ne k} \mathbb{E}[\|\mathcal{U}_{kk'}\|^2]$ of
beamforming uncertainty and multi-user interference variances under `jointChannelEstimateCov`,
yielding the diagonal variance sum plus `crossApRatePenalty`. -/
theorem sum_beamforming_and_interference_eq_of_jointLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K S N : ℕ} (τc : ℕ) {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    (k : Fin K) :
    (∫ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 ∂P) +
        (∑ k' ∈ Finset.univ.erase k, ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P) =
      pd * (∑ k' : Fin K, ∑ m : Fin M,
          η m k' *
            mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
            totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) +
        crossApRatePenalty τc pc pd η β₂ h₁ Θ βd k := by
  let D : Fin K → ℝ := fun k' ↦ ∑ m : Fin M, η m k' *
    mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
    totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)
  let O : Fin K → ℝ := fun k' ↦ ∑ m : Fin M, ∑ m' ∈ Finset.univ.erase m,
    (τc : ℝ) * pc * Real.sqrt (η m k') * Real.sqrt (η m' k') *
      mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k')) *
      mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m') Θ (βd m' k')) *
      (totalChannelCov β₂ h₁ Θ βd m m' k * star (totalChannelCov β₂ h₁ Θ βd m m' k')).re
  have hB : ∫ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 ∂P = pd * D k + pd * O k := by
    rw [integral_norm_sq_beamformingUncertainty_eq_of_jointLaw τc hβ₂ h₁ Θ hβd hpc hpd hη hC
      hjoint k]
    congr 2; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [norm_sq_eq_re_mul_star]
  have hU : (∑ k' ∈ Finset.univ.erase k, ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P) =
      (∑ k' ∈ Finset.univ.erase k, pd * D k') + ∑ k' ∈ Finset.univ.erase k, pd * O k' := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    rw [integral_norm_sq_multiUserInterference_eq_of_jointLaw τc hβ₂ h₁ Θ hβd hpc hpd hη hC hjoint
      k k' (Finset.ne_of_mem_erase hk')]
    have hs : (∑ m : Fin M, η m k' * totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k) *
        mmseEstimateVar τc pc (totalChannelVar (fun s ↦ β₂ s k') (h₁ m) Θ (βd m k'))) = D k' :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hs]
  rw [hB, hU, crossApRatePenalty_apply]
  have hD_sum : pd * D k + (∑ k' ∈ Finset.univ.erase k, pd * D k') = pd * ∑ k' : Fin K, D k' := by
    rw [← Finset.mul_sum, ← mul_add, Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hO_sum : pd * O k + (∑ k' ∈ Finset.univ.erase k, pd * O k') = pd * ∑ k' : Fin K, O k' := by
    rw [← Finset.mul_sum, ← mul_add, Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  dsimp only [D, O] at hD_sum hO_sum; linarith

/-! ### Independent-channel moment evaluations for `jointIndependentChannelEstimateCov` -/

private lemma eval_jointIndependentCov_quad {M K : ℕ} (τc : ℕ) (ρ : Fin M → Fin K → ℝ)
    (pc pd : ℝ) {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) (k k' : Fin K) :
    pd * (∑ m : Fin M, ∑ m' : Fin M, Real.sqrt (η m k') * Real.sqrt (η m' k') *
        (jointIndependentChannelEstimateCov τc ρ pc (Sum.inl (m, k)) (Sum.inl (m', k)) *
          jointIndependentChannelEstimateCov τc ρ pc (Sum.inr (m', k')) (Sum.inr (m, k'))).re) =
      pd * ∑ m : Fin M, η m k' * ρ m k * mmseEstimateVar τc pc (ρ m k') := by
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · rw [Real.mul_self_sqrt (hη m k'), jointIndependentChannelEstimateCov_inl_inl,
      jointIndependentChannelEstimateCov_inr_inr]
    simp only [↓reduceIte, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  · intro m' _ hm'
    have hne : (m, k) ≠ (m', k) := fun h ↦ hm' (congrArg Prod.fst h).symm
    rw [jointIndependentChannelEstimateCov_inl_inl]; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Mean squared modulus $\mathbb{E}[\|\hat{g}_{m,k}\|^2] = \gamma_{m,k}$ under
`jointIndependentChannelEstimateCov`. -/
theorem integral_norm_sq_estimate_eq_of_independentJointLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ} (τc : ℕ) (ρ : Fin M → Fin K → ℝ) (pc : ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointIndependentChannelEstimateCov τc ρ pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointIndependentChannelEstimateCov τc ρ pc)) P)
    (m : Fin M) (k : Fin K) :
    ∫ ω, ‖gHat m k ω‖ ^ 2 ∂P = mmseEstimateVar τc pc (ρ m k) := by
  rw [integral_norm_sq_estimate_of_hasLaw_joint hC hjoint m k]
  simp only [jointIndependentChannelEstimateCov_inr_inr, ↓reduceIte, Complex.ofReal_re]

/-- Closed-form desired signal gain $\mathcal{D}_k = \sqrt{p_d} \sum_{m=1}^M \eta_{m,k}^{1/2}
\gamma_{m,k}$ under `jointIndependentChannelEstimateCov`. -/
theorem desiredSignalGain_eq_of_independentJointLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ} (τc : ℕ) (ρ : Fin M → Fin K → ℝ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointIndependentChannelEstimateCov τc ρ pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointIndependentChannelEstimateCov τc ρ pc)) P)
    (k : Fin K) :
    desiredSignalGain P pd η g gHat k =
      ((Real.sqrt pd * ∑ m : Fin M, Real.sqrt (η m k) * mmseEstimateVar τc pc (ρ m k) : ℝ) :
        ℂ) := by
  have : IsProbabilityMeasure P := hjoint.isProbabilityMeasure
  rw [desiredSignalGain_apply]
  have hint : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω ↦ (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) P := fun m _ ↦ by
    simpa [mul_assoc] using
      ((memLp_mul_star_of_hasLaw_joint hjoint m k m k).integrable one_le_two).const_mul
        (Real.sqrt (η m k) : ℂ)
  rw [integral_finsetSum Finset.univ hint]
  simp only [mul_assoc, integral_const_mul, integral_mul_star_of_hasLaw_joint hC hjoint,
    jointIndependentChannelEstimateCov_inl_inr, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sum]

/-- Squared desired signal power $\|\mathcal{D}_k\|^2 = p_d (\sum_{m=1}^M \eta_{m,k}^{1/2}
\gamma_{m,k})^2$ under `jointIndependentChannelEstimateCov`. -/
theorem norm_sq_desiredSignalGain_eq_of_independentJointLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ} (τc : ℕ) (ρ : Fin M → Fin K → ℝ) (pc : ℝ) {pd : ℝ} (hpd : 0 ≤ pd)
    (η : Fin M → Fin K → ℝ) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointIndependentChannelEstimateCov τc ρ pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointIndependentChannelEstimateCov τc ρ pc)) P)
    (k : Fin K) :
    ‖desiredSignalGain P pd η g gHat k‖ ^ 2 =
      pd * (∑ m : Fin M, Real.sqrt (η m k) * mmseEstimateVar τc pc (ρ m k)) ^ 2 := by
  rw [desiredSignalGain_eq_of_independentJointLaw τc ρ pc pd η hC hjoint k,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hpd]

/-- Closed-form beamforming uncertainty variance
$\mathbb{E}[\|\mathcal{B}_k\|^2] = p_d \sum_{m=1}^M \eta_{m,k} \gamma_{m,k} \rho_{m,k}$ under
`jointIndependentChannelEstimateCov`. -/
theorem integral_norm_sq_beamformingUncertainty_eq_of_independentJointLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ} (τc : ℕ)
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) {pd : ℝ} (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointIndependentChannelEstimateCov τc ρ pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointIndependentChannelEstimateCov τc ρ pc)) P)
    (k : Fin K) :
    ∫ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 ∂P =
      pd * ∑ m : Fin M, η m k * mmseEstimateVar τc pc (ρ m k) * ρ m k := by
  rw [integral_norm_sq_beamformingUncertainty_of_hasLaw_joint hC hpd η hjoint k,
    eval_jointIndependentCov_quad τc ρ pc pd hη k k]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Closed-form multi-user interference power
$\mathbb{E}[\|\mathcal{U}_{kk'}\|^2] = p_d \sum_{m=1}^M \eta_{m,k'} \rho_{m,k} \gamma_{m,k'}$ for
$k' \ne k$ under `jointIndependentChannelEstimateCov`. -/
theorem integral_norm_sq_multiUserInterference_eq_of_independentJointLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ} (τc : ℕ)
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) {pd : ℝ} (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointIndependentChannelEstimateCov τc ρ pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointIndependentChannelEstimateCov τc ρ pc)) P)
    (k k' : Fin K) (hk' : k' ≠ k) :
    ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P =
      pd * ∑ m : Fin M, η m k' * ρ m k * mmseEstimateVar τc pc (ρ m k') := by
  rw [integral_norm_sq_multiUserInterference_of_hasLaw_joint hC hpd η hjoint k k' fun m ↦ by
      have hne : (m, k) ≠ (m, k') := fun h ↦ hk' (congrArg Prod.snd h).symm
      simp [jointIndependentChannelEstimateCov_inl_inr, hne],
    eval_jointIndependentCov_quad τc ρ pc pd hη k k']

/-- Combined sum
$\mathbb{E}[\|\mathcal{B}_k\|^2] + \sum_{k' \ne k} \mathbb{E}[\|\mathcal{U}_{kk'}\|^2] =
p_d \sum_{k'=1}^K \sum_{m=1}^M \eta_{m,k'} \gamma_{m,k'} \rho_{m,k}$ under
`jointIndependentChannelEstimateCov`. -/
theorem sum_beamforming_and_interference_eq_of_independentJointLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ} (τc : ℕ)
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) {pd : ℝ} (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointIndependentChannelEstimateCov τc ρ pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointIndependentChannelEstimateCov τc ρ pc)) P)
    (k : Fin K) :
    (∫ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 ∂P) +
        (∑ k' ∈ Finset.univ.erase k, ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P) =
      pd * ∑ k' : Fin K, ∑ m : Fin M, η m k' * mmseEstimateVar τc pc (ρ m k') * ρ m k := by
  let D : Fin K → ℝ := fun k' ↦ ∑ m : Fin M, η m k' * mmseEstimateVar τc pc (ρ m k') * ρ m k
  rw [integral_norm_sq_beamformingUncertainty_eq_of_independentJointLaw τc ρ pc hpd hη hC hjoint k]
  have hU : (∑ k' ∈ Finset.univ.erase k, ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P) =
      ∑ k' ∈ Finset.univ.erase k, pd * D k' := by
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    rw [integral_norm_sq_multiUserInterference_eq_of_independentJointLaw τc ρ pc hpd hη hC hjoint
      k k' (Finset.ne_of_mem_erase hk')]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hU, ← Finset.mul_sum, ← mul_add]
  change pd * (D k + ∑ k' ∈ Finset.univ.erase k, D k') = pd * ∑ k' : Fin K, D k'
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ k)]

end Papers.arxiv_2105_02986
