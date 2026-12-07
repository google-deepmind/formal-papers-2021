module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2112_11512.UniformPhaseAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Persistent Additive Jensen Gap under Uniform Phase Errors ($\epsilon_t = 0$)

Formalization under standard Lean axioms of the persistent positive additive Jensen gap
$R_t^* - R_t \ge 1/2400$ for large $N$ when phase errors are uniformly distributed over
$[-\pi, \pi)$ ($\epsilon_t = 0$), complementing `UniformPhaseAsymptotics.lean` and
`UniformPhaseRateEquivalence.lean`.

## Main declarations

* `remark6_uniformPhase_twoUserLaw_additive_gap_not_tendsto_zero`,
  `remark6_uniformPhase_uncorrTwoUserLaw_additive_gap_not_tendsto_zero`,
  `remark6_uniformPhase_twoUserProcessLaw_additive_gap_not_tendsto_zero`,
  `remark6_uniformPhase_uncorrTwoUserProcessLaw_additive_gap_not_tendsto_zero`:
  persistent additive Jensen gap $R_t^* - R_t \ge 1 / 2400 \not\to 0$ across all four laws.

## Source correspondence

* `irs.tex`: Section IV-C Remark 6 (`\label{rem7}`, line 657) and
  Appendix F (`\label{asy_con}`, lines 1092–1108).

## Formalization Notes

* See `UniformPhaseRateEquivalence.lean` and `README.md` (`## Formalization Notes`): while the
  additive gap $R_t^* - R_t$ remains strictly bounded below by $1/2400$, the ratio equivalence
  $R_t \sim R_t^*$ claimed false in Remark 6 actually still holds.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Filter Set
open scoped Topology Real Matrix ComplexConjugate ComplexOrder NNReal ENNReal

namespace Papers.arxiv_2112_11512
open TauCeti.Probability
open scoped Papers.arxiv_2112_11512

private theorem mul_measureReal_le_integral_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ)
    (hf_nn : ∀ ω, 0 ≤ f ω) {E : Set Ω} (hEm : MeasurableSet E) {c : ℝ}
    (hc : ∀ ω ∈ E, c ≤ f ω) : c * μ.real E ≤ ∫ ω, f ω ∂μ := by
  have hi : ∫ ω, E.indicator (fun _ ↦ c) ω ∂μ = c * μ.real E := by
    rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hi]
  exact integral_mono ((integrable_const c).indicator hEm) hf_int fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [hω, hc, hf_nn]

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have h1x : 1 ≤ Real.exp (2 * x) * (1 - x) := by
    nlinarith [Real.add_one_le_exp (2 * x)]
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀' hpos).mpr h1x

private theorem integral_exp_neg_forty_sq_gaussianReal :
    ∫ w : ℝ, Real.exp (-40 * w ^ 2) ∂gaussianReal 0 1 = 1 / 9 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hrew : (fun w : ℝ ↦ gaussianPDFReal 0 1 w • Real.exp (-40 * w ^ 2)) =
      fun w ↦ (1 / 9 : ℝ) * gaussianPDFReal 0 (1 / 81 : ℝ≥0) w := by
    ext w; simp only [gaussianPDFReal_def, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat,
      sub_zero, smul_eq_mul]
    have hsq : Real.sqrt (2 * Real.pi * (1 / 81 : ℝ)) = Real.sqrt (2 * Real.pi) / 9 := by
      rw [Real.sqrt_mul (by positivity), show (1 / 81 : ℝ) = (1 / 9) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]; ring
    rw [mul_one, mul_one, hsq, inv_div]
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) * Real.exp (-40 * w ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / (2 * (1 / 81 : ℝ))) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hmul]; ring
  rw [hrew, integral_const_mul, integral_gaussianPDFReal_eq_one 0 (by norm_num), mul_one]

private theorem measureReal_box_compl_gaussianReal_le :
    ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)).real
      (Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5)ᶜ ≤ 4 * Real.exp (-25 / 2) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  have htail (t : ℝ) (ht : t = 5 ∨ t = -5) :
      γ₁.real {x : ℝ | 25 ≤ t * x} ≤ Real.exp (-25 / 2) := by
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := γ₁)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t) (Real.exp 25)
    have hsub : {x : ℝ | 25 ≤ t * x} ⊆ {x : ℝ | Real.exp 25 ≤ Real.exp (t * x)} :=
      fun _ hx ↦ Real.exp_le_exp.mpr hx
    have hmgf : ∫ x : ℝ, Real.exp (t * x) ∂γ₁ = Real.exp (25 / 2) := by
      change mgf id γ₁ t = _; rw [mgf_id_gaussianReal]; rcases ht with rfl | rfl <;> norm_num
    have hle := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hm
    rw [hmgf] at hle
    exact (le_div_iff₀' (Real.exp_pos 25)).mpr hle |>.trans_eq (by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring)
  have h1d : γ₁.real (Icc (-5 : ℝ) 5)ᶜ ≤ 2 * Real.exp (-25 / 2) := by
    have hsub : (Icc (-5 : ℝ) 5)ᶜ ⊆ {x : ℝ | 25 ≤ 5 * x} ∪ {x : ℝ | 25 ≤ -5 * x} := by
      intro x hx; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · exact .inr (show 25 ≤ -5 * x by linarith)
      · exact .inl (show 25 ≤ 5 * x by linarith)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
      linarith [htail 5 (.inl rfl), htail (-5) (.inr rfl)]))
  have hsub2 : (Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5)ᶜ ⊆
      ((Icc (-5 : ℝ) 5)ᶜ ×ˢ univ) ∪ (univ ×ˢ (Icc (-5 : ℝ) 5)ᶜ) := by
    intro w hw; simp only [mem_compl_iff, mem_prod, not_and_or] at hw ⊢
    rcases hw with h1 | h2
    · exact .inl ⟨h1, mem_univ _⟩
    · exact .inr ⟨mem_univ _, h2⟩
  refine (measureReal_mono hsub2).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, one_mul]; linarith

private theorem integral_linear_cos_sin_sq_uniform (a b : ℝ) :
    ∫ θ, (a * Real.cos θ + b * Real.sin θ) ^ 2 ∂uniformSinglePhaseMeasure =
      (a ^ 2 + b ^ 2) / 2 := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ θ, |f θ| ≤ 1) (c : ℝ) :
      Integrable (fun θ ↦ c * f θ) uniformSinglePhaseMeasure :=
    (Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ ↦
      (Real.norm_eq_abs _).trans_le (hb θ))).const_mul c
  have h1 := hi (fun θ ↦ Real.cos θ ^ 2) (by fun_prop) (fun θ ↦ by
    rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one θ) (a ^ 2)
  have h2 := hi (fun θ ↦ Real.cos θ * Real.sin θ) (by fun_prop) (fun θ ↦ by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)) (2 * a * b)
  have h3 := hi (fun θ ↦ Real.sin θ ^ 2) (by fun_prop) (fun θ ↦ by
    rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one θ) (b ^ 2)
  have h23 : Integrable (fun θ ↦ 2 * a * b * (Real.cos θ * Real.sin θ) + b ^ 2 * Real.sin θ ^ 2)
      uniformSinglePhaseMeasure := h2.add h3
  have hrew : (fun θ : ℝ ↦ (a * Real.cos θ + b * Real.sin θ) ^ 2) = fun θ ↦
      a ^ 2 * Real.cos θ ^ 2 + (2 * a * b * (Real.cos θ * Real.sin θ) + b ^ 2 * Real.sin θ ^ 2) :=
    funext fun θ ↦ by ring
  rw [hrew, integral_add h1 h23, integral_add h2 h3, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_cos_sq_uniformSinglePhaseMeasure,
    integral_sin_sq_uniformSinglePhaseMeasure, integral_cos_mul_sin_uniformSinglePhaseMeasure]
  ring

private theorem singleUser_uniform_laplace_lower_bound {N : ℕ} (hN : 4000000 ≤ N)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) :
    (1 / 400 : ℝ) ≤ ∫ p : SingleUserSample N,
      Real.exp (-(20 / (N : ℝ)) * compositeGain p.1 p.2.1 p.2.2)
      ∂singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N) := by
  let μ_G := properComplexGaussianMeasure 0 C; let ν := phaseVecLaw uniformSinglePhaseMeasure N
  let s : ℝ := 20 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hint_exp : Integrable (fun p : SingleUserSample N ↦
      Real.exp (-s * compositeGain p.1 p.2.1 p.2.2)) (singleUserGaussianLaw C C ν) :=
    Integrable.of_bound
      (by simp_rw [compositeGain_def]; fun_prop : Continuous _).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (compositeGain_nonneg _ _ _))
  have hmp := mp_singleUser_prodAssoc C ν
  have hint_exp' : Integrable (fun q : ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ↦
      Real.exp (-s * compositeGain q.1.1 q.1.2 q.2)) ((μ_G.prod μ_G).prod ν) :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.prodAssoc :
        ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ≃ᵐ SingleUserSample N).measurableEmbedding).mpr
      hint_exp
  rw [← hmp.integral_comp']
  change (1 / 400 : ℝ) ≤ ∫ q : ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ),
    Real.exp (-s * compositeGain q.1.1 q.1.2 q.2) ∂((μ_G.prod μ_G).prod ν)
  rw [integral_prod _ hint_exp']
  let E_N : Set ((Fin N → ℂ) × (Fin N → ℂ)) :=
    {q | ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2 ≤ 2 * (N : ℝ) ∧
      ∀ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 4 ≤ (N : ℝ)}
  have hEm : MeasurableSet E_N := by
    rw [show E_N = {q | ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2 ≤ 2 * (N : ℝ)} ∩
        ⋂ n : Fin N, {q | (‖q.1 n‖ * ‖q.2 n‖) ^ 4 ≤ (N : ℝ)} by ext q; simp [E_N]]
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet.inter
      (MeasurableSet.iInter fun n ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet)
  have hsqrtN : 2000 ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by norm_num : 2000 ^ 2 ≤ 4000000).trans hN)
  have hprobE : 1 / 4 ≤ (μ_G.prod μ_G).real E_N := by
    have hint_a2 (n : Fin N) : Integrable (fun q : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (‖q.1 n‖ * ‖q.2 n‖) ^ 2) (μ_G.prod μ_G) := by
      have hg := integrable_norm_pow_properComplexGaussianMeasure C n (p := 2) (by norm_num)
      simpa [mul_pow] using hg.mul_prod hg
    have hmean_sum2 : ∫ q : (Fin N → ℂ) × (Fin N → ℂ),
        ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2 ∂(μ_G.prod μ_G) = (N : ℝ) := by
      rw [integral_finsetSum Finset.univ fun n _ ↦ hint_a2 n]
      have h1n (n : Fin N) : ∫ q : (Fin N → ℂ) × (Fin N → ℂ), (‖q.1 n‖ * ‖q.2 n‖) ^ 2
          ∂(μ_G.prod μ_G) = 1 := by
        simp_rw [mul_pow, integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u n‖ ^ 2)
          (g := fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2)]
        have hd := prop1_envelope_corr_diag hC n (hdiag n)
        simp_rw [sq] at hd ⊢; rw [hd, mul_one]
      simp_rw [h1n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hmarkov1 : (μ_G.prod μ_G).real {q | 2 * (N : ℝ) ≤ ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2} ≤
        1 / 2 := by
      have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _) (integrable_finsetSum Finset.univ fun n _ ↦ hint_a2 n) (2 * (N : ℝ))
      rw [hmean_sum2] at hm
      exact (le_div_iff₀' (by positivity : 0 < 2 * (N : ℝ))).mpr hm |>.trans_eq (by
        field_simp [hN_pos.ne'])
    have hmarkov2 : (μ_G.prod μ_G).real (⋃ n : Fin N, {q | (N : ℝ) ≤ (‖q.1 n‖ * ‖q.2 n‖) ^ 4}) ≤
        36 / 2000 := by
      have hint_a6 (n : Fin N) : Integrable (fun q : (Fin N → ℂ) × (Fin N → ℂ) ↦
          (‖q.1 n‖ * ‖q.2 n‖) ^ 6) (μ_G.prod μ_G) := by
        have hg := integrable_norm_pow_properComplexGaussianMeasure C n (p := 6) (by norm_num)
        simpa [mul_pow] using hg.mul_prod hg
      have h6 (n : Fin N) : ∫ q : (Fin N → ℂ) × (Fin N → ℂ), (‖q.1 n‖ * ‖q.2 n‖) ^ 6
          ∂(μ_G.prod μ_G) = 36 := by
        simp_rw [mul_pow, integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u n‖ ^ 6)
          (g := fun h : Fin N → ℂ ↦ ‖h n‖ ^ 6)]
        dsimp only [μ_G]
        rw [integral_norm_pow_six_properComplexGaussianMeasure hC hdiag n]; norm_num
      have hterm (n : Fin N) : (μ_G.prod μ_G).real {q | (N : ℝ) ≤ (‖q.1 n‖ * ‖q.2 n‖) ^ 4} ≤
          36 / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
        have hsub : {q : (Fin N → ℂ) × (Fin N → ℂ) | (N : ℝ) ≤ (‖q.1 n‖ * ‖q.2 n‖) ^ 4} ⊆
            {q | (N : ℝ) * Real.sqrt (N : ℝ) ≤ (‖q.1 n‖ * ‖q.2 n‖) ^ 6} := by
          intro q hq; dsimp only [mem_ofPred_eq] at hq ⊢
          have hsq_le : Real.sqrt (N : ℝ) ≤ (‖q.1 n‖ * ‖q.2 n‖) ^ 2 := by
            nlinarith [Real.sq_sqrt hN_pos.le, sq_nonneg (‖q.1 n‖ * ‖q.2 n‖)]
          calc (N : ℝ) * Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) ^ 3 := by
                rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hN_pos.le]
            _ ≤ ((‖q.1 n‖ * ‖q.2 n‖) ^ 2) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 3
            _ = (‖q.1 n‖ * ‖q.2 n‖) ^ 6 := by ring
        have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ by positivity)
          (hint_a6 n) ((N : ℝ) * Real.sqrt (N : ℝ))
        rw [h6 n] at hm
        exact (measureReal_mono hsub).trans ((le_div_iff₀' (by positivity)).mpr hm)
      refine (measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum fun n _ ↦ hterm n).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (N : ℝ) * (36 / ((N : ℝ) * Real.sqrt (N : ℝ))) = 36 / Real.sqrt (N : ℝ) by
          field_simp [hN_pos.ne']]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrtN
    have hcompl : E_Nᶜ ⊆ {q | 2 * (N : ℝ) ≤ ∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2} ∪
        ⋃ n : Fin N, {q | (N : ℝ) ≤ (‖q.1 n‖ * ‖q.2 n‖) ^ 4} := by
      intro q hq
      simp only [E_N, mem_compl_iff, mem_ofPred_eq, not_and_or, not_forall, not_le] at hq
      rcases hq with h1 | ⟨n, hn⟩
      · exact .inl h1.le
      · exact .inr (mem_iUnion.mpr ⟨n, hn.le⟩)
    have hE_c : (μ_G.prod μ_G).real E_Nᶜ ≤ 3 / 4 :=
      (measureReal_mono hcompl).trans ((measureReal_union_le _ _).trans (by linarith))
    rw [measureReal_compl hEm, probReal_univ] at hE_c; linarith
  have hinner_ge (q : (Fin N → ℂ) × (Fin N → ℂ)) (hq : q ∈ E_N) :
      (1 / 100 : ℝ) ≤ ∫ φ, Real.exp (-s * compositeGain q.1 q.2 φ) ∂ν := by
    rw [integral_exp_neg_mul_compositeGain_phaseVecLaw_uniform q.1 q.2 hs]
    let γ₁ : Measure ℝ := gaussianReal 0 1; let γ := γ₁.prod γ₁
    let B : Set (ℝ × ℝ) := Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5
    have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    let I_n : Fin N → ℝ × ℝ → ℝ := fun n w ↦ ∫ θ,
      Real.cos (Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ * (w.1 * Real.cos θ + w.2 * Real.sin θ))
      ∂uniformSinglePhaseMeasure
    let g : ℝ × ℝ → ℝ := fun w ↦ ∏ n : Fin N, I_n n w
    have hIn_bd (n : Fin N) (w : ℝ × ℝ) : |I_n n w| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (.of_forall fun _ ↦
          by simpa using Real.abs_cos_le_one _))
        (integrable_const 1) fun _ ↦ by simpa using Real.abs_cos_le_one _).trans (by simp))
    have hg_bd (w : ℝ × ℝ) : |g w| ≤ 1 := by
      dsimp [g]; rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun n _ ↦ hIn_bd n w
    have hg_meas : AEStronglyMeasurable g γ :=
      Finset.aestronglyMeasurable_fun_prod Finset.univ fun n _ ↦ by
        have hc : Continuous fun p : (ℝ × ℝ) × ℝ ↦
            Real.cos (Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ *
              (p.1.1 * Real.cos p.2 + p.1.2 * Real.sin p.2)) := by fun_prop
        exact hc.aestronglyMeasurable.integral_prod_right'
    have hg_int : Integrable g γ :=
      Integrable.of_bound hg_meas 1 (.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hg_bd w))
    have hB_le (w : ℝ × ℝ) (hw : w ∈ B) :
        Real.exp (-40 * w.1 ^ 2) * Real.exp (-40 * w.2 ^ 2) ≤ g w := by
      let x : Fin N → ℝ := fun n ↦
        (10 / (N : ℝ)) * (‖q.1 n‖ * ‖q.2 n‖) ^ 2 * (w.1 ^ 2 + w.2 ^ 2)
      have hterm (n : Fin N) : Real.exp (-2 * x n) ≤ I_n n w := by
        have hcos_int : Integrable (fun θ ↦ Real.cos (Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ *
            (w.1 * Real.cos θ + w.2 * Real.sin θ))) uniformSinglePhaseMeasure :=
          Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
            (.of_forall fun _ ↦ by simpa using Real.abs_cos_le_one _)
        have hsq_cont : Continuous fun θ : ℝ ↦ (Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ *
            (w.1 * Real.cos θ + w.2 * Real.sin θ)) ^ 2 / 2 := by fun_prop
        have hsq_int : Integrable (fun θ ↦ 1 - (Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ *
            (w.1 * Real.cos θ + w.2 * Real.sin θ)) ^ 2 / 2) uniformSinglePhaseMeasure :=
          (integrable_const 1).sub (Integrable.of_bound hsq_cont.aestronglyMeasurable
            ((Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ * (|w.1| + |w.2|)) ^ 2 / 2)
            (Filter.Eventually.of_forall fun θ ↦ by
              rw [Real.norm_of_nonneg (by positivity), div_le_div_iff_of_pos_right two_pos,
                sq_le_sq, abs_of_nonneg (a := Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ *
                  (|w.1| + |w.2|)) (by positivity)]
              have h1 : |w.1 * Real.cos θ + w.2 * Real.sin θ| ≤ |w.1| + |w.2| := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul]
                exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
                  (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
              calc |Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ * (w.1 * Real.cos θ + w.2 * Real.sin θ)|
                  = Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ * |w.1 * Real.cos θ + w.2 * Real.sin θ| :=
                    by rw [abs_mul, abs_of_nonneg (by positivity)]
                _ ≤ Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ * (|w.1| + |w.2|) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)))
        have hlow : 1 - x n ≤ I_n n w := by
          have hm := integral_mono hsq_int hcos_int fun _ ↦ Real.one_sub_sq_div_two_le_cos
          refine (le_of_eq ?_).trans hm
          have hrew : (fun θ : ℝ ↦ 1 - (Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ *
              (w.1 * Real.cos θ + w.2 * Real.sin θ)) ^ 2 / 2) = fun θ ↦
              1 - ((20 / (N : ℝ)) * (‖q.1 n‖ * ‖q.2 n‖) ^ 2) *
                (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2 := by
            ext θ; rw [show (Real.sqrt (2 * s) * ‖q.1 n‖ * ‖q.2 n‖ *
                (w.1 * Real.cos θ + w.2 * Real.sin θ)) ^ 2 / 2 =
                ((Real.sqrt (2 * s)) ^ 2 / 2) * (‖q.1 n‖ * ‖q.2 n‖) ^ 2 *
                  (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2 by ring,
              Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]; dsimp [s]; ring
          have hlin_sq_cont : Continuous fun θ : ℝ ↦
              (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2 := by fun_prop
          have hlin_sq_int : Integrable (fun θ : ℝ ↦
              ((20 / (N : ℝ)) * (‖q.1 n‖ * ‖q.2 n‖) ^ 2) *
                (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2) uniformSinglePhaseMeasure :=
            (Integrable.of_bound hlin_sq_cont.aestronglyMeasurable
              ((|w.1| + |w.2|) ^ 2) (Filter.Eventually.of_forall fun θ ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq,
                  abs_of_nonneg (a := |w.1| + |w.2|) (by positivity)]
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul]
                exact add_le_add
                  (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
                  (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))).const_mul _
          rw [hrew, integral_sub (integrable_const 1) hlin_sq_int, integral_const, probReal_univ,
            one_smul, integral_const_mul, integral_linear_cos_sin_sq_uniform]
          dsimp [x]; ring
        have hx_nn : 0 ≤ x n := by dsimp [x]; positivity
        have hx_le : x n ≤ 1 / 2 := by
          have ha_sq : (‖q.1 n‖ * ‖q.2 n‖) ^ 2 ≤ Real.sqrt (N : ℝ) := by
            have := hq.2 n; nlinarith [Real.sq_sqrt hN_pos.le, sq_nonneg (‖q.1 n‖ * ‖q.2 n‖)]
          have hw_sq : w.1 ^ 2 + w.2 ^ 2 ≤ 50 := by
            have ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hw; nlinarith
          have h1 : x n ≤ (10 / (N : ℝ)) * Real.sqrt (N : ℝ) * 50 := by
            dsimp [x]; exact mul_le_mul (mul_le_mul_of_nonneg_left ha_sq (by positivity)) hw_sq
              (by positivity) (by positivity)
          have h2 : (10 / (N : ℝ)) * Real.sqrt (N : ℝ) * 50 = 500 / Real.sqrt (N : ℝ) := by
            have hsr : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
            rw [eq_div_iff hsr]
            calc (10 / (N : ℝ)) * Real.sqrt (N : ℝ) * 50 * Real.sqrt (N : ℝ)
                = 500 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / (N : ℝ) := by ring
              _ = 500 * (N : ℝ) / (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
              _ = 500 := by field_simp [hN_pos.ne']
          have h3 : 500 / Real.sqrt (N : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)]; linarith
          linarith
        exact (exp_neg_two_mul_le_one_sub hx_nn hx_le).trans hlow
      have hprod_le : ∏ n : Fin N, Real.exp (-2 * x n) ≤ g w :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun n _ ↦ hterm n
      refine le_trans ?_ hprod_le
      rw [← Real.exp_sum, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsum_x : -2 * ∑ n : Fin N, x n =
          (-20 * ((∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2) / (N : ℝ))) * (w.1 ^ 2 + w.2 ^ 2) := by
        dsimp [x]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [← Finset.mul_sum, hsum_x]
      have havg : (∑ n : Fin N, (‖q.1 n‖ * ‖q.2 n‖) ^ 2) / (N : ℝ) ≤ 2 :=
        (div_le_iff₀ hN_pos).mpr (by linarith [hq.1])
      nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have hint_g1 : Integrable (fun x : ℝ ↦ Real.exp (-40 * x ^ 2)) γ₁ :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith [sq_nonneg x])
    have hint_g2 : Integrable (fun w : ℝ × ℝ ↦ Real.exp (-40 * w.1 ^ 2) * Real.exp (-40 * w.2 ^ 2))
        γ := hint_g1.mul_prod hint_g1
    have hmono := integral_mono (hint_g2.sub ((integrable_const (2 : ℝ)).indicator hBm.compl))
      hg_int fun w ↦ by
        dsimp only [Pi.sub_apply]
        by_cases hw : w ∈ B
        · rw [Set.indicator_of_notMem (notMem_compl_iff.mpr hw), sub_zero]; exact hB_le w hw
        · rw [Set.indicator_of_mem (mem_compl hw)]
          have h1 : Real.exp (-40 * w.1 ^ 2) * Real.exp (-40 * w.2 ^ 2) ≤ 1 := by
            have ha : Real.exp (-40 * w.1 ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w.1])
            have hb : Real.exp (-40 * w.2 ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w.2])
            nlinarith [Real.exp_pos (-40 * w.1 ^ 2), Real.exp_pos (-40 * w.2 ^ 2)]
          linarith [(abs_le.mp (hg_bd w)).1]
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub hint_g2 ((integrable_const (2 : ℝ)).indicator hBm.compl),
      integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-40 * x ^ 2))
        (g := fun y : ℝ ↦ Real.exp (-40 * y ^ 2)),
      integral_exp_neg_forty_sq_gaussianReal, integral_indicator hBm.compl, setIntegral_const,
      smul_eq_mul] at hmono
    have hexp_tail : Real.exp (-25 / 2) ≤ 1 / 4096 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he12 : (4096 : ℝ) ≤ Real.exp 12 := by
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact (by norm_num : (4096 : ℝ) ≤ 2 ^ 12).trans (pow_le_pow_left₀ zero_le_two he2 12)
      refine (Real.exp_le_exp.mpr (by norm_num : (-25 / 2 : ℝ) ≤ -12)).trans ?_
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) he12
    linarith [measureReal_box_compl_gaussianReal_le]
  exact ((mul_measureReal_le_integral_of_nonneg hint_exp'.integral_prod_left
    (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) hEm hinner_ge).trans'
    (by nlinarith))

private theorem singleUser_uniform_additive_gap_ge {N : ℕ} (hN : 4000000 ≤ N)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1)
    {gamma_0 q_t eta_t α : ℝ} (hc : 100 ≤ gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * (N : ℝ)) :
    1 / 2400 ≤ Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * (N : ℝ)) -
      rateT (singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N))
        gamma_0 q_t eta_t α (fun p ↦ compositeGain p.1 p.2.1 p.2.2) := by
  let μ := singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N)
  let H : SingleUserSample N → ℝ := fun p ↦ compositeGain p.1 p.2.1 p.2.2
  let c : ℝ := gamma_0 * q_t ^ 2 * eta_t * α ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by nlinarith
  let A : Set (SingleUserSample N) := {p | H p ≤ (N : ℝ) / 2}
  have hAm : MeasurableSet A :=
    (isClosed_le (by simp_rw [H, compositeGain_def]; fun_prop) continuous_const).measurableSet
  have hprobA : 1 / 600 ≤ μ.real A := by
    have hlap := singleUser_uniform_laplace_lower_bound hN hC hdiag
    have hexp10 : Real.exp (-10) ≤ 1 / 20000 := by
      have he1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
        have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
      have he10 : (20000 : ℝ) ≤ Real.exp 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact (by norm_num : (20000 : ℝ) ≤ (65 / 24 : ℝ) ^ 10).trans
          (pow_le_pow_left₀ (by norm_num) he1 10)
      rw [show (-10 : ℝ) = -(10 : ℝ) by norm_num, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) he10
    have hint_e : Integrable (fun p ↦ Real.exp (-(20 / (N : ℝ)) * H p)) μ :=
      Integrable.of_bound
        (by simp_rw [H, compositeGain_def]; fun_prop : Continuous _).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
            (compositeGain_nonneg _ _ _))
    have hdom := integral_mono hint_e
      (((integrable_const (1 : ℝ)).indicator hAm).add
        ((integrable_const (Real.exp (-10))).indicator hAm.compl)) fun p ↦ by
      dsimp only [Pi.add_apply]
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (notMem_compl_iff.mpr hp), add_zero,
          Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
          (compositeGain_nonneg _ _ _)
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (mem_compl hp), zero_add,
          Real.exp_le_exp]
        have hgt : (N : ℝ) / 2 < H p := lt_of_not_ge hp
        have : -(20 / (N : ℝ)) * H p ≤ -(20 / (N : ℝ)) * ((N : ℝ) / 2) :=
          mul_le_mul_of_nonpos_left hgt.le (neg_nonpos.mpr (by positivity))
        linarith [show -(20 / (N : ℝ)) * ((N : ℝ) / 2) = -10 by field_simp [hN_pos.ne']; ring]
    simp only [Pi.add_apply] at hdom
    rw [integral_add ((integrable_const (1 : ℝ)).indicator hAm)
        ((integrable_const (Real.exp (-10))).indicator hAm.compl),
      integral_indicator hAm, integral_indicator hAm.compl, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, mul_one, measureReal_compl hAm, probReal_univ] at hdom
    nlinarith [measureReal_nonneg (μ := μ) (s := A)]
  have hlog2_lo : 69 / 100 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt two_pos]
    have hb := Real.exp_bound' (x := (69 / 100 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  have hlog2_hi : Real.log 2 < 7 / 10 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    have hs := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have hH_int : Integrable H μ := integrable_compositeGain_properComplexGaussianMeasure C C _
  have hH_mean : ∫ p, H p ∂μ = (N : ℝ) := integral_compositeGain_singleUser_uniform hC hdiag
  have hH_nn : ∀ᵐ p ∂μ, 0 ≤ H p :=
    Filter.Eventually.of_forall fun p ↦ compositeGain_nonneg p.1 p.2.1 p.2.2
  have hlog_int : Integrable (fun p ↦ Real.logb 2 (1 + c * H p)) μ :=
    integrable_logb_one_add hc_pos.le hH_int hH_nn
  let k_slope : ℝ := c / ((1 + c * (N : ℝ)) * Real.log 2)
  let D : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + c * (N : ℝ)) + k_slope * (x - (N : ℝ)) -
    Real.logb 2 (1 + c * x)
  have hlin_int : Integrable (fun p ↦ k_slope * (H p - (N : ℝ))) μ :=
    (hH_int.sub (integrable_const (N : ℝ))).const_mul k_slope
  have htop_int : Integrable
      (fun p ↦ Real.logb 2 (1 + c * (N : ℝ)) + k_slope * (H p - (N : ℝ))) μ :=
    (integrable_const _).add hlin_int
  have hD_int : Integrable (fun p ↦ D (H p)) μ := htop_int.sub hlog_int
  have hD_eq : ∫ p, D (H p) ∂μ = Real.logb 2 (1 + c * (N : ℝ)) - rateT μ gamma_0 q_t eta_t α H := by
    dsimp only [D]
    rw [integral_sub htop_int hlog_int, integral_add (integrable_const _) hlin_int,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hH_int (integrable_const _), integral_const, probReal_univ, one_smul, hH_mean,
      sub_self, mul_zero, add_zero, rateT_def]
    simp_rw [postSNR_T_def]; rfl
  have hD_ge : ∀ p ∈ A, 1 / 4 ≤ D (H p) := by
    intro p hp
    have hHp_nn : 0 ≤ H p := compositeGain_nonneg p.1 p.2.1 p.2.2
    have hHp_le : H p ≤ (N : ℝ) / 2 := hp
    have hD_mono : D ((N : ℝ) / 2) ≤ D (H p) := by
      have ht := logb_one_add_le_tangent hc_pos.le (by positivity : 0 ≤ (N : ℝ) / 2) hHp_nn
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hk_le : k_slope ≤ c / ((1 + c * ((N : ℝ) / 2)) * Real.log 2) := by
        dsimp [k_slope]
        exact div_le_div_of_nonneg_left hc_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right (by nlinarith) hlog2_pos.le)
      have hmul_le : c / ((1 + c * ((N : ℝ) / 2)) * Real.log 2) * (H p - (N : ℝ) / 2) ≤
          k_slope * (H p - (N : ℝ) / 2) :=
        mul_le_mul_of_nonpos_right hk_le (by linarith)
      dsimp only [D]; linarith
    have hlog_diff : (Real.log 2 - 1 / (1 + c * (N : ℝ))) / Real.log 2 ≤
        Real.logb 2 (1 + c * (N : ℝ)) - Real.logb 2 (1 + c * ((N : ℝ) / 2)) := by
      have h1 : 0 < 1 + c * (N : ℝ) := by positivity
      have h2 : 0 < 1 + c * ((N : ℝ) / 2) := by positivity
      have hratio : (1 + c * (N : ℝ)) / (1 + c * ((N : ℝ) / 2)) =
          2 / (1 + 1 / (1 + c * (N : ℝ))) := by field_simp; ring
      have hlog_sub := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (1 + c * (N : ℝ)))
      have h3 : Real.log ((1 + c * (N : ℝ)) / (1 + c * ((N : ℝ) / 2))) =
          Real.log 2 - Real.log (1 + 1 / (1 + c * (N : ℝ))) := by
        rw [hratio, Real.log_div two_ne_zero (by positivity)]
      rw [Real.logb, Real.logb, ← sub_div, ← Real.log_div h1.ne' h2.ne', h3]
      exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le
    have hlin : -(1 / 2 : ℝ) / Real.log 2 ≤ k_slope * ((N : ℝ) / 2 - (N : ℝ)) := by
      have h2 : -(1 / 2 : ℝ) / Real.log 2 ≤
          -(c * (N : ℝ) / 2) / ((1 + c * (N : ℝ)) * Real.log 2) := by
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀
          (mul_pos (by positivity : 0 < 1 + c * (N : ℝ)) (Real.log_pos one_lt_two))
          (Real.log_pos one_lt_two)]
        nlinarith [Real.log_pos one_lt_two]
      linarith [show k_slope * ((N : ℝ) / 2 - (N : ℝ)) =
        -(c * (N : ℝ) / 2) / ((1 + c * (N : ℝ)) * Real.log 2) by dsimp [k_slope]; ring]
    have hinv_le : 1 / (1 + c * (N : ℝ)) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hnum_ge : (18 / 100 : ℝ) ≤ Real.log 2 - 1 / (1 + c * (N : ℝ)) - 1 / 2 := by linarith
    have hdiv_ge : (1 / 4 : ℝ) ≤ (Real.log 2 - 1 / (1 + c * (N : ℝ)) - 1 / 2) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos one_lt_two)]; linarith
    have heq_div : (Real.log 2 - 1 / (1 + c * (N : ℝ))) / Real.log 2 + -(1 / 2 : ℝ) / Real.log 2 =
        (Real.log 2 - 1 / (1 + c * (N : ℝ)) - 1 / 2) / Real.log 2 := by ring
    have hD_mid : 1 / 4 ≤ D ((N : ℝ) / 2) := by dsimp only [D]; linarith
    exact hD_mid.trans hD_mono
  have hgap := mul_measureReal_le_integral_of_nonneg hD_int
    (fun p ↦ sub_nonneg.mpr (logb_one_add_le_tangent hc_pos.le (Nat.cast_nonneg N)
      (compositeGain_nonneg p.1 p.2.1 p.2.2))) hAm hD_ge
  rw [hD_eq] at hgap; nlinarith

/-- **Remark 6**: on `twoUserLaw` at $\epsilon_t = 0$, the additive Jensen gap
$R_t^* - R_t$ remains bounded below by $1 / 2400$ for large $N(k)$ and does NOT converge to $0$. -/
theorem remark6_uniformPhase_twoUserLaw_additive_gap_not_tendsto_zero {ι : Type*} {F : Filter ι}
    [F.NeBot] {N_h N : ι → ℕ} {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_r] :
    ¬ Tendsto (fun k ↦
      rateTUpperBound gamma_0 q_t eta_t α 0
          (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k))) -
        rateT (twoUserLaw (N_h k) l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
          gamma_0 q_t eta_t α twoUserGainT) F (nhds 0) := by
  intro hlim
  let c : ℝ := gamma_0 * q_t ^ 2 * eta_t * α ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have h100 : ∀ᶠ k in F, 100 ≤ c * (N k : ℝ) :=
    (Tendsto.const_mul_atTop hc_pos (tendsto_natCast_atTop_atTop.comp hN)).eventually_ge_atTop 100
  obtain ⟨k, hk4, hk100, hklt⟩ :=
    ((hN.eventually_ge_atTop 4000000).and
      (h100.and (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2400))))).exists
  have hr_eq : rateT (twoUserLaw (N_h k) l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
      gamma_0 q_t eta_t α twoUserGainT =
      rateT (singleUserGaussianLaw (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
        (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
        (phaseVecLaw uniformSinglePhaseMeasure (N k))) gamma_0 q_t eta_t α
        (fun p ↦ compositeGain p.1 p.2.1 p.2.2) := by
    simp only [rateT_def, postSNR_T_def]
    exact twoUserLaw_eq_singleUser_integral (g := fun x ↦ Real.logb 2 (1 + c * x))
      (by simp only [Real.logb]; fun_prop)
  have hgap := singleUser_uniform_additive_gap_ge hk4
    (posSemidef_spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k)) (fun m ↦ by simp) hk100
  rw [← hr_eq, ← remark2_rateTUpperBound_uniformPhase gamma_0 q_t eta_t α
    (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k)))] at hgap
  linarith

/-- **Remark 6**: persistent additive Jensen gap on `uncorrTwoUserLaw` at
$\epsilon_t = 0$. -/
theorem remark6_uniformPhase_uncorrTwoUserLaw_additive_gap_not_tendsto_zero {ι : Type*}
    {F : Filter ι} [F.NeBot] {N : ι → ℕ} {gamma_0 q_t eta_t α : ℝ} (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_r] :
    ¬ Tendsto (fun k ↦
      rateTUpperBound gamma_0 q_t eta_t α 0 (uncorrEnvelopeCorrMatrix (N k)) -
        rateT (uncorrTwoUserLaw uniformSinglePhaseMeasure ν_r (N k))
          gamma_0 q_t eta_t α twoUserGainT) F (nhds 0) := by
  simpa only [uncorrTwoUserLaw_eq_twoUserLaw, uncorrEnvelopeCorrMatrix_def,
    ← spatialCorrMatrix_linear_halfWavelength_eq_one 1 0 zero_lt_one] using
    remark6_uniformPhase_twoUserLaw_additive_gap_not_tendsto_zero
      (N_h := fun _ ↦ 1) (l := 1) (w := 1 / 2) (l_0 := 0) (lam := 1) hN hg0 hqt het hα ν_r

/-- **Remark 6**: persistent additive Jensen gap on `twoUserProcessLaw` at
$\epsilon_t = 0$. -/
theorem remark6_uniformPhase_twoUserProcessLaw_additive_gap_not_tendsto_zero {ι : Type*}
    {F : Filter ι} [F.NeBot] {N_h : ℕ} {N : ι → ℕ} {l w l_0 lam gamma_0 q_t eta_t α : ℝ}
    (hN : Tendsto N F atTop) (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    ¬ Tendsto (fun k ↦
      rateTUpperBound gamma_0 q_t eta_t α 0
          (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam (N k))) -
        rateT (twoUserProcessLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r)
          gamma_0 q_t eta_t α
          (fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω))) F (nhds 0) := by
  have heq (k : ι) :
      rateT (twoUserProcessLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r)
        gamma_0 q_t eta_t α (fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω)) =
      rateT (twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT := by
    simp only [rateT_def, postSNR_T_def]
    refine integral_twoUserProcessPrefix_twoUser (ν_t := uniformSinglePhaseMeasure) (ν_r := ν_r)
      (f := fun ω : TwoUserSample (N k) ↦
        Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * twoUserGainT ω))
      (Measurable.aestronglyMeasurable ?_)
    have : Continuous (twoUserGainT (N := N k)) := by
      change Continuous (fun ω : TwoUserSample (N k) ↦ twoUserGainT ω)
      simp_rw [twoUserGainT_apply, compositeGain_def]; fun_prop
    have := this.measurable; simp only [Real.logb]; fun_prop
  simpa only [heq] using remark6_uniformPhase_twoUserLaw_additive_gap_not_tendsto_zero
    (N_h := fun _ ↦ N_h) hN hg0 hqt het hα ν_r

/-- **Remark 6**: persistent additive Jensen gap on `uncorrTwoUserProcessLaw` at
$\epsilon_t = 0$. -/
theorem remark6_uniformPhase_uncorrTwoUserProcessLaw_additive_gap_not_tendsto_zero {ι : Type*}
    {F : Filter ι} [F.NeBot] {N : ι → ℕ} {gamma_0 q_t eta_t α : ℝ} (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_r] :
    ¬ Tendsto (fun k ↦
      rateTUpperBound gamma_0 q_t eta_t α 0 (uncorrEnvelopeCorrMatrix (N k)) -
        rateT (uncorrTwoUserProcessLaw uniformSinglePhaseMeasure ν_r)
          gamma_0 q_t eta_t α
          (fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω))) F (nhds 0) := by
  have heq (k : ι) :
      rateT (uncorrTwoUserProcessLaw uniformSinglePhaseMeasure ν_r)
        gamma_0 q_t eta_t α (fun ω ↦ twoUserGainT (twoUserProcessPrefix (N k) ω)) =
      rateT (uncorrTwoUserLaw uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT := by
    simp only [rateT_def, postSNR_T_def]
    refine integral_twoUserProcessPrefix_uncorr (ν_t := uniformSinglePhaseMeasure) (ν_r := ν_r)
      (f := fun ω : TwoUserSample (N k) ↦
        Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * twoUserGainT ω))
      (Measurable.aestronglyMeasurable ?_)
    have : Continuous (twoUserGainT (N := N k)) := by
      change Continuous (fun ω : TwoUserSample (N k) ↦ twoUserGainT ω)
      simp_rw [twoUserGainT_apply, compositeGain_def]; fun_prop
    have := this.measurable; simp only [Real.logb]; fun_prop
  simpa only [heq] using
    remark6_uniformPhase_uncorrTwoUserLaw_additive_gap_not_tendsto_zero hN hg0 hqt het hα ν_r

end Papers.arxiv_2112_11512
