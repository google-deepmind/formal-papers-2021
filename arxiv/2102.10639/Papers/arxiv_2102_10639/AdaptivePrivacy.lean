module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Rezaei Aghdam, Ehsan Amid, Marija
   Furdek, Alexandre Graell i Amat, "Privacy-Preserving Wireless Federated Learning Exploiting
   Inherent Hardware Impairments", arXiv:2102.10639 (v2), https://arxiv.org/abs/2102.10639.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10639.PrivacyAnalysis

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Adaptive vs. Non-Adaptive Privacy Loss and Main $(\varepsilon, \delta)$-DP Theorems

This module formalizes the second half of Section III of Sina Rezaei Aghdam, Ehsan Amid, Marija
Furdek, and Alexandre Graell i Amat (`arXiv:2102.10639v2`), proving the exact Gaussian law of the
linear privacy-loss term in the deterministic case, refuting the intermediate symmetry step on the
adaptive random-threshold event while satisfying $s = \varepsilon - \nu/2 > 0$, and proving the
main unconditional $T$-round adaptive $(\varepsilon, \delta)$-differential privacy theorems for
both general local-gradient maps and concrete over-the-air distributed SGD.

## Main declarations

- `Papers.«arxiv-2102.10639».nonadaptive_linear_privacyLoss_law`,
  `nonadaptive_linear_privacyLoss_law_pi`, `adaptive_linear_term_not_symmetric_two_rounds`,
  `sgd_adaptive_linear_term_not_symmetric_two_rounds`: exact
  $\mathcal{N}(0, \sum_t \lVert v^{(t)} \rVert^2 / (\sigma^{(t)})^2)$ law in the non-adaptive case
  versus two-round adaptive counterexamples (both abstract and realized on `sgdLocalGradSeq` and
  `FadingUplinkChannel`) refuting the intermediate symmetry step on the random-threshold event
  while satisfying $s = \varepsilon - \nu/2 > 0$.
- `Papers.«arxiv-2102.10639».isFLDifferentiallyPrivate_of_balleWang`,
  `isFLDifferentiallyPrivate_of_privacyTailBoundedLe`,
  `isFLDifferentiallyPrivate_of_privacyTailBounded`,
  `nonadaptive_isFLDifferentiallyPrivate_of_privacyLoss_tail`: unconditional multi-round adaptive
  $(\varepsilon, \delta)$-DP theorems via sequential orthogonal-rotation Gaussian coupling, plus
  the non-adaptive $T$-round density-ratio derivation via
  `isApproxIndistinguishable_of_privacyLoss_tail` and
  `sum_log_roundGaussianDensity_ratio_eq_privacyLossSum`.
- `Papers.«arxiv-2102.10639».sgd_isFLDifferentiallyPrivate_of_privacyTailBoundedLe`,
  `sgd_isFLDifferentiallyPrivate_of_privacyTailBounded`,
  `sgd_physicalObservationLaw_approxIndistinguishable`: concrete distributed-SGD $(\varepsilon,
  \delta)$-DP corollaries on both `flObservationLaw` and `physicalObservationLaw`.

## Source correspondence

From `CAMAD_v1.tex` (`arXiv:2102.10639v2`,
Section III, compiled Eqs. (12)–(24)):

- Eqs. (19)–(22) (`\label{eq:violprb}`, line 381, `\label{eq:bound_expression}`, `\label{eq:s}`,
  lines 374–394): `nonadaptive_linear_privacyLoss_law`, `nonadaptive_linear_privacyLoss_law_pi`,
  `adaptive_linear_term_not_symmetric_two_rounds`,
  `sgd_adaptive_linear_term_not_symmetric_two_rounds`.
- Eqs. (12)–(24) non-adaptive density-ratio chain (`\label{eq:DP_loss_prob}`–`\label{eq:nu}`):
  `nonadaptive_isFLDifferentiallyPrivate_of_privacyLoss_tail`.
- Eqs. (23)–(24) adaptive (`\label{eq:DPcondition}`, `\label{eq:nu}`, lines 395–402):
  `isFLDifferentiallyPrivate_of_balleWang`,
  `isFLDifferentiallyPrivate_of_privacyTailBoundedLe`,
  `isFLDifferentiallyPrivate_of_privacyTailBounded`,
  `sgd_isFLDifferentiallyPrivate_of_privacyTailBoundedLe`,
  `sgd_isFLDifferentiallyPrivate_of_privacyTailBounded`,
  `sgd_physicalObservationLaw_approxIndistinguishable`.

## Formalization notes

- **Eqs. (19)–(20) (`\label{eq:violprb}`, lines 376–383)**: under adaptive model updates,
  $\boldsymbol{v}^{(t)}$ depends on past noise realizations, so the equality
  $\Pr(\lvert \sum_t \langle \boldsymbol{w}_{\mathrm{eff}}^{(t)}, \boldsymbol{v}^{(t)} \rangle /
  (\sigma^{(t)})^2 \rvert > \varepsilon - \sum_t \lVert \boldsymbol{v}^{(t)} \rVert^2 /
  (2(\sigma^{(t)})^2)) = 2\Pr(\dots)$ fails even when $s = \varepsilon - \nu/2 > 0$
  (`adaptive_linear_term_not_symmetric_two_rounds`,
  `sgd_adaptive_linear_term_not_symmetric_two_rounds`), and Eq. (20) (line 382) prints
  $\mathcal{CN}$ for the real scalar $\Lambda \sim \mathcal{N}(0, \nu)$. For non-adaptive queries,
  Section III's density-ratio proof applies verbatim
  (`nonadaptive_isFLDifferentiallyPrivate_of_privacyLoss_tail`), while in full adaptive generality
  the main theorem holds unconditionally via sequential orthogonal-rotation Gaussian coupling
  (`isFLDifferentiallyPrivate_of_privacyTailBounded`).
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_10639

public section

/-! ### Non-adaptive Gaussian law vs. adaptive $T = 2$ counterexample -/

section AdaptiveVsNonAdaptive

/-- Non-adaptive (deterministic) single-round linear privacy-loss term: for any fixed vector
$v \in \mathbb{R}^d$, under
$\boldsymbol{w}_{\mathrm{eff}} \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_d)$ ($\sigma > 0$),
the inner product $\langle \boldsymbol{w}_{\mathrm{eff}}, v \rangle / \sigma^2$ follows
$\mathcal{N}(0, \lVert v \rVert^2 / \sigma^2)$. -/
theorem nonadaptive_linear_privacyLoss_law {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ σ • g)).map
        (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, v⟫ / σ ^ 2) =
      gaussianReal 0 ⟨(‖v‖ / σ) ^ 2, sq_nonneg _⟩ := by
  have hm1 : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ σ • g) := by fun_prop
  have hm2 : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, v⟫ / σ ^ 2) := by fun_prop
  rw [Measure.map_map hm2 hm1]
  have hcomp :
      ((fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, v⟫ / σ ^ 2) ∘
        fun g : EuclideanSpace ℝ (Fin d) ↦ σ • g) =
      fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, σ⁻¹ • v⟫ := by
    funext g
    dsimp [Function.comp]
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    field_simp [hσ.ne']
  have hm_lin : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, σ⁻¹ • v⟫) := by fun_prop
  have _ : IsProbabilityMeasure
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ ⟪g, σ⁻¹ • v⟫)) :=
    (Measure.isProbabilityMeasure_map_iff hm_lin.aemeasurable).mpr inferInstance
  let v_var : ℝ≥0 := ⟨(‖v‖ / σ) ^ 2, sq_nonneg _⟩
  rw [hcomp]
  change ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ ⟪g, σ⁻¹ • v⟫)) =
    gaussianReal 0 v_var
  refine Measure.ext_of_charFun (funext fun t : ℝ ↦ ?_)
  have hcont : Continuous (fun r : ℝ ↦ Complex.exp ((t : ℂ) * (r : ℂ) * Complex.I)) := by fun_prop
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm_lin.aemeasurable hcont.aestronglyMeasurable]
  have hinner_t : ∀ g : EuclideanSpace ℝ (Fin d),
      Complex.exp ((t : ℂ) * ↑⟪g, σ⁻¹ • v⟫ * Complex.I) =
        Complex.exp (↑⟪g, (t * σ⁻¹) • v⟫ * Complex.I) := fun g ↦ by
    have hr : t * ⟪g, σ⁻¹ • v⟫ = ⟪g, (t * σ⁻¹) • v⟫ := by
      rw [inner_smul_right, inner_smul_right]
      ring
    congr 2
    exact_mod_cast hr
  have hcf_lhs :
      (∫ g : EuclideanSpace ℝ (Fin d), Complex.exp (↑⟪g, (t * σ⁻¹) • v⟫ * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) ((t * σ⁻¹) • v) := by
    rw [charFun_apply]
  simp_rw [hinner_t]
  rw [hcf_lhs, ← charFun_apply_real, charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, zero_sub]
  have hexp_eq : -‖(t * σ⁻¹) • v‖ ^ 2 / 2 = -((v_var : ℝ) * t ^ 2 / 2) := by
    change -‖(t * σ⁻¹) • v‖ ^ 2 / 2 = -((‖v‖ / σ) ^ 2 * t ^ 2 / 2)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hσ, mul_pow, mul_pow, sq_abs]
    ring
  exact_mod_cast hexp_eq

private lemma gaussianReal_Ioc_le_div_sqrt_two_pi {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Ioc a b) ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
  rw [Measure.real, gaussianReal_apply 0 one_ne_zero]
  have hle :
      ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤
        ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) := by
    refine setLIntegral_mono' measurableSet_Ioc fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / Real.sqrt (2 * Real.pi) := by ring
  have hconst :
      (∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi))).toReal =
        (b - a) / Real.sqrt (2 * Real.pi) := by
    rw [setLIntegral_const, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    ring
  calc
    (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal
      ≤ (∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi))).toReal :=
        ENNReal.toReal_mono (by
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hle
    _ = (b - a) / Real.sqrt (2 * Real.pi) := hconst

private lemma gaussianReal_Ioc_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (Real.exp (-b ^ 2 / 2) / Real.sqrt (2 * Real.pi)) ≤
      (gaussianReal 0 1).real (Set.Ioc a b) := by
  rw [Measure.real, gaussianReal_apply 0 one_ne_zero]
  have hle :
      ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / Real.sqrt (2 * Real.pi)) ≤
        ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hx_nonneg : 0 ≤ x := le_trans ha (le_of_lt hx.1)
    have hsq : x ^ 2 ≤ b ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hx_nonneg, abs_of_nonneg (le_trans ha hab)]; exact hx.2)
    have hexp : Real.exp (-b ^ 2 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      Real.exp (-b ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hconst :
      (∫⁻ _ in Set.Ioc a b,
          ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / Real.sqrt (2 * Real.pi))).toReal =
        (b - a) * (Real.exp (-b ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by
    rw [setLIntegral_const, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    ring
  rw [← hconst]
  refine ENNReal.toReal_mono ?_ hle
  rw [← gaussianReal_apply 0 one_ne_zero]
  exact measure_ne_top _ _

/-- Explicit two-round adaptive counterexample refuting the intermediate symmetry step on the
random-threshold event while satisfying $s = \varepsilon - \frac{1}{2}\sum_{t=0}^1
(\Delta_t/\sigma_t)^2 > 0$: take $T = 2, d = 1, \sigma_0 = \sigma_1 = 1$, $v_0 = 1$,
$v_1(w_0) = 4\,\mathbf{1}_{0 \le w_0}$, $\Delta_0 = 1$, $\Delta_1 = 4$, and $\varepsilon = 10$
(so $\nu = 17$ and $s = 10 - 17/2 = 3/2 > 0$). Under $w_0, w_1 \stackrel{\text{i.i.d.}}{\sim}
\mathcal{N}(0, 1)$,
$$\Pr\!\left(\left|w_0 v_0 + w_1 v_1(w_0)\right| >
\varepsilon - \frac{v_0^2 + v_1(w_0)^2}{2}\right) \neq
2\,\Pr\!\left(w_0 v_0 + w_1 v_1(w_0) > \varepsilon - \frac{v_0^2 + v_1(w_0)^2}{2}\right).$$ -/
theorem adaptive_linear_term_not_symmetric_two_rounds :
    let μ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let v₀ : ℝ := 1
    let v₁ : ℝ → ℝ := fun w₀ ↦ if 0 ≤ w₀ then 4 else 0
    let Δ₀ : ℝ := 1
    let Δ₁ : ℝ := 4
    let ε : ℝ := 10
    (∀ w₀ : ℝ, |v₀| ≤ Δ₀ ∧ |v₁ w₀| ≤ Δ₁) ∧
      0 < ε - (Δ₀ ^ 2 + Δ₁ ^ 2) / 2 ∧
      μ.real {p | ε - (v₀ ^ 2 + (v₁ p.1) ^ 2) / 2 < |p.1 * v₀ + p.2 * v₁ p.1|} ≠
        2 * μ.real {p | ε - (v₀ ^ 2 + (v₁ p.1) ^ 2) / 2 < p.1 * v₀ + p.2 * v₁ p.1} := by
  intro μ v₀ v₁ Δ₀ Δ₁ ε
  refine ⟨fun w₀ ↦ ⟨by norm_num [v₀, Δ₀], ?_⟩, by norm_num [ε, Δ₀, Δ₁], ?_⟩
  · dsimp [v₁, Δ₁]
    split_ifs <;> norm_num
  · intro heq
    let L : ℝ × ℝ → ℝ := fun p ↦ p.1 * v₀ + p.2 * v₁ p.1
    let R : ℝ × ℝ → ℝ := fun p ↦ ε - (v₀ ^ 2 + (v₁ p.1) ^ 2) / 2
    have hR_pos : ∀ p : ℝ × ℝ, 0 < R p := fun p ↦ by
      dsimp [R, ε, v₀, v₁]
      split_ifs <;> norm_num
    have hv₁_meas : Measurable v₁ :=
      measurable_const.ite (measurableSet_Ici) measurable_const
    have hL_meas : Measurable L :=
      (measurable_fst.mul measurable_const).add
        (measurable_snd.mul (hv₁_meas.comp measurable_fst))
    have hR_meas : Measurable R :=
      measurable_const.sub
        ((measurable_const.add ((hv₁_meas.comp measurable_fst).pow_const 2)).div_const 2)
    have hsplit_abs :
        {p : ℝ × ℝ | R p < |L p|} =
          {p : ℝ × ℝ | R p < L p} ∪ {p : ℝ × ℝ | L p < -R p} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (by linarith)
    have hdisj : Disjoint {p : ℝ × ℝ | R p < L p} {p : ℝ × ℝ | L p < -R p} := by
      rw [Set.disjoint_left]
      intro p h1 h2
      have hp := hR_pos p
      simp only [Set.mem_ofPred_eq] at h1 h2
      linarith
    have hm_lt : MeasurableSet {p : ℝ × ℝ | L p < -R p} :=
      measurableSet_lt hL_meas hR_meas.neg
    have hunion :
        μ.real {p | R p < |L p|} =
          μ.real {p | R p < L p} + μ.real {p | L p < -R p} := by
      rw [hsplit_abs, measureReal_union hdisj hm_lt]
    change μ.real {p | R p < |L p|} = 2 * μ.real {p | R p < L p} at heq
    have hsymm_eq : μ.real {p | L p < -R p} = μ.real {p | R p < L p} := by linarith
    have htail_Ioi : ∀ c : ℝ, (gaussianReal 0 1).real (Set.Ioi c) = gaussianQ c :=
      fun c ↦ (gaussianQ_eq_measureReal_Ioi c).symm
    have htail_Iio : ∀ c : ℝ, (gaussianReal 0 1).real (Set.Iio (-c)) = gaussianQ c := fun c ↦ by
      have hmap_neg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
        simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
      rw [← htail_Ioi c, Measure.real, Measure.real, ← hmap_neg,
        Measure.map_apply measurable_neg measurableSet_Iio]
      congr 2
      · exact hmap_neg.symm
      · rw [Set.ext_iff]
        intro x
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
    have hhalf : (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) = 1 / 2 := by
      have hsingleton : (gaussianReal 0 1).real {0} = 0 := by
        rw [Measure.real, gaussianReal_apply 0 one_ne_zero]
        simp
      rw [← Set.Ioi_union_left,
        measureReal_union (μ := gaussianReal 0 1)
          (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
          (measurableSet_singleton (0 : ℝ))
          (measure_ne_top _ _) (measure_ne_top _ _),
        htail_Ioi 0, gaussianQ_zero, hsingleton, add_zero]
    have hneg_sub :
        {p : ℝ × ℝ | L p < -R p} ⊆
          ((Set.Iio (-19 / 2 : ℝ)) ×ˢ Set.univ) ∪
            ((Set.Ici (0 : ℝ)) ×ˢ (Set.Iio (-3 / 8 : ℝ))) := by
      rintro ⟨x, y⟩ hlt
      simp only [L, R, v₀, v₁, ε, Set.mem_ofPred_eq] at hlt
      split_ifs at hlt with hx
      · exact Or.inr ⟨hx, by simp only [Set.mem_Iio]; linarith⟩
      · exact Or.inl ⟨by simp only [Set.mem_Iio]; linarith, Set.mem_univ _⟩
    have hneg_ub :
        μ.real {p | L p < -R p} ≤ gaussianQ (19 / 2) + (1 / 2) * gaussianQ (3 / 8) := by
      calc
        μ.real {p | L p < -R p}
          ≤ μ.real (((Set.Iio (-19 / 2 : ℝ)) ×ˢ Set.univ) ∪
              ((Set.Ici (0 : ℝ)) ×ˢ (Set.Iio (-3 / 8 : ℝ)))) :=
            measureReal_mono hneg_sub
        _ ≤ μ.real ((Set.Iio (-19 / 2 : ℝ)) ×ˢ Set.univ) +
              μ.real ((Set.Ici (0 : ℝ)) ×ˢ (Set.Iio (-3 / 8 : ℝ))) :=
            measureReal_union_le _ _
        _ = gaussianQ (19 / 2) + (1 / 2) * gaussianQ (3 / 8) := by
            simp only [μ, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
              measure_univ, mul_one]
            rw [← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
              show (-19 / 2 : ℝ) = -(19 / 2) by ring, htail_Iio (19 / 2), hhalf,
              show (-3 / 8 : ℝ) = -(3 / 8) by ring, htail_Iio (3 / 8)]
    let S₁ : Set (ℝ × ℝ) := (Set.Ici (0 : ℝ)) ×ˢ (Set.Ioi (3 / 8 : ℝ))
    let S₂ : Set (ℝ × ℝ) := (Set.Ioi (1 : ℝ)) ×ˢ (Set.Ioc (1 / 8 : ℝ) (3 / 8 : ℝ))
    have hS₁ : S₁ ⊆ {p : ℝ × ℝ | R p < L p} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [Set.mem_Ici] at hx
      simp only [Set.mem_Ioi] at hy
      simp only [L, R, v₀, v₁, ε, Set.mem_ofPred_eq]
      split_ifs <;> linarith
    have hS₂ : S₂ ⊆ {p : ℝ × ℝ | R p < L p} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [Set.mem_Ioi] at hx
      simp only [Set.mem_Ioc] at hy
      simp only [L, R, v₀, v₁, ε, Set.mem_ofPred_eq]
      split_ifs
      · linarith [hy.1]
      · linarith
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨_, hy1⟩ ⟨_, hy2⟩
      simp only [Set.mem_Ioi] at hy1
      simp only [Set.mem_Ioc] at hy2
      linarith [hy2.2]
    have hpos_lb :
        (1 / 2) * gaussianQ (3 / 8) +
          gaussianQ 1 * (gaussianReal 0 1).real (Set.Ioc (1 / 8) (3 / 8)) ≤
        μ.real {p | R p < L p} := by
      have hcalc : μ.real S₁ + μ.real S₂ =
          (1 / 2) * gaussianQ (3 / 8) +
            gaussianQ 1 * (gaussianReal 0 1).real (Set.Ioc (1 / 8) (3 / 8)) := by
        simp only [S₁, S₂, μ, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
        rw [← Measure.real_def, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
          hhalf, htail_Ioi (3 / 8), htail_Ioi 1]
      rw [← hcalc, ← measureReal_union hS_disj (measurableSet_Ioi.prod measurableSet_Ioc)]
      exact measureReal_mono (Set.union_subset hS₁ hS₂)
    have hq19_lt : gaussianQ (19 / 2) < 1 / 20000 := by
      have hmono : gaussianQ (19 / 2) < gaussianQ 6 :=
        strictAnti_gaussianQ (by norm_num : (6 : ℝ) < 19 / 2)
      have hq6 := gaussianQ_lt_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) < 6)
      have hexp18 : (10000 : ℝ) ≤ Real.exp 18 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 18) 7
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hexp_neg18 : Real.exp (-18) ≤ 1 / 10000 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      norm_num at hq6
      linarith
    have hq1_gt : (1 / 12 : ℝ) < gaussianQ 1 := by
      have hsplit1 :
          (gaussianReal 0 1).real (Set.Ioc (0 : ℝ) 1) + gaussianQ 1 = 1 / 2 := by
        rw [← htail_Ioi 1, ← measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
          Set.Ioc_union_Ioi_eq_Ioi zero_le_one, htail_Ioi 0, gaussianQ_zero]
      have hioc1 : (gaussianReal 0 1).real (Set.Ioc (0 : ℝ) 1) < 5 / 12 := by
        have h1 := gaussianReal_Ioc_le_div_sqrt_two_pi zero_le_one
        have hpi : (12 / 5 : ℝ) < Real.sqrt (2 * Real.pi) := by
          rw [Real.lt_sqrt (by norm_num)]
          linarith [Real.pi_gt_three]
        calc
          (gaussianReal 0 1).real (Set.Ioc (0 : ℝ) 1)
            ≤ (1 - 0) / Real.sqrt (2 * Real.pi) := h1
          _ < 5 / 12 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
      linarith
    have hioc_gt : (1 / 36 : ℝ) < (gaussianReal 0 1).real (Set.Ioc (1 / 8) (3 / 8)) := by
      have h1 := gaussianReal_Ioc_ge
        (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8)
      have hpi : Real.sqrt (2 * Real.pi) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith [Real.pi_lt_four]
      have hexp_lb : (1 / 3 : ℝ) < Real.exp (-(3 / 8 : ℝ) ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-(3 / 8 : ℝ) ^ 2 / 2)]
      have hfrac : (1 / 9 : ℝ) < Real.exp (-(3 / 8 : ℝ) ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 * Real.pi by positivity)]
      linarith
    have hprod_gt :
        (1 / 432 : ℝ) <
          gaussianQ 1 * (gaussianReal 0 1).real (Set.Ioc (1 / 8) (3 / 8)) := by
      have hmul := mul_lt_mul'' hq1_gt hioc_gt (by norm_num) (by norm_num)
      linarith
    linarith

private lemma gaussianReal_prod_add (v₁ v₂ : ℝ≥0) :
    ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      gaussianReal 0 (v₁ + v₂) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
  have _ : IsProbabilityMeasure
      (((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t : ℝ ↦ ?_)
  have hcont : Continuous (fun r : ℝ ↦ Complex.exp ((t : ℂ) * (r : ℂ) * Complex.I)) := by fun_prop
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  have hsplit : ∀ p : ℝ × ℝ,
      Complex.exp ((t : ℂ) * ↑(p.1 + p.2) * Complex.I) =
        Complex.exp ((t : ℂ) * ↑p.1 * Complex.I) * Complex.exp ((t : ℂ) * ↑p.2 * Complex.I) :=
    fun p ↦ by
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
  have hint : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp ((t : ℂ) * ↑p.1 * Complex.I) * Complex.exp ((t : ℂ) * ↑p.2 * Complex.I))
      ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hsplit]
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul]
  rw [integral_mul_const, ← charFun_apply_real, ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_add, Complex.ofReal_add]
  ring

/-- Non-adaptive $T$-round linear privacy-loss term: if
$\boldsymbol{w}^{(t)} \sim \mathcal{N}(\mathbf{0}, (\sigma^{(t)})^2 \mathbf{I}_d)$ are
independent across rounds ($0 < \sigma^{(t)}$) and $\boldsymbol{v}^{(t)} \in \mathbb{R}^d$ are
deterministic vectors, then $\sum_{t=0}^{T-1} \langle \boldsymbol{w}^{(t)}, \boldsymbol{v}^{(t)}
\rangle / (\sigma^{(t)})^2$ follows $\mathcal{N}\!\bigl(0, \sum_{t=0}^{T-1} \lVert
\boldsymbol{v}^{(t)} \rVert^2 / (\sigma^{(t)})^2\bigr)$. -/
theorem nonadaptive_linear_privacyLoss_law_pi {T d : ℕ} {σ : Fin T → ℝ}
    (hσ : ∀ t, 0 < σ t) (v : Fin T → EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun t : Fin T ↦
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ σ t • g)).map
      (fun w : Fin T → EuclideanSpace ℝ (Fin d) ↦
        ∑ t : Fin T, ⟪w t, v t⟫ / (σ t) ^ 2) =
      gaussianReal 0 ⟨∑ t : Fin T, (‖v t‖ / σ t) ^ 2,
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ := by
  induction T with
  | zero =>
    have huniq : (fun w : Fin 0 → EuclideanSpace ℝ (Fin d) ↦
        ∑ t : Fin 0, ⟪w t, v t⟫ / (σ t) ^ 2) = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [huniq, Measure.map_const, measure_univ, one_smul, ← gaussianReal_zero_var (0 : ℝ)]
    congr 1
  | succ T ih =>
    let μ : Fin (T + 1) → Measure (EuclideanSpace ℝ (Fin d)) := fun t ↦
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ σ t • g)
    have hmp := measurePreserving_piFinSuccAbove μ 0
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin d)) 0
    have he0_map : (Measure.pi μ).map e0 =
        (μ 0).prod (Measure.pi fun j : Fin T ↦ μ j.succ) := by
      dsimp [e0]
      rw [hmp.map_eq]
      simp
    let f0 : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ⟪w, v 0⟫ / (σ 0) ^ 2
    let fT : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦
      ∑ j : Fin T, ⟪w j, v j.succ⟫ / (σ j.succ) ^ 2
    have hf0 : Measurable f0 := (by fun_prop : Continuous f0).measurable
    have hfT : Measurable fT := (by fun_prop : Continuous fT).measurable
    have hcomp :
        (fun w : Fin (T + 1) → EuclideanSpace ℝ (Fin d) ↦
          ∑ t : Fin (T + 1), ⟪w t, v t⟫ / (σ t) ^ 2) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (Prod.map f0 fT) ∘ e0 := by
      funext w
      change ∑ t : Fin (T + 1), ⟪w t, v t⟫ / (σ t) ^ 2 = f0 (w 0) + fT (fun j ↦ w j.succ)
      rw [Fin.sum_univ_succ]
    let v0 : ℝ≥0 := ⟨(‖v 0‖ / σ 0) ^ 2, sq_nonneg _⟩
    let vTail : ℝ≥0 := ⟨∑ j : Fin T, (‖v j.succ‖ / σ j.succ) ^ 2,
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
    have hprod_map :
        ((Measure.pi μ).map e0).map (Prod.map f0 fT) =
          (gaussianReal 0 v0).prod (gaussianReal 0 vTail) := by
      rw [he0_map, ← Measure.map_prod_map _ _ hf0 hfT,
        nonadaptive_linear_privacyLoss_law (hσ 0) (v 0),
        ih (fun j ↦ hσ j.succ) (fun j ↦ v j.succ)]
    have hadd_m : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
    rw [hcomp, ← Measure.map_map hadd_m ((hf0.prodMap hfT).comp e0.measurable),
      ← Measure.map_map (hf0.prodMap hfT) e0.measurable, hprod_map, gaussianReal_prod_add]
    congr 1
    exact NNReal.eq
      (by rw [NNReal.coe_add]; exact (Fin.sum_univ_succ (fun t ↦ (‖v t‖ / σ t) ^ 2)).symm)

private lemma stdGaussian_fin1_eq_map_single :
    stdGaussian (EuclideanSpace ℝ (Fin 1)) =
      (gaussianReal 0 1).map (fun x : ℝ ↦ x • (EuclideanSpace.single 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 1))) := by
  let gMap : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ x • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))
  have hm : Measurable gMap := (by fun_prop : Continuous gMap).measurable
  have _ : IsProbabilityMeasure ((gaussianReal 0 1).map gMap) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t : EuclideanSpace ℝ (Fin 1) ↦ ?_)
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ Complex.exp (⟪z, t⟫ * Complex.I)) :=
    by fun_prop
  rw [charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  have hinner : ∀ x : ℝ,
      Complex.exp (⟪gMap x, t⟫ * Complex.I) =
        Complex.exp ((t.ofLp 0 : ℂ) * (x : ℂ) * Complex.I) := fun x ↦ by
    have hre : ⟪gMap x, t⟫ = t.ofLp 0 * x := by
      dsimp [gMap]
      rw [inner_smul_left, EuclideanSpace.inner_single_left]
      simp [mul_comm]
    congr 2
    exact_mod_cast hre
  simp_rw [hinner]
  rw [← charFun_apply_real, charFun_gaussianReal]
  congr 1
  have hnorm : ‖t‖ ^ 2 = (t.ofLp 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub]
  exact_mod_cast (by rw [hnorm]; ring : -‖t‖ ^ 2 / 2 = -(t.ofLp 0 ^ 2 / 2))

private lemma gaussianReal_bind_map_prod {α β : Type*} [MeasurableSpace α]
    (ν₁ : Measure ℝ) (ν₂ : Measure α) [IsProbabilityMeasure ν₂]
    {F : ℝ → α → β} [MeasurableSpace β] (hF : Measurable (fun p : ℝ × α ↦ F p.1 p.2)) :
    (ν₁.bind fun a ↦ ν₂.map (F a)) = (ν₁.prod ν₂).map (fun p ↦ F p.1 p.2) := by
  have hFa : ∀ a, Measurable (F a) := fun a ↦ hF.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun a ↦ ν₂.map (F a)) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    simp_rw [Measure.map_apply (hFa _) hS]
    exact measurable_measure_prodMk_left (hF hS)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.bind_apply hS hm.aemeasurable, Measure.map_apply hF hS, Measure.prod_apply (hF hS)]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply (hFa a) hS]
  rfl

/-- Concrete over-the-air distributed-SGD realization of the two-round adaptive symmetry
counterexample: constructs an explicit 1-device, 2-round `FadingUplinkChannel 1 2`, single-sample
adjacent datasets `D'`, `D''` (`DeviceAdjacentDatasets D' D''`), and a Borel-measurable sample
gradient `gradF` with $s = \varepsilon - \nu/2 = 3/2 > 0$ ($\varepsilon = 10$, $\nu = 17$) such that
under `flObservationLaw C (sgdLocalGradSeq gradF 1 0 (fun _ ↦ 1)) D'`, Eq. (19)'s symmetry equality
fails for the adaptive linear privacy-loss term. -/
theorem sgd_adaptive_linear_term_not_symmetric_two_rounds :
    let C : FadingUplinkChannel 1 2 :=
      { ρ := ![fun _ ↦ 1 / 4, fun _ ↦ 4]
        hAbs := fun _ _ ↦ 1
        κ := fun _ ↦ 0
        N₀ := 1
        hρ_nonneg := fun t _ ↦ by fin_cases t <;> norm_num
        hhAbs_nonneg := fun _ _ ↦ by norm_num
        hκ_nonneg := fun _ ↦ by norm_num
        hκ_lt_one := fun _ ↦ by norm_num
        hN₀_pos := by norm_num }
    let D' : Fin 1 → Finset Bool := fun _ ↦ {true}
    let D'' : Fin 1 → Finset Bool := fun _ ↦ {false}
    let gradF : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) := fun θ z ↦
      if θ.ofLp 0 = 0 ∨ θ.ofLp 0 ≤ -1 / 2 then
        if z then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)
      else EuclideanSpace.single 0 1
    let gSeq := sgdLocalGradSeq gradF 1 (0 : EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1)
    let μ' := flRoundMean C gSeq D'
    let μ'' := flRoundMean C gSeq D''
    let v : ∀ t : Fin 2, (Fin t → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun t hist ↦ μ' t hist - μ'' t hist
    let w : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun y t ↦ y t - μ' t (fun s ↦ y ⟨s.1, lt_trans s.2 t.2⟩)
    let L : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun y ↦
      ∑ t : Fin 2, ⟪w y t, v t (fun s ↦ y ⟨s.1, lt_trans s.2 t.2⟩)⟫ /
        (effectiveNoiseStd C t) ^ 2
    let R : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun y ↦
      (10 : ℝ) - ∑ t : Fin 2, ‖v t (fun s ↦ y ⟨s.1, lt_trans s.2 t.2⟩)‖ ^ 2 /
        (2 * (effectiveNoiseStd C t) ^ 2)
    let P := flObservationLaw C gSeq D'
    DeviceAdjacentDatasets D' D'' ∧
      (∀ z : Bool, Measurable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ gradF θ z)) ∧
      0 < (10 : ℝ) - cumulativePrivacySNR C / 2 ∧
      P.real {y | R y < |L y|} ≠ 2 * P.real {y | R y < L y} := by
  intro C D' D'' gradF gSeq μ' μ'' v w L R P
  have hAdj : DeviceAdjacentDatasets D' D'' := by
    refine DeviceAdjacentDatasets.of_replacement 0 (fun k hk ↦ absurd (Fin.fin_one_eq_zero k) hk)
      rfl (by decide)
  have hGradMeas : ∀ z : Bool, Measurable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ gradF θ z) := by
    intro z
    have hm_set : MeasurableSet
        {θ : EuclideanSpace ℝ (Fin 1) | θ.ofLp 0 = 0 ∨ θ.ofLp 0 ≤ -1 / 2} := by
      have hm0 : Measurable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
      exact (measurableSet_eq_fun hm0 measurable_const).union
        (measurableSet_le hm0 measurable_const)
    exact Measurable.ite hm_set measurable_const measurable_const
  have hσ_eq : ∀ t : Fin 2, effectiveNoiseStd C t = 1 := fun t ↦ by
    simp [effectiveNoiseStd_def, C]
  have hSNR : cumulativePrivacySNR C = 17 := by
    rw [cumulativePrivacySNR_def, Fin.sum_univ_two]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hΔ0 : roundSensitivity C 0 = 1 := by
      rw [roundSensitivity_def]
      simp only [one_div, Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Real.sqrt_inv, mul_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.fold_singleton, inv_nonneg, Real.sqrt_nonneg, sup_of_le_left, C]
      rw [h4]
      norm_num
    have hΔ1 : roundSensitivity C 1 = 4 := by
      rw [roundSensitivity_def]
      simp [C, h4]
      norm_num
    rw [hΔ0, hΔ1, hσ_eq 0, hσ_eq 1]
    norm_num
  refine ⟨hAdj, hGradMeas, by rw [hSNR]; norm_num, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hμ'_eval : ∀ (t : Fin 2) (hist : Fin t → EuclideanSpace ℝ (Fin 1)),
      μ' t hist = (if t = 0 then (1 / 2 : ℝ) else 2) • e₀ := by
    intro t hist
    have hg' : gSeq D' t hist 0 = e₀ := by
      dsimp [gSeq, D']
      rw [sgdLocalGradSeq_def, scaledLocalGrad_def, localGrad_def]
      dsimp [gradF]
      simp only [Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]
      split_ifs <;> rfl
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [μ']
    rw [flRoundMean_def, Fin.sum_univ_one, hg', he₀_norm, amplitudeScale_def]
    fin_cases t
    · simp only [one_div, Fin.zero_eta, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, one_pow, div_one, Real.sqrt_inv, mul_one,
        ↓reduceIte, C]
      rw [h4]
    · simp [C, h4]
  let Φ : ℝ × ℝ → (Fin 2 → EuclideanSpace ℝ (Fin 1)) := fun p ↦
    Fin.snoc (Fin.snoc Fin.elim0 ((1 / 2 + p.1) • e₀)) ((2 + p.2) • e₀)
  have hsnoc_m : ∀ {n : ℕ},
      Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1)) p.1 p.2) := by
    intro n
    refine Measurable.of_eval fun i ↦ Fin.lastCases (by simpa using measurable_snd) (fun j ↦ ?_) i
    simpa only [Fin.snoc_castSucc] using
      (by fun_prop : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ p.1 j)).measurable
  have hΦ_m : Measurable Φ := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1)) Fin.elim0 ((1 / 2 + p.1) • e₀)) :=
      (hsnoc_m (n := 0)).comp
        ((measurable_const : Measurable (fun _ : ℝ × ℝ ↦
          (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 1)))).prodMk
          ((measurable_const.add measurable_fst).smul_const e₀))
    exact hsnoc_m.comp (hm1.prodMk ((measurable_const.add measurable_snd).smul_const e₀))
  let μ01 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hP_eq : P = μ01.map Φ := by
    have hFl : P = adaptiveGaussianSeq
        (fun t _ ↦ (if t = 0 then (1 / 2 : ℝ) else 2) • e₀) (fun _ ↦ 1) := by
      have hμ_fun : (fun (t : Fin 2) (hist : Fin t → EuclideanSpace ℝ (Fin 1)) ↦
          flRoundMean C gSeq D' t hist) =
          fun t _ ↦ (if t = 0 then (1 / 2 : ℝ) else 2) • e₀ := funext₂ hμ'_eval
      have hσ_fun : (fun t : Fin 2 ↦ effectiveNoiseStd C t) = fun _ ↦ 1 := funext hσ_eq
      rw [show P = flObservationLaw C gSeq D' from rfl, flObservationLaw_def, hμ_fun, hσ_fun]
    have hk0 : Measurable (fun x : Fin 0 → EuclideanSpace ℝ (Fin 1) ↦
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map
          fun g ↦ (1 / 2 : ℝ) • e₀ + (1 : ℝ) • g).map
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1)) x)) :=
      Subsingleton.measurable
    have hk1 : Measurable (fun x : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map
          fun g ↦ (2 : ℝ) • e₀ + (1 : ℝ) • g).map
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1)) x)) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have h1 : ∀ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
          Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1)) x) := fun x ↦
        hsnoc_m.comp (measurable_const.prodMk measurable_id)
      have h2 : Measurable (fun g : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • e₀ + (1 : ℝ) • g) :=
        by fun_prop
      have hpair : Measurable (fun q : (Fin 1 → EuclideanSpace ℝ (Fin 1)) ×
          EuclideanSpace ℝ (Fin 1) ↦
          Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1)) q.1 ((2 : ℝ) • e₀ + (1 : ℝ) • q.2)) :=
        hsnoc_m.comp (measurable_fst.prodMk (by fun_prop))
      simp_rw [Measure.map_apply (h1 _) hA, Measure.map_apply h2 ((h1 _) hA)]
      exact measurable_measure_prodMk_left (hpair hA)
    have hstep0 :
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map
          fun g ↦ (1 / 2 : ℝ) • e₀ + (1 : ℝ) • g) =
        (gaussianReal 0 1).map (fun x : ℝ ↦ (1 / 2 + x) • e₀) := by
      rw [stdGaussian_fin1_eq_map_single, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      dsimp [e₀]
      simp [one_smul, add_smul]
    have hstep1 :
        ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map
          fun g ↦ (2 : ℝ) • e₀ + (1 : ℝ) • g) =
        (gaussianReal 0 1).map (fun x : ℝ ↦ (2 + x) • e₀) := by
      rw [stdGaussian_fin1_eq_map_single, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      dsimp [e₀]
      simp [one_smul, add_smul]
    rw [hFl, adaptiveGaussianSeq_succ, adaptiveGaussianSeq_succ, adaptiveGaussianSeq_zero]
    rw [show (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show (Fin.last 1 : Fin 2) = 1 from rfl]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [Measure.dirac_bind hk0, hstep0]
    have hsnoc0_m : Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1)) Fin.elim0 :
        EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
      (hsnoc_m (n := 0)).comp
        (Measurable.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → _))) measurable_id)
    rw [Measure.map_map hsnoc0_m (by fun_prop), Measure.bind_map (by fun_prop) hk1.aemeasurable]
    simp_rw [hstep1]
    have hbind_eq : ∀ w₀ : ℝ,
        (((gaussianReal 0 1).map (fun w₁ : ℝ ↦ (2 + w₁) • e₀)).map
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1))
            (Fin.snoc Fin.elim0 ((1 / 2 + w₀) • e₀)))) =
        (gaussianReal 0 1).map (fun w₁ : ℝ ↦ Φ (w₀, w₁)) := fun w₀ ↦ by
      have hs_m : Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1))
          (Fin.snoc Fin.elim0 ((1 / 2 + w₀) • e₀)) :
          EuclideanSpace ℝ (Fin 1) → Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
        (hsnoc_m (n := 1)).comp (Measurable.prodMk
          (measurable_const (a := Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 1))
            Fin.elim0 ((1 / 2 + w₀) • e₀))) measurable_id)
      rw [Measure.map_map hs_m (by fun_prop)]
      rfl
    simp only [Function.comp_apply, hbind_eq]
    exact gaussianReal_bind_map_prod (gaussianReal 0 1) (gaussianReal 0 1) hΦ_m
  let v₀ : ℝ := 1
  let v₁ : ℝ → ℝ := fun w₀ ↦ if 0 ≤ w₀ then 4 else 0
  let L₀ : ℝ × ℝ → ℝ := fun p ↦ p.1 * v₀ + p.2 * v₁ p.1
  let R₀ : ℝ × ℝ → ℝ := fun p ↦ (10 : ℝ) - (v₀ ^ 2 + (v₁ p.1) ^ 2) / 2
  have hΦ_eval : ∀ p : ℝ × ℝ, p.1 ≠ -1 / 2 → L (Φ p) = L₀ p ∧ R (Φ p) = R₀ p := by
    intro p hp
    have h0 : Φ p 0 = (1 / 2 + p.1) • e₀ := rfl
    have h1 : Φ p 1 = (2 + p.2) • e₀ := rfl
    have hw0 : w (Φ p) 0 = p.1 • e₀ := by
      dsimp [w]
      rw [hμ'_eval 0, h0]
      simp [add_smul]
    have hw1 : w (Φ p) 1 = p.2 • e₀ := by
      dsimp [w]
      rw [hμ'_eval 1, h1]
      simp [add_smul]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    let hist0 : Fin (0 : Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ Φ p ⟨s.1, lt_trans s.2 (0 : Fin 2).2⟩
    have hv0 : v 0 hist0 = (1 : ℝ) • e₀ := by
      dsimp [v]
      rw [hμ'_eval 0]
      have hμ''0 : μ'' 0 hist0 = (-1 / 2 : ℝ) • e₀ := by
        have hg'' : gSeq D'' 0 hist0 0 = (-1 : ℝ) • e₀ := by
          dsimp [gSeq, D'']
          rw [sgdLocalGradSeq_def, scaledLocalGrad_def, localGrad_def]
          dsimp [gradF]
          simp only [Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]
          ext i
          fin_cases i
          simp [e₀]
        dsimp [μ'']
        rw [flRoundMean_def, Fin.sum_univ_one]
        change (amplitudeScale (C.ρ 0 0) ‖gSeq D'' 0 hist0 0‖ * C.hAbs 0 0) •
            gSeq D'' 0 hist0 0 = (-1 / 2 : ℝ) • e₀
        rw [hg'', norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, he₀_norm,
          amplitudeScale_def]
        simp only [one_div, Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, one_pow, div_one, Real.sqrt_inv, mul_one, neg_smul, one_smul,
          smul_neg, C]
        rw [h4]
        norm_num
      rw [hμ''0]
      simp [← sub_smul]
      norm_num
    let hist1 : Fin (1 : Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ Φ p ⟨s.1, lt_trans s.2 (1 : Fin 2).2⟩
    have hv1 : v 1 hist1 = (v₁ p.1) • e₀ := by
      dsimp [v]
      rw [hμ'_eval 1]
      have htraj : (sgdModelTrajectory 1 1 1 (0 : EuclideanSpace ℝ (Fin 1))
          (fun _ : Fin 1 ↦ 1) hist1).ofLp 0 = -(1 / 2 + p.1) := by
        rw [sgdModelTrajectory_succ, sgdModelTrajectory_zero, sgdStep_def, recoveredGradient_def]
        simp [hist1, h0, e₀]
      have hμ''1 : μ'' 1 hist1 = (if 0 ≤ p.1 then (-2 : ℝ) else 2) • e₀ := by
        have hg'' : gSeq D'' 1 hist1 0 = if 0 ≤ p.1 then (-1 : ℝ) • e₀ else e₀ := by
          dsimp [gSeq, D'']
          rw [sgdLocalGradSeq_def, scaledLocalGrad_def, localGrad_def]
          dsimp [gradF]
          simp only [Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]
          change (if (sgdModelTrajectory 1 1 1 0 (fun _ : Fin 1 ↦ 1) hist1).ofLp 0 = 0 ∨
              (sgdModelTrajectory 1 1 1 0 (fun _ : Fin 1 ↦ 1) hist1).ofLp 0 ≤ -1 / 2
              then EuclideanSpace.single 0 (-1 : ℝ) else e₀) = _
          rw [htraj]
          split_ifs with hcond hnn hnn
          · ext i; fin_cases i; simp [e₀]
          · exfalso; rcases hcond with he | hle
            · exact hp (by linarith)
            · linarith
          · exfalso; apply hcond; right; linarith
          · rfl
        dsimp [μ'']
        rw [flRoundMean_def, Fin.sum_univ_one]
        change (amplitudeScale (C.ρ 1 0) ‖gSeq D'' 1 hist1 0‖ * C.hAbs 1 0) •
            gSeq D'' 1 hist1 0 = (if 0 ≤ p.1 then (-2 : ℝ) else 2) • e₀
        rw [hg'']
        split_ifs with hnn
        · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, he₀_norm,
            amplitudeScale_def]
          simp [C, h4]
        · rw [he₀_norm, amplitudeScale_def]
          simp [C, h4]
      rw [hμ''1]
      have hif1' : (if (1 : Fin 2) = 0 then (1 / 2 : ℝ) else 2) = 2 := by norm_num
      rw [hif1']
      dsimp [v₁]
      split_ifs
      · rw [sub_eq_add_neg, neg_smul, neg_neg, ← add_smul]
        norm_num
      · simp
    constructor
    · dsimp [L, L₀]
      rw [Fin.sum_univ_two, hw0, hw1]
      change ⟪p.1 • e₀, v 0 hist0⟫ / (effectiveNoiseStd C 0) ^ 2 +
          ⟪p.2 • e₀, v 1 hist1⟫ / (effectiveNoiseStd C 1) ^ 2 = p.1 * v₀ + p.2 * v₁ p.1
      rw [hv0, hv1, hσ_eq 0, hσ_eq 1]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, he₀_inner, mul_one, one_pow,
        div_one, v₀]
      ring
    · dsimp [R, R₀]
      rw [Fin.sum_univ_two]
      change 10 - (‖v 0 hist0‖ ^ 2 / (2 * (effectiveNoiseStd C 0) ^ 2) +
          ‖v 1 hist1‖ ^ 2 / (2 * (effectiveNoiseStd C 1) ^ 2)) =
          10 - (v₀ ^ 2 + (v₁ p.1) ^ 2) / 2
      rw [hv0, hv1, hσ_eq 0, hσ_eq 1]
      simp only [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs, one_pow, v₀]
      ring
  have hnull : μ01 {p : ℝ × ℝ | p.1 = -1 / 2} = 0 := by
    have hset : {p : ℝ × ℝ | p.1 = -1 / 2} = ({-1 / 2} : Set ℝ) ×ˢ Set.univ := by
      ext p; simp
    rw [hset, Measure.prod_prod]
    have hs : (gaussianReal 0 1) ({-1 / 2} : Set ℝ) = 0 := by
      rw [gaussianReal_apply 0 one_ne_zero]
      simp
    rw [hs, zero_mul]
  have hnot_null : μ01 ({p : ℝ × ℝ | p.1 ≠ -1 / 2})ᶜ = 0 := by
    have hcompl : ({p : ℝ × ℝ | p.1 ≠ -1 / 2})ᶜ = {p : ℝ × ℝ | p.1 = -1 / 2} := by
      ext p; simp
    rw [hcompl, hnull]
  have hL_abs_ae : Φ ⁻¹' {y | R y < |L y|} =ᵐ[μ01] {p : ℝ × ℝ | R₀ p < |L₀ p|} := by
    refine Filter.Eventually.set_eq
      (Filter.eventually_of_mem (mem_ae_iff.mpr hnot_null) fun p hp ↦ ?_)
    obtain ⟨hL_eq, hR_eq⟩ := hΦ_eval p hp
    simp [hL_eq, hR_eq]
  have hL_ae : Φ ⁻¹' {y | R y < L y} =ᵐ[μ01] {p : ℝ × ℝ | R₀ p < L₀ p} := by
    refine Filter.Eventually.set_eq
      (Filter.eventually_of_mem (mem_ae_iff.mpr hnot_null) fun p hp ↦ ?_)
    obtain ⟨hL_eq, hR_eq⟩ := hΦ_eval p hp
    simp [hL_eq, hR_eq]
  have hm_R : Measurable R := by
    have hm_v : ∀ t : Fin 2, Measurable (fun y : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
        v t (fun s ↦ y ⟨s.1, lt_trans s.2 t.2⟩)) := by
      intro t
      have hm_hist : Measurable (fun y : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
          (fun s : Fin t ↦ y (⟨s.1, lt_trans s.2 t.2⟩ : Fin 2))) :=
        Measurable.of_eval fun s ↦ measurable_pi_apply (⟨s.1, lt_trans s.2 t.2⟩ : Fin 2)
      have hm_m' : Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin 1) ↦ μ' t hist) := by
        refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
        have hgk := measurable_sgdLocalGradSeq hGradMeas 1 (0 : EuclideanSpace ℝ (Fin 1))
          (fun _ ↦ 1) D' t k
        exact (((measurable_const.div (hgk.norm.pow_const 2)).sqrt).mul measurable_const).smul hgk
      have hm_m'' : Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin 1) ↦ μ'' t hist) := by
        refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
        have hgk := measurable_sgdLocalGradSeq hGradMeas 1 (0 : EuclideanSpace ℝ (Fin 1))
          (fun _ ↦ 1) D'' t k
        exact (((measurable_const.div (hgk.norm.pow_const 2)).sqrt).mul measurable_const).smul hgk
      exact (hm_m'.sub hm_m'').comp hm_hist
    exact measurable_const.sub (Finset.measurable_sum Finset.univ fun t _ ↦
      ((hm_v t).norm.pow_const 2).div_const _)
  have hm_L : Measurable L := by
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hm_hist : Measurable (fun y : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
        (fun s : Fin t ↦ y (⟨s.1, lt_trans s.2 t.2⟩ : Fin 2))) :=
      Measurable.of_eval fun s ↦ measurable_pi_apply (⟨s.1, lt_trans s.2 t.2⟩ : Fin 2)
    have hm_m' : Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin 1) ↦ μ' t hist) := by
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hgk := measurable_sgdLocalGradSeq hGradMeas 1 (0 : EuclideanSpace ℝ (Fin 1))
        (fun _ ↦ 1) D' t k
      exact (((measurable_const.div (hgk.norm.pow_const 2)).sqrt).mul measurable_const).smul hgk
    have hm_m'' : Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin 1) ↦ μ'' t hist) := by
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hgk := measurable_sgdLocalGradSeq hGradMeas 1 (0 : EuclideanSpace ℝ (Fin 1))
        (fun _ ↦ 1) D'' t k
      exact (((measurable_const.div (hgk.norm.pow_const 2)).sqrt).mul measurable_const).smul hgk
    have hm_w : Measurable (fun y : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ w y t) :=
      (measurable_pi_apply t).sub (hm_m'.comp hm_hist)
    have hm_v : Measurable (fun y : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
        v t (fun s ↦ y ⟨s.1, lt_trans s.2 t.2⟩)) := (hm_m'.sub hm_m'').comp hm_hist
    exact ((continuous_inner.comp (Continuous.prodMk continuous_fst continuous_snd)).measurable.comp
      (hm_w.prodMk hm_v)).div_const _
  have hm_S1 : MeasurableSet {y | R y < |L y|} :=
    measurableSet_lt hm_R (continuous_abs.measurable.comp hm_L)
  have hm_S2 : MeasurableSet {y | R y < L y} := measurableSet_lt hm_R hm_L
  rw [hP_eq, map_measureReal_apply hΦ_m hm_S1, map_measureReal_apply hΦ_m hm_S2,
    measureReal_congr hL_abs_ae, measureReal_congr hL_ae]
  exact adaptive_linear_term_not_symmetric_two_rounds.2.2

end AdaptiveVsNonAdaptive

/-! ### Main adaptive $(\varepsilon, \delta)$-differential privacy theorems and SGD corollaries -/

section MainDPTheorem

private lemma measurable_flRoundMean {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (hgMeas : ∀ (D : Fin K → Finset Sample) (t : Fin T) (k : Fin K),
      Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ gSeq D t hist k))
    (D : Fin K → Finset Sample) (t : Fin T) :
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ flRoundMean C gSeq D t hist) := by
  simp_rw [flRoundMean_def, amplitudeScale_def]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hn : Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ ‖gSeq D t hist k‖) :=
    (hgMeas D t k).norm
  have hcoeff : Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (C.ρ t k / ‖gSeq D t hist k‖ ^ 2) * C.hAbs t k) :=
    ((measurable_const.div (hn.pow_const 2)).sqrt).mul measurable_const
  exact hcoeff.smul (hgMeas D t k)

/-- Exact Balle--Wang adaptive $(\varepsilon, \delta)$-differential privacy guarantee: valid for
all $\varepsilon \ge 0$ without requiring $\nu > 0$ or $\varepsilon > \nu / 2$. -/
theorem isFLDifferentiallyPrivate_of_balleWang {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (hgMeas : ∀ (D : Fin K → Finset Sample) (t : Fin T) (k : Fin K),
      Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ gSeq D t hist k))
    (hgLocal : ∀ (D' D'' : Fin K → Finset Sample) (t : Fin T)
      (hist : Fin t → EuclideanSpace ℝ (Fin d)) (k : Fin K),
      D' k = D'' k → gSeq D' t hist k = gSeq D'' t hist k)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hBW : balleWangGaussianDelta ε (cumulativePrivacySNR C) ≤ δ) :
    IsFLDifferentiallyPrivate C gSeq ε δ := by
  intro D' D'' hAdj
  exact isApproxIndistinguishable_adaptiveGaussianSeq_balleWang
    (measurable_flRoundMean C gSeq hgMeas D') (measurable_flRoundMean C gSeq hgMeas D'')
    (effectiveNoiseStd_pos C) (roundSensitivity_nonneg C)
    (fun t hist ↦ flRoundMeanDiff_norm_le C gSeq hgLocal hAdj.symm t hist)
    hε hBW

/-- Adaptive $(\varepsilon, \delta)$-differential privacy under the non-strict Gaussian tail bound
`IsPrivacyTailBoundedLe C ε δ` (valid for all $\nu \ge 0$, including $\nu = 0$). -/
theorem isFLDifferentiallyPrivate_of_privacyTailBoundedLe {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (hgMeas : ∀ (D : Fin K → Finset Sample) (t : Fin T) (k : Fin K),
      Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ gSeq D t hist k))
    (hgLocal : ∀ (D' D'' : Fin K → Finset Sample) (t : Fin T)
      (hist : Fin t → EuclideanSpace ℝ (Fin d)) (k : Fin K),
      D' k = D'' k → gSeq D' t hist k = gSeq D'' t hist k)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hPriv : IsPrivacyTailBoundedLe C ε δ) :
    IsFLDifferentiallyPrivate C gSeq ε δ := by
  let ν : ℝ := cumulativePrivacySNR C
  by_cases hν_le : ν ≤ 0
  · have hPriv0 : max (1 - Real.exp ε) 0 ≤ δ :=
      (isPrivacyTailBoundedLe_iff_of_nonpos hν_le ε δ).mp hPriv
    have hBW0 : balleWangGaussianDelta ε ν = 0 :=
      balleWangGaussianDelta_of_nonneg_of_nonpos hε hν_le
    refine isFLDifferentiallyPrivate_of_balleWang C gSeq hgMeas hgLocal hε ?_
    rw [hBW0]
    exact le_trans (le_max_right _ _) hPriv0
  · have hν : 0 < ν := not_le.mp hν_le
    have hPrivPos :
        2 * gaussianQ (ε / Real.sqrt ν - Real.sqrt ν / 2) ≤ δ :=
      (isPrivacyTailBoundedLe_iff_of_pos hν ε δ).mp hPriv
    intro D' D'' hAdj
    have hsqrt_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
    have hsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
    have harg : (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - Real.sqrt ν / 2 := by
      calc
        (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - ν / (2 * Real.sqrt ν) := by ring
        _ = ε / Real.sqrt ν - (Real.sqrt ν ^ 2) / (2 * Real.sqrt ν) := by rw [hsq]
        _ = ε / Real.sqrt ν - Real.sqrt ν / 2 := by field_simp [hsqrt_pos.ne']
    have hPriv' : 2 * gaussianQ ((ε - ν / 2) / Real.sqrt ν) ≤ δ := by
      rw [harg]
      exact hPrivPos
    exact isApproxIndistinguishable_adaptiveGaussianSeq_of_gaussianQ
      (measurable_flRoundMean C gSeq hgMeas D') (measurable_flRoundMean C gSeq hgMeas D'')
      (effectiveNoiseStd_pos C) (roundSensitivity_nonneg C)
      (fun t hist ↦ flRoundMeanDiff_norm_le C gSeq hgLocal hAdj.symm t hist)
      hε hν le_rfl hPriv'

/-- **Main Adaptive Privacy Theorem**:
For any over-the-air uplink channel `C` across $K$ devices and $T$ communication rounds, any
measurable local-dataset-respecting gradient map `gSeq`, and any $\varepsilon \ge 0$, if
`IsPrivacyTailBounded C ε δ` holds, then the $T$-round server observation sequence is
$(\varepsilon, \delta)$-differentially private across all `DeviceAdjacentDatasets`. -/
theorem isFLDifferentiallyPrivate_of_privacyTailBounded {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (hgMeas : ∀ (D : Fin K → Finset Sample) (t : Fin T) (k : Fin K),
      Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ gSeq D t hist k))
    (hgLocal : ∀ (D' D'' : Fin K → Finset Sample) (t : Fin T)
      (hist : Fin t → EuclideanSpace ℝ (Fin d)) (k : Fin K),
      D' k = D'' k → gSeq D' t hist k = gSeq D'' t hist k)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hPriv : IsPrivacyTailBounded C ε δ) :
    IsFLDifferentiallyPrivate C gSeq ε δ :=
  isFLDifferentiallyPrivate_of_privacyTailBoundedLe C gSeq hgMeas hgLocal hε hPriv.le

/-- Concrete over-the-air distributed SGD $(\varepsilon, \delta)$-differential privacy under
`IsPrivacyTailBoundedLe`: for any Borel-measurable sample gradient map `gradF`, learning rate
$\eta$, initial model $\boldsymbol{\theta}_0$, and server normalization schedule $\xi$, the
concrete adaptive trajectory `sgdLocalGradSeq gradF η θ₀ ξ` is $(\varepsilon, \delta)$-DP across
all `DeviceAdjacentDatasets`. -/
theorem sgd_isFLDifferentiallyPrivate_of_privacyTailBoundedLe {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    (hGradMeas : ∀ z : Sample, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradF θ z))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ξ : Fin T → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hPriv : IsPrivacyTailBoundedLe C ε δ) :
    IsFLDifferentiallyPrivate C (sgdLocalGradSeq gradF η θ₀ ξ) ε δ :=
  isFLDifferentiallyPrivate_of_privacyTailBoundedLe C (sgdLocalGradSeq gradF η θ₀ ξ)
    (fun D t k ↦ measurable_sgdLocalGradSeq hGradMeas η θ₀ ξ D t k)
    (fun D' D'' t hist k hk ↦ sgdLocalGradSeq_eq_of_eq gradF η θ₀ ξ D' D'' t hist k hk)
    hε hPriv

/-- Concrete over-the-air distributed SGD $(\varepsilon, \delta)$-differential privacy under the
strict tail condition `IsPrivacyTailBounded`. -/
theorem sgd_isFLDifferentiallyPrivate_of_privacyTailBounded {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    (hGradMeas : ∀ z : Sample, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradF θ z))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ξ : Fin T → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hPriv : IsPrivacyTailBounded C ε δ) :
    IsFLDifferentiallyPrivate C (sgdLocalGradSeq gradF η θ₀ ξ) ε δ :=
  sgd_isFLDifferentiallyPrivate_of_privacyTailBoundedLe C hGradMeas η θ₀ ξ hε hPriv.le

/-- End-to-end $(\varepsilon, \delta)$-indistinguishability stated directly on the physical
uplink channel law `physicalObservationLaw` (driven by receiver thermal noise and
`deviceDistortionLaw` via `transmittedSignal` and `receivedSignal`) for concrete distributed SGD. -/
theorem sgd_physicalObservationLaw_approxIndistinguishable {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    (hGradMeas : ∀ z : Sample, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradF θ z))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ξ : Fin T → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hPriv : IsPrivacyTailBoundedLe C ε δ)
    {D' D'' : Fin K → Finset Sample} (hAdj : DeviceAdjacentDatasets D' D'') :
    IsApproxIndistinguishable ε δ
      (physicalObservationLaw C (sgdLocalGradSeq gradF η θ₀ ξ) D')
      (physicalObservationLaw C (sgdLocalGradSeq gradF η θ₀ ξ) D'') := by
  rw [physicalObservationLaw_eq_flObservationLaw, physicalObservationLaw_eq_flObservationLaw]
  exact sgd_isFLDifferentiallyPrivate_of_privacyTailBoundedLe C hGradMeas η θ₀ ξ hε hPriv D' D''
    hAdj

private lemma adaptiveGaussianSeq_const_eq_pi {d : ℕ} :
    ∀ {T : ℕ} (μ : Fin T → EuclideanSpace ℝ (Fin d)) (σ : Fin T → ℝ),
      adaptiveGaussianSeq (fun t _ ↦ μ t) σ =
        Measure.pi fun t : Fin T ↦
          (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ t + σ t • g)
  | 0, μ, σ => by
    rw [adaptiveGaussianSeq_zero]
    refine Measure.ext fun S _ ↦ ?_
    by_cases hmem : (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin d)) ∈ S
    · have hS : S = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ by rwa [Subsingleton.elim x Fin.elim0]
      simp [hS]
    · have hS : S = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hmem (by rwa [Subsingleton.elim x Fin.elim0] at hx)
      simp [hS]
  | T + 1, μ, σ => by
    let μPrev : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦ μ t.castSucc
    let σPrev : Fin T → ℝ := fun t ↦ σ t.castSucc
    let νPrev : Measure (Fin T → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun t : Fin T ↦
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μPrev t + σPrev t • g)
    let νLast : Measure (EuclideanSpace ℝ (Fin d)) :=
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ (Fin.last T) + σ (Fin.last T) • g)
    have hsnoc_m : Measurable (fun p : (Fin T → EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2) := by
      refine Measurable.of_eval fun i ↦ Fin.lastCases (by simpa using measurable_snd) (fun j ↦ ?_) i
      simpa only [Fin.snoc_castSucc] using
        (by fun_prop : Continuous (fun p : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ p.1 j)).measurable
    have _ : IsProbabilityMeasure νPrev := inferInstance
    have _ : IsProbabilityMeasure νLast := inferInstance
    have hbind_eq :
        (νPrev.bind fun x ↦ νLast.map (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x)) =
          (νPrev.prod νLast).map
            (fun p ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2) := by
      have hx : ∀ x : Fin T → EuclideanSpace ℝ (Fin d),
          Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x) := fun x ↦
        hsnoc_m.comp (measurable_const.prodMk measurable_id)
      have hm : Measurable (fun x : Fin T → EuclideanSpace ℝ (Fin d) ↦
          νLast.map (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x)) := by
        refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
        simp_rw [Measure.map_apply (hx _) hA]
        exact measurable_measure_prodMk_left (hsnoc_m hA)
      refine Measure.ext fun A hA ↦ ?_
      rw [Measure.bind_apply hA hm.aemeasurable, Measure.map_apply hsnoc_m hA,
        Measure.prod_apply (hsnoc_m hA)]
      refine lintegral_congr fun x ↦ ?_
      rw [Measure.map_apply (hx x) hA]
      rfl
    have hpi_eq :
        (νPrev.prod νLast).map (fun p ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2) =
          Measure.pi fun t : Fin (T + 1) ↦
            (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ t + σ t • g) := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      have hpre :
          (fun p : (Fin T → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2) ⁻¹'
              Set.pi Set.univ s =
            (Set.pi Set.univ fun i : Fin T ↦ s i.castSucc) ×ˢ (s (Fin.last T)) := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h
          exact ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
            by simpa [Fin.snoc_last] using h (Fin.last T)⟩
        · rintro ⟨hx, hy⟩ i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [Fin.snoc_last] using hy
          · simpa [Fin.snoc_castSucc] using hx j
      rw [Measure.map_apply hsnoc_m (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
        Measure.pi_pi, Fin.prod_univ_castSucc]
    rw [adaptiveGaussianSeq_succ, adaptiveGaussianSeq_const_eq_pi μPrev σPrev]
    exact hbind_eq.trans hpi_eq

/-- Non-adaptive $T$-round Section III derivation along Eqs. (12)--(23): when local gradients
`g0 : (Fin K → Finset Sample) → Fin T → Fin K → EuclideanSpace ℝ (Fin d)` do not depend
adaptively on past server observations $\boldsymbol{y}^{(1:t-1)}$, the multi-round observation law
`flObservationLaw C (fun D t _ k ↦ g0 D t k)` factors as an independent product Gaussian with
explicit Lebesgue density, its log-likelihood ratio equals `privacyLossSum` (Eqs. (14)--(17)), the
centered linear privacy-loss term follows $\mathcal{N}(0, \sum_t \lVert \boldsymbol{v}^{(t)}
\rVert^2 / (\sigma^{(t)})^2)$ (Eqs. (19)--(20)), and Dwork--Roth Lemma 3.17
(`isApproxIndistinguishable_of_privacyLoss_tail`, Eqs. (12)--(13)) yields
`IsFLDifferentiallyPrivate` under `IsPrivacyTailBoundedLe` ($\varepsilon \ge 0$). -/
theorem nonadaptive_isFLDifferentiallyPrivate_of_privacyLoss_tail {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (g0 : (Fin K → Finset Sample) → Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (hgLocal : ∀ (D' D'' : Fin K → Finset Sample) (t : Fin T) (k : Fin K),
      D' k = D'' k → g0 D' t k = g0 D'' t k)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hPriv : IsPrivacyTailBoundedLe C ε δ) :
    IsFLDifferentiallyPrivate C (fun D t _ k ↦ g0 D t k) ε δ := by
  let ν : ℝ := cumulativePrivacySNR C
  have hδ0 : 0 ≤ δ := by
    by_cases hν : ν ≤ 0
    · exact le_trans (le_max_right _ _) ((isPrivacyTailBoundedLe_iff_of_nonpos hν ε δ).mp hPriv)
    · have hPrivPos := (isPrivacyTailBoundedLe_iff_of_pos (not_le.mp hν) ε δ).mp hPriv
      exact le_trans (mul_nonneg zero_le_two (gaussianQ_nonneg _)) hPrivPos
  let gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d) :=
    fun D t _ k ↦ g0 D t k
  let σ : Fin T → ℝ := fun t ↦ effectiveNoiseStd C t
  have hσ : ∀ t : Fin T, 0 < σ t := effectiveNoiseStd_pos C
  let μRef : Measure (Fin T → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin T ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let pdfOf : (Fin T → EuclideanSpace ℝ (Fin d)) → (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun μ y ↦ ∏ t : Fin T, TauCeti.Probability.multivariateGaussianPDFReal (μ t)
      (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (y t)
  have hpdf_meas : ∀ μ : Fin T → EuclideanSpace ℝ (Fin d), Measurable (pdfOf μ) := fun μ ↦
    Finset.measurable_prod Finset.univ fun t _ ↦
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).comp
        (measurable_pi_apply t)
  have hpdf_pos : ∀ (μ y : Fin T → EuclideanSpace ℝ (Fin d)), 0 < pdfOf μ y := fun μ y ↦ by
    refine Finset.prod_pos fun t _ ↦ ?_
    have hdet : 0 < (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_pos (sq_pos_of_pos (hσ t)) _
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos hdet (μ t) (y t)
  have hLaw_eq : ∀ D : Fin K → Finset Sample,
      let μ := fun t : Fin T ↦ flRoundMean C gSeq D t (fun _ ↦ 0)
      flObservationLaw C gSeq D =
        Measure.pi (fun t : Fin T ↦
          (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ t + σ t • g)) ∧
      flObservationLaw C gSeq D = μRef.withDensity (fun y ↦ ENNReal.ofReal (pdfOf μ y)) := by
    intro D μ
    have hmean_const : ∀ (t : Fin T) (hist : Fin t → EuclideanSpace ℝ (Fin d)),
        flRoundMean C gSeq D t hist = μ t := fun t hist ↦ rfl
    have h1 : flObservationLaw C gSeq D =
        Measure.pi fun t : Fin T ↦
          (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ t + σ t • g) := by
      rw [flObservationLaw_def]
      have hfn : (fun (t : Fin T) (hist : Fin t → EuclideanSpace ℝ (Fin d)) ↦
          flRoundMean C gSeq D t hist) = fun t _ ↦ μ t := by
        funext t hist
        exact hmean_const t hist
      rw [hfn, adaptiveGaussianSeq_const_eq_pi μ σ]
    refine ⟨h1, ?_⟩
    have hfac : ∀ t : Fin T,
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ t + σ t • g)) =
          (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
            (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (μ t)
              (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x)) := fun t ↦ by
      have hlin := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one (μ t) (σ t)
      simp only [add_zero, smul_zero, multivariateGaussian_zero_one] at hlin
      have hPosDef : (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        Matrix.PosDef.one.smul (sq_pos_of_pos (hσ t))
      rw [hlin, TauCeti.Probability.multivariateGaussian_eq_withDensity hPosDef (μ t),
        TauCeti.Probability.multivariateGaussianPDF_def]
    have hsf : ∀ t : Fin T,
        SigmaFinite ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (μ t)
            (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x))) := fun t ↦ by
      rw [← hfac t]
      infer_instance
    have hpi :
        (Measure.pi fun t : Fin T ↦
            (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
              (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (μ t)
                (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x))) =
          μRef.withDensity (fun y ↦ ENNReal.ofReal (pdfOf μ y)) := by
      rw [TauCeti.pi_withDensity _ fun t ↦
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal (μ t)
          (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).ennreal_ofReal]
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hnn : ∀ t ∈ (Finset.univ : Finset (Fin T)),
          0 ≤ TauCeti.Probability.multivariateGaussianPDFReal (μ t)
            (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (y t) := fun t _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
      exact (ENNReal.ofReal_prod_of_nonneg hnn).symm
    rw [h1, funext hfac, hpi]
  have hTail_bound : ∀ μ₁ μ₂ : Fin T → EuclideanSpace ℝ (Fin d),
      (∀ t : Fin T, ‖μ₁ t - μ₂ t‖ ≤ roundSensitivity C t) →
      let P₁ := Measure.pi fun t : Fin T ↦
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ₁ t + σ t • g)
      P₁ {y | ε < |Real.log (pdfOf μ₁ y / pdfOf μ₂ y)|} ≤ ENNReal.ofReal δ := by
    intro μ₁ μ₂ hSens P₁
    have hlog : ∀ y : Fin T → EuclideanSpace ℝ (Fin d),
        Real.log (pdfOf μ₁ y / pdfOf μ₂ y) =
          privacyLossSum σ (fun t ↦ μ₁ t - μ₂ t) (fun t ↦ y t - μ₁ t) := fun y ↦ by
      dsimp [pdfOf]
      rw [← Finset.prod_div_distrib]
      exact log_prod_multivariateGaussianPDFReal_ratio_eq_privacyLossSum hσ μ₁ μ₂ y
    simp_rw [hlog]
    let v : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦ μ₁ t - μ₂ t
    let shift : (Fin T → EuclideanSpace ℝ (Fin d)) → (Fin T → EuclideanSpace ℝ (Fin d)) :=
      fun y t ↦ y t - μ₁ t
    have hshift_m : Measurable shift :=
      Measurable.of_eval fun t ↦ (measurable_pi_apply t).sub_const _
    let P₀ : Measure (Fin T → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun t : Fin T ↦
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ σ t • g)
    have hP₀_eq : P₁.map shift = P₀ := by
      have hm_fac : ∀ t : Fin T,
          Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ₁ t) := fun _ ↦ by fun_prop
      have hsf_fac : ∀ t : Fin T,
          SigmaFinite (((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ₁ t + σ t • g)).map
            (fun x ↦ x - μ₁ t)) := fun t ↦ by
        have hm' : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ₁ t) := hm_fac t
        have _ : IsProbabilityMeasure
            (((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ₁ t + σ t • g)).map
              (fun x ↦ x - μ₁ t)) :=
          (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).mpr inferInstance
        infer_instance
      have hmap := Measure.pi_map_pi (μ := fun t : Fin T ↦
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ₁ t + σ t • g))
        (fun t ↦ (hm_fac t).aemeasurable)
      have hcomp_fac : ∀ t : Fin T,
          ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ μ₁ t + σ t • g)).map
            (fun x ↦ x - μ₁ t) =
          (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ σ t • g) := fun t ↦ by
        rw [Measure.map_map (hm_fac t) (by fun_prop)]
        congr 1
        funext g
        simp
      simpa only [shift, hcomp_fac] using hmap
    let X : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun w ↦ ∑ t : Fin T, ⟪w t, v t⟫ / (σ t) ^ 2
    have hX_m : Measurable X := (by fun_prop : Continuous X).measurable
    let var : ℝ := ∑ t : Fin T, (‖v t‖ / σ t) ^ 2
    have hvar_nn : 0 ≤ var := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let varNN : ℝ≥0 := ⟨var, hvar_nn⟩
    have hX_law : P₀.map X = gaussianReal 0 varNN :=
      nonadaptive_linear_privacyLoss_law_pi hσ v
    have hloss_eq : ∀ y : Fin T → EuclideanSpace ℝ (Fin d),
        privacyLossSum σ v (shift y) = X (shift y) + var / 2 := fun y ↦ by
      rw [privacyLossSum_def]
      dsimp [X, var, shift]
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hσ_ne : σ t ≠ 0 := (hσ t).ne'
      field_simp [hσ_ne]
      ring
    have hset_eq : {y | ε < |privacyLossSum σ v (shift y)|} =
        (X ∘ shift) ⁻¹' {x : ℝ | ε < |x + var / 2|} := by
      ext y
      simp [hloss_eq y]
    have hS_meas : MeasurableSet {x : ℝ | ε < |x + var / 2|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.add_const _))
    have hP₁_real :
        P₁ {y | ε < |privacyLossSum σ v (shift y)|} =
          ENNReal.ofReal ((gaussianReal 0 varNN).real {x : ℝ | ε < |x + var / 2|}) := by
      rw [hset_eq, ← Measure.map_apply (hX_m.comp hshift_m) hS_meas,
        ← Measure.map_map hX_m hshift_m, hP₀_eq, hX_law,
        MeasureTheory.ofReal_measureReal (measure_ne_top _ _)]
    rw [hP₁_real]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvar_le : var ≤ ν := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have h1 : 0 ≤ ‖v t‖ / σ t := div_nonneg (norm_nonneg _) (hσ t).le
      have h2 : ‖v t‖ / σ t ≤ roundSensitivity C t / σ t :=
        div_le_div_of_nonneg_right (hSens t) (hσ t).le
      exact sq_le_sq.mpr (by rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2)
    by_cases hvar0 : var = 0
    · have hv_mk : varNN = 0 := Subtype.ext hvar0
      rw [hv_mk, hvar0, zero_div, gaussianReal_zero_var]
      have hS0 : MeasurableSet {x : ℝ | ε < |x + 0|} := by simpa [hvar0] using hS_meas
      have hnot : (0 : ℝ) ∉ {x : ℝ | ε < |x + 0|} := by simp [hε]
      rw [Measure.real, Measure.dirac_apply' _ hS0, Set.indicator_of_notMem hnot]
      simpa using hδ0
    · have hvar_pos : 0 < var := lt_of_le_of_ne hvar_nn (Ne.symm hvar0)
      have hν_pos : 0 < ν := lt_of_lt_of_le hvar_pos hvar_le
      have hPrivPos : 2 * gaussianQ (ε / Real.sqrt ν - Real.sqrt ν / 2) ≤ δ :=
        (isPrivacyTailBoundedLe_iff_of_pos hν_pos ε δ).mp hPriv
      by_cases hε_half : ε < var / 2
      · have hneg : (ε - ν / 2) / Real.sqrt ν < 0 :=
          div_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr hν_pos)
        have harg : (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - Real.sqrt ν / 2 := by
          have hs := Real.sqrt_pos.mpr hν_pos
          have hsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν_pos.le
          calc
            (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - ν / (2 * Real.sqrt ν) := by ring
            _ = ε / Real.sqrt ν - Real.sqrt ν ^ 2 / (2 * Real.sqrt ν) := by rw [hsq]
            _ = ε / Real.sqrt ν - Real.sqrt ν / 2 := by field_simp [hs.ne']
        have hq_gt : 1 < 2 * gaussianQ ((ε - ν / 2) / Real.sqrt ν) := by
          have hq := strictAnti_gaussianQ hneg
          rw [gaussianQ_zero] at hq
          linarith
        rw [harg] at hq_gt
        have hδ_gt : 1 ≤ δ := by linarith [hPrivPos, hq_gt]
        have hprob_le : (gaussianReal 0 varNN).real {x : ℝ | ε < |x + var / 2|} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        exact hprob_le.trans hδ_gt
      · have hs_nn : 0 ≤ ε - var / 2 := by linarith
        let s : ℝ := ε - var / 2
        have hsub : {x : ℝ | ε < |x + var / 2|} ⊆ Set.Ioi s ∪ Set.Iio (-s) := by
          intro x hx
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio] at hx ⊢
          rcases lt_abs.mp hx with h1 | h2
          · exact Or.inl (by dsimp [s]; linarith)
          · exact Or.inr (by dsimp [s]; linarith)
        have hIoi : (gaussianReal 0 varNN).real (Set.Ioi s) =
            gaussianQ (s / Real.sqrt var) := by
          have hvv : varNN ≠ 0 := fun h ↦ hvar0 (congrArg NNReal.toReal h)
          rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hvv s,
            zero_sub, show (varNN : ℝ) = var from rfl, neg_div, ← gaussianQ_eq_cdf_neg]
        have hIio : (gaussianReal 0 varNN).real (Set.Iio (-s)) =
            gaussianQ (s / Real.sqrt var) := by
          have hmap_neg : (gaussianReal 0 varNN).map Neg.neg = gaussianReal 0 varNN := by
            have hfn : (fun x : ℝ ↦ (-1 : ℝ) * x) = Neg.neg := funext fun x ↦ by ring
            have hmul := gaussianReal_map_const_mul (μ := 0) (v := varNN) (-1)
            have hvar_eq : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * varNN = varNN := by
              ext; simp
            rw [hfn, mul_zero, hvar_eq] at hmul
            exact hmul
          rw [← hIoi, Measure.real, Measure.real, ← hmap_neg,
            Measure.map_apply measurable_neg measurableSet_Iio]
          congr 2
          · exact hmap_neg.symm
          · ext x
            simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
            constructor <;> intro h <;> linarith
        have hmeas_le :
            (gaussianReal 0 varNN).real {x : ℝ | ε < |x + var / 2|} ≤
              2 * gaussianQ (s / Real.sqrt var) := by
          calc
            (gaussianReal 0 varNN).real {x : ℝ | ε < |x + var / 2|}
              ≤ (gaussianReal 0 varNN).real (Set.Ioi s ∪ Set.Iio (-s)) :=
                  measureReal_mono hsub
            _ ≤ (gaussianReal 0 varNN).real (Set.Ioi s) +
                  (gaussianReal 0 varNN).real (Set.Iio (-s)) :=
                  measureReal_union_le _ _
            _ = 2 * gaussianQ (s / Real.sqrt var) := by rw [hIoi, hIio]; ring
        have hprof_le : 2 * gaussianQ (s / Real.sqrt var) ≤
            2 * gaussianQ (ε / Real.sqrt ν - Real.sqrt ν / 2) := by
          have harg_ν : (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - Real.sqrt ν / 2 := by
            have hs := Real.sqrt_pos.mpr hν_pos
            have hsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν_pos.le
            calc
              (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - ν / (2 * Real.sqrt ν) := by ring
              _ = ε / Real.sqrt ν - Real.sqrt ν ^ 2 / (2 * Real.sqrt ν) := by rw [hsq]
              _ = ε / Real.sqrt ν - Real.sqrt ν / 2 := by field_simp [hs.ne']
          rw [← harg_ν]
          exact (strictMonoOn_two_mul_gaussianQ_privacyProfile hε).monotoneOn
            hvar_pos hν_pos hvar_le
        exact hmeas_le.trans (hprof_le.trans hPrivPos)
  intro D' D'' hAdj
  let μ' : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦ flRoundMean C gSeq D' t (fun _ ↦ 0)
  let μ'' : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦ flRoundMean C gSeq D'' t (fun _ ↦ 0)
  obtain ⟨hP'_pi, hP'_dens⟩ := hLaw_eq D'
  obtain ⟨hP''_pi, hP''_dens⟩ := hLaw_eq D''
  have _ : IsProbabilityMeasure (flObservationLaw C gSeq D') := by
    rw [hP'_pi]
    infer_instance
  have _ : IsProbabilityMeasure (flObservationLaw C gSeq D'') := by
    rw [hP''_pi]
    infer_instance
  have hgLocal_full : ∀ (A B : Fin K → Finset Sample) (t : Fin T)
      (hist : Fin t → EuclideanSpace ℝ (Fin d)) (k : Fin K),
      A k = B k → gSeq A t hist k = gSeq B t hist k := fun A B t _ k hk ↦ hgLocal A B t k hk
  have hSensPQ : ∀ t : Fin T, ‖μ' t - μ'' t‖ ≤ roundSensitivity C t := fun t ↦
    flRoundMeanDiff_norm_le C gSeq hgLocal_full hAdj t (fun _ ↦ 0)
  have hSensQP : ∀ t : Fin T, ‖μ'' t - μ' t‖ ≤ roundSensitivity C t := fun t ↦
    flRoundMeanDiff_norm_le C gSeq hgLocal_full hAdj.symm t (fun _ ↦ 0)
  have hTailPQ := hTail_bound μ' μ'' hSensPQ
  have hTailQP := hTail_bound μ'' μ' hSensQP
  rw [← hP'_pi] at hTailPQ
  rw [← hP''_pi] at hTailQP
  exact isApproxIndistinguishable_of_privacyLoss_tail
    (hpdf_meas μ') (hpdf_meas μ'') (hpdf_pos μ') (hpdf_pos μ'')
    hP'_dens hP''_dens hδ0 hTailPQ hTailQP

end MainDPTheorem

end

end Papers.arxiv_2102_10639
