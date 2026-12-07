module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447v1, https://arxiv.org/abs/2111.09447. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2111_09447.Basic
public import Papers.arxiv_2111_09447.RiskDecomposition

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2111_09447.WeierstrassSteinBound
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Bounded Continuous Counterexample to the O(1 / (B √α)) Reducible-Variance Remainder

Constructs a bounded continuous Weierstrass cosine series `g : Euc 1 → Euc 1` belonging to
`L⁴(elevatedNormalLaw 0 1 β)` for all `β` whose coupled-bootstrap reducible variance remainder
exceeds `c / (B √α)` along dyadic `α_m = 4⁻ᵐ`, refuting the unconditional `O(1 / (B √α))` claim
in Proposition 4 (`\eqref{eq:cb_rvar_bd}`) without additional shift regularity, formalized under
standard Lean axioms.

## Main declarations

- `exists_continuous_memLp_four_not_isBigO_reducibleVariance`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Section 4.2
  (`\label{prop:cb_rvar}`, `\eqref{eq:cb_rvar_bd}`).

## Formalization Notes

- Refutes the unconditional `O(1 / (B √α))` remainder in Proposition 4 (`\eqref{eq:cb_rvar_bd}`)
  under `E‖g(Y_β)‖⁴ < ∞` alone (`exists_continuous_memLp_four_not_isBigO_reducibleVariance`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp Set Asymptotics
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09447

private lemma measurePreserving_eval_zero_euc1 :
    MeasurePreserving (fun y : Euc 1 ↦ y 0) (normalMeansLaw 0 1) (gaussianReal 0 1) := by
  rw [normalMeansLaw_def]
  simpa using ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : Euc 1)) (Matrix.PosSemidef.one.smul (sq_nonneg (1 : ℝ))) (i := (0 : Fin 1))

private lemma gaussianPDFReal_anti_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    gaussianPDFReal 0 1 v ≤ gaussianPDFReal 0 1 u := by
  rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  simp only [sub_zero, NNReal.coe_one, mul_one]; linarith [pow_le_pow_left₀ hu huv 2]


private lemma integral_odd_gaussianReal_zero {v : ℝ≥0} {f : ℝ → ℝ}
    (hf_int : Integrable f (gaussianReal 0 v)) (hodd : ∀ z, f (-z) = -f z) :
    ∫ z, f z ∂gaussianReal 0 v = 0 := by
  have hmap : (gaussianReal 0 v).map (fun z : ℝ ↦ -z) = gaussianReal 0 v := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
  have h := integral_map measurable_neg.aemeasurable (hmap ▸ hf_int.aestronglyMeasurable)
  rw [hmap] at h
  have hpt : ∫ z, f (-z) ∂gaussianReal 0 v = -∫ z, f z ∂gaussianReal 0 v := by
    simp_rw [hodd]; exact integral_neg _
  linarith

private lemma integral_mul_sin_gaussianReal (t : ℝ) :
    ∫ z, z * Real.sin (t * z) ∂gaussianReal 0 1 = t * Real.exp (-t ^ 2 / 2) := by
  let γ := gaussianReal 0 1
  let F : ℝ → ℝ → ℝ := fun s z ↦ Real.cos (s * z)
  let F' : ℝ → ℝ → ℝ := fun s z ↦ -(z * Real.sin (s * z))
  have hF_meas (s : ℝ) : AEStronglyMeasurable (F s) γ :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
  have hF'_meas (s : ℝ) : AEStronglyMeasurable (F' s) γ :=
    (continuous_id.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).neg.measurable.aestronglyMeasurable
  have hF_int : Integrable (F t) γ := Integrable.of_bound (hF_meas t) 1
    (.of_forall fun z ↦ by simpa [F] using Real.abs_cos_le_one (t * z))
  have h_bd : ∀ᵐ z ∂γ, ∀ s ∈ (Set.univ : Set ℝ), ‖F' s z‖ ≤ |z| :=
    .of_forall fun z s _ ↦ by
      dsimp only [F']; rw [Real.norm_eq_abs, abs_neg, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_sin_le_one _)
  have h_diff : ∀ᵐ z ∂γ, ∀ s ∈ (Set.univ : Set ℝ), HasDerivAt (fun s ↦ F s z) (F' s z) s :=
    .of_forall fun z s _ ↦ by
      dsimp only [F, F']
      exact (((hasDerivAt_id s).mul_const z).cos).congr_deriv (by simp [mul_comm])
  have hd1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem (.of_forall hF_meas)
    hF_int (hF'_meas t) h_bd (TauCeti.Probability.integrable_abs_gaussianReal 0 1) h_diff).2
  rw [show (fun s ↦ ∫ z, F s z ∂γ) = fun s ↦ Real.exp (-s ^ 2 / 2) from
    funext TauCeti.Probability.integral_cos_gaussianReal] at hd1
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-(2 * t ^ 1) / 2)) t :=
      ((hasDerivAt_pow 2 t).neg.div_const 2).exp
    exact h0.congr_deriv (by ring)
  have heq := hd1.unique hd2
  dsimp only [F'] at heq; rw [integral_neg] at heq; linarith

private lemma integral_mul_cos_shift_gaussianReal {α : ℝ} (hα : 0 < α) (μ y : ℝ) :
    (2 / Real.sqrt α) * ∫ z, z * Real.cos (μ * (y + Real.sqrt α * z)) ∂gaussianReal 0 1 =
      -2 * μ * Real.exp (-α * μ ^ 2 / 2) * Real.sin (μ * y) := by
  let γ := gaussianReal 0 1; let lam := μ * Real.sqrt α
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hcos_int : Integrable (fun z : ℝ ↦ z * Real.cos (lam * z)) γ :=
    habs.mono' (continuous_id.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_cos_le_one _))
  have hsin_int : Integrable (fun z : ℝ ↦ z * Real.sin (lam * z)) γ :=
    habs.mono' (continuous_id.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_sin_le_one _))
  have hcos_zero : ∫ z, z * Real.cos (lam * z) ∂γ = 0 :=
    integral_odd_gaussianReal_zero hcos_int fun z ↦ by rw [mul_neg, Real.cos_neg, neg_mul]
  have hexp (z : ℝ) : z * Real.cos (μ * (y + Real.sqrt α * z)) =
      Real.cos (μ * y) * (z * Real.cos (lam * z)) -
        Real.sin (μ * y) * (z * Real.sin (lam * z)) := by
    rw [show μ * (y + Real.sqrt α * z) = μ * y + lam * z by dsimp [lam]; ring, Real.cos_add]; ring
  simp_rw [hexp]
  rw [integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
    integral_const_mul, integral_const_mul, hcos_zero, integral_mul_sin_gaussianReal,
    mul_zero, zero_sub]
  dsimp only [lam]
  have hsq : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  rw [show (μ * Real.sqrt α) ^ 2 = α * μ ^ 2 by rw [mul_pow, Real.sq_sqrt hα.le]; ring]
  field_simp [hsq]


/-- Bounded continuous Weierstrass counterexample to the `O(1 / (B √α))` reducible-variance bound:
there exists a bounded continuous estimator `g : Euc 1 → Euc 1` belonging to
`L⁴(elevatedNormalLaw 0 1 β)` for every `β`, such that for every `B > 0` and every normal-means
coupled-bootstrap realization `(Y, ω)` with `θ = 0` and `σ = 1`,
`RVar(CB_α(g)) - (4 / (B α)) E‖Y - g(Y)‖^2` is not `O(1 / (B √α))` as `α → 0⁺`. -/
theorem exists_continuous_memLp_four_not_isBigO_reducibleVariance :
    ∃ g : Euc 1 → Euc 1, Continuous g ∧ (∀ β : ℝ, MemLp g 4 (elevatedNormalLaw 0 1 β)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ},
        0 < B → ∀ {Y : Ω → Euc 1} {ω : Fin B → Ω → Euc 1},
        Measurable Y → (∀ b, Measurable (ω b)) →
        HasLaw Y (normalMeansLaw 0 1) P → (∀ b, HasLaw (ω b) (normalMeansLaw 0 1) P) →
        IndepFun Y (fun x b ↦ ω b x) P → iIndepFun ω P →
        ¬ ((fun α ↦ reducibleVariance P Y (cbEstimator 1 α Y ω g) -
            (4 * (1 : ℝ) ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw 0 1)
          =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α))) := by
  let r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hr4 : r ^ 4 = 1 / 2 := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul zero_le_two,
      show (-(1 : ℝ) / 4) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have h2r_ge : 5 / 2 ≤ (2 * r) ^ 2 := by
    have hsq : ((2 * r) ^ 2) ^ 2 = 8 := by calc
      ((2 * r) ^ 2) ^ 2 = 16 * r ^ 4 := by ring
      _ = 8 := by rw [hr4]; norm_num
    nlinarith [sq_nonneg ((2 * r) ^ 2 - 5 / 2), show (0 : ℝ) ≤ (2 * r) ^ 2 by positivity]
  have hsum_r : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr_pos.le hr_lt1
  let g₀ : ℝ → ℝ := fun t ↦ ∑' k : ℕ, r ^ k * Real.cos ((2 : ℝ) ^ k * t)
  have hterm_bd (k : ℕ) (t : ℝ) : ‖r ^ k * Real.cos ((2 : ℝ) ^ k * t)‖ ≤ r ^ k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr_pos k)]
    exact mul_le_of_le_one_right (pow_nonneg hr_pos.le k) (Real.abs_cos_le_one _)
  have hg₀_cont : Continuous g₀ := continuous_tsum
    (fun k ↦ continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    hsum_r hterm_bd
  let M₀ : ℝ := (1 - r)⁻¹
  have hM₀_nn : 0 ≤ M₀ := inv_nonneg.mpr (sub_nonneg.mpr hr_lt1.le)
  have hg₀_bdd (t : ℝ) : |g₀ t| ≤ M₀ := by
    have hs := hsum_r.of_norm_bounded (fun k ↦ hterm_bd k t)
    exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs.norm).trans
      ((Summable.tsum_le_tsum (fun k ↦ hterm_bd k t) hs.norm hsum_r).trans_eq
        (tsum_geometric_of_lt_one hr_pos.le hr_lt1))
  let g : Euc 1 → Euc 1 := fun y ↦ g₀ (y 0) • EuclideanSpace.single 0 1
  have hg_cont : Continuous g :=
    (hg₀_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).smul continuous_const
  have hg4_all (β : ℝ) : MemLp g 4 (elevatedNormalLaw 0 1 β) :=
    MemLp.of_bound hg_cont.measurable.aestronglyMeasurable M₀ (.of_forall fun y ↦ by
      dsimp only [g]; rw [norm_smul, Real.norm_eq_abs]; simpa using hg₀_bdd (y 0))
  refine ⟨g, hg_cont, hg4_all, ?_⟩
  intro Ω _ P _ B hB Y ω hY_m hω_m hY hω hYω hω_ind hBigO
  let P1 := canonicalMeasure (0 : Euc 1) 1 1; let γ := gaussianReal 0 1
  obtain ⟨C₁, hC₁_pos, hstein⟩ := stein_sq_le_of_bounded_continuous hg₀_cont hM₀_nn hg₀_bdd
  obtain ⟨C₂, hC₂_ev⟩ := hBigO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₂_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hC₂_ev
  let M₂ := max C₂ 0
  let ψ : ℝ → ℝ → ℝ := fun α y ↦ (2 / Real.sqrt α) * ∫ z, z * g₀ (y + Real.sqrt α * z) ∂γ
  have hψ_hasSum {α : ℝ} (hα : 0 < α) (y : ℝ) :
      HasSum (fun k : ℕ ↦ -2 * (2 * r) ^ k * Real.exp (-α * (4 : ℝ) ^ k / 2) *
        Real.sin ((2 : ℝ) ^ k * y)) (ψ α y) := by
    let F : ℕ → ℝ → ℝ := fun k z ↦ z * (r ^ k * Real.cos ((2 : ℝ) ^ k * (y + Real.sqrt α * z)))
    have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) γ :=
      (continuous_id.mul (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))))))
        |>.measurable.aestronglyMeasurable
    have hF_bd (k : ℕ) : ∀ᵐ z ∂γ, ‖F k z‖ ≤ r ^ k * |z| := .of_forall fun z ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, mul_comm |z|]
      exact mul_le_mul_of_nonneg_right (hterm_bd k _) (abs_nonneg z)
    have hdom_int : Integrable (fun z : ℝ ↦ ∑' k : ℕ, r ^ k * |z|) γ := by
      simp_rw [tsum_mul_right, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
      exact (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _
    have hlim : ∀ᵐ z ∂γ, HasSum (fun k ↦ F k z) (z * g₀ (y + Real.sqrt α * z)) :=
      .of_forall fun z ↦ (hsum_r.of_norm_bounded fun k ↦ hterm_bd k _).hasSum.mul_left z
    have hint_sum : HasSum (fun k : ℕ ↦ (2 / Real.sqrt α) * ∫ z, F k z ∂γ) (ψ α y) :=
      HasSum.mul_left (2 / Real.sqrt α)
        (MeasureTheory.hasSum_integral_of_dominated_convergence
          (fun k z ↦ r ^ k * |z|) hF_meas hF_bd (.of_forall fun z ↦ hsum_r.mul_right |z|)
          hdom_int hlim)
    have hfun : (fun k : ℕ ↦ (2 / Real.sqrt α) * ∫ z, F k z ∂γ) = fun k ↦
        -2 * (2 * r) ^ k * Real.exp (-α * (4 : ℝ) ^ k / 2) * Real.sin ((2 : ℝ) ^ k * y) := by
      ext k; dsimp only [F]
      have hex : (fun z : ℝ ↦ z * (r ^ k * Real.cos ((2 : ℝ) ^ k * (y + Real.sqrt α * z)))) =
          fun z ↦ r ^ k * (z * Real.cos ((2 : ℝ) ^ k * (y + Real.sqrt α * z))) := by ext z; ring
      rw [hex, integral_const_mul, ← mul_assoc, mul_comm (2 / Real.sqrt α) (r ^ k), mul_assoc,
        integral_mul_cos_shift_gaussianReal hα ((2 : ℝ) ^ k) y, mul_pow,
        show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
    exact hfun ▸ hint_sum
  let κ : ℝ := gaussianPDFReal 0 1 Real.pi * Real.pi * Real.exp (-1 / 2) ^ 2
  have hκ_pos : 0 < κ := mul_pos (mul_pos
    (ProbabilityTheory.gaussianPDFReal_pos 0 (1 : ℝ≥0) Real.pi one_ne_zero) Real.pi_pos)
    (pow_pos (Real.exp_pos _) 2)
  have hS_lb (m : ℕ) (hm : 1 ≤ m) :
      κ * ((2 * r) ^ 2) ^ m ≤ ∫ y, (ψ ((4 : ℝ)⁻¹ ^ m) y) ^ 2 ∂γ := by
    let α : ℝ := (4 : ℝ)⁻¹ ^ m
    have hα : 0 < α := by positivity
    let μI := volume.restrict (Set.Ioc 0 Real.pi)
    let G : ℕ → ℝ → ℝ := fun k y ↦ 2 * (2 * r) ^ k * Real.exp (-α * (4 : ℝ) ^ k / 2) *
      (Real.sin ((2 : ℝ) ^ k * y) * Real.sin ((2 : ℝ) ^ m * y))
    have hG_meas (k : ℕ) : AEStronglyMeasurable (G k) μI :=
      (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
        |>.measurable.aestronglyMeasurable
    have hr2_lt1 : r / 2 < 1 := by linarith
    have hsum_r2 : Summable (fun k : ℕ ↦ (4 / α) * (r / 2) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) hr2_lt1).mul_left (4 / α)
    have hG_bd (k : ℕ) : ∀ᵐ y ∂μI, ‖G k y‖ ≤ (4 / α) * (r / 2) ^ k := .of_forall fun y ↦ by
      dsimp only [G]
      have hexp_le : Real.exp (-α * (4 : ℝ) ^ k / 2) ≤ 2 / (α * (4 : ℝ) ^ k) := by
        have hpos_x : 0 < α * (4 : ℝ) ^ k := by positivity
        have h1 : α * (4 : ℝ) ^ k / 2 ≤ Real.exp (α * (4 : ℝ) ^ k / 2) :=
          by linarith [Real.add_one_le_exp (α * (4 : ℝ) ^ k / 2)]
        have hprod : (α * (4 : ℝ) ^ k / 2) * Real.exp (-α * (4 : ℝ) ^ k / 2) ≤ 1 := by
          calc
            (α * (4 : ℝ) ^ k / 2) * Real.exp (-α * (4 : ℝ) ^ k / 2)
              ≤ Real.exp (α * (4 : ℝ) ^ k / 2) * Real.exp (-α * (4 : ℝ) ^ k / 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
            _ = 1 := by rw [← Real.exp_add, show α * 4 ^ k / 2 + -α * 4 ^ k / 2 = 0 by ring,
                Real.exp_zero]
        rw [le_div_iff₀ hpos_x]; linarith
      have hsin_le : |Real.sin ((2 : ℝ) ^ k * y) * Real.sin ((2 : ℝ) ^ m * y)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          (Real.abs_sin_le_one _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
        0 < 2 * (2 * r) ^ k * Real.exp (-α * (4 : ℝ) ^ k / 2))]
      calc
        2 * (2 * r) ^ k * Real.exp (-α * (4 : ℝ) ^ k / 2) *
            |Real.sin ((2 : ℝ) ^ k * y) * Real.sin ((2 : ℝ) ^ m * y)|
          ≤ 2 * (2 * r) ^ k * (2 / (α * (4 : ℝ) ^ k)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hsin_le
              (abs_nonneg _) (by positivity)
        _ = (4 / α) * (r / 2) ^ k := by
            rw [mul_one, div_pow, mul_pow]
            field_simp [hα.ne', show (2 : ℝ) ^ k ≠ 0 by positivity,
              show (4 : ℝ) ^ k ≠ 0 by positivity]
            rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
              rw [← mul_pow]; norm_num]; ring
    have hdom_μI : Integrable (fun _ : ℝ ↦ ∑' k : ℕ, (4 / α) * (r / 2) ^ k) μI :=
      integrableOn_const (by simp)
    have hlim_G : ∀ᵐ y ∂μI, HasSum (fun k ↦ G k y) (ψ α y * (-Real.sin ((2 : ℝ) ^ m * y))) :=
      .of_forall fun y ↦ by
        have h1 := (hψ_hasSum hα y).mul_right (-Real.sin ((2 : ℝ) ^ m * y))
        have hf : (fun k : ℕ ↦ (-2 * (2 * r) ^ k * Real.exp (-α * (4 : ℝ) ^ k / 2) *
            Real.sin ((2 : ℝ) ^ k * y)) * (-Real.sin ((2 : ℝ) ^ m * y))) = fun k ↦ G k y := by
          ext k; dsimp only [G]; ring
        exact hf ▸ h1
    have hint_G := MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ (4 / α) * (r / 2) ^ k) hG_meas hG_bd (.of_forall fun _ ↦ hsum_r2) hdom_μI hlim_G
    let cm : ℝ := Real.exp (-1 / 2) * (2 * r) ^ m
    have hcm_nn : 0 ≤ cm := by positivity
    have hGk_val (k : ℕ) : ∫ y, G k y ∂μI = if k = m then Real.pi * cm else 0 := by
      dsimp only [G, μI]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        show (2 : ℝ) ^ k = (((2 : ℤ) ^ k : ℤ) : ℝ) by push_cast; rfl,
        show (2 : ℝ) ^ m = (((2 : ℤ) ^ m : ℤ) : ℝ) by push_cast; rfl,
        TauCeti.integral_sin_int_mul_mul_sin_int_mul ((2 : ℤ) ^ k) ((2 : ℤ) ^ m)]
      have hne_neg : (2 : ℤ) ^ k ≠ -(2 : ℤ) ^ m := by
        linarith [pow_pos (by decide : (0 : ℤ) < 2) k, pow_pos (by decide : (0 : ℤ) < 2) m]
      have hiff : (2 : ℤ) ^ k = (2 : ℤ) ^ m ↔ k = m :=
        ⟨fun h ↦ Nat.pow_right_injective (a := 2) (by norm_num) (by exact_mod_cast h),
          fun h ↦ by rw [h]⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_neg, sub_zero]
      simp only [hiff]
      split_ifs with h2
      · dsimp only [cm, α]
        rw [h2, inv_pow, neg_mul, inv_mul_cancel₀ (by positivity)]; ring
      · simp
    simp_rw [hGk_val] at hint_G
    have hIm : ∫ y, ψ α y * (-Real.sin ((2 : ℝ) ^ m * y)) ∂μI = Real.pi * cm :=
      hint_G.unique (hasSum_ite_eq m (Real.pi * cm))
    have hψ_sm : StronglyMeasurable (ψ α) :=
      ((continuous_snd.mul (hg₀_cont.comp (continuous_fst.add
        (continuous_const.mul continuous_snd)))).measurable.stronglyMeasurable.integral_prod_right')
        |>.const_mul _
    let Bψ : ℝ := (2 / Real.sqrt α) * (M₀ * ∫ z, |z| ∂γ)
    have hψ_bdd (y : ℝ) : |ψ α y| ≤ Bψ := by
      dsimp only [ψ, Bψ]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt α)]
      refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (by positivity)
      rw [← integral_const_mul]
      have hlhs : Integrable (fun z : ℝ ↦ |z * g₀ (y + Real.sqrt α * z)|) γ :=
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M₀).mono'
          (continuous_id.mul (hg₀_cont.comp (continuous_const.add
            (continuous_const.mul continuous_id)))).abs.measurable.aestronglyMeasurable
          (.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, mul_comm M₀]
            exact mul_le_mul_of_nonneg_left (hg₀_bdd _) (abs_nonneg z))
      exact integral_mono_ae hlhs
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M₀)
        (.of_forall fun z ↦ by
          dsimp only; rw [abs_mul, mul_comm M₀]
          exact mul_le_mul_of_nonneg_left (hg₀_bdd _) (abs_nonneg z))
    have hψ2_μI : Integrable (fun y ↦ (ψ α y) ^ 2) μI :=
      (integrableOn_const (C := Bψ ^ 2) (by simp)).mono' (hψ_sm.pow 2).aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bdd y) 2)
    have hprod_μI : Integrable (fun y ↦ ψ α y * (-Real.sin ((2 : ℝ) ^ m * y))) μI :=
      (integrableOn_const (C := Bψ) (by simp)).mono'
        ((hψ_sm.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).neg.measurable.stronglyMeasurable)
          |>.aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_neg]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hψ_bdd y))
    have hIoc_lb : Real.pi * cm ^ 2 ≤ ∫ y, (ψ α y) ^ 2 ∂μI := by
      have hsub_int : Integrable
          (fun y ↦ 2 * cm * (ψ α y * (-Real.sin ((2 : ℝ) ^ m * y))) - cm ^ 2) μI :=
        (hprod_μI.const_mul (2 * cm)).sub (integrableOn_const (C := cm ^ 2) (by simp))
      have hmono := integral_mono_ae hsub_int hψ2_μI (.of_forall fun y ↦ by
        dsimp only
        have hsq := sq_nonneg (ψ α y - cm * (-Real.sin ((2 : ℝ) ^ m * y)))
        have hs2 : (Real.sin ((2 : ℝ) ^ m * y)) ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (Real.abs_sin_le_one ((2 : ℝ) ^ m * y)) 2
        nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg cm)])
      rw [integral_sub (hprod_μI.const_mul (2 * cm)) (integrableOn_const (by simp)),
        integral_const_mul, hIm, integral_const, show μI.real Set.univ = Real.pi by
          simp [μI, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal Real.pi_pos.le],
        smul_eq_mul] at hmono
      linarith
    have hψ2_smul_int : Integrable (fun y ↦ gaussianPDFReal 0 1 y * (ψ α y) ^ 2) volume := by
      have h1 := (ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul (Bψ ^ 2)
      refine h1.mono' ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).stronglyMeasurable.mul
        (hψ_sm.pow 2)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)
        (sq_nonneg _)), mul_comm (Bψ ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bdd y) 2)
        (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul]
    calc
      κ * ((2 * r) ^ 2) ^ m
        = gaussianPDFReal 0 1 Real.pi * (Real.pi * cm ^ 2) := by
            dsimp only [κ, cm]
            rw [mul_pow (Real.exp (-1 / 2)), ← pow_mul, mul_comm 2 m, pow_mul]; ring
      _ ≤ gaussianPDFReal 0 1 Real.pi * ∫ y, (ψ α y) ^ 2 ∂μI :=
            mul_le_mul_of_nonneg_left hIoc_lb
              (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 Real.pi)
      _ = ∫ y in Set.Ioc 0 Real.pi, gaussianPDFReal 0 1 Real.pi * (ψ α y) ^ 2 :=
            (integral_const_mul _ _).symm
      _ ≤ ∫ y in Set.Ioc 0 Real.pi, gaussianPDFReal 0 1 y * (ψ α y) ^ 2 :=
            setIntegral_mono_on (hψ2_μI.const_mul _) hψ2_smul_int.integrableOn measurableSet_Ioc
              fun y hy ↦ mul_le_mul_of_nonneg_right
                (gaussianPDFReal_anti_nonneg hy.1.le hy.2) (sq_nonneg _)
      _ ≤ ∫ y, gaussianPDFReal 0 1 y * (ψ α y) ^ 2 :=
            setIntegral_le_integral hψ2_smul_int
              (.of_forall fun y ↦ mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)
                (sq_nonneg _))
  have htend_4 : Tendsto (fun m : ℕ ↦ (4 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have htend_54 : Tendsto (fun m : ℕ ↦ (5 / 4 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m, ⟨hm1, hm_half⟩, hm_δ, hm_big⟩ :=
    (((eventually_ge_atTop 1).and ((tendsto_order.mp htend_4).2 (1 / 2) (by norm_num))).and
      (((tendsto_order.mp htend_4).2 δ hδ_pos).and
        (htend_54.eventually_gt_atTop ((C₁ + M₂) / κ)))).exists
  let αm : ℝ := (4 : ℝ)⁻¹ ^ m
  have hαm_pos : 0 < αm := by positivity
  have hsq_αm : Real.sqrt αm = (2 : ℝ)⁻¹ ^ m := by
    dsimp only [αm]
    rw [show (4 : ℝ)⁻¹ ^ m = ((2 : ℝ)⁻¹ ^ m) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hscale : reducibleVariance P Y (cbEstimator 1 αm Y ω g) -
      (4 * (1 : ℝ) ^ 2 / ((B : ℝ) * αm)) * (∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw 0 1) =
      (B : ℝ)⁻¹ * (reducibleVariance P1 canonicalY
        (cbEstimator 1 αm canonicalY canonicalNoise g) -
        (4 / αm) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw 0 1) := by
    have hrP := reducibleVariance_cbEstimator_eq_inv_mul hB hαm_pos hY_m hω_m hY hω hYω hω_ind
      hg_cont.measurable (hg4_all αm)
    have hr1 := reducibleVariance_cbEstimator_eq_inv_mul (P := P1) (θ := 0) (σ := 1)
      (Y := canonicalY) (ω := canonicalNoise) zero_lt_one hαm_pos measurable_fst
      (fun b ↦ (measurable_pi_apply b).comp measurable_snd)
      (hasLaw_canonicalY 0 1 1) (hasLaw_canonicalNoise 0 1)
      (indepFun_canonicalY_canonicalNoise_pi 0 1 1) (iIndepFun_canonicalNoise 0 1 1)
      hg_cont.measurable (hg4_all αm)
    rw [Nat.cast_one, inv_one, one_mul] at hr1
    rw [hrP, ← hr1, mul_sub]; congr 1
    field_simp [hB_pos.ne', hαm_pos.ne']
  have hbd_P := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hαm_pos]; exact hm_δ) hαm_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((B : ℝ) * Real.sqrt αm)),
    hscale, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)] at hbd_P
  have hbd_M₂ : |reducibleVariance P1 canonicalY (cbEstimator 1 αm canonicalY canonicalNoise g) -
      (4 / αm) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw 0 1| ≤ M₂ / Real.sqrt αm := by
    have h1 := mul_le_mul_of_nonneg_left
      (hbd_P.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))) hB_pos.le
    calc
      _ = (B : ℝ) * ((B : ℝ)⁻¹ * |reducibleVariance P1 canonicalY
          (cbEstimator 1 αm canonicalY canonicalNoise g) -
          (4 / αm) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw 0 1|) := by field_simp [hB_pos.ne']
      _ ≤ (B : ℝ) * (M₂ * (1 / ((B : ℝ) * Real.sqrt αm))) := h1
      _ = M₂ / Real.sqrt αm := by field_simp [hB_pos.ne']
  have hS_ub : ∫ y, (ψ αm y) ^ 2 ∂γ ≤ (C₁ + M₂) * (2 : ℝ) ^ m := by
    have hst := hstein αm ⟨hαm_pos, hm_half⟩
    have hneg := neg_le_abs (reducibleVariance P1 canonicalY
      (cbEstimator 1 αm canonicalY canonicalNoise g) -
      (4 / αm) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw 0 1)
    have hsum : C₁ / Real.sqrt αm + M₂ / Real.sqrt αm = (C₁ + M₂) * (2 : ℝ) ^ m := by
      rw [← add_div, hsq_αm, inv_pow, div_inv_eq_mul]
    linarith
  have hpow_lb : (2 : ℝ) ^ m * (5 / 4 : ℝ) ^ m ≤ ((2 * r) ^ 2) ^ m := by
    rw [← mul_pow, show (2 : ℝ) * (5 / 4) = 5 / 2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) h2r_ge m
  have hcontr : κ * (5 / 4 : ℝ) ^ m ≤ C₁ + M₂ := by
    have h1 : (κ * (5 / 4 : ℝ) ^ m) * (2 : ℝ) ^ m ≤ (C₁ + M₂) * (2 : ℝ) ^ m := by
      calc
        (κ * (5 / 4 : ℝ) ^ m) * (2 : ℝ) ^ m
          = κ * ((2 : ℝ) ^ m * (5 / 4 : ℝ) ^ m) := by ring
        _ ≤ κ * ((2 * r) ^ 2) ^ m := mul_le_mul_of_nonneg_left hpow_lb hκ_pos.le
        _ ≤ ∫ y, (ψ αm y) ^ 2 ∂γ := hS_lb m hm1
        _ ≤ (C₁ + M₂) * (2 : ℝ) ^ m := hS_ub
    exact le_of_mul_le_mul_right h1 (by positivity)
  linarith [(div_lt_iff₀ hκ_pos).mp hm_big]


end Papers.arxiv_2111_09447
