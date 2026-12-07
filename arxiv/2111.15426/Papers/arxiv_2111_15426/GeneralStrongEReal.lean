module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Darbon, Gabriel P. Langlois,
   "Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual
   hybrid gradient algorithms", arXiv:2111.15426, https://arxiv.org/abs/2111.15426. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_15426.Convergence
public import Papers.arxiv_2111_15426.ExplicitAlgorithm
public import Papers.arxiv_2111_15426.GeneralConvexPenalty
public import Papers.arxiv_2111_15426.LassoIterateConvergence
public import Papers.arxiv_2111_15426.Problem
public import TauCeti.Analysis.Convex.EffectiveDomain

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2111_15426.SaddlePoint
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Data.EReal.Operations

/-!
# Extended-Real Strongly Convex Penalties for Nonlinear PDHG Logistic Regression

Extends Section 3 (`2_methodology.tex`, line 94) to arbitrary proper, lower semicontinuous,
$\mu$-strongly convex extended-real penalties $R : \mathbb{R}^n \to \overline{\mathbb{R}}$
($\mu > 0$), where strong convexity means that
$R_0(\theta) := R(\theta) - \frac{\mu}{2}\|\theta\|_2^2$ has a convex real epigraph.
This unifies finite-valued strongly convex penalties (from `GeneralStrongPenalty.lean`) with
constrained/indicator-type strongly convex penalties (taking $+\infty$ outside a closed convex
domain) on the `genObjective`, `genLagrangian`, `IsGenSaddlePoint`, and `genConvexPrimalNext`
carriers from `GeneralConvexPenalty.lean`.

## Main declarations

- `Papers.arxiv_2111_15426.quadSub`: quadratic shift
  $\theta \mapsto R(\theta) - \frac{\mu}{2}\|\theta\|_2^2$.
- `Papers.arxiv_2111_15426.existsUnique_isMinOn_genObjective_of_strongConvex`,
  `Papers.arxiv_2111_15426.existsUnique_isGenSaddlePoint_of_strongConvex`:
  quadratic coercivity, existence and uniqueness of the global primal minimizer and saddle point.
- `Papers.arxiv_2111_15426.genStrongERealPrimalStep_variational_real`,
  `Papers.arxiv_2111_15426.genStrongERealSeq`:
  strong proximal variational inequality with modulus $m\mu$ for `genConvexPrimalNext` and the
  constant-stepsize nonlinear PDHG sequence.
- `Papers.arxiv_2111_15426.genStrongEReal_linear_convergence`,
  `Papers.arxiv_2111_15426.genStrongEReal_linear_convergence_canonical`,
  `Papers.arxiv_2111_15426.genStrongEReal_complexity_log_canonical`,
  `Papers.arxiv_2111_15426.genStrongEReal_tendsto_residual_zero_canonical`:
  sharp $m/4$ linear convergence, $O(\log(1/\varepsilon))$ iteration complexity, and primal–dual
  iterate/residual convergence for extended-real strongly convex penalties.
- `Papers.arxiv_2111_15426.nonVacuity_witness_genStrongEReal`:
  concrete non-degenerate $m = 6, n = 2$ witness using a box-constrained quadratic penalty
  taking `⊤` outside $[-1, 1]^2$.

## Source correspondence

- `2_methodology.tex`, Section 3 (line 94): general strongly convex penalty extension of
  Eq. (6) and Eq. (10).
- Uses the sharp $m/4$ effective Lipschitz constant in `elasticNetContractRho`.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section GeneralStrongEReal

/-! ### 1. Quadratic shift, convexity, coercivity, and unique saddle points -/

/-- Quadratic shift of an extended-real penalty:
$R_0(\theta) = R(\theta) - \frac{\mu}{2}\|\theta\|_2^2$. -/
@[expose] noncomputable def quadSub {n : ℕ} (μ : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) : EReal :=
  R θ - (((μ / 2) * ‖θ‖ ^ 2 : ℝ) : EReal)

lemma quadSub_def {n : ℕ} (μ : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) :
    quadSub μ R θ = R θ - (((μ / 2) * ‖θ‖ ^ 2 : ℝ) : EReal) := rfl

lemma quadSub_ne_bot {n : ℕ} (μ : ℝ) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ θ, R θ ≠ ⊥) (θ : EuclideanSpace ℝ (Fin n)) :
    quadSub μ R θ ≠ ⊥ := by
  rw [quadSub_def]
  intro h
  rcases eq_or_ne (R θ) ⊥ with hbot' | hbot'
  · exact hbot θ hbot'
  · by_cases htop : R θ = ⊤
    · rw [htop, EReal.top_sub_coe] at h
      simp at h
    · rw [← EReal.coe_toReal htop hbot', ← EReal.coe_sub] at h
      exact EReal.coe_ne_bot _ h

lemma quadSub_eq_top_iff {n : ℕ} (μ : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) :
    quadSub μ R θ = ⊤ ↔ R θ = ⊤ := by
  rw [quadSub_def]
  constructor
  · intro h
    by_contra hne
    rcases eq_or_ne (R θ) ⊥ with hbot | hbot
    · simp [hbot] at h
    · rw [← EReal.coe_toReal hne hbot, ← EReal.coe_sub] at h
      exact EReal.coe_ne_top _ h
  · intro h
    rw [h, EReal.top_sub_coe]

lemma eq_quadSub_add {n : ℕ} (μ : ℝ) {R : EuclideanSpace ℝ (Fin n) → EReal}
    {θ : EuclideanSpace ℝ (Fin n)} (hbot : R θ ≠ ⊥) :
    R θ = quadSub μ R θ + (((μ / 2) * ‖θ‖ ^ 2 : ℝ) : EReal) := by
  rw [quadSub_def]
  by_cases htop : R θ = ⊤
  · rw [htop, EReal.top_sub_coe, EReal.top_add_coe]
  · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    ring

lemma isProper_quadSub {n : ℕ} (μ : ℝ) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R) :
    TauCeti.IsProper (quadSub μ R) := by
  refine TauCeti.isProper_iff.mpr ⟨quadSub_ne_bot μ hR_prop.ne_bot, ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := hR_prop.exists_ne_top
  exact ⟨θ₀, (quadSub_eq_top_iff μ R θ₀).not.mpr hθ₀⟩

private lemma lowerSemicontinuous_add_coe {E : Type*} [TopologicalSpace E] {R : E → EReal}
    {g : E → ℝ} (hR : LowerSemicontinuous R) (hg : Continuous g) :
    LowerSemicontinuous (fun θ ↦ R θ + (g θ : EReal)) := by
  intro θ a ha
  cases a with
  | top => exact absurd ha (not_lt_of_ge le_top)
  | bot =>
    have hbot_θ : ⊥ < R θ := by
      rw [bot_lt_iff_ne_bot]
      intro h; dsimp only at ha; rw [h, EReal.bot_add] at ha; exact lt_irrefl _ ha
    filter_upwards [(hR.isOpen_preimage ⊥).mem_nhds hbot_θ] with z hz
    change ⊥ < R z at hz
    change ⊥ < R z + (g z : EReal)
    rw [bot_lt_iff_ne_bot] at hz ⊢
    cases hRz : R z with
    | bot => exact absurd hRz hz
    | coe s => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
    | top => rw [EReal.top_add_coe]; simp
  | coe r =>
    have hlt_iff : ∀ (x : EReal) (t : ℝ),
        ((r - t : ℝ) : EReal) < x ↔ (r : EReal) < x + (t : EReal) := by
      intro x t
      cases x with
      | bot => simp
      | top => rw [EReal.top_add_coe]; exact iff_of_true (EReal.coe_lt_top _) (EReal.coe_lt_top _)
      | coe s =>
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
        exact sub_lt_iff_lt_add
    have hθ : ((r - g θ : ℝ) : EReal) < R θ := (hlt_iff (R θ) (g θ)).mpr ha
    cases hRθ : R θ with
    | bot => rw [hRθ] at hθ; exact absurd hθ (not_lt_of_ge bot_le)
    | top =>
      have hopenR : ((r - (g θ - 1) : ℝ) : EReal) < R θ := by
        rw [hRθ]; exact EReal.coe_lt_top _
      filter_upwards [(hR.isOpen_preimage ((r - (g θ - 1) : ℝ) : EReal)).mem_nhds hopenR,
        hg.continuousAt.eventually
          (Ioo_mem_nhds (by linarith : g θ - 1 < g θ) (by linarith : g θ < g θ + 1))]
        with z hzR hzg
      refine (hlt_iff (R z) (g z)).mp (lt_of_le_of_lt ?_ hzR)
      rw [EReal.coe_le_coe_iff]
      linarith [hzg.1]
    | coe s =>
      rw [hRθ, EReal.coe_lt_coe_iff] at hθ
      let δ : ℝ := (s - (r - g θ)) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hopenR : ((s - δ : ℝ) : EReal) < R θ := by
        rw [hRθ, EReal.coe_lt_coe_iff]; dsimp [δ]; linarith
      filter_upwards [(hR.isOpen_preimage ((s - δ : ℝ) : EReal)).mem_nhds hopenR,
        hg.continuousAt.eventually (Metric.ball_mem_nhds (g θ) hδ)] with z hzR hzg
      rw [Real.dist_eq, abs_lt] at hzg
      refine (hlt_iff (R z) (g z)).mp (lt_of_le_of_lt ?_ hzR)
      rw [EReal.coe_le_coe_iff]
      dsimp [δ] at hzg ⊢
      linarith [hzg.1]

lemma lowerSemicontinuous_quadSub {n : ℕ} (μ : ℝ) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_lsc : LowerSemicontinuous R) :
    LowerSemicontinuous (quadSub μ R) := by
  have hfun : quadSub μ R = fun θ ↦ R θ + ((-((μ / 2) * ‖θ‖ ^ 2) : ℝ) : EReal) := by
    ext θ; rw [quadSub_def, EReal.coe_neg]; rfl
  rw [hfun]
  exact lowerSemicontinuous_add_coe hR_lsc (by fun_prop)

lemma convex_epigraph_of_convex_quadSub {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2}) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp_top : R p.1 ≠ ⊤ := fun ht ↦ by
    rw [ht] at hp; exact not_le_of_gt (EReal.coe_lt_top p.2) hp
  have hq_top : R q.1 ≠ ⊤ := fun ht ↦ by
    rw [ht] at hq; exact not_le_of_gt (EReal.coe_lt_top q.2) hq
  have hp_bot := hR_prop.ne_bot p.1
  have hq_bot := hR_prop.ne_bot q.1
  have hp₀ : (p.1, p.2 - (μ / 2) * ‖p.1‖ ^ 2) ∈
      {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2} := by
    dsimp only [Set.mem_ofPred_eq]
    rw [quadSub_def, ← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hp_top hp_bot, EReal.coe_le_coe_iff] at hp
    linarith
  have hq₀ : (q.1, q.2 - (μ / 2) * ‖q.1‖ ^ 2) ∈
      {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2} := by
    dsimp only [Set.mem_ofPred_eq]
    rw [quadSub_def, ← EReal.coe_toReal hq_top hq_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hq_top hq_bot, EReal.coe_le_coe_iff] at hq
    linarith
  have hcomb := hR_sconv hp₀ hq₀ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hcomb
  have hc_top : R (a • p.1 + b • q.1) ≠ ⊤ :=
    (quadSub_eq_top_iff μ R (a • p.1 + b • q.1)).not.mp
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb)
  have hc_bot := hR_prop.ne_bot (a • p.1 + b • q.1)
  rw [quadSub_def, ← EReal.coe_toReal hc_top hc_bot, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hcomb
  have hsq_conv : ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin n) ↦ (μ / 2) * ‖θ‖ ^ 2) := by
    have h1 : StrongConvexOn Set.univ μ (fun θ : EuclideanSpace ℝ (Fin n) ↦ (μ / 2) * ‖θ‖ ^ 2) :=
      strongConvexOn_iff_convex.mpr (by
        convert convexOn_const (0 : ℝ) convex_univ using 2; ring)
    exact h1.convexOn (fun _ ↦ by positivity)
  have hsq := hsq_conv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hsq
  rw [← EReal.coe_toReal hc_top hc_bot, EReal.coe_le_coe_iff]
  linarith

/-- Compatibility bridge: any finite-valued `r : ℝ^n → ℝ` satisfying Mathlib's `StrongConvexOn`
gives a proper, lower semicontinuous, strongly convex extended-real penalty `fun θ ↦ (r θ : EReal)`.
-/
lemma strongConvexEReal_of_strongConvexOn {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr : StrongConvexOn Set.univ μ r) :
    let R : EuclideanSpace ℝ (Fin n) → EReal := fun θ ↦ (r θ : EReal)
    TauCeti.IsProper R ∧ LowerSemicontinuous R ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2} := by
  intro R
  have hcont : Continuous r := (hr.convexOn (fun _ ↦ by positivity)).locallyLipschitz.continuous
  refine ⟨TauCeti.isProper_coe r, continuous_coe_real_ereal.comp hcont |>.lowerSemicontinuous, ?_⟩
  have hconv : ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin n) ↦ r θ - (μ / 2) * ‖θ‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hr
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, quadSub_def, R, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hp hq ⊢
  have h2 := hconv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at h2
  nlinarith

private lemma toReal_add_le_toReal_strong {n : ℕ} {μ : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2})
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} (h₁ : R θ₁ ≠ ⊤) (h₂ : R θ₂ ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let θ := a • θ₁ + b • θ₂
    R θ ≠ ⊤ ∧
      (R θ).toReal ≤ a * (R θ₁).toReal + b * (R θ₂).toReal -
        a * b * (μ / 2) * ‖θ₁ - θ₂‖ ^ 2 := by
  intro θ
  have hR₀_1_top : quadSub μ R θ₁ ≠ ⊤ := (quadSub_eq_top_iff μ R θ₁).not.mpr h₁
  have hR₀_2_top : quadSub μ R θ₂ ≠ ⊤ := (quadSub_eq_top_iff μ R θ₂).not.mpr h₂
  have hcomb := TauCeti.le_coe_of_convex_epigraph hR_sconv hR₀_1_top hR₀_2_top ha hb hab
  change quadSub μ R θ ≤ _ at hcomb
  have hθ_top : R θ ≠ ⊤ :=
    (quadSub_eq_top_iff μ R θ).not.mp (ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb)
  have hR_eq : ∀ z, R z ≠ ⊤ →
      (R z).toReal = (quadSub μ R z).toReal + (μ / 2) * ‖z‖ ^ 2 := fun z hzt ↦ by
    have hzb := hR_prop.ne_bot z
    have heq := eq_quadSub_add μ hzb
    have hz0t : quadSub μ R z ≠ ⊤ := (quadSub_eq_top_iff μ R z).not.mpr hzt
    have hz0b : quadSub μ R z ≠ ⊥ := quadSub_ne_bot μ hR_prop.ne_bot z
    rw [← EReal.coe_toReal hzt hzb, ← EReal.coe_toReal hz0t hz0b,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    exact heq
  have hθ0_top : quadSub μ R θ ≠ ⊤ := (quadSub_eq_top_iff μ R θ).not.mpr hθ_top
  have hθ0_bot := quadSub_ne_bot μ hR_prop.ne_bot θ
  rw [← EReal.coe_toReal hθ0_top hθ0_bot, EReal.coe_le_coe_iff] at hcomb
  have hnorm_id :
      a * ‖θ₁‖ ^ 2 + b * ‖θ₂‖ ^ 2 - ‖θ‖ ^ 2 = a * b * ‖θ₁ - θ₂‖ ^ 2 := by
    have hsub1 : a * ‖θ₁‖ ^ 2 + b * ‖θ₂‖ ^ 2 =
        (a + b) * (a * ‖θ₁‖ ^ 2 + b * ‖θ₂‖ ^ 2) := by rw [hab, one_mul]
    have hnorm_sq : ‖a • θ₁ + b • θ₂‖ ^ 2 =
        a ^ 2 * ‖θ₁‖ ^ 2 + 2 * a * b * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θ₁ θ₂ +
          b ^ 2 * ‖θ₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hdiff_sq : ‖θ₁ - θ₂‖ ^ 2 =
        ‖θ₁‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θ₁ θ₂ + ‖θ₂‖ ^ 2 :=
      norm_sub_sq_real θ₁ θ₂
    have ha_eq : a - a ^ 2 = a * b := by nlinarith
    have hb_eq : b - b ^ 2 = a * b := by nlinarith
    dsimp only [θ]
    rw [hnorm_sq, hdiff_sq]
    nlinarith
  have hm_eq := hR_eq θ hθ_top
  have h1_eq := hR_eq θ₁ h₁
  have h2_eq := hR_eq θ₂ h₂
  have hμ_id : (μ / 2) * (a * ‖θ₁‖ ^ 2 + b * ‖θ₂‖ ^ 2 - ‖θ‖ ^ 2) =
      a * b * (μ / 2) * ‖θ₁ - θ₂‖ ^ 2 := by
    rw [hnorm_id]; ring
  refine ⟨hθ_top, ?_⟩
  calc (R θ).toReal
      = (quadSub μ R θ).toReal + (μ / 2) * ‖θ‖ ^ 2 := hm_eq
    _ ≤ (a * (quadSub μ R θ₁).toReal + b * (quadSub μ R θ₂).toReal) + (μ / 2) * ‖θ‖ ^ 2 := by
        linarith [hcomb]
    _ = a * ((quadSub μ R θ₁).toReal + (μ / 2) * ‖θ₁‖ ^ 2) +
          b * ((quadSub μ R θ₂).toReal + (μ / 2) * ‖θ₂‖ ^ 2) -
          (μ / 2) * (a * ‖θ₁‖ ^ 2 + b * ‖θ₂‖ ^ 2 - ‖θ‖ ^ 2) := by ring
    _ = a * (R θ₁).toReal + b * (R θ₂).toReal - a * b * (μ / 2) * ‖θ₁ - θ₂‖ ^ 2 := by
        rw [← h1_eq, ← h2_eq, hμ_id]

private lemma logisticFitTerm_ge_neg_linear {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    -((m : ℝ)⁻¹ * l1Norm y * matOpNorm A * ‖θ‖) ≤ logisticFitTerm m n A y θ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun i _ ↦ (logisticLoss1D_pos _).le)
  have hlin_abs : |(m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ)| ≤
      (m : ℝ)⁻¹ * l1Norm y * matOpNorm A * ‖θ‖ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left (inner_le_matOpNorm A y θ) (inv_nonneg.mpr hm_pos.le)
    linarith
  rw [logisticFitTerm_def]
  linarith [(abs_le.mp hlin_abs).2]

private lemma convexOn_logisticFitTerm (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (logisticFitTerm m n A y) := by
  have hsc := strongConvexOn_logisticObjective m n A y (α := 0) (lam := 0) le_rfl le_rfl
  simp only [zero_mul, strongConvexOn_zero] at hsc
  convert hsc using 2
  ext θ
  simp [logisticObjective_def, logisticFitTerm_def, elasticNetPenalty_def]

/-- Quadratic coercivity of `genObjective` for any proper, LSC, $\mu$-strongly convex extended-real
penalty: there exist $K \ge 0$ and $c \in \mathbb{R}$ such that
$\frac{\mu}{2}\|\theta\|_2^2 - K\|\theta\|_2 + c \le \mathrm{genObjective}\,m\,n\,A\,y\,R\,\theta$
for all $\theta \in \mathbb{R}^n$. -/
lemma genObjective_ge_coercive_of_strongConvex {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2}) :
    ∃ K c : ℝ, 0 ≤ K ∧
      ∀ θ : EuclideanSpace ℝ (Fin n),
        (((μ / 2) * ‖θ‖ ^ 2 - K * ‖θ‖ + c : ℝ) : EReal) ≤
          genObjective m n A y R θ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let R₀ := quadSub μ R
  have hR₀_prop := isProper_quadSub μ hR_prop
  have hR₀_lsc := lowerSemicontinuous_quadSub μ hR_lsc
  obtain ⟨θ₀, hθ₀_top⟩ := hR₀_prop.exists_ne_top
  have hθ₀_bot := hR₀_prop.ne_bot θ₀
  have hlt : (((R₀ θ₀).toReal - 1 : ℝ) : EReal) < R₀ θ₀ := by
    dsimp only [R₀] at hθ₀_top hθ₀_bot ⊢
    conv_rhs => rw [← EReal.coe_toReal hθ₀_top hθ₀_bot]
    rw [EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨ℓ, c, haff, _⟩ :=
    TauCeti.exists_affine_le_of_lt hR_sconv hR₀_lsc hR₀_prop.ne_bot hlt
  let K : ℝ := ‖ℓ‖ + (m : ℝ)⁻¹ * l1Norm y * matOpNorm A
  have hK : 0 ≤ K := add_nonneg (norm_nonneg ℓ)
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) (l1Norm_nonneg y)) (matOpNorm_nonneg A))
  refine ⟨K, c, hK, fun θ ↦ ?_⟩
  by_cases htop : R θ = ⊤
  · rw [genObjective_def, htop, EReal.coe_add_top]
    exact le_top
  · have hbot := hR_prop.ne_bot θ
    have hR₀_top : R₀ θ ≠ ⊤ := (quadSub_eq_top_iff μ R θ).not.mpr htop
    have hR₀_bot := hR₀_prop.ne_bot θ
    have haff_θ := haff θ
    dsimp only [R₀] at haff_θ hR₀_top hR₀_bot
    rw [← EReal.coe_toReal hR₀_top hR₀_bot, EReal.coe_le_coe_iff] at haff_θ
    have hR_eq : (R θ).toReal = (R₀ θ).toReal + (μ / 2) * ‖θ‖ ^ 2 := by
      have heq := eq_quadSub_add μ hbot
      dsimp only [R₀]
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hR₀_top hR₀_bot,
        ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
      exact heq
    have hℓ_abs : |ℓ θ| ≤ ‖ℓ‖ * ‖θ‖ := ℓ.le_opNorm θ
    have hfit := logisticFitTerm_ge_neg_linear hm A y θ
    rw [genObjective_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [K]
    nlinarith [(abs_le.mp hℓ_abs).1]

/-- **Unique global minimizer** for logistic regression with a proper, LSC, $\mu$-strongly convex
extended-real penalty ($\mu > 0$, `2_methodology.tex`, line 94). -/
theorem existsUnique_isMinOn_genObjective_of_strongConvex (m n : ℕ) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ)
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2}) :
    ∃! θStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (genObjective m n A y R) Set.univ θStar := by
  let f := genObjective m n A y R
  obtain ⟨θ₀, hθ₀_top⟩ := hR_prop.exists_ne_top
  have hθ₀_bot := hR_prop.ne_bot θ₀
  have hf₀_top : f θ₀ ≠ ⊤ := (genObjective_eq_top_iff m n A y R θ₀).not.mpr hθ₀_top
  have hf₀_bot : f θ₀ ≠ ⊥ := genObjective_ne_bot A y hθ₀_bot
  let f₀ : ℝ := (f θ₀).toReal
  have hf₀_eq : f θ₀ = (f₀ : EReal) := (EReal.coe_toReal hf₀_top hf₀_bot).symm
  obtain ⟨K, c, hK, hcoerc⟩ :=
    genObjective_ge_coercive_of_strongConvex hm A y hR_prop hR_lsc hR_sconv
  let rad : ℝ := max (‖θ₀‖ + 1) (2 * (K + |f₀ - c| + 1) / μ)
  have hrad_pos : 0 < rad :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hθ₀_mem : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rad := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hfit_real_cont : Continuous (logisticFitTerm m n A y) := by
    have heq : logisticFitTerm m n A y = fun θ ↦
        (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
          (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) :=
      funext (logisticFitTerm_def m n A y)
    rw [heq]
    have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m)) := A.toEuclideanLin.continuous_of_finiteDimensional
    have hcoord : ∀ i : Fin m, Continuous fun θ : EuclideanSpace ℝ (Fin n) ↦
        logisticLoss1D (A.toEuclideanLin θ i) := fun i ↦
      continuous_logisticLoss1D.comp
        ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp hA_cont))
    have hinner : Continuous fun θ : EuclideanSpace ℝ (Fin n) ↦
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) :=
      continuous_const.inner hA_cont
    fun_prop
  have hf_lsc : LowerSemicontinuous f := by
    have heq : f = fun θ ↦ R θ + (logisticFitTerm m n A y θ : EReal) := by
      ext θ; dsimp only [f]; rw [genObjective_def, add_comm]
    rw [heq]
    exact lowerSemicontinuous_add_coe hR_lsc hfit_real_cont
  obtain ⟨θStar, _, hmin_ball⟩ :=
    (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn ⟨θ₀, hθ₀_mem⟩
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) rad)
  have hmin : IsMinOn f Set.univ θStar := by
    intro θ _
    by_cases hθ : ‖θ‖ ≤ rad
    · exact hmin_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)
    · push Not at hθ
      have hmin0 : f θStar ≤ f θ₀ := hmin_ball hθ₀_mem
      have hrad_ge1 : 1 ≤ ‖θ‖ :=
        (le_add_of_nonneg_left (norm_nonneg θ₀)).trans ((le_max_left _ _).trans hθ.le)
      have hrad_ge2 : 2 * (K + |f₀ - c| + 1) / μ ≤ ‖θ‖ := (le_max_right _ _).trans hθ.le
      have hμ_ge : K + |f₀ - c| + 1 ≤ (μ / 2) * ‖θ‖ := by
        rw [div_le_iff₀ hμ] at hrad_ge2
        linarith
      have hsq_ge : (K + |f₀ - c| + 1) * ‖θ‖ ≤ (μ / 2) * ‖θ‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hμ_ge (norm_nonneg θ)
        linarith
      have hdiff : |f₀ - c| + 1 ≤ (|f₀ - c| + 1) * ‖θ‖ := by
        nlinarith [abs_nonneg (f₀ - c)]
      have hle_real : f₀ ≤ (μ / 2) * ‖θ‖ ^ 2 - K * ‖θ‖ + c := by
        linarith [le_abs_self (f₀ - c)]
      exact hmin0.trans (hf₀_eq ▸ ((EReal.coe_le_coe_iff.mpr hle_real).trans (hcoerc θ)))
  refine ⟨θStar, hmin, fun θ' hmin' ↦ ?_⟩
  by_contra hne
  have hθStar_top : R θStar ≠ ⊤ := by
    intro ht
    have hle := hmin (Set.mem_univ θ₀)
    dsimp only [f, Set.mem_ofPred_eq] at hle
    rw [genObjective_def, ht, EReal.coe_add_top, top_le_iff] at hle
    exact hf₀_top hle
  have hθ'_top : R θ' ≠ ⊤ := by
    intro ht
    have hle := hmin' (Set.mem_univ θ₀)
    dsimp only [f, Set.mem_ofPred_eq] at hle
    rw [genObjective_def, ht, EReal.coe_add_top, top_le_iff] at hle
    exact hf₀_top hle
  have hθStar_bot := hR_prop.ne_bot θStar
  have hθ'_bot := hR_prop.ne_bot θ'
  let θMid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • θStar + (1 / 2 : ℝ) • θ'
  obtain ⟨hmid_top, hR_mid_le⟩ := toReal_add_le_toReal_strong hR_prop hR_sconv hθStar_top hθ'_top
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_bot := hR_prop.ne_bot θMid
  have hfit_mid : logisticFitTerm m n A y θMid ≤
      (1 / 2 : ℝ) * logisticFitTerm m n A y θStar +
        (1 / 2 : ℝ) * logisticFitTerm m n A y θ' := by
    have hfit_mid' := (convexOn_logisticFitTerm m n A y).2 (Set.mem_univ θStar)
      (Set.mem_univ θ') (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa [θMid, smul_eq_mul] using hfit_mid'
  have hnorm_pos : 0 < (1 / 2 : ℝ) * (1 / 2 : ℝ) * (μ / 2) * ‖θStar - θ'‖ ^ 2 := by
    have hne_sub : θStar - θ' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hne_sub))
  have hf_min_eq : f θ' = f θStar :=
    le_antisymm (hmin' (Set.mem_univ θStar)) (hmin (Set.mem_univ θ'))
  have hmin_mid : f θStar ≤ f θMid := hmin (Set.mem_univ θMid)
  have hstar_real : f θStar = ((logisticFitTerm m n A y θStar + (R θStar).toReal : ℝ) : EReal) := by
    dsimp only [f]
    conv_lhs => rw [genObjective_def, ← EReal.coe_toReal hθStar_top hθStar_bot, ← EReal.coe_add]
  have hprime_real : f θ' = ((logisticFitTerm m n A y θ' + (R θ').toReal : ℝ) : EReal) := by
    dsimp only [f]
    conv_lhs => rw [genObjective_def, ← EReal.coe_toReal hθ'_top hθ'_bot, ← EReal.coe_add]
  have hmid_real : f θMid = ((logisticFitTerm m n A y θMid + (R θMid).toReal : ℝ) : EReal) := by
    dsimp only [f]
    conv_lhs => rw [genObjective_def, ← EReal.coe_toReal hmid_top hmid_bot, ← EReal.coe_add]
  rw [hstar_real, hprime_real, EReal.coe_eq_coe_iff] at hf_min_eq
  rw [hstar_real, hmid_real, EReal.coe_le_coe_iff] at hmin_mid
  linarith

/-- **Unique saddle point** for logistic regression with a proper, LSC, $\mu$-strongly convex
extended-real penalty ($\mu > 0$, `2_methodology.tex`, line 94). -/
theorem existsUnique_isGenSaddlePoint_of_strongConvex (m n : ℕ) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ)
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2}) :
    ∃! p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      IsGenSaddlePoint m n A y R p.1 p.2 := by
  have hR_conv := convex_epigraph_of_convex_quadSub hμ.le hR_prop hR_sconv
  obtain ⟨θStar, hmin, huniq_θ⟩ :=
    existsUnique_isMinOn_genObjective_of_strongConvex m n hm A y hμ hR_prop hR_lsc hR_sconv
  let sStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))
  have hsp : IsGenSaddlePoint m n A y R θStar sStar :=
    isGenSaddlePoint_of_isMinOn_genObjective hm A y hR_prop hR_conv hmin
  refine ⟨(θStar, sStar), hsp, fun p hp ↦ ?_⟩
  have hmin_p := isMinOn_genObjective_of_isGenSaddlePoint hm A y hR_prop.ne_bot hp
  have hp1 : p.1 = θStar := huniq_θ p.1 hmin_p
  have hp2 : p.2 = sStar := eq_dual_of_isGenSaddlePoint hm A y R hp hsp
  exact Prod.ext hp1 hp2

/-! ### 2. Strong proximal variational inequality and linear convergence -/

/-- **Strong-convexity primal step inequality** for `genConvexPrimalNext` with any proper, LSC,
$\mu$-strongly convex extended-real penalty $R$: for $\theta$ with $R(\theta) \ne \top$,
$m R(\theta_{\mathrm{next}}) + \langle s_{\mathrm{next}} - y, A(\theta_{\mathrm{next}} - \theta)
\rangle + \frac{1 + m\mu\tau}{2\tau}\|\theta - \theta_{\mathrm{next}}\|_2^2 -
\frac{1}{2\tau}\|\theta - \theta_{\mathrm{prev}}\|_2^2 +
\frac{1}{2\tau}\|\theta_{\mathrm{next}} - \theta_{\mathrm{prev}}\|_2^2 \le m R(\theta)$. -/
theorem genStrongERealPrimalStep_variational_real {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 ≤ μ)
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2})
    {τ : ℝ} (hτ : 0 < τ) (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ_top : R θ ≠ ⊤) :
    let θNext := genConvexPrimalNext m n A y R τ θPrev sNext
    (m : ℝ) * (R θNext).toReal +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) +
        ((1 + (m : ℝ) * μ * τ) / (2 * τ)) * ‖θ - θNext‖ ^ 2 -
        (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 +
        (2 * τ)⁻¹ * ‖θNext - θPrev‖ ^ 2 ≤
      (m : ℝ) * (R θ).toReal := by
  intro θNext
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR_conv := convex_epigraph_of_convex_quadSub hμ hR_prop hR_sconv
  have hdom_next := genConvexPrimalNext_mem_dom hm A y hR_prop hR_conv hR_lsc hτ θPrev sNext
  dsimp only at hdom_next
  have hmin : IsMinOn (genConvexPrimalProxObj m n A y R τ θPrev sNext) Set.univ θNext :=
    (isMinOn_genConvexPrimalProxObj_iff_eq hm A y hR_prop hR_conv hR_lsc hτ θPrev sNext
      θNext).mpr rfl
  have hdir : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ (m : ℝ) * ((R θ).toReal - (R θNext).toReal) -
        (1 - t) * (((m : ℝ) * μ / 2) * ‖θNext - θ‖ ^ 2) +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θ - θNext)) +
        τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θNext - θPrev) (θ - θNext) +
        t * ((2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2) := by
    intro t ht0 ht1
    let z : EuclideanSpace ℝ (Fin n) := (1 - t) • θNext + t • θ
    have hz_sub : z - θNext = t • (θ - θNext) := by dsimp [z]; module
    have hz_prev : z - θPrev = (θNext - θPrev) + t • (θ - θNext) := by dsimp [z]; module
    obtain ⟨hz_top, hR_z_le⟩ := toReal_add_le_toReal_strong hR_prop hR_sconv
      hdom_next.2 hθ_top (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hle_obj := hmin (Set.mem_univ z)
    dsimp only [Set.mem_ofPred_eq] at hle_obj
    rw [genConvexPrimalProxObj_def, genConvexPrimalProxObj_def,
      ← EReal.coe_toReal hdom_next.2 hdom_next.1, ← EReal.coe_toReal hz_top (hR_prop.ne_bot z),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle_obj
    have hR_m_le : (m : ℝ) * ((R z).toReal - (R θNext).toReal) ≤
        t * ((m : ℝ) * ((R θ).toReal - (R θNext).toReal) -
          (1 - t) * (((m : ℝ) * μ / 2) * ‖θNext - θ‖ ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hR_z_le hm_pos.le
      linarith
    have hlin_eq : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin z) -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θNext) =
        t * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θ - θNext)) := by
      rw [← inner_sub_right, ← map_sub, hz_sub, map_smul, real_inner_smul_right]
    have hquad_eq :
        (2 * τ)⁻¹ * (‖z - θPrev‖ ^ 2 - ‖θNext - θPrev‖ ^ 2) =
          t * (τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θNext - θPrev) (θ - θNext) +
            t * ((2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2)) := by
      rw [hz_prev, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le,
        real_inner_smul_right]
      field_simp [hτ.ne']
      ring
    have hmul_t : 0 ≤ t * ((m : ℝ) * ((R θ).toReal - (R θNext).toReal) -
        (1 - t) * (((m : ℝ) * μ / 2) * ‖θNext - θ‖ ^ 2) +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θ - θNext)) +
        τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θNext - θPrev) (θ - θNext) +
        t * ((2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2)) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul_t ht0
  have hlim : Tendsto (fun t : ℝ ↦
      (m : ℝ) * ((R θ).toReal - (R θNext).toReal) -
        (1 - t) * (((m : ℝ) * μ / 2) * ‖θNext - θ‖ ^ 2) +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θ - θNext)) +
        τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θNext - θPrev) (θ - θNext) +
        t * ((2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((m : ℝ) * ((R θ).toReal - (R θNext).toReal) -
        (1 - 0) * (((m : ℝ) * μ / 2) * ‖θNext - θ‖ ^ 2) +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θ - θNext)) +
        τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θNext - θPrev) (θ - θNext) +
        0 * ((2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hge := ge_of_tendsto hlim
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hdir t ht.1 ht.2.le)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at hge
  have hnorm_id :
      τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θNext - θPrev) (θ - θNext) =
        (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 - (2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2 -
          (2 * τ)⁻¹ * ‖θNext - θPrev‖ ^ 2 := by
    have hadd : (θ - θNext) + (θNext - θPrev) = θ - θPrev := by abel
    have hsq' := norm_add_sq_real (θ - θNext) (θNext - θPrev)
    rw [hadd, real_inner_comm] at hsq'
    field_simp [hτ.ne']
    linarith
  have hlin_neg :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θ - θNext)) =
        -@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) := by
    rw [← inner_neg_right, ← map_neg, neg_sub]
  have hcomb : ((1 + (m : ℝ) * μ * τ) / (2 * τ)) * ‖θ - θNext‖ ^ 2 =
      (2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2 + ((m : ℝ) * μ / 2) * ‖θNext - θ‖ ^ 2 := by
    rw [norm_sub_rev θNext θ]
    field_simp [hτ.ne']
  rw [hcomb]
  linarith [hge, hnorm_id, hlin_neg]

/-- Constant-stepsize extended-real strongly convex nonlinear PDHG sequence starting from
$\theta^{(-1)} = \theta^{(0)}$ and $s^{(0)}$. -/
@[expose] noncomputable def genStrongERealSeq (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) (ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) : ℕ → PDHGState m n
  | 0 => ⟨θ0, θ0, s0⟩
  | k + 1 => genConvexStep m n A y R ρ σ τ (genStrongERealSeq m n A y R ρ σ τ θ0 s0 k)

@[simp, grind =]
lemma genStrongERealSeq_zero (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) (ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) :
    genStrongERealSeq m n A y R ρ σ τ θ0 s0 0 = ⟨θ0, θ0, s0⟩ := rfl

@[simp, grind =]
lemma genStrongERealSeq_succ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) (ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    genStrongERealSeq m n A y R ρ σ τ θ0 s0 (k + 1) =
      genConvexStep m n A y R ρ σ τ (genStrongERealSeq m n A y R ρ σ τ θ0 s0 k) := rfl

lemma genStrongERealSeq_sCurr_mem_Ioo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) (ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∀ i : Fin m, (genStrongERealSeq m n A y R ρ σ τ θ0 s0 k).sCurr i ∈ Set.Ioo (0 : ℝ) 1 := by
  induction k with
  | zero => exact hs0
  | succ k _ => exact explicitDualNext_mem_Ioo m n A σ _ _

/-- One-step saddle-gap inequality for `genConvexStep` with strongly convex extended-real $R$. -/
theorem oneStep_genStrongEReal_saddle_gap_le {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 ≤ μ)
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2})
    {ρ σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (st : PDHGState m n) (hsCurr : ∀ i : Fin m, st.sCurr i ∈ Set.Ioo (0 : ℝ) 1)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ_top : R θ ≠ ⊤)
    {s : EuclideanSpace ℝ (Fin m)} (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) :
    let stNext := genConvexStep m n A y R ρ σ τ st
    let lam2 := (m : ℝ) * μ
    (m : ℝ) * (genLagrangianReal m n A y R stNext.θCurr s -
        genLagrangianReal m n A y R θ stNext.sCurr) +
        ((1 + lam2 * τ) / (2 * τ)) * ‖θ - stNext.θCurr‖ ^ 2 +
        ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr ≤
      (2 * τ)⁻¹ * ‖θ - st.θCurr‖ ^ 2 +
        σ⁻¹ * klBregmanDivReal m s st.sCurr -
        (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 -
        σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) := by
  intro stNext lam2
  let θBar := st.θCurr + ρ • (st.θCurr - st.θPrev)
  have hsNext_eq : stNext.sCurr = explicitDualNext m n A σ st.sCurr θBar :=
    genConvexStep_sCurr m n A y R ρ σ τ st
  have hθNext_eq : stNext.θCurr = genConvexPrimalNext m n A y R τ st.θCurr stNext.sCurr :=
    genConvexStep_θCurr m n A y R ρ σ τ st
  have hdual := dualStep_variational_eq A hσ hsCurr θBar hs
  rw [← hsNext_eq] at hdual
  have hinv : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσ.ne'
  have hdual' : psiFunReal m stNext.sCurr - psiFunReal m s +
      ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr -
      σ⁻¹ * klBregmanDivReal m s st.sCurr + σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr =
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) := by
    calc psiFunReal m stNext.sCurr - psiFunReal m s +
          ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr -
          σ⁻¹ * klBregmanDivReal m s st.sCurr + σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr
        = σ⁻¹ * (σ * (psiFunReal m stNext.sCurr - psiFunReal m s) +
            (1 + σ) * klBregmanDivReal m s stNext.sCurr -
            klBregmanDivReal m s st.sCurr + klBregmanDivReal m stNext.sCurr st.sCurr) := by
          field_simp [hσ.ne']
      _ = σ⁻¹ * (σ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
            (stNext.sCurr - s) (A.toEuclideanLin θBar)) := by rw [hdual]
      _ = @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) := by
          rw [← mul_assoc, hinv, one_mul]
  have hprimal := genStrongERealPrimalStep_variational_real hm A y hμ hR_prop hR_lsc hR_sconv
    hτ st.θCurr stNext.sCurr hθ_top
  rw [← hθNext_eq] at hprimal
  dsimp only at hprimal
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_inv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hgap_alg :
      (m : ℝ) * (genLagrangianReal m n A y R stNext.θCurr s -
          genLagrangianReal m n A y R θ stNext.sCurr) =
        (psiFunReal m stNext.sCurr - psiFunReal m s) +
          ((m : ℝ) * (R stNext.θCurr).toReal - (m : ℝ) * (R θ).toReal) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - y)
            (A.toEuclideanLin (stNext.θCurr - θ)) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
            (A.toEuclideanLin stNext.θCurr) := by
    rw [genLagrangianReal_def, genLagrangianReal_def]
    have h_in1 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin stNext.θCurr) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - y)
            (A.toEuclideanLin (stNext.θCurr - θ)) := by
      simp only [inner_sub_left, map_sub, inner_sub_right]; ring
    calc (m : ℝ) * ((-(m : ℝ)⁻¹ * psiFunReal m s - (m : ℝ)⁻¹ *
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) +
              (R stNext.θCurr).toReal) - (-(m : ℝ)⁻¹ * psiFunReal m stNext.sCurr - (m : ℝ)⁻¹ *
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ) +
              (R θ).toReal))
        = ((m : ℝ) * (m : ℝ)⁻¹) * ((psiFunReal m stNext.sCurr - psiFunReal m s) -
            (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
              @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ))) +
            ((m : ℝ) * (R stNext.θCurr).toReal - (m : ℝ) * (R θ).toReal) := by ring
      _ = _ := by rw [hm_inv, one_mul, h_in1]; ring
  have h_in_diff :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
            (A.toEuclideanLin stNext.θCurr) =
        -@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) := by
    have hvec : θBar - stNext.θCurr =
        -(stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev)) := by dsimp only [θBar]; abel
    rw [← inner_sub_right, ← map_sub, hvec, map_neg, inner_neg_right]
  dsimp only [lam2]
  linarith [hdual', hprimal, hgap_alg, h_in_diff]

private theorem genStrongEReal_oneStep_lyapunov {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ ρ : ℝ}
    (hμ : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2})
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * μ * ρ)
    (st : PDHGState m n) (hsCurr : ∀ i : Fin m, st.sCurr i ∈ Set.Ioo (0 : ℝ) 1) :
    let lam2 := (m : ℝ) * μ
    let σ := (1 - ρ) / ρ
    let τ := (1 - ρ) / (lam2 * ρ)
    let stNext := genConvexStep m n A y R ρ σ τ st
    elasticNetLyapunov m n A ρ τ σ θStar sStar stNext ≤
      ρ * elasticNetLyapunov m n A ρ τ σ θStar sStar st := by
  intro lam2 σ τ stNext
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos hm_pos hμ
  have hσ : 0 < σ := div_pos (sub_pos.mpr hρ1) hρ0
  have hτ : 0 < τ := div_pos (sub_pos.mpr hρ1) (mul_pos hlam2 hρ0)
  have h1 := oneStep_genStrongEReal_saddle_gap_le hm A y hμ.le hR_prop hR_lsc hR_sconv
    (ρ := ρ) hσ hτ st hsCurr hsp.1.2 hsp.2.1
  dsimp only at h1
  have hsaddle_nn :
      0 ≤ (m : ℝ) * (genLagrangianReal m n A y R stNext.θCurr sStar -
        genLagrangianReal m n A y R θStar stNext.sCurr) := by
    have hR_conv := convex_epigraph_of_convex_quadSub hμ.le hR_prop hR_sconv
    have hdom := genConvexPrimalNext_mem_dom hm A y hR_prop hR_conv hR_lsc hτ st.θCurr stNext.sCurr
    have hsNext_cc : ∀ i : Fin m, stNext.sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (explicitDualNext_mem_Ioo m n A σ st.sCurr _ i)
    have hL1 : genLagrangian m n A y R θStar stNext.sCurr ≤
        genLagrangian m n A y R θStar sStar := hsp.2.2.1 stNext.sCurr hsNext_cc
    have hL2 : genLagrangian m n A y R θStar sStar ≤
        genLagrangian m n A y R stNext.θCurr sStar := hsp.2.2.2 stNext.θCurr
    have hL12 := hL1.trans hL2
    have hθNext_eq : stNext.θCurr = genConvexPrimalNext m n A y R τ st.θCurr stNext.sCurr := rfl
    rw [genLagrangian_eq_coe_genLagrangianReal A y hsp.1.1 hsp.1.2,
      genLagrangian_eq_coe_genLagrangianReal A y (hθNext_eq ▸ hdom.1) (hθNext_eq ▸ hdom.2),
      EReal.coe_le_coe_iff] at hL12
    exact mul_nonneg hm_pos.le (sub_nonneg.mpr hL12)
  have hco_1 : (1 + lam2 * τ) / (2 * τ) = ρ⁻¹ * (2 * τ)⁻¹ := by
    dsimp only [τ]; field_simp [hρ0.ne', hlam2.ne', (sub_pos.mpr hρ1).ne']; ring
  have hco_2 : (1 + σ) / σ = ρ⁻¹ * σ⁻¹ := by
    dsimp only [σ]; field_simp [hρ0.ne', (sub_pos.mpr hρ1).ne']; ring
  have hinner_split :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
            (A.toEuclideanLin (stNext.θCurr - st.θCurr)) -
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) -
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    have hsplit : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
      rw [← inner_add_left]; congr 1; abel
    rw [hsplit]; ring
  have hkl_pinsker :
      (2 / (m : ℝ)) * l1Norm (stNext.sCurr - st.sCurr) ^ 2 ≤
        klBregmanDivReal m stNext.sCurr st.sCurr := by
    have hsNext_cc : ∀ i : Fin m, stNext.sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (explicitDualNext_mem_Ioo m n A σ st.sCurr _ i)
    have hfin : klBregmanDiv m stNext.sCurr st.sCurr ≠ ⊤ :=
      klBregmanDiv_ne_top_of_mem_Ioo hsNext_cc hsCurr
    exact two_div_m_mul_l1Norm_sq_le_klBregmanDivReal hm hsNext_cc
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
  have hcross_kl :
      ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) ≤
        σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr +
          ρ * (2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 := by
    have habs := inner_le_matOpNorm A (stNext.sCurr - st.sCurr) (st.θCurr - st.θPrev)
    have hle1 : ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) ≤
        ρ * matOpNorm A * l1Norm (stNext.sCurr - st.sCurr) * ‖st.θCurr - st.θPrev‖ := by
      have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) hρ0.le
      linarith
    have hprod_step : ρ * matOpNorm A ^ 2 ≤ (8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹) := by
      have heq_rhs : (8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹) =
          (4 * lam2 * ρ ^ 2) / ((m : ℝ) * (1 - ρ) ^ 2) := by
        dsimp only [σ, τ]
        field_simp [hm_pos.ne', hρ0.ne', hlam2.ne', (sub_pos.mpr hρ1).ne']
        ring
      rw [heq_rhs, le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos (sub_pos.mpr hρ1)))]
      have hmul_ρ := mul_le_mul_of_nonneg_right hstep hρ0.le
      have hlhs : ρ * matOpNorm A ^ 2 * ((m : ℝ) * (1 - ρ) ^ 2) =
          4 * ((1 - ρ) ^ 2 * ((m : ℝ) / 4 * matOpNorm A ^ 2) * ρ) := by ring
      nlinarith [hlhs, hmul_ρ]
    have hcoef : (ρ * matOpNorm A) ^ 2 ≤ 4 * (σ⁻¹ * (2 / (m : ℝ))) * (ρ * (2 * τ)⁻¹) := by
      calc (ρ * matOpNorm A) ^ 2 = ρ * (ρ * matOpNorm A ^ 2) := by ring
        _ ≤ ρ * ((8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹)) := mul_le_mul_of_nonneg_left hprod_step hρ0.le
        _ = 4 * (σ⁻¹ * (2 / (m : ℝ))) * (ρ * (2 * τ)⁻¹) := by ring
    have hyoung := young_mul_le_of_sq_le (by positivity : 0 < σ⁻¹ * (2 / (m : ℝ))) hcoef
      (u := l1Norm (stNext.sCurr - st.sCurr)) (v := ‖st.θCurr - st.θPrev‖)
    have hmul := mul_le_mul_of_nonneg_left hkl_pinsker (inv_nonneg.mpr hσ.le)
    linarith [hle1]
  have hmain :
      ρ⁻¹ * elasticNetEnergy m n τ σ θStar sStar stNext +
          (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
            (A.toEuclideanLin (stNext.θCurr - st.θCurr)) ≤
        elasticNetEnergy m n τ σ θStar sStar st +
          ρ * (2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 +
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
    rw [elasticNetEnergy_def, elasticNetEnergy_def, mul_add]
    rw [hco_1, hco_2, hinner_split] at h1
    change (m : ℝ) * (genLagrangianReal m n A y R stNext.θCurr sStar -
          genLagrangianReal m n A y R θStar stNext.sCurr) +
          ρ⁻¹ * (2 * τ)⁻¹ * ‖θStar - stNext.θCurr‖ ^ 2 +
          ρ⁻¹ * σ⁻¹ * klBregmanDivReal m sStar stNext.sCurr ≤
        (2 * τ)⁻¹ * ‖θStar - st.θCurr‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar st.sCurr -
          (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 -
          σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr -
          (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
              (A.toEuclideanLin (stNext.θCurr - st.θCurr)) -
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
              (A.toEuclideanLin (st.θCurr - st.θPrev)) -
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
              (A.toEuclideanLin (st.θCurr - st.θPrev))) at h1
    rw [mul_assoc ρ⁻¹ (2 * τ)⁻¹, mul_assoc ρ⁻¹ σ⁻¹,
      add_assoc ((m : ℝ) * (genLagrangianReal m n A y R stNext.θCurr sStar -
        genLagrangianReal m n A y R θStar stNext.sCurr))] at h1
    linarith [hsaddle_nn, h1, hcross_kl]
  have hmul_ρ := mul_le_mul_of_nonneg_left hmain hρ0.le
  have hρ_inv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0.ne'
  rw [elasticNetLyapunov_def, elasticNetLyapunov_def]
  have heq_lhs : elasticNetEnergy m n τ σ θStar sStar stNext +
        ρ * ((2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
            (A.toEuclideanLin (stNext.θCurr - st.θCurr))) =
      ρ * (ρ⁻¹ * elasticNetEnergy m n τ σ θStar sStar stNext +
        (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr))) := by
    calc _ = (ρ * ρ⁻¹) * elasticNetEnergy m n τ σ θStar sStar stNext +
          ρ * ((2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
              (A.toEuclideanLin (stNext.θCurr - st.θCurr))) := by rw [hρ_inv, one_mul]
      _ = _ := by ring
  rw [show stNext.θPrev = st.θCurr from genConvexStep_θPrev m n A y R ρ σ τ st, heq_lhs]
  exact hmul_ρ.trans_eq (by ring)

/-- **Linear convergence theorem for extended-real strongly convex penalties**
(`2_methodology.tex`, line 94):
$\frac{1}{2} \|\theta^* - \theta^{(k)}\|_2^2 \le \rho^k \left(\frac{1}{2} \|\theta^* -
\theta^{(0)}\|_2^2 + \frac{1}{m \mu} D_H(s^*, s^{(0)})\right)$. -/
theorem genStrongEReal_linear_convergence {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ ρ : ℝ}
    (hμ : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2})
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * μ * ρ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    let lam2 := (m : ℝ) * μ
    let σ := (1 - ρ) / ρ
    let τ := (1 - ρ) / (lam2 * ρ)
    let seq := genStrongERealSeq m n A y R ρ σ τ θ0 s0
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤
      ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 +
        lam2⁻¹ * klBregmanDivReal m sStar s0) := by
  intro lam2 σ τ seq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos hm_pos hμ
  have hσ : 0 < σ := div_pos (sub_pos.mpr hρ1) hρ0
  have hτ : 0 < τ := div_pos (sub_pos.mpr hρ1) (mul_pos hlam2 hρ0)
  have hV_ind : ∀ j : ℕ,
      elasticNetLyapunov m n A ρ τ σ θStar sStar (seq j) ≤
        ρ ^ j * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ := by
    intro j
    induction j with
    | zero => simp [seq, genStrongERealSeq_zero]
    | succ j ih =>
      have hstep_j := genStrongEReal_oneStep_lyapunov hm A y hμ hρ0 hρ1 hR_prop hR_lsc hR_sconv
        hsp hstep (seq j) (genStrongERealSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 j)
      have hmul := mul_le_mul_of_nonneg_left ih hρ0.le
      calc
        elasticNetLyapunov m n A ρ τ σ θStar sStar (seq (j + 1))
            ≤ ρ * elasticNetLyapunov m n A ρ τ σ θStar sStar (seq j) := hstep_j
        _ ≤ ρ * (ρ ^ j * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩) := hmul
        _ = ρ ^ (j + 1) * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ := by ring
  have hcoer := half_tau_inv_norm_sq_le_elasticNetLyapunov hm A hlam2 hρ0 hρ1 hstep
    θStar hsp.2.1 (seq k) (genStrongERealSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k)
  have hV0 : elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ =
      (2 * τ)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar s0 := by
    rw [elasticNetLyapunov_init, elasticNetEnergy_def]
  have hVk := (hcoer.trans (hV_ind k)).trans_eq (by rw [hV0])
  have hmul := mul_le_mul_of_nonneg_left hVk hτ.le
  have hσ_eq : τ * σ⁻¹ = lam2⁻¹ := by
    dsimp only [τ, σ]; field_simp [hlam2.ne', hρ0.ne', (sub_pos.mpr hρ1).ne']
  have hτ_eq : τ * (2 * τ)⁻¹ = (1 / 2 : ℝ) := by field_simp [hτ.ne']
  calc
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2
        = τ * ((2 * τ)⁻¹ * ‖θStar - (seq k).θCurr‖ ^ 2) := by rw [← mul_assoc, hτ_eq]
    _ ≤ τ * (ρ ^ k * ((2 * τ)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar s0)) :=
          hmul
    _ = ρ ^ k * ((τ * (2 * τ)⁻¹) * ‖θStar - θ0‖ ^ 2 +
          (τ * σ⁻¹) * klBregmanDivReal m sStar s0) := by ring
    _ = _ := by rw [hτ_eq, hσ_eq]

private lemma genStrongEReal_canonical_params {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    let lam2 := (m : ℝ) * μ
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    0 < lam2 ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) = lam2 * ρ := by
  have hopA_pos : 0 < matOpNorm A := lt_of_le_of_ne (matOpNorm_nonneg A)
    (fun h0 ↦ hA ((matOpNorm_eq_zero_iff A).mp h0.symm))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < (m : ℝ) * μ := mul_pos hm_pos hμ
  exact ⟨hlam2, elasticNetContractRho_mem_Ioo hm hopA_pos hlam2,
    elasticNetContractRho_eq_quad hm hopA_pos hlam2⟩

/-- Canonical linear convergence theorem for extended-real strongly convex penalties with $A \ne 0$
and $\rho = \mathrm{elasticNetContractRho}(m, \|A\|_{\mathrm{op}}, m\mu)$. -/
theorem genStrongEReal_linear_convergence_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2})
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    let lam2 := (m : ℝ) * μ
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    let seq := genStrongERealSeq m n A y R ρ σ τ θ0 s0
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤
      ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 +
        lam2⁻¹ * klBregmanDivReal m sStar s0) := by
  obtain ⟨_, hρ_mem, hquad⟩ := genStrongEReal_canonical_params hm hA hμ
  exact genStrongEReal_linear_convergence hm A y hμ hρ_mem.1 hρ_mem.2 hR_prop hR_lsc hR_sconv
    hsp hquad.le θ0 hs0 k

/-- **$O(\log(1 / \varepsilon))$ iterate complexity** for extended-real strongly convex penalties
(`2_methodology.tex`, line 94). -/
theorem genStrongEReal_complexity_log_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2})
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let lam2 := (m : ℝ) * μ
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    let seq := genStrongERealSeq m n A y R ρ (elasticNetSigma ρ) (elasticNetTau lam2 ρ) θ0 s0
    ∀ k : ℕ, Real.log ((C0 + 1) / ε) / (-Real.log ρ) ≤ (k : ℝ) →
      (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 < ε := by
  intro lam2 ρ C0 seq k hk
  obtain ⟨hlam2, hρ_mem, _⟩ := genStrongEReal_canonical_params hm hA hμ
  have hC0_nn : 0 ≤ C0 := add_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.mpr hlam2.le) (klBregmanDivReal_nonneg m _ _))
  have hneg_log_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_mem.1 hρ_mem.2)
  have hmul : Real.log ((C0 + 1) / ε) ≤ (k : ℝ) * (-Real.log ρ) := by
    have h := mul_le_mul_of_nonneg_right hk hneg_log_pos.le
    rwa [div_mul_cancel₀ _ hneg_log_pos.ne'] at h
  have hpow : ρ ^ k ≤ ε / (C0 + 1) := by
    have hρ_pos : 0 < ρ := hρ_mem.1
    rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul]
    have hle : Real.log (ε / (C0 + 1)) ≥ (k : ℝ) * Real.log ρ := by
      rw [Real.log_div hε.ne' (by linarith)]
      rw [Real.log_div (by linarith) hε.ne'] at hmul
      linarith
    calc Real.exp ((k : ℝ) * Real.log ρ)
        ≤ Real.exp (Real.log (ε / (C0 + 1))) := Real.exp_le_exp.mpr hle
      _ = ε / (C0 + 1) := Real.exp_log (div_pos hε (by linarith))
  have hlin := genStrongEReal_linear_convergence_canonical hm hA y hμ hR_prop hR_lsc hR_sconv
    hsp θ0 hs0 k
  have hbound : ρ ^ k * C0 ≤ (ε / (C0 + 1)) * C0 :=
    mul_le_mul_of_nonneg_right hpow hC0_nn
  have hlt : (ε / (C0 + 1)) * C0 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  exact hlin.trans_lt (hbound.trans_lt hlt)

/-- **Iterate convergence and residual criterion** for extended-real strongly convex penalties:
$\theta^{(k)} \to \theta^*$, $s^{(k)} \to s^*$, and
$\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$. -/
theorem genStrongEReal_tendsto_residual_zero_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R)
    (hR_sconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | quadSub μ R p.1 ≤ p.2})
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let lam2 := (m : ℝ) * μ
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let seq := genStrongERealSeq m n A y R ρ (elasticNetSigma ρ) (elasticNetTau lam2 ρ) θ0 s0
    Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θStar) ∧
      Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
      Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
        atTop (𝓝 0) := by
  intro lam2 ρ seq
  obtain ⟨hlam2, hρ_mem, hquad⟩ := genStrongEReal_canonical_params hm hA hμ
  have hσ : 0 < elasticNetSigma ρ := by
    rw [elasticNetSigma_def]; exact div_pos (sub_pos.mpr hρ_mem.2) hρ_mem.1
  have hτ : 0 < elasticNetTau lam2 ρ := by
    rw [elasticNetTau_def]; exact div_pos (sub_pos.mpr hρ_mem.2) (mul_pos hlam2 hρ_mem.1)
  have hθ_tendsto : Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    have hpow_zero : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * (ρ ^ k * C0))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 2 * (ρ ^ k * C0)) atTop (𝓝 (2 * (0 * C0))) :=
        tendsto_const_nhds.mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).mul_const C0)
      simpa using h0.sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow_zero
    have hlin := genStrongEReal_linear_convergence_canonical hm hA y hμ hR_prop hR_lsc hR_sconv
      hsp θ0 hs0 k
    change (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤ ρ ^ k * C0 at hlin
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (θStar - (seq k).θCurr))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_tendsto : Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) := by
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    have hτ_inv_nn : 0 ≤ (2 * τ)⁻¹ := inv_nonneg.mpr (mul_nonneg zero_lt_two.le hτ.le)
    have hV_nonneg : ∀ k : ℕ, 0 ≤ elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) := fun k ↦
      (mul_nonneg hτ_inv_nn (sq_nonneg _)).trans
        (half_tau_inv_norm_sq_le_elasticNetLyapunov hm A hlam2 hρ_mem.1 hρ_mem.2 hquad.le
          θStar hsp.2.1 (seq k) (genStrongERealSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k))
    have hV_zero : Tendsto (fun k ↦ elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k))
        atTop (𝓝 0) := by
      let V0 := elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩
      have hpow0 : Tendsto (fun k : ℕ ↦ ρ ^ k * V0) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).mul_const V0
      refine squeeze_zero hV_nonneg (fun k ↦ ?_) hpow0
      induction k with
      | zero => simp [seq, genStrongERealSeq_zero, V0]
      | succ k ih =>
        have hstep_k := genStrongEReal_oneStep_lyapunov hm A y hμ hρ_mem.1 hρ_mem.2 hR_prop
          hR_lsc hR_sconv hsp hquad.le (seq k)
          (genStrongERealSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k)
        exact hstep_k.trans ((mul_le_mul_of_nonneg_left ih hρ_mem.1.le).trans_eq (by ring))
    have hΔθ_zero : Tendsto (fun k ↦ ‖(seq k).θCurr - (seq k).θPrev‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      have hprev_t : Tendsto (fun k ↦ (seq k).θPrev) atTop (𝓝 θStar) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        exact hθ_tendsto
      simpa using hθ_tendsto.sub hprev_t
    have hkl_zero : Tendsto (fun k ↦ klBregmanDivReal m sStar (seq k).sCurr) atTop (𝓝 0) := by
      have hbound : ∀ k, klBregmanDivReal m sStar (seq k).sCurr ≤
          σ * (elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
            ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖)) := by
        intro k
        have hsCurr := genStrongERealSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k
        have hl1_le : l1Norm ((seq k).sCurr - sStar) ≤ (m : ℝ) := by
          rw [l1Norm_def]
          calc ∑ i : Fin m, |(seq k).sCurr i - sStar i| ≤ ∑ _i : Fin m, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h1 := Set.Ioo_subset_Icc_self (hsCurr i)
                have h2 := hsp.2.1 i
                rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
            _ = (m : ℝ) := by simp
        have habs : |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - sStar)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))| ≤
            matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖ :=
          (inner_le_matOpNorm A ((seq k).sCurr - sStar) _).trans
            (by gcongr; exact matOpNorm_nonneg A)
        have hVk := elasticNetLyapunov_def m n A ρ τ σ θStar sStar (seq k)
        have hE := elasticNetEnergy_def m n τ σ θStar sStar (seq k)
        have h1 : σ⁻¹ * klBregmanDivReal m sStar (seq k).sCurr ≤
            elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
              ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖) := by
          have hnn1 : 0 ≤ (2 * τ)⁻¹ * ‖θStar - (seq k).θCurr‖ ^ 2 :=
            mul_nonneg hτ_inv_nn (sq_nonneg _)
          have hnn2 : 0 ≤ ρ * ((2 * τ)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2) :=
            mul_nonneg hρ_mem.1.le (mul_nonneg hτ_inv_nn (sq_nonneg _))
          have hle_abs : -(ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - sStar)
              (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))) ≤
              ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖) := by
            have h := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans habs) hρ_mem.1.le
            linarith
          nlinarith [hle_abs]
        have hmul := mul_le_mul_of_nonneg_left h1 hσ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at hmul
      refine squeeze_zero (fun k ↦ klBregmanDivReal_nonneg m _ _) hbound ?_
      have h1 : Tendsto (fun k ↦ σ * (elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
          ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖))) atTop
          (𝓝 (σ * (0 + ρ * (matOpNorm A * (m : ℝ) * 0)))) :=
        tendsto_const_nhds.mul
          (hV_zero.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hΔθ_zero)))
      simpa using h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt_zero : Tendsto (fun k ↦ Real.sqrt (2⁻¹ * klBregmanDivReal m sStar (seq k).sCurr))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hkl_zero :
        Tendsto (fun k ↦ 2⁻¹ * klBregmanDivReal m sStar (seq k).sCurr) atTop (𝓝 (2⁻¹ * 0))).sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt_zero
    have hsCurr := genStrongERealSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k
    have hp := two_mul_norm_sq_le_klBregmanDivReal hsp.2.1
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i))
      (klBregmanDiv_ne_top_of_mem_Ioo hsp.2.1 hsCurr)
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (sStar - (seq k).sCurr))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hcond := (isGenSaddlePoint_iff_optCond hm A y R θStar sStar).mp hsp
    rw [hcond.2 i]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  have hgrad_eq : A.toEuclideanLin θStar - gradPsi m sStar = 0 := by
    have hcond := (isGenSaddlePoint_iff_optCond hm A y R θStar sStar).mp hsp
    ext i
    simp only [PiLp.sub_apply, PiLp.zero_apply, gradPsi_apply, hcond.2 i,
      Real.log_sigmoid_div_one_sub, sub_self]
  have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m)) := A.toEuclideanLin.continuous_of_finiteDimensional
  have hcont_at : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ gradPsi m s) sStar := by
    have hfun : (fun s : EuclideanSpace ℝ (Fin m) ↦ gradPsi m s) =
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
          (fun s : EuclideanSpace ℝ (Fin m) ↦ fun i : Fin m ↦ Real.log (s i / (1 - s i))) := by
      ext s i; rfl
    rw [hfun]
    refine ContinuousAt.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt) ?_
    rw [continuousAt_pi]; intro i
    have hcomp_s : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ s i) sStar :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).continuousAt
    exact (hcomp_s.div (continuousAt_const.sub hcomp_s)
      (sub_pos.mpr (hsStar_oo i).2).ne').log
      (div_pos (hsStar_oo i).1 (sub_pos.mpr (hsStar_oo i).2)).ne'
  have hres_tendsto : Tendsto (fun k ↦ A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr)
      atTop (𝓝 0) := by
    rw [← hgrad_eq]
    exact (hA_cont.continuousAt.tendsto.comp hθ_tendsto).sub (hcont_at.tendsto.comp hs_tendsto)
  exact ⟨hθ_tendsto, hs_tendsto, by simpa using hres_tendsto.norm⟩

/-! ### 3. Extended-real strongly convex non-vacuity witness ($m = 6, n = 2$) -/

/-- Box-constrained quadratic penalty $R(\theta) = \frac{1}{2}\|\theta\|_2^2 +
\iota_{[-1, 1]^2}(\theta)$ taking `⊤` outside $[-1, 1]^2$. -/
@[expose] noncomputable def boxQuadPenalty (θ : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if ∀ j : Fin 2, θ j ∈ Set.Icc (-1 : ℝ) 1 then
    (((1 / 2 : ℝ) * ‖θ‖ ^ 2 : ℝ) : EReal)
  else ⊤

lemma nonVacuity_witness_genStrongEReal :
    boxQuadPenalty (WithLp.toLp 2 ![2, 0]) = ⊤ ∧
      TauCeti.IsProper boxQuadPenalty ∧
      LowerSemicontinuous boxQuadPenalty ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | quadSub 1 boxQuadPenalty p.1 ≤ p.2} ∧
      (∃! p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 6),
        IsGenSaddlePoint 6 2 witnessMatrix witnessLabels boxQuadPenalty p.1 p.2) ∧
      (∃ (θStar : EuclideanSpace ℝ (Fin 2)) (sStar : EuclideanSpace ℝ (Fin 6)),
        IsGenSaddlePoint 6 2 witnessMatrix witnessLabels boxQuadPenalty θStar sStar ∧
        let lam2 : ℝ := (6 : ℝ) * 1
        let ρ := elasticNetContractRho 6 (matOpNorm witnessMatrix) lam2
        let σ := elasticNetSigma ρ
        let τ := elasticNetTau lam2 ρ
        let s0 : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
        ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ k : ℕ, (1 / 2 : ℝ) * ‖θStar - (genStrongERealSeq 6 2 witnessMatrix witnessLabels
              boxQuadPenalty ρ σ τ 0 s0 k).θCurr‖ ^ 2 ≤
            ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - 0‖ ^ 2 +
              lam2⁻¹ * klBregmanDivReal 6 sStar s0))) := by
  have htop_ex : boxQuadPenalty (WithLp.toLp 2 ![2, 0]) = ⊤ := by
    rw [boxQuadPenalty, ite_eq_right]
    intro h
    have h0 := h 0
    simp at h0
  have hprop : TauCeti.IsProper boxQuadPenalty := by
    refine TauCeti.isProper_iff.mpr ⟨fun θ ↦ ?_, 0, ?_⟩
    · rw [boxQuadPenalty]
      split_ifs
      · exact EReal.coe_ne_bot _
      · simp
    · rw [boxQuadPenalty, ite_eq_left (fun _ ↦ ⟨by norm_num, by norm_num⟩)]
      exact EReal.coe_ne_top _
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {θ | ∀ j : Fin 2, θ j ∈ Set.Icc (-1 : ℝ) 1}
  have hΩ_closed : IsClosed Ω := by
    rw [show Ω = ⋂ j : Fin 2, (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ j) ⁻¹' Set.Icc (-1) 1 by
      ext; simp [Ω]]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab j
    dsimp only [Ω, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    constructor
    · nlinarith [(hx j).1, (hy j).1]
    · nlinarith [(hx j).2, (hy j).2]
  have hlsc : LowerSemicontinuous boxQuadPenalty := by
    intro θ a ha
    by_cases hθ : θ ∈ Ω
    · have hθ' : ∀ j : Fin 2, θ j ∈ Set.Icc (-1 : ℝ) 1 := hθ
      rw [boxQuadPenalty, ite_eq_left hθ'] at ha
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) :=
        continuous_coe_real_ereal.comp (by fun_prop)
      filter_upwards [hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds ha)] with z hz
      rw [boxQuadPenalty]
      split_ifs
      · exact hz
      · induction a using EReal.rec with
        | bot => exact (EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)
        | top => exact absurd ha (not_lt_of_ge le_top)
        | coe r => exact EReal.coe_lt_top r
    · have hθ' : ¬ ∀ j : Fin 2, θ j ∈ Set.Icc (-1 : ℝ) 1 := hθ
      rw [boxQuadPenalty, ite_eq_right hθ'] at ha
      filter_upwards [hΩ_closed.isOpen_compl.mem_nhds hθ] with z hz
      have hz' : ¬ ∀ j : Fin 2, z j ∈ Set.Icc (-1 : ℝ) 1 := hz
      rw [boxQuadPenalty, ite_eq_right hz']
      exact ha
  have hsconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
      quadSub 1 boxQuadPenalty p.1 ≤ p.2} := by
    have hfun : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ quadSub 1 boxQuadPenalty θ) =
        fun θ ↦ if θ ∈ Ω then ((0 : ℝ) : EReal) else ⊤ := by
      ext θ
      rw [quadSub_def, boxQuadPenalty]
      by_cases hθ : θ ∈ Ω
      · have hθ' : ∀ j : Fin 2, θ j ∈ Set.Icc (-1 : ℝ) 1 := hθ
        rw [ite_eq_left hθ', ite_eq_left hθ, ← EReal.coe_sub]
        congr 1
        ring
      · have hθ' : ¬ ∀ j : Fin 2, θ j ∈ Set.Icc (-1 : ℝ) 1 := hθ
        rw [ite_eq_right hθ', ite_eq_right hθ, EReal.top_sub_coe]
    have heq : {p : EuclideanSpace ℝ (Fin 2) × ℝ | quadSub 1 boxQuadPenalty p.1 ≤ p.2} =
        {p : EuclideanSpace ℝ (Fin 2) × ℝ |
          (if p.1 ∈ Ω then ((0 : ℝ) : EReal) else ⊤) ≤ p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, congrFun hfun p.1]
    rw [heq]
    exact (TauCeti.convexOn_iff_convex_epigraph_ite (E := EuclideanSpace ℝ (Fin 2))
      (Ω := Ω) (u := fun _ ↦ 0)).mp (convexOn_const (0 : ℝ) hΩ_conv)
  have hm : (0 : ℕ) < 6 := by norm_num
  have hA : witnessMatrix ≠ 0 := nonVacuity_witness_elasticNet_and_lasso.1
  have hopA : 0 < matOpNorm witnessMatrix := nonVacuity_witness_elasticNet_and_lasso.2.1
  have hlam2 : 0 < (6 : ℝ) * 1 := by norm_num
  have hρ_mem := elasticNetContractRho_mem_Ioo hm hopA hlam2
  have huniq := existsUnique_isGenSaddlePoint_of_strongConvex 6 2 hm witnessMatrix witnessLabels
    zero_lt_one hprop hlsc hsconv
  obtain ⟨⟨θStar, sStar⟩, hsp, huniq_all⟩ := huniq
  have huniq' : ∃! p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 6),
      IsGenSaddlePoint 6 2 witnessMatrix witnessLabels boxQuadPenalty p.1 p.2 :=
    ⟨(θStar, sStar), hsp, huniq_all⟩
  refine ⟨htop_ex, hprop, hlsc, hsconv, huniq', θStar, sStar, hsp, hρ_mem, fun k ↦ ?_⟩
  exact genStrongEReal_linear_convergence_canonical hm hA witnessLabels zero_lt_one hprop hlsc
    hsconv hsp 0 (fun _ ↦ by norm_num) k

end GeneralStrongEReal

end Papers.arxiv_2111_15426
