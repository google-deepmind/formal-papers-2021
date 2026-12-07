module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Mammarella, Victor Mirasierra,
   Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene, "Chance constrained sets approximation: A
   probabilistic scaling approach -- EXTENDED VERSION", arXiv:2101.06052 (v2),
   https://arxiv.org/abs/2101.06052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.LpDualAttainment
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2101_06052.FormulationExamples
public import Papers.arxiv_2101_06052.ProbabilisticScaling

import Mathlib.Topology.MetricSpace.Basic

/-!
# Norm-Based Scalable Approximating Sets, Relaxed Design, and Gaussian RBFN Interval Estimation

Closed-form dual-norm scaling factors for $\ell_p$ norm-based scalable approximating sets
$\theta_c \oplus \gamma H \mathbb{B}_p^s$, conjugate-pair specializations to ellipsoids,
cross-polytopes, and zonotopes, interior characterization of zero scaling under full row rank,
convexity and soft-constrained hinge relaxation of candidate norm-based set design, and Gaussian
radial basis function network probabilistic set-membership and tight extreme interval prediction
bounds, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_06052.normConstraintSlack`,
  `Papers.arxiv_2101_06052.normConstraintDualRadius`,
  `Papers.arxiv_2101_06052.normConstraintFactor`, `Papers.arxiv_2101_06052.normScalingFactor`:
  row slack, dual-norm sensitivity, piecewise ratio, and closed-form minimum scaling factor.
- `Papers.arxiv_2101_06052.scalableSAS_normBasedShape_subset_iff`,
  `Papers.arxiv_2101_06052.extScalableSAS_normBasedShape_subset_iff`,
  `Papers.arxiv_2101_06052.scalingFactor_normBasedShape_eq`,
  `Papers.arxiv_2101_06052.scalingFactor_normBasedShape_univ_eq`,
  `Papers.arxiv_2101_06052.scalingFactor_ellipsoidShape_eq`,
  `Papers.arxiv_2101_06052.scalingFactor_l1Shape_eq`,
  `Papers.arxiv_2101_06052.scalingFactor_zonotopeShape_eq`,
  `Papers.arxiv_2101_06052.normScalingFactor_eq_zero_iff_notMem_interior`: general-domain
  and unconstrained (`Set.univ`) inclusion equivalences, closed-form scaling factor, conjugate
  specializations, and full-row-rank interior criterion.
- `Papers.arxiv_2101_06052.normCandidate_subset_sampledConstraintSet_iff`,
  `Papers.arxiv_2101_06052.convex_normCandidateFeasibleSet`,
  `Papers.arxiv_2101_06052.IsRelaxedNormFeasible`,
  `Papers.arxiv_2101_06052.isRelaxedNormFeasible_zero_iff_of_subset`,
  `Papers.arxiv_2101_06052.relaxedNormObjective`,
  `Papers.arxiv_2101_06052.exists_relaxedNormFeasible`,
  `Papers.arxiv_2101_06052.convex_relaxedNormFeasibleSet`,
  `Papers.arxiv_2101_06052.convexOn_relaxedHingePenalty`: candidate design reformulation,
  feasible-set convexity, universal feasibility, and hinge-relaxation convexity.
- `Papers.arxiv_2101_06052.gaussianRBFRegressor`, `Papers.arxiv_2101_06052.gaussianRBFN`,
  `Papers.arxiv_2101_06052.diagBoxLower`, `Papers.arxiv_2101_06052.diagBoxUpper`,
  `Papers.arxiv_2101_06052.scalableSAS_diagonal_normBasedShape_top_eq_Icc`,
  `Papers.arxiv_2101_06052.rbfn_member_interval_bounds`,
  `Papers.arxiv_2101_06052.rbfn_extreme_tight_interval_bounds`,
  `Papers.arxiv_2101_06052.rbfn_diagonal_probabilistic_scaling_guarantee`: Gaussian radial basis
  model, diagonal $\ell_\infty$ box identity, tight extreme interval bounds, and scaling guarantee.

## Source correspondence

Anchored to `Prob_scaling_Automatica.tex` (`arXiv:2101.06052v2`):
Subsection 1.1 (`194-198`), Section 6 (`832-949`, ``, `\eqref{eq:normSAS}`,
``, `\eqref{gammaell}`, ``, `\eqref{prob:relaxed}`), Section 7
(`950-1020`, ``, `\eqref{eq:fps:set-membership}`, eqs. `(22)`–`(23)`), and
Appendix A.3 (`1171-1197`, ``).

## Formalization Notes

Documents two statement clarifications in Section 6 and Appendix A.3 of
`Prob_scaling_Automatica.tex` (`arXiv:2101.06052v2`), each
paired with a compiling genuine-carrier counterexample in `Papers/arxiv_2101_06052/Errata.lean`:
1. Theorem 2 (`850-866`), Section 6.2 (`895-903`), and Appendix A.3 (`1173-1176`) omit the
   ambient constraint domain $\Theta \subseteq \mathbb{R}^{n_\theta}$ from Section 2 (`203, 229`),
   implicitly specializing to $\Theta = \mathbb{R}^{n_\theta}$ (`Set.univ`); for proper subsets
   $\Theta \subsetneq \mathbb{R}^{n_\theta}$, the true scaling factor is the minimum with
   `setScalingFactor θc (normBasedShape H p) Θ`, and candidate containment requires
   `scalableSAS θc (normBasedShape H p) 1 ⊆ Θ` (see
   `Papers.arxiv_2101_06052.counterexample_norm_scaling_proper_domain`).
2. Line `867-868` asserts $\gamma(w) = 0 \iff \theta_c \notin \mathrm{int}\,\mathbb{X}(w)$ under
   only $s \ge n_\theta$ (`840`), omitting the full row rank assumption
   `Function.Surjective H.mulVec` needed for the reverse implication (see
   `Papers.arxiv_2101_06052.counterexample_norm_zero_scaling_non_surjective`).
-/

public section

namespace Papers.arxiv_2101_06052

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Closed-Form Scaling Factor for Norm-Based Scalable Approximating Sets -/

/-- Nominal linear-inequality slack $\tau_\ell = g_\ell - f_\ell^\top \theta_c$ at $\theta_c$. -/
def normConstraintSlack {nθ nℓ : ℕ} (θc : Fin nθ → ℝ) (F : Fin nℓ → Fin nθ → ℝ) (g : Fin nℓ → ℝ)
    (ℓ : Fin nℓ) : ℝ := g ℓ - dotProduct (F ℓ) θc
/-- Definitional expansion of `normConstraintSlack`. -/
theorem normConstraintSlack_def {nθ nℓ : ℕ} (θc : Fin nθ → ℝ) (F : Fin nℓ → Fin nθ → ℝ)
    (g : Fin nℓ → ℝ) : normConstraintSlack θc F g = fun ℓ ↦ g ℓ - dotProduct (F ℓ) θc := by rfl
/-- Row evaluation of `normConstraintSlack`. -/
@[simp, grind =] theorem normConstraintSlack_apply {nθ nℓ : ℕ} (θc : Fin nθ → ℝ)
    (F : Fin nℓ → Fin nθ → ℝ) (g : Fin nℓ → ℝ) (ℓ : Fin nℓ) :
    normConstraintSlack θc F g ℓ = g ℓ - dotProduct (F ℓ) θc := by rfl

/-- Dual-norm sensitivity $\rho_\ell = \|H^\top f_\ell\|_q$ of the $\ell$-th inequality. -/
noncomputable def normConstraintDualRadius {nθ s nℓ : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (q : ℝ≥0∞)
    (F : Fin nℓ → Fin nθ → ℝ) (ℓ : Fin nℓ) : ℝ := ‖WithLp.toLp q (Hᵀ *ᵥ F ℓ)‖
/-- Definitional expansion of `normConstraintDualRadius`. -/
theorem normConstraintDualRadius_def {nθ s nℓ : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (q : ℝ≥0∞)
    (F : Fin nℓ → Fin nθ → ℝ) :
    normConstraintDualRadius H q F = fun ℓ ↦ ‖WithLp.toLp q (Hᵀ *ᵥ F ℓ)‖ := by rfl
/-- Row evaluation of `normConstraintDualRadius`. -/
@[simp, grind =] theorem normConstraintDualRadius_apply {nθ s nℓ : ℕ}
    (H : Matrix (Fin nθ) (Fin s) ℝ) (q : ℝ≥0∞) (F : Fin nℓ → Fin nθ → ℝ) (ℓ : Fin nℓ) :
    normConstraintDualRadius H q F ℓ = ‖WithLp.toLp q (Hᵀ *ᵥ F ℓ)‖ := by rfl

/-- Single-constraint extended-real scaling ratio in $[0, \infty]$: $0$ if $\tau < 0$, $\infty$ if
$\tau \ge 0$ and $\rho = 0$, and $\tau / \rho$ if $\tau \ge 0$ and $\rho > 0$. -/
noncomputable def normConstraintFactor (τ ρ : ℝ) : ℝ≥0∞ :=
  if τ < 0 then 0 else if ρ = 0 then ⊤ else ENNReal.ofReal (τ / ρ)
/-- Definitional expansion of `normConstraintFactor`. -/
theorem normConstraintFactor_def (τ ρ : ℝ) : normConstraintFactor τ ρ =
    if τ < 0 then 0 else if ρ = 0 then ⊤ else ENNReal.ofReal (τ / ρ) := by rfl
/-- Evaluation of `normConstraintFactor` when `τ < 0`. -/
@[simp, grind =] theorem normConstraintFactor_of_neg {τ : ℝ} (hτ : τ < 0) (ρ : ℝ) :
    normConstraintFactor τ ρ = 0 := by
  rw [normConstraintFactor_def, ite_eq_left_iff.mpr fun h ↦ (h hτ).elim]
/-- Evaluation of `normConstraintFactor` when `0 ≤ τ` and `ρ = 0`. -/
@[simp, grind =] theorem normConstraintFactor_of_nonneg_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    normConstraintFactor τ 0 = ⊤ := by
  rw [normConstraintFactor_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hτ h).elim]; simp
/-- Evaluation of `normConstraintFactor` when `0 ≤ τ` and `0 < ρ`. -/
@[simp, grind =] theorem normConstraintFactor_of_nonneg_pos {τ ρ : ℝ} (hτ : 0 ≤ τ) (hρ : 0 < ρ) :
    normConstraintFactor τ ρ = ENNReal.ofReal (τ / ρ) := by
  rw [normConstraintFactor_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hτ h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hρ.ne' h).elim]

/-- Closed-form extended-real scaling factor $\min_\ell \gamma_\ell$ for norm-based sets
$\theta_c \oplus \gamma H \mathbb{B}_p^s$ relative to $\{\theta : F\theta \le g\}$. -/
noncomputable def normScalingFactor {nθ s nℓ : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (q : ℝ≥0∞)
    (θc : Fin nθ → ℝ) (F : Fin nℓ → Fin nθ → ℝ) (g : Fin nℓ → ℝ) : ℝ≥0∞ :=
  Finset.univ.inf fun ℓ : Fin nℓ ↦
    normConstraintFactor (normConstraintSlack θc F g ℓ) (normConstraintDualRadius H q F ℓ)
/-- Definitional expansion of `normScalingFactor`. -/
theorem normScalingFactor_def {nθ s nℓ : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (q : ℝ≥0∞)
    (θc : Fin nθ → ℝ) (F : Fin nℓ → Fin nθ → ℝ) (g : Fin nℓ → ℝ) : normScalingFactor H q θc F g =
      Finset.univ.inf fun ℓ ↦
        normConstraintFactor (normConstraintSlack θc F g ℓ) (normConstraintDualRadius H q F ℓ) := by
  rfl

private lemma coe_le_normConstraintFactor_iff {r : ℝ≥0} {τ ρ : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) :
    (r : ℝ≥0∞) ≤ normConstraintFactor τ ρ ↔ (r : ℝ) * ρ ≤ τ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp [hτ]
  · rw [normConstraintFactor_of_nonneg_pos hτ hρ_pos, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (div_nonneg hτ hρ_pos.le), le_div_iff₀ hρ_pos]

private lemma dotProduct_center_add_mulVec {nθ s : ℕ} (f θc : Fin nθ → ℝ) (r : ℝ)
    (H : Matrix (Fin nθ) (Fin s) ℝ) (z : Fin s → ℝ) :
    dotProduct f (θc + r • (H *ᵥ z)) = dotProduct f θc + r * dotProduct (Hᵀ *ᵥ f) z := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Finite-radius dual-norm reformulation of $\theta_c \oplus r H \mathbb{B}_p^s \subseteq
\mathbb{X}(w)$ over an arbitrary parameter domain `Θ`. -/
theorem scalableSAS_normBasedShape_subset_iff {𝒲 : Type*} {nθ s nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞)
    [p.HolderConjugate q] (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ)
    (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) (r : ℝ≥0) :
    scalableSAS θc (normBasedShape H p) r ⊆ scenarioSet Θ F g w ↔
      scalableSAS θc (normBasedShape H p) r ⊆ Θ ∧
        ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θc + (r : ℝ) * ‖WithLp.toLp q (Hᵀ *ᵥ F w ℓ)‖ ≤ g w ℓ := by
  have hrow (ℓ : Fin nℓ) : (∀ z : Fin s → ℝ, ‖WithLp.toLp p z‖ ≤ 1 →
        dotProduct (F w ℓ) (θc + (r : ℝ) • (H *ᵥ z)) ≤ g w ℓ) ↔
      dotProduct (F w ℓ) θc + (r : ℝ) * ‖WithLp.toLp q (Hᵀ *ᵥ F w ℓ)‖ ≤ g w ℓ := by
    have hstep : (∀ z : Fin s → ℝ, ‖WithLp.toLp p z‖ ≤ 1 →
          dotProduct (F w ℓ) (θc + (r : ℝ) • (H *ᵥ z)) ≤ g w ℓ) ↔
        ∀ z : Fin s → ℝ, ‖WithLp.toLp p z‖ ≤ 1 →
          (r : ℝ) * dotProduct (Hᵀ *ᵥ F w ℓ) z ≤ g w ℓ - dotProduct (F w ℓ) θc :=
      forall_congr' fun z ↦ imp_congr_right fun _ ↦ by
        rw [dotProduct_center_add_mulVec]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hstep, ChanceConstrained.forall_unitBall_mul_dotProduct_le_iff p q (Hᵀ *ᵥ F w ℓ)
      (NNReal.coe_nonneg r)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨fun hsub ↦ ⟨fun _ hθ ↦ (mem_scenarioSet_iff.mp (hsub hθ)).1,
    fun ℓ ↦ (hrow ℓ).mp fun z hz ↦ (mem_scenarioSet_iff.mp (hsub (mem_scalableSAS_iff.mpr
      ⟨H *ᵥ z, mem_normBasedShape_iff.mpr ⟨z, hz, rfl⟩, rfl⟩))).2 ℓ⟩, fun ⟨hΘ, h⟩ _ hmem ↦ ?_⟩
  have hmemΘ : _ ∈ Θ := hΘ hmem
  rcases mem_scalableSAS_iff.mp hmem with ⟨_, hv, rfl⟩
  rcases mem_normBasedShape_iff.mp hv with ⟨z, hz, rfl⟩
  exact mem_scenarioSet_iff.mpr ⟨hmemΘ, fun ℓ ↦ (hrow ℓ).mpr (h ℓ) z hz⟩

/-- Unconstrained (`Θ = Set.univ`) finite-radius dual-norm reformulation of
$\theta_c \oplus r H \mathbb{B}_p^s \subseteq \mathbb{X}(w)$. -/
theorem scalableSAS_normBasedShape_subset_univ_iff {𝒲 : Type*} {nθ s nℓ : ℕ}
    (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q] (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) (r : ℝ≥0) :
    scalableSAS θc (normBasedShape H p) r ⊆ scenarioSet Set.univ F g w ↔
      ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θc + (r : ℝ) * ‖WithLp.toLp q (Hᵀ *ᵥ F w ℓ)‖ ≤ g w ℓ := by
  simpa using scalableSAS_normBasedShape_subset_iff Set.univ H p q θc F g w r

/-- Unconstrained (`Θ = Set.univ`) extended-real inclusion characterization:
$\theta_c \oplus \gamma H \mathbb{B}_p^s \subseteq \mathbb{X}(w)$ holds iff
$F(w)\theta_c \le g(w)$ and
$\gamma \le \mathrm{normScalingFactor}\, H\, q\, \theta_c\, (F w)\, (g w)$. -/
theorem extScalableSAS_normBasedShape_subset_univ_iff {𝒲 : Type*} {nθ s nℓ : ℕ}
    (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q] (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) (γ : ℝ≥0∞) :
    extScalableSAS θc (normBasedShape H p) γ ⊆ scenarioSet Set.univ F g w ↔
      (∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θc ≤ g w ℓ) ∧
        γ ≤ normScalingFactor H q θc (F w) (g w) := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hfinite (r : ℝ≥0) : scalableSAS θc (normBasedShape H p) r ⊆ scenarioSet Set.univ F g w ↔
      (∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θc ≤ g w ℓ) ∧
        (r : ℝ≥0∞) ≤ normScalingFactor H q θc (F w) (g w) := by
    rw [scalableSAS_normBasedShape_subset_univ_iff H p q θc F g w r, normScalingFactor_def,
      Finset.le_inf_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hθc, hle⟩ ℓ ↦ ?_⟩
    · have hθc (ℓ : Fin nℓ) : dotProduct (F w ℓ) θc ≤ g w ℓ := by
        linarith [h ℓ, mul_nonneg (NNReal.coe_nonneg r) (norm_nonneg (WithLp.toLp q (Hᵀ *ᵥ F w ℓ)))]
      refine ⟨hθc, fun ℓ _ ↦ ?_⟩
      rw [normConstraintSlack_apply, normConstraintDualRadius_apply]
      exact (coe_le_normConstraintFactor_iff (sub_nonneg.mpr (hθc ℓ)) (norm_nonneg _)).mpr
        (by linarith [h ℓ])
    · have hℓ := hle ℓ (Finset.mem_univ ℓ)
      rw [normConstraintSlack_apply, normConstraintDualRadius_apply] at hℓ
      linarith [(coe_le_normConstraintFactor_iff (sub_nonneg.mpr (hθc ℓ)) (norm_nonneg _)).mp hℓ]
  cases γ with
  | coe r => rw [extScalableSAS_coe]; exact hfinite r
  | top =>
    rw [extScalableSAS_top, Set.iUnion_subset_iff, top_le_iff]; simp_rw [hfinite]
    refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun ⟨hθc, htop⟩ r ↦ ⟨hθc, htop ▸ le_top⟩⟩
    cases hns : normScalingFactor H q θc (F w) (g w) with
    | top => rfl
    | coe x =>
      exact absurd (ENNReal.coe_le_coe.mp (hns ▸ (h (x + 1)).2)) (lt_add_one x).not_ge

/-- Extended-real inclusion characterization over an arbitrary domain `Θ`:
$\theta_c \oplus \gamma H \mathbb{B}_p^s \subseteq \mathbb{X}(w)$ holds iff
$\theta_c \oplus \gamma H \mathbb{B}_p^s \subseteq \Theta$, $F(w)\theta_c \le g(w)$, and
$\gamma \le \mathrm{normScalingFactor}\, H\, q\, \theta_c\, (F w)\, (g w)$. -/
theorem extScalableSAS_normBasedShape_subset_iff {𝒲 : Type*} {nθ s nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q]
    (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) (γ : ℝ≥0∞) :
    extScalableSAS θc (normBasedShape H p) γ ⊆ scenarioSet Θ F g w ↔
      extScalableSAS θc (normBasedShape H p) γ ⊆ Θ ∧
        (∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θc ≤ g w ℓ) ∧
        γ ≤ normScalingFactor H q θc (F w) (g w) := by
  have hsplit : extScalableSAS θc (normBasedShape H p) γ ⊆ scenarioSet Θ F g w ↔
      extScalableSAS θc (normBasedShape H p) γ ⊆ Θ ∧
        extScalableSAS θc (normBasedShape H p) γ ⊆ scenarioSet Set.univ F g w :=
    ⟨fun h ↦ ⟨fun θ hθ ↦ (mem_scenarioSet_iff.mp (h hθ)).1,
        fun θ hθ ↦ mem_scenarioSet_iff.mpr ⟨mem_univ _, (mem_scenarioSet_iff.mp (h hθ)).2⟩⟩,
      fun ⟨hΘ, hY⟩ θ hθ ↦ mem_scenarioSet_iff.mpr ⟨hΘ hθ, (mem_scenarioSet_iff.mp (hY hθ)).2⟩⟩
  exact hsplit.trans (and_congr_right fun _ ↦
    extScalableSAS_normBasedShape_subset_univ_iff H p q θc F g w γ)

/-- **Unconstrained closed-form scaling factor for norm-based approximating sets**: on
`Θ = Set.univ`, for Hölder conjugate exponents $p$ and $q$, the maximal scaling factor of
$\theta_c \oplus \gamma H \mathbb{B}_p^s$ inside `scenarioSet Set.univ F g w` equals
`normScalingFactor H q θc (F w) (g w)`. -/
theorem scalingFactor_normBasedShape_univ_eq {𝒲 : Type*} {nθ s nℓ : ℕ}
    (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q] (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Set.univ (normBasedShape H p) θc F g w =
      normScalingFactor H q θc (F w) (g w) := by
  by_cases hθc : ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θc ≤ g w ℓ
  · rw [scalingFactor_eq_iSup_of_mem (mem_scenarioSet_iff.mpr ⟨mem_univ _, hθc⟩)]
    refine le_antisymm (iSup₂_le fun r hr ↦ ((extScalableSAS_normBasedShape_subset_univ_iff
      H p q θc F g w r).mp (extScalableSAS_coe θc _ r ▸ hr)).2) (le_iSup_iff.mpr fun b hb ↦ ?_)
    rcases eq_or_ne b ⊤ with rfl | hb_ne
    · exact le_top
    · lift b to ℝ≥0 using hb_ne; by_contra! hlt
      have hex : ∃ r : ℝ≥0,
          (b : ℝ≥0∞) < r ∧ (r : ℝ≥0∞) ≤ normScalingFactor H q θc (F w) (g w) := by
        cases hns : normScalingFactor H q θc (F w) (g w) with
        | top => exact ⟨b + 1, ENNReal.coe_lt_coe.mpr (lt_add_one b), le_top⟩
        | coe y =>
          rw [hns, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt
          exact ⟨(b + y) / 2,
            ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by push_cast; linarith)),
            ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by push_cast; linarith))⟩
      obtain ⟨r, hbr, hr_le⟩ := hex
      have hr_sub : scalableSAS θc (normBasedShape H p) r ⊆ scenarioSet Set.univ F g w :=
        extScalableSAS_coe θc _ r ▸
          (extScalableSAS_normBasedShape_subset_univ_iff H p q θc F g w r).mpr ⟨hθc, hr_le⟩
      exact absurd (((le_iSup (fun _ ↦ (r : ℝ≥0∞)) hr_sub).trans (hb r)).trans_lt hbr) (lt_irrefl _)
  · rw [scalingFactor_eq_zero_of_notMem (fun h ↦ hθc (mem_scenarioSet_iff.mp h).2)]
    push Not at hθc; obtain ⟨ℓ₀, hlt⟩ := hθc; symm; rw [← le_zero_iff, normScalingFactor_def]
    exact Finset.inf_le_of_le (Finset.mem_univ ℓ₀)
      (by rw [normConstraintSlack_apply, normConstraintFactor_of_neg (sub_neg.mpr hlt)])

/-- **General-domain closed-form scaling factor for norm-based approximating sets**: for any
`Θ : Set (Fin nθ → ℝ)` and Hölder conjugate exponents $p$ and $q$, `scalingFactor` equals the
minimum of the ambient-domain factor `setScalingFactor θc (normBasedShape H p) Θ` and
`normScalingFactor H q θc (F w) (g w)`. -/
theorem scalingFactor_normBasedShape_eq {𝒲 : Type*} {nθ s nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q]
    (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Θ (normBasedShape H p) θc F g w =
      min (setScalingFactor θc (normBasedShape H p) Θ) (normScalingFactor H q θc (F w) (g w)) := by
  rw [← scalingFactor_normBasedShape_univ_eq H p q θc F g w]
  by_cases hθcΘ : θc ∈ Θ
  · by_cases hθcY : θc ∈ scenarioSet Set.univ F g w
    · have hθc : θc ∈ scenarioSet Θ F g w :=
        mem_scenarioSet_iff.mpr ⟨hθcΘ, (mem_scenarioSet_iff.mp hθcY).2⟩
      refine le_antisymm (le_min ?_ ?_) ?_
      · rw [scalingFactor_eq_iSup_of_mem hθc, setScalingFactor_eq_iSup_of_mem hθcΘ]
        exact iSup₂_le fun r hr ↦ le_iSup_of_le r (le_iSup (fun _ ↦ (r : ℝ≥0∞))
          fun θ hθ ↦ (mem_scenarioSet_iff.mp (hr hθ)).1)
      · rw [scalingFactor_eq_iSup_of_mem hθc, scalingFactor_eq_iSup_of_mem hθcY]
        exact iSup₂_le fun r hr ↦ le_iSup_of_le r (le_iSup (fun _ ↦ (r : ℝ≥0∞))
          fun θ hθ ↦ mem_scenarioSet_iff.mpr ⟨mem_univ _, (mem_scenarioSet_iff.mp (hr hθ)).2⟩)
      · by_contra! hlt
        lift scalingFactor Θ (normBasedShape H p) θc F g w to ℝ≥0 using hlt.ne_top with b hb
        have hb1 : (b : ℝ≥0∞) < setScalingFactor θc (normBasedShape H p) Θ :=
          hb ▸ hlt.trans_le (min_le_left _ _)
        have hb2 : (b : ℝ≥0∞) < scalingFactor Set.univ (normBasedShape H p) θc F g w :=
          hb ▸ hlt.trans_le (min_le_right _ _)
        rw [setScalingFactor_eq_iSup_of_mem hθcΘ, lt_iSup_iff] at hb1
        obtain ⟨r₁, hr₁⟩ := hb1; obtain ⟨hr₁_sub, hbr₁⟩ := lt_iSup_iff.mp hr₁
        rw [scalingFactor_eq_iSup_of_mem hθcY, lt_iSup_iff] at hb2
        obtain ⟨r₂, hr₂⟩ := hb2; obtain ⟨hr₂_sub, hbr₂⟩ := lt_iSup_iff.mp hr₂
        let r : ℝ≥0 := min r₁ r₂
        have hbr : (b : ℝ≥0∞) < r :=
          ENNReal.coe_lt_coe.mpr (lt_min (ENNReal.coe_lt_coe.mp hbr₁) (ENNReal.coe_lt_coe.mp hbr₂))
        have hr_sub : scalableSAS θc (normBasedShape H p) r ⊆ scenarioSet Θ F g w := by
          intro θ hθ
          have h1 := hr₁_sub (scalableSAS_mono_of_starShaped (starShaped_normBasedShape H p)
            (min_le_left r₁ r₂) hθ)
          have h2 := hr₂_sub (scalableSAS_mono_of_starShaped (starShaped_normBasedShape H p)
            (min_le_right r₁ r₂) hθ)
          exact mem_scenarioSet_iff.mpr ⟨h1, (mem_scenarioSet_iff.mp h2).2⟩
        exact absurd (hb ▸ le_scalingFactor_of_subset hθc hr_sub) hbr.not_ge
    · have hnot : θc ∉ scenarioSet Θ F g w := fun h ↦ hθcY
        (mem_scenarioSet_iff.mpr ⟨mem_univ _, (mem_scenarioSet_iff.mp h).2⟩)
      rw [scalingFactor_eq_zero_of_notMem hnot, scalingFactor_eq_zero_of_notMem hθcY, min_zero]
  · have hnot : θc ∉ scenarioSet Θ F g w := fun h ↦ hθcΘ (mem_scenarioSet_iff.mp h).1
    rw [scalingFactor_eq_zero_of_notMem hnot, setScalingFactor_eq_zero_of_notMem hθcΘ, zero_min]

/-- General-domain closed-form scaling factor for ellipsoid shapes ($p = 2$, $p^* = 2$). -/
theorem scalingFactor_ellipsoidShape_eq {𝒲 : Type*} {nθ s nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (H : Matrix (Fin nθ) (Fin s) ℝ) (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ)
    (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Θ (normBasedShape H 2) θc F g w =
      min (setScalingFactor θc (normBasedShape H 2) Θ) (normScalingFactor H 2 θc (F w) (g w)) :=
  scalingFactor_normBasedShape_eq Θ H 2 2 θc F g w

/-- Unconstrained (`Θ = Set.univ`) closed-form scaling factor for ellipsoid shapes
($p = 2$, $p^* = 2$). -/
theorem scalingFactor_ellipsoidShape_univ_eq {𝒲 : Type*} {nθ s nℓ : ℕ}
    (H : Matrix (Fin nθ) (Fin s) ℝ) (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ)
    (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Set.univ (normBasedShape H 2) θc F g w = normScalingFactor H 2 θc (F w) (g w) :=
  scalingFactor_normBasedShape_univ_eq H 2 2 θc F g w

/-- General-domain closed-form scaling factor for $\ell_1$ cross-polytope shapes
($p = 1$, $p^* = \infty$). -/
theorem scalingFactor_l1Shape_eq {𝒲 : Type*} {nθ s nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (H : Matrix (Fin nθ) (Fin s) ℝ) (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ)
    (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Θ (normBasedShape H 1) θc F g w =
      min (setScalingFactor θc (normBasedShape H 1) Θ) (normScalingFactor H ⊤ θc (F w) (g w)) :=
  scalingFactor_normBasedShape_eq Θ H 1 ⊤ θc F g w

/-- Unconstrained (`Θ = Set.univ`) closed-form scaling factor for $\ell_1$ cross-polytope shapes
($p = 1$, $p^* = \infty$). -/
theorem scalingFactor_l1Shape_univ_eq {𝒲 : Type*} {nθ s nℓ : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ)
    (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Set.univ (normBasedShape H 1) θc F g w = normScalingFactor H ⊤ θc (F w) (g w) :=
  scalingFactor_normBasedShape_univ_eq H 1 ⊤ θc F g w

/-- General-domain closed-form scaling factor for zonotope and hyperbox shapes
($p = \infty$, $p^* = 1$). -/
theorem scalingFactor_zonotopeShape_eq {𝒲 : Type*} {nθ s nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (H : Matrix (Fin nθ) (Fin s) ℝ) (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ)
    (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Θ (normBasedShape H ⊤) θc F g w =
      min (setScalingFactor θc (normBasedShape H ⊤) Θ) (normScalingFactor H 1 θc (F w) (g w)) :=
  scalingFactor_normBasedShape_eq Θ H ⊤ 1 θc F g w

/-- Unconstrained (`Θ = Set.univ`) closed-form scaling factor for zonotope and hyperbox shapes
($p = \infty$, $p^* = 1$). -/
theorem scalingFactor_zonotopeShape_univ_eq {𝒲 : Type*} {nθ s nℓ : ℕ}
    (H : Matrix (Fin nθ) (Fin s) ℝ) (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ)
    (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Set.univ (normBasedShape H ⊤) θc F g w = normScalingFactor H 1 θc (F w) (g w) :=
  scalingFactor_normBasedShape_univ_eq H ⊤ 1 θc F g w

private lemma norm_le_of_mem_normBasedShape {nθ s : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ∃ B : ℝ, 0 < B ∧ ∀ v ∈ normBasedShape H p, ‖v‖ ≤ B := by
  let B : ℝ := max 1 (∑ i : Fin nθ, ∑ k : Fin s, |H i k|)
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B, hB_pos, fun v hv ↦ ?_⟩; rcases mem_normBasedShape_iff.mp hv with ⟨z, hz, rfl⟩
  rw [pi_norm_le_iff_of_nonneg hB_pos.le]; intro i
  have hzk (k : Fin s) : |z k| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (WithLp.toLp p z) k).trans hz
  have hrow_le : ∑ k : Fin s, |H i k| ≤ ∑ j : Fin nθ, ∑ k : Fin s, |H j k| :=
    Finset.single_le_sum (f := fun j : Fin nθ ↦ ∑ k : Fin s, |H j k|)
      (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (H j k)) (Finset.mem_univ i)
  calc
    ‖(H *ᵥ z) i‖ ≤ ∑ k : Fin s, |H i k| * |z k| := by
      rw [show ‖(H *ᵥ z) i‖ = |∑ k : Fin s, H i k * z k| by
        simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun k _ ↦ abs_mul (H i k) (z k))
    _ ≤ ∑ k : Fin s, |H i k| * 1 := by gcongr with k; exact hzk k
    _ ≤ B := (by simp : ∑ k : Fin s, |H i k| * 1 = ∑ k, |H i k|).trans_le
        (hrow_le.trans (le_max_right _ _))

private lemma exists_ball_subset_normBasedShape_of_surjective {nθ s : ℕ}
    {H : Matrix (Fin nθ) (Fin s) ℝ} (hH : Function.Surjective H.mulVec) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin nθ → ℝ, ‖v‖ ≤ c → v ∈ normBasedShape H p := by
  choose u hu using fun k : Fin nθ ↦ hH (Pi.single k 1)
  let M : ℝ := max 1 (∑ k : Fin nθ, ‖WithLp.toLp p (u k)‖)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1 / M, one_div_pos.mpr hM_pos, fun v hv ↦ mem_normBasedShape_iff.mpr
    ⟨∑ k : Fin nθ, v k • u k, ?_, ?_⟩⟩
  · have hvk (k : Fin nθ) : |v k| ≤ 1 / M := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v k).trans hv
    calc
      ‖WithLp.toLp p (∑ k : Fin nθ, v k • u k)‖
          = ‖∑ k : Fin nθ, v k • WithLp.toLp p (u k)‖ := by congr 1; ext j; simp
      _ ≤ ∑ k : Fin nθ, |v k| * ‖WithLp.toLp p (u k)‖ := (norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ k : Fin nθ, (1 / M) * ‖WithLp.toLp p (u k)‖ := by gcongr with k; exact hvk k
      _ ≤ (1 / M) * M := (Finset.mul_sum _ _ _).symm.trans_le
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (one_div_nonneg.mpr hM_pos.le))
      _ = 1 := one_div_mul_cancel hM_pos.ne'
  · have hmul : H *ᵥ ∑ k : Fin nθ, v k • u k = ∑ k : Fin nθ, v k • (H *ᵥ u k) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, show (∑ k : Fin nθ, v k • (H *ᵥ u k)) = ∑ k : Fin nθ, v k • Pi.single k (1 : ℝ) from
      Finset.sum_congr rfl fun k _ ↦ by rw [hu k]]
    ext i; simp [Pi.single_apply]

/-- **Interior characterization of zero scaling**: for an arbitrary domain `Θ`, when $1 \le p$ and
$H$ has full row rank (`Function.Surjective H.mulVec`), the scaling factor of
$\theta_c \oplus \gamma H \mathbb{B}_p^s$ inside `scenarioSet Θ F g w` equals $0$ iff $\theta_c$
lies outside `interior (scenarioSet Θ F g w)`. -/
theorem normScalingFactor_eq_zero_iff_notMem_interior {𝒲 : Type*} {nθ s nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) {H : Matrix (Fin nθ) (Fin s) ℝ} (hH : Function.Surjective H.mulVec)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ)
    (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Θ (normBasedShape H p) θc F g w = 0 ↔
      θc ∉ interior (scenarioSet Θ F g w) := by
  constructor
  · intro hzero hint
    obtain ⟨δ, hδ_pos, hball⟩ := (mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff).mp hint
    obtain ⟨B, hB_pos, hB_bound⟩ := norm_le_of_mem_normBasedShape H p
    let r : ℝ≥0 := ⟨δ / (2 * B), by positivity⟩
    have hr_pos : (0 : ℝ≥0∞) < r :=
      ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (show 0 < δ / (2 * B) by positivity))
    have hsub : scalableSAS θc (normBasedShape H p) r ⊆ scenarioSet Θ F g w := by
      intro θ hθ; rcases mem_scalableSAS_iff.mp hθ with ⟨v, hv, rfl⟩
      refine hball (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg r)]
      have hr_le : (r : ℝ) * ‖v‖ ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left (hB_bound v hv) (by positivity)).trans_eq
          (by change (δ / (2 * B)) * B = δ / 2; field_simp [hB_pos.ne'])
      linarith
    exact (not_lt_of_ge (hzero ▸ le_scalingFactor_of_subset (interior_subset hint) hsub)) hr_pos
  · intro hnot_int; by_contra hne
    have hpos : 0 < scalingFactor Θ (normBasedShape H p) θc F g w := pos_iff_ne_zero.mpr hne
    have hθc_mem : θc ∈ scenarioSet Θ F g w := by
      by_contra hnot; exact lt_irrefl 0 (scalingFactor_eq_zero_of_notMem hnot ▸ hpos)
    rw [scalingFactor_eq_iSup_of_mem hθc_mem, lt_iSup_iff] at hpos
    obtain ⟨r, hr_lt⟩ := hpos; obtain ⟨hr_sub, hr_pos_enn⟩ := lt_iSup_iff.mp hr_lt
    have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr_pos_enn)
    obtain ⟨c, hc_pos, hc_ball⟩ := exists_ball_subset_normBasedShape_of_surjective hH p
    refine hnot_int ((mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff).mpr
      ⟨(r : ℝ) * c, mul_pos hr_pos hc_pos, fun θ hθ ↦ ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    let v : Fin nθ → ℝ := (r : ℝ)⁻¹ • (θ - θc)
    have hv_norm : ‖v‖ ≤ c := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact (inv_mul_le_iff₀ hr_pos).mpr hθ.le
    refine hr_sub (mem_scalableSAS_iff.mpr ⟨v, hc_ball v hv_norm, ?_⟩)
    dsimp [v]; rw [smul_inv_smul₀ hr_pos.ne', add_sub_cancel]

/-- Unconstrained (`Θ = Set.univ`) specialization of
`normScalingFactor_eq_zero_iff_notMem_interior`. -/
theorem normScalingFactor_eq_zero_univ_iff_notMem_interior {𝒲 : Type*} {nθ s nℓ : ℕ}
    {H : Matrix (Fin nθ) (Fin s) ℝ} (hH : Function.Surjective H.mulVec) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Set.univ (normBasedShape H p) θc F g w = 0 ↔
      θc ∉ interior (scenarioSet Set.univ F g w) :=
  normScalingFactor_eq_zero_iff_notMem_interior Set.univ hH p θc F g w

/-- General-domain closed-form variant of `normScalingFactor_eq_zero_iff_notMem_interior`. -/
theorem normScalingFactor_closedForm_eq_zero_iff_notMem_interior {𝒲 : Type*} {nθ s nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) {H : Matrix (Fin nθ) (Fin s) ℝ} (hH : Function.Surjective H.mulVec)
    (p q : ℝ≥0∞) [p.HolderConjugate q] (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ)
    (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    min (setScalingFactor θc (normBasedShape H p) Θ) (normScalingFactor H q θc (F w) (g w)) = 0 ↔
      θc ∉ interior (scenarioSet Θ F g w) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  rw [← scalingFactor_normBasedShape_eq Θ H p q θc F g w]
  exact normScalingFactor_eq_zero_iff_notMem_interior Θ hH p θc F g w

/-- Unconstrained (`Θ = Set.univ`) conjugate-exponent form of
`normScalingFactor_eq_zero_iff_notMem_interior` in terms of
`normScalingFactor H q θc (F w) (g w)`. -/
theorem normScalingFactor_closedForm_eq_zero_univ_iff_notMem_interior {𝒲 : Type*} {nθ s nℓ : ℕ}
    {H : Matrix (Fin nθ) (Fin s) ℝ} (hH : Function.Surjective H.mulVec) (p q : ℝ≥0∞)
    [p.HolderConjugate q] (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (w : 𝒲) :
    normScalingFactor H q θc (F w) (g w) = 0 ↔ θc ∉ interior (scenarioSet Set.univ F g w) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  rw [← scalingFactor_normBasedShape_univ_eq H p q θc F g w]
  exact normScalingFactor_eq_zero_univ_iff_notMem_interior hH p θc F g w

/-! ### Candidate Norm-Based Set Design and Soft-Constrained Relaxation -/

/-- **Candidate norm-based set design reformulation**: over an arbitrary parameter domain `Θ`,
$\theta_c \oplus H \mathbb{B}_p^s \subseteq \mathrm{sampledConstraintSet}\,\Theta\, F\, g\, wDesign$
iff $\theta_c \oplus H \mathbb{B}_p^s \subseteq \Theta$ and every design sample $j$ and row $\ell$
satisfies $f_\ell^\top(w^{(j)}) \theta_c + \|H^\top f_\ell(w^{(j)})\|_q \le g_\ell(w^{(j)})$. -/
theorem normCandidate_subset_sampledConstraintSet_iff {𝒲 : Type*} {nθ s nℓ NS : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q]
    (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (wDesign : Fin NS → 𝒲) :
    scalableSAS θc (normBasedShape H p) 1 ⊆ sampledConstraintSet Θ F g wDesign ↔
      scalableSAS θc (normBasedShape H p) 1 ⊆ Θ ∧
        ∀ (j : Fin NS) (ℓ : Fin nℓ), dotProduct (F (wDesign j) ℓ) θc +
          ‖WithLp.toLp q (Hᵀ *ᵥ F (wDesign j) ℓ)‖ ≤ g (wDesign j) ℓ := by
  constructor
  · intro hsub
    refine ⟨fun _ hθ ↦ (mem_sampledConstraintSet_iff.mp (hsub hθ)).1, fun j ℓ ↦ ?_⟩
    have hj : scalableSAS θc (normBasedShape H p) 1 ⊆ scenarioSet Θ F g (wDesign j) :=
      fun _ hθ ↦ mem_scenarioSet_iff.mpr
        ⟨(mem_sampledConstraintSet_iff.mp (hsub hθ)).1,
          (mem_sampledConstraintSet_iff.mp (hsub hθ)).2 j⟩
    simpa using ((scalableSAS_normBasedShape_subset_iff Θ H p q θc F g (wDesign j) 1).mp hj).2 ℓ
  · rintro ⟨hΘ, h⟩ θ hθ
    refine mem_sampledConstraintSet_iff.mpr ⟨hΘ hθ, fun j ℓ ↦ ?_⟩
    have hj : scalableSAS θc (normBasedShape H p) 1 ⊆ scenarioSet Θ F g (wDesign j) :=
      (scalableSAS_normBasedShape_subset_iff Θ H p q θc F g (wDesign j) 1).mpr
        ⟨hΘ, fun ℓ' ↦ by simpa using h j ℓ'⟩
    exact (mem_scenarioSet_iff.mp (hj hθ)).2 ℓ

/-- Unconstrained (`Θ = Set.univ`) candidate norm-based set design reformulation. -/
theorem normCandidate_subset_sampledConstraintSet_univ_iff {𝒲 : Type*} {nθ s nℓ NS : ℕ}
    (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q] (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲) :
    scalableSAS θc (normBasedShape H p) 1 ⊆ sampledConstraintSet Set.univ F g wDesign ↔
      ∀ (j : Fin NS) (ℓ : Fin nℓ), dotProduct (F (wDesign j) ℓ) θc +
        ‖WithLp.toLp q (Hᵀ *ᵥ F (wDesign j) ℓ)‖ ≤ g (wDesign j) ℓ := by
  simpa using normCandidate_subset_sampledConstraintSet_iff Set.univ H p q θc F g wDesign

private lemma dualRadius_combo_le {nθ s : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : Fin nθ → ℝ)
    (H₁ H₂ : Matrix (Fin nθ) (Fin s) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖WithLp.toLp q ((a • H₁ + b • H₂)ᵀ *ᵥ f)‖ ≤
      a * ‖WithLp.toLp q (H₁ᵀ *ᵥ f)‖ + b * ‖WithLp.toLp q (H₂ᵀ *ᵥ f)‖ := by
  have hlin : WithLp.toLp q ((a • H₁ + b • H₂)ᵀ *ᵥ f) =
      a • WithLp.toLp q (H₁ᵀ *ᵥ f) + b • WithLp.toLp q (H₂ᵀ *ᵥ f) := by
    ext k; simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hlin]
  exact (norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

/-- **Convexity of the candidate norm-based design constraints**: for $1 \le q$, the joint set of
decision pairs $(\theta_c, H)$ satisfying the dual-norm design inequalities is convex. -/
theorem convex_normCandidateFeasibleSet {𝒲 : Type*} {nθ s nℓ NS : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲) :
    Convex ℝ {pair : (Fin nθ → ℝ) × Matrix (Fin nθ) (Fin s) ℝ |
      ∀ (j : Fin NS) (ℓ : Fin nℓ), dotProduct (F (wDesign j) ℓ) pair.1 +
        ‖WithLp.toLp q (pair.2ᵀ *ᵥ F (wDesign j) ℓ)‖ ≤ g (wDesign j) ℓ} := by
  intro x hx y hy a b ha hb hab j ℓ; let f := F (wDesign j) ℓ
  have hdot : dotProduct f (a • x.1 + b • y.1) = a * dotProduct f x.1 + b * dotProduct f y.1 := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hnorm := dualRadius_combo_le q f x.2 y.2 ha hb
  have hlin := add_le_add (mul_le_mul_of_nonneg_left (hx j ℓ) ha)
    (mul_le_mul_of_nonneg_left (hy j ℓ) hb)
  have hg_id : (a + b) * g (wDesign j) ℓ = g (wDesign j) ℓ := by rw [hab, one_mul]
  change dotProduct f (a • x.1 + b • y.1) + ‖WithLp.toLp q ((a • x.2 + b • y.2)ᵀ *ᵥ f)‖ ≤
    g (wDesign j) ℓ
  linarith

/-- Soft-constrained feasibility predicate for the relaxed candidate norm-based design problem:
$f_\ell^\top(w^{(j)}) \theta_c + \|H^\top f_\ell(w^{(j)})\|_q - g_\ell(w^{(j)}) \le \tau_j$. -/
def IsRelaxedNormFeasible {𝒲 : Type*} {nθ s nℓ NS : ℕ} (q : ℝ≥0∞)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲)
    (θc : Fin nθ → ℝ) (H : Matrix (Fin nθ) (Fin s) ℝ) (τ : Fin NS → ℝ) : Prop :=
  ∀ (j : Fin NS) (ℓ : Fin nℓ), dotProduct (F (wDesign j) ℓ) θc +
    ‖WithLp.toLp q (Hᵀ *ᵥ F (wDesign j) ℓ)‖ - g (wDesign j) ℓ ≤ τ j
/-- Definitional expansion of `IsRelaxedNormFeasible`. -/
theorem isRelaxedNormFeasible_def {𝒲 : Type*} {nθ s nℓ NS : ℕ} (q : ℝ≥0∞)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲)
    (θc : Fin nθ → ℝ) (H : Matrix (Fin nθ) (Fin s) ℝ) (τ : Fin NS → ℝ) :
    IsRelaxedNormFeasible q F g wDesign θc H τ = ∀ (j : Fin NS) (ℓ : Fin nℓ),
      dotProduct (F (wDesign j) ℓ) θc + ‖WithLp.toLp q (Hᵀ *ᵥ F (wDesign j) ℓ)‖ -
        g (wDesign j) ℓ ≤ τ j := by rfl
/-- Equivalence characterization for `IsRelaxedNormFeasible`. -/
@[simp, grind =] theorem isRelaxedNormFeasible_iff {𝒲 : Type*} {nθ s nℓ NS : ℕ} {q : ℝ≥0∞}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {wDesign : Fin NS → 𝒲}
    {θc : Fin nθ → ℝ} {H : Matrix (Fin nθ) (Fin s) ℝ} {τ : Fin NS → ℝ} :
    IsRelaxedNormFeasible q F g wDesign θc H τ ↔ ∀ (j : Fin NS) (ℓ : Fin nℓ),
      dotProduct (F (wDesign j) ℓ) θc + ‖WithLp.toLp q (Hᵀ *ᵥ F (wDesign j) ℓ)‖ -
        g (wDesign j) ℓ ≤ τ j := by rfl

/-- At zero slack $\tau = 0$, candidate inclusion in `sampledConstraintSet Θ F g wDesign` is
equivalent to ambient containment in `Θ` together with `IsRelaxedNormFeasible q F g wDesign θc H 0`.
-/
theorem isRelaxedNormFeasible_zero_iff {𝒲 : Type*} {nθ s nℓ NS : ℕ} (Θ : Set (Fin nθ → ℝ))
    (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q] (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲) :
    scalableSAS θc (normBasedShape H p) 1 ⊆ sampledConstraintSet Θ F g wDesign ↔
      scalableSAS θc (normBasedShape H p) 1 ⊆ Θ ∧
        IsRelaxedNormFeasible q F g wDesign θc H 0 := by
  rw [normCandidate_subset_sampledConstraintSet_iff Θ H p q, isRelaxedNormFeasible_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ sub_nonpos.symm

/-- When $\theta_c \oplus H \mathbb{B}_p^s \subseteq \Theta$, zero-slack feasibility
`IsRelaxedNormFeasible q F g wDesign θc H 0` is equivalent to exact inclusion in
`sampledConstraintSet Θ F g wDesign`. -/
theorem isRelaxedNormFeasible_zero_iff_of_subset {𝒲 : Type*} {nθ s nℓ NS : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q]
    (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲)
    (hΘ : scalableSAS θc (normBasedShape H p) 1 ⊆ Θ) :
    IsRelaxedNormFeasible q F g wDesign θc H 0 ↔
      scalableSAS θc (normBasedShape H p) 1 ⊆ sampledConstraintSet Θ F g wDesign := by
  rw [isRelaxedNormFeasible_zero_iff Θ H p q]; exact ⟨fun h ↦ ⟨hΘ, h⟩, fun h ↦ h.2⟩

/-- At zero slack $\tau = 0$ over `Θ = Set.univ`, `IsRelaxedNormFeasible` recovers exact
inclusion in `sampledConstraintSet Set.univ F g wDesign`. -/
theorem isRelaxedNormFeasible_zero_univ_iff {𝒲 : Type*} {nθ s nℓ NS : ℕ}
    (H : Matrix (Fin nθ) (Fin s) ℝ) (p q : ℝ≥0∞) [p.HolderConjugate q] (θc : Fin nθ → ℝ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲) :
    IsRelaxedNormFeasible q F g wDesign θc H 0 ↔
      scalableSAS θc (normBasedShape H p) 1 ⊆ sampledConstraintSet Set.univ F g wDesign :=
  isRelaxedNormFeasible_zero_iff_of_subset Set.univ H p q θc F g wDesign (Set.subset_univ _)

/-- Soft-constrained objective $-\mathrm{vol}_p(H) + \xi \sum_{j=1}^{N_S} \max\{\tau_j, 0\}$. -/
def relaxedNormObjective {nθ s NS : ℕ} (volp : Matrix (Fin nθ) (Fin s) ℝ → ℝ) (ξ : ℝ)
    (H : Matrix (Fin nθ) (Fin s) ℝ) (τ : Fin NS → ℝ) : ℝ :=
  -volp H + ξ * ∑ j : Fin NS, max (τ j) 0
/-- Definitional expansion of `relaxedNormObjective`. -/
theorem relaxedNormObjective_def {nθ s NS : ℕ} (volp : Matrix (Fin nθ) (Fin s) ℝ → ℝ) (ξ : ℝ) :
    relaxedNormObjective (NS := NS) volp ξ =
      fun H τ ↦ -volp H + ξ * ∑ j : Fin NS, max (τ j) 0 := by rfl
/-- Pointwise evaluation of `relaxedNormObjective`. -/
@[simp, grind =] theorem relaxedNormObjective_apply {nθ s NS : ℕ}
    (volp : Matrix (Fin nθ) (Fin s) ℝ → ℝ) (ξ : ℝ) (H : Matrix (Fin nθ) (Fin s) ℝ)
    (τ : Fin NS → ℝ) :
    relaxedNormObjective volp ξ H τ = -volp H + ξ * ∑ j : Fin NS, max (τ j) 0 := by
  rw [relaxedNormObjective_def]

/-- **Universal feasibility of the soft-constrained relaxation**: for every $(\theta_c, H)$, there
exists $\tau$ satisfying `IsRelaxedNormFeasible`. -/
theorem exists_relaxedNormFeasible {𝒲 : Type*} {nθ s nℓ NS : ℕ} (q : ℝ≥0∞)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲)
    (θc : Fin nθ → ℝ) (H : Matrix (Fin nθ) (Fin s) ℝ) :
    ∃ τ : Fin NS → ℝ, IsRelaxedNormFeasible q F g wDesign θc H τ := by
  let r (j : Fin NS) (ℓ : Fin nℓ) :=
    dotProduct (F (wDesign j) ℓ) θc + ‖WithLp.toLp q (Hᵀ *ᵥ F (wDesign j) ℓ)‖ - g (wDesign j) ℓ
  exact ⟨fun j ↦ ∑ ℓ : Fin nℓ, max (r j ℓ) 0, fun j ℓ ↦ (le_max_left (r j ℓ) 0).trans
    (Finset.single_le_sum (fun k _ ↦ le_max_right (r j k) 0) (Finset.mem_univ ℓ))⟩

/-- **Convexity of the relaxed feasible set**: for $1 \le q$, the set of feasible decision triples
$(\theta_c, H, \tau)$ satisfying `IsRelaxedNormFeasible` is convex. -/
theorem convex_relaxedNormFeasibleSet {𝒲 : Type*} {nθ s nℓ NS : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (wDesign : Fin NS → 𝒲) :
    Convex ℝ {triple : (Fin nθ → ℝ) × Matrix (Fin nθ) (Fin s) ℝ × (Fin NS → ℝ) |
      IsRelaxedNormFeasible q F g wDesign triple.1 triple.2.1 triple.2.2} := by
  intro x hx y hy a b ha hb hab j ℓ; let f := F (wDesign j) ℓ
  have hdot : dotProduct f (a • x.1 + b • y.1) = a * dotProduct f x.1 + b * dotProduct f y.1 := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hnorm := dualRadius_combo_le q f x.2.1 y.2.1 ha hb
  have hlin := add_le_add (mul_le_mul_of_nonneg_left (hx j ℓ) ha)
    (mul_le_mul_of_nonneg_left (hy j ℓ) hb)
  have hg_id : (a + b) * g (wDesign j) ℓ = g (wDesign j) ℓ := by rw [hab, one_mul]
  change dotProduct f (a • x.1 + b • y.1) + ‖WithLp.toLp q ((a • x.2.1 + b • y.2.1)ᵀ *ᵥ f)‖ -
      g (wDesign j) ℓ ≤ a * x.2.2 j + b * y.2.2 j
  linarith

/-- **Convexity of the hinge violation penalty**: for $\xi \ge 0$,
$\tau \mapsto \xi \sum_{j=1}^{N_S} \max\{\tau_j, 0\}$ is convex on $\mathbb{R}^{N_S}$. -/
theorem convexOn_relaxedHingePenalty {NS : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ConvexOn ℝ Set.univ (fun τ : Fin NS → ℝ ↦ ξ * ∑ j : Fin NS, max (τ j) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩; simp only [smul_eq_mul]
  have hrhs : a * (ξ * ∑ j : Fin NS, max (x j) 0) + b * (ξ * ∑ j : Fin NS, max (y j) 0) =
      ξ * ∑ j : Fin NS, (a * max (x j) 0 + b * max (y j) 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hξ
  change max (a * x j + b * y j) 0 ≤ a * max (x j) 0 + b * max (y j) 0
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

/-- Joint convexity of `relaxedNormObjective` on $S \times \mathbb{R}^{N_S}$ when $\xi \ge 0$ and
$H \mapsto -\mathrm{vol}_p(H)$ is convex on $S$. -/
theorem convexOn_relaxedNormObjective {nθ s NS : ℕ} {S : Set (Matrix (Fin nθ) (Fin s) ℝ)}
    {volp : Matrix (Fin nθ) (Fin s) ℝ → ℝ} (hvol : ConvexOn ℝ S (fun H ↦ -volp H))
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ConvexOn ℝ (S ×ˢ (Set.univ : Set (Fin NS → ℝ)))
      (fun p : Matrix (Fin nθ) (Fin s) ℝ × (Fin NS → ℝ) ↦ relaxedNormObjective volp ξ p.1 p.2) := by
  refine ⟨hvol.1.prod convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hvol.2 hx.1 hy.1 ha hb hab
  have h2 := (convexOn_relaxedHingePenalty (NS := NS) hξ).2 (mem_univ x.2) (mem_univ y.2) ha hb hab
  simp only [smul_eq_mul] at h1 h2
  change -volp (a • x.1 + b • y.1) + ξ * ∑ j : Fin NS, max ((a • x.2 + b • y.2) j) 0 ≤
    a * (-volp x.1 + ξ * ∑ j : Fin NS, max (x.2 j) 0) +
      b * (-volp y.1 + ξ * ∑ j : Fin NS, max (y.2 j) 0)
  linarith

/-! ### Gaussian Radial Basis Function Network Set Membership and Tight Interval Bounds -/

/-- Gaussian radial basis regressor $\varphi(x)_m = \exp(-\|x - x_m\|_2^2 / c)$ (the paper fixes
variance parameter $c > 0$, e.g. $c = 0.15$ in Section 7; positivity and measurability hold
algebraically for every `c : ℝ`, with `c = 0` reducing to constant `1` under Lean division by
zero). -/
noncomputable def gaussianRBFRegressor {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ)) (c : ℝ)
    (x : Fin nx → ℝ) : Fin M → ℝ := fun m ↦ Real.exp (-‖WithLp.toLp 2 (x - nodes m)‖ ^ 2 / c)
/-- Definitional expansion of `gaussianRBFRegressor`. -/
theorem gaussianRBFRegressor_def {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ)) (c : ℝ)
    (x : Fin nx → ℝ) : gaussianRBFRegressor nodes c x =
      fun m ↦ Real.exp (-‖WithLp.toLp 2 (x - nodes m)‖ ^ 2 / c) := by rfl
/-- Coordinate evaluation of `gaussianRBFRegressor`. -/
@[simp, grind =] theorem gaussianRBFRegressor_apply {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ))
    (c : ℝ) (x : Fin nx → ℝ) (m : Fin M) :
    gaussianRBFRegressor nodes c x m = Real.exp (-‖WithLp.toLp 2 (x - nodes m)‖ ^ 2 / c) := by rfl
/-- Every coordinate of `gaussianRBFRegressor` is strictly positive. -/
theorem gaussianRBFRegressor_pos {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ)) (c : ℝ)
    (x : Fin nx → ℝ) (m : Fin M) : 0 < gaussianRBFRegressor nodes c x m := Real.exp_pos _

private lemma norm_toLp_two_sq_eq_sum {nx : ℕ} (v : Fin nx → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin nx, (v i) ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Continuity of `gaussianRBFRegressor nodes c`. -/
theorem continuous_gaussianRBFRegressor {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ)) (c : ℝ) :
    Continuous (gaussianRBFRegressor nodes c) := by
  refine continuous_pi fun m ↦ ?_
  have heq : (fun x : Fin nx → ℝ ↦ gaussianRBFRegressor nodes c x m) =
      fun x ↦ Real.exp (-(∑ i : Fin nx, (x i - nodes m i) ^ 2) / c) := by
    ext x; rw [gaussianRBFRegressor_apply, norm_toLp_two_sq_eq_sum]; rfl
  rw [heq]; fun_prop

/-- Borel measurability of `gaussianRBFRegressor nodes c`. -/
@[fun_prop] theorem measurable_gaussianRBFRegressor {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ))
    (c : ℝ) : Measurable (gaussianRBFRegressor nodes c) :=
  (continuous_gaussianRBFRegressor nodes c).measurable

/-- Gaussian radial basis function network output $\theta^\top \varphi(x)$. -/
noncomputable def gaussianRBFN {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ)) (c : ℝ)
    (x : Fin nx → ℝ) (θ : Fin M → ℝ) : ℝ := dotProduct θ (gaussianRBFRegressor nodes c x)
/-- Definitional expansion of `gaussianRBFN`. -/
theorem gaussianRBFN_def {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ)) (c : ℝ) :
    gaussianRBFN nodes c = fun x θ ↦ dotProduct θ (gaussianRBFRegressor nodes c x) := by rfl
/-- Pointwise evaluation of `gaussianRBFN`. -/
@[simp, grind =] theorem gaussianRBFN_apply {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ)) (c : ℝ)
    (x : Fin nx → ℝ) (θ : Fin M → ℝ) :
    gaussianRBFN nodes c x θ = dotProduct θ (gaussianRBFRegressor nodes c x) := by rfl

/-- Coordinatewise monotonicity of `gaussianRBFN` in $\theta$. -/
theorem gaussianRBFN_mono_theta {nx M : ℕ} (nodes : Fin M → (Fin nx → ℝ)) (c : ℝ)
    (x : Fin nx → ℝ) {θ₁ θ₂ : Fin M → ℝ} (hθ : θ₁ ≤ θ₂) :
    gaussianRBFN nodes c x θ₁ ≤ gaussianRBFN nodes c x θ₂ := by
  rw [gaussianRBFN_apply, gaussianRBFN_apply]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_right (hθ m) (gaussianRBFRegressor_pos nodes c x m).le

/-- Lower extreme vector $\theta_m^- = \theta_{c, m} - \gamma |d_m|$ of a diagonal $\ell_\infty$
norm-based set. -/
def diagBoxLower {M : ℕ} (θc d : Fin M → ℝ) (γ : ℝ≥0) : Fin M → ℝ :=
  fun m ↦ θc m - (γ : ℝ) * |d m|
/-- Definitional expansion of `diagBoxLower`. -/
theorem diagBoxLower_def {M : ℕ} (θc d : Fin M → ℝ) (γ : ℝ≥0) :
    diagBoxLower θc d γ = fun m ↦ θc m - (γ : ℝ) * |d m| := by rfl
/-- Coordinate evaluation of `diagBoxLower`. -/
@[simp, grind =] theorem diagBoxLower_apply {M : ℕ} (θc d : Fin M → ℝ) (γ : ℝ≥0) (m : Fin M) :
    diagBoxLower θc d γ m = θc m - (γ : ℝ) * |d m| := by rfl

/-- Upper extreme vector $\theta_m^+ = \theta_{c, m} + \gamma |d_m|$ of a diagonal $\ell_\infty$
norm-based set. -/
def diagBoxUpper {M : ℕ} (θc d : Fin M → ℝ) (γ : ℝ≥0) : Fin M → ℝ :=
  fun m ↦ θc m + (γ : ℝ) * |d m|
/-- Definitional expansion of `diagBoxUpper`. -/
theorem diagBoxUpper_def {M : ℕ} (θc d : Fin M → ℝ) (γ : ℝ≥0) :
    diagBoxUpper θc d γ = fun m ↦ θc m + (γ : ℝ) * |d m| := by rfl
/-- Coordinate evaluation of `diagBoxUpper`. -/
@[simp, grind =] theorem diagBoxUpper_apply {M : ℕ} (θc d : Fin M → ℝ) (γ : ℝ≥0) (m : Fin M) :
    diagBoxUpper θc d γ m = θc m + (γ : ℝ) * |d m| := by rfl

/-- Coordinatewise ordering `diagBoxLower θc d γ ≤ diagBoxUpper θc d γ`. -/
theorem diagBoxLower_le_diagBoxUpper {M : ℕ} (θc d : Fin M → ℝ) (γ : ℝ≥0) :
    diagBoxLower θc d γ ≤ diagBoxUpper θc d γ := fun m ↦ by
  linarith [diagBoxLower_apply θc d γ m, diagBoxUpper_apply θc d γ m,
    mul_nonneg (NNReal.coe_nonneg γ) (abs_nonneg (d m))]

/-- **Diagonal $\ell_\infty$ hyperbox identity**: scaling `normBasedShape (Matrix.diagonal d) ⊤` by
$\gamma$ around $\theta_c$ equals `Set.Icc (diagBoxLower θc d γ) (diagBoxUpper θc d γ)`. -/
theorem scalableSAS_diagonal_normBasedShape_top_eq_Icc {M : ℕ} (θc d : Fin M → ℝ) (γ : ℝ≥0) :
    scalableSAS θc (normBasedShape (Matrix.diagonal d) ⊤) γ =
      Set.Icc (diagBoxLower θc d γ) (diagBoxUpper θc d γ) := by
  ext θ; rw [mem_scalableSAS_iff, Set.mem_Icc]
  constructor
  · rintro ⟨v, hv, rfl⟩; rcases mem_normBasedShape_iff.mp hv with ⟨z, hz, rfl⟩
    have habs (m : Fin M) : |(γ : ℝ) * (d m * z m)| ≤ (γ : ℝ) * |d m| := by
      have hzm : |z m| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (WithLp.toLp ⊤ z) m).trans hz
      rw [abs_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg γ)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hzm (abs_nonneg _)).trans_eq (mul_one _))
        (NNReal.coe_nonneg γ)
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;>
      simp only [diagBoxLower_apply, diagBoxUpper_apply, Pi.add_apply, Pi.smul_apply,
        Matrix.mulVec_diagonal, smul_eq_mul]
    · linarith [(abs_le.mp (habs m)).1]
    · linarith [(abs_le.mp (habs m)).2]
  · rintro ⟨hlo, hhi⟩
    let z (m : Fin M) : ℝ := if (γ : ℝ) * d m = 0 then 0 else (θ m - θc m) / ((γ : ℝ) * d m)
    have hz_ball : ‖WithLp.toLp ⊤ z‖ ≤ 1 := by
      rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]; intro m
      rw [Real.norm_eq_abs]; dsimp only [z]; split_ifs with h0
      · simp
      · have hdiff : |θ m - θc m| ≤ |(γ : ℝ) * d m| := by
          rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg γ)]
          exact abs_le.mpr ⟨by linarith [hlo m, diagBoxLower_apply θc d γ m],
            by linarith [hhi m, diagBoxUpper_apply θc d γ m]⟩
        rw [abs_div]; exact (div_le_one (abs_pos.mpr h0)).mpr hdiff
    refine ⟨Matrix.diagonal d *ᵥ z, mem_normBasedShape_iff.mpr ⟨z, hz_ball, rfl⟩, ?_⟩
    ext m; simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, z]
    split_ifs with h0
    · have habs0 : (γ : ℝ) * |d m| = 0 := by
        rw [← abs_of_nonneg (NNReal.coe_nonneg γ), ← abs_mul, h0, abs_zero]
      have hlo_m := hlo m; have hhi_m := hhi m
      rw [diagBoxLower_apply, habs0, sub_zero] at hlo_m
      rw [diagBoxUpper_apply, habs0, add_zero] at hhi_m; linarith
    · linarith [show (γ : ℝ) * (d m * ((θ m - θc m) / ((γ : ℝ) * d m))) = θ m - θc m by
        rw [← mul_assoc]; exact mul_div_cancel₀ (θ m - θc m) h0]

/-- **One-sided probabilistic prediction bounds for feasible parameters**: every parameter vector
$\theta$ in `probabilisticFPS P Set.univ φ ρ ε` satisfies both
$\mathbb{P}\{y \le \theta^\top \varphi(x) + \rho\} \ge 1 - \varepsilon$ and
$\mathbb{P}\{y \ge \theta^\top \varphi(x) - \rho\} \ge 1 - \varepsilon$. -/
theorem rbfn_member_interval_bounds {nx M : ℕ} (P : Measure ((Fin nx → ℝ) × ℝ))
    [IsProbabilityMeasure P] (φ : (Fin nx → ℝ) → Fin M → ℝ) {ρ ε : ℝ} {θ : Fin M → ℝ}
    (hθ : θ ∈ probabilisticFPS P Set.univ φ ρ ε) :
    1 - ε ≤ P.real {w : (Fin nx → ℝ) × ℝ | w.2 ≤ dotProduct θ (φ w.1) + ρ} ∧
      1 - ε ≤ P.real {w : (Fin nx → ℝ) × ℝ | dotProduct θ (φ w.1) - ρ ≤ w.2} := by
  have hprob := (mem_probabilisticFPS_iff.mp hθ).2
  refine ⟨hprob.trans (measureReal_mono fun w hw ↦ ?_),
    hprob.trans (measureReal_mono fun w hw ↦ ?_)⟩ <;> rw [mem_ofPred_eq] at hw ⊢
  · linarith [(abs_le.mp hw).2]
  · linarith [(abs_le.mp hw).1]

/-- **Extreme tight probabilistic interval prediction bounds for Gaussian RBFNs**: whenever
`Set.Icc θMinus θPlus ⊆ probabilisticFPS P Set.univ (gaussianRBFRegressor nodes c) ρ ε` with
`θMinus ≤ θPlus`, both extreme vectors belong to the interval, `θMinus` gives the pointwise
tightest $(1 - \varepsilon)$-valid upper bound on $y$, and `θPlus` gives the pointwise tightest
$(1 - \varepsilon)$-valid lower bound on $y$. -/
theorem rbfn_extreme_tight_interval_bounds {nx M : ℕ} (P : Measure ((Fin nx → ℝ) × ℝ))
    [IsProbabilityMeasure P] (nodes : Fin M → (Fin nx → ℝ)) (c ρ ε : ℝ)
    {θMinus θPlus : Fin M → ℝ} (hord : θMinus ≤ θPlus)
    (hsub : Set.Icc θMinus θPlus ⊆
      probabilisticFPS P Set.univ (gaussianRBFRegressor nodes c) ρ ε) :
    (θMinus ∈ Set.Icc θMinus θPlus ∧ θPlus ∈ Set.Icc θMinus θPlus) ∧
      1 - ε ≤ P.real {w : (Fin nx → ℝ) × ℝ | w.2 ≤ gaussianRBFN nodes c w.1 θMinus + ρ} ∧
      1 - ε ≤ P.real {w : (Fin nx → ℝ) × ℝ | gaussianRBFN nodes c w.1 θPlus - ρ ≤ w.2} ∧
      ∀ (x : Fin nx → ℝ) (θ : Fin M → ℝ), θ ∈ Set.Icc θMinus θPlus →
        gaussianRBFN nodes c x θMinus + ρ ≤ gaussianRBFN nodes c x θ + ρ ∧
          gaussianRBFN nodes c x θ - ρ ≤ gaussianRBFN nodes c x θPlus - ρ := by
  have hm : θMinus ∈ Set.Icc θMinus θPlus := ⟨le_rfl, hord⟩
  have hp : θPlus ∈ Set.Icc θMinus θPlus := ⟨hord, le_rfl⟩
  refine ⟨⟨hm, hp⟩, (rbfn_member_interval_bounds P _ (hsub hm)).1,
    (rbfn_member_interval_bounds P _ (hsub hp)).2, fun x θ hθ ↦ ?_⟩
  rcases Set.mem_Icc.mp hθ with ⟨h1, h2⟩
  exact ⟨by linarith [gaussianRBFN_mono_theta nodes c x h1],
    by linarith [gaussianRBFN_mono_theta nodes c x h2]⟩

/-- **End-to-end probabilistic scaling guarantee for Gaussian RBFN set-membership estimation**:
scaling a diagonal $\ell_\infty$ norm-based set around $\theta_c \in \mathrm{FPS}_\varepsilon$ via
`algorithmSampleBound` and closed-form $\ell_1$-dual scaling factors yields with probability at
least $1 - \delta$ an order-interval inner approximation together with valid extreme prediction
bounds at `diagBoxLower θc d γ` and `diagBoxUpper θc d γ`. -/
theorem rbfn_diagonal_probabilistic_scaling_guarantee {nx M : ℕ}
    (P : Measure ((Fin nx → ℝ) × ℝ)) [IsProbabilityMeasure P] (nodes : Fin M → (Fin nx → ℝ))
    (c ρ : ℝ) (θc d : Fin M → ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hθc : θc ∈ probabilisticFPS P Set.univ (gaussianRBFRegressor nodes c) ρ ε)
    {Nγ : ℕ} (hN : algorithmSampleBound ε δ ≤ Nγ) :
    let r' : Fin Nγ := ⟨algorithmDiscardCount ε Nγ,
      ChanceConstrained.lt_of_binomialCdf_le hε0.le hε1.le hδ1
        (binomialCdf_le_of_algorithm_rule hε0 hε1 hδ0 hδ1 hN)⟩
    let φ := gaussianRBFRegressor nodes c
    let H := Matrix.diagonal d
    let γClosed (w : (Fin nx → ℝ) × ℝ) := normScalingFactor H 1 θc (fpsMatrix φ w) (fpsRHS ρ w)
    1 - δ ≤ (Measure.pi fun _ : Fin Nγ ↦ P).real {ω : Fin Nγ → (Fin nx → ℝ) × ℝ |
      extScalableSAS θc (normBasedShape H ⊤)
        (TauCeti.orderStatistic r' (fun i ↦ γClosed (ω i))) ⊆ probabilisticFPS P Set.univ φ ρ ε ∧
      ∀ γ : ℝ≥0, (γ : ℝ≥0∞) ≤ TauCeti.orderStatistic r' (fun i ↦ γClosed (ω i)) →
        Set.Icc (diagBoxLower θc d γ) (diagBoxUpper θc d γ) ⊆
          probabilisticFPS P Set.univ φ ρ ε ∧
        1 - ε ≤ P.real {w | w.2 ≤ gaussianRBFN nodes c w.1 (diagBoxLower θc d γ) + ρ} ∧
        1 - ε ≤ P.real {w | gaussianRBFN nodes c w.1 (diagBoxUpper θc d γ) - ρ ≤ w.2}} := by
  intro r' φ H γClosed
  have hφ_meas : Measurable φ := measurable_gaussianRBFRegressor nodes c
  have hfps_eq := probabilisticFPS_eq_chanceConstrainedSet P Set.univ hφ_meas ρ ε
  have hF (ℓ : Fin 2) (j : Fin M) : Measurable fun w : (Fin nx → ℝ) × ℝ ↦ fpsMatrix φ w ℓ j := by
    fin_cases ℓ
    · change Measurable fun w : (Fin nx → ℝ) × ℝ ↦ fpsMatrix φ w 0 j
      simp only [fpsMatrix_zero]; fun_prop
    · change Measurable fun w : (Fin nx → ℝ) × ℝ ↦ fpsMatrix φ w 1 j
      simp only [fpsMatrix_one, Pi.neg_apply]; fun_prop
  have hg (ℓ : Fin 2) : Measurable fun w : (Fin nx → ℝ) × ℝ ↦ fpsRHS ρ w ℓ := by
    fin_cases ℓ
    · change Measurable fun w : (Fin nx → ℝ) × ℝ ↦ fpsRHS ρ w 0
      simp only [fpsRHS_zero]; fun_prop
    · change Measurable fun w : (Fin nx → ℝ) × ℝ ↦ fpsRHS ρ w 1
      simp only [fpsRHS_one]; fun_prop
  refine (probabilistic_scaling_algorithm_univ P (normBasedShape H ⊤) θc (fpsMatrix φ) hF
    (fpsRHS ρ) hg hε0 hε1 hδ0 hδ1 (hfps_eq ▸ hθc) hN).trans (measureReal_mono fun ω hω ↦ ?_)
  have hγ_eq : (fun i : Fin Nγ ↦ scalingFactor Set.univ (normBasedShape H ⊤) θc (fpsMatrix φ)
      (fpsRHS ρ) (ω i)) = fun i ↦ γClosed (ω i) :=
    funext fun i ↦ scalingFactor_zonotopeShape_univ_eq H θc (fpsMatrix φ) (fpsRHS ρ) (ω i)
  have hsub_ext : extScalableSAS θc (normBasedShape H ⊤)
      (TauCeti.orderStatistic r' (fun i ↦ γClosed (ω i))) ⊆ probabilisticFPS P Set.univ φ ρ ε := by
    rw [hfps_eq, ← hγ_eq]; exact hω
  refine ⟨hsub_ext, fun γ hγ_le ↦ ?_⟩
  have hbox_sub : Set.Icc (diagBoxLower θc d γ) (diagBoxUpper θc d γ) ⊆
      probabilisticFPS P Set.univ φ ρ ε := by
    rw [← scalableSAS_diagonal_normBasedShape_top_eq_Icc θc d γ, ← extScalableSAS_coe]
    exact (extScalableSAS_mono_of_starShaped (starShaped_normBasedShape H ⊤) hγ_le).trans hsub_ext
  have hext := rbfn_extreme_tight_interval_bounds P nodes c ρ ε
    (diagBoxLower_le_diagBoxUpper θc d γ) hbox_sub
  exact ⟨hbox_sub, hext.2.1, hext.2.2.1⟩

/-! ### Joint Non-Vacuity Witness on $\mathbb{R}^2$ -/

/-- Joint non-vacuity witness on $\mathbb{R}^2$ for Euclidean norm-based probabilistic scaling and
`scalingFactor_normBasedShape_univ_eq` under the two-point law
$\mathbb{P} = \frac{1}{2}\delta_{e_0} + \frac{1}{2}\delta_{2 e_0}$. -/
theorem normBasedShape_probabilistic_scaling_witness :
    let e₀ : Fin 2 → ℝ := ![1, 0]; let e₁ : Fin 2 → ℝ := ![2, 0]
    let P : Measure (Fin 2 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₁
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1; let 𝕊 : Set (Fin 2 → ℝ) := normBasedShape H 2
    let θc : Fin 2 → ℝ := 0
    let F : (Fin 2 → ℝ) → Fin 1 → Fin 2 → ℝ := fun w _ ↦ w
    let g : (Fin 2 → ℝ) → Fin 1 → ℝ := fun _ _ ↦ 1
    let ε : ℝ := 1 / 2; let δ : ℝ := 1 / 2; let r' : Fin 1 := ⟨0, by decide⟩
    let γ : (Fin 2 → ℝ) → ℝ≥0∞ := fun w ↦ scalingFactor Set.univ 𝕊 θc F g w
    IsProbabilityMeasure P ∧ Function.Surjective H.mulVec ∧
      θc ∈ interior (scenarioSet Set.univ F g e₀) ∧
      θc ∈ chanceConstrainedSet P Set.univ F g ε ∧
      ChanceConstrained.binomialCdf 0 1 ε ≤ δ ∧ γ e₀ = 1 ∧ γ e₁ = (1 / 2 : ℝ≥0) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin 1 ↦ P).real {ω : Fin 1 → Fin 2 → ℝ |
        extScalableSAS θc 𝕊 (TauCeti.orderStatistic r' (fun i ↦ γ (ω i))) ⊆
          chanceConstrainedSet P Set.univ F g ε} := by
  intro e₀ e₁ P H 𝕊 θc F g ε δ r' γ
  have hP : IsProbabilityMeasure P := by
    rw [isProbabilityMeasure_iff]; simp [P, ENNReal.inv_two_add_inv_two]
  have hH_surj : Function.Surjective H.mulVec := fun v ↦ ⟨v, Matrix.one_mulVec v⟩
  have hθc_ccs : θc ∈ chanceConstrainedSet P Set.univ F g ε := by
    rw [mem_chanceConstrainedSet_iff_exists_lt]; refine ⟨mem_univ _, ?_⟩
    rw [show {u : Fin 2 → ℝ | ∃ ℓ : Fin 1, g u ℓ < dotProduct (F u ℓ) θc} = ∅ by
      ext u; simp [F, g, θc], measureReal_empty]; norm_num [ε]
  have hBin : ChanceConstrained.binomialCdf 0 1 ε ≤ δ := by
    rw [ChanceConstrained.binomialCdf_zero_left]; norm_num [ε, δ]
  have hnorm_e₀ : ‖WithLp.toLp 2 e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀, Fin.sum_univ_two]
  have hnorm_e₁ : ‖WithLp.toLp 2 e₁‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [e₁, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs]
    rw [show (|2| ^ 2 + |(0 : ℝ)| ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ_e₀ : γ e₀ = 1 := by
    dsimp [γ, 𝕊, H]; rw [scalingFactor_ellipsoidShape_univ_eq]
    simp only [normScalingFactor_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.inf_singleton, normConstraintSlack_apply, normConstraintDualRadius_apply, θc,
      dotProduct_zero, sub_zero, F, Matrix.transpose_one, Matrix.one_mulVec, g, hnorm_e₀]
    rw [normConstraintFactor_of_nonneg_pos zero_le_one zero_lt_one]; simp
  have hθc_int : θc ∈ interior (scenarioSet Set.univ F g e₀) := by
    by_contra hnot
    have h0 := (normScalingFactor_eq_zero_univ_iff_notMem_interior hH_surj 2 θc F g e₀).mpr hnot
    change γ e₀ = 0 at h0; rw [hγ_e₀] at h0; exact one_ne_zero h0
  have hγ_e₁ : γ e₁ = (1 / 2 : ℝ≥0) := by
    dsimp [γ, 𝕊, H]; rw [scalingFactor_ellipsoidShape_univ_eq]
    simp only [normScalingFactor_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.inf_singleton, normConstraintSlack_apply, normConstraintDualRadius_apply, θc,
      dotProduct_zero, sub_zero, F, Matrix.transpose_one, Matrix.one_mulVec, g, hnorm_e₁]
    rw [normConstraintFactor_of_nonneg_pos zero_le_one zero_lt_two,
      show ((1 : ℝ) / 2) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  exact ⟨hP, hH_surj, hθc_int, hθc_ccs, hBin, hγ_e₀, hγ_e₁, probabilistic_scaling_univ P 𝕊 θc F
    (fun _ j ↦ measurable_pi_apply j) g (fun _ ↦ measurable_const) (by norm_num) (by norm_num)
    (by norm_num) hθc_ccs hBin⟩

end Papers.arxiv_2101_06052
