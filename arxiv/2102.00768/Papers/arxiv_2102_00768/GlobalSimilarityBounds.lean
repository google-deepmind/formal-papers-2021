module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_00768.DampedFunctional

/-!
# Global Similarity Energy Bounds and Structural Inequalities

Defines the polynomial-growth similarity energy package `HasGlobalSimilarityBounds` (Section 2.2
& Section 3.3, `\label{19dec3}`) and derives it at any polynomial rate $\gamma \ge 0$ (including
$\gamma = 0$) together with the structural gradient–nonlinearity–time-derivative inequalities from
unit-slab dissipation and a bounded perturbed energy combination
(`exists_globalSimilarityBounds_of_dissipation`).

## Main declarations

- `HasGlobalSimilarityBounds`, `hasGlobalSimilarityBounds_def`, `hasGlobalSimilarityBounds_iff`:
  global weighted similarity energy and unit-slab dissipation bounds at rate $s^\gamma$.
- `exists_globalSimilarityBounds_of_dissipation`: deduction of `HasGlobalSimilarityBounds` and
  pointwise structural bounds from unit-slab dissipation.

## Source correspondence

Formalizes the structural energy-gradient-nonlinearity bounds underlying Corollary 3
(`\label{19dec3}`, `\eqref{18jan1bis}`, `\eqref{18jan1}`, `\eqref{30ct1}`) and Corollary 4
(`\label{4dec1}`) in `main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

private lemma log_two_add_sq_pos''' (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith only [sq_nonneg u])

private lemma rpow_neg_ge_of_Icc_one' {s τ r : ℝ} (hs1 : 1 ≤ s) (hτ : τ ∈ Icc s (s + 1)) :
    (2 : ℝ) ^ (-|r|) * s ^ (-r) ≤ τ ^ (-r) := by
  have hs0 : 0 < s := by linarith only [hs1]
  have hτ_le : τ ≤ 2 * s := by linarith only [hs1, hτ.2]
  rcases le_or_gt 0 r with hr | hr
  · have h1 : (2 * s) ^ (-r) ≤ τ ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hs0, hτ.1]) hτ_le (by linarith only [hr])
    rw [Real.mul_rpow zero_le_two hs0.le] at h1
    rw [abs_of_nonneg hr]
    exact h1
  · have h1 : s ^ (-r) ≤ τ ^ (-r) := Real.rpow_le_rpow hs0.le hτ.1 (by linarith only [hr])
    have h2 : (2 : ℝ) ^ (-|r|) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (abs_nonneg r))
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hs0.le (-r)) h2).trans h1

/-- Global weighted similarity energy and unit-slab dissipation bounds with polynomial rate
$s^\gamma$ ($\gamma \ge 0$), uniform across all blow-up centers $x_0 \in \mathbb{R}^N$. -/
def HasGlobalSimilarityBounds (N : ℕ) (p a T γ S₀ K : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  1 ≤ S₀ ∧ 0 < K ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
    max (1 - Real.log T) S₀ ≤ s →
    let w := similarityTransform p a T x₀ u
    |naturalEnergy p a s (w s)| ≤ K * s ^ γ ∧
    ∫ y, (w s y) ^ 2 * gaussianWeight y ≤ K * s ^ γ ∧
    ∫ τ in Icc s (s + 1), ∫ y,
        (‖∇ (w τ) y‖ ^ 2 + (deriv (fun r ↦ w r y) τ) ^ 2 + (w τ y) ^ 2) *
          gaussianWeight y ≤ K * s ^ γ ∧
    s ^ (-a) * ∫ τ in Icc s (s + 1), ∫ y,
        |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
          gaussianWeight y ≤ K * s ^ γ ∧
    ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 ≤ K * s ^ (2 * γ) ∧
    s ^ (-2 * a) * ∫ τ in Icc s (s + 1),
        (∫ y, |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
          gaussianWeight y) ^ 2 ≤ K * s ^ (2 * γ)

/-- Definitional unfolding of `HasGlobalSimilarityBounds`. -/
theorem hasGlobalSimilarityBounds_def (N : ℕ) (p a T γ S₀ K : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    HasGlobalSimilarityBounds N p a T γ S₀ K u ↔
      1 ≤ S₀ ∧ 0 < K ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S₀ ≤ s →
        let w := similarityTransform p a T x₀ u
        |naturalEnergy p a s (w s)| ≤ K * s ^ γ ∧
        ∫ y, (w s y) ^ 2 * gaussianWeight y ≤ K * s ^ γ ∧
        ∫ τ in Icc s (s + 1), ∫ y,
            (‖∇ (w τ) y‖ ^ 2 + (deriv (fun r ↦ w r y) τ) ^ 2 + (w τ y) ^ 2) *
              gaussianWeight y ≤ K * s ^ γ ∧
        s ^ (-a) * ∫ τ in Icc s (s + 1), ∫ y,
            |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
              gaussianWeight y ≤ K * s ^ γ ∧
        ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 ≤ K * s ^ (2 * γ) ∧
        s ^ (-2 * a) * ∫ τ in Icc s (s + 1),
            (∫ y, |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
              gaussianWeight y) ^ 2 ≤ K * s ^ (2 * γ) := by
  rfl

/-- Simplification equivalence for `HasGlobalSimilarityBounds`. -/
@[simp, grind =]
theorem hasGlobalSimilarityBounds_iff (N : ℕ) (p a T γ S₀ K : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    HasGlobalSimilarityBounds N p a T γ S₀ K u ↔
      1 ≤ S₀ ∧ 0 < K ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S₀ ≤ s →
        let w := similarityTransform p a T x₀ u
        |naturalEnergy p a s (w s)| ≤ K * s ^ γ ∧
        ∫ y, (w s y) ^ 2 * gaussianWeight y ≤ K * s ^ γ ∧
        ∫ τ in Icc s (s + 1), ∫ y,
            (‖∇ (w τ) y‖ ^ 2 + (deriv (fun r ↦ w r y) τ) ^ 2 + (w τ y) ^ 2) *
              gaussianWeight y ≤ K * s ^ γ ∧
        s ^ (-a) * ∫ τ in Icc s (s + 1), ∫ y,
            |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
              gaussianWeight y ≤ K * s ^ γ ∧
        ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 ≤ K * s ^ (2 * γ) ∧
        s ^ (-2 * a) * ∫ τ in Icc s (s + 1),
            (∫ y, |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
              gaussianWeight y) ^ 2 ≤ K * s ^ (2 * γ) :=
  hasGlobalSimilarityBounds_def N p a T γ S₀ K u

private lemma globalBounds_w2_and_energy_pt {N : ℕ} {p a T γ S₀ K₀ C_J : ℝ}
    (hp : 1 < p) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hS₀ : 1 ≤ S₀) (hCJ_nn : 0 ≤ C_J)
    {c_J : ℝ → ℝ} (hcJ : ∀ {s : ℝ}, S₀ ≤ s → |c_J s| ≤ C_J)
    (h_dissip : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
      max (1 - Real.log T) S₀ ≤ s →
      let w := similarityTransform p a T x₀ u
      |naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y)| ≤ K₀ * s ^ γ ∧
      ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤ K₀ * s ^ γ ∧
      ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤ K₀ * s ^ γ ∧
      ∫ τ in Icc s (s + 1), (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤ K₀ * s ^ γ ∧
      s ^ (-a) * ∫ τ in Icc s (s + 1), ∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y ≤ K₀ * s ^ γ)
    (x₀ : EuclideanSpace ℝ (Fin N)) {τ : ℝ} (hτ : max (1 - Real.log T) S₀ ≤ τ) :
    let w := similarityTransform p a T x₀ u
    ∫ y, (w τ y) ^ 2 * gaussianWeight y ≤ (3 * K₀) * τ ^ γ ∧
    |naturalEnergy p a τ (w τ)| ≤ ((1 + 3 * C_J) * K₀) * τ ^ γ := by
  intro w
  have hτS₀ : S₀ ≤ τ := (le_max_right (1 - Real.log T) S₀).trans hτ
  have hτ1 : 1 ≤ τ := hS₀.trans hτS₀
  have hτ0 : 0 < τ := by linarith only [hτ1]
  have hτT : -Real.log T < τ := by linarith only [le_max_left (1 - Real.log T) S₀, hτ]
  obtain ⟨hEτ_c, hdt_τ, _, hw2_τ, _⟩ := h_dissip x₀ hτ
  have hw2τ_pt : ∫ y, (w τ y) ^ 2 * gaussianWeight y ≤ (3 * K₀) * τ ^ γ := by
    let g : ℝ → ℝ := fun r ↦ ∫ y, (w r y) ^ 2 * gaussianWeight y
    let g' : ℝ → ℝ := fun r ↦ 2 * ∫ y, w r y * deriv (fun q ↦ w q y) r * gaussianWeight y
    have hτ_le : τ ≤ τ + 1 := le_add_of_nonneg_right zero_le_one
    obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hτ0 hτT hτ_le
    obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
    have hca := continuousOn_integral_w_sq_gaussianWeight hp x₀ hu hτ0 hτT hτ_le
    have hcb := continuousOn_integral_deriv_w_sq_gaussianWeight hp x₀ hu hτ0 hτT hτ_le
    have hg'_cont : ContinuousOn g' (Icc τ (τ + 1)) := by
      dsimp only [g']
      exact continuous_const.continuousOn.mul
        (continuousOn_integral_w_mul_deriv_gaussianWeight hp x₀ hu hτ0 hτT hτ_le)
    have hσ_le : ∀ σ ∈ Icc τ (τ + 1),
        g τ ≤ g σ + ∫ r in Icc τ (τ + 1),
          ((∫ y, (w r y) ^ 2 * gaussianWeight y) +
            (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y)) := fun σ hσ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ by
          have hr_mem : r ∈ Icc τ (τ + 1) := by
            rw [uIcc_of_le hσ.1] at hr; exact ⟨hr.1, hr.2.trans hσ.2⟩
          exact hasDerivAt_integral_sq_mul_gaussianWeight hp x₀ hu
            (by linarith only [hτ0, hr_mem.1]) (hτT.trans_le hr_mem.1))
        ((hg'_cont.mono
          (by rw [uIcc_of_le hσ.1]; exact Icc_subset_Icc_right hσ.2)).intervalIntegrable)
      have h1 : g τ = g σ - ∫ r in τ..σ, g' r := by dsimp only [g]; linarith only [hftc]
      have h2 : -(∫ r in τ..σ, g' r) ≤ ∫ r in Icc τ (τ + 1),
          ((∫ y, (w r y) ^ 2 * gaussianWeight y) +
            (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y)) := by
        rw [intervalIntegral.integral_of_le hσ.1]
        have hdom : ∀ r ∈ Icc τ (τ + 1), -g' r ≤
            (∫ y, (w r y) ^ 2 * gaussianWeight y) +
              (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y) := fun r hr ↦ by
          have hr0 : 0 < r := by linarith only [hτ0, hr.1]
          have hrT : -Real.log T < r := hτT.trans_le hr.1
          have hi_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hr0 hrT
          have hi_dt2 := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hr0 hrT
          have hi_wdt : Integrable (fun y ↦ w r y * deriv (fun q ↦ w q y) r * gaussianWeight y) :=
            integrable_mul_gaussianWeight_of_bound (C := B ^ 2) (k := 1)
              ((contDiff_three_similarityTransform hp x₀ hu hrT).continuous.mul
                (contDiff_one_deriv_similarityTransform hp x₀ hu hr0 hrT).continuous
                ).aestronglyMeasurable fun y ↦ by
              rw [abs_mul, pow_one]
              exact (mul_le_mul (hB_pt r hr y).1 (hB_pt r hr y).2.2.2.2.2.1
                (abs_nonneg _) hB.le).trans_eq (by ring)
          dsimp only [g']; rw [← integral_add hi_w2 hi_dt2]
          have h_abs_int : Integrable (fun y ↦ 2 * |w r y * deriv (fun q ↦ w q y) r| *
              gaussianWeight y) :=
            (hi_wdt.abs.const_mul 2).congr (ae_of_all _ fun y ↦ by
              dsimp only; rw [abs_mul, abs_of_pos (gaussianWeight_pos y)]; ring)
          have hpt_le : -(2 * ∫ y, w r y * deriv (fun q ↦ w q y) r * gaussianWeight y) ≤
              ∫ y, 2 * |w r y * deriv (fun q ↦ w q y) r| * gaussianWeight y := by
            rw [← integral_const_mul, ← integral_neg]
            refine integral_mono (hi_wdt.const_mul 2).neg h_abs_int fun y ↦ ?_
            have habs : -(2 * (w r y * deriv (fun q ↦ w q y) r * gaussianWeight y)) ≤
                |2 * (w r y * deriv (fun q ↦ w q y) r * gaussianWeight y)| := neg_le_abs _
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (gaussianWeight_pos y)] at habs
            linarith only [habs]
          refine hpt_le.trans (integral_mono h_abs_int (hi_w2.add hi_dt2) fun y ↦ ?_)
          dsimp only
          rw [abs_mul, ← sq_abs (w r y), ← sq_abs (deriv (fun q ↦ w q y) r)]
          nlinarith only [sq_nonneg (|w r y| - |deriv (fun q ↦ w q y) r|), gaussianWeight_pos y]
        have hint_a : IntegrableOn (fun r ↦ -g' r) (Ioc τ (τ + 1)) :=
          (hg'_cont.neg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have hint_b : IntegrableOn (fun r ↦ (∫ y, (w r y) ^ 2 * gaussianWeight y) +
            (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y)) (Ioc τ (τ + 1)) :=
          (hca.add hcb).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hsum_nn : ∀ r ∈ Ioc τ (τ + 1),
            0 ≤ (∫ y, (w r y) ^ 2 * gaussianWeight y) +
              (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y) := fun r _ ↦
          add_nonneg
            (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
            (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
        have hsub_le : ∫ r in Ioc τ σ, (-g' r) ≤ ∫ r in Ioc τ (τ + 1),
            ((∫ y, (w r y) ^ 2 * gaussianWeight y) +
              (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y)) :=
          calc ∫ r in Ioc τ σ, -g' r
              ≤ ∫ r in Ioc τ σ, ((∫ y, (w r y) ^ 2 * gaussianWeight y) +
                  (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y)) :=
                setIntegral_mono_on (hint_a.mono_set (Ioc_subset_Ioc_right hσ.2))
                  (hint_b.mono_set (Ioc_subset_Ioc_right hσ.2)) measurableSet_Ioc
                  fun r hr ↦ hdom r ⟨hr.1.le, hr.2.trans hσ.2⟩
            _ ≤ ∫ r in Ioc τ (τ + 1), ((∫ y, (w r y) ^ 2 * gaussianWeight y) +
                  (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y)) :=
                setIntegral_mono_set hint_b
                  ((ae_restrict_mem measurableSet_Ioc).mono hsum_nn)
                  (Ioc_subset_Ioc_right hσ.2).eventuallySubset
        rwa [MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_neg]
      linarith only [h1, h2]
    have hg_int : IntegrableOn g (Icc τ (τ + 1)) := hca.integrableOn_Icc
    let C_int : ℝ := ∫ r in Icc τ (τ + 1),
      ((∫ y, (w r y) ^ 2 * gaussianWeight y) +
        (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y))
    have h_int_const : ∫ _ in Icc τ (τ + 1), g τ = g τ := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    have hg_cint : IntegrableOn (fun σ ↦ g σ + C_int) (Icc τ (τ + 1)) :=
      hg_int.add (integrableOn_const (by simp))
    have h_int_sum : ∫ σ in Icc τ (τ + 1), (g σ + C_int) =
        (∫ σ in Icc τ (τ + 1), g σ) + C_int := by
      rw [integral_add hg_int (integrableOn_const (by simp)), setIntegral_const, Measure.real,
        Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    have h_mono := setIntegral_mono_on (integrableOn_const (by simp))
      hg_cint measurableSet_Icc hσ_le
    rw [h_int_const, h_int_sum] at h_mono
    have h_cint_split : C_int =
        (∫ r in Icc τ (τ + 1), (∫ y, (w r y) ^ 2 * gaussianWeight y)) +
        (∫ r in Icc τ (τ + 1), (∫ y, (deriv (fun q ↦ w q y) r) ^ 2 * gaussianWeight y)) :=
      integral_add hca.integrableOn_Icc hcb.integrableOn_Icc
    dsimp only [g] at h_mono ⊢
    linarith only [h_mono, h_cint_split, hw2_τ, hdt_τ]
  have hw2τ_nn : 0 ≤ ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hEτ_pt : |naturalEnergy p a τ (w τ)| ≤ ((1 + 3 * C_J) * K₀) * τ ^ γ := by
    have hcJτ := hcJ hτS₀
    have hc_mul : |c_J τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y)| ≤ 3 * C_J * K₀ * τ ^ γ := by
      rw [abs_mul, abs_of_nonneg hw2τ_nn]
      calc |c_J τ| * (∫ y, (w τ y) ^ 2 * gaussianWeight y)
          ≤ C_J * (3 * K₀ * τ ^ γ) := mul_le_mul hcJτ hw2τ_pt hw2τ_nn hCJ_nn
        _ = 3 * C_J * K₀ * τ ^ γ := by ring
    have htri := abs_add_le
      (naturalEnergy p a τ (w τ) + c_J τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y))
      (-(c_J τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y)))
    simp only [add_neg_cancel_right, abs_neg] at htri
    have hK1 : (1 + 3 * C_J) * K₀ * τ ^ γ = K₀ * τ ^ γ + 3 * C_J * K₀ * τ ^ γ := by ring
    linarith only [htri, hEτ_c, hc_mul, hK1]
  exact ⟨hw2τ_pt, hEτ_pt⟩

private lemma globalBounds_E_split_and_pot {N : ℕ} {p a T C₀ Mρ : ℝ}
    (hp : 1 < p) (hC₀ : 0 < C₀)
    (hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ)
    (hpot_eq : ∀ s ≥ 1, ∀ z : ℝ,
      C₀⁻¹ * (s ^ (-a) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) ≤
        Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) + C₀ * Real.exp (-s) ∧
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) ≤
        C₀ * Real.exp (-s) + C₀ * (s ^ (-a) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a))
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) {τ : ℝ} (hτ1 : 1 ≤ τ) (hτ0 : 0 < τ) (hτT : -Real.log T < τ) :
    let w := similarityTransform p a T x₀ u
    let Wτ := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
    naturalEnergy p a τ (w τ) =
      1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
      Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) ∧
    (C₀⁻¹ * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) ≤
      Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) + C₀ * Mρ ∧
      Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) ≤
      C₀ * Mρ + C₀ * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y))) ∧
    Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) =
      1 / (p + 1) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) +
      Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y) := by
  intro w Wτ
  have hint_gw2 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_F := integrable_potential_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_rem := integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  have hE_eq : naturalEnergy p a τ (w τ) =
      1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
      Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) := by
    let t1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ 1 / 2 * (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)
    let t2 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ 1 / (2 * (p - 1)) * ((w τ y) ^ 2 * gaussianWeight y)
    let t3 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y)
    have ht1 : Integrable t1 := hint_gw2.const_mul _
    have ht2 : Integrable t2 := hint_w2.const_mul _
    have ht3 : Integrable t3 := hint_F.const_mul _
    have hpt : ∀ y, (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
        Wτ * potential p a (scalingPhi p a τ * w τ y)) * gaussianWeight y =
        t1 y + t2 y - t3 y := fun y ↦ by dsimp only [t1, t2, t3]; ring
    rw [naturalEnergy_def]
    dsimp only [Wτ] at hpt ⊢
    have h12 : Integrable (fun y ↦ t1 y + t2 y) := ht1.add ht2
    have hsub : ∫ y, (t1 y + t2 y - t3 y) = (∫ y, (t1 y + t2 y)) - ∫ y, t3 y :=
      integral_sub h12 ht3
    have hadd : ∫ y, (t1 y + t2 y) = (∫ y, t1 y) + ∫ y, t2 y := integral_add ht1 ht2
    rw [integral_congr_ae (ae_of_all _ hpt), hsub, hadd]
    dsimp only [t1, t2, t3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hexp_le1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hτ0])
  have hCM : (C₀ * Real.exp (-τ)) * ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ C₀ * Mρ :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 hC₀.le) hMρ_bd
      integral_gaussianWeight_pos.le (by positivity)).trans_eq (by ring)
  have hF_low : C₀⁻¹ * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) ≤
      Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) + C₀ * Mρ := by
    let l1 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ C₀⁻¹ * (τ ^ (-a) * (|w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y))
    let r1 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y)
    let r2 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ (C₀ * Real.exp (-τ)) * gaussianWeight y
    have hl1 : Integrable l1 := (hint_nl.const_mul _).const_mul _
    have hr1 : Integrable r1 := hint_F.const_mul _
    have hr2 : Integrable r2 := integrable_gaussianWeight.const_mul _
    have hr12 : Integrable (fun y ↦ r1 y + r2 y) := hr1.add hr2
    have hlow := integral_mono hl1 hr12 fun y ↦ by
      have hpt := mul_le_mul_of_nonneg_right (hpot_eq τ hτ1 (w τ y)).1 (gaussianWeight_pos y).le
      dsimp only [l1, r1, r2, Wτ]; linarith only [hpt]
    have hadd : ∫ y, (r1 y + r2 y) = (∫ y, r1 y) + ∫ y, r2 y := integral_add hr1 hr2
    rw [hadd] at hlow
    dsimp only [l1, r1, r2] at hlow
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hlow
    linarith only [hlow, hCM]
  have hF_hi : Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) ≤
      C₀ * Mρ + C₀ * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) := by
    let l1 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y)
    let r1 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ (C₀ * Real.exp (-τ)) * gaussianWeight y
    let r2 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ C₀ * (τ ^ (-a) * (|w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y))
    have hl1 : Integrable l1 := hint_F.const_mul _
    have hr1 : Integrable r1 := integrable_gaussianWeight.const_mul _
    have hr2 : Integrable r2 := (hint_nl.const_mul _).const_mul _
    have hr12 : Integrable (fun y ↦ r1 y + r2 y) := hr1.add hr2
    have hhi := integral_mono hl1 hr12 fun y ↦ by
      have hpt := mul_le_mul_of_nonneg_right (hpot_eq τ hτ1 (w τ y)).2 (gaussianWeight_pos y).le
      dsimp only [l1, r1, r2, Wτ]; linarith only [hpt]
    have hadd : ∫ y, (r1 y + r2 y) = (∫ y, r1 y) + ∫ y, r2 y := integral_add hr1 hr2
    rw [hadd] at hhi
    dsimp only [l1, r1, r2] at hhi
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hhi
    linarith only [hhi, hCM]
  have hF_split : Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) =
      1 / (p + 1) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) +
      Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y) := by
    let s1 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ (1 / (p + 1) * τ ^ (-a)) * (|w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)
    let s2 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ Wτ * ((potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y)
    have hs1 : Integrable s1 := hint_nl.const_mul _
    have hs2 : Integrable s2 := hint_rem.const_mul _
    have hpt : ∀ y, Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) =
        s1 y + s2 y := fun y ↦ by
      have hsc := scaling_nonlinearity_identity hp a hτ0 (w τ y)
      dsimp only [s1, s2, Wτ] at hsc ⊢
      calc Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y)
          = 1 / (p + 1) * (Wτ * (scalingPhi p a τ * w τ y *
              nonlinearity p a (scalingPhi p a τ * w τ y))) * gaussianWeight y +
            Wτ * ((potential p a (scalingPhi p a τ * w τ y) -
              scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) /
                (p + 1)) * gaussianWeight y) := by
            field_simp [(by linarith only [hp] : (0 : ℝ) < p + 1).ne']; ring
        _ = _ := by rw [hsc]; ring
    have hadd : ∫ y, (s1 y + s2 y) = (∫ y, s1 y) + ∫ y, s2 y := integral_add hs1 hs2
    rw [← integral_const_mul (μ := volume) Wτ, integral_congr_ae (ae_of_all _ hpt), hadd]
    dsimp only [s1, s2]
    rw [integral_const_mul, integral_const_mul]
    ring
  exact ⟨hE_eq, ⟨hF_low, hF_hi⟩, hF_split⟩

private lemma globalBounds_nl_gw_pair {N : ℕ} {p a T γ C₀ Mρ K₁ K₂ K₈ K₉ C_struct τ : ℝ}
    (hp : 1 < p) (hC₀ : 0 < C₀) (hC₀2 : C₀ / 2 ≤ C_struct)
    (h2C₀ : 2 * C₀ ≤ C_struct) (hτ1 : 1 ≤ τ) (hτ0 : 0 < τ) (hτγ_ge1 : 1 ≤ τ ^ γ)
    (hK₈_def : K₈ = C₀ * (1 / (2 * (p - 1)) * K₂ + K₁ + C₀ * Mρ))
    (hK₉_def : K₉ = 2 * K₁ + 2 * C₀ * Mρ)
    (hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ)
    (hpot_eq : ∀ s ≥ 1, ∀ z : ℝ,
      C₀⁻¹ * (s ^ (-a) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) ≤
        Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) + C₀ * Real.exp (-s) ∧
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) ≤
        C₀ * Real.exp (-s) + C₀ * (s ^ (-a) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a))
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) (hτT : -Real.log T < τ)
    (hw2τ_pt : ∫ y, (similarityTransform p a T x₀ u τ y) ^ 2 * gaussianWeight y ≤ K₂ * τ ^ γ)
    (hEτ_pt : |naturalEnergy p a τ (similarityTransform p a T x₀ u τ)| ≤ K₁ * τ ^ γ) :
    let w := similarityTransform p a T x₀ u
    τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
      C_struct * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + K₈ * τ ^ γ ∧
    ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y ≤
      C_struct * τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) +
        K₉ * τ ^ γ := by
  intro w
  obtain ⟨hE_eq, hF_equiv1, _⟩ :=
    globalBounds_E_split_and_pot hp hC₀ hMρ_bd hpot_eq hu x₀ hτ1 hτ0 hτT
  have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le.trans hMρ_bd
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hE_abs := abs_le.mp hEτ_pt
  have hw2τ_nn : 0 ≤ ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hgw2τ_nn : 0 ≤ ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hK₁_nn : 0 ≤ K₁ * τ ^ γ := (abs_nonneg _).trans hEτ_pt
  have hK₂_nn : 0 ≤ K₂ * τ ^ γ := hw2τ_nn.trans hw2τ_pt
  have hs1 : τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
      C_struct * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + K₈ * τ ^ γ := by
    have h1 : 1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
        1 / (2 * (p - 1)) * (K₂ * τ ^ γ) :=
      mul_le_mul_of_nonneg_left hw2τ_pt (by positivity)
    have hWF_bd : Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1)) *
          (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) + C₀ * Mρ ≤
        1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * (K₂ * τ ^ γ) + K₁ * τ ^ γ + C₀ * Mρ := by
      linarith only [hE_eq, hE_abs.1, h1]
    have hmul_C₀ := mul_le_mul_of_nonneg_left (hF_equiv1.1.trans hWF_bd) hC₀.le
    rw [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at hmul_C₀
    have h_gw : C₀ * (1 / 2 * ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤
        C_struct * ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
      (mul_le_mul_of_nonneg_right hC₀2 hgw2τ_nn).trans_eq' (by ring)
    have h2 : C₀ * (C₀ * Mρ) ≤ C₀ * (C₀ * Mρ) * τ ^ γ :=
      le_mul_of_one_le_right (by positivity) hτγ_ge1
    have hC₀_exp : C₀ * (1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * (K₂ * τ ^ γ) + K₁ * τ ^ γ + C₀ * Mρ) =
        C₀ * (1 / 2 * ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          C₀ * (1 / (2 * (p - 1)) * K₂ + K₁) * τ ^ γ + C₀ * (C₀ * Mρ) := by ring
    have hK8_eq : C₀ * (1 / (2 * (p - 1)) * K₂ + K₁) * τ ^ γ + C₀ * (C₀ * Mρ) * τ ^ γ =
        K₈ * τ ^ γ := by rw [hK₈_def]; ring
    linarith only [hmul_C₀, h_gw, h2, hC₀_exp, hK8_eq]
  have hs2 : ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y ≤
      C_struct * τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) +
        K₉ * τ ^ γ := by
    have hw2_pos : 0 ≤ 1 / (2 * (p - 1)) * ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
      mul_nonneg (by positivity) hw2τ_nn
    have hCM_γ : 2 * C₀ * Mρ ≤ 2 * C₀ * Mρ * τ ^ γ :=
      le_mul_of_one_le_right (by positivity) hτγ_ge1
    have hnl_nn : 0 ≤ τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y :=
      mul_nonneg (Real.rpow_nonneg hτ0.le (-a)) (integral_nonneg fun y ↦ by
        have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
          rw [← mul_pow]; exact (log_two_add_sq_pos''' _).le
        have := gaussianWeight_pos y; positivity)
    have h3 : 2 * C₀ * (τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
        C_struct * τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y := by
      rw [mul_assoc C_struct]
      exact mul_le_mul_of_nonneg_right h2C₀ hnl_nn
    have hK9_eq : (2 * K₁ + 2 * C₀ * Mρ) * τ ^ γ = 2 * (K₁ * τ ^ γ) + 2 * C₀ * Mρ * τ ^ γ := by
      ring
    rw [hK₉_def]
    linarith only [hE_eq, hE_abs.2, hw2_pos, hF_equiv1.2, hCM_γ, h3, hK9_eq]
  exact ⟨hs1, hs2⟩

private lemma globalBounds_gw_dt_bound {N : ℕ}
    {p a T γ s_base S_nl B_init C₀ C_sub Mρ K₁ K₂ K₈ K₁₀ C_struct : ℝ}
    (hp : 1 < p) (hpm : 0 < p - 1) (hp1 : 0 < p + 1)
    (hC₀ : 0 < C₀) (hC_sub : 0 < C_sub) (hC₀2 : C₀ / 2 ≤ C_struct) (h2C₀ : 2 * C₀ ≤ C_struct)
    (hcs_C : 4 / (p - 1) * Real.sqrt K₂ ≤ C_struct)
    (hS_nl : 4 * (p + 1) * C_sub * C_struct / (p - 1) ≤ S_nl)
    (hK8_def : K₈ = C₀ * (1 / (2 * (p - 1)) * K₂ + K₁ + C₀ * Mρ))
    (hK10_1 : B_init ^ 2 * Mρ ≤ K₁₀)
    (hK10_2 : 4 * (p + 1) / (p - 1) ^ 2 *
      ((p - 1) * K₁ + (|a| / (p + 1) + 1 / 2) * K₂ + (p - 1) * (C_sub * Mρ + C_sub * K₈)) ≤ K₁₀)
    (hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ)
    (hpot_eq : ∀ s ≥ 1, ∀ z : ℝ,
      C₀⁻¹ * (s ^ (-a) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) ≤
        Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) + C₀ * Real.exp (-s) ∧
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) ≤
        C₀ * Real.exp (-s) + C₀ * (s ^ (-a) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a))
    (hsub_bd : ∀ s ≥ 1, ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        |potential p a (scalingPhi p a s * z) -
          scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1)| ≤
        C_sub * Real.exp (-s) + C_sub / s ^ (a + 1) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) (hs_base_ge1 : 1 ≤ s_base)
    (hsub_init_pt : ∀ s ∈ Icc s_base (s_base + S_nl),
      ∀ y : EuclideanSpace ℝ (Fin N), ‖∇ (similarityTransform p a T x₀ u s) y‖ ≤ B_init)
    {τ : ℝ} (hsτ : s_base ≤ τ) (hτ1 : 1 ≤ τ) (hτ0 : 0 < τ) (hτT : -Real.log T < τ)
    (hτγ_ge1 : 1 ≤ τ ^ γ)
    (hw2τ_pt : ∫ y, (similarityTransform p a T x₀ u τ y) ^ 2 * gaussianWeight y ≤ K₂ * τ ^ γ)
    (hEτ_pt : |naturalEnergy p a τ (similarityTransform p a T x₀ u τ)| ≤ K₁ * τ ^ γ)
    (hs1 : τ ^ (-a) * (∫ y, |similarityTransform p a T x₀ u τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (similarityTransform p a T x₀ u τ y) ^ 2)) ^ a *
        gaussianWeight y) ≤
      C_struct * (∫ y, ‖∇ (similarityTransform p a T x₀ u τ) y‖ ^ 2 * gaussianWeight y) +
        K₈ * τ ^ γ) :
    let w := similarityTransform p a T x₀ u
    ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y ≤
      C_struct * τ ^ (γ / 2) *
        Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) + K₁₀ * τ ^ γ := by
  intro w
  let _ := hC₀2
  let _ := h2C₀
  let _ := hK8_def
  obtain ⟨hE_eq, _, hF_split⟩ :=
    globalBounds_E_split_and_pot hp hC₀ hMρ_bd hpot_eq hu x₀ hτ1 hτ0 hτT
  have hint_gw2 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_rem := integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  have hw2τ_nn : 0 ≤ ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hgw2τ_nn : 0 ≤ ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hK₂_nn : 0 ≤ K₂ * τ ^ γ := hw2τ_nn.trans hw2τ_pt
  have hK₂_nonneg : 0 ≤ K₂ := nonneg_of_mul_nonneg_left hK₂_nn (by positivity)
  have hτγ_nn : 0 ≤ τ ^ γ := Real.rpow_nonneg hτ0.le γ
  have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le.trans hMρ_bd
  have hK10_nn : 0 ≤ K₁₀ := (mul_nonneg (sq_nonneg B_init) hMρ_nn).trans hK10_1
  have hC_struct_nn : 0 ≤ C_struct := (by positivity : 0 ≤ 4 / (p - 1) * Real.sqrt K₂).trans hcs_C
  by_cases hτ_small : τ ≤ s_base + S_nl
  · have hτ_mem : τ ∈ Icc s_base (s_base + S_nl) := ⟨hsτ, hτ_small⟩
    have hgw_bd : ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y ≤ B_init ^ 2 * Mρ := by
      have hint_le : ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y ≤
          ∫ _ : EuclideanSpace ℝ (Fin N), B_init ^ 2 * gaussianWeight _ :=
        integral_mono hint_gw2 (integrable_gaussianWeight.const_mul _) fun y ↦
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hsub_init_pt τ hτ_mem y) 2)
            (gaussianWeight_pos y).le
      rw [integral_const_mul] at hint_le
      exact hint_le.trans (mul_le_mul_of_nonneg_left hMρ_bd (sq_nonneg _))
    have hK10_γ : K₁₀ ≤ K₁₀ * τ ^ γ := le_mul_of_one_le_right hK10_nn hτγ_ge1
    have hcs_nn : 0 ≤ C_struct * τ ^ (γ / 2) *
        Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by positivity
    linarith only [hgw_bd, hK10_1, hK10_γ, hcs_nn]
  · push Not at hτ_small
    obtain ⟨Bτ, hBτ, hsubτ⟩ := exists_subslab_bounds_similarityTransform hp hu hτ0 hτT le_rfl
    obtain ⟨hBτ_pt, _, _, _, _⟩ := hsubτ x₀
    have hid := integral_mul_deriv_similarityTransform_gaussianWeight_eq hp x₀ hu hτ0 hτT
    have hint_wdt : Integrable (fun y ↦ w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y) :=
      integrable_mul_gaussianWeight_of_bound (C := Bτ ^ 2) (k := 1)
        ((contDiff_three_similarityTransform hp x₀ hu hτT).continuous.mul
          (contDiff_one_deriv_similarityTransform hp x₀ hu hτ0 hτT).continuous
          ).aestronglyMeasurable fun y ↦ by
        rw [abs_mul, pow_one]
        exact (mul_le_mul (hBτ_pt τ ⟨le_rfl, le_rfl⟩ y).1
          (hBτ_pt τ ⟨le_rfl, le_rfl⟩ y).2.2.2.2.2.1 (abs_nonneg _) hBτ.le).trans_eq (by ring)
    have hcs : |∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y| ≤
        Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
      refine (abs_integral_le_integral_abs).trans ?_
      have habs_eq : (fun y ↦ |w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y|) =
          fun y ↦ |w τ y * deriv (fun r ↦ w r y) τ| * gaussianWeight y :=
        funext fun y ↦ by rw [abs_mul, abs_of_pos (gaussianWeight_pos y)]
      rw [habs_eq]
      exact integral_abs_mul_le_sqrt_mul_sqrt (fun y ↦ (gaussianWeight_pos y).le)
        (hint_wdt.abs.congr (ae_of_all _ fun y ↦ by
          dsimp only; rw [abs_mul, abs_of_pos (gaussianWeight_pos y)]))
        hint_w2 (integrable_deriv_w_sq_gaussianWeight hp x₀ hu hτ0 hτT)
    have hsqrt_w2 : Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
        Real.sqrt K₂ * τ ^ (γ / 2) := by
      have h1 : Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤ Real.sqrt (K₂ * τ ^ γ) :=
        Real.sqrt_le_sqrt hw2τ_pt
      rw [Real.sqrt_mul hK₂_nonneg, Real.sqrt_eq_rpow (τ ^ γ), ← Real.rpow_mul hτ0.le] at h1
      simpa only [mul_one_div] using h1
    have hcs2 : ∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y ≤
        Real.sqrt K₂ * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
      have h1 := (le_abs_self _).trans hcs
      have h2 := mul_le_mul_of_nonneg_right hsqrt_w2
        (Real.sqrt_nonneg (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y))
      linarith only [h1, h2]
    let Wτ : ℝ := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
    have hWτ_nn : 0 ≤ Wτ := by dsimp only [Wτ]; positivity
    have hexp_le1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hτ0])
    have hrem_abs : Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          gaussianWeight y) ≤
        C_sub * Mρ * Real.exp (-τ) + C_sub / τ ^ (a + 1) *
          (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) := by
      have h_const_c : (C_sub * Real.exp (-τ)) *
          (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤ C_sub * Mρ * Real.exp (-τ) :=
        (mul_le_mul_of_nonneg_left hMρ_bd (by positivity : 0 ≤ C_sub * Real.exp (-τ))).trans_eq
          (by ring)
      let r1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (C_sub * Real.exp (-τ)) * gaussianWeight y
      let r2 : EuclideanSpace ℝ (Fin N) → ℝ :=
        fun y ↦ (C_sub / τ ^ (a + 1)) * (|w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)
      have hr1 : Integrable r1 := integrable_gaussianWeight.const_mul _
      have hr2 : Integrable r2 := hint_nl.const_mul _
      have hr12 : Integrable (fun y ↦ r1 y + r2 y) := hr1.add hr2
      have hmono_r := integral_mono (hint_rem.const_mul Wτ) hr12 fun y ↦ by
        have h1 := mul_le_mul_of_nonneg_left
          (le_abs_self (potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)))
          hWτ_nn
        have hpt1 := mul_le_mul_of_nonneg_right (h1.trans (hsub_bd τ hτ1 (w τ y)))
          (gaussianWeight_pos y).le
        dsimp only [r1, r2, Wτ] at hpt1 ⊢; linarith only [hpt1]
      have hadd_r : ∫ y, (r1 y + r2 y) = (∫ y, r1 y) + ∫ y, r2 y := integral_add hr1 hr2
      rw [hadd_r] at hmono_r
      dsimp only [r1, r2] at hmono_r
      rw [integral_const_mul, integral_const_mul, integral_const_mul] at hmono_r
      linarith only [h_const_c, hmono_r]
    have hnl_exact : (p - 1) ^ 2 / (2 * (p + 1)) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) =
        (p - 1) * naturalEnergy p a τ (w τ) +
        (p - 1) / (p + 1) * (∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y) +
        ((1 - a / τ) / (p + 1) - 1 / 2) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        (p - 1) * Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          gaussianWeight y) := by
      dsimp only [Wτ]; rw [hE_eq, hF_split, hid]; field_simp [hp1.ne', hpm.ne']; ring
    have hw2_coef_le : ((1 - a / τ) / (p + 1) - 1 / 2) *
        (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤ (|a| / (p + 1) + 1 / 2) * K₂ * τ ^ γ := by
      have ha_neg : -a / τ ≤ |a| := by
        rw [div_le_iff₀ hτ0]
        calc -a ≤ |a| := neg_le_abs a
          _ ≤ |a| * τ := le_mul_of_one_le_right (abs_nonneg a) hτ1
      have h1 : (1 - a / τ) / (p + 1) - 1 / 2 ≤ |a| / (p + 1) + 1 / 2 := by
        have hlt : 1 / (p + 1) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [hp])
        have hdiv : (-a / τ) / (p + 1) ≤ |a| / (p + 1) :=
          div_le_div_of_nonneg_right ha_neg hp1.le
        have hsplit : (1 - a / τ) / (p + 1) = 1 / (p + 1) + (-a / τ) / (p + 1) := by ring
        linarith only [hlt, hdiv, hsplit]
      calc ((1 - a / τ) / (p + 1) - 1 / 2) * (∫ y, (w τ y) ^ 2 * gaussianWeight y)
          ≤ (|a| / (p + 1) + 1 / 2) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) :=
            mul_le_mul_of_nonneg_right h1 hw2τ_nn
        _ ≤ (|a| / (p + 1) + 1 / 2) * (K₂ * τ ^ γ) :=
            mul_le_mul_of_nonneg_left hw2τ_pt (by positivity)
        _ = (|a| / (p + 1) + 1 / 2) * K₂ * τ ^ γ := by ring
    have h_rem_m : (p - 1) * Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          gaussianWeight y) ≤
        (p - 1) * (C_sub * Mρ * Real.exp (-τ) + C_sub / τ ^ (a + 1) *
          (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) :=
      (mul_le_mul_of_nonneg_left hrem_abs hpm.le).trans_eq' (by ring)
    have hτ_large : 4 * (p + 1) * C_sub * C_struct / (p - 1) ≤ τ := by
      linarith only [hs_base_ge1, hS_nl, hτ_small]
    have hdiv_tau_a : (p - 1) * (C_sub / τ ^ (a + 1) *
        (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) =
        (p - 1) * C_sub / τ * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) := by
      rw [show a + 1 = a + (1 : ℝ) by ring, Real.rpow_add hτ0, Real.rpow_one, Real.rpow_neg hτ0.le]
      ring
    have hCτ_le : (p - 1) * C_sub / τ * C_struct ≤ (p - 1) ^ 2 / (4 * (p + 1)) := by
      rw [div_le_iff₀ hpm] at hτ_large
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hτ0 (by positivity)]
      calc (p - 1) * C_sub * C_struct * (4 * (p + 1))
          = (p - 1) * (4 * (p + 1) * C_sub * C_struct) := by ring
        _ ≤ (p - 1) * (τ * (p - 1)) := mul_le_mul_of_nonneg_left hτ_large hpm.le
        _ = (p - 1) ^ 2 * τ := by ring
    have hnl_tau_le : (p - 1) * C_sub / τ * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) ≤
        (p - 1) ^ 2 / (4 * (p + 1)) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          (p - 1) * C_sub * K₈ * τ ^ γ := by
      have hC_nn : 0 ≤ (p - 1) * C_sub / τ := by positivity
      have h1 := mul_le_mul_of_nonneg_left hs1 hC_nn
      have h2 : (p - 1) * C_sub / τ * (C_struct * ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤
          (p - 1) ^ 2 / (4 * (p + 1)) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCτ_le hgw2τ_nn
      have h3 : (p - 1) * C_sub / τ * (K₈ * τ ^ γ) ≤ (p - 1) * C_sub * K₈ * τ ^ γ := by
        have hK1_nn : 0 ≤ K₁ :=
          nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hEτ_pt) (by positivity)
        have hK8_nn : 0 ≤ K₈ := by rw [hK8_def]; positivity
        have hK8_prod_nn : 0 ≤ (p - 1) * C_sub * K₈ * τ ^ γ := by positivity
        rw [show (p - 1) * C_sub / τ * (K₈ * τ ^ γ) =
          ((p - 1) * C_sub * K₈ * τ ^ γ) / τ by ring]
        exact div_le_self hK8_prod_nn hτ1
      linarith only [h1, h2, h3]
    have hcs_m := mul_le_mul_of_nonneg_left hcs2 (div_nonneg hpm.le hp1.le)
    have hE_m := mul_le_mul_of_nonneg_left (abs_le.mp hEτ_pt).2 hpm.le
    have hCM_exp : (p - 1) * (C_sub * Mρ * Real.exp (-τ)) ≤ (p - 1) * (C_sub * Mρ) * τ ^ γ :=
      (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) hexp_le1) hpm.le).trans
        (le_mul_of_one_le_right (by positivity) hτγ_ge1)
    have h_gw_split : (p - 1) ^ 2 / (2 * (p + 1)) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) =
        (p - 1) ^ 2 / (4 * (p + 1)) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (p - 1) ^ 2 / (4 * (p + 1)) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) := by
      field_simp [hp1.ne']; ring
    have h_dist1 : (p - 1) * (C_sub * Mρ * Real.exp (-τ) + C_sub / τ ^ (a + 1) *
          (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) =
        (p - 1) * (C_sub * Mρ * Real.exp (-τ)) +
        (p - 1) * (C_sub / τ ^ (a + 1) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) := by ring
    have h_dist2 : ((p - 1) * K₁ + (|a| / (p + 1) + 1 / 2) * K₂ +
          (p - 1) * (C_sub * Mρ + C_sub * K₈)) * τ ^ γ =
        (p - 1) * (K₁ * τ ^ γ) + (|a| / (p + 1) + 1 / 2) * K₂ * τ ^ γ +
          (p - 1) * (C_sub * Mρ) * τ ^ γ + (p - 1) * C_sub * K₈ * τ ^ γ := by ring
    have h_cs_alg1 : (p - 1) / (p + 1) * (Real.sqrt K₂ * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) =
        (p - 1) / (p + 1) * Real.sqrt K₂ * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by ring
    have hcomb : (p - 1) ^ 2 / (4 * (p + 1)) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤
        (p - 1) / (p + 1) * Real.sqrt K₂ * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) +
        ((p - 1) * K₁ + (|a| / (p + 1) + 1 / 2) * K₂ +
          (p - 1) * (C_sub * Mρ + C_sub * K₈)) * τ ^ γ := by
      linarith only [hnl_exact, h_gw_split, h_rem_m, h_dist1, hdiv_tau_a, hnl_tau_le, hw2_coef_le,
        hcs_m, h_cs_alg1, hE_m, hCM_exp, h_dist2]
    have hcdiv : 0 < (p - 1) ^ 2 / (4 * (p + 1)) := by positivity
    have hdiv_all := div_le_div_of_nonneg_right hcomb hcdiv.le
    rw [mul_comm ((p - 1) ^ 2 / (4 * (p + 1))), mul_div_cancel_right₀ _ hcdiv.ne'] at hdiv_all
    have hK10_rhs : (((p - 1) * K₁ + (|a| / (p + 1) + 1 / 2) * K₂ +
        (p - 1) * (C_sub * Mρ + C_sub * K₈)) * τ ^ γ) / ((p - 1) ^ 2 / (4 * (p + 1))) ≤
        K₁₀ * τ ^ γ := by
      have h1 : (((p - 1) * K₁ + (|a| / (p + 1) + 1 / 2) * K₂ +
          (p - 1) * (C_sub * Mρ + C_sub * K₈)) * τ ^ γ) / ((p - 1) ^ 2 / (4 * (p + 1))) =
          (4 * (p + 1) / (p - 1) ^ 2 *
            ((p - 1) * K₁ + (|a| / (p + 1) + 1 / 2) * K₂ +
              (p - 1) * (C_sub * Mρ + C_sub * K₈))) * τ ^ γ := by
        field_simp [hpm.ne', hp1.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right hK10_2 hτγ_nn
    have hcs_le : (((p - 1) / (p + 1) * Real.sqrt K₂ * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) /
          ((p - 1) ^ 2 / (4 * (p + 1)))) ≤
        C_struct * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
      have heq : (((p - 1) / (p + 1) * Real.sqrt K₂ * τ ^ (γ / 2) *
            Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) /
            ((p - 1) ^ 2 / (4 * (p + 1)))) =
          (4 / (p - 1) * Real.sqrt K₂) * (τ ^ (γ / 2) *
            Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) := by
        field_simp [hpm.ne', hp1.ne']
      rw [heq, mul_assoc C_struct]
      exact mul_le_mul_of_nonneg_right hcs_C
        (mul_nonneg (Real.rpow_nonneg hτ0.le _) (Real.sqrt_nonneg _))
    rw [add_div] at hdiv_all
    linarith only [hdiv_all, hcs_le, hK10_rhs]

private lemma globalBounds_slab_sq {N : ℕ} {p a T γ S₀ K₀ K₈ K₁₀ K₁₁ K₁₂ C_struct : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀)
    (hK11_def : K₁₁ = 2 * C_struct ^ 2 * (2 : ℝ) ^ γ * K₀ + 2 * K₁₀ ^ 2 * (2 : ℝ) ^ (2 * γ))
    (hK12_def : K₁₂ =
      (2 : ℝ) ^ (2 * |a|) * (2 * C_struct ^ 2 * K₁₁ + 2 * K₈ ^ 2 * (2 : ℝ) ^ (2 * γ)))
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hdt_slab : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S₀ ≤ s →
      ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ similarityTransform p a T x₀ u r y) τ) ^ 2 *
        gaussianWeight y) ≤ K₀ * s ^ γ)
    (hpt_13 : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {τ : ℝ}, max (1 - Real.log T) S₀ ≤ τ →
      let w := similarityTransform p a T x₀ u
      τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
        C_struct * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + K₈ * τ ^ γ ∧
      ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y ≤
        C_struct * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) + K₁₀ * τ ^ γ)
    (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ} (hs : max (1 - Real.log T) S₀ ≤ s) :
    let w := similarityTransform p a T x₀ u
    ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 ≤ K₁₁ * s ^ (2 * γ) ∧
    s ^ (-2 * a) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ^ 2 ≤
      K₁₂ * s ^ (2 * γ) := by
  intro w
  have hs1 : 1 ≤ s := hS₀.trans (le_trans (le_max_right _ _) hs)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs]
  have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  have hca := continuousOn_integral_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hcb := continuousOn_integral_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hcnl :=
    continuousOn_integral_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hdt_int := hdt_slab x₀ hs
  have hpt_sq_gw : ∀ τ ∈ Icc s (s + 1),
      (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 ≤
        2 * C_struct ^ 2 * (2 * s) ^ γ *
          (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) +
        2 * K₁₀ ^ 2 * (2 * s) ^ (2 * γ) := fun τ hτ ↦ by
    obtain ⟨_, h3⟩ := hpt_13 x₀ (hs.trans hτ.1)
    have hτ0 : 0 < τ := by linarith only [hs0, hτ.1]
    have hτ_le : τ ≤ 2 * s := by linarith only [hs1, hτ.2]
    have hτγ : τ ^ γ ≤ (2 * s) ^ γ := Real.rpow_le_rpow hτ0.le hτ_le hγ
    have hτ2γ : τ ^ (2 * γ) ≤ (2 * s) ^ (2 * γ) :=
      Real.rpow_le_rpow hτ0.le hτ_le (by linarith only [hγ])
    have hsqrt_sq : (Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) ^ 2 =
        ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y :=
      Real.sq_sqrt (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
    have hτγ_sq : (τ ^ (γ / 2)) ^ 2 = τ ^ γ := by
      rw [← Real.rpow_natCast (τ ^ (γ / 2)) 2, ← Real.rpow_mul hτ0.le]; congr 1; ring
    have hτ2γ_sq : (τ ^ γ) ^ 2 = τ ^ (2 * γ) := by
      rw [← Real.rpow_natCast (τ ^ γ) 2, ← Real.rpow_mul hτ0.le]; congr 1; ring
    have hgw_nn : 0 ≤ ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hsq_le := pow_le_pow_left₀ hgw_nn h3 2
    have h_ab : (C_struct * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) + K₁₀ * τ ^ γ) ^ 2 ≤
        2 * (C_struct * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) ^ 2 +
        2 * (K₁₀ * τ ^ γ) ^ 2 := by nlinarith only [sq_nonneg (C_struct * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) - K₁₀ * τ ^ γ)]
    have h2 : (C_struct * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) ^ 2 =
        C_struct ^ 2 * τ ^ γ * (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
      rw [mul_pow, mul_pow, hτγ_sq, hsqrt_sq]
    have h3' : (K₁₀ * τ ^ γ) ^ 2 = K₁₀ ^ 2 * τ ^ (2 * γ) := by rw [mul_pow, hτ2γ_sq]
    have hdt_nn : 0 ≤ ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have ha : 2 * (C_struct ^ 2 * τ ^ γ *
          (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) ≤
        2 * C_struct ^ 2 * (2 * s) ^ γ *
          (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτγ (by positivity)) hdt_nn).trans_eq'
        (by ring)
    have hb : 2 * (K₁₀ ^ 2 * τ ^ (2 * γ)) ≤ 2 * K₁₀ ^ 2 * (2 * s) ^ (2 * γ) :=
      (mul_le_mul_of_nonneg_left hτ2γ (by positivity)).trans_eq' (by ring)
    linarith only [hsq_le, h_ab, h2, h3', ha, hb]
  have hgw_sq_int : ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 ≤
      K₁₁ * s ^ (2 * γ) := by
    let g1 : ℝ → ℝ := fun τ ↦ 2 * C_struct ^ 2 * (2 * s) ^ γ *
      (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)
    let g2 : ℝ → ℝ := fun _ ↦ 2 * K₁₀ ^ 2 * (2 * s) ^ (2 * γ)
    have hg1 : IntegrableOn g1 (Icc s (s + 1)) := (hcb.const_mul _).integrableOn_Icc
    have hg2 : IntegrableOn g2 (Icc s (s + 1)) := integrableOn_const (by simp)
    have hg12 : IntegrableOn (fun τ ↦ g1 τ + g2 τ) (Icc s (s + 1)) := hg1.add hg2
    have hca2 : ContinuousOn (fun τ ↦ (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2)
        (Icc s (s + 1)) := hca.pow 2
    have h_int_le := setIntegral_mono_on hca2.integrableOn_Icc
      hg12 measurableSet_Icc hpt_sq_gw
    have hadd_g : ∫ τ in Icc s (s + 1), (g1 τ + g2 τ) =
        (∫ τ in Icc s (s + 1), g1 τ) + ∫ τ in Icc s (s + 1), g2 τ := integral_add hg1 hg2
    rw [hadd_g] at h_int_le
    dsimp only [g1, g2] at h_int_le
    rw [integral_const_mul, setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at h_int_le
    have h2s_γ : (2 * s) ^ γ = (2 : ℝ) ^ γ * s ^ γ := Real.mul_rpow zero_le_two hs0.le
    have h2s_2γ : (2 * s) ^ (2 * γ) = (2 : ℝ) ^ (2 * γ) * s ^ (2 * γ) :=
      Real.mul_rpow zero_le_two hs0.le
    have h_lead : 2 * C_struct ^ 2 * (2 * s) ^ γ *
        ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤
        2 * C_struct ^ 2 * (2 : ℝ) ^ γ * K₀ * s ^ (2 * γ) := by
      rw [h2s_γ]
      have hmul := mul_le_mul_of_nonneg_left hdt_int
        (by positivity : 0 ≤ 2 * C_struct ^ 2 * ((2 : ℝ) ^ γ * s ^ γ))
      have hs_sum : s ^ γ * s ^ γ = s ^ (2 * γ) := by rw [← Real.rpow_add hs0]; congr 1; ring
      calc 2 * C_struct ^ 2 * ((2 : ℝ) ^ γ * s ^ γ) *
            ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)
          ≤ 2 * C_struct ^ 2 * ((2 : ℝ) ^ γ * s ^ γ) * (K₀ * s ^ γ) := hmul
        _ = 2 * C_struct ^ 2 * (2 : ℝ) ^ γ * K₀ * (s ^ γ * s ^ γ) := by ring
        _ = 2 * C_struct ^ 2 * (2 : ℝ) ^ γ * K₀ * s ^ (2 * γ) := by rw [hs_sum]
    have hK11_eq : 2 * C_struct ^ 2 * (2 : ℝ) ^ γ * K₀ * s ^ (2 * γ) +
          2 * K₁₀ ^ 2 * ((2 : ℝ) ^ (2 * γ) * s ^ (2 * γ)) = K₁₁ * s ^ (2 * γ) := by
      rw [hK11_def]; ring
    rw [h2s_2γ] at h_int_le
    linarith only [h_int_le, h_lead, hK11_eq]
  have hpt_sq_nl : ∀ τ ∈ Icc s (s + 1),
      s ^ (-2 * a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ^ 2 ≤
        (2 : ℝ) ^ (2 * |a|) *
          (2 * C_struct ^ 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 +
            2 * K₈ ^ 2 * (2 * s) ^ (2 * γ)) := fun τ hτ ↦ by
    obtain ⟨h1, _⟩ := hpt_13 x₀ (hs.trans hτ.1)
    have hτ0 : 0 < τ := by linarith only [hs0, hτ.1]
    have hτ_le : τ ≤ 2 * s := by linarith only [hs1, hτ.2]
    have hτ2γ : τ ^ (2 * γ) ≤ (2 * s) ^ (2 * γ) :=
      Real.rpow_le_rpow hτ0.le hτ_le (by linarith only [hγ])
    have hτ2γ_sq : (τ ^ γ) ^ 2 = τ ^ (2 * γ) := by
      rw [← Real.rpow_natCast (τ ^ γ) 2, ← Real.rpow_mul hτ0.le]; congr 1; ring
    have hnl_nn : 0 ≤ ∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y :=
      integral_nonneg fun y ↦ by
        have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
          rw [← mul_pow]; exact (log_two_add_sq_pos''' _).le
        have := gaussianWeight_pos y; positivity
    have hnl_term_nn : 0 ≤ τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) :=
      mul_nonneg (Real.rpow_nonneg hτ0.le (-a)) hnl_nn
    have hsq_le := pow_le_pow_left₀ hnl_term_nn h1 2
    have hsum : (C_struct * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + K₈ * τ ^ γ) ^ 2 ≤
        2 * (C_struct * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)) ^ 2 +
        2 * (K₈ * τ ^ γ) ^ 2 := by
      nlinarith only [sq_nonneg (C_struct * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) - K₈ * τ ^ γ)]
    have hs_rpow : s ^ (-2 * a) ≤ (2 : ℝ) ^ (2 * |a|) * τ ^ (-2 * a) := by
      have hr := rpow_neg_ge_of_Icc_one' hs1 hτ (r := 2 * a)
      have h3' : -(2 * a) = -2 * a := by ring
      rw [h3'] at hr
      have h1' : s ^ (-2 * a) ≤ (2 : ℝ) ^ |2 * a| * τ ^ (-2 * a) :=
        calc s ^ (-2 * a)
            = (2 : ℝ) ^ |2 * a| * ((2 : ℝ) ^ (-|2 * a|) * s ^ (-2 * a)) := by
              rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          _ ≤ (2 : ℝ) ^ |2 * a| * τ ^ (-2 * a) := mul_le_mul_of_nonneg_left hr (by positivity)
      have h2' : |2 * a| = 2 * |a| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rwa [h2'] at h1'
    have hτ2a_sq : (τ ^ (-a)) ^ 2 = τ ^ (-2 * a) := by
      rw [← Real.rpow_natCast (τ ^ (-a)) 2, ← Real.rpow_mul hτ0.le]; congr 1; ring
    have hsq_eq : (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) ^ 2 =
        τ ^ (-2 * a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ^ 2 := by
      rw [mul_pow, hτ2a_sq]
    have ha : (C_struct * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)) ^ 2 =
        C_struct ^ 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 := by ring
    have hb : (K₈ * τ ^ γ) ^ 2 = K₈ ^ 2 * τ ^ (2 * γ) := by rw [mul_pow, hτ2γ_sq]
    have hc : 2 * (K₈ ^ 2 * τ ^ (2 * γ)) ≤ 2 * K₈ ^ 2 * (2 * s) ^ (2 * γ) :=
      (mul_le_mul_of_nonneg_left hτ2γ (by positivity)).trans_eq' (by ring)
    have hrhs_le : τ ^ (-2 * a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ^ 2 ≤
        2 * C_struct ^ 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 +
          2 * K₈ ^ 2 * (2 * s) ^ (2 * γ) := by
      linarith only [hsq_le, hsq_eq, hsum, ha, hb, hc]
    exact (mul_le_mul_of_nonneg_right hs_rpow (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrhs_le (by positivity))
  have h_nl_sq_int : s ^ (-2 * a) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ^ 2 ≤
      K₁₂ * s ^ (2 * γ) := by
    let nl1 : ℝ → ℝ := fun τ ↦ s ^ (-2 * a) * (∫ y, |w τ y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ^ 2
    let nr1 : ℝ → ℝ := fun τ ↦ (2 : ℝ) ^ (2 * |a|) *
      (2 * C_struct ^ 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2)
    let nr2 : ℝ → ℝ := fun _ ↦ (2 : ℝ) ^ (2 * |a|) * (2 * K₈ ^ 2 * (2 * s) ^ (2 * γ))
    have hnl1 : IntegrableOn nl1 (Icc s (s + 1)) := ((hcnl.pow 2).const_mul _).integrableOn_Icc
    have hnr1 : IntegrableOn nr1 (Icc s (s + 1)) :=
      (((hca.pow 2).const_mul _).const_mul _).integrableOn_Icc
    have hnr2 : IntegrableOn nr2 (Icc s (s + 1)) := integrableOn_const (by simp)
    have hnr12 : IntegrableOn (fun τ ↦ nr1 τ + nr2 τ) (Icc s (s + 1)) := hnr1.add hnr2
    have h_int_nl := setIntegral_mono_on hnl1 hnr12 measurableSet_Icc fun τ hτ ↦ by
      have hpt := hpt_sq_nl τ hτ
      dsimp only [nl1, nr1, nr2]; linarith only [hpt]
    have hadd_nr : ∫ τ in Icc s (s + 1), (nr1 τ + nr2 τ) =
        (∫ τ in Icc s (s + 1), nr1 τ) + ∫ τ in Icc s (s + 1), nr2 τ := integral_add hnr1 hnr2
    rw [hadd_nr] at h_int_nl
    dsimp only [nl1, nr1, nr2] at h_int_nl
    rw [integral_const_mul, integral_const_mul, integral_const_mul, setIntegral_const,
      Measure.real, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one,
      one_smul] at h_int_nl
    have h2s_2γ : (2 * s) ^ (2 * γ) = (2 : ℝ) ^ (2 * γ) * s ^ (2 * γ) :=
      Real.mul_rpow zero_le_two hs0.le
    have hstep := mul_le_mul_of_nonneg_left hgw_sq_int
      (by positivity : 0 ≤ (2 : ℝ) ^ (2 * |a|) * (2 * C_struct ^ 2))
    have hK12_eq : (2 : ℝ) ^ (2 * |a|) * (2 * C_struct ^ 2) * (K₁₁ * s ^ (2 * γ)) +
          (2 : ℝ) ^ (2 * |a|) * (2 * K₈ ^ 2 * ((2 : ℝ) ^ (2 * γ) * s ^ (2 * γ))) =
        K₁₂ * s ^ (2 * γ) := by
      rw [hK12_def]; ring
    rw [h2s_2γ] at h_int_nl
    have h_alg : (2 : ℝ) ^ (2 * |a|) * (2 * C_struct ^ 2 *
          ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2) =
        (2 : ℝ) ^ (2 * |a|) * (2 * C_struct ^ 2) *
          ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 := by ring
    linarith only [h_int_nl, hstep, h_alg, hK12_eq]
  exact ⟨hgw_sq_int, h_nl_sq_int⟩

/-- Reusable deduction of `HasGlobalSimilarityBounds` at any rate $\gamma \ge 0$ (including
$\gamma = 0$) together with the structural energy-gradient-nonlinearity inequalities from unit-slab
dissipation and a bounded perturbed energy combination. -/
theorem exists_globalSimilarityBounds_of_dissipation {N : ℕ} {p a T γ S₀ K₀ C_J : ℝ}
    (hp : 1 < p) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hK₀ : 0 < K₀) (hCJ_nn : 0 ≤ C_J)
    {c_J : ℝ → ℝ} (hcJ : ∀ {s : ℝ}, S₀ ≤ s → |c_J s| ≤ C_J)
    (h_dissip : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
      max (1 - Real.log T) S₀ ≤ s →
      let w := similarityTransform p a T x₀ u
      |naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y)| ≤ K₀ * s ^ γ ∧
      ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤ K₀ * s ^ γ ∧
      ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤ K₀ * s ^ γ ∧
      ∫ τ in Icc s (s + 1), (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤ K₀ * s ^ γ ∧
      s ^ (-a) * ∫ τ in Icc s (s + 1), ∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y ≤ K₀ * s ^ γ) :
    ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
      HasGlobalSimilarityBounds N p a T γ S₀ K u ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S₀ ≤ s →
        let w := similarityTransform p a T x₀ u
        s ^ (-a) * ∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y ≤
          C * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) + K * s ^ γ ∧
        ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y ≤
          C * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
            K * s ^ γ ∧
        ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y ≤
          C * s ^ (γ / 2) * Real.sqrt (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
            K * s ^ γ := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith only [hp]
  obtain ⟨C₀, hC₀, hpot_eq⟩ := exists_scaled_potential_equiv_bounds hp a
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  have hMρ_pos : 0 < Mρ := by dsimp only [Mρ]; positivity
  let s_base : ℝ := max (1 - Real.log T) S₀
  have hs_base_ge1 : 1 ≤ s_base := hS₀.trans (le_max_right _ _)
  have hs_base_pos : 0 < s_base := by linarith only [hs_base_ge1]
  have hs_base_T : -Real.log T < s_base := by linarith only [le_max_left (1 - Real.log T) S₀]
  let K₂ : ℝ := 3 * K₀
  let K₁ : ℝ := (1 + 3 * C_J) * K₀
  let K₈ : ℝ := C₀ * ((1 / (2 * (p - 1))) * K₂ + K₁ + C₀ * Mρ)
  let K₉ : ℝ := 2 * K₁ + 2 * C₀ * Mρ
  let C_struct : ℝ := max 1 (max (C₀ / 2) (max (2 * C₀) (4 / (p - 1) * Real.sqrt K₂)))
  let S_nl : ℝ := max 1 (4 * (p + 1) * C_sub * C_struct / (p - 1))
  have hs_base_le : s_base ≤ s_base + S_nl :=
    le_add_of_nonneg_right (by dsimp only [S_nl]; positivity)
  obtain ⟨B_init, _, hsub_init⟩ :=
    exists_subslab_bounds_similarityTransform hp hu hs_base_pos hs_base_T hs_base_le
  let K₁₀ : ℝ := max 1 (max (B_init ^ 2 * Mρ)
    (4 * (p + 1) / (p - 1) ^ 2 *
      ((p - 1) * K₁ + (|a| / (p + 1) + 1 / 2) * K₂ + (p - 1) * (C_sub * Mρ + C_sub * K₈))))
  let K₁₁ : ℝ := 2 * C_struct ^ 2 * (2 : ℝ) ^ γ * K₀ + 2 * K₁₀ ^ 2 * (2 : ℝ) ^ (2 * γ)
  let K₁₂ : ℝ := (2 : ℝ) ^ (2 * |a|) * (2 * C_struct ^ 2 * K₁₁ + 2 * K₈ ^ 2 * (2 : ℝ) ^ (2 * γ))
  let K : ℝ := max K₁ (max K₂ (max K₀ (max K₈ (max K₉ (max K₁₀ (max K₁₁ K₁₂))))))
  have hC_struct_pos : 0 < C_struct := by dsimp only [C_struct]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hpt_all : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {τ : ℝ},
      max (1 - Real.log T) S₀ ≤ τ →
      let w := similarityTransform p a T x₀ u
      |naturalEnergy p a τ (w τ)| ≤ K₁ * τ ^ γ ∧
      ∫ y, (w τ y) ^ 2 * gaussianWeight y ≤ K₂ * τ ^ γ ∧
      τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
        C_struct * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + K₈ * τ ^ γ ∧
      ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y ≤
        C_struct * τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) +
          K₉ * τ ^ γ ∧
      ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y ≤
        C_struct * τ ^ (γ / 2) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) + K₁₀ * τ ^ γ := by
    intro x₀ τ hτ w
    have hτ1 : 1 ≤ τ := hS₀.trans ((le_max_right _ _).trans hτ)
    have hτ0 : 0 < τ := by linarith only [hτ1]
    have hτT : -Real.log T < τ := by linarith only [le_max_left (1 - Real.log T) S₀, hτ]
    have hτγ_ge1 : 1 ≤ τ ^ γ := Real.one_le_rpow hτ1 hγ
    obtain ⟨hw2_pt, hE_pt⟩ :=
      globalBounds_w2_and_energy_pt hp hu hS₀ hCJ_nn hcJ h_dissip x₀ hτ
    have hC₀2 : C₀ / 2 ≤ C_struct := (le_max_left _ _).trans (le_max_right _ _)
    have h2C₀ : 2 * C₀ ≤ C_struct :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hcs_C : 4 / (p - 1) * Real.sqrt K₂ ≤ C_struct :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    obtain ⟨hs1, hs2⟩ := globalBounds_nl_gw_pair hp hC₀ hC₀2 h2C₀ hτ1 hτ0 hτγ_ge1 rfl rfl
      (le_max_right 1 _) hpot_eq hu x₀ hτT hw2_pt hE_pt
    have hs3 := globalBounds_gw_dt_bound (K₁₀ := K₁₀) hp hpm hp1 hC₀ hC_sub hC₀2 h2C₀ hcs_C
      (le_max_right _ _) (by rfl) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right 1 _) hpot_eq hsub_bd hu x₀
      hs_base_ge1 (fun s hs_m y ↦ ((hsub_init x₀).1 s hs_m y).2.1) hτ hτ1 hτ0 hτT hτγ_ge1
      hw2_pt hE_pt hs1
    exact ⟨hE_pt, hw2_pt, hs1, hs2, hs3⟩
  have hK₁_K : K₁ ≤ K := le_max_left _ _
  have hK₂_K : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀_K : K₀ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK₈_K : K₈ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  have hK₉_K : K₉ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hK₁₀_K : K₁₀ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hK₁₁_K : K₁₁ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))))))
  have hK₁₂_K : K₁₂ ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))))))
  refine ⟨C_struct, K, hC_struct_pos, hK_pos, ?_, ?_⟩
  · refine ⟨hS₀, hK_pos, fun x₀ {s} hs ↦ ?_⟩
    intro w
    have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hs)
    have hs0 : 0 < s := by linarith only [hs1]
    have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs]
    obtain ⟨_, hdt_int, hgw_int, hw2_int, hnl_int⟩ := h_dissip x₀ hs
    obtain ⟨hE_pt, hw2_pt, _, _, _⟩ := hpt_all x₀ hs
    have hsγ_nn : 0 ≤ s ^ γ := Real.rpow_nonneg hs0.le γ
    have hs2γ_nn : 0 ≤ s ^ (2 * γ) := Real.rpow_nonneg hs0.le (2 * γ)
    have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
    have hca := continuousOn_integral_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
    have hcb := continuousOn_integral_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
    have hcc := continuousOn_integral_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
    obtain ⟨hgw_sq_int, h_nl_sq_int⟩ := globalBounds_slab_sq hp hγ hS₀
      rfl rfl hu (fun x₀ {s} hs ↦ (h_dissip x₀ hs).2.1)
      (fun x₀ {τ} hτ ↦ ⟨(hpt_all x₀ hτ).2.2.1, (hpt_all x₀ hτ).2.2.2.2⟩) x₀ hs
    refine ⟨hE_pt.trans (mul_le_mul_of_nonneg_right hK₁_K hsγ_nn),
      hw2_pt.trans (mul_le_mul_of_nonneg_right hK₂_K hsγ_nn), ?_,
      hnl_int.trans (mul_le_mul_of_nonneg_right hK₀_K hsγ_nn),
      hgw_sq_int.trans (mul_le_mul_of_nonneg_right hK₁₁_K hs2γ_nn),
      h_nl_sq_int.trans (mul_le_mul_of_nonneg_right hK₁₂_K hs2γ_nn)⟩
    have hint_sum : ∀ τ ∈ Icc s (s + 1),
        ∫ y, (‖∇ (w τ) y‖ ^ 2 + (deriv (fun r ↦ w r y) τ) ^ 2 + (w τ y) ^ 2) *
          gaussianWeight y =
        (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) +
        (∫ y, (w τ y) ^ 2 * gaussianWeight y) := fun τ hτ ↦ by
      have hτ0 : 0 < τ := by linarith only [hs0, hτ.1]
      have hτT : -Real.log T < τ := hsT.trans_le hτ.1
      have hi1 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
      have hi2 := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
      have hi3 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
      have hi12 : Integrable (fun y ↦ ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y +
          (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := hi1.add hi2
      have hadd1 : ∫ y, (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y +
          (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y +
          (w τ y) ^ 2 * gaussianWeight y) =
          (∫ y, (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y +
            (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
          ∫ y, (w τ y) ^ 2 * gaussianWeight y := integral_add hi12 hi3
      have hadd2 : ∫ y, (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y +
          (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) =
          (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y := integral_add hi1 hi2
      simp_rw [add_mul]
      rw [hadd1, hadd2]
    have hcab : ContinuousOn (fun τ ↦
        (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) (Icc s (s + 1)) := hca.add hcb
    have hadd_s1 : ∫ τ in Icc s (s + 1), (
        ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) +
        ∫ y, (w τ y) ^ 2 * gaussianWeight y) =
        (∫ τ in Icc s (s + 1), (
          (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
        ∫ τ in Icc s (s + 1), ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
      integral_add hcab.integrableOn_Icc hcc.integrableOn_Icc
    have hadd_s2 : ∫ τ in Icc s (s + 1), (
        (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) =
        (∫ τ in Icc s (s + 1), ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        ∫ τ in Icc s (s + 1), ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y :=
      integral_add hca.integrableOn_Icc hcb.integrableOn_Icc
    rw [setIntegral_congr_fun measurableSet_Icc hint_sum, hadd_s1, hadd_s2]
    have h3K₀ : 3 * K₀ ≤ K := by dsimp only [K₂] at hK₂_K; exact hK₂_K
    have h3K_mul := mul_le_mul_of_nonneg_right h3K₀ hsγ_nn
    linarith only [hgw_int, hdt_int, hw2_int, h3K_mul]
  · intro x₀ s hs
    obtain ⟨_, _, hs1, hs2, hs3⟩ := hpt_all x₀ hs
    have hs0 : 0 < s := by linarith only [hS₀, le_max_right (1 - Real.log T) S₀, hs]
    have hsγ_nn : 0 ≤ s ^ γ := Real.rpow_nonneg hs0.le γ
    have h8 := mul_le_mul_of_nonneg_right hK₈_K hsγ_nn
    have h9 := mul_le_mul_of_nonneg_right hK₉_K hsγ_nn
    have h10 := mul_le_mul_of_nonneg_right hK₁₀_K hsγ_nn
    exact ⟨by linarith only [hs1, h8], by linarith only [hs2, h9], by linarith only [hs3, h10]⟩

end Papers.arxiv_2102_00768

end
