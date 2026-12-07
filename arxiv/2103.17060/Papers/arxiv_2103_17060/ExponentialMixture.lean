module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanari Kimura, Hideitsu Hino,
   "$\alpha$-Geodesical Skew Divergence", arXiv:2103.17060 (v4),
   https://arxiv.org/abs/2103.17060, DOI: https://doi.org/10.3390/e23050528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17060.StatisticalManifold

/-!
# Exponential Families, Mixture Families, and Natural Geodesic Divergence

Formalization of exponential and mixture families (`preprint.tex` lines 329–340, Propositions
2.1–2.4) and the Section 4 natural $\alpha$-geodesical skew divergence reduction for exponential
families (`preprint.tex` lines 784–845) of Kimura and Hino, *$\alpha$-Geodesical Skew Divergence*,
`arXiv:2103.17060v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_17060.ExponentialDensityFamily`: natural exponential family
  $p_\theta(x) = \exp(\sum_r \theta_r T_r(x) + k(x) - \psi(\theta))$, its embedding
  `toParametric`, $\nabla^{(1)}$-flatness (Proposition 2.1, `isCoordAlphaFlat_one`), and the
  equivalence of $\nabla^{(-1)}$- and $\nabla^{(0)}$-flatness (Proposition 2.2,
  `isCoordAlphaFlat_neg_one_iff_zero`).
- `Papers.arxiv_2103_17060.openSimplex`,
  `Papers.arxiv_2103_17060.MixtureDensityFamily`: open probability simplex and mixture family
  $p_\eta(x) = (1 - \sum_r \eta_r) p_0(x) + \sum_r \eta_r p_{r+1}(x)$, its embedding
  `toParametric`, $\nabla^{(-1)}$-flatness (Proposition 2.3, `isCoordAlphaFlat_neg_one`), and the
  equivalence of $\nabla^{(1)}$- and $\nabla^{(0)}$-flatness (Proposition 2.4,
  `isCoordAlphaFlat_one_iff_zero`).
- `Papers.arxiv_2103_17060.ExponentialDensityFamily.log_geodesic_eq`,
  `Papers.arxiv_2103_17060.ExponentialDensityFamily.density_geodesic_eq_fInterp`,
  `Papers.arxiv_2103_17060.ExponentialDensityFamily.alphaGeodesicSkewDiv_one_geodesic`:
  Section 4 logarithmic and $f$-interpolation identities along the natural geodesic and
  $D_{\mathrm{GS}}^{(1,\lambda)}[p_{\theta_p} \Vert p_{\theta_q}] =
  \lambda D_{\mathrm{KL}}[p_{\theta_p} \Vert p_{\theta_q}]$.

## Source correspondence

- `preprint.tex` lines 329–340: Propositions 2.1–2.4 on flatness of exponential and mixture
  families.
- `preprint.tex` lines 784–845: Section 4 natural exponential-family geodesics and line 814,
  lines 817–820, and lines 825–833.

## Formalization Notes

In `preprint.tex` lines 806 and 814, $\psi(\lambda)$ denotes the excess log-partition
$\psi((1-\lambda)\theta_p + \lambda \theta_q) - (1-\lambda)\psi(\theta_p) - \lambda\psi(\theta_q)$
(plus $k(x)$ in line 806); line 820 omits the normalization factor $c(\lambda) = e^{-\psi(\lambda)}$
stated in line 817 (`density_geodesic_eq_fInterp`).
-/

public section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_17060

section ExponentialAndMixtureFamilies

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

private abbrev projR (n : ℕ) (r : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r

private noncomputable def posDensityOn {s : Set (Fin n → ℝ)} (hs : s.Nonempty)
    (f : (Fin n → ℝ) → X → ℝ) (hf_pos : ∀ θ ∈ s, ∀ x, 0 < f θ x)
    (hf_int : ∀ θ ∈ s, Integrable (f θ) μ) (hf_one : ∀ θ ∈ s, ∫ x, f θ x ∂μ = 1)
    (θ : Fin n → ℝ) : PosProbDensity μ := by
  classical
  exact if h : θ ∈ s then ⟨f θ, hf_pos θ h, hf_int θ h, hf_one θ h⟩ else
    ⟨f hs.some, hf_pos _ hs.some_mem, hf_int _ hs.some_mem, hf_one _ hs.some_mem⟩

private theorem posDensityOn_eq {s : Set (Fin n → ℝ)} (hs : s.Nonempty)
    (f : (Fin n → ℝ) → X → ℝ) (hf_pos : ∀ θ ∈ s, ∀ x, 0 < f θ x)
    (hf_int : ∀ θ ∈ s, Integrable (f θ) μ) (hf_one : ∀ θ ∈ s, ∫ x, f θ x ∂μ = 1)
    {θ : Fin n → ℝ} (hθ : θ ∈ s) (x : X) :
    posDensityOn hs f hf_pos hf_int hf_one θ x = f θ x := by
  classical simp [posDensityOn, hθ]

/-- Exponential family $p_\theta(x) = \exp(\sum_r \theta_r T_r(x) + k(x) - \psi(\theta))$ over
an open nonempty domain $\Theta \subseteq \mathbb{R}^n$ (`preprint.tex` L329–334, 787–791). -/
@[ext] structure ExponentialDensityFamily (μ : Measure X) (n : ℕ) where
  /-- Open natural parameter space $\Theta \subseteq \mathbb{R}^n$. -/
  domain : Set (Fin n → ℝ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Nonemptiness of `domain`. -/
  nonempty_domain : domain.Nonempty
  /-- Sufficient statistics $T(x) \in \mathbb{R}^n$. -/
  sufficientStat : X → Fin n → ℝ
  /-- Base-measure log-factor $k(x)$. -/
  carrierLog : X → ℝ
  /-- Log-partition function $\psi(\theta)$. -/
  logPartition : (Fin n → ℝ) → ℝ
  /-- Measurability of sufficient statistics. -/
  aestronglyMeasurable_stat : ∀ r, AEStronglyMeasurable (fun x ↦ sufficientStat x r) μ
  /-- Measurability of `carrierLog`. -/
  aestronglyMeasurable_carrier : AEStronglyMeasurable carrierLog μ
  /-- Smoothness ($C^3$) of $\psi$ on `domain`. -/
  contDiffOn_logPartition : ContDiffOn ℝ 3 logPartition domain
  /-- Probability normalization $\int p_\theta \, d\mu = 1$. -/
  integral_exp_eq_one : ∀ θ ∈ domain,
    ∫ x, Real.exp ((∑ r : Fin n, θ r * sufficientStat x r) + carrierLog x -
      logPartition θ) ∂μ = 1
  /-- Local integrable moment domination on `domain`. -/
  local_exp_dom : ∀ θ₀ ∈ domain, ∃ U ∈ 𝓝 θ₀, U ⊆ domain ∧ ∃ B : X → ℝ, Integrable B μ ∧
    ∀ θ ∈ U, ∀ x, Real.exp ((∑ a, θ a * sufficientStat x a) + carrierLog x -
      logPartition θ) ≤ B x ∧ ∀ r s t : Fin n,
      Real.exp ((∑ a, θ a * sufficientStat x a) + carrierLog x - logPartition θ) *
        (1 + |sufficientStat x r|) * (1 + |sufficientStat x s|) *
        (1 + |sufficientStat x t|) ≤ B x

namespace ExponentialDensityFamily

attribute [nolint defsWithUnderscore]
  ExponentialDensityFamily.domain
  ExponentialDensityFamily.sufficientStat
  ExponentialDensityFamily.carrierLog
  ExponentialDensityFamily.logPartition

variable (E : ExponentialDensityFamily μ n)

/-- Density of an exponential family at $\theta \in \Theta$ (`preprint.tex` line 788). -/
@[nolint defsWithUnderscore]
noncomputable def densityFun (θ : Fin n → ℝ) (x : X) : ℝ :=
  Real.exp ((∑ r : Fin n, θ r * E.sufficientStat x r) + E.carrierLog x - E.logPartition θ)

theorem densityFun_def (θ : Fin n → ℝ) (x : X) :
    E.densityFun θ x = Real.exp ((∑ r : Fin n, θ r * E.sufficientStat x r) +
      E.carrierLog x - E.logPartition θ) := by
  rw [densityFun]

private theorem cdOn_eta (x : X) : ContDiffOn ℝ 3 (fun θ ↦
    (∑ r : Fin n, θ r * E.sufficientStat x r) + E.carrierLog x - E.logPartition θ) E.domain :=
  ((ContDiff.sum fun r _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) r).mul
    contDiff_const).contDiffOn.add contDiffOn_const).sub E.contDiffOn_logPartition

/-- Coordinate partial derivative of the exponential exponent $\theta \cdot T(x) + k(x) -
\psi(\theta)$. -/
theorem coordPartial_exponent {θ : Fin n → ℝ} (hθ : θ ∈ E.domain) (x : X) (i : Fin n) :
    coordPartial i (fun τ ↦ (∑ r : Fin n, τ r * E.sufficientStat x r) + E.carrierLog x -
      E.logPartition τ) θ = E.sufficientStat x i - coordPartial i E.logPartition θ := by
  have hd := ((HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
    (projR n r).hasFDerivAt.mul_const (E.sufficientStat x r)).add_const (E.carrierLog x)).sub
    ((E.contDiffOn_logPartition.contDiffAt (E.isOpen_domain.mem_nhds hθ)).differentiableAt
      (by norm_num)).hasFDerivAt
  rw [coordPartial_def]
  change (fderiv ℝ ((fun τ : Fin n → ℝ ↦ (∑ r : Fin n, projR n r τ * E.sufficientStat x r) +
    E.carrierLog x) - E.logPartition) θ) (Pi.single i 1) = _
  rw [hd.fderiv]
  simp [Pi.single_apply, coordPartial_def]

private noncomputable def densityAt (θ : Fin n → ℝ) : PosProbDensity μ :=
  posDensityOn E.nonempty_domain E.densityFun (fun _ _ _ ↦ Real.exp_pos _) (fun τ hτ ↦ by
    rcases E.local_exp_dom τ hτ with ⟨_, hU, _, B, hB, hdom⟩
    exact Integrable.mono' hB (Real.continuous_exp.comp_aestronglyMeasurable
      (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦
        (E.aestronglyMeasurable_stat r).const_mul (τ r)).add
        E.aestronglyMeasurable_carrier).sub aestronglyMeasurable_const)) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, densityFun, abs_of_pos (Real.exp_pos _)]
        exact (hdom τ (mem_of_mem_nhds hU) x).1)) E.integral_exp_eq_one θ

private theorem densityAt_eq {θ : Fin n → ℝ} (hθ : θ ∈ E.domain) (x : X) :
    E.densityAt θ x = E.densityFun θ x :=
  posDensityOn_eq _ _ _ _ _ hθ x

private theorem cp_log_densityAt {θ : Fin n → ℝ} (hθ : θ ∈ E.domain) (x : X) (i : Fin n) :
    coordPartial i (fun t ↦ Real.log (E.densityAt t x)) θ =
      E.sufficientStat x i - coordPartial i E.logPartition θ := by
  rw [coordPartial_congrOn E.isOpen_domain hθ i fun t ht ↦ by
      rw [E.densityAt_eq ht x, densityFun, Real.log_exp],
    E.coordPartial_exponent hθ x i]

private theorem cp_two_log_densityAt {θ : Fin n → ℝ} (hθ : θ ∈ E.domain) (x : X) (i j : Fin n) :
    coordPartial i (coordPartial j (fun t ↦ Real.log (E.densityAt t x))) θ =
      -coordPartial i (coordPartial j E.logPartition) θ := by
  rw [coordPartial_congrOn E.isOpen_domain hθ i fun t ht ↦ E.cp_log_densityAt ht x j,
    coordPartial_sub i (differentiableAt_const _) (((contDiffOn_coordPartial E.isOpen_domain
      E.contDiffOn_logPartition j).contDiffAt (E.isOpen_domain.mem_nhds hθ)).differentiableAt
      (by norm_num)), coordPartial_const, zero_sub]

/-- Embedded `ParametricDensityFamily` of an exponential family (`preprint.tex` L329–334). -/
@[nolint defsWithUnderscore]
noncomputable def toParametric : ParametricDensityFamily μ n where
  domain := E.domain; isOpen_domain := E.isOpen_domain; nonempty_domain := E.nonempty_domain
  density := E.densityAt
  contDiffOn_density x := (E.cdOn_eta x).exp.congr fun θ hθ ↦ by
    rw [E.densityAt_eq hθ x, densityFun]
  local_dom θ₀ hθ₀ := by
    rcases E.local_exp_dom θ₀ hθ₀ with ⟨U₁, hU₁, hU₁_sub, B₁, hB₁, hdom₁⟩
    obtain ⟨U₂, hU₂, hU₂_sub⟩ := Metric.mem_nhds_iff.1 hU₁
    obtain ⟨r, hr0, hr_sub, C, hC1, hcψ⟩ := coordPartial_three_bounds Metric.isOpen_ball
      (E.contDiffOn_logPartition.mono (hU₂_sub.trans hU₁_sub)) (Metric.mem_ball_self hU₂)
    refine ⟨Metric.ball θ₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr0,
      hr_sub.trans (hU₂_sub.trans hU₁_sub), fun x ↦ (24 * C ^ 3 + 6 * C ^ 2 * (n : ℝ)) * B₁ x,
      hB₁.const_mul _, fun ζ hζ ξ' hξ' x i j k ↦ ?_⟩
    have hζU := hU₂_sub (hr_sub hζ); have hζd := hU₁_sub hζU
    have hξ'd := hU₁_sub (hU₂_sub (hr_sub hξ'))
    have hpζ : 0 ≤ E.densityFun ζ x := (Real.exp_pos _).le
    have hB0 : 0 ≤ B₁ x := (hdom₁ ζ hζU x).1.trans' hpζ
    have hsub {τ : Fin n → ℝ} (hτ : τ ∈ Metric.ball θ₀ r) (a : Fin n) :
        |E.sufficientStat x a - coordPartial a E.logPartition τ| ≤
          C * (1 + |E.sufficientStat x a|) :=
      (abs_sub _ _).trans (by
        have ha := ((hcψ τ hτ).2.1 a).2
        nlinarith [abs_nonneg (E.sufficientStat x a), hC1])
    have hprod (a b : Fin n) :
        E.densityFun ζ x * (1 + |E.sufficientStat x a|) * (1 + |E.sufficientStat x b|) ≤ B₁ x :=
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))).trans
        (by simpa [densityFun] using (hdom₁ ζ hζU x).2 a b b)
    have hsing (a : Fin n) : E.densityFun ζ x * (1 + |E.sufficientStat x a|) ≤ B₁ x :=
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))).trans
        (hprod a a)
    have hC2 : C ≤ C ^ 2 := by nlinarith
    have hC3 : C ^ 2 ≤ C ^ 3 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [E.densityAt_eq hζd x, E.cp_log_densityAt hζd x i, E.cp_log_densityAt hζd x j,
        E.cp_log_densityAt hζd x k, abs_mul, abs_mul]
      have hm := mul_le_mul (mul_le_mul (hsub hζ i) (hsub hζ j) (abs_nonneg _) (by positivity))
        (hsub hζ k) (abs_nonneg _) (by positivity)
      calc E.densityFun ζ x * _ ≤ C ^ 3 * (E.densityFun ζ x * (1 + |E.sufficientStat x i|) *
            (1 + |E.sufficientStat x j|) * (1 + |E.sufficientStat x k|)) := by nlinarith
        _ ≤ C ^ 3 * B₁ x := mul_le_mul_of_nonneg_left
            (by simpa [densityFun] using (hdom₁ ζ hζU x).2 i j k) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
            nlinarith [mul_nonneg (by positivity : 0 ≤ 6 * C ^ 2) (Nat.cast_nonneg n)]) hB0
    · have hp1 : coordPartial k (fun t ↦ E.densityAt t x) ζ =
          E.densityFun ζ x * (E.sufficientStat x k - coordPartial k E.logPartition ζ) := by
        rw [coordPartial_congrOn E.isOpen_domain hζd k fun t ht ↦ E.densityAt_eq ht x]
        exact (coordPartial_exp k ((E.cdOn_eta x).contDiffAt (E.isOpen_domain.mem_nhds hζd)
          |>.differentiableAt (by norm_num))).trans (by
          rw [E.coordPartial_exponent hζd x k]; rfl)
      have hlog_sub : |Real.log (E.densityFun ζ x / E.densityFun ξ' x)| ≤
          2 * C + ∑ a : Fin n, 2 * C * (1 + |E.sufficientStat x a|) := by
        rw [densityFun, densityFun, Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp, show (∑ r, ζ r * E.sufficientStat x r + E.carrierLog x -
            E.logPartition ζ) - (∑ r, ξ' r * E.sufficientStat x r + E.carrierLog x -
            E.logPartition ξ') = (E.logPartition ξ' - E.logPartition ζ) +
            ∑ r, (ζ r - ξ' r) * E.sufficientStat x r by
            simp only [Finset.sum_sub_distrib, sub_mul]; ring]
        exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by
          linarith [(hcψ ζ hζ).1, (hcψ ξ' hξ').1])) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul]; exact mul_le_mul ((abs_sub _ _).trans
              (by linarith [(hcψ ζ hζ).2.1 a |>.1, (hcψ ξ' hξ').2.1 a |>.1]))
              (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (by positivity))))
      rw [E.densityAt_eq hζd x, E.densityAt_eq hξ'd x, hp1, abs_mul, abs_of_nonneg hpζ,
        E.cp_log_densityAt hξ'd x j, E.cp_two_log_densityAt hξ'd x i j, abs_neg]
      have hk1 : 1 ≤ C * (1 + |E.sufficientStat x k|) :=
        one_le_mul_of_one_le_of_one_le hC1 (le_add_of_nonneg_right (abs_nonneg _))
      have hleft : E.densityFun ζ x + E.densityFun ζ x *
          |E.sufficientStat x k - coordPartial k E.logPartition ζ| ≤
          2 * C * E.densityFun ζ x * (1 + |E.sufficientStat x k|) := by
        nlinarith [mul_le_mul_of_nonneg_left hk1 hpζ, mul_le_mul_of_nonneg_left (hsub hζ k) hpζ]
      have hright : 1 + |Real.log (E.densityFun ζ x / E.densityFun ξ' x)| +
          |E.sufficientStat x j - coordPartial j E.logPartition ξ'| +
          |coordPartial i (coordPartial j E.logPartition) ξ'| ≤
          (4 * C + C * (1 + |E.sufficientStat x j|)) +
            ∑ a : Fin n, 2 * C * (1 + |E.sufficientStat x a|) := by
        linarith [hlog_sub, hsub hξ' j, (hcψ ξ' hξ').2.2 i j]
      refine (mul_le_mul hleft hright (by positivity) (by positivity)).trans ?_
      rw [mul_add, mul_add _ (4 * C), Finset.mul_sum]
      have hterm (a : Fin n) : 2 * C * E.densityFun ζ x * (1 + |E.sufficientStat x k|) *
          (2 * C * (1 + |E.sufficientStat x a|)) ≤ 4 * C ^ 2 * B₁ x := by
        nlinarith [hprod k a, show (0 : ℝ) ≤ 4 * C ^ 2 by positivity]
      have hs3 : (∑ a : Fin n, 2 * C * E.densityFun ζ x * (1 + |E.sufficientStat x k|) *
          (2 * C * (1 + |E.sufficientStat x a|))) ≤ 4 * C ^ 2 * (n : ℝ) * B₁ x :=
        (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
      have hs1 : 2 * C * E.densityFun ζ x * (1 + |E.sufficientStat x k|) * (4 * C) ≤
          8 * C ^ 2 * B₁ x := by
        nlinarith [hsing k, show (0 : ℝ) ≤ 8 * C ^ 2 by positivity]
      have hs2 : 2 * C * E.densityFun ζ x * (1 + |E.sufficientStat x k|) *
          (C * (1 + |E.sufficientStat x j|)) ≤ 2 * C ^ 2 * B₁ x := by
        nlinarith [hprod k j, show (0 : ℝ) ≤ 2 * C ^ 2 by positivity]
      exact (by linarith : _ ≤ (10 * C ^ 2 + 4 * C ^ 2 * (n : ℝ)) * B₁ x).trans
        (mul_le_mul_of_nonneg_right
          (by nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * C ^ 2) (Nat.cast_nonneg n)]) hB0)

@[simp]
theorem toParametric_domain : E.toParametric.domain = E.domain := by
  rw [toParametric]

theorem toParametric_density {θ : Fin n → ℝ} (hθ : θ ∈ E.domain) (x : X) :
    E.toParametric.density θ x = E.densityFun θ x :=
  E.densityAt_eq hθ x

/-- Proposition 2.1 (`preprint.tex` L329–331): every exponential family is $\nabla^{(1)}$-flat.
-/
theorem isCoordAlphaFlat_one : E.toParametric.IsCoordAlphaFlat 1 := by
  rw [ParametricDensityFamily.isCoordAlphaFlat_iff]
  intro θ hθ i j k; rw [toParametric_domain] at hθ
  have h2 (x : X) : coordPartial i (coordPartial j (E.toParametric.logLikelihood x)) θ =
      -coordPartial i (coordPartial j E.logPartition) θ := by
    have h1 : ∀ τ ∈ E.domain, coordPartial j (E.toParametric.logLikelihood x) τ =
        coordPartial j (fun t ↦ Real.log (E.densityAt t x)) τ := fun τ hτ ↦
      coordPartial_congrOn E.isOpen_domain hτ j fun _ _ ↦ E.toParametric.logLikelihood_def x _
    rw [coordPartial_congrOn E.isOpen_domain hθ i h1, E.cp_two_log_densityAt hθ x i j]
  rw [ParametricDensityFamily.alphaChristoffel_one, ParametricDensityFamily.eChristoffel_def]
  simp_rw [h2, show ∀ x, E.toParametric.density θ x * (-coordPartial i (coordPartial j
      E.logPartition) θ) * coordPartial k (E.toParametric.logLikelihood x) θ = (-coordPartial i
      (coordPartial j E.logPartition) θ) * (E.toParametric.density θ x * coordPartial k
      (E.toParametric.logLikelihood x) θ) from fun _ ↦ by ring, integral_const_mul,
    E.toParametric.integral_density_mul_coordPartial_logLikelihood hθ k, mul_zero]

/-- For an exponential family, $\Gamma^{(-1)}_{ij,k}$ reduces to the third centered cumulant of
scores $\mathbb{E}_\theta[\partial_i \ell\, \partial_j \ell\, \partial_k \ell]$. -/
theorem mChristoffel_eq_score_triple {θ : Fin n → ℝ} (hθ : θ ∈ E.domain) (i j k : Fin n) :
    E.toParametric.mChristoffel θ i j k = ∫ x, E.toParametric.density θ x *
      coordPartial i (E.toParametric.logLikelihood x) θ *
      coordPartial j (E.toParametric.logLikelihood x) θ *
      coordPartial k (E.toParametric.logLikelihood x) θ ∂μ := by
  have he : E.toParametric.eChristoffel θ i j k = 0 := by
    simpa [ParametricDensityFamily.alphaChristoffel_one] using
      (E.toParametric.isCoordAlphaFlat_iff 1).mp E.isCoordAlphaFlat_one θ hθ i j k
  rw [ParametricDensityFamily.mChristoffel_def, show (fun x ↦ E.toParametric.density θ x *
      (coordPartial i (coordPartial j (E.toParametric.logLikelihood x)) θ +
        coordPartial i (E.toParametric.logLikelihood x) θ *
          coordPartial j (E.toParametric.logLikelihood x) θ) *
      coordPartial k (E.toParametric.logLikelihood x) θ) = fun x ↦ E.toParametric.density θ x *
        coordPartial i (coordPartial j (E.toParametric.logLikelihood x)) θ *
        coordPartial k (E.toParametric.logLikelihood x) θ + E.toParametric.density θ x *
        coordPartial i (E.toParametric.logLikelihood x) θ * coordPartial j
        (E.toParametric.logLikelihood x) θ * coordPartial k (E.toParametric.logLikelihood x) θ
      from funext fun _ ↦ by ring,
    integral_add (E.toParametric.integrable_density_mul_hess_mul_score hθ i j k)
      (E.toParametric.integrable_density_mul_score_triple hθ i j k),
    ← ParametricDensityFamily.eChristoffel_def, he, zero_add]

/-- Proposition 2.2 (`preprint.tex` L332–334): an exponential family is $\nabla^{(-1)}$-flat
iff it is $\nabla^{(0)}$-flat. -/
theorem isCoordAlphaFlat_neg_one_iff_zero :
    E.toParametric.IsCoordAlphaFlat (-1) ↔ E.toParametric.IsCoordAlphaFlat 0 := by
  have he : ∀ θ ∈ E.toParametric.domain, ∀ i j k, E.toParametric.eChristoffel θ i j k = 0 :=
    fun θ hθ i j k ↦ by
    simpa [ParametricDensityFamily.alphaChristoffel_one] using
      (E.toParametric.isCoordAlphaFlat_iff 1).mp E.isCoordAlphaFlat_one θ hθ i j k
  simp only [ParametricDensityFamily.isCoordAlphaFlat_iff,
    ParametricDensityFamily.alphaChristoffel_neg_one]
  refine ⟨fun h θ hθ i j k ↦ ?_, fun h θ hθ i j k ↦ ?_⟩
  · rw [E.toParametric.alphaChristoffel_zero hθ,
      E.toParametric.leviCivitaChristoffel_eq_midpoint hθ, h θ hθ i j k, he θ hθ i j k]
    norm_num
  · have h0 := h θ hθ i j k
    rw [E.toParametric.alphaChristoffel_zero hθ,
      E.toParametric.leviCivitaChristoffel_eq_midpoint hθ, he θ hθ i j k, add_zero] at h0
    linarith

end ExponentialDensityFamily

/-- Open probability simplex $\{\eta \in \mathbb{R}^n \mid \eta_i > 0,\ \sum_i \eta_i < 1\}$. -/
@[nolint defsWithUnderscore]
def openSimplex (n : ℕ) : Set (Fin n → ℝ) := {η | (∀ i, 0 < η i) ∧ ∑ i, η i < 1}

@[simp]
theorem mem_openSimplex_iff (n : ℕ) (η : Fin n → ℝ) :
    η ∈ openSimplex n ↔ (∀ i, 0 < η i) ∧ ∑ i, η i < 1 :=
  Iff.rfl

theorem isOpen_openSimplex (n : ℕ) : IsOpen (openSimplex n) := by
  have h1 : {η : Fin n → ℝ | ∀ i, 0 < η i} = ⋂ i : Fin n, {η | 0 < η i} := by ext; simp
  exact (h1 ▸ isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
    (continuous_apply i)).inter (isOpen_lt (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
      continuous_const)

theorem nonempty_openSimplex (n : ℕ) : (openSimplex n).Nonempty := by
  refine ⟨fun _ ↦ ((n : ℝ) + 1)⁻¹, fun _ ↦ by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith

/-- Mixture family $p_\eta(x) = (1 - \sum_r \eta_r) p_0(x) + \sum_r \eta_r p_{r+1}(x)$ over the
open simplex (`preprint.tex` L335–340). -/
@[ext] structure MixtureDensityFamily (μ : Measure X) (n : ℕ) where
  /-- Component positive probability densities $p_0, \dots, p_n \in \mathcal{P}(\mu)$. -/
  components : Fin (n + 1) → PosProbDensity μ

namespace MixtureDensityFamily

attribute [nolint defsWithUnderscore] MixtureDensityFamily.components

variable (M : MixtureDensityFamily μ n)

/-- Mixture density $p_\eta(x) = (1 - \sum_r \eta_r) p_0(x) + \sum_r \eta_r p_{r+1}(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def densityFun (η : Fin n → ℝ) (x : X) : ℝ :=
  (1 - ∑ r : Fin n, η r) * M.components 0 x + ∑ r : Fin n, η r * M.components r.succ x

theorem densityFun_def (η : Fin n → ℝ) (x : X) : M.densityFun η x =
    (1 - ∑ r : Fin n, η r) * M.components 0 x + ∑ r : Fin n, η r * M.components r.succ x := by
  rw [densityFun]

private theorem densityFun_pos {η : Fin n → ℝ} (hη : η ∈ openSimplex n) (x : X) :
    0 < M.densityFun η x :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hη.2) ((M.components 0).pos x))
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hη.1 r).le ((M.components r.succ).nonneg x))

private noncomputable def densityAt (η : Fin n → ℝ) : PosProbDensity μ :=
  posDensityOn (nonempty_openSimplex n) M.densityFun (fun _ hη x ↦ M.densityFun_pos hη x)
    (fun η _ ↦ ((M.components 0).integrable.const_mul _).add
      (integrable_finsetSum _ fun r _ ↦ (M.components r.succ).integrable.const_mul _))
    (fun η _ ↦ by
      have hi (r : Fin n) : Integrable (fun x ↦ η r * M.components r.succ x) μ :=
        (M.components r.succ).integrable.const_mul _
      simp only [densityFun]
      rw [integral_add ((M.components 0).integrable.const_mul _)
        (integrable_finsetSum _ fun r _ ↦ hi r), integral_const_mul,
        (M.components 0).integral_eq_one, integral_finsetSum _ fun r _ ↦ hi r]
      simp only [integral_const_mul, PosProbDensity.integral_eq_one, mul_one]
      ring) η

private theorem densityAt_eq {η : Fin n → ℝ} (hη : η ∈ openSimplex n) (x : X) :
    M.densityAt η x = M.densityFun η x :=
  posDensityOn_eq _ _ _ _ _ hη x

/-- Coordinate partial derivative $\partial_i p_\eta(x) = p_{i+1}(x) - p_0(x)$ of a mixture
density. -/
theorem coordPartial_densityFun (η : Fin n → ℝ) (x : X) (i : Fin n) :
    coordPartial i (fun τ ↦ M.densityFun τ x) η = M.components i.succ x - M.components 0 x := by
  have hd : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun τ : Fin n → ℝ ↦ τ r) η := fun r _ ↦ (projR n r).differentiableAt
  have hs : DifferentiableAt ℝ (fun τ : Fin n → ℝ ↦ ∑ r : Fin n, τ r) η :=
    DifferentiableAt.fun_sum hd
  have h1s : DifferentiableAt ℝ (fun τ : Fin n → ℝ ↦ 1 - ∑ r : Fin n, τ r) η :=
    (differentiableAt_const _).sub hs
  have h1 : DifferentiableAt ℝ (fun τ ↦ (1 - ∑ r : Fin n, τ r) * M.components 0 x) η :=
    h1s.mul_const _
  have h2 : DifferentiableAt ℝ (fun τ ↦ ∑ r : Fin n, τ r * M.components r.succ x) η :=
    DifferentiableAt.fun_sum fun r _ ↦ (hd r (Finset.mem_univ r)).mul_const _
  dsimp only [densityFun]
  rw [coordPartial_add i h1 h2, coordPartial_mul i h1s (differentiableAt_const _),
    coordPartial_const, mul_zero, add_zero, coordPartial_sub i (differentiableAt_const _) hs,
    coordPartial_const, zero_sub, coordPartial_sum _ i _ hd,
    coordPartial_sum _ i _ fun r hr ↦ (hd r hr).mul_const _]
  have hp (r : Fin n) : coordPartial i (fun τ : Fin n → ℝ ↦ τ r) η = if r = i then 1 else 0 := by
    have hL := (projR n r).hasFDerivAt (x := η)
    change coordPartial i (projR n r) η = _
    rw [coordPartial_def, hL.fderiv]
    simp [Pi.single_apply, eq_comm]
  have hp2 (r : Fin n) : coordPartial i (fun τ : Fin n → ℝ ↦ τ r * M.components r.succ x) η =
      if r = i then M.components r.succ x else 0 := by
    rw [coordPartial_mul i (hd r (Finset.mem_univ r)) (differentiableAt_const _),
      coordPartial_const, mul_zero, add_zero, hp r]
    split_ifs <;> simp
  simp [hp, hp2]
  ring

/-- Embedded `ParametricDensityFamily` of a mixture family (`preprint.tex` L335–340). -/
@[nolint defsWithUnderscore]
noncomputable def toParametric : ParametricDensityFamily μ n where
  domain := openSimplex n; isOpen_domain := isOpen_openSimplex n
  nonempty_domain := nonempty_openSimplex n; density := M.densityAt
  contDiffOn_density x := ((((contDiff_const.sub (ContDiff.sum fun r _ ↦
    contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) r)).mul contDiff_const).add (ContDiff.sum fun r _ ↦
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) r).mul contDiff_const)).contDiffOn).congr fun η hη ↦
    M.densityAt_eq hη x
  local_dom η₀ hη₀ := by
    let s : Finset ℝ :=
      insert ((1 - ∑ a : Fin n, η₀ a) / 2) (Finset.univ.image fun a ↦ η₀ a / 2)
    let c₀ : ℝ := min 1 (s.min' (Finset.insert_nonempty _ _))
    have hc₀ : 0 < c₀ := lt_min zero_lt_one ((Finset.lt_min'_iff _ _).2 fun y hy ↦ by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact div_pos (sub_pos.mpr hη₀.2) two_pos
      · rcases Finset.mem_image.1 hy with ⟨a, _, rfl⟩; exact half_pos (hη₀.1 a))
    have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
    let U : Set (Fin n → ℝ) := {τ | c₀ < 1 - ∑ a : Fin n, τ a ∧ ∀ a : Fin n, c₀ < τ a}
    have hUi : {τ : Fin n → ℝ | ∀ a, c₀ < τ a} = ⋂ a : Fin n, {τ | c₀ < τ a} := by ext; simp
    have hUo : IsOpen U := (isOpen_lt continuous_const (continuous_const.sub
      (continuous_finsetSum _ fun a _ ↦ continuous_apply a))).inter
      (hUi ▸ isOpen_iInter_of_finite fun a ↦ isOpen_lt continuous_const (continuous_apply a))
    have hη₀U : η₀ ∈ U := ⟨lt_of_le_of_lt ((min_le_right _ _).trans (Finset.min'_le _ _
      (Finset.mem_insert_self _ _))) (by linarith [hη₀.2]), fun a ↦ lt_of_le_of_lt
      ((min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ a))))) (half_lt_self (hη₀.1 a))⟩
    have hU_sub : U ⊆ openSimplex n := fun τ hτ ↦ ⟨fun a ↦ hc₀.trans (hτ.2 a),
      sub_pos.mp (hc₀.trans hτ.1)⟩
    let S_all (x : X) := M.components 0 x + ∑ a : Fin n, M.components a.succ x
    have hS_pos (x : X) : 0 < S_all x := add_pos_of_pos_of_nonneg ((M.components 0).pos x)
      (Finset.sum_nonneg fun (a : Fin n) _ ↦ (M.components a.succ).nonneg x)
    have hS_int : Integrable S_all μ := (M.components 0).integrable.add
      (integrable_finsetSum Finset.univ fun a _ ↦ (M.components a.succ).integrable)
    refine ⟨U, hUo, hη₀U, hU_sub, fun x ↦ max ((1 / c₀) ^ 3)
      (2 * (1 + |Real.log c₀| + 1 / c₀ + 1 / c₀ ^ 2)) * S_all x, hS_int.const_mul _,
      fun ζ hζ ξ' hξ' x i j k ↦ ?_⟩
    have hcomp_le (y : X) (a : Fin (n + 1)) : M.components a y ≤ S_all y :=
      Fin.cases (le_add_of_nonneg_right (Finset.sum_nonneg fun (b : Fin n) _ ↦
        (M.components b.succ).nonneg y)) (fun (b : Fin n) ↦ (Finset.single_le_sum (fun d _ ↦
        (M.components d.succ).nonneg y) (Finset.mem_univ b)).trans (le_add_of_nonneg_left
        ((M.components 0).nonneg y))) a
    have hbounds (τ : Fin n → ℝ) (hτ : τ ∈ U) (y : X) :
        c₀ * S_all y ≤ M.densityFun τ y ∧ M.densityFun τ y ≤ S_all y := by
      have hτd := hU_sub hτ; refine ⟨?_, ?_⟩
      · dsimp only [densityFun, S_all]; rw [mul_add, Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_right hτ.1.le ((M.components 0).nonneg y))
          (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hτ.2 a).le
            ((M.components a.succ).nonneg y))
      · dsimp only [densityFun, S_all]
        exact add_le_add (mul_le_of_le_one_left ((M.components 0).nonneg y)
          (sub_le_self _ (Finset.sum_nonneg fun a _ ↦ (hτd.1 a).le)))
          (Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_left ((M.components a.succ).nonneg y)
            ((Finset.single_le_sum (fun b _ ↦ (hτd.1 b).le) (Finset.mem_univ a)).trans
              hτd.2.le))
    have hcd_m (y : X) : ContDiffOn ℝ 3 (fun η ↦ M.densityFun η y) (openSimplex n) :=
      (((contDiff_const.sub (ContDiff.sum fun r _ ↦ contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) r)).mul
        contDiff_const).add (ContDiff.sum fun r _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) r).mul
        contDiff_const)).contDiffOn
    have hd1 (τ : Fin n → ℝ) (hτ : τ ∈ openSimplex n) (y : X) (a : Fin n) :
        coordPartial a (fun t ↦ M.densityAt t y) τ =
          M.components a.succ y - M.components 0 y := by
      rw [coordPartial_congrOn (isOpen_openSimplex n) hτ a fun t ht ↦ M.densityAt_eq ht y,
        M.coordPartial_densityFun τ y a]
    have hd1_abs (y : X) (a : Fin n) : |M.components a.succ y - M.components 0 y| ≤ S_all y :=
      abs_le.mpr ⟨by linarith [hcomp_le y 0, (M.components a.succ).nonneg y],
        by linarith [hcomp_le y a.succ, (M.components 0).nonneg y]⟩
    have hl1 (τ : Fin n → ℝ) (hτ : τ ∈ openSimplex n) (y : X) (a : Fin n) :
        coordPartial a (fun t ↦ Real.log (M.densityAt t y)) τ =
          (M.components a.succ y - M.components 0 y) / M.densityFun τ y := by
      have hm := (hcd_m y).congr (fun t ht ↦ M.densityAt_eq ht y)
      rw [coordPartial_log a ((hm.contDiffAt ((isOpen_openSimplex n).mem_nhds hτ)).differentiableAt
        (by norm_num)) (by rw [M.densityAt_eq hτ y]; exact (M.densityFun_pos hτ y).ne'),
        hd1 τ hτ y a, M.densityAt_eq hτ y]
    refine ParametricDensityFamily.localDom_of_uniformBounds (S := S_all) (c₁ := 1 / c₀)
      (c₂ := 1 / c₀ ^ 2) (c₃ := |Real.log c₀|) (fun y ↦ (hS_pos y).le) (by positivity)
      (fun τ hτ y ↦ by rw [M.densityAt_eq (hU_sub hτ) y]; exact (hbounds τ hτ y).2)
      (fun τ hτ y a ↦ by rw [hd1 τ (hU_sub hτ) y a]; exact hd1_abs y a)
      (fun τ hτ y a ↦ by
        rw [hl1 τ (hU_sub hτ) y a, abs_div, abs_of_pos (M.densityFun_pos (hU_sub hτ) y)]
        exact (div_le_div₀ (hS_pos y).le (hd1_abs y a) (mul_pos hc₀ (hS_pos y))
          (hbounds τ hτ y).1).trans_eq (by field_simp [(hS_pos y).ne']))
      (fun τ hτ y a b ↦ by
        have hτd := hU_sub hτ
        rw [coordPartial_congrOn (isOpen_openSimplex n) hτd a fun t ht ↦ hl1 t ht y b,
          coordPartial_const_div a _
          (((hcd_m y).contDiffAt ((isOpen_openSimplex n).mem_nhds hτd)).differentiableAt
            (by norm_num)) (M.densityFun_pos hτd y).ne', M.coordPartial_densityFun τ y a,
          abs_neg, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (M.densityFun_pos hτd y))]
        exact (div_le_div₀ (mul_nonneg (hS_pos y).le (hS_pos y).le) (mul_le_mul (hd1_abs y b)
          (hd1_abs y a) (abs_nonneg _) (hS_pos y).le) (sq_pos_of_pos (mul_pos hc₀ (hS_pos y)))
          (sq_le_sq' (by linarith [mul_nonneg hc₀.le (hS_pos y).le, (hbounds τ hτ y).1])
            (hbounds τ hτ y).1)).trans_eq (by field_simp [(hS_pos y).ne']))
      (fun ζ' hζ' ξ'' hξ'' y ↦ by
        have hζ'd := hU_sub hζ'; have hξ''d := hU_sub hξ''
        obtain ⟨hzl, hzu⟩ := hbounds ζ' hζ' y; obtain ⟨hxl, hxu⟩ := hbounds ξ'' hξ'' y
        rw [M.densityAt_eq hζ'd y, M.densityAt_eq hξ''d y, abs_le,
          abs_of_nonpos (Real.log_nonpos hc₀.le hc₀_le1), neg_neg]
        refine ⟨Real.log_le_log hc₀ ((le_div_iff₀ (M.densityFun_pos hξ''d y)).mpr
          ((mul_le_mul_of_nonneg_left hxu hc₀.le).trans hzl)), ?_⟩
        rw [← Real.log_inv]
        exact Real.log_le_log (div_pos (M.densityFun_pos hζ'd y) (M.densityFun_pos hξ''d y))
          ((div_le_iff₀ (M.densityFun_pos hξ''d y)).mpr (hzu.trans (by
            calc S_all y = c₀⁻¹ * (c₀ * S_all y) := by field_simp [hc₀.ne']
              _ ≤ c₀⁻¹ * M.densityFun ξ'' y := mul_le_mul_of_nonneg_left hxl (by positivity)))))
      hζ hξ' x i j k

@[simp]
theorem toParametric_domain : M.toParametric.domain = openSimplex n := by
  rw [toParametric]

theorem toParametric_density {η : Fin n → ℝ} (hη : η ∈ openSimplex n) (x : X) :
    M.toParametric.density η x = M.densityFun η x :=
  M.densityAt_eq hη x

/-- Proposition 2.3 (`preprint.tex` L335–337): every mixture family is $\nabla^{(-1)}$-flat. -/
theorem isCoordAlphaFlat_neg_one : M.toParametric.IsCoordAlphaFlat (-1) := by
  rw [ParametricDensityFamily.isCoordAlphaFlat_iff]
  intro η hη i j k; rw [toParametric_domain] at hη
  rw [ParametricDensityFamily.alphaChristoffel_neg_one,
    M.toParametric.mChristoffel_eq_density_second_deriv hη i j k]
  have hp2 (x : X) :
      coordPartial i (coordPartial j (fun ζ ↦ M.toParametric.density ζ x)) η = 0 := by
    rw [coordPartial_congrOn (isOpen_openSimplex n) hη i fun τ hτ ↦ by
      rw [coordPartial_congrOn (isOpen_openSimplex n) hτ j fun t ht ↦ M.toParametric_density ht x,
        M.coordPartial_densityFun τ x j], coordPartial_const]
  simp_rw [hp2, zero_mul, integral_zero]

/-- Proposition 2.4 (`preprint.tex` L338–340): a mixture family is $\nabla^{(1)}$-flat
iff it is $\nabla^{(0)}$-flat. -/
theorem isCoordAlphaFlat_one_iff_zero :
    M.toParametric.IsCoordAlphaFlat 1 ↔ M.toParametric.IsCoordAlphaFlat 0 := by
  have hm : ∀ η ∈ M.toParametric.domain, ∀ i j k, M.toParametric.mChristoffel η i j k = 0 :=
    fun η hη i j k ↦ by
    simpa [ParametricDensityFamily.alphaChristoffel_neg_one] using
      (M.toParametric.isCoordAlphaFlat_iff (-1)).mp M.isCoordAlphaFlat_neg_one η hη i j k
  simp only [ParametricDensityFamily.isCoordAlphaFlat_iff,
    ParametricDensityFamily.alphaChristoffel_one]
  refine ⟨fun h η hη i j k ↦ ?_, fun h η hη i j k ↦ ?_⟩
  · rw [M.toParametric.alphaChristoffel_zero hη,
      M.toParametric.leviCivitaChristoffel_eq_midpoint hη, h η hη i j k, hm η hη i j k]
    norm_num
  · have h0 := h η hη i j k
    rw [M.toParametric.alphaChristoffel_zero hη,
      M.toParametric.leviCivitaChristoffel_eq_midpoint hη, hm η hη i j k, zero_add] at h0
    linarith

end MixtureDensityFamily

end ExponentialAndMixtureFamilies

section ExponentialFamilyGeodesicSection4

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Exponential-family natural geodesic logarithmic interpolation (`preprint.tex` line 814). -/
theorem ExponentialDensityFamily.log_geodesic_eq (E : ExponentialDensityFamily μ n)
    {θ_p θ_q : Fin n → ℝ} (hp : θ_p ∈ E.domain) (hq : θ_q ∈ E.domain)
    {lam : ℝ} (hlam : ((1 - lam) • θ_p + lam • θ_q) ∈ E.domain) (x : X) :
    Real.log (E.toParametric.density ((1 - lam) • θ_p + lam • θ_q) x) =
      (1 - lam) * Real.log (E.toParametric.density θ_p x) +
        lam * Real.log (E.toParametric.density θ_q x) -
        (E.logPartition ((1 - lam) • θ_p + lam • θ_q) -
          (1 - lam) * E.logPartition θ_p - lam * E.logPartition θ_q) := by
  rw [E.toParametric_density hlam x, E.toParametric_density hp x, E.toParametric_density hq x,
    ExponentialDensityFamily.densityFun, ExponentialDensityFamily.densityFun,
    ExponentialDensityFamily.densityFun, Real.log_exp, Real.log_exp, Real.log_exp]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- Exponential-family natural geodesic $f$-interpolation identity (`preprint.tex` lines 817–820).
-/
theorem ExponentialDensityFamily.density_geodesic_eq_fInterp (E : ExponentialDensityFamily μ n)
    {θ_p θ_q : Fin n → ℝ} (hp : θ_p ∈ E.domain) (hq : θ_q ∈ E.domain)
    {lam : ℝ} (hlam : ((1 - lam) • θ_p + lam • θ_q) ∈ E.domain) (x : X) :
    E.toParametric.density ((1 - lam) • θ_p + lam • θ_q) x =
      Real.exp (-(E.logPartition ((1 - lam) • θ_p + lam • θ_q) -
          (1 - lam) * E.logPartition θ_p - lam * E.logPartition θ_q)) *
        fInterp lam 1 (E.toParametric.density θ_p x) (E.toParametric.density θ_q x) := by
  rw [fInterp_one, ← Real.exp_add, ← Real.exp_log ((E.toParametric.density _).pos x),
    E.log_geodesic_eq hp hq hlam x]
  congr 1
  ring

/-- Section 4 reduction $D_{\mathrm{GS}}^{(1,\lambda)}[p_{\theta_p} \Vert p_{\theta_q}] =
\lambda D_{\mathrm{KL}}[p_{\theta_p} \Vert p_{\theta_q}]$ (`preprint.tex` lines 825–833). -/
theorem ExponentialDensityFamily.alphaGeodesicSkewDiv_one_geodesic
    (E : ExponentialDensityFamily μ n) (θ_p θ_q : Fin n → ℝ) (lam : ℝ) :
    alphaGeodesicSkewDiv 1 lam (E.toParametric.density θ_p) (E.toParametric.density θ_q) =
      lam * klIntegral μ (E.toParametric.density θ_p) (E.toParametric.density θ_q) :=
  alphaGeodesicSkewDiv_one_left lam (E.toParametric.density θ_p) (E.toParametric.density θ_q)

end ExponentialFamilyGeodesicSection4

end Papers.arxiv_2103_17060
