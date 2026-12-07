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

public import Papers.arxiv_2103_17060.GeodesicSkew
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Statistical Manifolds, Fisher–Rao Metric, and $\alpha$-Connections

Formalization of the parametric statistical manifold definitions, Fisher–Rao metric, Christoffel
symbols, Levi-Civita connection $\nabla^{(0)}$, exponential connection $\nabla^{(1)}$, mixture
connection $\nabla^{(-1)}$, and $\alpha$-connections $\nabla^{(\alpha)}$ (`preprint.tex`
lines 248–387, Definitions 2.2–2.6 and Propositions 2.5–2.6) of Kimura and Hino,
*$\alpha$-Geodesical Skew Divergence*, `arXiv:2103.17060v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_17060.coordPartial`: coordinate partial derivatives $\partial_i$ on
  $\mathbb{R}^n$ with parametric differentiation under the integral sign (`coordPartial_integral`).
- `Papers.arxiv_2103_17060.ParametricDensityFamily`: smooth parametric statistical model
  $\mathcal{S} = \{p_\xi \in \mathcal{P}(\mu) \mid \xi \in \Xi\}$ over an open nonempty domain
  $\Xi \subseteq \mathbb{R}^n$, with `ParametricDensityFamily.ofFintype` and `logLikelihood`.
- `Papers.arxiv_2103_17060.ParametricDensityFamily.fisherMetricComp`,
  `Papers.arxiv_2103_17060.ParametricDensityFamily.fisherMetricBilin`,
  `Papers.arxiv_2103_17060.ParametricDensityFamily.scoreOp`: Fisher–Rao metric tensor and
  canonical bridge (`fisherMatrix_scoreOp_eq`, `fisherBilin_scoreOp_eq`) to
  `InformationTheory.fisherMatrix` and `InformationTheory.fisherBilin`.
- `Papers.arxiv_2103_17060.ParametricDensityFamily.christoffelSymbols`,
  `Papers.arxiv_2103_17060.ParametricDensityFamily.leviCivitaChristoffel`,
  `Papers.arxiv_2103_17060.ParametricDensityFamily.eChristoffel`,
  `Papers.arxiv_2103_17060.ParametricDensityFamily.mChristoffel`,
  `Papers.arxiv_2103_17060.ParametricDensityFamily.alphaChristoffel`,
  `Papers.arxiv_2103_17060.ParametricDensityFamily.IsCoordAlphaFlat`: Christoffel coefficients
  for $\nabla^{(0)}, \nabla^{(1)}, \nabla^{(-1)}, \nabla^{(\alpha)}$, metric compatibility, the
  midpoint identity (Proposition 2.5), expectation formula (Proposition 2.6), and coordinate
  $\nabla^{(\alpha)}$-flatness.

## Source correspondence

- `preprint.tex` lines 249–265: statistical model $\mathcal{S}$ and log-likelihood
  $\ell_x(\xi) = \ln p_\xi(x)$.
- `preprint.tex` lines 267–326: Christoffel symbols, Fisher metric compatibility (eq. 295), and
  Levi-Civita, $\nabla^{(1)}$, and $\nabla^{(-1)}$ connection coefficients.
- `preprint.tex` lines 341–386: Propositions 2.5 and 2.6 and Definition 2.6.

## Formalization Notes

None.
-/

public section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2103_17060

section CoordPartial

variable {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {ξ : Fin n → ℝ}

private abbrev projR (n : ℕ) (r : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r

/-- Coordinate partial derivative $\partial_i f(\xi) = Df(\xi)(e_i)$ on $\mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def coordPartial {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) : ℝ :=
  fderiv ℝ f ξ (Pi.single i 1)

theorem coordPartial_def (i : Fin n) (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    coordPartial i f ξ = fderiv ℝ f ξ (Pi.single i 1) := by
  rw [coordPartial]

@[simp]
theorem coordPartial_const (i : Fin n) (c : ℝ) (ξ : Fin n → ℝ) :
    coordPartial i (fun _ ↦ c) ξ = 0 := by
  simp [coordPartial]

theorem coordPartial_congr (i : Fin n) (h : f =ᶠ[𝓝 ξ] g) :
    coordPartial i f ξ = coordPartial i g ξ := by
  simp [coordPartial, h.fderiv_eq]

/-- Equality of coordinate partial derivatives when functions agree on an open neighborhood. -/
theorem coordPartial_congrOn {s : Set (Fin n → ℝ)} (hs : IsOpen s) (hξ : ξ ∈ s) (i : Fin n)
    (h : ∀ τ ∈ s, f τ = g τ) : coordPartial i f ξ = coordPartial i g ξ :=
  coordPartial_congr i (Eventually.mono (hs.mem_nhds hξ) h)

theorem coordPartial_neg (i : Fin n) (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    coordPartial i (fun ζ ↦ -f ζ) ξ = -coordPartial i f ξ := by
  simp [coordPartial, fderiv_fun_neg]

theorem coordPartial_add (i : Fin n) (hf : DifferentiableAt ℝ f ξ)
    (hg : DifferentiableAt ℝ g ξ) :
    coordPartial i (fun ζ ↦ f ζ + g ζ) ξ = coordPartial i f ξ + coordPartial i g ξ := by
  simp [coordPartial, fderiv_fun_add hf hg]

theorem coordPartial_sub (i : Fin n) (hf : DifferentiableAt ℝ f ξ)
    (hg : DifferentiableAt ℝ g ξ) :
    coordPartial i (fun ζ ↦ f ζ - g ζ) ξ = coordPartial i f ξ - coordPartial i g ξ := by
  simp [coordPartial, fderiv_fun_sub hf hg]

theorem coordPartial_mul (i : Fin n) (hf : DifferentiableAt ℝ f ξ)
    (hg : DifferentiableAt ℝ g ξ) : coordPartial i (fun ζ ↦ f ζ * g ζ) ξ =
      coordPartial i f ξ * g ξ + f ξ * coordPartial i g ξ := by
  simp only [coordPartial, fderiv_fun_mul hf hg, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem coordPartial_const_mul (i : Fin n) (c : ℝ) (hf : DifferentiableAt ℝ f ξ) :
    coordPartial i (fun ζ ↦ c * f ζ) ξ = c * coordPartial i f ξ := by
  simp [coordPartial, fderiv_const_mul hf]

theorem coordPartial_const_div (i : Fin n) (c : ℝ) (hf : DifferentiableAt ℝ f ξ)
    (hx : f ξ ≠ 0) :
    coordPartial i (fun ζ ↦ c / f ζ) ξ = -(c * coordPartial i f ξ / f ξ ^ 2) := by
  have h := ((hasDerivAt_inv hx).comp_hasFDerivAt ξ hf.hasFDerivAt).const_mul c
  rw [coordPartial, show (fun ζ ↦ c / f ζ) = fun ζ ↦ c * ((fun y ↦ y⁻¹) ∘ f) ζ from
    funext fun _ ↦ div_eq_mul_inv _ _, h.fderiv]
  simp [coordPartial]
  ring

theorem coordPartial_sum {ι : Type*} (s : Finset ι) (i : Fin n) (F : ι → (Fin n → ℝ) → ℝ)
    (hF : ∀ r ∈ s, DifferentiableAt ℝ (F r) ξ) :
    coordPartial i (fun ζ ↦ ∑ r ∈ s, F r ζ) ξ = ∑ r ∈ s, coordPartial i (F r) ξ := by
  simp [coordPartial, fderiv_fun_sum hF]

theorem coordPartial_log (i : Fin n) (hf : DifferentiableAt ℝ f ξ) (hx : f ξ ≠ 0) :
    coordPartial i (fun ζ ↦ Real.log (f ζ)) ξ = coordPartial i f ξ / f ξ := by
  have h := ((Real.hasDerivAt_log hx).comp_hasFDerivAt ξ hf.hasFDerivAt).fderiv
  change fderiv ℝ (Real.log ∘ f) ξ (Pi.single i 1) = _
  rw [coordPartial, h]
  simp [div_eq_inv_mul]

theorem coordPartial_exp (i : Fin n) (hf : DifferentiableAt ℝ f ξ) :
    coordPartial i (fun ζ ↦ Real.exp (f ζ)) ξ = Real.exp (f ξ) * coordPartial i f ξ := by
  have h := ((Real.hasDerivAt_exp (f ξ)).comp_hasFDerivAt ξ hf.hasFDerivAt).fderiv
  change fderiv ℝ (Real.exp ∘ f) ξ (Pi.single i 1) = _
  rw [coordPartial, h]
  simp

/-- Symmetry of mixed second coordinate partial derivatives for $C^2$ functions on $\mathbb{R}^n$.
-/
theorem coordPartial_comm (i j : Fin n) (hf : ContDiffAt ℝ 2 f ξ) :
    coordPartial i (coordPartial j f) ξ = coordPartial j (coordPartial i f) ξ := by
  have h2 (a b : Fin n) : coordPartial a (coordPartial b f) ξ =
      fderiv ℝ (fderiv ℝ f) ξ (Pi.single a 1) (Pi.single b 1) := by
    have hc := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) ξ)
    change fderiv ℝ (fun ζ ↦ fderiv ℝ f ζ (Pi.single b 1)) ξ (Pi.single a 1) = _
    rw [hc.fderiv]
    simp
  rw [h2 i j, h2 j i, (hf.isSymmSndFDerivAt (by norm_num)).eq]

/-- Coordinate partial derivatives reduce $C^{m+1}$ regularity on an open set to $C^m$. -/
theorem contDiffOn_coordPartial {m : ℕ} {s : Set (Fin n → ℝ)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f s) (i : Fin n) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (coordPartial i f) s :=
  (hf.fderiv_of_isOpen hs (by norm_cast)).clm_apply contDiffOn_const

/-- Coordinate partial derivatives of measurable families of differentiable functions are
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_coordPartial {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : (Fin n → ℝ) → X → ℝ} {ξ₀ : Fin n → ℝ}
    (hF : ∀ᶠ ξ in 𝓝 ξ₀, AEStronglyMeasurable (F ξ) μ)
    (hd : ∀ x, DifferentiableAt ℝ (F · x) ξ₀) (i : Fin n) :
    AEStronglyMeasurable (fun x ↦ coordPartial i (F · x) ξ₀) μ := by
  have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (.of_forall fun k ↦ (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹).ne')
  have hseq :
      Tendsto (fun k : ℕ ↦ ξ₀ + ((k : ℝ) + 1)⁻¹ • Pi.single i (1 : ℝ)) atTop (𝓝 ξ₀) := by
    simpa using (tendsto_const_nhds (x := ξ₀)).add
      ((tendsto_nhdsWithin_iff.1 ht).1.smul (tendsto_const_nhds (x := Pi.single i (1 : ℝ))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq.eventually hF)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ ((hN (k + N)
    (Nat.le_add_left _ _)).sub hF.self_of_nhds).const_mul ((k + N : ℕ) + 1 : ℝ))
    (.of_forall fun x ↦ ?_)
  have hd0 : HasDerivAt (fun t : ℝ ↦ ξ₀ + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add ξ₀
  have hl : HasDerivAt (fun t : ℝ ↦ F (ξ₀ + t • Pi.single i 1) x)
      (coordPartial i (F · x) ξ₀) 0 := by
    simpa [Function.comp_def, coordPartial] using ((by simpa using (hd x).hasFDerivAt :
      HasFDerivAt (fun ζ ↦ F ζ x) (fderiv ℝ (F · x) ξ₀) (ξ₀ + (0 : ℝ) • Pi.single i 1)
      ).comp_hasDerivAt 0 hd0)
  simpa [Function.comp_def, slope, inv_inv, Nat.cast_add] using
    hl.tendsto_slope_zero.comp (ht.comp (tendsto_add_atTop_nat N))

/-- Parametric differentiation under the integral sign for coordinate partial derivatives under an
integrable dominating bound on an open neighborhood $U$. -/
theorem coordPartial_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : (Fin n → ℝ) → X → ℝ} {F' : (Fin n → ℝ) → Fin n → X → ℝ} {U : Set (Fin n → ℝ)}
    {ξ₀ : Fin n → ℝ} {B : X → ℝ} (hUo : IsOpen U) (hξ₀ : ξ₀ ∈ U)
    (hFm : ∀ ξ ∈ U, AEStronglyMeasurable (F ξ) μ) (hB : Integrable B μ)
    (hF0 : ∀ x, |F ξ₀ x| ≤ B x) (hd : ∀ x, ∀ ξ ∈ U, DifferentiableAt ℝ (F · x) ξ)
    (heq : ∀ x, ∀ ξ ∈ U, ∀ m : Fin n, coordPartial m (F · x) ξ = F' ξ m x)
    (hb : ∀ x, ∀ ξ ∈ U, ∀ m : Fin n, |F' ξ m x| ≤ B x) (i : Fin n) :
    coordPartial i (fun ξ ↦ ∫ x, F ξ x ∂μ) ξ₀ = ∫ x, F' ξ₀ i x ∂μ := by
  have hLv (x : X) (ξ v : Fin n → ℝ) :
      fderiv ℝ (F · x) ξ v = ∑ j : Fin n, v j * coordPartial j (F · x) ξ := by
    conv_lhs => rw [show v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) from by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, coordPartial]
  have hF'm : AEStronglyMeasurable (fun x ↦ fderiv ℝ (F · x) ξ₀) μ := by
    rw [show (fun x ↦ fderiv ℝ (F · x) ξ₀) = fun x ↦ ∑ j : Fin n,
        (coordPartial j (F · x) ξ₀ • projR n j : (Fin n → ℝ) →L[ℝ] ℝ) from funext fun x ↦ by
      ext v; rw [hLv x ξ₀ v]; simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (aestronglyMeasurable_coordPartial (Eventually.mono (hUo.mem_nhds hξ₀) hFm)
        (fun x ↦ hd x ξ₀ hξ₀) j).smul_const _
  have hnl (x : X) (ξ : Fin n → ℝ) (hξ : ξ ∈ U) : ‖fderiv ℝ (F · x) ξ‖ ≤ (n : ℝ) * B x := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n)
      ((abs_nonneg _).trans (hb x ξ hξ i))) fun v ↦ ?_
    rw [Real.norm_eq_abs, hLv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ : Fin n ↦
      ‖v‖ * B x) fun j _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    rw [abs_mul, heq x ξ hξ j]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (hb x ξ hξ j)
      (abs_nonneg _) (norm_nonneg _)
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun ξ x ↦ fderiv ℝ (F · x) ξ)
    (bound := fun x ↦ (n : ℝ) * B x) (hUo.mem_nhds hξ₀) (Eventually.mono (hUo.mem_nhds hξ₀) hFm)
    (Integrable.mono' hB (hFm ξ₀ hξ₀) (.of_forall hF0)) hF'm (.of_forall hnl)
    (hB.const_mul n) (.of_forall fun x ξ hξ ↦ (hd x ξ hξ).hasFDerivAt)
  rw [coordPartial, hfd.fderiv, ContinuousLinearMap.integral_apply (Integrable.mono'
    (hB.const_mul n) hF'm (.of_forall fun x ↦ hnl x ξ₀ hξ₀))]
  exact integral_congr_ae (.of_forall fun x ↦ heq x ξ₀ hξ₀ i)

private theorem fin_ball_bound {ι : Type*} [Finite ι] {s : Set (Fin n → ℝ)} (hs : IsOpen s)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ s) {F : ι → (Fin n → ℝ) → ℝ} (hF : ∀ a, ContinuousOn (F a) s) :
    ∃ r > 0, Metric.ball ξ₀ r ⊆ s ∧ ∃ C ≥ (1 : ℝ), ∀ τ ∈ Metric.ball ξ₀ r, ∀ a, |F a τ| ≤ C := by
  have := Fintype.ofFinite ι
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.1 hs ξ₀ hξ₀
  have hK : Metric.closedBall ξ₀ (r / 2) ⊆ s := fun _ hτ ↦
    hr ((Metric.mem_closedBall.1 hτ).trans_lt (half_lt_self hr0))
  obtain ⟨M, hM⟩ := (isCompact_closedBall ξ₀ (r / 2)).bddAbove_image
    ((continuousOn_finsetSum _ fun a _ ↦ (hF a).abs).mono hK)
  exact ⟨r / 2, half_pos hr0, Metric.ball_subset_closedBall.trans hK, max M 1, le_max_right _ _,
    fun τ hτ a ↦ (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
      ((hM ⟨τ, Metric.ball_subset_closedBall hτ, rfl⟩).trans (le_max_left _ _))⟩

/-- Local uniform $C^3$-ball bounds on a function, its coordinates, and its first and second
coordinate partial derivatives. -/
theorem coordPartial_three_bounds {s : Set (Fin n → ℝ)} (hs : IsOpen s) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 3 f s) {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ s) :
    ∃ r > 0, Metric.ball ξ₀ r ⊆ s ∧ ∃ C ≥ (1 : ℝ), ∀ τ ∈ Metric.ball ξ₀ r, |f τ| ≤ C ∧
      (∀ a, |τ a| ≤ C ∧ |coordPartial a f τ| ≤ C) ∧
      ∀ a b, |coordPartial a (coordPartial b f) τ| ≤ C := by
  let F : Option (Fin n ⊕ Fin n ⊕ (Fin n × Fin n)) → (Fin n → ℝ) → ℝ
    | none => f | some (.inl a) => fun τ ↦ τ a
    | some (.inr (.inl a)) => coordPartial a f
    | some (.inr (.inr (a, b))) => coordPartial a (coordPartial b f)
  have hF : ∀ u, ContinuousOn (F u) s
    | none => hf.continuousOn | some (.inl a) => (continuous_apply a).continuousOn
    | some (.inr (.inl a)) => (contDiffOn_coordPartial hs hf a).continuousOn
    | some (.inr (.inr (a, b))) =>
        (contDiffOn_coordPartial hs (contDiffOn_coordPartial hs hf b) a).continuousOn
  obtain ⟨r, hr0, hr, C, hC, hb⟩ := fin_ball_bound hs hξ₀ hF
  exact ⟨r, hr0, hr, C, hC, fun τ hτ ↦ ⟨hb τ hτ none, fun a ↦ ⟨hb τ hτ (some (.inl a)),
    hb τ hτ (some (.inr (.inl a)))⟩, fun a b ↦ hb τ hτ (some (.inr (.inr (a, b))))⟩⟩

end CoordPartial

section ParametricFamily

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Smooth parametric family $\mathcal{S} = \{p_\xi \in \mathcal{P}(\mu) \mid \xi \in \Xi\}$
over an open nonempty domain $\Xi \subseteq \mathbb{R}^n$ (`preprint.tex` L249–265). -/
@[ext] structure ParametricDensityFamily (μ : Measure X) (n : ℕ) where
  /-- Open parameter domain $\Xi \subseteq \mathbb{R}^n$. -/
  domain : Set (Fin n → ℝ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Nonemptiness of `domain`. -/
  nonempty_domain : domain.Nonempty
  /-- Smoothly parameterized strictly positive densities $p_\xi \in \mathcal{P}(\mu)$. -/
  density : (Fin n → ℝ) → PosProbDensity μ
  /-- Pointwise $C^3$-regularity of $\xi \mapsto p_\xi(x)$ on `domain`. -/
  contDiffOn_density : ∀ x, ContDiffOn ℝ 3 (fun ξ ↦ density ξ x) domain
  /-- Local integrable domination on `domain` for differentiation under the integral sign. -/
  local_dom : ∀ ξ₀ ∈ domain, ∃ U, IsOpen U ∧ ξ₀ ∈ U ∧ U ⊆ domain ∧ ∃ B : X → ℝ, Integrable B μ ∧
    ∀ ζ ∈ U, ∀ ξ' ∈ U, ∀ x, ∀ i j k : Fin n,
      density ζ x * |coordPartial i (fun τ ↦ Real.log (density τ x)) ζ *
        coordPartial j (fun τ ↦ Real.log (density τ x)) ζ *
        coordPartial k (fun τ ↦ Real.log (density τ x)) ζ| ≤ B x ∧
      (density ζ x + |coordPartial k (fun τ ↦ density τ x) ζ|) *
        (1 + |Real.log (density ζ x / density ξ' x)| +
          |coordPartial j (fun τ ↦ Real.log (density τ x)) ξ'| +
          |coordPartial i (coordPartial j (fun τ ↦ Real.log (density τ x))) ξ'|) ≤ B x

namespace ParametricDensityFamily

attribute [nolint defsWithUnderscore]
  ParametricDensityFamily.domain
  ParametricDensityFamily.density

/-- Derive the local domination bounds of `ParametricDensityFamily` from uniform bounds on
`density`, its first coordinate partials, and first/second derivatives and ratios of $\log p$. -/
theorem localDom_of_uniformBounds {density : (Fin n → ℝ) → PosProbDensity μ} {U : Set (Fin n → ℝ)}
    {S : X → ℝ} {c₁ c₂ c₃ : ℝ} (hS : ∀ x, 0 ≤ S x) (hc₁ : 0 ≤ c₁)
    (hp : ∀ τ ∈ U, ∀ x, density τ x ≤ S x)
    (hdp : ∀ τ ∈ U, ∀ x k, |coordPartial k (fun t ↦ density t x) τ| ≤ S x)
    (hl1 : ∀ τ ∈ U, ∀ x j, |coordPartial j (fun t ↦ Real.log (density t x)) τ| ≤ c₁)
    (hl2 : ∀ τ ∈ U, ∀ x i j,
      |coordPartial i (coordPartial j (fun t ↦ Real.log (density t x))) τ| ≤ c₂)
    (hdiv : ∀ ζ ∈ U, ∀ ξ' ∈ U, ∀ x, |Real.log (density ζ x / density ξ' x)| ≤ c₃)
    {ζ ξ' : Fin n → ℝ} (hζ : ζ ∈ U) (hξ' : ξ' ∈ U) (x : X) (i j k : Fin n) :
    density ζ x * |coordPartial i (fun τ ↦ Real.log (density τ x)) ζ *
      coordPartial j (fun τ ↦ Real.log (density τ x)) ζ *
      coordPartial k (fun τ ↦ Real.log (density τ x)) ζ| ≤
      max (c₁ ^ 3) (2 * (1 + c₃ + c₁ + c₂)) * S x ∧
    (density ζ x + |coordPartial k (fun τ ↦ density τ x) ζ|) *
      (1 + |Real.log (density ζ x / density ξ' x)| +
        |coordPartial j (fun τ ↦ Real.log (density τ x)) ξ'| +
        |coordPartial i (coordPartial j (fun τ ↦ Real.log (density τ x))) ξ'|) ≤
      max (c₁ ^ 3) (2 * (1 + c₃ + c₁ + c₂)) * S x := by
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_mul]
    have hm := mul_le_mul (mul_le_mul (hl1 ζ hζ x i) (hl1 ζ hζ x j) (abs_nonneg _) hc₁)
      (hl1 ζ hζ x k) (abs_nonneg _) (by positivity)
    rw [show c₁ * c₁ * c₁ = c₁ ^ 3 by ring] at hm
    exact (mul_le_mul (hp ζ hζ x) hm (by positivity) (hS x)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hS x))
  · have hc₂ : 0 ≤ c₂ := (abs_nonneg _).trans (hl2 ξ' hξ' x i j)
    have hc₃ : 0 ≤ c₃ := (abs_nonneg _).trans (hdiv ζ hζ ξ' hξ' x)
    have hrhs : 1 + |Real.log (density ζ x / density ξ' x)| +
        |coordPartial j (fun τ ↦ Real.log (density τ x)) ξ'| +
        |coordPartial i (coordPartial j (fun τ ↦ Real.log (density τ x))) ξ'| ≤
        1 + c₃ + c₁ + c₂ := by
      linarith [hdiv ζ hζ ξ' hξ' x, hl1 ξ' hξ' x j, hl2 ξ' hξ' x i j]
    refine (mul_le_mul (add_le_add (hp ζ hζ x) (hdp ζ hζ x k)) hrhs
      (by positivity) (by linarith [hS x])).trans ?_
    rw [show (S x + S x) * (1 + c₃ + c₁ + c₂) = 2 * (1 + c₃ + c₁ + c₂) * S x by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hS x)

/-- Build a `ParametricDensityFamily` on any finite sample space under a finite measure. -/
@[nolint defsWithUnderscore]
noncomputable def ofFintype [Fintype X] {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ}
    (domain : Set (Fin n → ℝ)) (isOpen_domain : IsOpen domain)
    (nonempty_domain : domain.Nonempty) (density : (Fin n → ℝ) → PosProbDensity μ)
    (contDiffOn_density : ∀ x, ContDiffOn ℝ 3 (fun ξ ↦ density ξ x) domain) :
    ParametricDensityFamily μ n where
  domain := domain; isOpen_domain := isOpen_domain; nonempty_domain := nonempty_domain
  density := density; contDiffOn_density := contDiffOn_density
  local_dom ξ₀ hξ₀ := by
    let logL (x : X) (τ : Fin n → ℝ) := Real.log (density τ x)
    let F : X ⊕ X ⊕ (X × Fin n) ⊕ (X × Fin n) ⊕ (X × Fin n × Fin n) → (Fin n → ℝ) → ℝ
      | .inl x => fun τ ↦ density τ x | .inr (.inl x) => logL x
      | .inr (.inr (.inl (x, a))) => coordPartial a (fun t ↦ density t x)
      | .inr (.inr (.inr (.inl (x, a)))) => coordPartial a (logL x)
      | .inr (.inr (.inr (.inr (x, a, b)))) => coordPartial a (coordPartial b (logL x))
    have hcd (x : X) : ContDiffOn ℝ 3 (logL x) domain :=
      (contDiffOn_density x).log fun τ _ ↦ (density τ).ne_zero x
    have hF : ∀ u, ContinuousOn (F u) domain
      | .inl x => (contDiffOn_density x).continuousOn
      | .inr (.inl x) => (contDiffOn_density x).continuousOn.log fun τ _ ↦ (density τ).ne_zero x
      | .inr (.inr (.inl (x, a))) =>
          (contDiffOn_coordPartial isOpen_domain (contDiffOn_density x) a).continuousOn
      | .inr (.inr (.inr (.inl (x, a)))) =>
          (contDiffOn_coordPartial isOpen_domain (hcd x) a).continuousOn
      | .inr (.inr (.inr (.inr (x, a, b)))) =>
          (contDiffOn_coordPartial isOpen_domain
            (contDiffOn_coordPartial isOpen_domain (hcd x) b) a).continuousOn
    obtain ⟨r, hr0, hr_sub, C, hC, hb⟩ := fin_ball_bound isOpen_domain hξ₀ hF
    refine ⟨Metric.ball ξ₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr0, hr_sub,
      fun _ ↦ max (C ^ 3) (2 * (1 + 2 * C + C + C)) * C, integrable_const _,
      fun ζ hζ ξ' hξ' x i j k ↦ localDom_of_uniformBounds (S := fun _ ↦ C) (c₁ := C) (c₂ := C)
        (c₃ := 2 * C) (fun _ ↦ by linarith) (by linarith)
        (fun τ hτ y ↦ (le_abs_self _).trans (hb τ hτ (.inl y)))
        (fun τ hτ y a ↦ hb τ hτ (.inr (.inr (.inl (y, a)))))
        (fun τ hτ y a ↦ hb τ hτ (.inr (.inr (.inr (.inl (y, a))))))
        (fun τ hτ y a b ↦ hb τ hτ (.inr (.inr (.inr (.inr (y, a, b))))))
        (fun ζ' hζ' ξ'' hξ'' y ↦ by
          have h1 := hb ζ' hζ' (.inr (.inl y)); have h2 := hb ξ'' hξ'' (.inr (.inl y))
          dsimp only [F, logL] at h1 h2
          rw [Real.log_div ((density ζ').ne_zero y) ((density ξ'').ne_zero y)]
          exact (abs_sub _ _).trans (by linarith)) hζ hξ' x i j k⟩

section

variable (S : ParametricDensityFamily μ n)

/-- Log-likelihood $\ell_x(\xi) = \ln p_\xi(x)$ (`preprint.tex` line 263). -/
@[nolint defsWithUnderscore]
noncomputable def logLikelihood (x : X) (ξ : Fin n → ℝ) : ℝ := Real.log (S.density ξ x)

theorem logLikelihood_def (x : X) (ξ : Fin n → ℝ) :
    S.logLikelihood x ξ = Real.log (S.density ξ x) := by
  rw [logLikelihood]

theorem logLikelihood_eq (x : X) : S.logLikelihood x = fun ξ ↦ Real.log (S.density ξ x) := by
  funext ξ
  rw [logLikelihood_def]

/-- Pointwise $C^3$ regularity of the log-likelihood at $\xi \in \Xi$. -/
theorem contDiffAt_logLikelihood {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (x : X) :
    ContDiffAt ℝ 3 (S.logLikelihood x) ξ :=
  ((S.contDiffOn_density x).contDiffAt (S.isOpen_domain.mem_nhds hξ)).log ((S.density ξ).ne_zero x)

/-- Differentiability of $\zeta \mapsto p_\zeta(x)$ at $\xi \in \Xi$. -/
theorem differentiableAt_density {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (x : X) :
    DifferentiableAt ℝ (fun ζ ↦ S.density ζ x) ξ :=
  ((S.contDiffOn_density x).contDiffAt (S.isOpen_domain.mem_nhds hξ)).differentiableAt (by norm_num)

/-- Differentiability of the first score $\partial_i \ell_x$ at $\xi \in \Xi$. -/
theorem differentiableAt_coordPartial_logLikelihood {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (x : X) (i : Fin n) : DifferentiableAt ℝ (coordPartial i (S.logLikelihood x)) ξ :=
  ((contDiffOn_coordPartial S.isOpen_domain ((S.contDiffOn_density x).log fun τ _ ↦
    (S.density τ).ne_zero x) i).contDiffAt (S.isOpen_domain.mem_nhds hξ)).differentiableAt
    (by norm_num)

theorem coordPartial_logLikelihood {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (x : X) (i : Fin n) :
    coordPartial i (S.logLikelihood x) ξ =
      coordPartial i (fun ζ ↦ S.density ζ x) ξ / S.density ξ x :=
  coordPartial_log i (S.differentiableAt_density hξ x) ((S.density ξ).ne_zero x)

theorem coordPartial_density_eq_mul_logLikelihood {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (x : X)
    (i : Fin n) : coordPartial i (fun ζ ↦ S.density ζ x) ξ =
      S.density ξ x * coordPartial i (S.logLikelihood x) ξ := by
  rw [S.coordPartial_logLikelihood hξ x i, mul_div_cancel₀ _ ((S.density ξ).ne_zero x)]

theorem coordPartial_two_logLikelihood_add_mul {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (x : X)
    (i j : Fin n) : coordPartial i (coordPartial j (S.logLikelihood x)) ξ +
        coordPartial i (S.logLikelihood x) ξ * coordPartial j (S.logLikelihood x) ξ =
      coordPartial i (coordPartial j (fun ζ ↦ S.density ζ x)) ξ / S.density ξ x := by
  have hprod := coordPartial_mul i (S.differentiableAt_density hξ x)
    (S.differentiableAt_coordPartial_logLikelihood hξ x j)
  rw [coordPartial_congrOn S.isOpen_domain hξ i fun ζ hζ ↦
      (S.coordPartial_density_eq_mul_logLikelihood hζ x j).symm,
    S.coordPartial_density_eq_mul_logLikelihood hξ x i] at hprod
  have hp := (S.density ξ).ne_zero x
  field_simp [hp]
  linarith

/-- Pointwise bound on $|\partial_k p_\zeta(x)|$ from the domination inequality. -/
theorem coordPartial_density_le_dom {ζ ξ' : Fin n → ℝ} {x : X} {k : Fin n} {B : ℝ}
    (h : (S.density ζ x + |coordPartial k (fun τ ↦ S.density τ x) ζ|) *
      (1 + |Real.log (S.density ζ x / S.density ξ' x)| +
        |coordPartial k (fun τ ↦ Real.log (S.density τ x)) ξ'| +
        |coordPartial k (coordPartial k (fun τ ↦ Real.log (S.density τ x))) ξ'|) ≤ B) :
    |coordPartial k (fun τ ↦ S.density τ x) ζ| ≤ B :=
  (le_add_of_nonneg_left ((S.density ζ).nonneg x)).trans ((le_mul_of_one_le_right
    (add_nonneg ((S.density ζ).nonneg x) (abs_nonneg _))
    (by linarith [abs_nonneg (Real.log (S.density ζ x / S.density ξ' x)),
      abs_nonneg (coordPartial k (fun τ ↦ Real.log (S.density τ x)) ξ'),
      abs_nonneg (coordPartial k (coordPartial k (fun τ ↦ Real.log (S.density τ x))) ξ')])).trans h)

/-- Vanishing of the integral of the density derivative $\int \partial_k p_\xi(x) \, d\mu = 0$. -/
theorem integral_coordPartial_density_eq_zero {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (k : Fin n) :
    ∫ x, coordPartial k (fun ζ ↦ S.density ζ x) ξ ∂μ = 0 := by
  rcases S.local_dom ξ hξ with ⟨U, hUo, hξU, hUs, B, hB, hdom⟩
  have hc := coordPartial_integral (F := fun ζ x ↦ S.density ζ x)
    (F' := fun ζ m x ↦ coordPartial m (fun τ ↦ S.density τ x) ζ) hUo hξU
    (fun ζ _ ↦ (S.density ζ).integrable.aestronglyMeasurable) hB (fun x ↦ by
      rw [abs_of_nonneg ((S.density ξ).nonneg x)]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((le_mul_of_one_le_right
        (add_nonneg ((S.density ξ).nonneg x) (abs_nonneg _))
        (by linarith [abs_nonneg (Real.log (S.density ξ x / S.density ξ x)),
          abs_nonneg (coordPartial k (fun τ ↦ Real.log (S.density τ x)) ξ),
          abs_nonneg (coordPartial k (coordPartial k (fun τ ↦ Real.log (S.density τ x))) ξ)])
        ).trans (hdom ξ hξU ξ hξU x k k k).2))
    (fun x ζ hζ ↦ S.differentiableAt_density (hUs hζ) x) (fun _ _ _ _ ↦ rfl)
    (fun x ζ hζ i ↦ S.coordPartial_density_le_dom (hdom ζ hζ ζ hζ x i i i).2) k
  rw [← hc, show (fun ζ ↦ ∫ x, S.density ζ x ∂μ) = fun _ ↦ (1 : ℝ) from
    funext fun ζ ↦ (S.density ζ).integral_eq_one, coordPartial_const]

/-- Zero expectation of the score function $\mathbb{E}_\xi[\partial_k \ell] = 0$. -/
theorem integral_density_mul_coordPartial_logLikelihood {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (k : Fin n) : ∫ x, S.density ξ x * coordPartial k (S.logLikelihood x) ξ ∂μ = 0 := by
  rw [show (fun x ↦ S.density ξ x * coordPartial k (S.logLikelihood x) ξ) =
      fun x ↦ coordPartial k (fun ζ ↦ S.density ζ x) ξ from
    funext fun x ↦ (S.coordPartial_density_eq_mul_logLikelihood hξ x k).symm]
  exact S.integral_coordPartial_density_eq_zero hξ k

end

end ParametricDensityFamily

end ParametricFamily

section FisherMetricAndConnections

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

namespace ParametricDensityFamily

section

variable (S : ParametricDensityFamily μ n)

/-- Fisher–Rao metric component $g_{ij}(\xi) = \mathbb{E}_\xi[\partial_i\ell\,\partial_j\ell]$
(`preprint.tex` L257–265, 281). -/
@[nolint defsWithUnderscore]
noncomputable def fisherMetricComp (ξ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∫ x, S.density ξ x * coordPartial i (S.logLikelihood x) ξ *
    coordPartial j (S.logLikelihood x) ξ ∂μ

theorem fisherMetricComp_def (ξ : Fin n → ℝ) (i j : Fin n) : S.fisherMetricComp ξ i j = ∫ x,
    S.density ξ x * coordPartial i (S.logLikelihood x) ξ *
      coordPartial j (S.logLikelihood x) ξ ∂μ := by
  rw [fisherMetricComp]

theorem fisherMetricComp_comm (ξ : Fin n → ℝ) (i j : Fin n) :
    S.fisherMetricComp ξ i j = S.fisherMetricComp ξ j i :=
  integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- Fisher–Rao metric bilinear form $g_\xi(a, b) = \sum_{i,j} g_{ij}(\xi) a_i b_j$
(`preprint.tex` line 281). -/
@[nolint defsWithUnderscore]
noncomputable def fisherMetricBilin (ξ : Fin n → ℝ) (a b : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, S.fisherMetricComp ξ i j * a i * b j

theorem fisherMetricBilin_def (ξ : Fin n → ℝ) (a b : Fin n → ℝ) : S.fisherMetricBilin ξ a b =
    ∑ i : Fin n, ∑ j : Fin n, S.fisherMetricComp ξ i j * a i * b j := by
  rw [fisherMetricBilin]

theorem fisherMetricBilin_comm (ξ : Fin n → ℝ) (a b : Fin n → ℝ) :
    S.fisherMetricBilin ξ a b = S.fisherMetricBilin ξ b a := by
  rw [fisherMetricBilin_def, fisherMetricBilin_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [S.fisherMetricComp_comm ξ j i]; ring

/-- Measurability of the first score function $\partial_i \ell_x(\xi)$ on `domain`. -/
theorem aestronglyMeasurable_coordPartial_logLikelihood {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (i : Fin n) : AEStronglyMeasurable (fun x ↦ coordPartial i (S.logLikelihood x) ξ) μ := by
  rw [show (fun x ↦ coordPartial i (S.logLikelihood x) ξ) =
      fun x ↦ coordPartial i (fun τ ↦ S.density τ x) ξ / S.density ξ x from
    funext fun x ↦ S.coordPartial_logLikelihood hξ x i]
  exact (aestronglyMeasurable_coordPartial
    (.of_forall fun ζ ↦ (S.density ζ).integrable.aestronglyMeasurable)
    (fun x ↦ S.differentiableAt_density hξ x) i).div₀
    (S.density ξ).integrable.aestronglyMeasurable

/-- Measurability of the second log-likelihood partial derivative
$\partial_i \partial_j \ell_x(\xi)$ on `domain`. -/
theorem aestronglyMeasurable_coordPartial_two_logLikelihood {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (i j : Fin n) :
    AEStronglyMeasurable (fun x ↦ coordPartial i (coordPartial j (S.logLikelihood x)) ξ) μ :=
  aestronglyMeasurable_coordPartial (Eventually.mono (S.isOpen_domain.mem_nhds hξ) fun _ hζ ↦
    S.aestronglyMeasurable_coordPartial_logLikelihood hζ j)
    (fun x ↦ S.differentiableAt_coordPartial_logLikelihood hξ x j) i

private theorem dom_mul_score {ζ ξ' : Fin n → ℝ} (hζ : ζ ∈ S.domain) (x : X) (i j k : Fin n)
    {B : ℝ} (f : X → ℝ) (hf : ∀ y, |f y| ≤ 1 + |Real.log (S.density ζ y / S.density ξ' y)| +
      |coordPartial j (fun τ ↦ Real.log (S.density τ y)) ξ'| +
      |coordPartial i (coordPartial j (fun τ ↦ Real.log (S.density τ y))) ξ'|)
    (hB : (S.density ζ x + |coordPartial k (fun τ ↦ S.density τ x) ζ|) *
      (1 + |Real.log (S.density ζ x / S.density ξ' x)| +
        |coordPartial j (fun τ ↦ Real.log (S.density τ x)) ξ'| +
        |coordPartial i (coordPartial j (fun τ ↦ Real.log (S.density τ x))) ξ'|) ≤ B) :
    S.density ζ x * |f x * coordPartial k (S.logLikelihood x) ζ| ≤ B := by
  have hp := (S.density ζ).nonneg x
  rw [← abs_of_nonneg hp, ← abs_mul, show S.density ζ x * (f x * coordPartial k
      (S.logLikelihood x) ζ) = coordPartial k (fun τ ↦ S.density τ x) ζ * f x by
      rw [S.coordPartial_density_eq_mul_logLikelihood hζ x k]; ring, abs_mul]
  exact (mul_le_mul (le_add_of_nonneg_left hp) (hf x) (abs_nonneg _) (by positivity)).trans hB

private theorem int_mul_score {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) {f : X → ℝ}
    (hfm : AEStronglyMeasurable f μ) (i j k : Fin n)
    (hf : ∀ y, |f y| ≤ 1 + |Real.log (S.density ξ y / S.density ξ y)| +
      |coordPartial j (fun τ ↦ Real.log (S.density τ y)) ξ| +
      |coordPartial i (coordPartial j (fun τ ↦ Real.log (S.density τ y))) ξ|) :
    Integrable (fun x ↦ S.density ξ x * f x * coordPartial k (S.logLikelihood x) ξ) μ := by
  rcases S.local_dom ξ hξ with ⟨U, _, hξU, _, B, hB, hdom⟩
  refine Integrable.mono' hB (((S.density ξ).integrable.aestronglyMeasurable.mul hfm).mul
    (S.aestronglyMeasurable_coordPartial_logLikelihood hξ k)) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg ((S.density ξ).nonneg x)]
  exact S.dom_mul_score hξ x i j k f hf (hdom ξ hξU ξ hξU x i j k).2

private theorem int_score_mul {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (i j : Fin n) :
    Integrable (fun x ↦ S.density ξ x * coordPartial i (S.logLikelihood x) ξ *
      coordPartial j (S.logLikelihood x) ξ) μ :=
  S.int_mul_score hξ (S.aestronglyMeasurable_coordPartial_logLikelihood hξ i) i i j fun y ↦ by
    change |coordPartial i (fun τ ↦ Real.log (S.density τ y)) ξ| ≤ _
    linarith [abs_nonneg (Real.log (S.density ξ y / S.density ξ y)),
      abs_nonneg (coordPartial i (coordPartial i (fun τ ↦ Real.log (S.density τ y))) ξ)]

/-- Integrability of $p_\xi(x)\, \partial_i \partial_j \ell_x(\xi)\, \partial_k \ell_x(\xi)$. -/
theorem integrable_density_mul_hess_mul_score {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (i j k : Fin n) :
    Integrable (fun x ↦ S.density ξ x * coordPartial i (coordPartial j (S.logLikelihood x)) ξ *
      coordPartial k (S.logLikelihood x) ξ) μ :=
  S.int_mul_score hξ (S.aestronglyMeasurable_coordPartial_two_logLikelihood hξ i j) i j k
    fun y ↦ by
      change |coordPartial i (coordPartial j (fun τ ↦ Real.log (S.density τ y))) ξ| ≤ _
      linarith [abs_nonneg (Real.log (S.density ξ y / S.density ξ y)),
        abs_nonneg (coordPartial j (fun τ ↦ Real.log (S.density τ y)) ξ)]

/-- Integrability of the triple score product
$p_\xi(x)\, \partial_i \ell_x(\xi)\, \partial_j \ell_x(\xi)\, \partial_k \ell_x(\xi)$. -/
theorem integrable_density_mul_score_triple {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (i j k : Fin n) :
    Integrable (fun x ↦ S.density ξ x * coordPartial i (S.logLikelihood x) ξ *
      coordPartial j (S.logLikelihood x) ξ * coordPartial k (S.logLikelihood x) ξ) μ := by
  rcases S.local_dom ξ hξ with ⟨U, _, hξU, _, B, hB, hdom⟩
  refine Integrable.mono' hB ((((S.density ξ).integrable.aestronglyMeasurable.mul
    (S.aestronglyMeasurable_coordPartial_logLikelihood hξ i)).mul
    (S.aestronglyMeasurable_coordPartial_logLikelihood hξ j)).mul
    (S.aestronglyMeasurable_coordPartial_logLikelihood hξ k)) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc (S.density ξ x), mul_assoc (S.density ξ x), abs_mul,
    abs_of_nonneg ((S.density ξ).nonneg x)]
  simpa [S.logLikelihood_eq, mul_assoc] using (hdom ξ hξU ξ hξU x i j k).1

private theorem scoreBasis_memLp (ξ : Fin n → ℝ) (hξ : ξ ∈ S.domain) (i : Fin n) :
    MemLp (fun x ↦ coordPartial i (S.logLikelihood x) ξ) 2 (S.density ξ).toMeasure := by
  have hac : (S.density ξ).toMeasure ≪ μ := by
    simpa using (S.density ξ).toNonneg.toMeasure_absolutelyContinuous
  refine (memLp_two_iff_integrable_sq
    ((S.aestronglyMeasurable_coordPartial_logLikelihood hξ i).mono_ac hac)).2 ?_
  rw [PosProbDensity.toMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    (S.density ξ).integrable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (S.int_score_mul hξ i i).congr (.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal ((S.density ξ).nonneg x), sq, mul_assoc])

private noncomputable def scoreBasis (ξ : Fin n → ℝ) (hξ : ξ ∈ S.domain) (i : Fin n) :
    Lp ℝ 2 (S.density ξ).toMeasure :=
  MemLp.toLp (fun x ↦ coordPartial i (S.logLikelihood x) ξ) (S.scoreBasis_memLp ξ hξ i)

/-- Continuous linear score operator `(Fin n → ℝ) →L[ℝ] Lp ℝ 2 (S.density ξ).toMeasure`
bridging `S` to `InformationTheory.fisherMatrix` (`PaperLib`). -/
@[nolint defsWithUnderscore]
noncomputable def scoreOp (ξ : Fin n → ℝ) (hξ : ξ ∈ S.domain) :
    (Fin n → ℝ) →L[ℝ] Lp ℝ 2 (S.density ξ).toMeasure :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ i : Fin n, v i • S.scoreBasis ξ hξ i
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum, smul_smul] }

/-- Canonical Fisher matrix bridge: `InformationTheory.fisherMatrix (S.scoreOp ξ hξ)` equals
`Matrix.of (S.fisherMetricComp ξ)`. -/
theorem fisherMatrix_scoreOp_eq {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) :
    InformationTheory.fisherMatrix (S.scoreOp ξ hξ) = Matrix.of (S.fisherMetricComp ξ) := by
  refine Matrix.ext fun i j ↦ ?_
  have hs (a : Fin n) : S.scoreOp ξ hξ (Pi.single a 1) = S.scoreBasis ξ hξ a := by
    simp [scoreOp, Pi.single_apply]
  rw [Matrix.of_apply, fisherMatrix_apply_eq_integral, hs i, hs j]
  have hij : (fun x ↦ (S.scoreBasis ξ hξ i : X → ℝ) x * (S.scoreBasis ξ hξ j : X → ℝ) x) =ᵐ[
      (S.density ξ).toMeasure]
      fun x ↦ coordPartial i (S.logLikelihood x) ξ * coordPartial j (S.logLikelihood x) ξ := by
    filter_upwards [MemLp.coeFn_toLp (S.scoreBasis_memLp ξ hξ i),
      MemLp.coeFn_toLp (S.scoreBasis_memLp ξ hξ j)] with x hix hjx
    change (S.scoreBasis ξ hξ i : X → ℝ) x = _ at hix
    change (S.scoreBasis ξ hξ j : X → ℝ) x = _ at hjx
    rw [hix, hjx]
  rw [integral_congr_ae hij, PosProbDensity.toMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      (S.density ξ).integrable.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), fisherMetricComp_def]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal ((S.density ξ).nonneg x), mul_assoc])

/-- Equivalence between `InformationTheory.fisherBilin (S.scoreOp ξ hξ)` and
`S.fisherMetricBilin ξ`. -/
theorem fisherBilin_scoreOp_eq {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (a b : Fin n → ℝ) :
    InformationTheory.fisherBilin (S.scoreOp ξ hξ) a b = S.fisherMetricBilin ξ a b := by
  rw [← dotProduct_mulVec_fisherMatrix, S.fisherMatrix_scoreOp_eq hξ, fisherMetricBilin_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem fisherMetricBilin_self_nonneg {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (a : Fin n → ℝ) :
    0 ≤ S.fisherMetricBilin ξ a a := by
  rw [← S.fisherBilin_scoreOp_eq hξ]
  exact fisherBilin_self_nonneg _ _

theorem posSemidef_fisherMetricMatrix {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) :
    (Matrix.of (S.fisherMetricComp ξ)).PosSemidef := by
  rw [← S.fisherMatrix_scoreOp_eq hξ]
  exact posSemidef_fisherMatrix _

theorem posDef_fisherMetricMatrix_iff_injective {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) :
    (Matrix.of (S.fisherMetricComp ξ)).PosDef ↔ Function.Injective (S.scoreOp ξ hξ) := by
  rw [← S.fisherMatrix_scoreOp_eq hξ]
  exact posDef_fisherMatrix_iff_injective _

/-- Christoffel symbols of the first kind (`preprint.tex` Definition 2.2, eq. 271). -/
@[nolint defsWithUnderscore]
noncomputable def christoffelSymbols (ξ : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  2⁻¹ * (coordPartial i (fun ζ ↦ S.fisherMetricComp ζ j k) ξ +
    coordPartial j (fun ζ ↦ S.fisherMetricComp ζ i k) ξ -
    coordPartial k (fun ζ ↦ S.fisherMetricComp ζ i j) ξ)

/-- Levi-Civita Christoffel coefficients $\Gamma^{(0)}_{ij,k}$ (`preprint.tex` Def. 2.3). -/
@[nolint defsWithUnderscore]
noncomputable def leviCivitaChristoffel (ξ : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  S.christoffelSymbols ξ i j k

theorem leviCivitaChristoffel_def (ξ : Fin n → ℝ) (i j k : Fin n) :
    S.leviCivitaChristoffel ξ i j k = S.christoffelSymbols ξ i j k := by
  rw [leviCivitaChristoffel]

/-- Metric compatibility eq. (295): $\partial_k g_{ij} = \Gamma_{ki,j} + \Gamma_{kj,i}$. -/
theorem leviCivitaChristoffel_metric_compat (ξ : Fin n → ℝ) (i j k : Fin n) :
    coordPartial k (fun ζ ↦ S.fisherMetricComp ζ i j) ξ =
      S.leviCivitaChristoffel ξ k i j + S.leviCivitaChristoffel ξ k j i := by
  have hij : (fun ζ ↦ S.fisherMetricComp ζ j i) = fun ζ ↦ S.fisherMetricComp ζ i j :=
    funext fun ζ ↦ S.fisherMetricComp_comm ζ j i
  simp only [leviCivitaChristoffel, christoffelSymbols, hij]
  ring

private theorem cp_fisherMetricComp {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (i j k : Fin n) :
    coordPartial i (fun ζ ↦ S.fisherMetricComp ζ j k) ξ = ∫ x, S.density ξ x *
      (coordPartial i (S.logLikelihood x) ξ * coordPartial j (S.logLikelihood x) ξ *
        coordPartial k (S.logLikelihood x) ξ +
      coordPartial i (coordPartial j (S.logLikelihood x)) ξ *
        coordPartial k (S.logLikelihood x) ξ +
      coordPartial j (S.logLikelihood x) ξ *
        coordPartial i (coordPartial k (S.logLikelihood x)) ξ) ∂μ := by
  rcases S.local_dom ξ hξ with ⟨U, hUo, hξU, hUs, B, hB, hdom⟩
  let F (ζ : Fin n → ℝ) (x : X) := S.density ζ x *
    coordPartial j (S.logLikelihood x) ζ * coordPartial k (S.logLikelihood x) ζ
  let F' (ζ : Fin n → ℝ) (m : Fin n) (x : X) := S.density ζ x *
    (coordPartial m (S.logLikelihood x) ζ * coordPartial j (S.logLikelihood x) ζ *
      coordPartial k (S.logLikelihood x) ζ +
    coordPartial m (coordPartial j (S.logLikelihood x)) ζ *
      coordPartial k (S.logLikelihood x) ζ +
    coordPartial j (S.logLikelihood x) ζ *
      coordPartial m (coordPartial k (S.logLikelihood x)) ζ)
  have hbl (ζ : Fin n → ℝ) (hζ : ζ ∈ U) (x : X) (m a b : Fin n) : S.density ζ x * |coordPartial m
      (coordPartial a (S.logLikelihood x)) ζ * coordPartial b (S.logLikelihood x) ζ| ≤ B x :=
    S.dom_mul_score (hUs hζ) x m a b
      (fun y ↦ coordPartial m (coordPartial a (S.logLikelihood y)) ζ)
      (fun y ↦ by
        change |coordPartial m (coordPartial a (fun τ ↦ Real.log (S.density τ y))) ζ| ≤ _
        linarith [abs_nonneg (Real.log (S.density ζ y / S.density ζ y)),
          abs_nonneg (coordPartial a (fun τ ↦ Real.log (S.density τ y)) ζ)])
      (hdom ζ hζ ζ hζ x m a b).2
  refine coordPartial_integral (F := F) (F' := F') hUo hξU
    (fun ζ hζ ↦ ((S.density ζ).integrable.aestronglyMeasurable.mul
      (S.aestronglyMeasurable_coordPartial_logLikelihood (hUs hζ) j)).mul
      (S.aestronglyMeasurable_coordPartial_logLikelihood (hUs hζ) k))
    (hB.const_mul 3) (fun x ↦ by
      dsimp only [F]; rw [mul_assoc, abs_mul, abs_of_nonneg ((S.density ξ).nonneg x)]
      have h0 : S.density ξ x * |coordPartial j (S.logLikelihood x) ξ *
          coordPartial k (S.logLikelihood x) ξ| ≤ B x :=
        S.dom_mul_score hξ x j j k (fun y ↦ coordPartial j (S.logLikelihood y) ξ)
          (fun y ↦ by
            change |coordPartial j (fun τ ↦ Real.log (S.density τ y)) ξ| ≤ _
            linarith [abs_nonneg (Real.log (S.density ξ y / S.density ξ y)),
              abs_nonneg (coordPartial j (coordPartial j (fun τ ↦ Real.log (S.density τ y))) ξ)])
          (hdom ξ hξU ξ hξU x j j k).2
      linarith [h0, (hdom ξ hξU ξ hξU x j j k).1,
        mul_nonneg ((S.density ξ).nonneg x) (abs_nonneg (coordPartial j (S.logLikelihood x) ξ *
          coordPartial k (S.logLikelihood x) ξ))])
    (fun x ζ hζ ↦ ((S.differentiableAt_density (hUs hζ) x).mul
      (S.differentiableAt_coordPartial_logLikelihood (hUs hζ) x j)).mul
      (S.differentiableAt_coordPartial_logLikelihood (hUs hζ) x k))
    (fun x ζ hζ m ↦ by
      have h1 := S.differentiableAt_density (hUs hζ) x
      have h2 := S.differentiableAt_coordPartial_logLikelihood (hUs hζ) x j
      have h3 := S.differentiableAt_coordPartial_logLikelihood (hUs hζ) x k
      have hp := coordPartial_mul (f := fun τ ↦ S.density τ x *
        coordPartial j (S.logLikelihood x) τ) (g := coordPartial k (S.logLikelihood x)) m
        (h1.mul h2) h3
      change coordPartial m (fun τ ↦ (S.density τ x * coordPartial j (S.logLikelihood x) τ) *
        coordPartial k (S.logLikelihood x) τ) ζ = _
      rw [hp, coordPartial_mul m h1 h2, S.coordPartial_density_eq_mul_logLikelihood (hUs hζ) x m]
      dsimp [F']
      ring)
    (fun x ζ hζ m ↦ by
      have hp := (S.density ζ).nonneg x; dsimp only [F']; rw [abs_mul, abs_of_nonneg hp]
      have hb1 : S.density ζ x * |coordPartial m (S.logLikelihood x) ζ *
          coordPartial j (S.logLikelihood x) ζ *
          coordPartial k (S.logLikelihood x) ζ| ≤ B x := by
        simpa [S.logLikelihood_eq] using (hdom ζ hζ ζ hζ x m j k).1
      have hb3 : S.density ζ x * |coordPartial j (S.logLikelihood x) ζ *
          coordPartial m (coordPartial k (S.logLikelihood x)) ζ| ≤ B x := by
        rw [mul_comm (coordPartial j (S.logLikelihood x) ζ)]; exact hbl ζ hζ x m k j
      have ht : |coordPartial m (S.logLikelihood x) ζ * coordPartial j (S.logLikelihood x) ζ *
            coordPartial k (S.logLikelihood x) ζ +
          coordPartial m (coordPartial j (S.logLikelihood x)) ζ *
            coordPartial k (S.logLikelihood x) ζ +
          coordPartial j (S.logLikelihood x) ζ *
            coordPartial m (coordPartial k (S.logLikelihood x)) ζ| ≤
          |coordPartial m (S.logLikelihood x) ζ * coordPartial j (S.logLikelihood x) ζ *
              coordPartial k (S.logLikelihood x) ζ| +
            |coordPartial m (coordPartial j (S.logLikelihood x)) ζ *
              coordPartial k (S.logLikelihood x) ζ| +
            |coordPartial j (S.logLikelihood x) ζ *
              coordPartial m (coordPartial k (S.logLikelihood x)) ζ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      nlinarith [mul_le_mul_of_nonneg_left ht hp, hbl ζ hζ x m j k]) i

/-- Fundamental Fisher–Christoffel integral identity (`preprint.tex` eq. 362):
$\Gamma^{(0)}_{ij,k}(\xi) = \mathbb{E}_\xi[(\partial_i\partial_j\ell + \frac{1}{2}\partial_i\ell
\,\partial_j\ell)\partial_k\ell]$. -/
theorem leviCivitaChristoffel_eq_expectation {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (i j k : Fin n) : S.leviCivitaChristoffel ξ i j k = ∫ x, S.density ξ x *
      (coordPartial i (coordPartial j (S.logLikelihood x)) ξ +
        2⁻¹ * (coordPartial i (S.logLikelihood x) ξ * coordPartial j (S.logLikelihood x) ξ)) *
      coordPartial k (S.logLikelihood x) ξ ∂μ := by
  rw [leviCivitaChristoffel_def, christoffelSymbols, S.cp_fisherMetricComp hξ i j k,
    S.cp_fisherMetricComp hξ j i k, S.cp_fisherMetricComp hξ k i j]
  have hint (a b c : Fin n) : Integrable (fun x ↦ S.density ξ x *
      (coordPartial a (S.logLikelihood x) ξ * coordPartial b (S.logLikelihood x) ξ *
        coordPartial c (S.logLikelihood x) ξ +
      coordPartial a (coordPartial b (S.logLikelihood x)) ξ *
        coordPartial c (S.logLikelihood x) ξ +
      coordPartial b (S.logLikelihood x) ξ *
        coordPartial a (coordPartial c (S.logLikelihood x)) ξ)) μ :=
    (((S.integrable_density_mul_score_triple hξ a b c).add
      (S.integrable_density_mul_hess_mul_score hξ a b c)).add
      (S.integrable_density_mul_hess_mul_score hξ a c b)).congr
      (.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
  rw [← integral_add (hint i j k) (hint j i k),
    ← integral_sub ((hint i j k).fun_add (hint j i k)) (hint k i j), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  have h2 : ContDiffAt ℝ 2 (S.logLikelihood x) ξ :=
    (S.contDiffAt_logLikelihood hξ x).of_le (by norm_num)
  rw [coordPartial_comm j i h2, coordPartial_comm k i h2, coordPartial_comm k j h2]
  ring

/-- The $e$-connection Christoffel coefficients $\Gamma^{(1)}_{ij,k}$ (`preprint.tex` eq. 313). -/
@[nolint defsWithUnderscore]
noncomputable def eChristoffel (ξ : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  ∫ x, S.density ξ x * coordPartial i (coordPartial j (S.logLikelihood x)) ξ *
    coordPartial k (S.logLikelihood x) ξ ∂μ

theorem eChristoffel_def (ξ : Fin n → ℝ) (i j k : Fin n) : S.eChristoffel ξ i j k =
    ∫ x, S.density ξ x * coordPartial i (coordPartial j (S.logLikelihood x)) ξ *
      coordPartial k (S.logLikelihood x) ξ ∂μ := by
  rw [eChristoffel]

/-- The $m$-connection Christoffel coefficients $\Gamma^{(-1)}_{ij,k}$ (`preprint.tex` 323). -/
@[nolint defsWithUnderscore]
noncomputable def mChristoffel (ξ : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  ∫ x, S.density ξ x * (coordPartial i (coordPartial j (S.logLikelihood x)) ξ +
      coordPartial i (S.logLikelihood x) ξ * coordPartial j (S.logLikelihood x) ξ) *
    coordPartial k (S.logLikelihood x) ξ ∂μ

theorem mChristoffel_def (ξ : Fin n → ℝ) (i j k : Fin n) : S.mChristoffel ξ i j k =
    ∫ x, S.density ξ x * (coordPartial i (coordPartial j (S.logLikelihood x)) ξ +
        coordPartial i (S.logLikelihood x) ξ * coordPartial j (S.logLikelihood x) ξ) *
      coordPartial k (S.logLikelihood x) ξ ∂μ := by
  rw [mChristoffel]

private theorem int_mC {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (i j k : Fin n) : Integrable (fun x ↦
    S.density ξ x * (coordPartial i (coordPartial j (S.logLikelihood x)) ξ + coordPartial i
      (S.logLikelihood x) ξ * coordPartial j (S.logLikelihood x) ξ) *
      coordPartial k (S.logLikelihood x) ξ) μ :=
  ((S.integrable_density_mul_hess_mul_score hξ i j k).add
    (S.integrable_density_mul_score_triple hξ i j k)).congr
    (.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)

/-- Expectation identity $\Gamma^{(-1)}_{ij,k} = \int (\partial_i \partial_j p_\xi)\,
\partial_k \ell \, d\mu$. -/
theorem mChristoffel_eq_density_second_deriv {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (i j k : Fin n) : S.mChristoffel ξ i j k =
      ∫ x, coordPartial i (coordPartial j (fun ζ ↦ S.density ζ x)) ξ *
        coordPartial k (S.logLikelihood x) ξ ∂μ := by
  rw [mChristoffel]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [S.coordPartial_two_logLikelihood_add_mul hξ x i j,
    mul_div_cancel₀ _ ((S.density ξ).ne_zero x)]

/-- Proposition 2.5 (`preprint.tex` L341–366):
$\Gamma^{(0)}_{ij,k} = \frac{1}{2}(\Gamma^{(-1)}_{ij,k} + \Gamma^{(1)}_{ij,k})$. -/
theorem leviCivitaChristoffel_eq_midpoint {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (i j k : Fin n) :
    S.leviCivitaChristoffel ξ i j k =
      2⁻¹ * (S.mChristoffel ξ i j k + S.eChristoffel ξ i j k) := by
  rw [S.leviCivitaChristoffel_eq_expectation hξ, mChristoffel, eChristoffel,
    ← integral_add (S.int_mC hξ i j k) (S.integrable_density_mul_hess_mul_score hξ i j k),
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- $\alpha$-connection Christoffel coefficients (`preprint.tex` Definition 2.6, eq. 374). -/
@[nolint defsWithUnderscore]
noncomputable def alphaChristoffel (α : ℝ) (ξ : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  ((1 + α) / 2) * S.eChristoffel ξ i j k + ((1 - α) / 2) * S.mChristoffel ξ i j k

theorem alphaChristoffel_def (α : ℝ) (ξ : Fin n → ℝ) (i j k : Fin n) :
    S.alphaChristoffel α ξ i j k =
      ((1 + α) / 2) * S.eChristoffel ξ i j k + ((1 - α) / 2) * S.mChristoffel ξ i j k := by
  rw [alphaChristoffel]

@[simp]
theorem alphaChristoffel_one (ξ : Fin n → ℝ) (i j k : Fin n) :
    S.alphaChristoffel 1 ξ i j k = S.eChristoffel ξ i j k := by
  simp [alphaChristoffel]

@[simp]
theorem alphaChristoffel_neg_one (ξ : Fin n → ℝ) (i j k : Fin n) :
    S.alphaChristoffel (-1) ξ i j k = S.mChristoffel ξ i j k := by
  simp [alphaChristoffel]

theorem alphaChristoffel_zero {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain) (i j k : Fin n) :
    S.alphaChristoffel 0 ξ i j k = S.leviCivitaChristoffel ξ i j k := by
  rw [alphaChristoffel, S.leviCivitaChristoffel_eq_midpoint hξ]
  ring

/-- Proposition 2.6 (`preprint.tex` eq. 383):
$\Gamma^{(\alpha)}_{ij,k}(\xi) = \mathbb{E}_\xi\big[(\partial_i\partial_j\ell +
\frac{1-\alpha}{2}\partial_i\ell\,\partial_j\ell)\partial_k\ell\big]$. -/
theorem alphaChristoffel_eq_expectation (α : ℝ) {ξ : Fin n → ℝ} (hξ : ξ ∈ S.domain)
    (i j k : Fin n) : S.alphaChristoffel α ξ i j k = ∫ x, S.density ξ x *
      (coordPartial i (coordPartial j (S.logLikelihood x)) ξ +
        ((1 - α) / 2) * (coordPartial i (S.logLikelihood x) ξ *
          coordPartial j (S.logLikelihood x) ξ)) *
      coordPartial k (S.logLikelihood x) ξ ∂μ := by
  rw [alphaChristoffel, eChristoffel, mChristoffel, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((S.integrable_density_mul_hess_mul_score hξ i j k).const_mul ((1 + α) / 2))
      ((S.int_mC hξ i j k).const_mul ((1 - α) / 2))]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- Coordinate $\nabla^{(\alpha)}$-flatness (`preprint.tex` L327–340). -/
@[nolint defsWithUnderscore]
def IsCoordAlphaFlat (α : ℝ) : Prop :=
  ∀ ξ ∈ S.domain, ∀ i j k : Fin n, S.alphaChristoffel α ξ i j k = 0

theorem isCoordAlphaFlat_iff (α : ℝ) : S.IsCoordAlphaFlat α ↔
    ∀ ξ ∈ S.domain, ∀ i j k : Fin n, S.alphaChristoffel α ξ i j k = 0 :=
  Iff.rfl

end

end ParametricDensityFamily

end FisherMetricAndConnections

end Papers.arxiv_2103_17060
