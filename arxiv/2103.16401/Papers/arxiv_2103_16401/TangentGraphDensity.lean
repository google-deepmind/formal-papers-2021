module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401, https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.ApproxTangentPlanes
public import Papers.arxiv_2103_16401.RectifiableDecompositions
public import Papers.arxiv_2103_16401.UniqueTangentSubgroup

/-!
# Graph Support Projections, Approximate Tangent Planes, and Parabolic Densities

This module formalizes Lemmas 4.7–4.8 and Theorem 4.9 of Section 4 (`\label{APPtan}`, lines
488–544) of Pertti Mattila's *Parabolic rectifiability, tangent planes and tangent measures*
(`arXiv:2103.16401v4`):

1. **Lemma 4.7 (`\label{tangraph}`, lines 488–502)**: for $A \subseteq V \in P(n, m)$ and an
   $L$-Lipschitz graph map $g : A \to V^\perp$, at $\mathcal{H}^m$-almost every $a \in G_g$ one has
   $\overline{P_V(\mathrm{spt}\,\nu)} = V$ for every
   $\nu \in \mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} G_g, a)$.
2. **Lemma 4.8 (`\label{apprtanlm}`, lines 503–521)**: at $\mathcal{H}^m$-almost every $a \in E$,
   an $m$-flat tangent measure ray on $V_a$ implies that $V_a$ is an approximate tangent $m$-plane
   of $E$ at $a$; conversely, positive lower $m$-density together with an approximate tangent
   $m$-plane $V_a$ forces $\mathrm{spt}\,\nu \subseteq V_a$ for every
   $\nu \in \mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} E, a)$.
3. **Theorem 4.9 (`\label{densthm}`, lines 529–537)**: for any $\mathcal{H}^m$-null-measurable
   LG $m$-rectifiable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$, at
   $\mathcal{H}^m$-almost every $p \in E$ one has $\Theta^m(E, p) = 1$ or
   $\Theta^m(E, p) = 2^{-m} v(m)$ (with $\Theta^m(E, p) = 1$ in the horizontal case and
   $\Theta^m(E, p) = 2^{-m} v(m)$ in the vertical case).

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 4 `\label{APPtan}`):
  * Lemma 4.7 `\label{tangraph}` (lines 488–502):
    `ParabolicSpace.ae_closure_image_proj_support_eq_of_isParabolicLipschitzGraphFun`.
  * Lemma 4.8 `\label{apprtanlm}` (lines 503–521):
    `ParabolicSpace.ae_isParabolicApproxTangentPlaneAt_of_tangentMeasures_eq_flat_ray`,
    `ParabolicSpace.support_subset_of_lowerDensity_pos_of_isParabolicApproxTangentPlaneAt`,
    `ParabolicSpace.ae_support_subset_of_isParabolicApproxTangentPlaneAt`.
  * Theorem 4.9 `\label{densthm}` (lines 529–537):
    `ParabolicSpace.ae_hasParabolicDensity_one_of_isHorizontallyLGRectifiable`,
    `ParabolicSpace.ae_hasParabolicDensity_vertical_of_isVerticallyLGRectifiable`,
    `ParabolicSpace.ae_hasParabolicDensity_of_isLGRectifiable`,
    `ParabolicSpace.ae_density_eq_of_isLGRectifiable`.

## Formalization notes

* None in Lemmas 4.7–4.8 or Theorem 4.9.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace ParabolicSpace

noncomputable section


/-! ### 1. Shifted-Ball Plane Density and Lemma 4.7 (`\label{tangraph}`) -/

section Lemma47
variable {n m : ℕ}

/-- Any singleton in `ParabolicSpace n` has zero $m$-dimensional Hausdorff measure for $m \ge 1$. -/
theorem hausdorffMeasure_singleton_zero_of_one_le (hm : 1 ≤ m)
    (a : ParabolicSpace n) : μH[(m : ℝ)] ({a} : Set (ParabolicSpace n)) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle := ((LipschitzWith.const a).lipschitzOnWith
    (s := ({0} : Set ℝ))).hausdorffMeasure_image_le hm_pos.le
  rwa [show (fun _ : ℝ ↦ a) '' ({0} : Set ℝ) = {a} by simp,
    ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hm_pos, zero_mul, nonpos_iff_eq_zero] at hle

/-- Unscaled closed-ball limit $r^{-m} \mathcal{H}^m(A \cap B(x_0, r)) \to d$ from
`HasParabolicDensity (m : ℝ) A x₀ (2^{-m} d)`. -/
theorem tendsto_measure_inter_closedBall_div_pow_of_hasParabolicDensity
    {A : Set (ParabolicSpace n)} {x₀ : ParabolicSpace n} {d : ℝ} (_hd : 0 ≤ d)
    (h : HasParabolicDensity (m : ℝ) A x₀ (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * d))) :
    Tendsto (fun r : ℝ ↦ μH[(m : ℝ)] (A ∩ closedBall x₀ r) / ENNReal.ofReal r ^ m)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal d)) := by
  have h2top : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have h2zero : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hmul := ENNReal.Tendsto.const_mul h (Or.inr h2top)
  have hrhs : (2 : ℝ≥0∞) ^ m * ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * d) =
      ENNReal.ofReal d := by
    rw [show (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    field_simp [pow_ne_zero m (two_ne_zero' ℝ)]
  rw [hrhs] at hmul
  refine hmul.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
  dsimp only
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg m), ENNReal.rpow_natCast,
    ENNReal.rpow_natCast, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h2zero) (Or.inl h2top)]
  have hrw : ((2 : ℝ≥0∞) ^ m) * (μH[(m : ℝ)] (A ∩ closedBall x₀ r) *
      (((2 : ℝ≥0∞) ^ m)⁻¹ * (ENNReal.ofReal r ^ m)⁻¹)) =
      (((2 : ℝ≥0∞) ^ m) * ((2 : ℝ≥0∞) ^ m)⁻¹) *
        (μH[(m : ℝ)] (A ∩ closedBall x₀ r) * (ENNReal.ofReal r ^ m)⁻¹) := by ring
  rw [hrw, ENNReal.mul_inv_cancel h2zero h2top, one_mul]

/-- Shifted-ball density limit $r^{-m} \mathcal{H}^m(A \cap B(x_0 + \delta_r b, r R)) \to p(V) R^m$
at plane density points $x_0 \in A \subseteq V \in P(n, m)$. -/
theorem tendsto_measure_inter_shifted_closedBall_div_pow_of_subset_plane
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V)
    {A : Set (ParabolicSpace n)} (hAV : A ⊆ (V : Set (ParabolicSpace n)))
    {x₀ b : ParabolicSpace n} (hx₀ : x₀ ∈ A) (hb : b ∈ V) {R : ℝ} (hR : 0 < R)
    (hdens : HasParabolicDensity (m : ℝ) A x₀
      (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m))) :
    Tendsto (fun r : ℝ ↦
      μH[(m : ℝ)] (A ∩ closedBall (x₀ + dilate r b) (r * R)) / ENNReal.ofReal r ^ m)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (planeBallConst V m * R ^ m))) := by
  have hpV_pos := planeBallConst_pos hV
  let R₁ : ℝ := b.homNorm + R
  have hR₁_pos : 0 < R₁ := add_pos_of_nonneg_of_pos (homNorm_nonneg b) hR
  let B₁ (r : ℝ) : Set (ParabolicSpace n) := closedBall (x₀ + dilate r b) (r * R)
  let B₀ (r : ℝ) : Set (ParabolicSpace n) := closedBall x₀ (r * R₁)
  have hB₁_sub : ∀ {r : ℝ}, 0 < r → B₁ r ⊆ B₀ r := fun {r} hr q hq ↦ by
    rw [mem_closedBall] at hq ⊢
    have h1 : dist (x₀ + dilate r b) x₀ = r * b.homNorm := by
      rw [dist_eq, add_sub_cancel_left, homNorm_dilate hr.le]
    dsimp [R₁]; linarith [dist_triangle q (x₀ + dilate r b) x₀]
  have hhi_ev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      μH[(m : ℝ)] (A ∩ B₁ r) / ENNReal.ofReal r ^ m ≤
        ENNReal.ofReal (planeBallConst V m * R ^ m) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hxb : x₀ + dilate r b ∈ V := V.add_mem (hAV hx₀) (hV.dilate_mem r hb)
    have hden0 : ENNReal.ofReal r ^ m ≠ 0 := pow_ne_zero m (ENNReal.ofReal_pos.2 hr).ne'
    have hdentop : ENNReal.ofReal r ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc μH[(m : ℝ)] (A ∩ B₁ r) / ENNReal.ofReal r ^ m
        ≤ μH[(m : ℝ)] ((V : Set _) ∩ B₁ r) / ENNReal.ofReal r ^ m :=
          ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hAV)) _
      _ = (ENNReal.ofReal (planeBallConst V m * R ^ m) * ENNReal.ofReal r ^ m) /
            ENNReal.ofReal r ^ m := by
          rw [hausdorffMeasure_inter_closedBall_eq hV hxb (mul_pos hr hR),
            show planeBallConst V m * (r * R) ^ m = (planeBallConst V m * R ^ m) * r ^ m by
              rw [mul_pow]; ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le]
      _ = ENNReal.ofReal (planeBallConst V m * R ^ m) :=
          ENNReal.mul_div_cancel_right hden0 hdentop
  have hbase_lim := tendsto_measure_inter_closedBall_div_pow_of_hasParabolicDensity hpV_pos.le hdens
  have hB₀_lim : Tendsto (fun r : ℝ ↦ μH[(m : ℝ)] (A ∩ B₀ r) / ENNReal.ofReal r ^ m)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (planeBallConst V m * R₁ ^ m))) := by
    have hrR₁ : Tendsto (fun r : ℝ ↦ r * R₁) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (continuous_id.tendsto (0 : ℝ)).mul_const R₁),
        eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ mul_pos hr hR₁_pos⟩
    have hcomp := (ENNReal.Tendsto.mul_const (hbase_lim.comp hrR₁)
      (Or.inr (ENNReal.ofReal_ne_top (r := R₁ ^ m))))
    rw [← ENNReal.ofReal_mul hpV_pos.le] at hcomp
    refine hcomp.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    have hR₁0 : ENNReal.ofReal R₁ ^ m ≠ 0 := pow_ne_zero m (ENNReal.ofReal_pos.2 hR₁_pos).ne'
    have hR₁top : ENNReal.ofReal R₁ ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    dsimp only [Function.comp_apply, B₀]
    rw [ENNReal.ofReal_mul hr.le, mul_pow, ENNReal.ofReal_pow hR₁_pos.le, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr hR₁top) (Or.inr hR₁0), mul_assoc, mul_assoc,
      ENNReal.inv_mul_cancel hR₁0 hR₁top, mul_one, ← div_eq_mul_inv]
  have hreal_B₁ : Tendsto (fun r : ℝ ↦ (μH[(m : ℝ)] (A ∩ B₁ r) / ENNReal.ofReal r ^ m).toReal)
      (𝓝[>] 0) (𝓝 (planeBallConst V m * R ^ m)) := by
    have hB₀_real : Tendsto (fun r : ℝ ↦ (μH[(m : ℝ)] (A ∩ B₀ r) / ENNReal.ofReal r ^ m).toReal)
        (𝓝[>] 0) (𝓝 (planeBallConst V m * R₁ ^ m)) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hB₀_lim
      rwa [ENNReal.toReal_ofReal (mul_nonneg hpV_pos.le (pow_nonneg hR₁_pos.le m))] at h1
    have hlo_ev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (μH[(m : ℝ)] (A ∩ B₀ r) / ENNReal.ofReal r ^ m).toReal -
          planeBallConst V m * (R₁ ^ m - R ^ m) ≤
          (μH[(m : ℝ)] (A ∩ B₁ r) / ENNReal.ofReal r ^ m).toReal := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hxb : x₀ + dilate r b ∈ V := V.add_mem (hAV hx₀) (hV.dilate_mem r hb)
      have hpartA : μH[(m : ℝ)] (A ∩ B₀ r) =
          μH[(m : ℝ)] (A ∩ B₁ r) + μH[(m : ℝ)] ((A ∩ B₀ r) \ B₁ r) := by
        have h1 := (measure_inter_add_sdiff (μ := μH[(m : ℝ)]) (A ∩ B₀ r)
          (measurableSet_closedBall (x := x₀ + dilate r b) (ε := r * R))).symm
        rwa [inter_assoc, inter_eq_right.2 (hB₁_sub hr)] at h1
      have hpartV : μH[(m : ℝ)] ((V : Set _) ∩ B₀ r) =
          μH[(m : ℝ)] ((V : Set _) ∩ B₁ r) + μH[(m : ℝ)] (((V : Set _) ∩ B₀ r) \ B₁ r) := by
        have h1 := (measure_inter_add_sdiff (μ := μH[(m : ℝ)]) ((V : Set _) ∩ B₀ r)
          (measurableSet_closedBall (x := x₀ + dilate r b) (ε := r * R))).symm
        rwa [inter_assoc, inter_eq_right.2 (hB₁_sub hr)] at h1
      have hVB₀ : μH[(m : ℝ)] ((V : Set _) ∩ B₀ r) =
          ENNReal.ofReal (planeBallConst V m * R₁ ^ m * r ^ m) := by
        rw [hausdorffMeasure_inter_closedBall_eq hV (hAV hx₀) (mul_pos hr hR₁_pos)]
        congr 1; rw [mul_pow]; ring
      have hVB₁ : μH[(m : ℝ)] ((V : Set _) ∩ B₁ r) =
          ENNReal.ofReal (planeBallConst V m * R ^ m * r ^ m) := by
        rw [hausdorffMeasure_inter_closedBall_eq hV hxb (mul_pos hr hR)]
        congr 1; rw [mul_pow]; ring
      have hsdiffV_fin : μH[(m : ℝ)] (((V : Set _) ∩ B₀ r) \ B₁ r) ≠ ⊤ :=
        ne_top_of_le_ne_top (hVB₀ ▸ ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
      have hsdiffV_tr : (μH[(m : ℝ)] (((V : Set _) ∩ B₀ r) \ B₁ r)).toReal =
          planeBallConst V m * (R₁ ^ m - R ^ m) * r ^ m := by
        have htr := congrArg ENNReal.toReal hpartV
        rw [hVB₀, hVB₁, ENNReal.toReal_add ENNReal.ofReal_ne_top hsdiffV_fin,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htr
        linarith
      have hAB₀_fin : μH[(m : ℝ)] (A ∩ B₀ r) ≠ ⊤ :=
        ne_top_of_le_ne_top (hVB₀ ▸ ENNReal.ofReal_ne_top)
          (measure_mono (inter_subset_inter_left _ hAV))
      have hAB₁_fin : μH[(m : ℝ)] (A ∩ B₁ r) ≠ ⊤ :=
        ne_top_of_le_ne_top hAB₀_fin (measure_mono (inter_subset_inter_right _ (hB₁_sub hr)))
      have hsdiffA_le : (μH[(m : ℝ)] ((A ∩ B₀ r) \ B₁ r)).toReal ≤
          planeBallConst V m * (R₁ ^ m - R ^ m) * r ^ m := by
        rw [← hsdiffV_tr]
        exact ENNReal.toReal_mono hsdiffV_fin
          (measure_mono (sdiff_le_sdiff (inter_subset_inter_left _ hAV) Subset.rfl))
      have htrA := congrArg ENNReal.toReal hpartA
      rw [ENNReal.toReal_add hAB₁_fin (ne_top_of_le_ne_top hAB₀_fin (measure_mono sdiff_subset))]
        at htrA
      have hr_pow_pos : 0 < r ^ m := pow_pos hr m
      have hdiv_eq : ∀ s : Set (ParabolicSpace n),
          (μH[(m : ℝ)] s / ENNReal.ofReal r ^ m).toReal = (μH[(m : ℝ)] s).toReal / r ^ m :=
        fun s ↦ by
          rw [ENNReal.toReal_div, ← ENNReal.ofReal_pow hr.le, ENNReal.toReal_ofReal hr_pow_pos.le]
      rw [hdiv_eq, hdiv_eq]
      have h1 : (μH[(m : ℝ)] (A ∩ B₀ r)).toReal - (μH[(m : ℝ)] (A ∩ B₁ r)).toReal ≤
          planeBallConst V m * (R₁ ^ m - R ^ m) * r ^ m := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hr_pow_pos.le
      rw [sub_div, mul_div_cancel_right₀ _ hr_pow_pos.ne'] at h2
      linarith
    have hhi_real : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (μH[(m : ℝ)] (A ∩ B₁ r) / ENNReal.ofReal r ^ m).toReal ≤
          planeBallConst V m * R ^ m := by
      filter_upwards [hhi_ev] with r hr_le
      simpa [ENNReal.toReal_ofReal (mul_nonneg hpV_pos.le (pow_nonneg hR.le m))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hr_le
    have hlo_lim : Tendsto (fun r : ℝ ↦
        (μH[(m : ℝ)] (A ∩ B₀ r) / ENNReal.ofReal r ^ m).toReal -
          planeBallConst V m * (R₁ ^ m - R ^ m))
        (𝓝[>] 0) (𝓝 (planeBallConst V m * R ^ m)) := by
      have h1 := hB₀_real.sub (tendsto_const_nhds (x := planeBallConst V m * (R₁ ^ m - R ^ m)))
      rwa [show planeBallConst V m * R₁ ^ m - planeBallConst V m * (R₁ ^ m - R ^ m) =
        planeBallConst V m * R ^ m by ring] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds hlo_ev hhi_real
  refine (ENNReal.tendsto_ofReal hreal_B₁).congr' ?_
  filter_upwards [hhi_ev] with r hr_le
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr_le)

/-- Pointwise upper bound on $\mathcal{H}^m(G_g \cap B(a, \rho))$ for any $(V, L)$-Lipschitz
graph. -/
theorem graph_closedBall_upper_bound {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {L : ℝ} {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g)
    (a : ParabolicSpace n) {ρ : ℝ} (hρ : 0 < ρ) :
    μH[(m : ℝ)] (parabolicGraph A g ∩ closedBall a ρ) ≤
      ENNReal.ofReal (((L ^ 2 + 1) ^ ((m : ℝ) / 2) * planeBallConst V m) * ρ ^ m) := by
  have hAV := (isParabolicLipschitzGraphFun_iff.1 hg).1
  have hsub : parabolicGraph A g ∩ closedBall a ρ ⊆
      parabolicGraph (A ∩ closedBall (proj V a) ρ) g := by
    rw [parabolicGraph_def, parabolicGraph_def]
    rintro _ ⟨⟨x, hxA, rfl⟩, hxa⟩
    refine ⟨x, ⟨hxA, mem_closedBall.2 ?_⟩, rfl⟩
    calc dist x (proj V a)
        = dist (proj V (graphMap g x)) (proj V a) := by rw [(hg.proj_graphMap hxA).1]
      _ ≤ 1 * dist (graphMap g x) a := (lipschitzWith_proj hV).dist_le_mul _ _
      _ ≤ ρ := by linarith [mem_closedBall.1 hxa]
  calc μH[(m : ℝ)] (parabolicGraph A g ∩ closedBall a ρ)
      ≤ μH[(m : ℝ)] (parabolicGraph (A ∩ closedBall (proj V a) ρ) g) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2)) *
          μH[(m : ℝ)] (A ∩ closedBall (proj V a) ρ) :=
        hausdorffMeasure_parabolicGraph_le hV hg inter_subset_left
    _ ≤ ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2)) *
          μH[(m : ℝ)] ((V : Set _) ∩ closedBall (proj V a) ρ) := by
        gcongr
    _ = ENNReal.ofReal (((L ^ 2 + 1) ^ ((m : ℝ) / 2) * planeBallConst V m) * ρ ^ m) := by
        rw [hausdorffMeasure_inter_closedBall_eq hV (proj_mem V a) hρ,
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- **Lemma 4.7 (`\label{tangraph}`, `main.tex` lines 488–502)**: if $V \in P(n, m)$,
$A \subseteq V$, and $g : A \to V^\perp$ is an $L$-Lipschitz graph map, then at
$\mathcal{H}^m$-almost every $a \in G_g$ one has $\overline{P_V(\mathrm{spt}\,\nu)} = V$ for every
$\nu \in \mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} G_g, a)$. -/
theorem ae_closure_image_proj_support_eq_of_isParabolicLipschitzGraphFun
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) {L : ℝ}
    {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ parabolicGraph A g →
      ∀ ν ∈ tangentMeasures (μH[(m : ℝ)].restrict (parabolicGraph A g)) a,
        closure (proj V '' ν.support) = (V : Set (ParabolicSpace n)) := by
  have hAV := (isParabolicLipschitzGraphFun_iff.1 hg).1
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)
  let BadA : Set (ParabolicSpace n) := {x ∈ A | ¬ HasParabolicDensity (m : ℝ) A x c₀}
  have hBadA_null : μH[(m : ℝ)] BadA = 0 := by
    have hae := ae_hasParabolicDensity_of_subset_plane hV hAV
    rw [ae_iff] at hae
    exact measure_mono_null (fun x hx ↦ not_imp.2 hx) hae
  have hBadG_null : μH[(m : ℝ)] (parabolicGraph BadA g) = 0 := by
    have hle := hausdorffMeasure_parabolicGraph_le hV hg (fun _ h ↦ h.1 : BadA ⊆ A)
    rw [hBadA_null, mul_zero] at hle
    exact nonpos_iff_eq_zero.1 hle
  let G : Set (ParabolicSpace n) := parabolicGraph A g
  let μG : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict G
  have hG_graph : IsLipschitzGraph n m G :=
    isLipschitzGraph_iff.2 ⟨max L 1, isLipschitzGraphWith_iff.2 ⟨V, isLipschitzGraphOver_iff.2
      ⟨lt_of_lt_of_le zero_lt_one (le_max_right L 1), hV, A, g,
        hg.mono_const (le_max_left L 1), rfl⟩⟩⟩
  have : IsLocallyFiniteMeasure μG := isLocallyFiniteMeasure_restrict_of_isLipschitzGraph hG_graph
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hBadG_null] with a ha_good haG ν hν
  obtain ⟨x₀, hx₀A, hax₀⟩ := mem_parabolicGraph.1 haG
  have hx₀_dens : HasParabolicDensity (m : ℝ) A x₀ c₀ := by
    by_contra hnot
    exact ha_good (mem_parabolicGraph.2 ⟨x₀, ⟨hx₀A, hnot⟩, hax₀⟩)
  refine Subset.antisymm
    (closure_minimal (by rintro _ ⟨q, _, rfl⟩; exact proj_mem V q) (isClosed_submodule V)) ?_
  intro b hbV
  by_contra hb_not_cl
  have hnot_cl := Metric.mem_closure_iff.not.1 hb_not_cl
  push Not at hnot_cl
  obtain ⟨ε₀, hε₀_pos, hball_disj⟩ := hnot_cl
  let R : ℝ := ε₀ / 2
  have hR_pos : 0 < R := half_pos hε₀_pos
  rcases hν with ⟨hν0, hνloc, cs, rs, hcs_pos, hrs_pos, hrs0, hv⟩
  have : IsLocallyFiniteMeasure ν := hνloc
  have : ∀ i, IsLocallyFiniteMeasure (cs i • Measure.map (blowUp a (rs i)) μG) := fun i ↦ by
    have := isLocallyFiniteMeasure_map_blowUp μG a (hrs_pos i).ne'
    infer_instance
  obtain ⟨p_supp, hp_supp⟩ := Measure.nonempty_support hν0
  let R₀ : ℝ := dist p_supp 0 + 1
  have hR₀_pos : 0 < R₀ := by linarith [dist_nonneg (x := p_supp) (y := 0)]
  have hν_R₀ : 0 < ν (ball 0 R₀) :=
    (Measure.mem_support_iff_forall p_supp).1 hp_supp _
      (isOpen_ball.mem_nhds (mem_ball.2 (lt_add_one _)))
  have hliminf_R₀ := hν_R₀.trans_le (hv.measure_isOpen_le_liminf isOpen_ball)
  let C_up : ℝ := ((L ^ 2 + 1) ^ ((m : ℝ) / 2) * planeBallConst V m) * R₀ ^ m
  have hCup_pos : 0 < C_up := mul_pos (mul_pos (by positivity) (planeBallConst_pos hV))
    (pow_pos hR₀_pos m)
  have hev_cs_lo : ∀ᶠ i in atTop,
      ν (ball 0 R₀) / 2 ≤ ENNReal.ofReal C_up * ((cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m) := by
    have hhalf_lt : ν (ball 0 R₀) / 2 < ν (ball 0 R₀) := by
      have hfin : ν (ball 0 R₀) ≠ ⊤ := ((measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall 0 R₀).measure_lt_top).ne
      have hpos : 0 < (ν (ball 0 R₀)).toReal := ENNReal.toReal_pos hν_R₀.ne' hfin
      conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_div_of_pos zero_lt_two]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
    filter_upwards [eventually_lt_of_lt_liminf (hhalf_lt.trans_le
      (hv.measure_isOpen_le_liminf isOpen_ball))] with i hi
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, map_blowUp_ball_zero μG a (hrs_pos i) R₀] at hi
    have hle_ball : μG (ball a (rs i * R₀)) ≤
        ENNReal.ofReal C_up * ENNReal.ofReal (rs i) ^ m := by
      calc μG (ball a (rs i * R₀))
          ≤ μG (closedBall a (rs i * R₀)) := measure_mono ball_subset_closedBall
        _ = μH[(m : ℝ)] (G ∩ closedBall a (rs i * R₀)) := by
            rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
        _ ≤ ENNReal.ofReal (((L ^ 2 + 1) ^ ((m : ℝ) / 2) * planeBallConst V m) *
              (rs i * R₀) ^ m) :=
            graph_closedBall_upper_bound hV hg a (mul_pos (hrs_pos i) hR₀_pos)
        _ = ENNReal.ofReal C_up * ENNReal.ofReal (rs i) ^ m := by
            rw [show ((L ^ 2 + 1) ^ ((m : ℝ) / 2) * planeBallConst V m) * (rs i * R₀) ^ m =
              C_up * (rs i) ^ m by dsimp [C_up]; rw [mul_pow]; ring,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (hrs_pos i).le]
    exact hi.le.trans ((mul_le_mul_of_nonneg_left hle_ball zero_le).trans_eq (by ring))
  let δ₀ : ℝ≥0∞ := (ν (ball 0 R₀) / 2) / ENNReal.ofReal C_up
  have hδ₀_pos : 0 < δ₀ := ENNReal.div_pos
    (ENNReal.div_ne_zero.2 ⟨hν_R₀.ne', ENNReal.ofNat_ne_top⟩) ENNReal.ofReal_ne_top
  have hδ₀_fin : δ₀ ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.div_ne_top ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall 0 R₀).measure_lt_top).ne (by norm_num))
    (ENNReal.ofReal_pos.2 hCup_pos).ne'
  let M_rad : ℝ := √(L ^ 2 + 1) * (R + b.homNorm)
  let K : Set (ParabolicSpace n) :=
    (proj V ⁻¹' closedBall b R) ∩ closedBall 0 M_rad
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ParabolicSpace n) M_rad).of_isClosed_subset
      ((isClosed_closedBall.preimage (proj V).continuous).inter isClosed_closedBall)
      inter_subset_right
  have hνK0 : ν K = 0 := by
    have hsub_compl : K ⊆ {q : ParabolicSpace n | ¬ q ∈ Measure.support ν} :=
      fun q ⟨hq1, _⟩ (hq_supp : q ∈ Measure.support ν) ↦ by
        have hdist : dist b (proj V q) < ε₀ := by
          rw [dist_comm]
          exact (mem_closedBall.1 (mem_preimage.1 hq1)).trans_lt (half_lt_self hε₀_pos)
        exact (hball_disj (proj V q) ⟨q, hq_supp, rfl⟩).not_gt hdist
    exact measure_mono_null hsub_compl (ae_iff.1 ν.support_mem_ae)
  have hlimsup_K := (hv.limsup_measure_isCompact_le hK_comp).trans_eq hνK0
  have hK_tend0 : Tendsto (fun i ↦ (cs i • Measure.map (blowUp a (rs i)) μG) K) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le zero_le hlimsup_K
  have hA_sub : ∀ i, parabolicGraph (A ∩ closedBall (x₀ + dilate (rs i) b) (rs i * R)) g ⊆
      G ∩ (blowUp a (rs i) ⁻¹' K) := fun i p hp ↦ by
    obtain ⟨x, ⟨hxA, hxB⟩, hpx⟩ := mem_parabolicGraph.1 hp
    refine ⟨mem_parabolicGraph.2 ⟨x, hxA, hpx⟩, ?_, ?_⟩
    · rw [mem_preimage, mem_closedBall]
      have hproj_a : proj V a = x₀ := by
        rw [← hax₀, ← graphMap_apply, (hg.proj_graphMap hx₀A).1]
      have hproj_p : proj V p = x := by
        rw [← hpx, ← graphMap_apply, (hg.proj_graphMap hxA).1]
      have hproj_blow : proj V (blowUp a (rs i) p) = blowUp x₀ (rs i) x := by
        rw [blowUp_def, proj_dilate_of_isHomogeneousPlane hV, map_sub, hproj_p, hproj_a,
          ← blowUp_def]
      rw [hproj_blow, ← blowUp_add_dilate (hrs_pos i).ne' x₀ b, dist_blowUp x₀ (hrs_pos i)]
      exact (inv_mul_le_iff₀ (hrs_pos i)).2 (mem_closedBall.1 hxB)
    · rw [mem_closedBall, ← blowUp_self a (rs i), dist_blowUp a (hrs_pos i)]
      refine (inv_mul_le_iff₀ (hrs_pos i)).2 ?_
      have hxx₀ : dist x x₀ ≤ rs i * (R + b.homNorm) := by
        have h1 : dist (x₀ + dilate (rs i) b) x₀ = rs i * b.homNorm := by
          rw [dist_eq, add_sub_cancel_left, homNorm_dilate (hrs_pos i).le]
        linarith [dist_triangle x (x₀ + dilate (rs i) b) x₀, mem_closedBall.1 hxB]
      calc dist p a
          = dist (graphMap g x) (graphMap g x₀) := by rw [graphMap_apply, graphMap_apply, hpx, hax₀]
        _ ≤ √(L ^ 2 + 1) * dist x x₀ := dist_graphMap_le hV hg hxA hx₀A
        _ ≤ √(L ^ 2 + 1) * (rs i * (R + b.homNorm)) :=
            mul_le_mul_of_nonneg_left hxx₀ (by positivity)
        _ = rs i * M_rad := by dsimp [M_rad]; ring
  have hshift_tend0 : Tendsto (fun i ↦
      μH[(m : ℝ)] (A ∩ closedBall (x₀ + dilate (rs i) b) (rs i * R)) /
        ENNReal.ofReal (rs i) ^ m) atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun i ↦ δ₀⁻¹ * (cs i • Measure.map (blowUp a (rs i)) μG) K)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hK_tend0 (Or.inr (ENNReal.inv_ne_top.2 hδ₀_pos.ne'))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul0
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev_cs_lo] with i hi
    have hδ_le : δ₀ ≤ (cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m :=
      (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hCup_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 (mul_comm (ENNReal.ofReal C_up) _ ▸ hi)
    have hle_meas : μH[(m : ℝ)] (A ∩ closedBall (x₀ + dilate (rs i) b) (rs i * R)) ≤
        (Measure.map (blowUp a (rs i)) μG) K := by
      rw [Measure.map_apply (continuous_blowUp a (rs i)).measurable hK_comp.isClosed.measurableSet,
        Measure.restrict_apply ((continuous_blowUp a (rs i)).measurable
          hK_comp.isClosed.measurableSet), inter_comm (blowUp a (rs i) ⁻¹' K) G]
      exact (hausdorffMeasure_le_parabolicGraph hV hg inter_subset_left).trans
        (measure_mono (hA_sub i))
    have hrs_ne0 : ENNReal.ofReal (rs i) ^ m ≠ 0 :=
      pow_ne_zero m (ENNReal.ofReal_pos.2 (hrs_pos i)).ne'
    have hrs_netop : ENNReal.ofReal (rs i) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc μH[(m : ℝ)] (A ∩ closedBall (x₀ + dilate (rs i) b) (rs i * R)) /
            ENNReal.ofReal (rs i) ^ m
        ≤ (δ₀⁻¹ * ((cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m)) *
            ((Measure.map (blowUp a (rs i)) μG) K / ENNReal.ofReal (rs i) ^ m) := by
          have h1 : (1 : ℝ≥0∞) ≤ δ₀⁻¹ * ((cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m) := by
            calc (1 : ℝ≥0∞) = δ₀⁻¹ * δ₀ := (ENNReal.inv_mul_cancel hδ₀_pos.ne' hδ₀_fin).symm
              _ ≤ δ₀⁻¹ * ((cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m) := by gcongr
          calc _ = 1 * (μH[(m : ℝ)] (A ∩ closedBall (x₀ + dilate (rs i) b) (rs i * R)) /
                ENNReal.ofReal (rs i) ^ m) := (one_mul _).symm
            _ ≤ _ := mul_le_mul h1 (ENNReal.div_le_div_right hle_meas _) zero_le zero_le
      _ = δ₀⁻¹ * (cs i • Measure.map (blowUp a (rs i)) μG) K := by
          rw [smul_apply, ENNReal.smul_def, smul_eq_mul, div_eq_mul_inv]
          have hrw : (δ₀⁻¹ * ((cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m)) *
              ((Measure.map (blowUp a (rs i)) μG) K * (ENNReal.ofReal (rs i) ^ m)⁻¹) =
              (ENNReal.ofReal (rs i) ^ m * (ENNReal.ofReal (rs i) ^ m)⁻¹) *
                (δ₀⁻¹ * ((cs i : ℝ≥0∞) * (Measure.map (blowUp a (rs i)) μG) K)) := by ring
          rw [hrw, ENNReal.mul_inv_cancel hrs_ne0 hrs_netop, one_mul]
  have hrs_nhds : Tendsto rs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hrs0, Eventually.of_forall hrs_pos⟩
  have hshift_pos := (tendsto_measure_inter_shifted_closedBall_div_pow_of_subset_plane
    hV hAV hx₀A hbV hR_pos hx₀_dens).comp hrs_nhds
  have hpR_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (planeBallConst V m * R ^ m) :=
    ENNReal.ofReal_pos.2 (mul_pos (planeBallConst_pos hV) (pow_pos hR_pos m))
  exact hpR_pos.ne' (tendsto_nhds_unique hshift_pos hshift_tend0)

end Lemma47

/-! ### 2. Lemma 4.8 (`\label{apprtanlm}`): Flat Tangent Rays and Approximate Tangent Planes -/

section Lemma48
variable {n m : ℕ}

private lemma preimage_blowUp_parabolicCone_zero {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    blowUp a r ⁻¹' parabolicCone 0 V s = parabolicCone a V s := by
  ext p
  simp only [mem_preimage, mem_parabolicCone, sub_zero, blowUp_def,
    proj_dilate_of_isHomogeneousPlane hV.orthCompl, homNorm_dilate (inv_nonneg.2 hr.le)]
  rw [← mul_assoc, mul_comm s r⁻¹, mul_assoc]
  exact mul_lt_mul_iff_right₀ (inv_pos.2 hr)

/-- **Lemma 4.8(1) (`\label{apprtanlm}`, `main.tex` lines 503–518)**: if
$E \subseteq \mathbb{P}^n$ is $\mathcal{H}^m$-null-measurable with $\mathcal{H}^m(E) < \infty$,
then at $\mathcal{H}^m$-almost every $a \in E$, whenever $V_a \in P(n, m)$ and an $m$-flat measure
$\lambda_a = c_a \, \mathcal{H}^m \mathbin{\llcorner} V_a$ ($c_a > 0$) span
$\mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} E, a)$, $V_a$ is an approximate tangent $m$-plane
of $E$ at $a$. -/
theorem ae_isParabolicApproxTangentPlaneAt_of_tangentMeasures_eq_flat_ray
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∀ (V : Submodule ℝ (ParabolicSpace n)),
      IsHomogeneousPlane n m V → ∀ (c : ℝ≥0), 0 < c →
        tangentMeasures (μH[(m : ℝ)].restrict E) a =
          {σ | ∃ d : ℝ≥0, 0 < d ∧ σ = d • (c • μH[(m : ℝ)].restrict (V : Set _))} →
        IsParabolicApproxTangentPlaneAt n m E a V := by
  let μ : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict E
  have : IsFiniteMeasure μ := ⟨by simp [μ, hE_fin.lt_top]⟩
  filter_upwards
    [ae_upperDensity_le_one_of_nullMeasurableSet (Nat.cast_nonneg m) hE_meas hE_fin]
    with a ha_up haE V hV c hc_pos hray_c
  let μV : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n))
  have hflat : IsFlatMeasure n m μV :=
    isFlatMeasure_iff.2 ⟨V, hV, 1, zero_lt_one, (one_smul _ _).symm⟩
  obtain ⟨hμV_ne, hμV_loc⟩ := isFlatMeasure_ne_zero_and_locallyFinite hflat
  have : IsLocallyFiniteMeasure μV := hμV_loc
  have hray : tangentMeasures μ a = {σ | ∃ d : ℝ≥0, 0 < d ∧ σ = d • μV} := by
    rw [hray_c]; ext σ; simp only [mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d * c, mul_pos hd hc_pos, by rw [smul_smul]⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d * c⁻¹, mul_pos hd (inv_pos.2 hc_pos),
        by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]⟩
  obtain ⟨_, hball, c₀, _, hv⟩ :=
    tendstoVague_inv_closedBall_smul_map_blowUp_of_hasUniqueTangentMeasure hμV_ne hray
  refine isParabolicApproxTangentPlaneAt_iff.2 ⟨hV, fun s hs ↦ ?_⟩
  let s' : ℝ := min (s / 2) (1 / 2)
  have hs'_pos : 0 < s' := lt_min (half_pos hs) (by norm_num)
  have hs'_le : s' ≤ s := (min_le_left _ _).trans (half_le_self hs.le)
  let K : Set (ParabolicSpace n) := closedBall (0 : ParabolicSpace n) 1 \ parabolicCone 0 V s'
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ParabolicSpace n) 1).of_isClosed_subset
      (isClosed_closedBall.sdiff (isOpen_parabolicCone 0 V s')) sdiff_subset
  let η : ℝ → Measure (ParabolicSpace n) := fun r ↦
    if 0 < r then ((μ (closedBall a r)).toReal⁻¹).toNNReal • Measure.map (blowUp a r) μ else 0
  have : ∀ r, IsLocallyFiniteMeasure (η r) := fun r ↦ by
    dsimp [η]; split_ifs with hr
    · have := isLocallyFiniteMeasure_map_blowUp μ a hr.ne'; infer_instance
    · infer_instance
  have hv_η : TendstoVague (𝓝[>] 0) η (c₀ • μV) := fun f ↦
    (hv f).congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ by simp [η, hr])
  have hμVK0 : (c₀ • μV) K = 0 := by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.restrict_apply hK_comp.isClosed.measurableSet]
    have hsub0 : K ∩ (V : Set (ParabolicSpace n)) ⊆ {0} := fun q ⟨⟨_, hqC⟩, hqV⟩ ↦ by
      rw [mem_singleton_iff]
      by_contra hq0
      apply hqC
      rw [mem_parabolicCone, sub_zero,
        proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl]), homNorm_zero]
      exact mul_pos hs'_pos (homNorm_pos.2 hq0)
    rw [measure_mono_null hsub0 (hausdorffMeasure_singleton_zero_of_one_le hV.bounds.1 0),
      mul_zero]
  have hlimsup0 := (hv_η.limsup_measure_isCompact_le hK_comp).trans_eq hμVK0
  have hratio_tend0 : Tendsto (fun r : ℝ ↦
      μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s') /
        μH[(m : ℝ)] (E ∩ closedBall a r)) (𝓝[>] 0) (𝓝 0) := by
    have hηK0 : Tendsto (fun r : ℝ ↦ η r K) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_le_liminf_of_limsup_le zero_le hlimsup0
    refine hηK0.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    obtain ⟨hpos, hfin⟩ := hball hr
    have htr_pos : 0 < (μ (closedBall a r)).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hpreK : blowUp a r ⁻¹' K = closedBall a r \ parabolicCone a V s' := by
      dsimp [K]
      rw [preimage_blowUp_closedBall a hr 0 1, dilate_zero_right, add_zero,
        mul_one, preimage_blowUp_parabolicCone_zero hV a hr s']
    simp only [η, hr, ↓reduceIte, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [Measure.map_apply (continuous_blowUp a r).measurable hK_comp.isClosed.measurableSet,
      hpreK, Measure.restrict_apply (measurableSet_closedBall.diff
        (isOpen_parabolicCone a V s').measurableSet),
      show (closedBall a r \ parabolicCone a V s') ∩ E =
        (E ∩ closedBall a r) \ parabolicCone a V s' by
        ext p; simp only [mem_inter_iff, Set.mem_sdiff]; tauto,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (inv_nonneg.2 htr_pos.le),
      ENNReal.ofReal_inv_of_pos htr_pos, ENNReal.ofReal_toReal hfin.ne,
      Measure.restrict_apply measurableSet_closedBall, inter_comm (closedBall a r) E,
      div_eq_mul_inv, mul_comm]
  have hup_le : limsup (fun r : ℝ ↦
      μH[(m : ℝ)] (E ∩ closedBall a r) / ENNReal.ofReal r ^ m) (𝓝[>] 0) ≤ (2 : ℝ≥0∞) ^ m := by
    have h20 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have h2top : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    calc limsup (fun r : ℝ ↦ μH[(m : ℝ)] (E ∩ closedBall a r) / ENNReal.ofReal r ^ m) (𝓝[>] 0)
        = (2 : ℝ≥0∞) ^ m * upperDensity (m : ℝ) E a := by
          rw [upperDensity_def, ← ENNReal.limsup_const_mul_of_ne_top h2top]
          refine Filter.limsup_congr (eventually_of_mem self_mem_nhdsWithin fun r (_ : 0 < r) ↦ ?_)
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg m), ENNReal.rpow_natCast,
            ENNReal.rpow_natCast, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl h20) (Or.inl h2top)]
          have hrw : (2 : ℝ≥0∞) ^ m * (μH[(m : ℝ)] (E ∩ closedBall a r) *
              (((2 : ℝ≥0∞) ^ m)⁻¹ * (ENNReal.ofReal r ^ m)⁻¹)) =
              (((2 : ℝ≥0∞) ^ m) * ((2 : ℝ≥0∞) ^ m)⁻¹) *
                (μH[(m : ℝ)] (E ∩ closedBall a r) * (ENNReal.ofReal r ^ m)⁻¹) := by ring
          rw [hrw, ENNReal.mul_inv_cancel h20 h2top, one_mul]
      _ ≤ (2 : ℝ≥0∞) ^ m * 1 := mul_le_mul_of_nonneg_left (ha_up haE) zero_le
      _ = (2 : ℝ≥0∞) ^ m := mul_one _
  have hev_ball_bdd : ∀ᶠ r : ℝ in 𝓝[>] 0,
      μH[(m : ℝ)] (E ∩ closedBall a r) / ENNReal.ofReal r ^ m < (2 : ℝ≥0∞) ^ m + 1 :=
    eventually_lt_of_limsup_lt (hup_le.trans_lt (ENNReal.lt_add_right
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) one_ne_zero))
  have hprod0 : Tendsto (fun r : ℝ ↦ ((2 : ℝ≥0∞) ^ m + 1) *
      (μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s') /
        μH[(m : ℝ)] (E ∩ closedBall a r))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hratio_tend0
      (Or.inr (ENNReal.add_ne_top.2
        ⟨ENNReal.pow_ne_top ENNReal.ofNat_ne_top, ENNReal.one_ne_top⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod0
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin, hev_ball_bdd] with r (hr : 0 < r) hbdd
  obtain ⟨hpos, hfin⟩ := hball hr
  rw [Measure.restrict_apply measurableSet_closedBall, inter_comm] at hpos hfin
  have hsub_cone : (E ∩ closedBall a r) \ parabolicCone a V s ⊆
      (E ∩ closedBall a r) \ parabolicCone a V s' :=
    sdiff_le_sdiff Subset.rfl fun q hq ↦
      mem_parabolicCone.2 ((mem_parabolicCone.1 hq).trans_le
        (mul_le_mul_of_nonneg_right hs'_le (homNorm_nonneg _)))
  calc μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m
      ≤ μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s') / ENNReal.ofReal r ^ m :=
        ENNReal.div_le_div_right (measure_mono hsub_cone) _
    _ = (μH[(m : ℝ)] (E ∩ closedBall a r) / ENNReal.ofReal r ^ m) *
          (μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s') /
            μH[(m : ℝ)] (E ∩ closedBall a r)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        have hrw : (μH[(m : ℝ)] (E ∩ closedBall a r) * (ENNReal.ofReal r ^ m)⁻¹) *
            (μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s') *
              (μH[(m : ℝ)] (E ∩ closedBall a r))⁻¹) =
            (μH[(m : ℝ)] (E ∩ closedBall a r) * (μH[(m : ℝ)] (E ∩ closedBall a r))⁻¹) *
              (μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s') *
                (ENNReal.ofReal r ^ m)⁻¹) := by ring
        rw [hrw, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_mul]
    _ ≤ ((2 : ℝ≥0∞) ^ m + 1) *
          (μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s') /
            μH[(m : ℝ)] (E ∩ closedBall a r)) :=
        mul_le_mul_of_nonneg_right hbdd.le zero_le

/-- **Lemma 4.8(2) (`\label{apprtanlm}`, pointwise form, `main.tex` lines 505, 520–521)**: if
$\mathcal{H}^m(E) < \infty$, $\Theta_*^m(E, a) > 0$, and $V_a$ is an approximate tangent $m$-plane
of $E$ at $a$, then $\mathrm{spt}\,\nu \subseteq V_a$ for every
$\nu \in \mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} E, a)$. -/
theorem support_subset_of_lowerDensity_pos_of_isParabolicApproxTangentPlaneAt
    {E : Set (ParabolicSpace n)} (hE_fin : μH[(m : ℝ)] E ≠ ⊤) {a : ParabolicSpace n}
    (hlo : 0 < lowerDensity (m : ℝ) E a) {V : Submodule ℝ (ParabolicSpace n)}
    (htan : IsParabolicApproxTangentPlaneAt n m E a V)
    {ν : Measure (ParabolicSpace n)} (hν : ν ∈ tangentMeasures (μH[(m : ℝ)].restrict E) a) :
    ν.support ⊆ (V : Set (ParabolicSpace n)) := by
  obtain ⟨hV, hcone⟩ := isParabolicApproxTangentPlaneAt_iff.1 htan
  let μ : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict E
  have : IsFiniteMeasure μ := ⟨by simp [μ, hE_fin.lt_top]⟩
  rcases hν with ⟨_, hνloc, cs, rs, _, hrs_pos, hrs0, hv⟩
  have : IsLocallyFiniteMeasure ν := hνloc
  have : ∀ i, IsLocallyFiniteMeasure (cs i • Measure.map (blowUp a (rs i)) μ) := fun i ↦ by
    have := isLocallyFiniteMeasure_map_blowUp μ a (hrs_pos i).ne'; infer_instance
  let d₀ : ℝ≥0∞ := min (lowerDensity (m : ℝ) E a / 2) 1
  have hd₀_pos : 0 < d₀ := lt_min (ENNReal.div_pos hlo.ne' ENNReal.ofNat_ne_top) zero_lt_one
  have hd₀_fin : d₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hd₀_lt : d₀ < lowerDensity (m : ℝ) E a := by
    rcases eq_or_ne (lowerDensity (m : ℝ) E a) ⊤ with htop | hfin
    · exact hd₀_fin.lt_top.trans_eq htop.symm
    · refine (min_le_left _ _).trans_lt ?_
      have hpos : 0 < (lowerDensity (m : ℝ) E a).toReal := ENNReal.toReal_pos hlo.ne' hfin
      conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_div_of_pos zero_lt_two]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
  have hev_lo_r : ∀ᶠ r : ℝ in 𝓝[>] 0,
      d₀ * ENNReal.ofReal r ^ m ≤ μ (closedBall a r) := by
    have hd₀_lim : d₀ < liminf (fun r : ℝ ↦
        μH[(m : ℝ)] (E ∩ closedBall a r) / ENNReal.ofReal (2 * r) ^ (m : ℝ)) (𝓝[>] 0) := by
      rwa [← lowerDensity_def]
    filter_upwards [self_mem_nhdsWithin, eventually_lt_of_lt_liminf hd₀_lim] with r (hr : 0 < r) hgt
    have hden0 : ENNReal.ofReal (2 * r) ^ (m : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hdentop : ENNReal.ofReal (2 * r) ^ (m : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
        ENNReal.ofReal_ne_top
    have h1 := ((ENNReal.lt_div_iff_mul_lt (Or.inl hden0) (Or.inl hdentop)).1 hgt).le
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
    refine le_trans ?_ h1
    rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r), Real.rpow_natCast,
      ← ENNReal.ofReal_pow hr.le]
    gcongr
    linarith
  have hrs_nhds : Tendsto rs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hrs0, Eventually.of_forall hrs_pos⟩
  have hlimsup_ball := (hv.limsup_measure_isCompact_le
    (isCompact_closedBall (0 : ParabolicSpace n) 1)).trans_lt
    (isCompact_closedBall (0 : ParabolicSpace n) 1).measure_lt_top
  have hev_cs_bdd : ∀ᶠ i in atTop,
      (cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m ≤
        d₀⁻¹ * (ν (closedBall 0 1) + 1) := by
    have hlt_add : limsup (fun i ↦ (cs i • Measure.map (blowUp a (rs i)) μ) (closedBall 0 1))
        atTop < ν (closedBall 0 1) + 1 :=
      (hv.limsup_measure_isCompact_le (isCompact_closedBall 0 1)).trans_lt
        (ENNReal.lt_add_right (isCompact_closedBall (0 : ParabolicSpace n) 1).measure_lt_top.ne
          one_ne_zero)
    filter_upwards [hrs_nhds.eventually hev_lo_r, eventually_lt_of_limsup_lt hlt_add]
      with i hlo_i hhi_i
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, map_blowUp_closedBall_zero μ a (hrs_pos i) 1,
      mul_one] at hhi_i
    calc (cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m
        = d₀⁻¹ * ((cs i : ℝ≥0∞) * (d₀ * ENNReal.ofReal (rs i) ^ m)) := by
          rw [← mul_assoc, mul_comm d₀⁻¹ (cs i : ℝ≥0∞), mul_assoc, ← mul_assoc d₀⁻¹,
            ENNReal.inv_mul_cancel hd₀_pos.ne' hd₀_fin, one_mul]
      _ ≤ d₀⁻¹ * ((cs i : ℝ≥0∞) * μ (closedBall a (rs i))) := by gcongr
      _ ≤ d₀⁻¹ * (ν (closedBall 0 1) + 1) := mul_le_mul_of_nonneg_left hhi_i.le zero_le
  intro q hq_supp
  by_contra hqV
  have hperp_pos : 0 < (proj (orthCompl V) q).homNorm := by
    refine homNorm_pos.2 fun h0 ↦ hqV ?_
    have := proj_orthCompl_apply V q
    rw [h0, eq_comm, sub_eq_zero] at this
    exact this ▸ proj_mem V q
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hperp_pos
  have hq_norm_pos : 0 < q.homNorm := homNorm_pos.2 hq0
  let R : ℝ := q.homNorm + 1
  have hR_pos : 0 < R := by positivity
  let s : ℝ := min ((proj (orthCompl V) q).homNorm / (2 * q.homNorm)) (1 / 2)
  have hs_pos : 0 < s := lt_min (by positivity) (by norm_num)
  let U : Set (ParabolicSpace n) := ball (0 : ParabolicSpace n) R \ closure (parabolicCone 0 V s)
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closure
  have hqU : q ∈ U := by
    refine ⟨mem_ball.2 (by rw [dist_zero_right]; exact lt_add_one _), fun hq_cl ↦ ?_⟩
    have hclosed_le : IsClosed {z : ParabolicSpace n |
        (proj (orthCompl V) z).homNorm ≤ s * z.homNorm} :=
      isClosed_le (continuous_homNorm.comp (proj (orthCompl V)).continuous)
        (continuous_const.mul continuous_homNorm)
    have hle : (proj (orthCompl V) q).homNorm ≤ s * q.homNorm := closure_minimal
      (fun z hz ↦ (by simpa [mem_parabolicCone] using hz : _ < _).le) hclosed_le hq_cl
    have hs_mul : s * q.homNorm ≤ (proj (orthCompl V) q).homNorm / 2 := by
      calc s * q.homNorm
          ≤ ((proj (orthCompl V) q).homNorm / (2 * q.homNorm)) * q.homNorm :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hq_norm_pos.le
        _ = (proj (orthCompl V) q).homNorm / 2 := by field_simp [hq_norm_pos.ne']
    linarith
  have hνU_pos : 0 < ν U := (Measure.mem_support_iff_forall q).1 hq_supp U (hU_open.mem_nhds hqU)
  have hliminf := hv.measure_isOpen_le_liminf hU_open
  let M : ℝ≥0∞ := d₀⁻¹ * (ν (closedBall 0 1) + 1) * ENNReal.ofReal R ^ m
  have hM_fin : M ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hd₀_pos.ne')
      (ENNReal.add_ne_top.2
        ⟨(isCompact_closedBall 0 1).measure_lt_top.ne, ENNReal.one_ne_top⟩))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hrsR_nhds : Tendsto (fun i ↦ rs i * R) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hrs0.mul_const R,
      Eventually.of_forall fun i ↦ mul_pos (hrs_pos i) hR_pos⟩
  have hU_tend0 : Tendsto (fun i ↦ (cs i • Measure.map (blowUp a (rs i)) μ) U) atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun i ↦ M *
        (μH[(m : ℝ)] ((E ∩ closedBall a (rs i * R)) \ parabolicCone a V s) /
          ENNReal.ofReal (rs i * R) ^ m)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ((hcone s hs_pos).comp hrsR_nhds) (Or.inr hM_fin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul0
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev_cs_bdd] with i hbdd_i
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.map_apply (continuous_blowUp a (rs i)).measurable hU_open.measurableSet,
      Measure.restrict_apply ((continuous_blowUp a (rs i)).measurable hU_open.measurableSet)]
    have hsubU : blowUp a (rs i) ⁻¹' U ∩ E ⊆
        (E ∩ closedBall a (rs i * R)) \ parabolicCone a V s := fun p ⟨⟨hp1, hp2⟩, hpE⟩ ↦ by
      have hpB : p ∈ ball a (rs i * R) := by
        have := preimage_blowUp_ball a (hrs_pos i) 0 R
        rw [dilate_zero_right, add_zero] at this
        exact this ▸ hp1
      refine ⟨⟨hpE, ball_subset_closedBall hpB⟩, fun hpC ↦ hp2 ?_⟩
      rw [← preimage_blowUp_parabolicCone_zero hV a (hrs_pos i) s] at hpC
      exact subset_closure hpC
    have hrsR_ne0 : ENNReal.ofReal (rs i * R) ^ m ≠ 0 :=
      pow_ne_zero m (ENNReal.ofReal_pos.2 (mul_pos (hrs_pos i) hR_pos)).ne'
    have hrsR_netop : ENNReal.ofReal (rs i * R) ^ m ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc (cs i : ℝ≥0∞) * μH[(m : ℝ)] (blowUp a (rs i) ⁻¹' U ∩ E)
        ≤ (cs i : ℝ≥0∞) * μH[(m : ℝ)] ((E ∩ closedBall a (rs i * R)) \ parabolicCone a V s) := by
          gcongr
      _ = ((cs i : ℝ≥0∞) * ENNReal.ofReal (rs i) ^ m * ENNReal.ofReal R ^ m) *
            (μH[(m : ℝ)] ((E ∩ closedBall a (rs i * R)) \ parabolicCone a V s) /
              ENNReal.ofReal (rs i * R) ^ m) := by
          have hpow : ENNReal.ofReal (rs i) ^ m * ENNReal.ofReal R ^ m =
              ENNReal.ofReal (rs i * R) ^ m := by
            rw [ENNReal.ofReal_mul (hrs_pos i).le, mul_pow]
          rw [mul_assoc (cs i : ℝ≥0∞), hpow, mul_assoc,
            ENNReal.mul_div_cancel hrsR_ne0 hrsR_netop]
      _ ≤ M * (μH[(m : ℝ)] ((E ∩ closedBall a (rs i * R)) \ parabolicCone a V s) /
            ENNReal.ofReal (rs i * R) ^ m) := by
          dsimp [M]; gcongr
  exact hνU_pos.not_ge (hliminf.trans_eq hU_tend0.liminf_eq)

/-- **Lemma 4.8(2) (`\label{apprtanlm}`, almost-everywhere statement)**: for any set
$E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$, at $\mathcal{H}^m$-almost every
$a \in E$, if $\Theta_*^m(E, a) > 0$ and $V_a$ is an approximate tangent $m$-plane of $E$ at $a$,
then $\mathrm{spt}\,\nu \subseteq V_a$ for every
$\nu \in \mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} E, a)$. -/
theorem ae_support_subset_of_isParabolicApproxTangentPlaneAt
    {E : Set (ParabolicSpace n)} (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → 0 < lowerDensity (m : ℝ) E a →
      ∀ (V : Submodule ℝ (ParabolicSpace n)), IsParabolicApproxTangentPlaneAt n m E a V →
        ∀ ν ∈ tangentMeasures (μH[(m : ℝ)].restrict E) a,
          ν.support ⊆ (V : Set (ParabolicSpace n)) :=
  Eventually.of_forall fun _ _ hlo _ htan _ hν ↦
    support_subset_of_lowerDensity_pos_of_isParabolicApproxTangentPlaneAt hE_fin hlo htan hν

end Lemma48

/-! ### 3. Theorem 4.9 (`\label{densthm}`): Parabolic Density of LG Rectifiable Sets -/

section Theorem49
variable {n m : ℕ}

private lemma ae_density_distortion_of_graph_inter
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) {L : ℝ} (hL : 0 ≤ L)
    {A E : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g)
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ E ∩ parabolicGraph A g →
      ENNReal.ofReal ((L ^ 2 + 1) ^ (-(m : ℝ) / 2) *
          ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)) ≤ lowerDensity (m : ℝ) E p ∧
        upperDensity (m : ℝ) E p ≤ ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2) *
          ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)) := by
  obtain ⟨g', heqOn, hg', hsubG, hclG'⟩ :=
    exists_isClosed_extension_of_isParabolicLipschitzGraphFun hL hg
  let G' : Set (ParabolicSpace n) := parabolicGraph (closure A) g'
  let F : Set (ParabolicSpace n) := E ∩ G'
  let D : Set (ParabolicSpace n) := proj V '' F
  have hD_sub : D ⊆ closure A := by
    rintro _ ⟨p, ⟨_, hpG'⟩, rfl⟩
    obtain ⟨x, hx, hxp⟩ := mem_parabolicGraph.1 hpG'
    rwa [← hxp, ← graphMap_apply, (hg'.proj_graphMap hx).1]
  have hDV : D ⊆ (V : Set (ParabolicSpace n)) :=
    hD_sub.trans (isParabolicLipschitzGraphFun_iff.1 hg').1
  have hF_eq : F = parabolicGraph D g' := by
    ext p; refine ⟨fun hp ↦ ?_, ?_⟩
    · obtain ⟨x, hx, hxp⟩ := mem_parabolicGraph.1 hp.2
      have hxp' : proj V p = x := by rw [← hxp, ← graphMap_apply, (hg'.proj_graphMap hx).1]
      exact mem_parabolicGraph.2 ⟨x, ⟨p, hp, hxp'⟩, hxp⟩
    · rintro hp
      obtain ⟨x, ⟨q, hqF, hqx⟩, hxp⟩ := mem_parabolicGraph.1 hp
      obtain ⟨y, hy, hyq⟩ := mem_parabolicGraph.1 hqF.2
      have hyx : y = x := by
        rw [← hqx, ← hyq, ← graphMap_apply, (hg'.proj_graphMap hy).1]
      rw [← hxp, ← hyx, hyq]; exact hqF
  let cV : ℝ := (2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m
  have hcV_pos : 0 < cV := mul_pos (by positivity) (planeBallConst_pos hV)
  let BadD : Set (ParabolicSpace n) := {x ∈ D | ¬ HasParabolicDensity (m : ℝ) D x
    (ENNReal.ofReal cV)}
  have hBadD_null : μH[(m : ℝ)] BadD = 0 := by
    have hae := ae_hasParabolicDensity_of_subset_plane hV hDV
    rw [ae_iff] at hae
    exact measure_mono_null (fun x hx ↦ not_imp.2 hx) hae
  have hBadF_null : μH[(m : ℝ)] (parabolicGraph BadD g') = 0 := by
    have hle := hausdorffMeasure_parabolicGraph_le (B := BadD) hV hg' (fun _ hx ↦ hD_sub hx.1)
    rw [hBadD_null, mul_zero] at hle
    exact nonpos_iff_eq_zero.1 hle
  have hsdiff_meas : NullMeasurableSet (E \ G') μH[(m : ℝ)] :=
    hE_meas.diff hclG'.measurableSet.nullMeasurableSet
  have hsdiff_fin : μH[(m : ℝ)] (E \ G') ≠ ⊤ :=
    ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hBadF_null,
    ae_hasParabolicDensity_zero_compl_of_nullMeasurableSet (Nat.cast_nonneg m)
      hsdiff_meas hsdiff_fin] with p hp_good hp_compl ⟨hpE, hpG⟩
  have hpF : p ∈ F := ⟨hpE, hsubG hpG⟩
  have hp_not_sdiff : p ∉ E \ G' := fun h ↦ h.2 (hsubG hpG)
  have hcompl0 : HasParabolicDensity (m : ℝ) (E \ G') p 0 := hp_compl hp_not_sdiff
  obtain ⟨x, hxD, hxp⟩ := mem_parabolicGraph.1 (hF_eq ▸ hpF)
  have hx_cl : x ∈ closure A := hD_sub hxD
  have hx_dens : HasParabolicDensity (m : ℝ) D x (ENNReal.ofReal cV) := by
    by_contra hnot
    exact hp_good (mem_parabolicGraph.2 ⟨x, ⟨hxD, hnot⟩, hxp⟩)
  let κ : ℝ := √(L ^ 2 + 1)
  have hκ_pos : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hlo_F : ENNReal.ofReal ((L ^ 2 + 1) ^ (-(m : ℝ) / 2) * cV) ≤
      lowerDensity (m : ℝ) F p := by
    have hr_div : Tendsto (fun r : ℝ ↦ r / κ) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (continuous_id.tendsto (0 : ℝ)).div_const κ),
        eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ div_pos hr hκ_pos⟩
    have hscale : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((L ^ 2 + 1) ^ (-(m : ℝ) / 2)) *
        (μH[(m : ℝ)] (D ∩ closedBall x (r / κ)) / ENNReal.ofReal (2 * (r / κ)) ^ (m : ℝ)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((L ^ 2 + 1) ^ (-(m : ℝ) / 2) * cV))) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.Tendsto.const_mul (hx_dens.comp hr_div) (Or.inr ENNReal.ofReal_ne_top)
    rw [← hscale.liminf_eq, lowerDensity_def]
    refine liminf_le_liminf (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    have hsub_lo : parabolicGraph (D ∩ closedBall x (r / κ)) g' ⊆ F ∩ closedBall p r := by
      rintro q hq
      obtain ⟨y, ⟨hyD, hyB⟩, hyq⟩ := mem_parabolicGraph.1 hq
      refine ⟨hF_eq.symm ▸ mem_parabolicGraph.2 ⟨y, hyD, hyq⟩, mem_closedBall.2 ?_⟩
      calc dist q p
          = dist (graphMap g' y) (graphMap g' x) := by
            rw [graphMap_apply, graphMap_apply, hyq, hxp]
        _ ≤ κ * dist y x := dist_graphMap_le hV hg' (hD_sub hyD) hx_cl
        _ ≤ κ * (r / κ) := mul_le_mul_of_nonneg_left (mem_closedBall.1 hyB) hκ_pos.le
        _ = r := mul_div_cancel₀ r hκ_pos.ne'
    have hmeas_lo := (hausdorffMeasure_le_parabolicGraph hV hg'
      (inter_subset_left.trans hD_sub)).trans (measure_mono hsub_lo)
    have hpow_eq : ENNReal.ofReal ((L ^ 2 + 1) ^ (-(m : ℝ) / 2)) *
        (ENNReal.ofReal (2 * (r / κ)) ^ (m : ℝ))⁻¹ = (ENNReal.ofReal (2 * r) ^ (m : ℝ))⁻¹ := by
      have hκ_pow : (L ^ 2 + 1) ^ (-(m : ℝ) / 2) = (κ ^ (m : ℝ))⁻¹ := by
        dsimp [κ]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          ← Real.rpow_neg (by positivity), neg_div]
      have h1 : ENNReal.ofReal (2 * r) ^ (m : ℝ) =
          ENNReal.ofReal (κ ^ (m : ℝ)) * ENNReal.ofReal (2 * (r / κ)) ^ (m : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hκ_pos.le (by positivity)]
        congr 2; field_simp [hκ_pos.ne']
      have hc0 : ENNReal.ofReal (κ ^ (m : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have hctop : ENNReal.ofReal (κ ^ (m : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [hκ_pow, ENNReal.ofReal_inv_of_pos (by positivity), h1,
        ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), mul_comm]
    rw [div_eq_mul_inv (μH[(m : ℝ)] _), div_eq_mul_inv (μH[(m : ℝ)] _), ← mul_assoc,
      mul_comm (ENNReal.ofReal ((L ^ 2 + 1) ^ (-(m : ℝ) / 2))), mul_assoc, hpow_eq]
    exact mul_le_mul_of_nonneg_right hmeas_lo zero_le
  have hhi_E : upperDensity (m : ℝ) E p ≤
      ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2) * cV) := by
    have hscale : Tendsto (fun r : ℝ ↦
        ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2)) *
          (μH[(m : ℝ)] (D ∩ closedBall x r) / ENNReal.ofReal (2 * r) ^ (m : ℝ)) +
        μH[(m : ℝ)] ((E \ G') ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ (m : ℝ))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2) * cV))) := by
      have h1 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2)) *
          (μH[(m : ℝ)] (D ∩ closedBall x r) / ENNReal.ofReal (2 * r) ^ (m : ℝ)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2) * cV))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.Tendsto.const_mul hx_dens (Or.inr ENNReal.ofReal_ne_top)
      simpa using h1.add hcompl0
    rw [← hscale.limsup_eq, upperDensity_def]
    refine limsup_le_limsup (eventually_of_mem self_mem_nhdsWithin fun r (_ : 0 < r) ↦ ?_)
    have hcovE : E ∩ closedBall p r ⊆
        (F ∩ closedBall p r) ∪ ((E \ G') ∩ closedBall p r) := fun q ⟨hqE, hqB⟩ ↦ by
      by_cases hqG : q ∈ G'
      · exact Or.inl ⟨⟨hqE, hqG⟩, hqB⟩
      · exact Or.inr ⟨⟨hqE, hqG⟩, hqB⟩
    have hsub_hi : F ∩ closedBall p r ⊆ parabolicGraph (D ∩ closedBall x r) g' := by
      rintro q ⟨hqF, hqB⟩
      obtain ⟨y, hyD, hyq⟩ := mem_parabolicGraph.1 (hF_eq ▸ hqF)
      refine mem_parabolicGraph.2 ⟨y, ⟨hyD, mem_closedBall.2 ?_⟩, hyq⟩
      calc dist y x
          ≤ dist (graphMap g' y) (graphMap g' x) := dist_le_dist_graphMap hV hg' (hD_sub hyD) hx_cl
        _ = dist q p := by rw [graphMap_apply, graphMap_apply, hyq, hxp]
        _ ≤ r := mem_closedBall.1 hqB
    have hmeas_hi : μH[(m : ℝ)] (F ∩ closedBall p r) ≤
        ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2)) * μH[(m : ℝ)] (D ∩ closedBall x r) :=
      (measure_mono hsub_hi).trans (hausdorffMeasure_parabolicGraph_le hV hg'
        (inter_subset_left.trans hD_sub))
    calc μH[(m : ℝ)] (E ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ (m : ℝ)
        ≤ (μH[(m : ℝ)] (F ∩ closedBall p r) + μH[(m : ℝ)] ((E \ G') ∩ closedBall p r)) /
            ENNReal.ofReal (2 * r) ^ (m : ℝ) :=
          ENNReal.div_le_div_right ((measure_mono hcovE).trans (measure_union_le _ _)) _
      _ = μH[(m : ℝ)] (F ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ (m : ℝ) +
            μH[(m : ℝ)] ((E \ G') ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ (m : ℝ) :=
          ENNReal.add_div
      _ ≤ ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2)) *
            (μH[(m : ℝ)] (D ∩ closedBall x r) / ENNReal.ofReal (2 * r) ^ (m : ℝ)) +
          μH[(m : ℝ)] ((E \ G') ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ (m : ℝ) := by
          gcongr
          rw [div_eq_mul_inv (μH[(m : ℝ)] _), div_eq_mul_inv (μH[(m : ℝ)] _), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hmeas_hi zero_le
  exact ⟨hlo_F.trans (lowerDensity_mono (m : ℝ) inter_subset_left p), hhi_E⟩

private lemma hasParabolicDensity_of_forall_nat_distortion {E : Set (ParabolicSpace n)}
    {p : ParabolicSpace n} {c : ℝ} (_hc : 0 ≤ c)
    (h : ∀ k : ℕ,
      ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * c) ≤
          lowerDensity (m : ℝ) E p ∧
        upperDensity (m : ℝ) E p ≤
          ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * c)) :
    HasParabolicDensity (m : ℝ) E p (ENNReal.ofReal c) := by
  have hbase : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ 2 + 1) atTop (𝓝 1) := by
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hinv0.pow 2).add tendsto_const_nhds
  have hlo_lim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * c))
      atTop (𝓝 (ENNReal.ofReal c)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (hbase.rpow_const (Or.inl one_ne_zero)).mul tendsto_const_nhds
  have hhi_lim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * c))
      atTop (𝓝 (ENNReal.ofReal c)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (hbase.rpow_const (Or.inl one_ne_zero)).mul tendsto_const_nhds
  have hlo : ENNReal.ofReal c ≤ lowerDensity (m : ℝ) E p :=
    le_of_tendsto' hlo_lim fun k ↦ (h k).1
  have hhi : upperDensity (m : ℝ) E p ≤ ENNReal.ofReal c :=
    ge_of_tendsto' hhi_lim fun k ↦ (h k).2
  exact hasParabolicDensity_iff_lowerDensity_eq_and_upperDensity_eq.2
    ⟨le_antisymm ((lowerDensity_le_upperDensity (m : ℝ) E p).trans hhi) hlo,
     le_antisymm hhi (hlo.trans (lowerDensity_le_upperDensity (m : ℝ) E p))⟩

private lemma ae_of_countable_cover_sdiff_null {μ : Measure (ParabolicSpace n)}
    {E : Set (ParabolicSpace n)} {S : Set (Set (ParabolicSpace n))} (hS_cnt : S.Countable)
    (hS_cov : μ (E \ ⋃₀ S) = 0) {Q : ParabolicSpace n → Prop}
    (hae_G : ∀ G ∈ S, ∀ᵐ p ∂μ, p ∈ E ∩ G → Q p) :
    ∀ᵐ p ∂μ, p ∈ E → Q p := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS_cov,
    (ae_ball_iff hS_cnt).2 hae_G] with p hp_cov hpG hpE
  have hpU : p ∈ ⋃₀ S := by by_contra hnot; exact hp_cov ⟨hpE, hnot⟩
  obtain ⟨G, hGS, hpG_mem⟩ := mem_sUnion.1 hpU
  exact hpG G hGS ⟨hpE, hpG_mem⟩

/-- Horizontal specialization of Theorem 4.9 (`\label{densthm}`): every $\mathcal{H}^m$-null-
measurable horizontally LG $m$-rectifiable set $E$ with $\mathcal{H}^m(E) < \infty$ satisfies
$\Theta^m(E, p) = 1$ for $\mathcal{H}^m$-almost all $p \in E$. -/
theorem ae_hasParabolicDensity_one_of_isHorizontallyLGRectifiable
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) (hE : IsHorizontallyLGRectifiable n m E) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ E → HasParabolicDensity (m : ℝ) E p 1 := by
  have hae_k : ∀ k : ℕ, ∀ᵐ p ∂μH[(m : ℝ)], p ∈ E →
      ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * 1) ≤
          lowerDensity (m : ℝ) E p ∧
        upperDensity (m : ℝ) E p ≤
          ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * 1) := fun k ↦ by
    let Lk : ℝ := ((k : ℝ) + 1)⁻¹
    obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ :=
      isHorizontallyLGRectifiable_iff.1 hE Lk (by positivity)
    refine ae_of_countable_cover_sdiff_null hS_cnt hS_cov fun G hGS ↦ ?_
    obtain ⟨hLk, V, hhV, A, g, hg, rfl⟩ := isHorizontalLipschitzGraphWith_iff.1 (hS_graph G hGS)
    have hc1 : (2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m = 1 := by
      rw [planeBallConst_eq_two_pow hhV, Real.rpow_neg zero_le_two, Real.rpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero m two_ne_zero)]
    simpa only [hc1] using ae_density_distortion_of_graph_inter (Or.inl hhV) hLk.le hg
      hE_meas hE_fin
  filter_upwards [ae_all_iff.2 hae_k] with p hp hpE
  simpa using hasParabolicDensity_of_forall_nat_distortion zero_le_one fun k ↦ hp k hpE

/-- Vertical specialization of Theorem 4.9 (`\label{densthm}`): every $\mathcal{H}^m$-null-
measurable vertically LG $m$-rectifiable set $E$ with $\mathcal{H}^m(E) < \infty$ satisfies
$\Theta^m(E, p) = 2^{-m} v(m)$ for $\mathcal{H}^m$-almost all $p \in E$. -/
theorem ae_hasParabolicDensity_vertical_of_isVerticallyLGRectifiable
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) (hE : IsVerticallyLGRectifiable n m E) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ E →
      HasParabolicDensity (m : ℝ) E p
        (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * verticalBallConst m)) := by
  let cv : ℝ := (2 : ℝ) ^ (-(m : ℝ)) * verticalBallConst m
  have hcv_nonneg : 0 ≤ cv := by
    by_cases hm2 : 2 ≤ m
    · exact mul_nonneg (by positivity) ((verticalBallConst_bounds hm2).1.trans' zero_le_one)
    · have hemp : E \ ⋃₀ ∅ = E := by simp
      obtain ⟨S, _, hS_graph, hS_cov⟩ := isVerticallyLGRectifiable_iff.1 hE 1 zero_lt_one
      have hS_emp : S = ∅ := eq_empty_iff_forall_notMem.2 fun G hG ↦ by
        obtain ⟨_, _, hvV, -⟩ := isVerticalLipschitzGraphWith_iff.1 (hS_graph G hG)
        exact hm2 hvV.1
      rw [hS_emp, hemp] at hS_cov
      exact mul_nonneg (by positivity) (by rw [verticalBallConst_def]; exact ENNReal.toReal_nonneg)
  have hae_k : ∀ k : ℕ, ∀ᵐ p ∂μH[(m : ℝ)], p ∈ E →
      ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * cv) ≤
          lowerDensity (m : ℝ) E p ∧
        upperDensity (m : ℝ) E p ≤
          ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * cv) := fun k ↦ by
    let Lk : ℝ := ((k : ℝ) + 1)⁻¹
    obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ :=
      isVerticallyLGRectifiable_iff.1 hE Lk (by positivity)
    refine ae_of_countable_cover_sdiff_null hS_cnt hS_cov fun G hGS ↦ ?_
    obtain ⟨hLk, V, hvV, A, g, hg, rfl⟩ := isVerticalLipschitzGraphWith_iff.1 (hS_graph G hGS)
    simpa only [cv, planeBallConst_eq_verticalBallConst hvV] using
      ae_density_distortion_of_graph_inter (Or.inr hvV) hLk.le hg hE_meas hE_fin
  filter_upwards [ae_all_iff.2 hae_k] with p hp hpE
  exact hasParabolicDensity_of_forall_nat_distortion hcv_nonneg fun k ↦ hp k hpE

/-- **Theorem 4.9 (`\label{densthm}`, `main.tex` lines 529–537)**: if $E \subseteq \mathbb{P}^n$ is
$\mathcal{H}^m$-null-measurable and LG $m$-rectifiable with $\mathcal{H}^m(E) < \infty$, then at
$\mathcal{H}^m$-almost every $p \in E$ one has $\Theta^m(E, p) = 1$ or
$\Theta^m(E, p) = 2^{-m} v(m)$. -/
theorem ae_hasParabolicDensity_of_isLGRectifiable
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) (hE : IsLGRectifiable n m E) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ E →
      HasParabolicDensity (m : ℝ) E p 1 ∨
        HasParabolicDensity (m : ℝ) E p
          (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * verticalBallConst m)) := by
  let cv : ℝ := (2 : ℝ) ^ (-(m : ℝ)) * verticalBallConst m
  have hae_k : ∀ k : ℕ, ∀ᵐ p ∂μH[(m : ℝ)], p ∈ E →
      (ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * 1) ≤
          lowerDensity (m : ℝ) E p ∧
        upperDensity (m : ℝ) E p ≤
          ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * 1)) ∨
      (2 ≤ m ∧
        ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * cv) ≤
          lowerDensity (m : ℝ) E p ∧
        upperDensity (m : ℝ) E p ≤
          ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * cv)) := fun k ↦ by
    let Lk : ℝ := ((k : ℝ) + 1)⁻¹
    obtain ⟨_, S, hS_cnt, hS_graph, hS_cov⟩ :=
      isParabolicLipRectifiableWith_iff.1 ((isLGRectifiable_iff.1 hE) Lk (by positivity))
    refine ae_of_countable_cover_sdiff_null hS_cnt hS_cov fun G hGS ↦ ?_
    obtain ⟨V, hVG⟩ := isLipschitzGraphWith_iff.1 (hS_graph G hGS)
    obtain ⟨hLk, hV, A, g, hg, rfl⟩ := isLipschitzGraphOver_iff.1 hVG
    filter_upwards [ae_density_distortion_of_graph_inter hV hLk.le hg hE_meas hE_fin]
      with p hp hpEG
    rcases hV with hhV | hvV
    · left
      have hc1 : (2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m = 1 := by
        rw [planeBallConst_eq_two_pow hhV, Real.rpow_neg zero_le_two, Real.rpow_natCast,
          inv_mul_cancel₀ (pow_ne_zero m two_ne_zero)]
      simpa only [hc1] using hp hpEG
    · right
      refine ⟨hvV.1, ?_⟩
      simpa only [cv, planeBallConst_eq_verticalBallConst hvV] using hp hpEG
  filter_upwards [ae_all_iff.2 hae_k] with p hp hpE
  have hbase : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ 2 + 1) atTop (𝓝 1) := by
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hinv0.pow 2).add tendsto_const_nhds
  by_cases hfreq : ∃ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * 1) ≤
          lowerDensity (m : ℝ) E p ∧
        upperDensity (m : ℝ) E p ≤
          ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * 1)
  · left
    have hlo_lim : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * 1))
        atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.tendsto_ofReal ?_
      simpa using hbase.rpow_const (Or.inl one_ne_zero)
    have hhi_lim : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * 1))
        atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.tendsto_ofReal ?_
      simpa using hbase.rpow_const (Or.inl one_ne_zero)
    have hlo : 1 ≤ lowerDensity (m : ℝ) E p :=
      le_of_tendsto_of_frequently hlo_lim (hfreq.mono fun _ hk ↦ hk.1)
    have hhi : upperDensity (m : ℝ) E p ≤ 1 :=
      ge_of_tendsto_of_frequently hhi_lim (hfreq.mono fun _ hk ↦ hk.2)
    exact hasParabolicDensity_iff_lowerDensity_eq_and_upperDensity_eq.2
      ⟨le_antisymm ((lowerDensity_le_upperDensity (m : ℝ) E p).trans hhi) hlo,
       le_antisymm hhi (hlo.trans (lowerDensity_le_upperDensity (m : ℝ) E p))⟩
  · right
    rw [Filter.not_frequently] at hfreq
    have hev_v : ∀ᶠ k : ℕ in atTop, 2 ≤ m ∧
        ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * cv) ≤
          lowerDensity (m : ℝ) E p ∧
        upperDensity (m : ℝ) E p ≤
          ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * cv) := by
      filter_upwards [hfreq] with k hk
      exact (hp k hpE).resolve_left hk
    obtain ⟨k₀, hm2, _, _⟩ := hev_v.exists
    have hcv_pos : 0 < cv := mul_pos (by positivity)
      ((verticalBallConst_bounds hm2).1.trans_lt' zero_lt_one)
    have hlo_lim : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ (-(m : ℝ) / 2)) * cv))
        atTop (𝓝 (ENNReal.ofReal cv)) := by
      refine ENNReal.tendsto_ofReal ?_
      simpa using (hbase.rpow_const (Or.inl one_ne_zero)).mul tendsto_const_nhds
    have hhi_lim : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((((((k : ℝ) + 1)⁻¹) ^ 2 + 1) ^ ((m : ℝ) / 2)) * cv))
        atTop (𝓝 (ENNReal.ofReal cv)) := by
      refine ENNReal.tendsto_ofReal ?_
      simpa using (hbase.rpow_const (Or.inl one_ne_zero)).mul tendsto_const_nhds
    have hlo : ENNReal.ofReal cv ≤ lowerDensity (m : ℝ) E p :=
      le_of_tendsto hlo_lim (hev_v.mono fun _ hk ↦ hk.2.1)
    have hhi : upperDensity (m : ℝ) E p ≤ ENNReal.ofReal cv :=
      ge_of_tendsto hhi_lim (hev_v.mono fun _ hk ↦ hk.2.2)
    exact hasParabolicDensity_iff_lowerDensity_eq_and_upperDensity_eq.2
      ⟨le_antisymm ((lowerDensity_le_upperDensity (m : ℝ) E p).trans hhi) hlo,
       le_antisymm hhi (hlo.trans (lowerDensity_le_upperDensity (m : ℝ) E p))⟩

/-- Value-of-`density` formulation of Theorem 4.9 (`\label{densthm}`). -/
theorem ae_density_eq_of_isLGRectifiable
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) (hE : IsLGRectifiable n m E) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ E →
      density (m : ℝ) E p = 1 ∨
        density (m : ℝ) E p =
          ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * verticalBallConst m) := by
  filter_upwards [ae_hasParabolicDensity_of_isLGRectifiable hE_meas hE_fin hE] with p hp hpE
  exact (hp hpE).imp HasParabolicDensity.density_eq HasParabolicDensity.density_eq

end Theorem49

end

end ParabolicSpace

end Papers.arxiv_2103_16401
