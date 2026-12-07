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

public import Papers.arxiv_2103_16401.ConeRectifiability

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Approximate Tangent $m$-Planes in Parabolic Space

This module formalizes Section 4 (approximate tangent $m$-planes, AD-$m$-regular characterization,
Lemma 4.2 `\label{apprtandist}`, and Lemma 4.3 `\label{apprunique}`) of Pertti Mattila's
*Parabolic rectifiability, tangent planes and tangent measures* (`arXiv:2103.16401v4`):

1. **AD-$m$-regular characterization**: an AD-$m$-regular set $E \subseteq \mathbb{P}^n$ has
   approximate tangent $m$-plane $V \in P(n, m)$ at $a$ iff $((E \setminus \{a\}) \cap B(a, r))
   \setminus X(a, V, s) = \emptyset$ for sufficiently small $r > 0$.
2. **Distance-strip characterization (Lemma 4.2 `\label{apprtandist}`)**: at $\mathcal{H}^m$-a.e.
   $a \in E$ for $\mathcal{H}^m$-measurable finite-measure $E$, $V$ is an approximate tangent
   $m$-plane iff $\lim_{r \to 0^+} r^{-m} \mathcal{H}^m(E \cap B(a, r) \cap \{p : d(p - a, V) \ge
   \delta r\}) = 0$ for all $\delta > 0$.
3. **Almost everywhere uniqueness (Lemma 4.3 `\label{apprunique}`)**: approximate tangent
   $m$-planes of $\mathcal{H}^m$-measurable finite-measure sets are $\mathcal{H}^m$-a.e. unique,
   and in particular horizontal and vertical approximate tangent $m$-planes are $\mathcal{H}^m$-a.e.
   mutually exclusive.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 4 `\label{APPtan}`):
  * Line 408 (AD-$m$-regular remark, repaired):
    `ParabolicSpace.isParabolicApproxTangentPlaneAt_iff_of_isADRegular`.
  * Lemma 4.2 `\label{apprtandist}` (lines 410–422):
    `ParabolicSpace.tendsto_infDist_of_isParabolicApproxTangentPlaneAt`,
    `ParabolicSpace.ae_isParabolicApproxTangentPlaneAt_of_tendsto_infDist`,
    `ParabolicSpace.ae_isParabolicApproxTangentPlaneAt_iff_tendsto_infDist`.
  * Lemma 4.3 `\label{apprunique}` (lines 425–448):
    `ParabolicSpace.ae_unique_isParabolicApproxTangentPlaneAt`,
    `ParabolicSpace.ae_not_hasHorizontal_and_hasVerticalApproxTangentPlaneAt`.

## Formalization notes

* On line 408 of `main.tex`, the equivalence for AD-$m$-regular sets is stated as
  $E \cap B(a, r) \setminus X(a, V, s) = \emptyset$; because $a \notin X(a, V, s)$ when
  $a \in E$, the sharp condition is $((E \setminus \{a\}) \cap B(a, r)) \setminus X(a, V, s) =
  \emptyset$. The repaired characterization is proved below and the counterexample for the literal
  text is formalized in `Papers/arxiv_2103_16401/Counterexamples.lean` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

section ApproxTangentPlanes
variable {n m : ℕ}

private lemma hausdorffMeasure_singleton_eq_zero_of_pos {k : ℕ} (hk : 1 ≤ k)
    (a : ParabolicSpace n) : μH[(k : ℝ)] ({a} : Set (ParabolicSpace n)) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle := ((LipschitzWith.const a).lipschitzOnWith
    (s := ({0} : Set ℝ))).hausdorffMeasure_image_le hk_pos.le
  rwa [show (fun _ : ℝ ↦ a) '' ({0} : Set ℝ) = {a} by simp,
    ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hk_pos, zero_mul, nonpos_iff_eq_zero] at hle

private lemma isClosed_openFamily_measure_le (μ : Measure (ParabolicSpace n))
    (U : ParabolicSpace n → Set (ParabolicSpace n)) (hU_meas : ∀ a, MeasurableSet (U a))
    (hU_nhds : ∀ a z, z ∈ U a → ∀ᶠ b in 𝓝 a, z ∈ U b) (c : ℝ≥0∞) :
    IsClosed {a : ParabolicSpace n | μ (U a) ≤ c} := by
  refine isClosed_of_closure_subset fun a ha ↦ ?_
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 ha
  have hind_le : ∀ z : ParabolicSpace n,
      (U a).indicator (1 : ParabolicSpace n → ℝ≥0∞) z ≤
        liminf (fun j : ℕ ↦ (U (seq j)).indicator (1 : ParabolicSpace n → ℝ≥0∞) z) atTop :=
    fun z ↦ by
      by_cases hz : z ∈ U a
      · have hev : (fun j : ℕ ↦ (U (seq j)).indicator (1 : ParabolicSpace n → ℝ≥0∞) z) =ᶠ[atTop]
            fun _ ↦ (1 : ℝ≥0∞) := by
          filter_upwards [hseq_lim.eventually (hU_nhds a z hz)] with j hj
          exact indicator_of_mem hj _
        rw [indicator_of_mem hz, Pi.one_apply, Filter.liminf_congr hev, liminf_const]
      · rw [indicator_of_notMem hz]; exact zero_le
  calc μ (U a)
      = ∫⁻ z, (U a).indicator 1 z ∂μ := (lintegral_indicator_one (hU_meas a)).symm
    _ ≤ ∫⁻ z, liminf (fun j ↦ (U (seq j)).indicator 1 z) atTop ∂μ := lintegral_mono hind_le
    _ ≤ liminf (fun j ↦ ∫⁻ z, (U (seq j)).indicator 1 z ∂μ) atTop :=
        lintegral_liminf_le fun j ↦ measurable_one.indicator (hU_meas (seq j))
    _ = liminf (fun j ↦ μ (U (seq j))) atTop := by
        congr 1; ext j; exact lintegral_indicator_one (hU_meas (seq j))
    _ ≤ c := Filter.liminf_le_of_frequently_le' (Eventually.of_forall hseq_mem).frequently

/-- **AD-$m$-regular characterization of approximate tangent $m$-planes** (`main.tex` line 408):
if $E \subseteq \mathbb{P}^n$ is AD-$m$-regular and $V \in P(n, m)$, then $V$ is an approximate
tangent $m$-plane of $E$ at $a$ if and only if for every $0 < s < 1$ there exists $r > 0$ such that
$((E \setminus \{a\}) \cap B(a, r)) \setminus X(a, V, s) = \emptyset$. -/
theorem isParabolicApproxTangentPlaneAt_iff_of_isADRegular {E : Set (ParabolicSpace n)}
    (hE : IsADRegular (m : ℝ) E) (a : ParabolicSpace n) {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) :
    IsParabolicApproxTangentPlaneAt n m E a V ↔
      ∀ s : ℝ, 0 < s → s < 1 →
        ∃ r : ℝ, 0 < r ∧ ((E \ {a}) ∩ closedBall a r) \ parabolicCone a V s = ∅ := by
  have hm1 : 1 ≤ m := hV.bounds.1
  rw [isParabolicApproxTangentPlaneAt_iff]
  constructor
  · rintro ⟨_, htan⟩ s hs0 hs1
    by_contra! hne_all
    obtain ⟨c, _, hc_pos, _, hreg⟩ := isADRegular_iff.1 hE
    obtain ⟨p₁, ⟨⟨hp₁E, hp₁a⟩, _⟩, _⟩ := hne_all 1 zero_lt_one
    have hd₁_pos : 0 < dist p₁ a := dist_pos.2 hp₁a
    obtain ⟨p₂, ⟨⟨hp₂E, _⟩, hp₂B⟩, _⟩ := hne_all (dist p₁ a / 2) (half_pos hd₁_pos)
    have hp₁₂_ne : p₁ ≠ p₂ := fun heq ↦ by
      have := mem_closedBall.1 hp₂B
      rw [← heq] at this; linarith
    have hdiam_pos : 0 < ediam E :=
      (edist_pos.2 hp₁₂_ne).trans_le (edist_le_ediam_of_mem hp₁E hp₂E)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_diam⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ENNReal.ofReal δ₂ < ediam E := by
      rcases eq_or_ne (ediam E) ⊤ with htop | hfin
      · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hd_real : 0 < (ediam E).toReal := ENNReal.toReal_pos hdiam_pos.ne' hfin
        refine ⟨(ediam E).toReal / 2, half_pos hd_real, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff hd_real).2 (half_lt_self hd_real)
    let s' : ℝ := s / 2
    let η : ℝ := s / 4
    have hs'_pos : 0 < s' := by dsimp [s']; positivity
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hs'_η : s' * (1 + η) < s - η := by dsimp [s', η]; nlinarith
    let ε₀ : ℝ := c * (η / (1 + η)) ^ m / 2
    have hε₀_pos : 0 < ε₀ := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := Metric.mem_nhdsWithin_iff.1
      ((htan s' hs'_pos).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε₀_pos)))
    let r₀ : ℝ := min (δ₁ / (2 * (1 + η))) (δ₂ / (2 * η))
    have hr₀_pos : 0 < r₀ := by positivity
    obtain ⟨p, ⟨⟨hpE, hpa⟩, hpB⟩, hpC⟩ := hne_all r₀ hr₀_pos
    let d : ℝ := dist p a
    have hd_pos : 0 < d := dist_pos.2 hpa
    have hd_le : d ≤ r₀ := mem_closedBall.1 hpB
    have hp_not_cone : s * d ≤ (proj (orthCompl V) (p - a)).homNorm := by
      simpa [d, dist_eq] using not_lt.1 (mem_parabolicCone.not.1 hpC)
    let ρ : ℝ := η * d
    let R : ℝ := (1 + η) * d
    have hρ_pos : 0 < ρ := mul_pos hη_pos hd_pos
    have hR_pos : 0 < R := by positivity
    have hR_lt : R < δ₁ := by
      have hle : r₀ ≤ δ₁ / (2 * (1 + η)) := min_le_left _ _
      calc R = (1 + η) * d := rfl
        _ ≤ (1 + η) * (δ₁ / (2 * (1 + η))) :=
            mul_le_mul_of_nonneg_left (hd_le.trans hle) (by positivity)
        _ = δ₁ / 2 := by field_simp [(by positivity : (0 : ℝ) < 1 + η).ne']
        _ < δ₁ := half_lt_self hδ₁_pos
    have hρ_diam : ENNReal.ofReal ρ < ediam E := by
      have hle : r₀ ≤ δ₂ / (2 * η) := min_le_right _ _
      have hρ_lt : ρ < δ₂ := by
        calc ρ = η * d := rfl
          _ ≤ η * (δ₂ / (2 * η)) := mul_le_mul_of_nonneg_left (hd_le.trans hle) hη_pos.le
          _ = δ₂ / 2 := by field_simp [hη_pos.ne']
          _ < δ₂ := half_lt_self hδ₂_pos
      exact ((ENNReal.ofReal_lt_ofReal_iff hδ₂_pos).2 hρ_lt).trans hδ₂_diam
    have hsub_ball : E ∩ closedBall p ρ ⊆ (E ∩ closedBall a R) \ parabolicCone a V s' := by
      rintro q ⟨hqE, hqB⟩
      have hqp : dist q p ≤ ρ := mem_closedBall.1 hqB
      have hqa : dist q a ≤ R := by
        dsimp [R, ρ, d] at hqp ⊢; linarith [dist_triangle q p a]
      refine ⟨⟨hqE, mem_closedBall.2 hqa⟩, fun hqC ↦ ?_⟩
      have hq_lt : (proj (orthCompl V) (q - a)).homNorm < s' * R :=
        (mem_parabolicCone.1 hqC).trans_le
          (mul_le_mul_of_nonneg_left (by rwa [← dist_eq]) hs'_pos.le)
      have hproj_diff : (proj (orthCompl V) (q - p)).homNorm ≤ ρ := by
        have h1 := (lipschitzWith_proj_orthCompl hV).dist_le_mul q p
        rw [NNReal.coe_one, one_mul, dist_eq, ← map_sub] at h1
        exact h1.trans hqp
      have htri : (proj (orthCompl V) (p - a)).homNorm ≤
          (proj (orthCompl V) (q - a)).homNorm + (proj (orthCompl V) (q - p)).homNorm := by
        have hsp : proj (orthCompl V) (p - a) =
            proj (orthCompl V) (q - a) + (-proj (orthCompl V) (q - p)) := by
          rw [← map_neg, ← map_add]; congr 1; abel
        rw [hsp]
        exact (homNorm_add_le _ _).trans_eq (by rw [homNorm_neg])
      have hsR_lt : s' * R < (s - η) * d := by
        dsimp [R]; rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hs'_η hd_pos
      dsimp [ρ] at hproj_diff
      linarith
    have hlo := (hreg p hpE ρ hρ_pos hρ_diam).1.trans (measure_mono hsub_ball)
    have hR_in : R ∈ ball (0 : ℝ) δ₁ ∩ Ioi 0 :=
      ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR_pos]; exact hR_lt, hR_pos⟩
    have hhi := hδ₁_spec hR_in
    have hden0 : ENNReal.ofReal R ^ m ≠ 0 :=
      pow_ne_zero m (ENNReal.ofReal_pos.2 hR_pos).ne'
    have hdentop : ENNReal.ofReal R ^ m ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hquot_ge : ENNReal.ofReal (c * (η / (1 + η)) ^ m) ≤
        μH[(m : ℝ)] ((E ∩ closedBall a R) \ parabolicCone a V s') / ENNReal.ofReal R ^ m := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hden0) (Or.inl hdentop),
        ← ENNReal.ofReal_pow hR_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      have heq_alg : c * (η / (1 + η)) ^ m * R ^ m = c * ρ ^ (m : ℝ) := by
        rw [Real.rpow_natCast]
        dsimp [ρ, R]
        rw [mul_pow, mul_pow, div_pow]
        field_simp [(by positivity : (0 : ℝ) < 1 + η).ne']
      exact heq_alg ▸ hlo
    have hlt_eps := hquot_ge.trans_lt hhi
    have hreal_lt := (ENNReal.ofReal_lt_ofReal_iff hε₀_pos).1 hlt_eps
    dsimp [ε₀] at hreal_lt
    linarith [show 0 < c * (η / (1 + η)) ^ m by positivity]
  · intro hempty
    refine ⟨hV, fun s hs ↦ ?_⟩
    let s' : ℝ := min s (1 / 2)
    have hs'0 : 0 < s' := lt_min hs (by norm_num)
    have hs'1 : s' < 1 := (min_le_right s (1 / 2)).trans_lt (by norm_num)
    obtain ⟨r₀, hr₀, hsub_empty⟩ := hempty s' hs'0 hs'1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hr_lt⟩
    have hsub : (E ∩ closedBall a r) \ parabolicCone a V s ⊆ {a} := by
      rintro q ⟨⟨hqE, hqB⟩, hqC⟩
      by_contra hqa
      have hmem : q ∈ ((E \ {a}) ∩ closedBall a r₀) \ parabolicCone a V s' :=
        ⟨⟨⟨hqE, hqa⟩, closedBall_subset_closedBall hr_lt.le hqB⟩,
          fun hc ↦ hqC (parabolicCone_mono (min_le_left s (1 / 2)) hc)⟩
      rw [hsub_empty] at hmem; exact hmem
    have h0 : μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) = 0 :=
      measure_mono_null hsub (hausdorffMeasure_singleton_eq_zero_of_pos hm1 a)
    simp [h0]

/-- **Lemma 4.2, forward direction (`\label{apprtandist}`, `main.tex` lines 411–414)**: if
$V \in P(n, m)$ is an approximate tangent $m$-plane of $E \subseteq \mathbb{P}^n$ at $a$, then for
every $\delta > 0$,
$\lim_{r \to 0^+} r^{-m} \mathcal{H}^m(E \cap B(a, r) \cap \{p : d(p - a, V) \ge \delta r\}) = 0$.
-/
theorem tendsto_infDist_of_isParabolicApproxTangentPlaneAt {E : Set (ParabolicSpace n)}
    {a : ParabolicSpace n} {V : Submodule ℝ (ParabolicSpace n)}
    (h : IsParabolicApproxTangentPlaneAt n m E a V) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r : ℝ ↦
      μH[(m : ℝ)] (E ∩ closedBall a r ∩
        {p : ParabolicSpace n | δ * r ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n))}) /
        ENNReal.ofReal r ^ m)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hV, htan⟩ := isParabolicApproxTangentPlaneAt_iff.1 h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htan δ hδ)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
  refine ENNReal.div_le_div_right (measure_mono ?_) _
  rintro p ⟨hpEB, hpDist⟩
  refine ⟨hpEB, fun hpC ↦ ?_⟩
  have hlt := (mem_parabolicCone_iff_infDist hV).1 hpC
  have hpa : (p - a).homNorm ≤ r := mem_closedBall.1 hpEB.2
  exact not_lt_of_ge hpDist (hlt.trans_le (mul_le_mul_of_nonneg_left hpa hδ.le))

/-- **Lemma 4.2, converse direction (`\label{apprtandist}`, `main.tex` line 415)**: for any
$\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$, at
$\mathcal{H}^m$-almost every $a \in E$, if $V \in P(n, m)$ satisfies `\eqref{apptaneq}` for every
$\delta > 0$, then $V$ is an approximate tangent $m$-plane of $E$ at $a$. -/
theorem ae_isParabolicApproxTangentPlaneAt_of_tendsto_infDist {E : Set (ParabolicSpace n)}
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∀ V : Submodule ℝ (ParabolicSpace n),
      IsHomogeneousPlane n m V →
      (∀ δ : ℝ, 0 < δ → Tendsto (fun r : ℝ ↦
        μH[(m : ℝ)] (E ∩ closedBall a r ∩
          {p : ParabolicSpace n |
            δ * r ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n))}) /
          ENNReal.ofReal r ^ m)
        (𝓝[>] 0) (𝓝 0)) →
      IsParabolicApproxTangentPlaneAt n m E a V := by
  filter_upwards [ae_upperDensity_le_one_of_nullMeasurableSet (Nat.cast_nonneg m) hE_meas hE_fin]
    with a ha_dens haE V hV hlim
  have hm1 : 1 ≤ m := hV.bounds.1
  have hd_lt_two : upperDensity (m : ℝ) E a < 2 :=
    (ha_dens haE).trans_lt (by norm_num)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_spec⟩ :=
    Metric.mem_nhdsWithin_iff.1 (eventually_lt_of_limsup_lt hd_lt_two)
  refine isParabolicApproxTangentPlaneAt_iff.2 ⟨hV, fun s hs ↦ ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro η_target hη_target
  have hη2_pos : 0 < η_target / 2 := ENNReal.div_pos hη_target.ne' ENNReal.ofNat_ne_top
  obtain ⟨ε, hε_pos, hε_pow⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ((4 * ε) ^ m) ≤ η_target / 2 := by
    by_cases htop : η_target = ⊤
    · exact ⟨1 / 8, by norm_num, by
        rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]; exact le_top⟩
    · have hη2_top : η_target / 2 ≠ ⊤ :=
        (ENNReal.div_lt_top htop (by norm_num)).ne
      let δ_r : ℝ := (η_target / 2).toReal
      have hδr_pos : 0 < δ_r := ENNReal.toReal_pos hη2_pos.ne' hη2_top
      let ε : ℝ := min (1 / 8) (δ_r / 8)
      have hε_p : 0 < ε := lt_min (by norm_num) (by positivity)
      refine ⟨ε, hε_p, ?_⟩
      rw [← ENNReal.ofReal_toReal hη2_top]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4ε_le1 : 4 * ε ≤ 1 := by
        have := min_le_left (1 / 8) (δ_r / 8); change ε ≤ 1 / 8 at this; linarith
      have h4ε_δ : 4 * ε ≤ δ_r := by
        have := min_le_right (1 / 8) (δ_r / 8); change ε ≤ δ_r / 8 at this; linarith
      exact ((pow_le_pow_of_le_one (by positivity) h4ε_le1 hm1).trans_eq (pow_one _)).trans h4ε_δ
  have hev1 := (hlim (ε * s) (mul_pos hε_pos hs)).eventually (gt_mem_nhds hη2_pos)
  filter_upwards [hev1, Ioo_mem_nhdsGT (div_pos hρ₀_pos hε_pos)] with r hr1 ⟨hr0, hr_lt⟩
  have hsub : (E ∩ closedBall a r) \ parabolicCone a V s ⊆
      (E ∩ closedBall a r ∩
        {p | (ε * s) * r ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n))}) ∪
      (E ∩ closedBall a (ε * r)) := by
    rintro p ⟨hpEB, hpC⟩
    by_cases hball : p ∈ closedBall a (ε * r)
    · exact Or.inr ⟨hpEB.1, hball⟩
    · left
      refine ⟨hpEB, ?_⟩
      have hgt : ε * r < (p - a).homNorm := not_le.1 (mem_closedBall.not.1 hball)
      have hge := not_lt.1 ((mem_parabolicCone_iff_infDist hV).not.1 hpC)
      exact (by nlinarith : (ε * s) * r ≤ s * (p - a).homNorm).trans hge
  have h2_bound : μH[(m : ℝ)] (E ∩ closedBall a (ε * r)) / ENNReal.ofReal r ^ m ≤
      η_target / 2 := by
    have hερ_pos : 0 < ε * r := mul_pos hε_pos hr0
    have hερ_lt : ε * r < ρ₀ := (lt_div_iff₀' hε_pos).1 hr_lt
    have h_in : ε * r ∈ ball (0 : ℝ) ρ₀ ∩ Ioi 0 :=
      ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hερ_pos]; exact hερ_lt, hερ_pos⟩
    have hlt2 := hρ₀_spec h_in
    have hden0 : ENNReal.ofReal (2 * (ε * r)) ^ (m : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hdentop : ENNReal.ofReal (2 * (ε * r)) ^ (m : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
        ENNReal.ofReal_ne_top
    have hmeas_le : μH[(m : ℝ)] (E ∩ closedBall a (ε * r)) ≤
        ENNReal.ofReal ((4 * ε * r) ^ m) := by
      have h1 := ((ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdentop)).1 hlt2).le
      rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * (ε * r)), Real.rpow_natCast,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul (by positivity)] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2_pow : (2 : ℝ) ≤ 2 ^ m := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1
      have hle_mul := mul_le_mul_of_nonneg_right h2_pow (by positivity : 0 ≤ (2 * (ε * r)) ^ m)
      have heq_4 : (2 : ℝ) ^ m * (2 * (ε * r)) ^ m = (4 * ε * r) ^ m := by
        rw [← mul_pow]; congr 1; ring
      linarith
    have hr_pow_pos : 0 < r ^ m := pow_pos hr0 m
    calc μH[(m : ℝ)] (E ∩ closedBall a (ε * r)) / ENNReal.ofReal r ^ m
        ≤ ENNReal.ofReal ((4 * ε * r) ^ m) / ENNReal.ofReal (r ^ m) := by
          rw [ENNReal.ofReal_pow hr0.le]
          exact ENNReal.div_le_div_right hmeas_le _
      _ = ENNReal.ofReal ((4 * ε * r) ^ m / r ^ m) := (ENNReal.ofReal_div_of_pos hr_pow_pos).symm
      _ = ENNReal.ofReal ((4 * ε) ^ m) := by
          congr 1; rw [mul_pow, mul_div_cancel_right₀ _ hr_pow_pos.ne']
      _ ≤ η_target / 2 := hε_pow
  calc μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m
      ≤ (μH[(m : ℝ)] (E ∩ closedBall a r ∩
            {p | (ε * s) * r ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n))}) +
          μH[(m : ℝ)] (E ∩ closedBall a (ε * r))) / ENNReal.ofReal r ^ m :=
        ENNReal.div_le_div_right ((measure_mono hsub).trans (measure_union_le _ _)) _
    _ = μH[(m : ℝ)] (E ∩ closedBall a r ∩
          {p | (ε * s) * r ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n))}) /
            ENNReal.ofReal r ^ m +
        μH[(m : ℝ)] (E ∩ closedBall a (ε * r)) / ENNReal.ofReal r ^ m := ENNReal.add_div
    _ ≤ η_target / 2 + η_target / 2 := add_le_add hr1.le h2_bound
    _ = η_target := ENNReal.add_halves η_target

/-- **Lemma 4.2, combined characterization (`\label{apprtandist}`, `main.tex` lines 410–416)**: at
$\mathcal{H}^m$-almost every $a \in E$, a homogeneous plane $V \in P(n, m)$ is an approximate
tangent $m$-plane of $E$ at $a$ if and only if `\eqref{apptaneq}` holds for all $\delta > 0$. -/
theorem ae_isParabolicApproxTangentPlaneAt_iff_tendsto_infDist {E : Set (ParabolicSpace n)}
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∀ V : Submodule ℝ (ParabolicSpace n),
      IsHomogeneousPlane n m V →
      (IsParabolicApproxTangentPlaneAt n m E a V ↔
        ∀ δ : ℝ, 0 < δ → Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] (E ∩ closedBall a r ∩
            {p : ParabolicSpace n |
              δ * r ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n))}) /
            ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0)) := by
  filter_upwards [ae_isParabolicApproxTangentPlaneAt_of_tendsto_infDist hE_meas hE_fin]
    with a ha haE V hV
  exact ⟨fun h δ hδ ↦ tendsto_infDist_of_isParabolicApproxTangentPlaneAt h hδ, ha haE V hV⟩

private lemma exists_cone_inter_proj_orthCompl_le {V V' : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (hV' : IsHomogeneousPlane n m V')
    (hW_split : V ⊓ V' ≤ horizontalHyperplane n ∨ verticalAxis n ≤ V ⊓ V')
    {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ a p : ParabolicSpace n,
      p ∈ parabolicCone a V s → p ∈ parabolicCone a V' s →
        (proj (orthCompl (V ⊓ V')) (p - a)).homNorm < η * (p - a).homNorm := by
  let W : Submodule ℝ (ParabolicSpace n) := V ⊓ V'
  let K : Set (ParabolicSpace n) :=
    sphere (0 : ParabolicSpace n) 1 ∩ {u | η ≤ (proj (orthCompl W) u).homNorm}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ParabolicSpace n) 1).of_isClosed_subset
      (isClosed_sphere.inter
        (isClosed_le continuous_const (continuous_homNorm.comp (proj (orthCompl W)).continuous)))
      (inter_subset_left.trans sphere_subset_closedBall)
  let φ (u : ParabolicSpace n) : ℝ :=
    max (proj (orthCompl V) u).homNorm (proj (orthCompl V') u).homNorm
  have hφ_cont : Continuous φ :=
    (continuous_homNorm.comp (proj (orthCompl V)).continuous).max
      (continuous_homNorm.comp (proj (orthCompl V')).continuous)
  have hφ_pos : ∀ u ∈ K, 0 < φ u := fun u hu ↦ by
    by_contra hle
    have h0 := not_lt.1 hle
    have huO1 : (proj (orthCompl V) u).homNorm = 0 :=
      le_antisymm ((le_max_left _ _).trans h0) (homNorm_nonneg _)
    have huO2 : (proj (orthCompl V') u).homNorm = 0 :=
      le_antisymm ((le_max_right _ _).trans h0) (homNorm_nonneg _)
    have huV : u ∈ V := by
      rw [← orthCompl_orthCompl V, ← proj_eq_zero_iff]
      exact homNorm_eq_zero.1 huO1
    have huV' : u ∈ V' := by
      rw [← orthCompl_orthCompl V', ← proj_eq_zero_iff]
      exact homNorm_eq_zero.1 huO2
    have huW : proj (orthCompl W) u = 0 :=
      proj_eq_zero_iff.2 (by rw [orthCompl_orthCompl]; exact ⟨huV, huV'⟩)
    have hu_norm0 : (proj (orthCompl W) u).homNorm = 0 := by rw [huW, homNorm_zero]
    have hu_ge : η ≤ (proj (orthCompl W) u).homNorm := hu.2
    linarith
  obtain ⟨s, hs0, hs1, hs_min⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ u ∈ K, s ≤ φ u := by
    rcases K.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun u hu ↦ by rw [hemp] at hu; exact hu.elim⟩
    · obtain ⟨u₀, hu₀K, hu₀_min⟩ := hK_comp.exists_isMinOn hne hφ_cont.continuousOn
      exact ⟨min (1 / 2) (φ u₀), lt_min (by norm_num) (hφ_pos u₀ hu₀K),
        (min_le_left _ _).trans_lt (by norm_num),
        fun u hu ↦ (min_le_right _ _).trans (hu₀_min hu)⟩
  have hOW_split : orthCompl W ≤ horizontalHyperplane n ∨ verticalAxis n ≤ orthCompl W := by
    rcases hW_split with hWH | hTW
    · exact Or.inr (by simpa only [orthCompl_horizontalHyperplane] using orthCompl_anti hWH)
    · exact Or.inl (by simpa only [orthCompl_verticalAxis] using orthCompl_anti hTW)
  refine ⟨s, hs0, hs1, fun a p hpV hpV' ↦ ?_⟩
  have hpa : p ≠ a := fun heq ↦ self_notMem_parabolicCone a V s (heq ▸ hpV)
  let d : ℝ := (p - a).homNorm
  have hd_pos : 0 < d := homNorm_pos.2 (sub_ne_zero.2 hpa)
  let u : ParabolicSpace n := dilate d⁻¹ (p - a)
  have hu_S₁ : u ∈ sphere (0 : ParabolicSpace n) 1 := by
    rw [mem_sphere, ParabolicSpace.dist_zero_right, homNorm_dilate (inv_nonneg.2 hd_pos.le),
      inv_mul_cancel₀ hd_pos.ne']
  have hdV : (proj (orthCompl V) u).homNorm < s := by
    rw [show u = dilate d⁻¹ (p - a) from rfl, proj_dilate_of_isHomogeneousPlane hV.orthCompl,
      homNorm_dilate (inv_nonneg.2 hd_pos.le)]
    exact (inv_mul_lt_iff₀ hd_pos).2 ((mem_parabolicCone.1 hpV).trans_eq (mul_comm s d))
  have hdV' : (proj (orthCompl V') u).homNorm < s := by
    rw [show u = dilate d⁻¹ (p - a) from rfl, proj_dilate_of_isHomogeneousPlane hV'.orthCompl,
      homNorm_dilate (inv_nonneg.2 hd_pos.le)]
    exact (inv_mul_lt_iff₀ hd_pos).2 ((mem_parabolicCone.1 hpV').trans_eq (mul_comm s d))
  have hu_not_K : u ∉ K := fun huK ↦ (max_lt hdV hdV').not_ge (hs_min u huK)
  have hu_W : (proj (orthCompl W) u).homNorm < η := not_le.1 fun hge ↦ hu_not_K ⟨hu_S₁, hge⟩
  rw [show u = dilate d⁻¹ (p - a) from rfl,
    proj_dilate_of_le_horizontal_or_verticalAxis_le hOW_split,
    homNorm_dilate (inv_nonneg.2 hd_pos.le)] at hu_W
  exact ((inv_mul_lt_iff₀ hd_pos).1 hu_W).trans_eq (mul_comm d η)

private lemma inf_homogeneousPlane_bot_or_lt {V V' : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (hV' : IsHomogeneousPlane n m V') (hne : V ≠ V') :
    V ⊓ V' = ⊥ ∨ ∃ k : ℕ, k < m ∧ IsHomogeneousPlane n k (V ⊓ V') := by
  let W : Submodule ℝ (ParabolicSpace n) := V ⊓ V'
  have hhom : IsHomogeneousAddSubgroup W.toAddSubgroup :=
    ⟨isClosed_submodule W, fun r _ _ hp ↦ ⟨hV.dilate_mem r hp.1, hV'.dilate_mem r hp.2⟩⟩
  have hnot_le : ¬ V ≤ V' := fun hle ↦ hne <| by
    rcases hV with hhV | hvV <;> rcases hV' with hhV' | hvV'
    · exact Submodule.eq_of_le_of_finrank_eq hle (hhV.2.2.2.trans hhV'.2.2.2.symm)
    · exfalso
      have hsub : V ≤ V' ⊓ horizontalHyperplane n := le_inf hle hhV.2.2.1
      have hdim := Submodule.finrank_mono hsub
      rw [hhV.2.2.2, hvV'.finrank_inf_horizontalHyperplane] at hdim
      have := hvV'.1; omega
    · exfalso
      exact one_ne_zero (hhV'.2.2.1 (hle (hvV.2.2.1 (inrLM_mem_verticalAxis 1))))
    · exact Submodule.eq_of_le_of_finrank_eq hle (hvV.2.2.2.trans hvV'.2.2.2.symm)
  have hdim_lt : finrank ℝ W < finrank ℝ V :=
    lt_of_le_of_ne (Submodule.finrank_mono inf_le_left) fun heq ↦
      hnot_le (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_eq inf_le_left heq))
  rcases isHomogeneousAddSubgroup_iff.1 hhom with hbot | htop | ⟨k, W₀, hW₀, hset⟩
  · left; ext x; exact AddSubgroup.ext_iff.1 hbot x
  · exfalso
    have hW_top : W = ⊤ := by ext x; exact AddSubgroup.ext_iff.1 htop x
    exact hV.ne_top (top_unique (hW_top ▸ inf_le_left))
  · right
    have hW_eq : W = W₀ := SetLike.coe_injective hset
    rw [← hW_eq] at hW₀
    refine ⟨k, ?_, hW₀⟩
    rcases hW₀ with hhW | hvW
    · rcases hV with hhV | hvV
      · have := hhW.2.2.2; have := hhV.2.2.2; omega
      · have hsub : W ≤ V ⊓ horizontalHyperplane n := le_inf inf_le_left hhW.2.2.1
        have hle := Submodule.finrank_mono hsub
        rw [hhW.2.2.2, hvV.finrank_inf_horizontalHyperplane] at hle
        have := hvV.1; omega
    · rcases hV with hhV | hvV
      · exfalso
        have hTW : verticalAxis n ≤ V := hvW.2.2.1.trans inf_le_left
        exact one_ne_zero (hhV.2.2.1 (hTW (inrLM_mem_verticalAxis 1)))
      · have := hvW.1; have := hvW.2.2.2; have := hvV.2.2.2; omega

/-- **Lemma 4.3 (`\label{apprunique}`, `main.tex` lines 425–427)**: if
$E \subseteq \mathbb{P}^n$ is $\mathcal{H}^m$-null-measurable with $\mathcal{H}^m(E) < \infty$,
then at $\mathcal{H}^m$-almost every point of $E$ where an approximate tangent $m$-plane of $E$
exists, it is unique. -/
theorem ae_unique_isParabolicApproxTangentPlaneAt {E : Set (ParabolicSpace n)}
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∀ V V' : Submodule ℝ (ParabolicSpace n),
      IsParabolicApproxTangentPlaneAt n m E a V →
      IsParabolicApproxTangentPlaneAt n m E a V' → V = V' := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine Eventually.of_forall fun a _ V _ hV _ ↦ ?_
    exact False.elim (by have := (isParabolicApproxTangentPlaneAt_iff.1 hV).1.bounds.1; omega)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let μ : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict E
  let r_seq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let C_reg (j : ℕ) : Set (ParabolicSpace n) :=
    {p | ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < r_seq j →
      μ (ball p (q : ℝ)) ≤ ENNReal.ofReal ((5 / 2 * (q : ℝ)) ^ m)}
  have hC_closed : ∀ j, IsClosed (C_reg j) := fun j ↦ by
    simp only [C_reg, Set.ofPred_forall]
    refine isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_openFamily_measure_le μ (fun p ↦ ball p (q : ℝ))
        (fun _ ↦ isOpen_ball.measurableSet)
        (fun a z hz ↦ (isOpen_lt (continuous_const.dist continuous_id)
          continuous_const).mem_nhds (mem_ball.1 hz)) _
  let E_piece (j : ℕ) : Set (ParabolicSpace n) := E ∩ C_reg j
  have hEj_meas : ∀ j, NullMeasurableSet (E_piece j) μH[(m : ℝ)] := fun j ↦
    hE_meas.inter (hC_closed j).nullMeasurableSet
  have hEj_fin : ∀ j, μH[(m : ℝ)] (E_piece j) ≠ ⊤ := fun j ↦
    ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
  have hEj_growth : ∀ j : ℕ, ∀ p ∈ E_piece j, ∀ r : ℝ, 0 < r → r < (5 / 6) * r_seq j →
      μH[(m : ℝ)] (E_piece j ∩ closedBall p r) ≤ ENNReal.ofReal ((3 * r) ^ m) :=
    fun j p hp r hr0 hr_lt ↦ by
      obtain ⟨q, hrq, hq_lt⟩ := exists_rat_btwn (by linarith : r < (6 / 5) * r)
      have hq_pos : 0 < (q : ℝ) := hr0.trans hrq
      have hq_rj : (q : ℝ) < r_seq j := by linarith
      have hsub : E_piece j ∩ closedBall p r ⊆ ball p (q : ℝ) ∩ E := fun z ⟨hzE, hzB⟩ ↦
        ⟨mem_ball.2 ((mem_closedBall.1 hzB).trans_lt hrq), hzE.1⟩
      calc μH[(m : ℝ)] (E_piece j ∩ closedBall p r)
          ≤ μH[(m : ℝ)] (ball p (q : ℝ) ∩ E) := measure_mono hsub
        _ = μ (ball p (q : ℝ)) := (Measure.restrict_apply isOpen_ball.measurableSet).symm
        _ ≤ ENNReal.ofReal ((5 / 2 * (q : ℝ)) ^ m) := hp.2 q hq_pos hq_rj
        _ ≤ ENNReal.ofReal ((3 * r) ^ m) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) m)
  have hae_cov : ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ j : ℕ, a ∈ E_piece j := by
    filter_upwards [ae_upperDensity_le_one_of_nullMeasurableSet (Nat.cast_nonneg m) hE_meas hE_fin]
      with a ha_dens haE
    have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal ((5 / 4 : ℝ) ^ m) := by
      rw [← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have hle : (5 / 4 : ℝ) ^ 1 ≤ (5 / 4 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hm1
      linarith
    obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ :=
      Metric.mem_nhdsWithin_iff.1 (eventually_lt_of_limsup_lt ((ha_dens haE).trans_lt hgt1))
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ₀_pos
    refine ⟨j, haE, fun q hq_pos hq_rj ↦ ?_⟩
    have hq_in : (q : ℝ) ∈ ball (0 : ℝ) δ₀ ∩ Ioi 0 :=
      ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq_pos]; exact hq_rj.trans hj, hq_pos⟩
    have hlt := hδ₀_spec hq_in
    have hden0 : ENNReal.ofReal (2 * (q : ℝ)) ^ (m : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hdentop : ENNReal.ofReal (2 * (q : ℝ)) ^ (m : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
        ENNReal.ofReal_ne_top
    have hle_cb : μH[(m : ℝ)] (E ∩ closedBall a (q : ℝ)) ≤
        ENNReal.ofReal ((5 / 2 * (q : ℝ)) ^ m) := by
      have h1 := ((ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdentop)).1 hlt).le
      rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * (q : ℝ)), Real.rpow_natCast,
        ← ENNReal.ofReal_mul (by positivity)] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1; rw [← mul_pow]; ring
    calc μ (ball a (q : ℝ)) = μH[(m : ℝ)] (ball a (q : ℝ) ∩ E) :=
          Measure.restrict_apply isOpen_ball.measurableSet
      _ ≤ μH[(m : ℝ)] (E ∩ closedBall a (q : ℝ)) :=
          measure_mono fun z ⟨hzB, hzE⟩ ↦ ⟨hzE, ball_subset_closedBall hzB⟩
      _ ≤ ENNReal.ofReal ((5 / 2 * (q : ℝ)) ^ m) := hle_cb
  have hpiece_bad : ∀ j : ℕ, ∀ a ∈ E_piece j, ∀ V V' : Submodule ℝ (ParabolicSpace n),
      IsParabolicApproxTangentPlaneAt n m E a V →
      IsParabolicApproxTangentPlaneAt n m E a V' → V ≠ V' →
      upperDensity (m : ℝ) (E_piece j) a < ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) :=
    fun j a ha V V' htanV htanV' hne ↦ by
      obtain ⟨hV, hlimV⟩ := isParabolicApproxTangentPlaneAt_iff.1 htanV
      obtain ⟨hV', hlimV'⟩ := isParabolicApproxTangentPlaneAt_iff.1 htanV'
      let W : Submodule ℝ (ParabolicSpace n) := V ⊓ V'
      have hW_class := inf_homogeneousPlane_bot_or_lt hV hV' hne
      have hW_split : W ≤ horizontalHyperplane n ∨ verticalAxis n ≤ W := by
        rcases hW_class with hbot | ⟨k, _, hW⟩
        · exact Or.inl (by change V ⊓ V' ≤ _; rw [hbot]; exact bot_le)
        · exact hW.elim (fun h ↦ Or.inl h.2.2.1) (fun h ↦ Or.inr h.2.2.1)
      have hstrip_ex : ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r < (5 / 6) * r_seq j →
          μH[(m : ℝ)] (E_piece j ∩ closedBall a r ∩
            {p | (proj (orthCompl W) (p - a)).homNorm ≤ η * r}) ≤
              ENNReal.ofReal ((1 / 4) * r ^ m) := by
        rcases hW_class with hbot | ⟨k, hkm, hW⟩
        · refine ⟨1 / 25, by norm_num, fun r hr0 hr_lt ↦ ?_⟩
          have hsub : E_piece j ∩ closedBall a r ∩
              {p | (proj (orthCompl W) (p - a)).homNorm ≤ (1 / 25) * r} ⊆
              E_piece j ∩ closedBall a ((1 / 25) * r) := by
            rintro p ⟨⟨hpE, _⟩, hpDist⟩
            change (proj (orthCompl W) (p - a)).homNorm ≤ (1 / 25) * r at hpDist
            have hW_bot : orthCompl W = ⊤ := by rw [← orthCompl_bot]; congr 1
            rw [hW_bot, proj_of_mem Submodule.mem_top, ← dist_eq] at hpDist
            exact ⟨hpE, mem_closedBall.2 hpDist⟩
          calc μH[(m : ℝ)] (E_piece j ∩ closedBall a r ∩
                {p | (proj (orthCompl W) (p - a)).homNorm ≤ (1 / 25) * r})
              ≤ μH[(m : ℝ)] (E_piece j ∩ closedBall a ((1 / 25) * r)) := measure_mono hsub
            _ ≤ ENNReal.ofReal ((3 * ((1 / 25) * r)) ^ m) :=
                hEj_growth j a ha ((1 / 25) * r) (by positivity) (by linarith)
            _ ≤ ENNReal.ofReal ((1 / 4) * r ^ m) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [show (3 * (1 / 25 * r) : ℝ) = (3 / 25) * r by ring, mul_pow]
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le m)
                calc (3 / 25 : ℝ) ^ m ≤ (3 / 25 : ℝ) ^ 1 :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1
                  _ ≤ 1 / 4 := by norm_num
        · change IsHomogeneousPlane n k W at hW
          let η : ℝ := min (1 / 25) (1 / (4 * (36 : ℝ) ^ m * (6 : ℝ) ^ k))
          have hη_pos : 0 < η := by positivity
          have hη_small : η ≤ 1 / 25 := min_le_left _ _
          have hη_cap : η ≤ 1 / (4 * (36 : ℝ) ^ m * (6 : ℝ) ^ k) := min_le_right _ _
          refine ⟨η, hη_pos, fun r hr0 hr_lt ↦ ?_⟩
          let T_set : Set (ParabolicSpace n) :=
            E_piece j ∩ closedBall a r ∩ {p | (proj (orthCompl W) (p - a)).homNorm ≤ η * r}
          obtain ⟨S, hST, hS_disj, hS_cov⟩ :=
            Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall T_set _root_.id
              (fun _ ↦ 3 * η * r) (3 * η * r) (fun _ _ ↦ le_rfl) 4 (by norm_num)
          have h3ηr_pos : 0 < 3 * η * r := by positivity
          have hS_cnt : S.Countable :=
            (hS_disj.mono fun _ ↦ ball_subset_closedBall).countable_of_isOpen
              (fun _ _ ↦ isOpen_ball) (fun p _ ↦ ⟨p, mem_ball_self h3ηr_pos⟩)
          have : Countable S := hS_cnt.to_subtype
          have hT_cov : T_set ⊆ ⋃ p : S, E_piece j ∩ closedBall p.1 (12 * η * r) := fun q hq ↦ by
            obtain ⟨p, hpS, hball⟩ := hS_cov q hq
            refine mem_iUnion.2 ⟨⟨p, hpS⟩, hq.1.1, ?_⟩
            have hq_in := hball (mem_closedBall_self h3ηr_pos.le)
            rwa [show 4 * (3 * η * r) = 12 * η * r by ring] at hq_in
          let B_W (p : S) : Set (ParabolicSpace n) :=
            (W : Set (ParabolicSpace n)) ∩ closedBall (proj W p.1) (η * r / 3)
          have hBW_meas : ∀ p : S, MeasurableSet (B_W p) := fun _ ↦
            (isClosed_submodule W).measurableSet.inter measurableSet_closedBall
          have hBW_disj : Pairwise (Disjoint on B_W) := fun p₁ p₂ hne_p ↦ by
            refine disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
            have hnot_in : p₁.1 ∉ closedBall p₂.1 (3 * η * r) :=
              disjoint_left.1 (hS_disj p₁.2 p₂.2 (Subtype.coe_ne_coe.2 hne_p))
                (mem_closedBall_self h3ηr_pos.le)
            have hdist_gt : 3 * η * r < (p₁.1 - p₂.1).homNorm :=
              not_le.1 (mem_closedBall.not.1 hnot_in)
            have hp₁_orth : (proj (orthCompl W) (p₁.1 - a)).homNorm ≤ η * r := (hST p₁.2).2
            have hp₂_orth : (proj (orthCompl W) (p₂.1 - a)).homNorm ≤ η * r := (hST p₂.2).2
            have horth_diff : (proj (orthCompl W) (p₁.1 - p₂.1)).homNorm ≤ 2 * η * r := by
              have hsp : proj (orthCompl W) (p₁.1 - p₂.1) =
                  proj (orthCompl W) (p₁.1 - a) + (-proj (orthCompl W) (p₂.1 - a)) := by
                rw [← map_neg, ← map_add]; congr 1; abel
              rw [hsp]
              exact (homNorm_add_le _ _).trans (by rw [homNorm_neg]; linarith)
            have hfull : (p₁.1 - p₂.1).homNorm ≤
                (proj W (p₁.1 - p₂.1)).homNorm + (proj (orthCompl W) (p₁.1 - p₂.1)).homNorm := by
              have hle := homNorm_add_le (proj W (p₁.1 - p₂.1)) (proj (orthCompl W) (p₁.1 - p₂.1))
              rwa [proj_add_proj_orthCompl] at hle
            have hproj_gt : η * r < dist (proj W p₁.1) (proj W p₂.1) := by
              rw [dist_eq, ← map_sub]; linarith
            have hproj_le : dist (proj W p₁.1) (proj W p₂.1) ≤ 2 * (η * r / 3) := by
              linarith [dist_triangle (proj W p₁.1) z (proj W p₂.1),
                mem_closedBall'.1 hz₁.2, mem_closedBall.1 hz₂.2]
            linarith
          have hBW_sub : (⋃ p : S, B_W p) ⊆
              (W : Set (ParabolicSpace n)) ∩ closedBall (proj W a) (2 * r) := by
            refine iUnion_subset fun p z hz ↦ ⟨hz.1, mem_closedBall.2 ?_⟩
            have hpa : dist (proj W p.1) (proj W a) ≤ r :=
              ((lipschitzWith_proj hW).dist_le_mul p.1 a).trans
                (by rw [NNReal.coe_one, one_mul]; exact mem_closedBall.1 (hST p.2).1.2)
            have hηr : η * r / 3 ≤ r := by nlinarith
            linarith [dist_triangle z (proj W p.1) (proj W a), mem_closedBall.1 hz.2]
          have hcW_pos : 0 < planeBallConst W k := planeBallConst_pos hW
          let K_coeff : ℝ := (36 : ℝ) ^ m * (3 : ℝ) ^ k / planeBallConst W k *
            η ^ (m - k) * r ^ (m - k)
          have hK_nonneg : 0 ≤ K_coeff := by positivity
          have h12_lt : 12 * η * r < (5 / 6) * r_seq j := by
            have : 12 * η ≤ 12 / 25 := by linarith
            nlinarith
          have hterm : ∀ p : S, μH[(m : ℝ)] (E_piece j ∩ closedBall p.1 (12 * η * r)) ≤
              ENNReal.ofReal K_coeff * μH[(k : ℝ)] (B_W p) := fun p ↦ by
            have h1 := hEj_growth j p.1 (hST p.2).1.1 (12 * η * r) (by positivity) h12_lt
            have h2 := hausdorffMeasure_inter_closedBall_eq hW (proj_mem W p.1)
              (by positivity : 0 < η * r / 3)
            rw [h2, ← ENNReal.ofReal_mul hK_nonneg]
            refine h1.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
            dsimp [K_coeff]
            have hpow_η : η ^ m = η ^ (m - k) * η ^ k := by
              rw [← pow_add, Nat.sub_add_cancel hkm.le]
            have hpow_r : r ^ m = r ^ (m - k) * r ^ k := by
              rw [← pow_add, Nat.sub_add_cancel hkm.le]
            rw [show (3 * (12 * η * r) : ℝ) = 36 * η * r by ring, mul_pow, mul_pow, hpow_η,
              hpow_r, div_pow, mul_pow]
            have h3_ne : (3 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
            field_simp [hcW_pos.ne', h3_ne]
          calc μH[(m : ℝ)] T_set
              ≤ μH[(m : ℝ)] (⋃ p : S, E_piece j ∩ closedBall p.1 (12 * η * r)) :=
                measure_mono hT_cov
            _ ≤ ∑' p : S, μH[(m : ℝ)] (E_piece j ∩ closedBall p.1 (12 * η * r)) :=
                measure_iUnion_le _
            _ ≤ ∑' p : S, ENNReal.ofReal K_coeff * μH[(k : ℝ)] (B_W p) := tsum_le_tsum hterm
            _ = ENNReal.ofReal K_coeff * ∑' p : S, μH[(k : ℝ)] (B_W p) := ENNReal.tsum_mul_left
            _ = ENNReal.ofReal K_coeff * μH[(k : ℝ)] (⋃ p : S, B_W p) := by
                rw [measure_iUnion hBW_disj hBW_meas]
            _ ≤ ENNReal.ofReal K_coeff *
                  μH[(k : ℝ)] ((W : Set _) ∩ closedBall (proj W a) (2 * r)) := by gcongr
            _ = ENNReal.ofReal K_coeff * ENNReal.ofReal (planeBallConst W k * (2 * r) ^ k) := by
                rw [hausdorffMeasure_inter_closedBall_eq hW (proj_mem W a) (by positivity)]
            _ = ENNReal.ofReal ((36 : ℝ) ^ m * (6 : ℝ) ^ k * η ^ (m - k) * r ^ m) := by
                rw [← ENNReal.ofReal_mul hK_nonneg]
                congr 1
                dsimp [K_coeff]
                have hpow_r : r ^ (m - k) * r ^ k = r ^ m := by
                  rw [← pow_add, Nat.sub_add_cancel hkm.le]
                rw [mul_pow 2 r k]
                have h1 : (36 : ℝ) ^ m * (3 : ℝ) ^ k / planeBallConst W k * η ^ (m - k) *
                    r ^ (m - k) * (planeBallConst W k * ((2 : ℝ) ^ k * r ^ k)) =
                    (36 : ℝ) ^ m * ((3 : ℝ) ^ k * (2 : ℝ) ^ k) * η ^ (m - k) *
                      (r ^ (m - k) * r ^ k) := by
                  field_simp [hcW_pos.ne']
                rw [h1, show (3 : ℝ) ^ k * (2 : ℝ) ^ k = (6 : ℝ) ^ k by rw [← mul_pow]; norm_num,
                  hpow_r]
            _ ≤ ENNReal.ofReal ((1 / 4) * r ^ m) := by
                refine ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le m))
                have hsub1 : 1 ≤ m - k := by omega
                have hη_pow : η ^ (m - k) ≤ η :=
                  (pow_le_pow_of_le_one hη_pos.le (hη_small.trans (by norm_num)) hsub1).trans_eq
                    (pow_one η)
                calc (36 : ℝ) ^ m * (6 : ℝ) ^ k * η ^ (m - k)
                    ≤ (36 : ℝ) ^ m * (6 : ℝ) ^ k * η :=
                      mul_le_mul_of_nonneg_left hη_pow (by positivity)
                  _ ≤ (36 : ℝ) ^ m * (6 : ℝ) ^ k * (1 / (4 * (36 : ℝ) ^ m * (6 : ℝ) ^ k)) :=
                      mul_le_mul_of_nonneg_left hη_cap (by positivity)
                  _ = 1 / 4 := by
                      have h36 : (36 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
                      have h6 : (6 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
                      field_simp [h36, h6]
      obtain ⟨η, hη_pos, hstrip⟩ := hstrip_ex
      obtain ⟨s, hs0, _, hcone_inter⟩ :=
        exists_cone_inter_proj_orthCompl_le hV hV' hW_split hη_pos
      have heps : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 8) := ENNReal.ofReal_pos.2 (by norm_num)
      have hevV := (hlimV s hs0).eventually (gt_mem_nhds heps)
      have hevV' := (hlimV' s hs0).eventually (gt_mem_nhds heps)
      have hrj_pos : 0 < (5 / 6) * r_seq j := by dsimp [r_seq]; positivity
      have hev_tot : ∀ᶠ r : ℝ in 𝓝[>] 0,
          μH[(m : ℝ)] (E_piece j ∩ closedBall a r) / ENNReal.ofReal (2 * r) ^ (m : ℝ) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) / 2) := by
        filter_upwards [hevV, hevV', Ioo_mem_nhdsGT hrj_pos] with r hrV hrV' ⟨hr0, hr_lt⟩
        have hcov3 : E_piece j ∩ closedBall a r ⊆
            ((E ∩ closedBall a r) \ parabolicCone a V s) ∪
            ((E ∩ closedBall a r) \ parabolicCone a V' s) ∪
            (E_piece j ∩ closedBall a r ∩
              {p | (proj (orthCompl W) (p - a)).homNorm ≤ η * r}) := by
          rintro p ⟨hpEj, hpB⟩
          by_cases hpCV : p ∈ parabolicCone a V s
          · by_cases hpCV' : p ∈ parabolicCone a V' s
            · refine Or.inr ⟨⟨hpEj, hpB⟩, ?_⟩
              exact (hcone_inter a p hpCV hpCV').le.trans
                (mul_le_mul_of_nonneg_left (mem_closedBall.1 hpB) hη_pos.le)
            · exact Or.inl (Or.inr ⟨⟨hpEj.1, hpB⟩, hpCV'⟩)
          · exact Or.inl (Or.inl ⟨⟨hpEj.1, hpB⟩, hpCV⟩)
        have hsum_meas : μH[(m : ℝ)] (E_piece j ∩ closedBall a r) ≤
            μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) +
            μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V' s) +
            μH[(m : ℝ)] (E_piece j ∩ closedBall a r ∩
              {p | (proj (orthCompl W) (p - a)).homNorm ≤ η * r}) :=
          ((measure_mono hcov3).trans (measure_union_le _ _)).trans
            (add_le_add_left (measure_union_le _ _) _)
        have h3_div : μH[(m : ℝ)] (E_piece j ∩ closedBall a r ∩
            {p | (proj (orthCompl W) (p - a)).homNorm ≤ η * r}) / ENNReal.ofReal r ^ m ≤
              ENNReal.ofReal (1 / 4) := by
          have hr_pow_pos : 0 < r ^ m := pow_pos hr0 m
          calc _ ≤ ENNReal.ofReal ((1 / 4) * r ^ m) / ENNReal.ofReal (r ^ m) := by
                  rw [ENNReal.ofReal_pow hr0.le]
                  exact ENNReal.div_le_div_right (hstrip r hr0 hr_lt) _
            _ = ENNReal.ofReal (((1 / 4) * r ^ m) / r ^ m) :=
                  (ENNReal.ofReal_div_of_pos hr_pow_pos).symm
            _ = ENNReal.ofReal (1 / 4) := by
                  congr 1; exact mul_div_cancel_right₀ _ hr_pow_pos.ne'
        have hdiv_r : μH[(m : ℝ)] (E_piece j ∩ closedBall a r) / ENNReal.ofReal r ^ m ≤
            ENNReal.ofReal (1 / 2) := by
          calc μH[(m : ℝ)] (E_piece j ∩ closedBall a r) / ENNReal.ofReal r ^ m
              ≤ (_ + _ + _) / ENNReal.ofReal r ^ m := ENNReal.div_le_div_right hsum_meas _
            _ = _ / ENNReal.ofReal r ^ m + _ / ENNReal.ofReal r ^ m +
                _ / ENNReal.ofReal r ^ m := by rw [ENNReal.add_div, ENNReal.add_div]
            _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 4) :=
                add_le_add (add_le_add hrV.le hrV'.le) h3_div
            _ = ENNReal.ofReal (1 / 2) := by
                rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
                  ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
                norm_num
        have h2_ne : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
        have h2_top : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
        rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r), Real.rpow_natCast, mul_pow,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_pow hr0.le, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl h2_ne) (Or.inl h2_top), mul_comm ((2 : ℝ≥0∞) ^ m)⁻¹,
          ← mul_assoc, ← div_eq_mul_inv]
        calc (μH[(m : ℝ)] (E_piece j ∩ closedBall a r) / ENNReal.ofReal r ^ m) *
              ((2 : ℝ≥0∞) ^ m)⁻¹
            ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) := by
              gcongr
              rw [Real.rpow_neg zero_le_two, Real.rpow_natCast,
                ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
                ENNReal.ofReal_ofNat]
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) / 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      calc upperDensity (m : ℝ) (E_piece j) a
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) / 2) := by
            rw [upperDensity_def]
            exact Filter.limsup_le_of_le (by isBoundedDefault) hev_tot
        _ < ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (half_lt_self (by positivity))
  have hae_lo_all : ∀ᵐ a ∂μH[(m : ℝ)], ∀ j : ℕ, a ∈ E_piece j →
      ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) ≤ upperDensity (m : ℝ) (E_piece j) a :=
    ae_all_iff.2 fun j ↦ ae_le_upperDensity_of_nullMeasurableSet (hEj_meas j) (hEj_fin j)
  filter_upwards [hae_cov, hae_lo_all] with a ha_ex ha_lo haE V V' htanV htanV'
  obtain ⟨j, haEj⟩ := ha_ex haE
  by_contra hne
  exact (hpiece_bad j a haEj V V' htanV htanV' hne).not_ge (ha_lo j haEj)

/-- At $\mathcal{H}^m$-almost every point of an $\mathcal{H}^m$-null-measurable set $E$ of finite
measure, $E$ cannot simultaneously admit both a horizontal and a vertical approximate tangent
$m$-plane. -/
theorem ae_not_hasHorizontal_and_hasVerticalApproxTangentPlaneAt {E : Set (ParabolicSpace n)}
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E →
      ¬ (HasHorizontalApproxTangentPlaneAt n m E a ∧
        HasVerticalApproxTangentPlaneAt n m E a) := by
  filter_upwards [ae_unique_isParabolicApproxTangentPlaneAt hE_meas hE_fin] with a ha_uniq haE
  rintro ⟨hh, hv⟩
  obtain ⟨V, hhV, htanV⟩ := hasHorizontalApproxTangentPlaneAt_iff.1 hh
  obtain ⟨V', hvV', htanV'⟩ := hasVerticalApproxTangentPlaneAt_iff.1 hv
  have heq : V = V' := ha_uniq haE V V' htanV htanV'
  exact not_isHorizontalPlane_and_isVerticalPlane ⟨heq ▸ hhV, hvV'⟩

end ApproxTangentPlanes

end ParabolicSpace

end Papers.arxiv_2103_16401
