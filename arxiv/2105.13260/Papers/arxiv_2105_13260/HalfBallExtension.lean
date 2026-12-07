module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13260.RodGreensFunctions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Half-Ball Continuous Extension and Uniform Rod Derivative Bounds

Analytic regularity tools on the meridional half-plane `TauCeti.PDE.meridionalHalfPlane`:
1. Any differentiable function on a punctured half-ball $B_\delta(0, z_0) \cap \{\rho > 0\}$ with
   uniformly bounded partial derivatives $\partial_\rho R, \partial_z R$ is Lipschitz on that
   half-ball and extends continuously across the axis pole $(0, z_0)$ as
   $R(p) = c + \mathrm{err}(p)$ for a constant $c \in \mathbb{R}$ and continuous function
   $\mathrm{err}$ on a neighborhood of $(0, z_0)$.
2. Any $C^1$ function on a neighborhood of a pole $(0, z_0)$ has locally uniformly bounded partial
   derivatives and satisfies $|f(p) - f(0, z_0)| \le 2 M \, r_{z_0}(p)$.
3. Any $C^1$ function on an open neighborhood of an open axis rod $\{0\} \times (z_s, z_n)$ has
   uniformly bounded partials on $(0, \delta) \times [z_s + \varepsilon, z_n - \varepsilon]$
   for every $\varepsilon > 0$ with $z_s + \varepsilon \le z_n - \varepsilon$.

## Main declarations

- `norm_fderiv_le_of_abs_partials_le`: operator norm bound `‖fderiv ℝ f p‖ ≤ 2 * M` from partial
  derivative bounds.
- `exists_continuous_extension_of_bounded_partials`: continuous axis extension across $(0, z_0)$
  for functions with bounded partials on a half-ball.
- `exists_bound_of_contDiffOn_nhds`: local derivative and pole-distance Lipschitz bounds for $C^1$
  functions near $(0, z_0)$.
- `exists_unif_rod_bound_of_contDiffOn`: uniform derivative bounds along vertical slices
  $(\rho, z)$ approaching a compact subinterval $[z_s + \varepsilon, z_n - \varepsilon]$ of an open
  rod.

## Source correspondence

Supports the pole $\alpha$-expansion derivations and vertical-offset quadrature limits in Sections
3 and 6 of `Khuri_Weinstein_Yamada_NegativeMass.tex`
(`arXiv:2105.13260v2`).

## Formalization Notes

None.
-/

public section

open scoped ContDiff Topology
open Filter Metric Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

section HalfBallTools

private theorem partialRho_eq_fderiv_e1 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialRho f p = fderiv ℝ f p (1, 0) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 : HasDerivAt (fun r : ℝ ↦ f (r, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
    hf.hasFDerivAt.comp_hasDerivAt p.1 h1
  rw [partialRho_def, h2.deriv]

private theorem partialZ_eq_fderiv_e2 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialZ f p = fderiv ℝ f p (0, 1) := by
  have h1 : HasDerivAt (fun z : ℝ ↦ (p.1, z)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h2 : HasDerivAt (fun z : ℝ ↦ f (p.1, z)) (fderiv ℝ f p (0, 1)) p.2 :=
    hf.hasFDerivAt.comp_hasDerivAt p.2 h1
  rw [partialZ_def, h2.deriv]

/-- Operator norm bound `‖fderiv ℝ f p‖ ≤ 2 * M` from `|partialRho f p| ≤ M` and
`|partialZ f p| ≤ M`. -/
theorem norm_fderiv_le_of_abs_partials_le {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : DifferentiableAt ℝ f p)
    (hr : |partialRho f p| ≤ M) (hz : |partialZ f p| ≤ M) :
    ‖fderiv ℝ f p‖ ≤ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialRho_eq_fderiv_e1 hf, ← partialZ_eq_fderiv_e2 hf, Real.norm_eq_abs]
  have hv1 : |v.1| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le v
  calc |v.1 * partialRho f p + v.2 * partialZ f p|
      ≤ |v.1 * partialRho f p| + |v.2 * partialZ f p| := abs_add_le _ _
    _ = |v.1| * |partialRho f p| + |v.2| * |partialZ f p| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * M + ‖v‖ * M :=
        add_le_add (mul_le_mul hv1 hr (abs_nonneg _) (norm_nonneg v))
          (mul_le_mul hv2 hz (abs_nonneg _) (norm_nonneg v))
    _ = 2 * M * ‖v‖ := by ring

private theorem dist_le_poleDist (z₀ : ℝ) (p : ℝ × ℝ) :
    dist p (0, z₀) ≤ poleDist z₀ p := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, poleDist_def]
  refine max_le ?_ ?_
  · calc |p.1| = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq_eq_abs p.1).symm
      _ ≤ Real.sqrt (p.1 ^ 2 + (p.2 - z₀) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · calc |p.2 - z₀| = Real.sqrt ((p.2 - z₀) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (p.1 ^ 2 + (p.2 - z₀) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem dist_abs_fst_le (p q : ℝ × ℝ) :
    dist (|p.1|, p.2) (|q.1|, q.2) ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le_max_right _ (abs_abs_sub_abs_le_abs_sub p.1 q.1)

/-- Continuous extension across an axis pole $(0, z_0)$: if `R` is differentiable on the half-ball
`ball (0, z₀) δ ∩ meridionalHalfPlane` with uniformly bounded partial derivatives `|∂_ρ R| ≤ M`
and `|∂_z R| ≤ M`, then there exist a constant `c : ℝ` and a function `err : ℝ × ℝ → ℝ` continuous
on a neighborhood of `(0, z₀)` such that `R p = c + err p` for all `p` near `(0, z₀)` with
`0 < p.1`. -/
theorem exists_continuous_extension_of_bounded_partials {R : ℝ × ℝ → ℝ} {z₀ δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hdiff : ∀ p ∈ ball (0, z₀) δ ∩ meridionalHalfPlane, DifferentiableAt ℝ R p)
    (hbd : ∀ p ∈ ball (0, z₀) δ ∩ meridionalHalfPlane,
      |partialRho R p| ≤ M ∧ |partialZ R p| ≤ M) :
    ∃ c : ℝ, ∃ err : ℝ × ℝ → ℝ,
      (∃ W ∈ 𝓝 (0, z₀), ContinuousOn err W) ∧
      ∀ᶠ p in 𝓝 (0, z₀), 0 < p.1 → R p = c + err p := by
  set B : Set (ℝ × ℝ) := ball (0, z₀) δ ∩ meridionalHalfPlane
  have hB_open : IsOpen B := isOpen_ball.inter isOpen_meridionalHalfPlane
  have hB_conv : Convex ℝ B := (convex_ball (0, z₀) δ).inter convex_meridionalHalfPlane
  have hlip : ∀ x ∈ B, ∀ y ∈ B, |R x - R y| ≤ (2 * M) * dist x y := by
    intro x hx y hy
    have hnorm := hB_conv.norm_image_sub_le_of_norm_fderivWithin_le
      (fun p hp ↦ (hdiff p hp).differentiableWithinAt)
      (fun p hp ↦ by
        rw [fderivWithin_of_isOpen hB_open hp]
        exact norm_fderiv_le_of_abs_partials_le hM (hdiff p hp) (hbd p hp).1 (hbd p hp).2)
      hy hx
    simpa [Real.norm_eq_abs, dist_eq_norm] using hnorm
  let eps : ℕ → ℝ := fun n ↦ (δ / 4) / ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_lt : ∀ n : ℕ, eps n < δ / 2 := fun n ↦ by
    dsimp [eps]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (δ / 4) / ((n : ℝ) + 1) ≤ δ / 4 := div_le_self (by positivity) h1
    linarith
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [eps, div_eq_mul_inv] using h1.const_mul (δ / 4)
  have hmem_B : ∀ p ∈ ball (0, z₀) (δ / 2), ∀ n : ℕ, (|p.1| + eps n, p.2) ∈ B := by
    intro p hp n
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hp ⊢
      have h1 : |p.1| < δ / 2 := lt_of_le_of_lt (le_max_left _ _) hp
      have h2 : |p.2 - z₀| < δ / 2 := lt_of_le_of_lt (le_max_right _ _) hp
      have hpos : 0 ≤ |p.1| + eps n := by linarith [abs_nonneg p.1, heps_pos n]
      rw [abs_of_nonneg hpos]
      exact max_lt (by linarith [heps_lt n]) (by linarith)
    · rw [mem_meridionalHalfPlane_iff]
      linarith [abs_nonneg p.1, heps_pos n]
  have hcauchy : ∀ p ∈ ball (0, z₀) (δ / 2),
      ∃ L : ℝ, Tendsto (fun n : ℕ ↦ R (|p.1| + eps n, p.2)) atTop (𝓝 L) := by
    intro p hp
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro η hη
    by_cases hM0 : M = 0
    · refine ⟨0, fun m _ n _ ↦ ?_⟩
      have h0 := hlip _ (hmem_B p hp m) _ (hmem_B p hp n)
      rw [hM0, mul_zero, zero_mul] at h0
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h0 hη
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have hev := Metric.tendsto_atTop.mp heps_lim (η / (4 * M)) (by positivity)
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h0 := hlip _ (hmem_B p hp m) _ (hmem_B p hp n)
      have hd : dist (|p.1| + eps m, p.2) (|p.1| + eps n, p.2) = |eps m - eps n| := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), Real.dist_eq]
        congr 1; ring
      have hdm : |eps m| < η / (4 * M) := by simpa [Real.dist_eq] using hN m hm
      have hdn : |eps n| < η / (4 * M) := by simpa [Real.dist_eq] using hN n hn
      have hdiff_eps : |eps m - eps n| < η / (2 * M) := by
        calc |eps m - eps n| ≤ |eps m| + |eps n| := abs_sub _ _
          _ < η / (4 * M) + η / (4 * M) := add_lt_add hdm hdn
          _ = η / (2 * M) := by ring
      rw [hd] at h0
      rw [Real.dist_eq]
      calc |R (|p.1| + eps m, p.2) - R (|p.1| + eps n, p.2)|
          ≤ (2 * M) * |eps m - eps n| := h0
        _ < (2 * M) * (η / (2 * M)) := mul_lt_mul_of_pos_left hdiff_eps (by positivity)
        _ = η := by field_simp [hMpos.ne']
  let Rbar : ℝ × ℝ → ℝ := fun p ↦ limUnder atTop (fun n : ℕ ↦ R (|p.1| + eps n, p.2))
  have hRbar_lim : ∀ p ∈ ball (0, z₀) (δ / 2),
      Tendsto (fun n : ℕ ↦ R (|p.1| + eps n, p.2)) atTop (𝓝 (Rbar p)) := by
    intro p hp
    obtain ⟨L, hL⟩ := hcauchy p hp
    simpa [Rbar, hL.limUnder_eq] using hL
  have hRbar_lip : ∀ p ∈ ball (0, z₀) (δ / 2), ∀ q ∈ ball (0, z₀) (δ / 2),
      |Rbar p - Rbar q| ≤ (2 * M) * dist p q := by
    intro p hp q hq
    have hlim_sub : Tendsto (fun n : ℕ ↦ |R (|p.1| + eps n, p.2) - R (|q.1| + eps n, q.2)|)
        atTop (𝓝 |Rbar p - Rbar q|) :=
      ((hRbar_lim p hp).sub (hRbar_lim q hq)).abs
    refine le_of_tendsto hlim_sub (Eventually.of_forall fun n ↦ ?_)
    have h0 := hlip _ (hmem_B p hp n) _ (hmem_B q hq n)
    have hd : dist (|p.1| + eps n, p.2) (|q.1| + eps n, q.2) =
        dist (|p.1|, p.2) (|q.1|, q.2) := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      congr 1; congr 1; ring
    rw [hd] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (dist_abs_fst_le p q) (by positivity))
  have hRbar_cont : ContinuousOn Rbar (ball (0, z₀) (δ / 2)) := by
    have hlipWith :
        LipschitzOnWith (Real.toNNReal (2 * M)) Rbar (ball (0, z₀) (δ / 2)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro p hp q hq
      simpa [Real.dist_eq, Real.coe_toNNReal (2 * M) (by positivity)] using hRbar_lip p hp q hq
    exact hlipWith.continuousOn
  have hRbar_eq : ∀ p ∈ ball (0, z₀) (δ / 2), 0 < p.1 → Rbar p = R p := by
    intro p hp hρ
    have hpB : p ∈ B := ⟨ball_subset_ball (by linarith) hp, hρ⟩
    have hseq : Tendsto (fun n : ℕ ↦ (|p.1| + eps n, p.2)) atTop (𝓝 p) := by
      rw [abs_of_pos hρ]
      have h1 : Tendsto (fun n : ℕ ↦ p.1 + eps n) atTop (𝓝 (p.1 + 0)) :=
        tendsto_const_nhds.add heps_lim
      rw [add_zero] at h1
      exact h1.prodMk_nhds tendsto_const_nhds
    have hlimR : Tendsto (fun n : ℕ ↦ R (|p.1| + eps n, p.2)) atTop (𝓝 (R p)) :=
      (hdiff p hpB).continuousAt.tendsto.comp hseq
    exact tendsto_nhds_unique (hRbar_lim p hp) hlimR
  refine ⟨Rbar (0, z₀), fun p ↦ Rbar p - Rbar (0, z₀),
    ⟨ball (0, z₀) (δ / 2), ball_mem_nhds (0, z₀) (half_pos hδ), hRbar_cont.sub continuousOn_const⟩,
    ?_⟩
  filter_upwards [ball_mem_nhds (0, z₀) (half_pos hδ)] with p hp hρ
  rw [hRbar_eq p hp hρ]; ring

/-- Local uniform partial derivative bounds and pole-distance Lipschitz bound for a $C^1$ function
on a neighborhood of `(0, z₀)`. -/
theorem exists_bound_of_contDiffOn_nhds {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {z₀ : ℝ}
    (hU : U ∈ 𝓝 (0, z₀)) (hf : ContDiffOn ℝ 1 f U) :
    ∃ δ > 0, ∃ M ≥ 0, ball (0, z₀) δ ⊆ U ∧
      ∀ p ∈ ball (0, z₀) δ,
        |partialRho f p| ≤ M ∧ |partialZ f p| ≤ M ∧ |f p - f (0, z₀)| ≤ 2 * M * poleDist z₀ p := by
  have hint : interior U ∈ 𝓝 (0, z₀) := interior_mem_nhds.mpr hU
  obtain ⟨δ, hδ, hcb⟩ := Metric.mem_nhds_iff.mp hint
  have hcb_sub : closedBall (0, z₀) (δ / 2) ⊆ interior U :=
    (closedBall_subset_ball (by linarith)).trans hcb
  have hf_int : ContDiffOn ℝ 1 f (interior U) := hf.mono interior_subset
  have hfd_cont : ContinuousOn (fderiv ℝ f) (interior U) :=
    hf_int.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl
  have hr_cont : ContinuousOn (partialRho f) (closedBall (0, z₀) (δ / 2)) := by
    have hc : ContinuousOn (fun p ↦ fderiv ℝ f p (1, 0)) (interior U) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hfd_cont
    refine (hc.mono hcb_sub).congr fun p hp ↦ ?_
    exact partialRho_eq_fderiv_e1
      ((hf_int.contDiffAt (isOpen_interior.mem_nhds (hcb_sub hp))).differentiableAt one_ne_zero)
  have hz_cont : ContinuousOn (partialZ f) (closedBall (0, z₀) (δ / 2)) := by
    have hc : ContinuousOn (fun p ↦ fderiv ℝ f p (0, 1)) (interior U) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hfd_cont
    refine (hc.mono hcb_sub).congr fun p hp ↦ ?_
    exact partialZ_eq_fderiv_e2
      ((hf_int.contDiffAt (isOpen_interior.mem_nhds (hcb_sub hp))).differentiableAt one_ne_zero)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0, z₀) (δ / 2)).exists_bound_of_continuousOn hr_cont
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0, z₀) (δ / 2)).exists_bound_of_continuousOn hz_cont
  set M : ℝ := max (max M1 M2) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hball_sub : ball (0, z₀) (δ / 2) ⊆ interior U := ball_subset_closedBall.trans hcb_sub
  refine ⟨δ / 2, half_pos hδ, M, hM, hball_sub.trans interior_subset, fun p hp ↦ ?_⟩
  have hrp : |partialRho f p| ≤ M := by
    have := hM1 p (ball_subset_closedBall hp)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left M1 M2).trans (le_max_left _ 0))
  have hzp : |partialZ f p| ≤ M := by
    have := hM2 p (ball_subset_closedBall hp)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right M1 M2).trans (le_max_left _ 0))
  refine ⟨hrp, hzp, ?_⟩
  have hdiff_ball : ∀ q ∈ ball (0, z₀) (δ / 2), DifferentiableAt ℝ f q := fun q hq ↦
    (hf_int.contDiffAt (isOpen_interior.mem_nhds (hball_sub hq))).differentiableAt one_ne_zero
  have hnorm := (convex_ball (0, z₀) (δ / 2)).norm_image_sub_le_of_norm_fderivWithin_le
    (fun q hq ↦ (hdiff_ball q hq).differentiableWithinAt)
    (fun q hq ↦ by
      rw [fderivWithin_of_isOpen isOpen_ball hq]
      have h1 := hM1 q (ball_subset_closedBall hq)
      have h2 := hM2 q (ball_subset_closedBall hq)
      rw [Real.norm_eq_abs] at h1 h2
      exact norm_fderiv_le_of_abs_partials_le hM (hdiff_ball q hq)
        (h1.trans ((le_max_left M1 M2).trans (le_max_left _ 0)))
        (h2.trans ((le_max_right M1 M2).trans (le_max_left _ 0))))
    (mem_ball_self (half_pos hδ)) hp
  rw [Real.norm_eq_abs, ← dist_eq_norm] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left (dist_le_poleDist z₀ p) (by positivity))

/-- Uniform partial derivative bounds along vertical segments `(ρ, z)` for `ρ ∈ (0, δ)` and
`z ∈ [z_s + ε, z_n - ε]`, given `ContDiffOn ℝ 1 f W` on an open neighborhood `W` of the open rod
`{0} × (z_s, z_n)`. -/
theorem exists_unif_rod_bound_of_contDiffOn {f : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} {z_s z_n ε : ℝ}
    (hW : IsOpen W) (hsub : ∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) (hf : ContDiffOn ℝ 1 f W)
    (hε : 0 < ε) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ ρ ∈ Ioo 0 δ, ∀ z ∈ Icc (z_s + ε) (z_n - ε),
      |partialRho f (ρ, z)| ≤ M ∧ |partialZ f (ρ, z)| ≤ M := by
  set K : Set (ℝ × ℝ) := ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (z_s + ε) (z_n - ε)
  have hK_comp : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hK_sub : K ⊆ W := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    rw [mem_singleton_iff] at hr; subst hr
    exact hsub z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨δ, hδ, hthick⟩ := hK_comp.exists_thickening_subset_open hW hK_sub
  set R : Set (ℝ × ℝ) := Icc 0 (δ / 2) ×ˢ Icc (z_s + ε) (z_n - ε)
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_sub : R ⊆ W := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    refine hthick (Metric.mem_thickening_iff.mpr ⟨(0, z), ⟨rfl, hz⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
      abs_of_nonneg hr.1]
    linarith [hr.2]
  have hfd_cont : ContinuousOn (fderiv ℝ f) W := hf.continuousOn_fderiv_of_isOpen hW le_rfl
  have hr_cont : ContinuousOn (partialRho f) R := by
    have hc : ContinuousOn (fun p ↦ fderiv ℝ f p (1, 0)) W :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hfd_cont
    refine (hc.mono hR_sub).congr fun p hp ↦ partialRho_eq_fderiv_e1
      ((hf.contDiffAt (hW.mem_nhds (hR_sub hp))).differentiableAt one_ne_zero)
  have hz_cont : ContinuousOn (partialZ f) R := by
    have hc : ContinuousOn (fun p ↦ fderiv ℝ f p (0, 1)) W :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hfd_cont
    refine (hc.mono hR_sub).congr fun p hp ↦ partialZ_eq_fderiv_e2
      ((hf.contDiffAt (hW.mem_nhds (hR_sub hp))).differentiableAt one_ne_zero)
  obtain ⟨M1, hM1⟩ := hR_comp.exists_bound_of_continuousOn hr_cont
  obtain ⟨M2, hM2⟩ := hR_comp.exists_bound_of_continuousOn hz_cont
  set M : ℝ := max (max M1 M2) 0
  refine ⟨δ / 2, half_pos hδ, M, le_max_right _ _, fun ρ hρ z hz ↦ ?_⟩
  have hmem : (ρ, z) ∈ R := ⟨⟨hρ.1.le, hρ.2.le⟩, hz⟩
  have h1 := hM1 (ρ, z) hmem; rw [Real.norm_eq_abs] at h1
  have h2 := hM2 (ρ, z) hmem; rw [Real.norm_eq_abs] at h2
  exact ⟨h1.trans ((le_max_left M1 M2).trans (le_max_left _ 0)),
    h2.trans ((le_max_right M1 M2).trans (le_max_left _ 0))⟩

end HalfBallTools

end Papers.arxiv_2105_13260
