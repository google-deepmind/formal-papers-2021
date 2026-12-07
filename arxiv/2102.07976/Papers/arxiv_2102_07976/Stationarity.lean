module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Pan Mu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A General Descent Aggregation Framework for Gradient-based
   Bi-level Optimization", arXiv:2102.07976 (v3), https://arxiv.org/abs/2102.07976. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2102_07976.BestResponseIft

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bi-level Descent Aggregation: Hypergradient Convergence and Stationarity Analysis

Stationarity convergence analysis of the Bi-level Descent Aggregation (BDA) framework in the
unconstrained strongly convex lower-level regime under standard Lean axioms:
contractive nonnegative sequence convergence (`contractive_seq_tendsto_zero`), uniform
convergence of approximate single-level hypergradients (`prop1`, `prop1_within`), stationarity of
cluster points of approximate stationary iterates (`thm_stationary`, `thm_stationary_within`), and
a boundary counterexample showing why ambient differentiability at `∂X` requires strong convexity
on an open neighborhood when `X` has nonempty boundary
(`prop1_ambient_gradient_counterexample_at_boundary`).

## Main declarations

- `Papers.arxiv_2102_07976.contractive_seq_tendsto_zero`
- `Papers.arxiv_2102_07976.prop1`, `Papers.arxiv_2102_07976.prop1_within`
- `Papers.arxiv_2102_07976.thm_stationary`, `Papers.arxiv_2102_07976.thm_stationary_within`
- `Papers.arxiv_2102_07976.prop1_ambient_gradient_counterexample_at_boundary`

## Source correspondence

- `bda_final.tex` (`arXiv:2102.07976v3`), Section 6
  (``, lines 1003–1173):
  - Lemma 5 (``, lines 1011–1035): contractive nonnegative sequence lemma.
  - Proposition 1 (``, lines 1045–1147): uniform convergence of approximate
    hypergradients.
  - Stationarity Theorem (lines 1149–1172): stationarity of cluster points of `ε_K`-stationary
    iterates.

## Formalization Notes

Under standing `Assumption2 X F f σ`, `f(x, ·)` is assumed `σ`-strongly convex only for `x ∈ X`.
At boundary points `x₀ ∈ ∂X`, `f(x, ·)` may lose global convexity immediately outside `X` even when
`lowerSolSet f x` and `simpleBilevelSolSet Set.univ F f x` remain nonempty for every `x ∈ ℝⁿ`,
causing `optimisticVal Set.univ F f` to blow up as `x → x₀` from outside `X` and fail to be
continuous or ambiently Fréchet differentiable at `x₀`
(`prop1_ambient_gradient_counterexample_at_boundary`). Within `X` under `UniqueDiffOn ℝ X`
(`prop1_within`, `thm_stationary_within`), and for the ambient gradient when `f(x, ·)` is
`σ`-strongly convex on an open neighborhood `U ⊇ X` (`prop1`, `thm_stationary`), uniform
hypergradient convergence and stationarity hold in full; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_07976

open Filter Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Contractive nonnegative sequence convergence -/

private lemma contractive_iter_le {a b : ℕ → ℝ} {ρ c : ℝ} {n₀ k₀ : ℕ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hk₀ : n₀ ≤ k₀) (hc0 : 0 ≤ c)
    (hrec : ∀ k, n₀ ≤ k → a (k + 1) ≤ ρ * a k + b k)
    (hb_le : ∀ k, k₀ ≤ k → b k ≤ c) :
    ∀ m : ℕ, a (k₀ + m) ≤ ρ ^ m * a k₀ + c / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  intro m
  induction m with
  | zero =>
    have hdiv : 0 ≤ c / (1 - ρ) := div_nonneg hc0 h1ρ.le
    simp only [Nat.add_zero, pow_zero, one_mul]; linarith
  | succ m ih =>
    have hstep := hrec (k₀ + m) (hk₀.trans (Nat.le_add_right k₀ m))
    have hbm := hb_le (k₀ + m) (Nat.le_add_right k₀ m)
    calc a (k₀ + (m + 1))
        = a (k₀ + m + 1) := by ring_nf
      _ ≤ ρ * a (k₀ + m) + b (k₀ + m) := hstep
      _ ≤ ρ * (ρ ^ m * a k₀ + c / (1 - ρ)) + c :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ.1.le) hbm
      _ = ρ ^ (m + 1) * a k₀ + c / (1 - ρ) := by
          have hne : 1 - ρ ≠ 0 := h1ρ.ne'
          field_simp; ring

/-- A nonnegative real sequence `{a_k}` satisfying `a_{k+1} ≤ ρ * a_k + b_k` for all `k ≥ n₀`
with `ρ ∈ (0, 1)` and a nonnegative perturbation sequence `b_k → 0` converges to `0`. -/
theorem contractive_seq_tendsto_zero {a b : ℕ → ℝ} {ρ : ℝ} {n₀ : ℕ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hb_lim : Tendsto b atTop (𝓝 0)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hrec : ∀ k, n₀ ≤ k → a (k + 1) ≤ ρ * a k + b k) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hδ : 0 < (1 - ρ) * (ε / 2) := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hb_lim) ((1 - ρ) * (ε / 2)) hδ
  let k₁ : ℕ := max n₀ N₁
  have hb_small : ∀ k, k₁ ≤ k → b k ≤ (1 - ρ) * (ε / 2) := by
    intro k hk
    have hdist := hN₁ k ((le_max_right n₀ N₁).trans hk)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hb k)] at hdist
    exact hdist.le
  have hbound := contractive_iter_le hρ (le_max_left n₀ N₁) hδ.le hrec hb_small
  have hpow_lim : Tendsto (fun m : ℕ ↦ ρ ^ m * a k₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).mul_const (a k₁)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow_lim) (ε / 2) (half_pos hε)
  refine ⟨k₁ + M, fun k hk ↦ ?_⟩
  have hk₁ : k₁ ≤ k := (Nat.le_add_right k₁ M).trans hk
  have hpow : ρ ^ (k - k₁) * a k₁ < ε / 2 := by
    have hd := hM (k - k₁) (Nat.le_sub_of_add_le' hk)
    rw [Real.dist_0_eq_abs] at hd
    exact (le_abs_self _).trans_lt hd
  have hdiv : ((1 - ρ) * (ε / 2)) / (1 - ρ) = ε / 2 := mul_div_cancel_left₀ (ε / 2) h1ρ.ne'
  have hak : a k < ε := by
    have hle := hbound (k - k₁)
    rw [Nat.add_sub_of_le hk₁, hdiv] at hle
    linarith
  rw [Real.dist_0_eq_abs, abs_of_nonneg (ha k)]
  exact hak

/-! ### Contractive operator norm and uniform discrepancy bounds -/

private lemma opNorm_id_sub_hess_le {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min : ℝ} {α β : ℕ → ℝ}
    (hm : 0 < m) (hA1 : Assumption1 X F f L_F L_f M₀) (hA2 : Assumption2 X F f σ)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1) (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (k : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    let ρ := 1 - s * β_min * (1 - μ) * σ
    ρ ∈ Set.Ioo 0 1 ∧
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) -
          ((μ * α k * s) • fderiv ℝ (gradient (F x)) y +
            ((1 - μ) * β k * s) • fderiv ℝ (gradient (f x)) y)‖ ≤ ρ := by
  intro ρ
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, 0, fun h ↦ by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) h
      simp at this⟩⟩
  have hσLf : σ ≤ L_f := (hA2.strongConvex_f hx).le_of_hasLipschitzGrad (hA1.smooth_f hx)
  have hsσ : s * σ < 1 := by
    have : L_f ≤ max L_F L_f := le_max_right L_F L_f
    nlinarith
  have hβ0_le1 : β_min * (1 - μ) ≤ 1 := by
    have : β_min ≤ 1 := (hβ k).1.trans (hβ k).2
    nlinarith [hμ.1]
  have hρ_mem : ρ ∈ Set.Ioo 0 1 := by
    refine ⟨?_, ?_⟩
    · have : s * β_min * (1 - μ) * σ ≤ s * σ := by
        have : 0 < s * σ := mul_pos hs0 hA2.sigma_pos
        nlinarith
      dsimp only [ρ]; linarith
    · have : 0 < s * β_min * (1 - μ) * σ := by
        have := hA2.sigma_pos; positivity
      dsimp only [ρ]; linarith
  refine ⟨hρ_mem, ?_⟩
  let wF : ℝ := α k * μ
  let wf : ℝ := β k * (1 - μ)
  have hwF : 0 ≤ wF := mul_nonneg (hα k).1 hμ.1.le
  have hwf_pos : 0 < wf := mul_pos (hβ_min.trans_le (hβ k).1) h1μ
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ wF * F x z + wf * f x z
  let gψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ wF • gradient (F x) z + wf • gradient (f x) z
  have hsc_ψ : StrongConvexOn Set.univ (wf * σ) ψ := by
    rw [strongConvexOn_iff_convex]
    have hc1 : ConvexOn ℝ Set.univ (fun z ↦ wF • F x z) := (hA1.convex_F hx).smul hwF
    have hc2 : ConvexOn ℝ Set.univ (fun z ↦ wf • (f x z - σ / 2 * ‖z‖ ^ 2)) :=
      (strongConvexOn_iff_convex.mp (hA2.strongConvex_f hx)).smul hwf_pos.le
    convert hc1.add hc2 using 1
    ext z; simp only [ψ, smul_eq_mul, Pi.add_apply]; ring
  let Lψ : ℝ := wF * L_F + wf * L_f
  have hsmooth_ψ : TauCeti.HasLipschitzGrad Lψ ψ gψ := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨add_nonneg (mul_nonneg hwF (hA1.smooth_F hx).nonneg)
      (mul_nonneg hwf_pos.le (hA1.smooth_f hx).nonneg), fun z ↦ ?_, fun u v ↦ ?_⟩
    · have hd1 := ((hA1.smooth_F hx).hasFDerivAt z).const_smul wF
      have hd2 := ((hA1.smooth_f hx).hasFDerivAt z).const_smul wf
      convert hd1.add hd2 using 1
      ext v; simp [gψ]
    · have hrew : gψ u - gψ v =
          wF • (gradient (F x) u - gradient (F x) v) +
            wf • (gradient (f x) u - gradient (f x) v) := by simp [gψ, smul_sub]; abel
      rw [hrew]
      calc ‖wF • (gradient (F x) u - gradient (F x) v) +
            wf • (gradient (f x) u - gradient (f x) v)‖
          ≤ ‖wF • (gradient (F x) u - gradient (F x) v)‖ +
              ‖wf • (gradient (f x) u - gradient (f x) v)‖ := norm_add_le _ _
        _ = wF * ‖gradient (F x) u - gradient (F x) v‖ +
              wf * ‖gradient (f x) u - gradient (f x) v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hwF, Real.norm_of_nonneg hwf_pos.le]
        _ ≤ wF * (L_F * ‖u - v‖) + wf * (L_f * ‖u - v‖) :=
            add_le_add (mul_le_mul_of_nonneg_left ((hA1.smooth_F hx).lipschitz u v) hwF)
              (mul_le_mul_of_nonneg_left ((hA1.smooth_f hx).lipschitz u v) hwf_pos.le)
        _ = Lψ * ‖u - v‖ := by dsimp [Lψ]; ring
  have hsLψ : s * Lψ ≤ 1 := by
    have hLψ_max : Lψ ≤ max L_F L_f := by
      have h1 : wF * L_F ≤ 1 * μ * max L_F L_f :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hα k).2 hμ.1.le) (le_max_left _ _)
          (hA1.smooth_F hx).nonneg (mul_nonneg zero_le_one hμ.1.le)
      have h2 : wf * L_f ≤ 1 * (1 - μ) * max L_F L_f :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hβ k).2 h1μ.le) (le_max_right _ _)
          (hA1.smooth_f hx).nonneg (mul_nonneg zero_le_one h1μ.le)
      dsimp [Lψ, wF, wf]; linarith
    exact (mul_le_mul_of_nonneg_left hLψ_max hs0.le).trans hs.le
  let T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun z ↦ z - s • gψ z
  have hT_lip : ∀ u v, ‖T u - T v‖ ≤ ρ * ‖u - v‖ := by
    intro u v
    have h1 := norm_sub_smul_grad_le_of_strongConvexOn hsc_ψ hsmooth_ψ
      (mul_pos hwf_pos hA2.sigma_pos) hs0.le hsLψ u v
    have hρ_le : 1 - s * (wf * σ) ≤ ρ := by
      have : β_min * (1 - μ) ≤ wf := mul_le_mul_of_nonneg_right (hβ k).1 h1μ.le
      have hpos : 0 ≤ s * σ := mul_nonneg hs0.le hA2.sigma_pos.le
      dsimp [ρ, wf]; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _))
  let Ak := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) -
    ((μ * α k * s) • fderiv ℝ (gradient (F x)) y +
      ((1 - μ) * β k * s) • fderiv ℝ (gradient (f x)) y)
  have hT_fd : HasFDerivAt T Ak y := by
    have hdF : DifferentiableAt ℝ (gradient (F x)) y := by
      have hc : ContDiff ℝ ((0 : ℕ∞ω) + 1) (fun p : _ × _ ↦ gradient (F p.1) p.2) := by
        simpa using contDiff_one_partialGrad_right hA2.contDiff_F
      simpa [Function.comp_def] using
        ((contDiff_succ_iff_fderiv.mp hc).1 (x, y)).comp y
          ((differentiableAt_const x).prodMk differentiableAt_id)
    have hdf : DifferentiableAt ℝ (gradient (f x)) y := by
      have hc : ContDiff ℝ ((0 : ℕ∞ω) + 1) (fun p : _ × _ ↦ gradient (f p.1) p.2) := by
        simpa using contDiff_one_partialGrad_right hA2.contDiff_f
      simpa [Function.comp_def] using
        ((contDiff_succ_iff_fderiv.mp hc).1 (x, y)).comp y
          ((differentiableAt_const x).prodMk differentiableAt_id)
    have hT_eq : T = id -
        (((μ * α k * s) • gradient (F x)) + ((1 - μ) * β k * s) • gradient (f x)) := by
      ext z i
      simp only [T, gψ, wF, wf, id_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hT_eq]
    exact (hasFDerivAt_id y).sub
      ((hdF.hasFDerivAt.const_smul (μ * α k * s)).add
        (hdf.hasFDerivAt.const_smul ((1 - μ) * β k * s)))
  refine ContinuousLinearMap.opNorm_le_bound Ak hρ_mem.1.le fun w ↦ ?_
  have hcurve : HasDerivAt (fun t : ℝ ↦ T (y + t • w)) (Ak w) 0 := by
    have hin : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have hTy : HasFDerivAt T Ak (y + (0 : ℝ) • w) := by simpa using hT_fd
    exact hTy.comp_hasDerivAt 0 hin
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcurve
  let tSeq : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  have ht_pos : ∀ j, 0 < tSeq j := fun j ↦ by dsimp [tSeq]; positivity
  have ht_lim : Tendsto tSeq atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun j ↦ (ht_pos j).ne'⟩
    simpa [tSeq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hnorm_lim : Tendsto (fun j ↦ ‖(tSeq j)⁻¹ • (T (y + tSeq j • w) - T y)‖)
      atTop (𝓝 ‖Ak w‖) := by simpa [Function.comp_def] using (hslope.comp ht_lim).norm
  refine le_of_tendsto hnorm_lim (Eventually.of_forall fun j ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos j).le)]
  have hlip := hT_lip (y + tSeq j • w) y
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos j).le] at hlip
  calc (tSeq j)⁻¹ * ‖T (y + tSeq j • w) - T y‖
      ≤ (tSeq j)⁻¹ * (ρ * (tSeq j * ‖w‖)) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (ht_pos j).le)
    _ = ρ * ‖w‖ := by
        have hne : tSeq j ≠ 0 := (ht_pos j).ne'
        field_simp

private lemma exists_contractive_majorant {u₀ ρ : ℝ} {b : ℕ → ℝ}
    (hu₀ : 0 ≤ u₀) (hρ : ρ ∈ Set.Ioo 0 1)
    (hb0 : ∀ k, 0 ≤ b k) (hb_lim : Tendsto b atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, u 0 = u₀ ∧ (∀ k, u (k + 1) = ρ * u k + b k) ∧
      (∀ k, 0 ≤ u k) ∧ Tendsto u atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun k ↦ Nat.rec u₀ (fun j uj ↦ ρ * uj + b j) k
  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k; induction k with
    | zero => exact hu₀
    | succ k ih => exact add_nonneg (mul_nonneg hρ.1.le ih) (hb0 k)
  exact ⟨u, rfl, fun _ ↦ rfl, hu_nonneg,
    contractive_seq_tendsto_zero hu_nonneg hb0 hb_lim hρ (n₀ := 0) fun _ _ ↦ le_rfl⟩

private lemma exists_norm_le_on_compact_ball {n m : ℕ} {Z : Type*} [NormedAddCommGroup Z]
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X) (R : ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → Z} (hΦ : Continuous Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ X, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      ‖Φ (x, y)‖ ≤ C := by
  have hcomp : IsCompact (Φ '' (X ×ˢ Metric.closedBall 0 R)) :=
    (hX.prod (isCompact_closedBall 0 R)).image hΦ
  obtain ⟨C, hC⟩ := hcomp.isBounded.exists_norm_le
  exact ⟨max C 0, le_max_right _ _, fun x hx y hy ↦
    (hC _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans (le_max_left _ _)⟩

private lemma exists_uniform_discrepancy_of_continuous {n m : ℕ} {Z : Type*}
    [NormedAddCommGroup Z]
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {R : ℝ} {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {yStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hySeq_mem : ∀ k, ∀ x ∈ X, ySeq k x ∈ Metric.closedBall 0 R)
    (hyStar_mem : ∀ x ∈ X, yStar x ∈ Metric.closedBall 0 R)
    {u : ℕ → ℝ} (hu_lim : Tendsto u atTop (𝓝 0))
    (hu_bd : ∀ k, ∀ x ∈ X, ‖ySeq k x - yStar x‖ ≤ u k)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → Z} (hΦ : Continuous Φ) :
    ∃ d : ℕ → ℝ, (∀ k, 0 ≤ d k) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ k, ∀ x ∈ X, ‖Φ (x, ySeq k x) - Φ (x, yStar x)‖ ≤ d k := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, fun _ _ hx ↦ False.elim hx⟩
  have hXne : X.Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨C_Φ, _, hC_Φ⟩ := exists_norm_le_on_compact_ball hX R hΦ
  let d : ℕ → ℝ := fun k ↦ sSup ((fun x ↦ ‖Φ (x, ySeq k x) - Φ (x, yStar x)‖) '' X)
  have hbdd : ∀ k, BddAbove ((fun x ↦ ‖Φ (x, ySeq k x) - Φ (x, yStar x)‖) '' X) := by
    intro k
    refine ⟨C_Φ + C_Φ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (norm_sub_le _ _).trans
      (add_le_add (hC_Φ x hx _ (hySeq_mem k x hx)) (hC_Φ x hx _ (hyStar_mem x hx)))
  have hd0 : ∀ k, 0 ≤ d k := fun k ↦
    (norm_nonneg _).trans (le_csSup (hbdd k) ⟨x₀, hx₀, rfl⟩)
  have hd_le : ∀ k, ∀ x ∈ X, ‖Φ (x, ySeq k x) - Φ (x, yStar x)‖ ≤ d k := fun k x hx ↦
    le_csSup (hbdd k) ⟨x, hx, rfl⟩
  refine ⟨d, hd0, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hd_le⟩
  have hK : IsCompact (X ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
    hX.prod (isCompact_closedBall 0 R)
  obtain ⟨δ, hδ, hΦ_δ⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hΦ.continuousOn)
      (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu_lim) δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hu_lt : u k < δ := by
    have h1 := hN k hk
    rw [Real.dist_0_eq_abs] at h1
    exact (le_abs_self _).trans_lt h1
  have hsup_le : d k ≤ ε / 2 := by
    apply csSup_le (hXne.image _)
    rintro _ ⟨x, hx, rfl⟩
    have hp_dist : dist (x, ySeq k x) (x, yStar x) < δ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
      exact (hu_bd k x hx).trans_lt hu_lt
    have hdΦ := hΦ_δ (x, ySeq k x) ⟨hx, hySeq_mem k x hx⟩ (x, yStar x) ⟨hx, hyStar_mem x hx⟩
      hp_dist
    rw [dist_eq_norm] at hdΦ
    exact hdΦ.le
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hd0 k)]; linarith

/-! ### Uniform hypergradient convergence and stationarity analysis -/

private lemma exists_uniform_bound_bdaIter_sub_lowerSolPt {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min R C_Fy : ℝ} {α β : ℕ → ℝ}
    (hm : 0 < m) (hA1 : Assumption1 X F f L_F L_f M₀) (hA2 : Assumption2 X F f σ)
    (hXne : X.Nonempty) (hR0 : 0 ≤ R)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1) (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1)
    (y₀ : EuclideanSpace ℝ (Fin m))
    (hySeq_mem : ∀ k, ∀ x ∈ X,
      bdaIter Set.univ F f μ s s α β y₀ k x ∈ Metric.closedBall 0 R)
    (hyStar_mem : ∀ x ∈ X, lowerSolPt f x ∈ Metric.closedBall 0 R)
    (hC_Fy0 : 0 ≤ C_Fy)
    (hC_Fy : ∀ x ∈ X, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      ‖gradient (F x) y‖ ≤ C_Fy) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    ∃ u₁ : ℕ → ℝ, (∀ k, 0 ≤ u₁ k) ∧ Tendsto u₁ atTop (𝓝 0) ∧
      ∀ k, ∀ x ∈ X, ‖ySeq k x - lowerSolPt f x‖ ≤ u₁ k := by
  intro ySeq
  rcases hXne with ⟨x_wit, hx_wit⟩
  let ρ : ℝ := 1 - s * β_min * (1 - μ) * σ
  have hρ : ρ ∈ Set.Ioo 0 1 :=
    (opNorm_id_sub_hess_le hm hA1 hA2 hs0 hs hμ hα hβ_min hβ hx_wit 0 0).1
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  let b₁ : ℕ → ℝ := fun k ↦ s * μ * C_Fy * α k
  have hb₁_nonneg : ∀ k, 0 ≤ b₁ k := fun k ↦ by
    have := (hα k).1; have := hμ.1; dsimp [b₁]; positivity
  have hb₁_lim : Tendsto b₁ atTop (𝓝 0) := by simpa [b₁] using hα_lim.const_mul (s * μ * C_Fy)
  obtain ⟨u₁, hu₁_zero, hu₁_succ, hu₁_nonneg, hu₁_lim⟩ :=
    exists_contractive_majorant (add_nonneg hR0 hR0) hρ hb₁_nonneg hb₁_lim
  refine ⟨u₁, hu₁_nonneg, hu₁_lim, fun k ↦ ?_⟩
  induction k with
  | zero =>
    intro x hx
    rw [hu₁_zero]
    have h1 : ‖ySeq 0 x‖ ≤ R := by simpa [ySeq, Metric.mem_closedBall] using hySeq_mem 0 x hx
    have h2 : ‖lowerSolPt f x‖ ≤ R := by simpa [Metric.mem_closedBall] using hyStar_mem x hx
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  | succ k ih =>
    intro x hx
    rw [hu₁_succ]
    let γk : ℝ := (1 - μ) * β k * s
    have hγk0 : 0 ≤ γk := mul_nonneg (mul_nonneg h1μ.le (hβ_min.le.trans (hβ k).1)) hs0.le
    have hγkLf : γk * L_f ≤ 1 := by
      have hγ_le_s : γk ≤ s := by
        have : (1 - μ) * β k ≤ 1 := by have := (hβ k).2; nlinarith [hμ.1]
        dsimp [γk]; nlinarith
      exact (mul_le_mul hγ_le_s (le_max_right L_F L_f)
        (hA1.smooth_f hx).nonneg hs0.le).trans hs.le
    have hgx_zero : gradient (f x) (lowerSolPt f x) = 0 := by
      have hf_c2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry f) := hA2.contDiff_f
      have hdiff_x : Differentiable ℝ (f x) := fun y ↦ by
        simpa [Function.comp_def] using
          ((contDiff_succ_iff_fderiv.mp hf_c2).1 (x, y)).comp y
            ((differentiableAt_const x).prodMk differentiableAt_id)
      exact gradient_lowerSolPt_eq_zero hA2.sigma_pos (hA2.strongConvex_f hx) hdiff_x
    have hstep_split : ySeq (k + 1) x - lowerSolPt f x =
        ((ySeq k x - γk • gradient (f x) (ySeq k x)) -
          (lowerSolPt f x - γk • gradient (f x) (lowerSolPt f x))) -
        (μ * α k * s) • gradient (F x) (ySeq k x) := by
      have hsucc : ySeq (k + 1) x = ySeq k x -
          ((μ * α k * s) • gradient (F x) (ySeq k x) +
            ((1 - μ) * β k * s) • gradient (f x) (ySeq k x)) :=
        bdaIter_univ_succ F f μ s s α β y₀ k x
      rw [hsucc, hgx_zero, smul_zero, sub_zero]; dsimp only [γk]; abel
    have hcontr := norm_sub_smul_grad_le_of_strongConvexOn (hA2.strongConvex_f hx)
      (hA1.smooth_f hx) hA2.sigma_pos hγk0 hγkLf (ySeq k x) (lowerSolPt f x)
    have hρ_le : 1 - γk * σ ≤ ρ := by
      have : β_min ≤ β k := (hβ k).1
      have hpos : 0 ≤ s * (1 - μ) * σ := by have := hA2.sigma_pos; positivity
      dsimp [γk, ρ]; nlinarith
    have hF_bd : ‖(μ * α k * s) • gradient (F x) (ySeq k x)‖ ≤ b₁ k := by
      have hw : 0 ≤ μ * α k * s := mul_nonneg (mul_nonneg hμ.1.le (hα k).1) hs0.le
      rw [norm_smul, Real.norm_of_nonneg hw]
      calc μ * α k * s * ‖gradient (F x) (ySeq k x)‖
          ≤ μ * α k * s * C_Fy :=
            mul_le_mul_of_nonneg_left (hC_Fy x hx (ySeq k x) (hySeq_mem k x hx)) hw
        _ = b₁ k := by dsimp [b₁]; ring
    calc ‖ySeq (k + 1) x - lowerSolPt f x‖
        ≤ ‖(ySeq k x - γk • gradient (f x) (ySeq k x)) -
            (lowerSolPt f x - γk • gradient (f x) (lowerSolPt f x))‖ +
          ‖(μ * α k * s) • gradient (F x) (ySeq k x)‖ := by rw [hstep_split]; exact norm_sub_le _ _
      _ ≤ (1 - γk * σ) * ‖ySeq k x - lowerSolPt f x‖ + b₁ k := add_le_add hcontr hF_bd
      _ ≤ ρ * ‖ySeq k x - lowerSolPt f x‖ + b₁ k :=
          add_le_add (mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _)) le_rfl
      _ ≤ ρ * u₁ k + b₁ k :=
          add_le_add (mul_le_mul_of_nonneg_left (ih x hx) hρ.1.le) le_rfl

private lemma exists_uniform_bound_fderiv_bdaIter_sub_lowerSolJacobian {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min R C_J : ℝ} {α β : ℕ → ℝ}
    (hm : 0 < m) (hA1 : Assumption1 X F f L_F L_f M₀) (hA2 : Assumption2 X F f σ)
    (hX : IsCompact X) (hXne : X.Nonempty)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1) (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1)
    (y₀ : EuclideanSpace ℝ (Fin m))
    (hySeq_mem : ∀ k, ∀ x ∈ X,
      bdaIter Set.univ F f μ s s α β y₀ k x ∈ Metric.closedBall 0 R)
    (hyStar_mem : ∀ x ∈ X, lowerSolPt f x ∈ Metric.closedBall 0 R)
    (hC_J0 : 0 ≤ C_J) (hC_J : ∀ x ∈ X, ‖lowerSolJacobian f x‖ ≤ C_J)
    {u₁ : ℕ → ℝ} (hu₁_lim : Tendsto u₁ atTop (𝓝 0))
    (hu₁_bd : ∀ k, ∀ x ∈ X,
      ‖bdaIter Set.univ F f μ s s α β y₀ k x - lowerSolPt f x‖ ≤ u₁ k) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    ∃ u₂ : ℕ → ℝ, (∀ k, 0 ≤ u₂ k) ∧ Tendsto u₂ atTop (𝓝 0) ∧
      ∀ k, ∀ x ∈ X, ‖fderiv ℝ (ySeq k) x - lowerSolJacobian f x‖ ≤ u₂ k := by
  intro ySeq
  rcases hXne with ⟨x_wit, hx_wit⟩
  let ρ : ℝ := 1 - s * β_min * (1 - μ) * σ
  have hρ : ρ ∈ Set.Ioo 0 1 :=
    (opNorm_id_sub_hess_le hm hA1 hA2 hs0 hs hμ hα hβ_min hβ hx_wit 0 0).1
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  obtain ⟨C_Fyx, hC_Fyx0, hC_Fyx⟩ :=
    exists_norm_le_on_compact_ball hX R (continuous_mixedHessian_yx hA2.contDiff_F)
  obtain ⟨C_Fyy, hC_Fyy0, hC_Fyy⟩ :=
    exists_norm_le_on_compact_ball hX R (continuous_partialHessian_yy hA2.contDiff_F)
  obtain ⟨d_fyx, hd_fyx0, hd_fyx_lim, hd_fyx⟩ :=
    exists_uniform_discrepancy_of_continuous hX hySeq_mem hyStar_mem hu₁_lim hu₁_bd
      (continuous_mixedHessian_yx hA2.contDiff_f)
  obtain ⟨d_fyy, hd_fyy0, hd_fyy_lim, hd_fyy⟩ :=
    exists_uniform_discrepancy_of_continuous hX hySeq_mem hyStar_mem hu₁_lim hu₁_bd
      (continuous_partialHessian_yy hA2.contDiff_f)
  let b₂ : ℕ → ℝ := fun k ↦
    s * (1 - μ) * d_fyx k + s * (1 - μ) * C_J * d_fyy k +
      s * μ * (C_Fyx + C_Fyy * C_J) * α k
  have hb₂_nonneg : ∀ k, 0 ≤ b₂ k := fun k ↦ by
    have := hd_fyx0 k; have := hd_fyy0 k; have := (hα k).1; have := hμ.1
    dsimp [b₂]; positivity
  have hb₂_lim : Tendsto b₂ atTop (𝓝 0) := by
    have hl1 : Tendsto (fun k ↦ s * (1 - μ) * d_fyx k) atTop (𝓝 0) := by
      simpa using hd_fyx_lim.const_mul (s * (1 - μ))
    have hl2 : Tendsto (fun k ↦ s * (1 - μ) * C_J * d_fyy k) atTop (𝓝 0) := by
      simpa using hd_fyy_lim.const_mul (s * (1 - μ) * C_J)
    have hl3 : Tendsto (fun k ↦ s * μ * (C_Fyx + C_Fyy * C_J) * α k) atTop (𝓝 0) := by
      simpa using hα_lim.const_mul (s * μ * (C_Fyx + C_Fyy * C_J))
    simpa [b₂] using (hl1.add hl2).add hl3
  obtain ⟨u₂, hu₂_zero, hu₂_succ, hu₂_nonneg, hu₂_lim⟩ :=
    exists_contractive_majorant hC_J0 hρ hb₂_nonneg hb₂_lim
  refine ⟨u₂, hu₂_nonneg, hu₂_lim, fun k ↦ ?_⟩
  induction k with
  | zero =>
    intro x hx
    have hy0 : ySeq 0 = fun _ ↦ y₀ := funext (bdaIter_zero Set.univ F f μ s s α β y₀)
    rw [hy0, fderiv_const_apply, zero_sub, norm_neg, hu₂_zero]
    exact hC_J x hx
  | succ k ih =>
    intro x hx
    rw [hu₂_succ]
    set Jk := fderiv ℝ (ySeq k) x
    set Jstar := lowerSolJacobian f x
    set H_Fyx := fderiv ℝ (fun x' ↦ gradient (F x') (ySeq k x)) x
    set H_Fyy := fderiv ℝ (gradient (F x)) (ySeq k x)
    set H_fyx := fderiv ℝ (fun x' ↦ gradient (f x') (ySeq k x)) x
    set H_fyy := fderiv ℝ (gradient (f x)) (ySeq k x)
    set H_fyx0 := fderiv ℝ (fun x' ↦ gradient (f x') (lowerSolPt f x)) x
    set H_fyy0 := fderiv ℝ (gradient (f x)) (lowerSolPt f x)
    let Ak := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) -
      ((μ * α k * s) • H_Fyy + ((1 - μ) * β k * s) • H_fyy)
    have himp_zero : H_fyx0 + H_fyy0.comp Jstar = 0 := by
      have hinv := isInvertible_fderiv_gradient_of_strongConvexOn hA2.sigma_pos
        hA2.contDiff_f (hA2.strongConvex_f hx) (y := lowerSolPt f x)
      have hcomp_inv : H_fyy0.comp Jstar = -H_fyx0 := by
        dsimp only [Jstar]
        rw [lowerSolJacobian_def, ContinuousLinearMap.comp_neg]
        have heq : H_fyy0.comp (H_fyy0.inverse.comp H_fyx0) =
            (H_fyy0.comp H_fyy0.inverse).comp H_fyx0 := by
          refine ContinuousLinearMap.ext fun v ↦ rfl
        rw [heq, hinv.self_comp_inverse, ContinuousLinearMap.id_comp]
      rw [hcomp_inv, add_neg_cancel]
    have hJ_split : fderiv ℝ (ySeq (k + 1)) x - Jstar =
        Ak.comp (Jk - Jstar) -
          (μ * α k * s) • (H_Fyx + H_Fyy.comp Jstar) -
          ((1 - μ) * β k * s) • ((H_fyx - H_fyx0) + (H_fyy - H_fyy0).comp Jstar) := by
      rw [fderiv_bdaIter_univ_succ hA2.contDiff_F hA2.contDiff_f μ s α β y₀ k x]
      change (Jk - ((μ * α k * s) • (H_Fyx + H_Fyy.comp Jk) +
        ((1 - μ) * β k * s) • (H_fyx + H_fyy.comp Jk))) - Jstar = _
      have hsub_imp : (H_fyx - H_fyx0) + (H_fyy - H_fyy0).comp Jstar =
          (H_fyx + H_fyy.comp Jstar) - (H_fyx0 + H_fyy0.comp Jstar) := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]; abel
      rw [hsub_imp, himp_zero, sub_zero]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [Ak, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_apply, map_sub, smul_add]
      abel
    have hAk_norm : ‖Ak‖ ≤ ρ :=
      (opNorm_id_sub_hess_le hm hA1 hA2 hs0 hs hμ hα hβ_min hβ hx k (ySeq k x)).2
    have hterm1 : ‖Ak.comp (Jk - Jstar)‖ ≤ ρ * u₂ k :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hAk_norm (ih x hx) (norm_nonneg _) hρ.1.le)
    have hterm2 : ‖(μ * α k * s) • (H_Fyx + H_Fyy.comp Jstar)‖ ≤
        s * μ * (C_Fyx + C_Fyy * C_J) * α k := by
      have hw : 0 ≤ μ * α k * s := mul_nonneg (mul_nonneg hμ.1.le (hα k).1) hs0.le
      rw [norm_smul, Real.norm_of_nonneg hw]
      have h1 : ‖H_Fyx + H_Fyy.comp Jstar‖ ≤ C_Fyx + C_Fyy * C_J := by
        calc ‖H_Fyx + H_Fyy.comp Jstar‖
            ≤ ‖H_Fyx‖ + ‖H_Fyy‖ * ‖Jstar‖ :=
              (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
          _ ≤ C_Fyx + C_Fyy * C_J := add_le_add (hC_Fyx x hx (ySeq k x) (hySeq_mem k x hx))
              (mul_le_mul (hC_Fyy x hx (ySeq k x) (hySeq_mem k x hx)) (hC_J x hx)
                (norm_nonneg _) hC_Fyy0)
      calc μ * α k * s * ‖H_Fyx + H_Fyy.comp Jstar‖
          ≤ μ * α k * s * (C_Fyx + C_Fyy * C_J) := mul_le_mul_of_nonneg_left h1 hw
        _ = s * μ * (C_Fyx + C_Fyy * C_J) * α k := by ring
    have hterm3 : ‖((1 - μ) * β k * s) • ((H_fyx - H_fyx0) + (H_fyy - H_fyy0).comp Jstar)‖ ≤
        s * (1 - μ) * d_fyx k + s * (1 - μ) * C_J * d_fyy k := by
      have hw : 0 ≤ (1 - μ) * β k * s :=
        mul_nonneg (mul_nonneg h1μ.le (hβ_min.le.trans (hβ k).1)) hs0.le
      have hw_le : (1 - μ) * β k * s ≤ s * (1 - μ) := by
        calc (1 - μ) * β k * s ≤ (1 - μ) * 1 * s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ k).2 h1μ.le) hs0.le
          _ = s * (1 - μ) := by ring
      rw [norm_smul, Real.norm_of_nonneg hw]
      have hd1 : ‖H_fyx - H_fyx0‖ ≤ d_fyx k := hd_fyx k x hx
      have hd2 : ‖(H_fyy - H_fyy0).comp Jstar‖ ≤ d_fyy k * C_J :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hd_fyy k x hx) (hC_J x hx) (norm_nonneg _) (hd_fyy0 k))
      have hsum : ‖(H_fyx - H_fyx0) + (H_fyy - H_fyy0).comp Jstar‖ ≤ d_fyx k + d_fyy k * C_J :=
        (norm_add_le _ _).trans (add_le_add hd1 hd2)
      calc (1 - μ) * β k * s * ‖(H_fyx - H_fyx0) + (H_fyy - H_fyy0).comp Jstar‖
          ≤ (s * (1 - μ)) * (d_fyx k + d_fyy k * C_J) :=
            mul_le_mul hw_le hsum (norm_nonneg _) (by positivity)
        _ = s * (1 - μ) * d_fyx k + s * (1 - μ) * C_J * d_fyy k := by ring
    calc ‖fderiv ℝ (ySeq (k + 1)) x - Jstar‖
        ≤ ‖Ak.comp (Jk - Jstar)‖ + ‖(μ * α k * s) • (H_Fyx + H_Fyy.comp Jstar)‖ +
          ‖((1 - μ) * β k * s) • ((H_fyx - H_fyx0) + (H_fyy - H_fyy0).comp Jstar)‖ := by
            rw [hJ_split]
            exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ρ * u₂ k + s * μ * (C_Fyx + C_Fyy * C_J) * α k +
          (s * (1 - μ) * d_fyx k + s * (1 - μ) * C_J * d_fyy k) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = ρ * u₂ k + b₂ k := by dsimp [b₂]; ring

private lemma exists_uniform_bound_approxVal_grad_sub_optimisticHypergrad {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min : ℝ} {α β : ℕ → ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hA2 : Assumption2 X F f σ)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_anti : Antitone α) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1) (hβ_anti : Antitone β)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    ∃ u₃ : ℕ → ℝ, (∀ k, 0 ≤ u₃ k) ∧ Tendsto u₃ atTop (𝓝 0) ∧
      ∀ k, ∀ x ∈ X, ‖gradient (approxVal F ySeq k) x - optimisticHypergrad F f x‖ ≤ u₃ k := by
  intro ySeq
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, fun _ _ hx ↦ False.elim hx⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      ⟨fun u v ↦ by ext i; exact Fin.elim0 i⟩
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, fun k x _ ↦ ?_⟩
    rw [gradient_approxVal_bdaIter_univ hA2.contDiff_F hA2.contDiff_f μ s α β y₀ k x,
      optimisticHypergrad_def,
      Subsingleton.elim (bdaIter Set.univ F f μ s s α β y₀ k x) (lowerSolPt f x),
      Subsingleton.elim (gradient (F x) (lowerSolPt f x)) 0]
    simp
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hsc_X : ∀ x ∈ X, StrongConvexOn Set.univ σ (f x) := fun _ hx ↦ hA2.strongConvex_f hx
  have hyStar_cont : ContinuousOn (lowerSolPt f) X :=
    continuousOn_lowerSolPt hA2.sigma_pos hA2.contDiff_f hsc_X
  have hJStar_cont : ContinuousOn (lowerSolJacobian f) X :=
    continuousOn_lowerSolJacobian hA2.sigma_pos hA2.contDiff_f hsc_X
  obtain ⟨R₁, hR₁0, hR₁⟩ :=
    exists_compact_ball_bdaIter_univ hA1 hlb hX hs0 hs hμ hα hα_anti hβ_min hβ hβ_anti y₀
  obtain ⟨R₂, hR₂⟩ := (hX.image_of_continuousOn hyStar_cont).isBounded.exists_norm_le
  let R : ℝ := max R₁ (max R₂ 0)
  have hR0 : 0 ≤ R := hR₁0.trans (le_max_left _ _)
  have hySeq_mem : ∀ k, ∀ x ∈ X, ySeq k x ∈ Metric.closedBall 0 R := fun k x hx ↦
    Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₁ k x hx)
  have hyStar_mem : ∀ x ∈ X, lowerSolPt f x ∈ Metric.closedBall 0 R := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₂ _ ⟨x, hx, rfl⟩).trans ((le_max_left R₂ 0).trans (le_max_right R₁ _))
  obtain ⟨C_J, hC_J0, hC_J⟩ : ∃ C_J : ℝ, 0 ≤ C_J ∧ ∀ x ∈ X, ‖lowerSolJacobian f x‖ ≤ C_J := by
    obtain ⟨C, hC⟩ := (hX.image_of_continuousOn hJStar_cont).isBounded.exists_norm_le
    exact ⟨max C 0, le_max_right _ _, fun x hx ↦
      (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C_Fy, hC_Fy0, hC_Fy⟩ :=
    exists_norm_le_on_compact_ball hX R (contDiff_one_partialGrad_right hA2.contDiff_F).continuous
  obtain ⟨u₁, _, hu₁_lim, hu₁_bd⟩ :=
    exists_uniform_bound_bdaIter_sub_lowerSolPt hm hA1 hA2 hXne hR0 hs0 hs hμ hα hα_lim
      hβ_min hβ y₀ hySeq_mem hyStar_mem hC_Fy0 hC_Fy
  obtain ⟨u₂, hu₂_nonneg, hu₂_lim, hu₂_bd⟩ :=
    exists_uniform_bound_fderiv_bdaIter_sub_lowerSolJacobian hm hA1 hA2 hX hXne hs0 hs hμ
      hα hα_lim hβ_min hβ y₀ hySeq_mem hyStar_mem hC_J0 hC_J hu₁_lim hu₁_bd
  obtain ⟨d_Fx, hd_Fx0, hd_Fx_lim, hd_Fx⟩ :=
    exists_uniform_discrepancy_of_continuous hX hySeq_mem hyStar_mem hu₁_lim hu₁_bd
      (contDiff_one_partialGrad_left hA2.contDiff_F).continuous
  obtain ⟨d_Fy, hd_Fy0, hd_Fy_lim, hd_Fy⟩ :=
    exists_uniform_discrepancy_of_continuous hX hySeq_mem hyStar_mem hu₁_lim hu₁_bd
      (contDiff_one_partialGrad_right hA2.contDiff_F).continuous
  let u₃ : ℕ → ℝ := fun k ↦ d_Fx k + u₂ k * C_Fy + C_J * d_Fy k
  have hu₃_nonneg : ∀ k, 0 ≤ u₃ k := fun k ↦ by
    have := hd_Fx0 k; have := hu₂_nonneg k; have := hd_Fy0 k; dsimp [u₃]; positivity
  have hu₃_lim : Tendsto u₃ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ u₂ k * C_Fy) atTop (𝓝 0) := by simpa using hu₂_lim.mul_const C_Fy
    have h2 : Tendsto (fun k ↦ C_J * d_Fy k) atTop (𝓝 0) := by simpa using hd_Fy_lim.const_mul C_J
    simpa [u₃] using (hd_Fx_lim.add h1).add h2
  refine ⟨u₃, hu₃_nonneg, hu₃_lim, fun k x hx ↦ ?_⟩
  rw [gradient_approxVal_bdaIter_univ hA2.contDiff_F hA2.contDiff_f μ s α β y₀ k x,
    optimisticHypergrad_def]
  have hsplit :
      (gradient (fun x' ↦ F x' (ySeq k x)) x +
          (ContinuousLinearMap.adjoint (fderiv ℝ (ySeq k) x)) (gradient (F x) (ySeq k x))) -
        (gradient (fun x' ↦ F x' (lowerSolPt f x)) x +
          (ContinuousLinearMap.adjoint (lowerSolJacobian f x))
            (gradient (F x) (lowerSolPt f x))) =
      (gradient (fun x' ↦ F x' (ySeq k x)) x -
          gradient (fun x' ↦ F x' (lowerSolPt f x)) x) +
        (ContinuousLinearMap.adjoint (fderiv ℝ (ySeq k) x - lowerSolJacobian f x))
          (gradient (F x) (ySeq k x)) +
        (ContinuousLinearMap.adjoint (lowerSolJacobian f x))
          (gradient (F x) (ySeq k x) - gradient (F x) (lowerSolPt f x)) := by
    rw [map_sub, sub_apply, map_sub]; abel
  rw [hsplit]
  have ht1 := hd_Fx k x hx
  have ht2 : ‖(ContinuousLinearMap.adjoint (fderiv ℝ (ySeq k) x - lowerSolJacobian f x))
      (gradient (F x) (ySeq k x))‖ ≤ u₂ k * C_Fy := by
    calc ‖(ContinuousLinearMap.adjoint (fderiv ℝ (ySeq k) x - lowerSolJacobian f x))
          (gradient (F x) (ySeq k x))‖
        ≤ ‖fderiv ℝ (ySeq k) x - lowerSolJacobian f x‖ * ‖gradient (F x) (ySeq k x)‖ := by
          rw [← ContinuousLinearMap.adjoint.norm_map]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ u₂ k * C_Fy := mul_le_mul (hu₂_bd k x hx)
          (hC_Fy x hx (ySeq k x) (hySeq_mem k x hx)) (norm_nonneg _) (hu₂_nonneg k)
  have ht3 : ‖(ContinuousLinearMap.adjoint (lowerSolJacobian f x))
      (gradient (F x) (ySeq k x) - gradient (F x) (lowerSolPt f x))‖ ≤ C_J * d_Fy k := by
    calc ‖(ContinuousLinearMap.adjoint (lowerSolJacobian f x))
          (gradient (F x) (ySeq k x) - gradient (F x) (lowerSolPt f x))‖
        ≤ ‖lowerSolJacobian f x‖ *
            ‖gradient (F x) (ySeq k x) - gradient (F x) (lowerSolPt f x)‖ := by
          simpa [ContinuousLinearMap.adjoint.norm_map] using ContinuousLinearMap.le_opNorm
            (ContinuousLinearMap.adjoint (lowerSolJacobian f x))
            (gradient (F x) (ySeq k x) - gradient (F x) (lowerSolPt f x))
      _ ≤ C_J * d_Fy k := mul_le_mul (hC_J x hx) (hd_Fy k x hx) (norm_nonneg _) hC_J0
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add ht1 ht2) ht3)

private lemma tendsto_sSup_approxVal_grad_sub_optimisticHypergrad {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min : ℝ} {α β : ℕ → ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hA2 : Assumption2 X F f σ)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X) (hXne : X.Nonempty)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_anti : Antitone α) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1) (hβ_anti : Antitone β)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    Tendsto (fun k ↦ sSup ((fun x ↦
      ‖gradient (approxVal F ySeq k) x - optimisticHypergrad F f x‖) '' X)) atTop (𝓝 0) := by
  intro ySeq
  obtain ⟨u₃, _, hu₃_lim, hu₃_bd⟩ :=
    exists_uniform_bound_approxVal_grad_sub_optimisticHypergrad hA1 hA2 hlb hX hs0 hs hμ
      hα hα_anti hα_lim hβ_min hβ hβ_anti y₀
  rcases hXne with ⟨x₀, hx₀⟩
  have hXne' : X.Nonempty := ⟨x₀, hx₀⟩
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hu₃_lim
  · have hbdd : BddAbove ((fun x ↦
        ‖gradient (approxVal F ySeq k) x - optimisticHypergrad F f x‖) '' X) :=
      ⟨u₃ k, by rintro _ ⟨x, hx, rfl⟩; exact hu₃_bd k x hx⟩
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  · apply csSup_le (hXne'.image _)
    rintro _ ⟨x, hx, rfl⟩; exact hu₃_bd k x hx

private lemma tendstoUniformlyOn_approxVal_grad_optimisticHypergrad {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min : ℝ} {α β : ℕ → ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hA2 : Assumption2 X F f σ)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_anti : Antitone α) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1) (hβ_anti : Antitone β)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    TendstoUniformlyOn (fun k x ↦ gradient (approxVal F ySeq k) x)
      (optimisticHypergrad F f) atTop X := by
  intro ySeq
  obtain ⟨u₃, hu₃_nonneg, hu₃_lim, hu₃_bd⟩ :=
    exists_uniform_bound_approxVal_grad_sub_optimisticHypergrad hA1 hA2 hlb hX hs0 hs hμ
      hα hα_anti hα_lim hβ_min hβ hβ_anti y₀
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu₃_lim) ε hε
  refine eventually_atTop.mpr ⟨N, fun k hk x hx ↦ ?_⟩
  have hu_lt : u₃ k < ε := by
    have hd := hN k hk
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (hu₃_nonneg k)] at hd
  rw [dist_comm, dist_eq_norm]
  exact (hu₃_bd k x hx).trans_lt hu_lt

/-- Uniform convergence on `X` of the approximate single-level hypergradients
`∇ φ_k(x) = gradient (approxVal F ySeq k) x` to the ambient value-function gradient
`∇ φ(x) = gradient (optimisticVal Set.univ F f) x` when `f(x, ·)` is `σ`-strongly convex on an
open neighborhood `U ⊇ X` (supremum formulation for nonempty `X`, together with
`TendstoUniformlyOn` valid for arbitrary `X`). -/
theorem prop1 {n m : ℕ}
    {X U : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min : ℝ} {α β : ℕ → ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hA2 : Assumption2 X F f σ)
    (hU_open : IsOpen U) (hXU : X ⊆ U)
    (hscU : ∀ x ∈ U, StrongConvexOn Set.univ σ (f x))
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_anti : Antitone α) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1) (hβ_anti : Antitone β)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    TendstoUniformlyOn (fun k x ↦ gradient (approxVal F ySeq k) x)
      (gradient (optimisticVal Set.univ F f)) atTop X ∧
    (X.Nonempty →
      Tendsto (fun k ↦ sSup ((fun x ↦
        ‖gradient (approxVal F ySeq k) x - gradient (optimisticVal Set.univ F f) x‖) '' X))
        atTop (𝓝 0)) := by
  intro ySeq
  have hgrad_eq : ∀ x ∈ X, gradient (optimisticVal Set.univ F f) x = optimisticHypergrad F f x := by
    intro x hx
    rw [gradient_optimisticVal_univ_eq hU_open (hXU hx) hA2.sigma_pos hA2.contDiff_F
      hA2.contDiff_f hscU, fderiv_lowerSolPt_eq hU_open (hXU hx) hA2.sigma_pos hA2.contDiff_f hscU,
      optimisticHypergrad_def, lowerSolJacobian_def]
  refine ⟨?_, fun hXne ↦ ?_⟩
  · have hunif := tendstoUniformlyOn_approxVal_grad_optimisticHypergrad hA1 hA2 hlb hX hs0 hs hμ
      hα hα_anti hα_lim hβ_min hβ hβ_anti y₀
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with k hk x hx
    rw [hgrad_eq x hx]
    exact hk x hx
  · have hsup := tendsto_sSup_approxVal_grad_sub_optimisticHypergrad hA1 hA2 hlb hX hXne hs0 hs hμ
      hα hα_anti hα_lim hβ_min hβ hβ_anti y₀
    have himg : ∀ k, ((fun x ↦
        ‖gradient (approxVal F ySeq k) x - gradient (optimisticVal Set.univ F f) x‖) '' X) =
        ((fun x ↦ ‖gradient (approxVal F ySeq k) x - optimisticHypergrad F f x‖) '' X) := by
      intro k; refine image_congr fun x hx ↦ ?_; rw [hgrad_eq x hx]
    simpa [himg] using hsup

/-- Within-`X` uniform convergence of the approximate single-level hypergradients to
`gradientWithin (optimisticVal Set.univ F f) X` under standing `Assumption1`, `Assumption2 X F f σ`,
and `UniqueDiffOn ℝ X` (requiring no strong convexity outside `X`). -/
theorem prop1_within {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min : ℝ} {α β : ℕ → ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hA2 : Assumption2 X F f σ)
    (hXdiff : UniqueDiffOn ℝ X)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_anti : Antitone α) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1) (hβ_anti : Antitone β)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    TendstoUniformlyOn (fun k x ↦ gradientWithin (approxVal F ySeq k) X x)
      (gradientWithin (optimisticVal Set.univ F f) X) atTop X ∧
    (X.Nonempty →
      Tendsto (fun k ↦ sSup ((fun x ↦
        ‖gradientWithin (approxVal F ySeq k) X x -
          gradientWithin (optimisticVal Set.univ F f) X x‖) '' X))
        atTop (𝓝 0)) := by
  intro ySeq
  have hgrad_opt : ∀ x ∈ X,
      gradientWithin (optimisticVal Set.univ F f) X x = optimisticHypergrad F f x := by
    intro x hx
    rw [gradientWithin_optimisticVal_univ_eq hA2 hXdiff hx,
      fderivWithin_lowerSolPt_eq hA2 hXdiff hx, optimisticHypergrad_def, lowerSolJacobian_def]
  have hgrad_app : ∀ k, ∀ x ∈ X,
      gradientWithin (approxVal F ySeq k) X x = gradient (approxVal F ySeq k) x := by
    intro k x hx
    have happ_diff := (hasGradientAt_approxVal_bdaIter_univ hA2.contDiff_F hA2.contDiff_f
      μ s α β y₀ k x).differentiableAt
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradientWithin, toDual_gradient,
      happ_diff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hXdiff x hx),
      happ_diff.hasFDerivAt.fderiv]
  refine ⟨?_, fun hXne ↦ ?_⟩
  · have hunif := tendstoUniformlyOn_approxVal_grad_optimisticHypergrad hA1 hA2 hlb hX hs0 hs hμ
      hα hα_anti hα_lim hβ_min hβ hβ_anti y₀
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with k hk x hx
    rw [hgrad_opt x hx, hgrad_app k x hx]
    exact hk x hx
  · have hsup := tendsto_sSup_approxVal_grad_sub_optimisticHypergrad hA1 hA2 hlb hX hXne hs0 hs hμ
      hα hα_anti hα_lim hβ_min hβ hβ_anti y₀
    have himg : ∀ k, ((fun x ↦
        ‖gradientWithin (approxVal F ySeq k) X x -
          gradientWithin (optimisticVal Set.univ F f) X x‖) '' X) =
        ((fun x ↦ ‖gradient (approxVal F ySeq k) x - optimisticHypergrad F f x‖) '' X) := by
      intro k; refine image_congr fun x hx ↦ ?_; rw [hgrad_app k x hx, hgrad_opt x hx]
    simpa [himg] using hsup

private lemma stationary_of_tendstoUniformlyOn {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {gSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gLim : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hunif : TendstoUniformlyOn gSeq gLim atTop X)
    (hgLim : ContinuousOn gLim X)
    {xSeq εSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxSeq : ∀ K, xSeq K ∈ X) (hεSeq : ∀ K, εSeq K = gSeq K (xSeq K))
    (hε_lim : Tendsto εSeq atTop (𝓝 0))
    {xBar : EuclideanSpace ℝ (Fin n)} (hcl : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧ gLim xBar = 0 := by
  have hxBar : xBar ∈ X := by
    by_contra hxnot
    have hcompl : Xᶜ ∈ 𝓝 xBar := hX.isClosed.isOpen_compl.mem_nhds hxnot
    obtain ⟨K, _, hK⟩ :=
      (Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp hcl Xᶜ hcompl)) 0
    exact hK (hxSeq K)
  refine ⟨hxBar, ?_⟩
  suffices h0 : ‖gLim xBar‖ ≤ 0 from norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hε3 : 0 < ε / 3 := by positivity
  have hcont_at : Tendsto gLim (𝓝[X] xBar) (𝓝 (gLim xBar)) := hgLim xBar hxBar
  have hmem_within : {x | dist (gLim x) (gLim xBar) < ε / 3} ∈ 𝓝[X] xBar :=
    hcont_at (Metric.ball_mem_nhds _ hε3)
  obtain ⟨V, hV, hVX⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem_within
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 3) hε3)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hε_lim) (ε / 3) hε3
  obtain ⟨K, hK_ge, hKV⟩ :=
    (Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp hcl V hV)) (max K₁ K₂)
  have h1 : ‖gLim xBar - gLim (xSeq K)‖ < ε / 3 := by
    have hd : dist (gLim (xSeq K)) (gLim xBar) < ε / 3 := hVX ⟨hKV, hxSeq K⟩
    rwa [dist_comm, dist_eq_norm] at hd
  have h2 : ‖gLim (xSeq K) - gSeq K (xSeq K)‖ < ε / 3 := by
    have hd := hK₁ K ((le_max_left K₁ K₂).trans hK_ge) (xSeq K) (hxSeq K)
    rwa [dist_eq_norm] at hd
  have h3 : ‖gSeq K (xSeq K)‖ < ε / 3 := by
    have hd := hK₂ K ((le_max_right K₁ K₂).trans hK_ge)
    rwa [hεSeq K, dist_zero_right] at hd
  have htri : ‖gLim xBar‖ ≤ ‖gLim xBar - gLim (xSeq K)‖ +
      ‖gLim (xSeq K) - gSeq K (xSeq K)‖ + ‖gSeq K (xSeq K)‖ := by
    have hsplit : gLim xBar = (gLim xBar - gLim (xSeq K)) +
        (gLim (xSeq K) - gSeq K (xSeq K)) + gSeq K (xSeq K) := by abel
    calc ‖gLim xBar‖
        = ‖(gLim xBar - gLim (xSeq K)) + (gLim (xSeq K) - gSeq K (xSeq K)) +
            gSeq K (xSeq K)‖ := by rw [← hsplit]
      _ ≤ ‖gLim xBar - gLim (xSeq K)‖ + ‖gLim (xSeq K) - gSeq K (xSeq K)‖ +
            ‖gSeq K (xSeq K)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Any cluster point `xBar` of `ε_K`-stationary iterates `x_K ∈ X` satisfying
`ε_K = gradient (approxVal F ySeq K) x_K → 0` is a stationary point of the exact upper-level
value function `optimisticVal Set.univ F f` (`0 = gradient (optimisticVal Set.univ F f) xBar`)
when `f(x, ·)` is `σ`-strongly convex on an open neighborhood `U ⊇ X`. -/
theorem thm_stationary {n m : ℕ}
    {X U : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min : ℝ} {α β : ℕ → ℝ}
    {xSeq εSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hA2 : Assumption2 X F f σ)
    (hU_open : IsOpen U) (hXU : X ⊆ U)
    (hscU : ∀ x ∈ U, StrongConvexOn Set.univ σ (f x))
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_anti : Antitone α) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1) (hβ_anti : Antitone β)
    (y₀ : EuclideanSpace ℝ (Fin m))
    (hxSeq : ∀ K, xSeq K ∈ X)
    (hεSeq : ∀ K,
      εSeq K = gradient (approxVal F (bdaIter Set.univ F f μ s s α β y₀) K) (xSeq K))
    (hε_lim : Tendsto εSeq atTop (𝓝 0))
    {xBar : EuclideanSpace ℝ (Fin n)} (hcl : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧ 0 = gradient (optimisticVal Set.univ F f) xBar := by
  have hunif := (prop1 hA1 hA2 hU_open hXU hscU hlb hX hs0 hs hμ
    hα hα_anti hα_lim hβ_min hβ hβ_anti y₀).1
  have hgrad_cont : ContinuousOn (gradient (optimisticVal Set.univ F f)) X := by
    refine (continuousOn_optimisticHypergrad hA2).congr fun x hx ↦ ?_
    rw [gradient_optimisticVal_univ_eq hU_open (hXU hx) hA2.sigma_pos hA2.contDiff_F
      hA2.contDiff_f hscU, fderiv_lowerSolPt_eq hU_open (hXU hx) hA2.sigma_pos hA2.contDiff_f hscU,
      optimisticHypergrad_def, lowerSolJacobian_def]
  obtain ⟨hxBar, hzero⟩ :=
    stationary_of_tendstoUniformlyOn hX hunif hgrad_cont hxSeq hεSeq hε_lim hcl
  exact ⟨hxBar, hzero.symm⟩

/-- Within-`X` stationarity of any cluster point `xBar` of `ε_K`-stationary iterates under pure
`Assumption1`, `Assumption2 X F f σ`, and `UniqueDiffOn ℝ X` (with no strong convexity outside `X`);
moreover, if `xBar ∈ interior X`, the ambient gradient also vanishes at `xBar`. -/
theorem thm_stationary_within {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ σ μ s β_min : ℝ} {α β : ℕ → ℝ}
    {xSeq εSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hA2 : Assumption2 X F f σ)
    (hXdiff : UniqueDiffOn ℝ X)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_anti : Antitone α) (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1) (hβ_anti : Antitone β)
    (y₀ : EuclideanSpace ℝ (Fin m))
    (hxSeq : ∀ K, xSeq K ∈ X)
    (hεSeq : ∀ K,
      εSeq K = gradientWithin (approxVal F (bdaIter Set.univ F f μ s s α β y₀) K) X (xSeq K))
    (hε_lim : Tendsto εSeq atTop (𝓝 0))
    {xBar : EuclideanSpace ℝ (Fin n)} (hcl : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧ 0 = gradientWithin (optimisticVal Set.univ F f) X xBar ∧
      (xBar ∈ interior X → DifferentiableAt ℝ (optimisticVal Set.univ F f) xBar ∧
        0 = gradient (optimisticVal Set.univ F f) xBar) := by
  have hunif := (prop1_within hA1 hA2 hXdiff hlb hX hs0 hs hμ
    hα hα_anti hα_lim hβ_min hβ hβ_anti y₀).1
  have hgrad_cont : ContinuousOn (gradientWithin (optimisticVal Set.univ F f) X) X := by
    refine (continuousOn_optimisticHypergrad hA2).congr fun x hx ↦ ?_
    rw [gradientWithin_optimisticVal_univ_eq hA2 hXdiff hx,
      fderivWithin_lowerSolPt_eq hA2 hXdiff hx, optimisticHypergrad_def, lowerSolJacobian_def]
  obtain ⟨hxBar, hzero⟩ :=
    stationary_of_tendstoUniformlyOn hX hunif hgrad_cont hxSeq hεSeq hε_lim hcl
  refine ⟨hxBar, hzero.symm, fun hxInt ↦ ?_⟩
  have hA2_int : Assumption2 (interior X) F f σ := assumption2_iff.mpr
    ⟨hA2.sigma_pos, hA2.contDiff_F, hA2.contDiff_f,
      fun _ hx ↦ hA2.strongConvex_f (interior_subset hx)⟩
  have hw := hasGradientWithinAt_optimisticVal_univ hA2_int hxInt
  have hg : HasGradientAt (optimisticVal Set.univ F f) (optimisticHypergrad F f xBar) xBar :=
    hasGradientAt_iff_hasFDerivAt.mpr
      ((hasGradientWithinAt_iff_hasFDerivWithinAt.mp hw).hasFDerivAt
        (isOpen_interior.mem_nhds hxInt))
  have hopt_eq : gradientWithin (optimisticVal Set.univ F f) X xBar =
      optimisticHypergrad F f xBar := by
    rw [gradientWithin_optimisticVal_univ_eq hA2 hXdiff hxBar,
      fderivWithin_lowerSolPt_eq hA2 hXdiff hxBar, optimisticHypergrad_def, lowerSolJacobian_def]
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.gradient, ← hopt_eq, hzero]

/-! ### Boundary counterexample for ambient differentiability without open neighborhood -/

private lemma contDiff_two_min_zero_cube : ContDiff ℝ 2 (fun t : ℝ ↦ (min t 0) ^ 3) := by
  let φ : ℝ → ℝ := fun t ↦ (min t 0) ^ 3
  let φ' : ℝ → ℝ := fun t ↦ 3 * (min t 0) ^ 2
  let φ'' : ℝ → ℝ := fun t ↦ 6 * min t 0
  have hmin_abs : ∀ s : ℝ, |min s 0| ≤ |s| := fun s ↦ by
    rcases le_total s 0 with hs | hs <;> simp [hs]
  have hd1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : φ =ᶠ[𝓝 t] fun s ↦ s ^ 3 := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with s hs; simp [φ, min_eq_left hs.le]
      have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      rw [show φ' t = 3 * t ^ 2 by simp [φ', min_eq_left ht.le]]
      exact h0.congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero, show φ' 0 = 0 by simp [φ']]
      refine squeeze_zero_norm (a := fun s : ℝ ↦ |s| ^ 2) (fun s ↦ ?_) ?_
      · simp only [φ, min_self, zero_pow (by decide : 3 ≠ 0), zero_add, sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
        by_cases hs0 : s = 0
        · subst hs0; simp
        · calc |s|⁻¹ * |min s 0| ^ 3 ≤ |s|⁻¹ * |s| ^ 3 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hmin_abs s) 3)
                  (inv_nonneg.mpr (abs_nonneg s))
            _ = |s| ^ 2 := by have := abs_pos.mpr hs0; field_simp
      · have hc : Continuous (fun s : ℝ ↦ |s| ^ 2) := continuous_abs.pow 2
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · have hev : φ =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; simp [φ, min_eq_right hs.le]
      rw [show φ' t = 0 by simp [φ', min_eq_right ht.le]]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hd2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : φ' =ᶠ[𝓝 t] fun s ↦ 3 * s ^ 2 := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with s hs; simp [φ', min_eq_left hs.le]
      have h0 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1; ring
      rw [show φ'' t = 6 * t by simp [φ'', min_eq_left ht.le]]
      exact h0.congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero, show φ'' 0 = 0 by simp [φ'']]
      refine squeeze_zero_norm (a := fun s : ℝ ↦ 3 * |s|) (fun s ↦ ?_) ?_
      · simp only [φ', min_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, sub_zero,
          smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, Nat.abs_ofNat]
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hp2 := pow_le_pow_left₀ (abs_nonneg _) (hmin_abs s) 2
          calc |s|⁻¹ * (3 * |min s 0| ^ 2) ≤ |s|⁻¹ * (3 * |s| ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2 (by norm_num))
                  (inv_nonneg.mpr (abs_nonneg s))
            _ = 3 * |s| := by have := abs_pos.mpr hs0; field_simp
      · have hc : Continuous (fun s : ℝ ↦ 3 * |s|) := continuous_const.mul continuous_abs
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · have hev : φ' =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; simp [φ', min_eq_right hs.le]
      rw [show φ'' t = 0 by simp [φ'', min_eq_right ht.le]]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hc2 : ContDiff ℝ 0 φ'' :=
    contDiff_zero.mpr (continuous_const.mul (continuous_id.min continuous_const))
  have hc1 : ContDiff ℝ ((0 : ℕ∞ω) + 1) φ' := by
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun t ↦ (hd2 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have hfd : fderiv ℝ φ' = fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ'' t) := by
      ext t : 1; exact (hd2 t).hasFDerivAt.fderiv
    rw [hfd]; exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.comp hc2
  have hc_top : ContDiff ℝ ((1 : ℕ∞ω) + 1) φ := by
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun t ↦ (hd1 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have hfd : fderiv ℝ φ = fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' t) := by
      ext t : 1; exact (hd1 t).hasFDerivAt.fderiv
    rw [hfd]; exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.comp (by simpa using hc1)
  exact hc_top

/-- Boundary counterexample on `X = [0, 1] ⊂ ℝ^1` showing that under standing `Assumption1`,
`Assumption2 X F f 1`, uniform level-boundedness of `f` on `X`, and nonemptiness of
`lowerSolSet f x` and `simpleBilevelSolSet Set.univ F f x` for **all** `x ∈ ℝ^1` (without strong
convexity on an open neighborhood of `X`), `optimisticVal Set.univ F f` genuinely blows up to `+∞`
as `x → 0⁻` and fails to be continuous or ambiently differentiable at the boundary point `0 ∈ X`,
preventing ambient `gradient` convergence even though `UniqueDiffOn ℝ X` holds (so `prop1_within`
applies on `X`). -/
theorem prop1_ambient_gradient_counterexample_at_boundary :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (F f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsCompact X ∧ Convex ℝ X ∧ UniqueDiffOn ℝ X ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ X ∧
      Assumption1 X F f 1 1 0 ∧ Assumption2 X F f 1 ∧
      IsUniformlyLevelBounded X f ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), (lowerSolSet f x).Nonempty) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), (simpleBilevelSolSet Set.univ F f x).Nonempty) ∧
      let ySeq := bdaIter Set.univ F f (1 / 2) (1 / 2) (1 / 2)
        (fun k ↦ 1 / ((k : ℝ) + 1)) (fun _ ↦ 1) 0
      (∀ k : ℕ, gradient (approxVal F ySeq k) 0 = EuclideanSpace.single 0 1) ∧
      Tendsto (fun t : ℝ ↦ optimisticVal Set.univ F f (EuclideanSpace.single 0 t))
        (𝓝[<] 0) atTop ∧
      ¬ ContinuousAt (optimisticVal Set.univ F f) 0 ∧
      ¬ DifferentiableAt ℝ (optimisticVal Set.univ F f) 0 ∧
      gradient (optimisticVal Set.univ F f) 0 = 0 ∧
      ¬ Tendsto (fun k ↦ sSup ((fun x ↦
        ‖gradient (approxVal F ySeq k) x - gradient (optimisticVal Set.univ F f) x‖) '' X))
        atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hsingle0 : ∀ t : ℝ, (EuclideanSpace.single (0 : Fin 1) t) 0 = t := fun _ ↦ by simp
  let eLin : E ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun t ↦ EuclideanSpace.single 0 t
      left_inv := fun v ↦ by ext i; rw [Fin.eq_zero i]; simp
      right_inv := hsingle0 }
  let e : E ≃L[ℝ] ℝ := eLin.toContinuousLinearEquiv
  have he_apply : ∀ v : E, e v = v 0 := fun _ ↦ rfl
  let X : Set E := e.symm '' Set.Icc (0 : ℝ) 1
  have hX_mem : ∀ x : E, x ∈ X ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := by
    intro x; constructor
    · rintro ⟨t, ht, rfl⟩
      have : (e.symm t) 0 = t := e.apply_symm_apply t
      rwa [← this] at ht
    · exact fun hx ↦ ⟨x 0, hx, e.symm_apply_apply x⟩
  let F : E → E → ℝ := fun x y ↦ 1 / 2 * (x 0 + 1) ^ 2 + ‖y‖ ^ 2 / 2
  let f : E → E → ℝ := fun x y ↦
    ‖y‖ ^ 2 / 2 + (min (x 0) 0) ^ 3 * (y 0) ^ 4 + 1 / 4 * (min (x 0) 0) ^ 6 * (y 0) ^ 6
  have hnorm_sq_1 : ∀ v : E, ‖v‖ ^ 2 = (v 0) ^ 2 := fun v ↦ by rw [PiLp.norm_sq_eq_of_L2]; simp
  have hsc_half : StrongConvexOn Set.univ 1 (fun y : E ↦ ‖y‖ ^ 2 / 2) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun y : E ↦ ‖y‖ ^ 2 / 2 - 1 / 2 * ‖y‖ ^ 2) = fun _ ↦ 0 := by ext y; ring
    rw [heq]; exact convexOn_const 0 convex_univ
  have hX_comp : IsCompact X := isCompact_Icc.image e.symm.continuous
  have hX_conv : Convex ℝ X := (convex_Icc 0 1).linear_image e.symm.toLinearMap
  have hX_udiff : UniqueDiffOn ℝ X :=
    e.symm.uniqueDiffOn_image_iff.mpr (uniqueDiffOn_Icc zero_lt_one)
  have h0_mem : (0 : E) ∈ X := (hX_mem 0).mpr ⟨le_rfl, zero_le_one⟩
  have hproj_fst : ContDiff ℝ 2 (fun p : E × E ↦ p.1 0) :=
    (e.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E E)).contDiff
  have hproj_snd : ContDiff ℝ 2 (fun p : E × E ↦ p.2 0) :=
    (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E E)).contDiff
  have hF_c2 : ContDiff ℝ 2 (Function.uncurry F) := by
    have heq : Function.uncurry F =
        fun p : E × E ↦ 1 / 2 * (p.1 0 + 1) ^ 2 + (p.2 0) ^ 2 / 2 := by
      ext ⟨x, y⟩; simp [F, hnorm_sq_1]
    rw [heq]
    exact (contDiff_const.mul ((hproj_fst.add contDiff_const).pow 2)).add
      ((hproj_snd.pow 2).div_const 2)
  have hf_c2 : ContDiff ℝ 2 (Function.uncurry f) := by
    have heq : Function.uncurry f =
        fun p : E × E ↦ (p.2 0) ^ 2 / 2 + ((min (p.1 0) 0) ^ 3) * (p.2 0) ^ 4 +
          (1 / 4 : ℝ) * (((min (p.1 0) 0) ^ 3) ^ 2) * (p.2 0) ^ 6 := by
      ext ⟨x, y⟩; simp only [Function.uncurry, f, hnorm_sq_1]; ring
    rw [heq]
    have hmc : ContDiff ℝ 2 (fun p : E × E ↦ (min (p.1 0) 0) ^ 3) :=
      contDiff_two_min_zero_cube.comp hproj_fst
    exact (((hproj_snd.pow 2).div_const 2).add (hmc.mul (hproj_snd.pow 4))).add
      ((contDiff_const.mul (hmc.pow 2)).mul (hproj_snd.pow 6))
  have hf_eq_nonneg : ∀ x : E, 0 ≤ x 0 → f x = fun y : E ↦ ‖y‖ ^ 2 / 2 := fun x hx0 ↦ by
    ext y; simp [f, min_eq_right hx0]
  have hf_eq_on_X : ∀ x ∈ X, f x = fun y : E ↦ ‖y‖ ^ 2 / 2 := fun x hx ↦
    hf_eq_nonneg x ((hX_mem x).mp hx).1
  have hsc_X : ∀ x ∈ X, StrongConvexOn Set.univ 1 (f x) := fun x hx ↦ by
    rw [hf_eq_on_X x hx]; exact hsc_half
  have hA2 : Assumption2 X F f 1 := assumption2_iff.mpr ⟨zero_lt_one, hF_c2, hf_c2, hsc_X⟩
  have hF_smooth : ∀ x : E, TauCeti.HasLipschitzGrad 1 (F x) id := by
    intro x; rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun y ↦ ?_, fun u v ↦ by simp⟩
    have hc := (hasFDerivAt_const (1 / 2 * (x 0 + 1) ^ 2) y).add
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt y)
    exact (hc.congr_fderiv (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hF_grad : ∀ x y : E, gradient (F x) y = y := fun x y ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      (((hF_smooth x).hasFDerivAt y).congr_fderiv (by ext v; simp))).gradient
  have hf_smooth_X : ∀ x ∈ X, TauCeti.HasLipschitzGrad 1 (f x) id := fun x hx ↦ by
    rw [hf_eq_on_X x hx]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_grad_X : ∀ x ∈ X, ∀ y : E, gradient (f x) y = y := fun x hx y ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      (((hf_smooth_X x hx).hasFDerivAt y).congr_fderiv (by ext v; simp))).gradient
  have hA1 : Assumption1 X F f 1 1 0 := by
    rw [assumption1_iff]
    refine ⟨hF_c2.continuous.continuousOn,
      (contDiff_one_partialGrad_right hF_c2).continuous.continuousOn,
      hf_c2.continuous.continuousOn,
      (contDiff_one_partialGrad_right hf_c2).continuous.continuousOn,
      fun x _ ↦ by rw [funext (hF_grad x)]; exact hF_smooth x,
      fun x _ ↦ (convexOn_const _ convex_univ).add
        (hsc_half.convexOn fun r ↦ by dsimp; positivity),
      fun x _ y ↦ by dsimp [F]; positivity,
      fun x hx ↦ by rw [funext (hf_grad_X x hx)]; exact hf_smooth_X x hx,
      fun x hx ↦ (hsc_X x hx).convexOn fun r ↦ by dsimp; positivity⟩
  have hlb : IsUniformlyLevelBounded X f := by
    rw [isUniformlyLevelBounded_iff]; intro α; rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (max (2 * α) 0), ?_⟩
    rintro y ⟨x, hx, hxy⟩
    rw [hf_eq_on_X x hx] at hxy; rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((by linarith : ‖y‖ ^ 2 ≤ 2 * α).trans (le_max_left _ _))
  let L₀ : E →L[ℝ] ℝ := e.toContinuousLinearMap
  have hfg0 : ∀ x : E, gradient (f x) 0 = 0 := by
    intro x
    have hd_norm : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / 2) (0 : E →L[ℝ] ℝ) 0 := by
      simpa using (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt 0
    have hd_pow4 : HasFDerivAt (fun y : E ↦ (y 0) ^ 4) (0 : E →L[ℝ] ℝ) 0 := by
      simpa [L₀, he_apply] using (L₀.hasFDerivAt (x := (0 : E))).pow 4
    have hd_pow6 : HasFDerivAt (fun y : E ↦ (y 0) ^ 6) (0 : E →L[ℝ] ℝ) 0 := by
      simpa [L₀, he_apply] using (L₀.hasFDerivAt (x := (0 : E))).pow 6
    have hd_t2 : HasFDerivAt (fun y : E ↦ (min (x 0) 0) ^ 3 * (y 0) ^ 4) (0 : E →L[ℝ] ℝ) 0 := by
      simpa using hd_pow4.const_mul ((min (x 0) 0) ^ 3)
    have hd_t3 :
        HasFDerivAt (fun y : E ↦ 1 / 4 * (min (x 0) 0) ^ 6 * (y 0) ^ 6) (0 : E →L[ℝ] ℝ) 0 := by
      simpa using hd_pow6.const_mul (1 / 4 * (min (x 0) 0) ^ 6)
    have hdf : HasFDerivAt (f x) 0 0 :=
      (((hd_norm.add hd_t2).add hd_t3).congr_fderiv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hdf)).gradient
  have hf_neg_formula : ∀ (x : E), x 0 < 0 → ∀ (y : E),
      let c := -(x 0) ^ 3
      f x y = (y 0) ^ 2 * (1 / 2 - c * (y 0) ^ 2 + 1 / 4 * (c * (y 0) ^ 2) ^ 2) := by
    intro x hxneg y c
    change ‖y‖ ^ 2 / 2 + (min (x 0) 0) ^ 3 * (y 0) ^ 4 +
      1 / 4 * (min (x 0) 0) ^ 6 * (y 0) ^ 6 = _
    rw [hnorm_sq_1 y, min_eq_left hxneg.le]; dsimp [c]; ring
  have hf_cont : ∀ x : E, Continuous (f x) := fun x ↦
    ((continuous_norm.pow 2).div_const 2 |>.add
      (continuous_const.mul (L₀.continuous.pow 4))).add
      (continuous_const.mul (L₀.continuous.pow 6))
  have hF_cont : ∀ x : E, Continuous (F x) := fun x ↦
    continuous_const.add ((continuous_norm.pow 2).div_const 2)
  have hsol_all_ne : ∀ x : E, (lowerSolSet f x).Nonempty := by
    intro x
    rcases le_or_gt 0 (x 0) with hx0 | hxneg
    · refine ⟨0, mem_lowerSolSet_iff.mpr fun y ↦ ?_⟩
      rw [hf_eq_nonneg x hx0]
      simpa using div_nonneg (sq_nonneg ‖y‖) zero_le_two
    · let c : ℝ := -(x 0) ^ 3
      have hc_pos : 0 < c := by
        have : (x 0) ^ 3 < 0 := Odd.pow_neg (by decide) hxneg
        dsimp [c]; linarith
      let R : ℝ := Real.sqrt (4 / c)
      have hR0 : 0 ≤ R := Real.sqrt_nonneg _
      obtain ⟨yStar, _, hyStar⟩ :=
        (isCompact_closedBall (0 : E) R).exists_isMinOn
          ⟨0, Metric.mem_closedBall_self hR0⟩ (hf_cont x).continuousOn
      have h0_le : f x yStar ≤ 0 := by
        have h := isMinOn_iff.mp hyStar 0 (Metric.mem_closedBall_self hR0)
        simpa [f] using h
      refine ⟨yStar, mem_lowerSolSet_iff.mpr fun y ↦ ?_⟩
      by_cases hyR : ‖y‖ ≤ R
      · exact isMinOn_iff.mp hyStar y (by simpa [Metric.mem_closedBall] using hyR)
      · push Not at hyR
        have hy_sq : 4 / c ≤ (y 0) ^ 2 := by
          have h1 : R ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hR0 hyR.le 2
          rwa [Real.sq_sqrt (by positivity), hnorm_sq_1] at h1
        have hcy : 4 ≤ c * (y 0) ^ 2 := (div_le_iff₀' hc_pos).mp hy_sq
        have hfy_nn : 0 ≤ f x y := by
          rw [hf_neg_formula x hxneg y]
          have hfac : 1 / 2 - c * (y 0) ^ 2 + 1 / 4 * (c * (y 0) ^ 2) ^ 2 =
              1 / 4 * (c * (y 0) ^ 2) * (c * (y 0) ^ 2 - 4) + 1 / 2 := by ring
          rw [hfac]
          exact mul_nonneg (sq_nonneg _) (by nlinarith)
        exact h0_le.trans hfy_nn
  have hShat_all_ne : ∀ x : E, (simpleBilevelSolSet Set.univ F f x).Nonempty := by
    intro x
    rcases le_or_gt 0 (x 0) with hx0 | hxneg
    · rw [simpleBilevelSolSet_univ_eq_singleton_lowerSolPt F zero_lt_one
        (by rw [hf_eq_nonneg x hx0]; exact hsc_half)
        (by rw [hf_eq_nonneg x hx0]; exact (TauCeti.hasLipschitzGrad_half_norm_sq).continuous)]
      exact singleton_nonempty _
    · let c : ℝ := -(x 0) ^ 3
      have hc_pos : 0 < c := by
        have : (x 0) ^ 3 < 0 := Odd.pow_neg (by decide) hxneg
        dsimp [c]; linarith
      let R : ℝ := Real.sqrt (4 / c)
      have hsub_ball : lowerSolSet f x ⊆ Metric.closedBall (0 : E) R := by
        intro y hy
        let yTest : E := EuclideanSpace.single 0 (Real.sqrt (2 / c))
        have hyTest_sq : (yTest 0) ^ 2 = 2 / c := by
          rw [hsingle0, Real.sq_sqrt (by positivity)]
        have hfyTest : f x yTest = -(1 / c) := by
          rw [hf_neg_formula x hxneg yTest, hyTest_sq]
          have hne : c ≠ 0 := hc_pos.ne'
          field_simp; ring
        have hfy_neg : f x y < 0 :=
          (mem_lowerSolSet_iff.mp hy yTest).trans_lt
            (by rw [hfyTest]; exact neg_lt_zero.mpr (by positivity))
        by_contra hnotB
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotB
        have hy_sq : 4 / c ≤ (y 0) ^ 2 := by
          have h1 : R ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnotB.le 2
          rwa [Real.sq_sqrt (by positivity), hnorm_sq_1] at h1
        have hcy : 4 ≤ c * (y 0) ^ 2 := (div_le_iff₀' hc_pos).mp hy_sq
        have hfy_nn : 0 ≤ f x y := by
          rw [hf_neg_formula x hxneg y]
          have hfac : 1 / 2 - c * (y 0) ^ 2 + 1 / 4 * (c * (y 0) ^ 2) ^ 2 =
              1 / 4 * (c * (y 0) ^ 2) * (c * (y 0) ^ 2 - 4) + 1 / 2 := by ring
          rw [hfac]
          exact mul_nonneg (sq_nonneg _) (by nlinarith)
        linarith
      have hcomp_S : IsCompact (lowerSolSet f x) :=
        (isCompact_closedBall (0 : E) R).of_isClosed_subset
          (isClosed_lowerSolSet (hf_cont x)) hsub_ball
      obtain ⟨yOpt, hyOptS, hyOptMin⟩ :=
        hcomp_S.exists_isMinOn (hsol_all_ne x) (hF_cont x).continuousOn
      exact ⟨yOpt, mem_simpleBilevelSolSet_iff.mpr
        ⟨Set.mem_univ _, hyOptS, fun y' _ hy'S ↦ isMinOn_iff.mp hyOptMin y' hy'S⟩⟩
  have hopt_neg_lb :
      ∀ x : E, x 0 < 0 → 1 / (4 * (-(x 0) ^ 3)) ≤ optimisticVal Set.univ F f x := by
    intro x hxneg
    let c : ℝ := -(x 0) ^ 3
    have hc_pos : 0 < c := by
      have : (x 0) ^ 3 < 0 := Odd.pow_neg (by decide) hxneg
      dsimp [c]; linarith
    obtain ⟨y0, hy0⟩ := hsol_all_ne x
    refine le_optimisticVal ⟨y0, Set.mem_univ _, hy0⟩ fun y _ hyS ↦ ?_
    let yTest : E := EuclideanSpace.single 0 (Real.sqrt (2 / c))
    have hyTest_sq : (yTest 0) ^ 2 = 2 / c := by
      rw [hsingle0, Real.sq_sqrt (by positivity)]
    have hfyTest : f x yTest = -(1 / c) := by
      rw [hf_neg_formula x hxneg yTest, hyTest_sq]
      have hne : c ≠ 0 := hc_pos.ne'
      field_simp; ring
    have hfy_neg : f x y < 0 :=
      (mem_lowerSolSet_iff.mp hyS yTest).trans_lt
        (by rw [hfyTest]; exact neg_lt_zero.mpr (by positivity))
    have hcy_gt : 1 / 2 < c * (y 0) ^ 2 := by
      by_contra hle; push Not at hle
      have hfy_nn : 0 ≤ f x y := by
        rw [hf_neg_formula x hxneg y]
        exact mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (c * (y 0) ^ 2)])
      linarith
    have hy_sq_gt : 1 / (2 * c) < ‖y‖ ^ 2 := by
      rw [hnorm_sq_1, div_lt_iff₀ (by positivity)]
      linarith
    have hF_lb : 1 / (4 * c) ≤ ‖y‖ ^ 2 / 2 := by
      have : 1 / (4 * c) = (1 / (2 * c)) / 2 := by field_simp; ring
      linarith
    dsimp only [F]
    linarith [sq_nonneg (x 0 + 1)]
  have hopt_blowup : Tendsto (fun t : ℝ ↦ optimisticVal Set.univ F f (EuclideanSpace.single 0 t))
      (𝓝[<] 0) atTop := by
    rw [tendsto_atTop]
    intro M
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
    let δ : ℝ := min 1 (1 / (4 * B))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    have hmem : Set.Ioo (-δ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ_pos)
    filter_upwards [hmem] with t ⟨ht_lo, ht_hi⟩
    have hpt : (EuclideanSpace.single (0 : Fin 1) t) 0 < 0 := by simpa using ht_hi
    have hlb_t := hopt_neg_lb (EuclideanSpace.single 0 t) hpt
    rw [hsingle0 t] at hlb_t
    have hnt_pos : 0 < -t := neg_pos.mpr ht_hi
    have hnt_le1 : -t ≤ 1 := by linarith [min_le_left (1 : ℝ) (1 / (4 * B))]
    have hnt_leB : -t ≤ 1 / (4 * B) := by linarith [min_le_right (1 : ℝ) (1 / (4 * B))]
    have hcube_le : -(t ^ 3) ≤ -t := by
      have hsq : (-t) ^ 2 ≤ 1 := by nlinarith
      have h1 : (-t) ^ 3 ≤ -t := by nlinarith
      linarith [show -(t ^ 3) = (-t) ^ 3 by ring]
    have hcube_pos : 0 < -(t ^ 3) := by
      have : t ^ 3 < 0 := Odd.pow_neg (by decide) ht_hi
      linarith
    have h4B : 4 * (-(t ^ 3)) * B ≤ 1 := by
      have h1 : 4 * (-t) * B ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hnt_leB (by positivity : 0 ≤ 4 * B)
        have hcancel : (4 * B) * (1 / (4 * B)) = 1 := by field_simp [hB_pos.ne']
        linarith
      nlinarith
    have hB_le : B ≤ 1 / (4 * (-(t ^ 3))) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact (le_max_left M 1).trans (hB_le.trans hlb_t)
  let ySeq := bdaIter Set.univ F f (1 / 2) (1 / 2) (1 / 2)
    (fun k ↦ 1 / ((k : ℝ) + 1)) (fun _ ↦ 1) 0
  have hySeq_zero : ∀ k : ℕ, ∀ x : E, ySeq k x = 0 := by
    intro k; induction k with
    | zero => exact fun x ↦ bdaIter_zero Set.univ F f _ _ _ _ _ 0 x
    | succ k ih =>
      intro x
      change bdaIter Set.univ F f (1 / 2) (1 / 2) (1 / 2)
        (fun k ↦ 1 / ((k : ℝ) + 1)) (fun _ ↦ 1) 0 (k + 1) x = 0
      rw [bdaIter_univ_succ]
      have hk0 : bdaIter Set.univ F f (1 / 2) (1 / 2) (1 / 2)
        (fun k ↦ 1 / ((k : ℝ) + 1)) (fun _ ↦ 1) 0 k x = 0 := ih x
      rw [hk0, hF_grad x 0, hfg0 x]; simp
  let u₁ : E := EuclideanSpace.single 0 1
  have hquad_grad : ∀ x : E,
      HasGradientAt (fun z : E ↦ 1 / 2 * (z 0 + 1) ^ 2) ((x 0 + 1) • u₁) x := by
    intro x
    have h1d : HasDerivAt (fun t : ℝ ↦ 1 / 2 * (t + 1) ^ 2) (x 0 + 1) (x 0) := by
      convert (((hasDerivAt_id (x 0)).add_const (1 : ℝ)).pow 2).const_mul (1 / 2 : ℝ) using 1
      · ext t; simp
      · simp
    have hc := h1d.hasFDerivAt.comp x (L₀.hasFDerivAt (x := x))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, L₀]
    have hev : (e : E →L[ℝ] ℝ) v = v 0 := rfl
    have hi : ⟪u₁, v⟫_ℝ = v 0 := by
      simpa [u₁] using EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 1) 1 v
    rw [hev, real_inner_smul_left, hi]; ring
  have happ_eq : ∀ k : ℕ, approxVal F ySeq k = fun x : E ↦ 1 / 2 * (x 0 + 1) ^ 2 := by
    intro k; ext x; rw [approxVal_apply, hySeq_zero k x]; simp [F]
  have happ_grad_all : ∀ k : ℕ, ∀ x : E, gradient (approxVal F ySeq k) x = (x 0 + 1) • u₁ :=
    fun k x ↦ by rw [happ_eq k]; exact (hquad_grad x).gradient
  have happ_grad0 : ∀ k : ℕ, gradient (approxVal F ySeq k) 0 = u₁ := fun k ↦ by
    simpa using happ_grad_all k 0
  have hnot_cont0 : ¬ ContinuousAt (optimisticVal Set.univ F f) 0 := by
    intro hcont
    have hlim_zero : Tendsto (fun t : ℝ ↦ optimisticVal Set.univ F f (EuclideanSpace.single 0 t))
        (𝓝[<] 0) (𝓝 (optimisticVal Set.univ F f 0)) := by
      have he0 : Tendsto (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) (𝓝[<] 0) (𝓝 0) := by
        have h := (e.symm.continuous.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
        rwa [map_zero] at h
      exact hcont.tendsto.comp he0
    have hev_lt := hlim_zero.eventually (gt_mem_nhds (lt_add_one (optimisticVal Set.univ F f 0)))
    have hev_gt := hopt_blowup.eventually (eventually_ge_atTop (optimisticVal Set.univ F f 0 + 2))
    have : (𝓝[<] (0 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    obtain ⟨t, ht1, ht2⟩ := (hev_lt.and hev_gt).exists
    linarith
  have hnot_diff0 : ¬ DifferentiableAt ℝ (optimisticVal Set.univ F f) 0 :=
    fun hd ↦ hnot_cont0 hd.continuousAt
  have hopt_grad0 : gradient (optimisticVal Set.univ F f) 0 = 0 := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, fderiv_zero_of_not_differentiableAt hnot_diff0, map_zero]
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by rw [hnorm_sq_1, hsingle0]; norm_num
    nlinarith [norm_nonneg u₁]
  have hnot_tendsto : ¬ Tendsto (fun k ↦ sSup ((fun x ↦
      ‖gradient (approxVal F ySeq k) x - gradient (optimisticVal Set.univ F f) x‖) '' X))
      atTop (𝓝 0) := by
    have hdiff_le1 : ∀ k : ℕ, ∀ x ∈ X,
        ‖gradient (approxVal F ySeq k) x - gradient (optimisticVal Set.univ F f) x‖ ≤ 1 := by
      intro k x hx
      by_cases hx0 : x = 0
      · subst hx0; rw [happ_grad0 k, hopt_grad0, sub_zero, hu₁_norm]
      · have hx_pos : 0 < x 0 := lt_of_le_of_ne ((hX_mem x).mp hx).1 fun h0 ↦
          hx0 (by ext i; rw [Fin.eq_zero i]; simpa using h0.symm)
        have hev_opt : optimisticVal Set.univ F f =ᶠ[𝓝 x] fun z : E ↦ 1 / 2 * (z 0 + 1) ^ 2 := by
          filter_upwards [(isOpen_Ioi.preimage L₀.continuous).mem_nhds hx_pos] with z hz
          have hfz : f z = fun y : E ↦ ‖y‖ ^ 2 / 2 := hf_eq_nonneg z (le_of_lt hz)
          have hsc_z : StrongConvexOn Set.univ 1 (f z) := hfz ▸ hsc_half
          have hsm_z : TauCeti.HasLipschitzGrad 1 (f z) id :=
            hfz ▸ TauCeti.hasLipschitzGrad_half_norm_sq
          have hyz : lowerSolPt f z = 0 :=
            ((eq_lowerSolPt_iff_gradient_eq_zero zero_lt_one hsc_z
              (fun y ↦ (hsm_z.hasFDerivAt y).differentiableAt)).mpr (hfg0 z)).symm
          rw [optimisticVal_univ_eq_apply_lowerSolPt F zero_lt_one hsc_z hsm_z.continuous, hyz]
          simp [F]
        have hopt_grad_x : gradient (optimisticVal Set.univ F f) x = (x 0 + 1) • u₁ :=
          ((hquad_grad x).congr_of_eventuallyEq hev_opt).gradient
        rw [happ_grad_all k x, hopt_grad_x, sub_self, norm_zero]
        exact zero_le_one
    have hX_ne : X.Nonempty := ⟨0, h0_mem⟩
    have hsup_eq1 : ∀ k : ℕ, sSup ((fun x ↦
        ‖gradient (approxVal F ySeq k) x - gradient (optimisticVal Set.univ F f) x‖) '' X) = 1 := by
      intro k; apply le_antisymm
      · apply csSup_le (hX_ne.image _)
        rintro _ ⟨x, hx, rfl⟩; exact hdiff_le1 k x hx
      · have hbdd : BddAbove ((fun x ↦
            ‖gradient (approxVal F ySeq k) x -
              gradient (optimisticVal Set.univ F f) x‖) '' X) :=
          ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hdiff_le1 k x hx⟩
        have h0_val : ‖gradient (approxVal F ySeq k) 0 -
            gradient (optimisticVal Set.univ F f) 0‖ = 1 := by
          rw [happ_grad0 k, hopt_grad0, sub_zero, hu₁_norm]
        rw [← h0_val]; exact le_csSup hbdd ⟨0, h0_mem, rfl⟩
    intro hlim
    have hlim' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by simpa only [hsup_eq1] using hlim
    have h1_eq_0 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim'
    norm_num at h1_eq_0
  exact ⟨X, F, f, hX_comp, hX_conv, hX_udiff, h0_mem, hA1, hA2, hlb, hsol_all_ne, hShat_all_ne,
    happ_grad0, hopt_blowup, hnot_cont0, hnot_diff0, hopt_grad0, hnot_tendsto⟩

end Papers.arxiv_2102_07976
