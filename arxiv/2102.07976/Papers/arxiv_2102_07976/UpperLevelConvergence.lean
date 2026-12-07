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

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2102_07976.Operators

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Sequences

/-!
# Bi-level Descent Aggregation: Upper-Level Convergence Properties

Convergence analysis of the inner Bi-level Descent Aggregation (BDA) iteration (`bdaIter`) with
fixed upper-level variable `x`: the composite descent inequality (`simple_bilevel_lem`), the
monotone-summable sequence lemma (`nonneg_seq_tendsto_and_summable`), nonexpansiveness of the
lower-level step toward lower-level minimizers (`norm_bdaZLower_sub_le`), boundedness of the BDA
and auxiliary gradient-step sequences (`isBounded_bda_sequences`), and distance and objective
convergence to the simple bi-level optimal solution set and value (`simple_bilevel_convergence`).

## Main declarations

- `Papers.arxiv_2102_07976.simple_bilevel_lem`
- `Papers.arxiv_2102_07976.nonneg_seq_tsum_le`,
  `Papers.arxiv_2102_07976.nonneg_seq_tendsto_and_summable`
- `Papers.arxiv_2102_07976.norm_bdaZLower_sub_le`,
  `Papers.arxiv_2102_07976.isBounded_bda_sequences`
- `Papers.arxiv_2102_07976.simple_bilevel_convergence_dist`,
  `Papers.arxiv_2102_07976.simple_bilevel_convergence_obj`,
  `Papers.arxiv_2102_07976.simple_bilevel_convergence`

## Source correspondence

- `bda_final.tex` (`arXiv:2102.07976v3`), Section 5.1:
  - Lemma 1 (``, Eq. ``, lines 464–548):
    `simple_bilevel_lem`.
  - Lemma 2 (``, lines 550–564): `nonneg_seq_tendsto_and_summable` and
    `nonneg_seq_tsum_le`.
  - Lemma 3 (``, lines 566–589): `norm_bdaZLower_sub_le` and
    `isBounded_bda_sequences`.
  - Theorem 3 (``, lines 591–745):
    `simple_bilevel_convergence_dist`, `simple_bilevel_convergence_obj`, and
    `simple_bilevel_convergence`.

## Formalization Notes

None. Step-size conditions `s_u ∈ (0, 1 / L_F)` and `s_l ∈ (0, 1 / L_f)` are stated in the
division-free form `0 < s_u`, `s_u * L_F < 1`, `0 < s_l`, `s_l * L_f < 1` so that degenerate zero
Lipschitz constants `L_F = 0` or `L_f = 0` remain well-behaved without division-by-zero junk.
-/

public section

namespace Papers.arxiv_2102_07976

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Composite descent inequality for BDA inner iterations -/

/-- Single forward-gradient descent relation for a convex `L`-smooth function `ψ`: for
`z = yk - (s * γ) • ∇ψ(yk)` with `0 ≤ γ` and `0 < s`, compares `γ ψ(z)` against `γ ψ(y)` via
three-point squared-norm terms. -/
private lemma single_step_descent {m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {L γ s : ℝ}
    (hconv : ConvexOn ℝ Set.univ ψ)
    (hsmooth : TauCeti.HasLipschitzGrad L ψ (gradient ψ))
    (hγ : 0 ≤ γ) (hs : 0 < s)
    (yk y : EuclideanSpace ℝ (Fin m)) :
    let z := yk - (s * γ) • gradient ψ yk
    γ * ψ z - 1 / (2 * s) * ‖y - yk‖ ^ 2 + 1 / (2 * s) * ‖y - z‖ ^ 2 +
      1 / (2 * s) * (1 - γ * s * L) * ‖yk - z‖ ^ 2 ≤ γ * ψ y := by
  intro z
  have hs_ne : s ≠ 0 := hs.ne'
  have hsub_z : z - yk = (-(s * γ)) • gradient ψ yk := by
    simp [z, neg_smul]
  have hopt : γ * ⟪gradient ψ yk, y - z⟫_ℝ + (1 / s) * ⟪z - yk, y - z⟫_ℝ = 0 := by
    rw [hsub_z, real_inner_smul_left]
    field_simp [hs_ne]
    ring
  have hconv_step : ψ yk + ⟪gradient ψ yk, y - yk⟫_ℝ ≤ ψ y :=
    ConvexOn.add_inner_le_of_hasFDerivAt hconv (hsmooth.hasFDerivAt yk) y
  have hlip_step : ψ z ≤ ψ yk + ⟪gradient ψ yk, z - yk⟫_ℝ + L / 2 * ‖z - yk‖ ^ 2 :=
    hsmooth.apply_le_add_inner_add_div_norm_sq yk z
  have h_in_flip : ⟪gradient ψ yk, z - yk⟫_ℝ = -⟪gradient ψ yk, yk - z⟫_ℝ := by
    rw [← neg_sub yk z, inner_neg_right]
  rw [h_in_flip, norm_sub_rev z yk] at hlip_step
  have hsplit_yz : y - z = (y - yk) + (yk - z) := by abel
  have hinner_le : ⟪gradient ψ yk, y - z⟫_ℝ ≤ ψ y - ψ z + L / 2 * ‖yk - z‖ ^ 2 := by
    rw [hsplit_yz, inner_add_right]
    linarith
  have hmul_inner :
      γ * ⟪gradient ψ yk, y - z⟫_ℝ ≤
        γ * ψ y - γ * ψ z + γ * (L / 2 * ‖yk - z‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hinner_le hγ
    linarith
  have hpol : 2 * ⟪z - yk, y - z⟫_ℝ = ‖y - yk‖ ^ 2 - ‖y - z‖ ^ 2 - ‖yk - z‖ ^ 2 := by
    have hsum : (y - z) + (z - yk) = y - yk := by abel
    have hsq := norm_add_sq_real (y - z) (z - yk)
    rw [hsum, real_inner_comm, norm_sub_rev z yk] at hsq
    linarith
  have hpol_div :
      (1 / s) * ⟪z - yk, y - z⟫_ℝ =
        1 / (2 * s) * ‖y - yk‖ ^ 2 - 1 / (2 * s) * ‖y - z‖ ^ 2 -
          1 / (2 * s) * ‖yk - z‖ ^ 2 := by
    have : ⟪z - yk, y - z⟫_ℝ = (‖y - yk‖ ^ 2 - ‖y - z‖ ^ 2 - ‖yk - z‖ ^ 2) / 2 := by linarith
    rw [this]
    field_simp [hs_ne]
  have hcoef :
      γ * (L / 2 * ‖yk - z‖ ^ 2) - 1 / (2 * s) * ‖yk - z‖ ^ 2 =
        -(1 / (2 * s) * (1 - γ * s * L) * ‖yk - z‖ ^ 2) := by
    field_simp [hs_ne]
    ring
  linarith

/-- Composite descent inequality for the inner BDA iteration at fixed `x`: relates the aggregated
lower- and upper-level objective values at the forward steps `z_{k+1}^l(x)` and `z_{k+1}^u(x)`
to those at any feasible point `y ∈ Y`, retaining three-point squared-norm dissipation terms. -/
theorem simple_bilevel_lem {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f : ℝ} {α β : ℕ → ℝ}
    (y₀ : EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)))
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    {k : ℕ} (hα : α k ∈ Set.Ioc 0 1) (hβ : β k ∈ Set.Ioc 0 1)
    (hs_u : 0 < s_u) (hs_l : 0 < s_l) (hμ : μ ∈ Set.Ioo 0 1)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Y) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    let zU := bdaZUpper F s_u α ySeq
    let zL := bdaZLower f s_l β ySeq
    (1 - μ) * β k * f x (zL (k + 1) x) +
      (μ * s_u * α k / s_l) * F x (zU (k + 1) x) +
      (μ / (2 * s_l)) * (1 - α k * s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
      (1 / (2 * s_l)) * ‖y - ySeq (k + 1) x‖ ^ 2 +
      (1 / (2 * s_l)) *
        ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2 +
      ((1 - μ) / (2 * s_l)) * (1 - β k * s_l * L_f) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 -
      (1 / (2 * s_l)) * ‖y - ySeq k x‖ ^ 2 ≤
    (1 - μ) * β k * f x y + (μ * s_u * α k / s_l) * F x y := by
  intro ySeq zU zL
  have hμ0 : 0 ≤ μ := hμ.1.le
  have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2.le
  have hs_u_ne : s_u ≠ 0 := hs_u.ne'
  have hs_l_ne : s_l ≠ 0 := hs_l.ne'
  have hf_step := single_step_descent hfconv hfsmooth hβ.1.le hs_l (ySeq k x) y
  have hF_step := single_step_descent hFconv hFsmooth hα.1.le hs_u (ySeq k x) y
  have hzL_eq : ySeq k x - (s_l * β k) • gradient (f x) (ySeq k x) = zL (k + 1) x := by
    simp [zL]
  have hzU_eq : ySeq k x - (s_u * α k) • gradient (F x) (ySeq k x) = zU (k + 1) x := by
    simp [zU]
  dsimp only at hf_step hF_step
  rw [hzL_eq] at hf_step
  rw [hzU_eq] at hF_step
  have hf_mul := mul_le_mul_of_nonneg_left hf_step h1μ
  have hF_mul := mul_le_mul_of_nonneg_left hF_step
    (div_nonneg (mul_nonneg hμ0 hs_u.le) hs_l.le)
  set comb := (1 - μ) • zL (k + 1) x + μ • zU (k + 1) x
  have hcomb_sub : y - comb = (1 - μ) • (y - zL (k + 1) x) + μ • (y - zU (k + 1) x) := by
    ext i
    simp only [comb, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hconv_norm :
      ‖y - comb‖ ^ 2 ≤
        (1 - μ) * ‖y - zL (k + 1) x‖ ^ 2 + μ * ‖y - zU (k + 1) x‖ ^ 2 := by
    rw [hcomb_sub]
    exact norm_convex_comb_sq_le hμ0 hμ.2.le (y - zL (k + 1) x) (y - zU (k + 1) x)
  have hproj :
      ‖y - ySeq (k + 1) x‖ ^ 2 + ‖comb - ySeq (k + 1) x‖ ^ 2 ≤ ‖y - comb‖ ^ 2 := by
    have hsucc : ySeq (k + 1) x = Optimization.metricProj Y comb :=
      bdaIter_succ_eq_metricProj_comb Y F f μ s_u s_l α β y₀ k x
    rw [hsucc]
    exact norm_sub_metricProj_sq_add_le hYcl hYconv hy comb
  have hchain :
      (1 / (2 * s_l)) * (‖y - ySeq (k + 1) x‖ ^ 2 + ‖comb - ySeq (k + 1) x‖ ^ 2) ≤
        (1 / (2 * s_l)) * ((1 - μ) * ‖y - zL (k + 1) x‖ ^ 2 + μ * ‖y - zU (k + 1) x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hproj.trans hconv_norm) (by positivity)
  have hsum_alg :
      (1 - μ) * (β k * f x (zL (k + 1) x) - 1 / (2 * s_l) * ‖y - ySeq k x‖ ^ 2 +
        1 / (2 * s_l) * ‖y - zL (k + 1) x‖ ^ 2 +
        1 / (2 * s_l) * (1 - β k * s_l * L_f) * ‖ySeq k x - zL (k + 1) x‖ ^ 2) +
      (μ * s_u / s_l) * (α k * F x (zU (k + 1) x) - 1 / (2 * s_u) * ‖y - ySeq k x‖ ^ 2 +
        1 / (2 * s_u) * ‖y - zU (k + 1) x‖ ^ 2 +
        1 / (2 * s_u) * (1 - α k * s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2) =
      (1 - μ) * β k * f x (zL (k + 1) x) +
        (μ * s_u * α k / s_l) * F x (zU (k + 1) x) +
        (μ / (2 * s_l)) * (1 - α k * s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
        ((1 - μ) / (2 * s_l)) * (1 - β k * s_l * L_f) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 -
        (1 / (2 * s_l)) * ‖y - ySeq k x‖ ^ 2 +
        (1 / (2 * s_l)) * ((1 - μ) * ‖y - zL (k + 1) x‖ ^ 2 + μ * ‖y - zU (k + 1) x‖ ^ 2) := by
    field_simp [hs_u_ne, hs_l_ne]
    ring
  have hrhs_alg :
      (1 - μ) * (β k * f x y) + (μ * s_u / s_l) * (α k * F x y) =
        (1 - μ) * β k * f x y + (μ * s_u * α k / s_l) * F x y := by
    ring
  linarith

/-! ### Nonnegative monotone-summable sequence lemma and iterate boundedness -/

/-- Tail sum bound for nonnegative sequences satisfying `a (k + 1) + b k - a k ≤ 0` for all
`k ≥ n₀`: the shifted series `∑' k, b (k + n₀)` is summable and bounded above by `a n₀`. -/
theorem nonneg_seq_tsum_le {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) {n₀ : ℕ}
    (hstep : ∀ k ≥ n₀, a (k + 1) + b k - a k ≤ 0) :
    Summable (fun k ↦ b (k + n₀)) ∧ (∑' k, b (k + n₀)) ≤ a n₀ := by
  have hpart : ∀ N : ℕ, (∑ j ∈ Finset.range N, b (j + n₀)) + a (N + n₀) ≤ a n₀ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.succ_add]
      have hk := hstep (N + n₀) (Nat.le_add_left n₀ N)
      linarith
  have hsum_le : ∀ N : ℕ, (∑ j ∈ Finset.range N, b (j + n₀)) ≤ a n₀ := fun N ↦ by
    linarith [hpart N, ha (N + n₀)]
  have hsumm : Summable (fun k ↦ b (k + n₀)) :=
    summable_of_sum_range_le (fun k ↦ hb (k + n₀)) hsum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hsum_le⟩

/-- If `{a_k}` and `{b_k}` are nonnegative real sequences satisfying `a_{k+1} + b_k - a_k ≤ 0`
for all `k ≥ n₀`, then `lim_{k → ∞} a_k` exists in `ℝ` and `∑ b_k < ∞`. -/
theorem nonneg_seq_tendsto_and_summable {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) {n₀ : ℕ}
    (hstep : ∀ k ≥ n₀, a (k + 1) + b k - a k ≤ 0) :
    (∃ L : ℝ, Tendsto a atTop (𝓝 L)) ∧ Summable b := by
  obtain ⟨hsumm_shift, _⟩ := nonneg_seq_tsum_le ha hb hstep
  have hanti : Antitone (fun k ↦ a (k + n₀)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk := hstep (k + n₀) (Nat.le_add_left n₀ k)
    have hbk := hb (k + n₀)
    rw [Nat.succ_add]
    linarith
  have hbdd : BddBelow (Set.range fun k ↦ a (k + n₀)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ha (k + n₀)
  have htend_shift : Tendsto (fun k ↦ a (k + n₀)) atTop (𝓝 (⨅ k, a (k + n₀))) :=
    tendsto_atTop_ciInf hanti hbdd
  exact ⟨⟨⨅ k, a (k + n₀), (tendsto_add_atTop_iff_nat n₀).mp htend_shift⟩,
    (summable_nat_add_iff n₀).mp hsumm_shift⟩

/-- Nonexpansiveness of the lower-level forward gradient step `z_{k+1}^l(x)` toward any
unconstrained lower-level minimizer `yBar ∈ S(x)`. -/
theorem norm_bdaZLower_sub_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {s_l L_f : ℝ} {β : ℕ → ℝ}
    (ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)}
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    {k : ℕ} (hβ : β k ∈ Set.Ioc 0 1)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    {yBar : EuclideanSpace ℝ (Fin m)} (hyBar : yBar ∈ lowerSolSet f x) :
    ‖bdaZLower f s_l β ySeq (k + 1) x - yBar‖ ≤ ‖ySeq k x - yBar‖ := by
  have hgrad0 : gradient (f x) yBar = 0 :=
    (mem_lowerSolSet_iff_gradient_eq_zero hfconv
      (hfsmooth.hasFDerivAt yBar).differentiableAt).mp hyBar
  have hγ0 : 0 ≤ s_l * β k := mul_nonneg hs_l.le hβ.1.le
  have hLf0 : 0 ≤ L_f := hfsmooth.nonneg
  have hγL : (s_l * β k) * L_f ≤ 2 := by
    have h1 : (s_l * β k) * L_f ≤ s_l * L_f := by
      calc (s_l * β k) * L_f = β k * (s_l * L_f) := by ring
        _ ≤ 1 * (s_l * L_f) := mul_le_mul_of_nonneg_right hβ.2 (mul_nonneg hs_l.le hLf0)
        _ = s_l * L_f := one_mul _
    linarith
  have hne := norm_sub_smul_grad_le hfconv hfsmooth hγ0 hγL (ySeq k x) yBar
  simpa [bdaZLower_succ, hgrad0] using hne

/-- When `Y` is compact and convex with `y₀ ∈ Y` and `F(x, ·)` and `f(x, ·)` have Lipschitz
gradients, the BDA sequence `{y_k(x)}` and auxiliary sequences `{z_k^l(x)}` and `{z_k^u(x)}` are
all bounded in `ℝ^m`. -/
theorem isBounded_bda_sequences {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hY : IsCompact Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (μ s_u s_l : ℝ) {L_F L_f : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y)
    {x : EuclideanSpace ℝ (Fin n)}
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hα : ∀ k, α k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    Bornology.IsBounded (Set.range fun k ↦ ySeq k x) ∧
      Bornology.IsBounded (Set.range fun k ↦ bdaZLower f s_l β ySeq k x) ∧
      Bornology.IsBounded (Set.range fun k ↦ bdaZUpper F s_u α ySeq k x) := by
  intro ySeq
  have hy_mem : ∀ k, ySeq k x ∈ Y :=
    fun k ↦ bdaIter_mem hY.isClosed hYconv F f μ s_u s_l α β hy₀ k x
  have hbdd_y : Bornology.IsBounded (Set.range fun k ↦ ySeq k x) :=
    hY.isBounded.subset (by rintro _ ⟨k, rfl⟩; exact hy_mem k)
  obtain ⟨R, hR⟩ := hY.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg y₀).trans (hR y₀ hy₀)
  have hbdd_step : ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
      (L s : ℝ) (γ : ℕ → ℝ),
      TauCeti.HasLipschitzGrad L (g x) (gradient (g x)) →
      (∀ k, γ k ∈ Set.Ioc 0 1) →
      ∀ k, ‖ySeq k x - (s * γ k) • gradient (g x) (ySeq k x)‖ ≤
        R + |s| * (‖gradient (g x) y₀‖ + L * (2 * R)) := by
    intro g L s γ hgs hγ k
    have hyk_R : ‖ySeq k x‖ ≤ R := hR (ySeq k x) (hy_mem k)
    have hy0_R : ‖y₀‖ ≤ R := hR y₀ hy₀
    have hdiff_R : ‖ySeq k x - y₀‖ ≤ 2 * R := by
      calc ‖ySeq k x - y₀‖ ≤ ‖ySeq k x‖ + ‖y₀‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hyk_R hy0_R
        _ = 2 * R := by ring
    have hgrad_le : ‖gradient (g x) (ySeq k x)‖ ≤ ‖gradient (g x) y₀‖ + L * (2 * R) := by
      have h1 : ‖gradient (g x) (ySeq k x)‖ ≤
          ‖gradient (g x) y₀‖ + ‖gradient (g x) (ySeq k x) - gradient (g x) y₀‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (gradient (g x) y₀) (gradient (g x) (ySeq k x) - gradient (g x) y₀)
      exact h1.trans (add_le_add le_rfl
        ((hgs.lipschitz (ySeq k x) y₀).trans
          (mul_le_mul_of_nonneg_left hdiff_R hgs.nonneg)))
    have hγ_abs : |s * γ k| ≤ |s| := by
      rw [abs_mul, abs_of_pos (hγ k).1]
      exact mul_le_of_le_one_right (abs_nonneg s) (hγ k).2
    calc ‖ySeq k x - (s * γ k) • gradient (g x) (ySeq k x)‖
        ≤ ‖ySeq k x‖ + ‖(s * γ k) • gradient (g x) (ySeq k x)‖ := norm_sub_le _ _
      _ = ‖ySeq k x‖ + |s * γ k| * ‖gradient (g x) (ySeq k x)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R + |s| * (‖gradient (g x) y₀‖ + L * (2 * R)) := by
          refine add_le_add hyk_R ?_
          exact mul_le_mul hγ_abs hgrad_le (norm_nonneg _) (abs_nonneg s)
  have hbdd_zL : Bornology.IsBounded (Set.range fun k ↦ bdaZLower f s_l β ySeq k x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R + |s_l| * (‖gradient (f x) y₀‖ + L_f * (2 * R)), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    cases k with
    | zero =>
      rw [bdaZLower_zero]
      have : 0 ≤ |s_l| * (‖gradient (f x) y₀‖ + L_f * (2 * R)) :=
        mul_nonneg (abs_nonneg _)
          (add_nonneg (norm_nonneg _) (mul_nonneg hfsmooth.nonneg (by linarith)))
      linarith [hR (ySeq 0 x) (hy_mem 0)]
    | succ k =>
      rw [bdaZLower_succ]
      exact hbdd_step f L_f s_l β hfsmooth hβ k
  have hbdd_zU : Bornology.IsBounded (Set.range fun k ↦ bdaZUpper F s_u α ySeq k x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R + |s_u| * (‖gradient (F x) y₀‖ + L_F * (2 * R)), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    cases k with
    | zero =>
      rw [bdaZUpper_zero]
      have : 0 ≤ |s_u| * (‖gradient (F x) y₀‖ + L_F * (2 * R)) :=
        mul_nonneg (abs_nonneg _)
          (add_nonneg (norm_nonneg _) (mul_nonneg hFsmooth.nonneg (by linarith)))
      linarith [hR (ySeq 0 x) (hy_mem 0)]
    | succ k =>
      rw [bdaZUpper_succ]
      exact hbdd_step F L_F s_u α hFsmooth hα k
  exact ⟨hbdd_y, hbdd_zL, hbdd_zU⟩

/-! ### Upper-level distance and objective convergence (Cabot Case (a)/(b) analysis) -/

private lemma tendsto_zero_of_sq_tendsto_zero {u : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (h : Tendsto (fun k ↦ u k ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ Real.sqrt (u k ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h1
  exact h1.congr fun k ↦ Real.sqrt_sq (hu k)

private lemma exists_strictMono_of_forall_ge {P : ℕ → ℕ → Prop}
    (h : ∀ m N : ℕ, ∃ k ≥ N, P m k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m (φ m) := by
  choose next hge hP using h
  let φ : ℕ → ℕ := fun m ↦ Nat.rec (next 0 0) (fun q prev ↦ next (q + 1) (prev + 1)) m
  refine ⟨φ, strictMono_nat_of_lt_succ fun q ↦ hge (q + 1) (φ q + 1), fun m ↦ ?_⟩
  cases m with
  | zero => exact hP 0 0
  | succ q => exact hP (q + 1) (φ q + 1)

/-- Norm of the residual to `Optimization.metricProj Ω` equals `Metric.infDist` on any nonempty
closed convex set `Ω`. -/
private lemma norm_sub_metricProj_eq_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H}
    (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) (y : H) :
    ‖Optimization.metricProj Ω y - y‖ = Metric.infDist y Ω := by
  set p := Optimization.metricProj Ω y
  have hp_mem : p ∈ Ω := Optimization.metricProj_mem hne hcl hconv y
  have hle : Metric.infDist y Ω ≤ ‖p - y‖ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hp_mem
  have hge : ‖p - y‖ ≤ Metric.infDist y Ω := by
    rw [Metric.le_infDist hne]
    intro q hq
    have hfirm := norm_sub_metricProj_sq_add_le hcl hconv hq y
    have hsq : ‖p - y‖ ^ 2 ≤ (dist y q) ^ 2 := by
      rw [dist_eq_norm, norm_sub_rev y q, norm_sub_rev p y]
      have : 0 ≤ ‖q - p‖ ^ 2 := sq_nonneg _
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq dist_nonneg (by simpa [sq] using hsq)
  exact le_antisymm hge hle

/-- Optimality of any cluster point `yTilde` of `{y_{φ(ℓ)}(x)}` along which the lower-level
step residual `‖y_{φ(ℓ)}(x) - z_{φ(ℓ)+1}^l(x)‖` vanishes and `F(x, yTilde) ≤ φ(x)`. -/
private lemma cluster_mem_simpleBilevelSolSet {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_f β_min : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y)
    {x : EuclideanSpace ℝ (Fin n)}
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hs_l : 0 < s_l) (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hSol : (simpleBilevelSolSet Y F f x).Nonempty)
    {φ : ℕ → ℕ} {yTilde : EuclideanSpace ℝ (Fin m)}
    (hy_lim : Tendsto (fun ℓ ↦ bdaIter Y F f μ s_u s_l α β y₀ (φ ℓ) x) atTop (𝓝 yTilde))
    (hzL_lim : Tendsto (fun ℓ ↦
      ‖bdaIter Y F f μ s_u s_l α β y₀ (φ ℓ) x -
        bdaZLower f s_l β (bdaIter Y F f μ s_u s_l α β y₀) (φ ℓ + 1) x‖) atTop (𝓝 0))
    (hF_le : F x yTilde ≤ optimisticVal Y F f x) :
    yTilde ∈ simpleBilevelSolSet Y F f x := by
  set ySeq := bdaIter Y F f μ s_u s_l α β y₀
  have hyTilde_Y : yTilde ∈ Y :=
    hYcl.mem_of_tendsto hy_lim
      (Filter.Eventually.of_forall fun ℓ ↦
        bdaIter_mem hYcl hYconv F f μ s_u s_l α β hy₀ (φ ℓ) x)
  have hgrad_lim0 : Tendsto (fun ℓ ↦ ‖gradient (f x) (ySeq (φ ℓ) x)‖) atTop (𝓝 0) := by
    have hpos : 0 < s_l * β_min := mul_pos hs_l hβ_min
    have hbound : ∀ ℓ, ‖gradient (f x) (ySeq (φ ℓ) x)‖ ≤
        (s_l * β_min)⁻¹ * ‖ySeq (φ ℓ) x - bdaZLower f s_l β ySeq (φ ℓ + 1) x‖ := by
      intro ℓ
      have hβℓ : β_min ≤ β (φ ℓ) := (hβ_mem (φ ℓ)).1
      have hβℓ_pos : 0 < s_l * β (φ ℓ) := mul_pos hs_l (lt_of_lt_of_le hβ_min hβℓ)
      have heq : ‖ySeq (φ ℓ) x - bdaZLower f s_l β ySeq (φ ℓ + 1) x‖ =
          (s_l * β (φ ℓ)) * ‖gradient (f x) (ySeq (φ ℓ) x)‖ := by
        rw [bdaZLower_succ, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hβℓ_pos.le]
      have hmul : (s_l * β_min) * ‖gradient (f x) (ySeq (φ ℓ) x)‖ ≤
          ‖ySeq (φ ℓ) x - bdaZLower f s_l β ySeq (φ ℓ + 1) x‖ := by
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβℓ hs_l.le) (norm_nonneg _)
      exact (le_inv_mul_iff₀ hpos).mpr hmul
    have hrhs0 : Tendsto (fun ℓ ↦
        (s_l * β_min)⁻¹ * ‖ySeq (φ ℓ) x - bdaZLower f s_l β ySeq (φ ℓ + 1) x‖)
        atTop (𝓝 0) := by
      simpa using hzL_lim.const_mul (s_l * β_min)⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ norm_nonneg _) hbound
  have hgrad_cont :
      Tendsto (fun ℓ ↦ ‖gradient (f x) (ySeq (φ ℓ) x)‖) atTop (𝓝 ‖gradient (f x) yTilde‖) :=
    (continuous_norm.comp hfsmooth.continuous_grad).continuousAt.tendsto.comp hy_lim
  have hgrad0 : gradient (f x) yTilde = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique hgrad_cont hgrad_lim0)
  have hyTilde_S : yTilde ∈ lowerSolSet f x :=
    (mem_lowerSolSet_iff_gradient_eq_zero hfconv
      (hfsmooth.hasFDerivAt yTilde).differentiableAt).mpr hgrad0
  obtain ⟨y0Bar, hy0Bar⟩ := hSol
  have hy0_val : F x y0Bar = optimisticVal Y F f x :=
    eq_optimisticVal_of_mem_simpleBilevelSolSet hy0Bar
  have hy0_min := (mem_simpleBilevelSolSet_iff.mp hy0Bar).2.2
  rw [mem_simpleBilevelSolSet_iff]
  refine ⟨hyTilde_Y, hyTilde_S, fun y' hy'Y hy'S ↦ ?_⟩
  linarith [hy0_min y' hy'Y hy'S]

/-- Case (a) of Cabot's convergence argument: when the auxiliary residual-objective quantity `W k`
is eventually nonnegative (`∀ k ≥ k₀, 0 ≤ W k`), `dist(y_k(x), \hat{S}(x)) → 0`. -/
private lemma simple_bilevel_convergence_case_a {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hY : IsCompact Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f β_min δ c₁ c₂ : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y)
    {x : EuclideanSpace ℝ (Fin n)}
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)))
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hα_mem : ∀ k, α k ∈ Set.Ioc 0 1)
    (hα_not_summable : ¬ Summable α)
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hs_u : 0 < s_u) (hs_l : 0 < s_l) (hμ : μ ∈ Set.Ioo 0 1)
    (hδ_pos : 0 < δ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hSol : (simpleBilevelSolSet Y F f x).Nonempty)
    {W : ℕ → ℝ}
    (hW_def : ∀ k, W k =
      let ySeq := bdaIter Y F f μ s_u s_l α β y₀
      let zU := bdaZUpper F s_u α ySeq
      let zL := bdaZLower f s_l β ySeq
      δ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
        δ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2 +
        (μ * s_u * α k / s_l) * (F x (zU (k + 1) x) - optimisticVal Y F f x))
    (hfund : ∀ {yBar : EuclideanSpace ℝ (Fin m)}, yBar ∈ simpleBilevelSolSet Y F f x →
      ∀ k : ℕ,
        let ySeq := bdaIter Y F f μ s_u s_l α β y₀
        let zU := bdaZUpper F s_u α ySeq
        let zL := bdaZLower f s_l β ySeq
        (1 / (2 * s_l)) * ‖yBar - ySeq (k + 1) x‖ ^ 2 +
          c₁ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
          c₂ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
          (1 / (4 * s_l)) * ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2 +
          W k ≤ (1 / (2 * s_l)) * ‖yBar - ySeq k x‖ ^ 2)
    {k₀ : ℕ} (hk₀ : ∀ k ≥ k₀, 0 ≤ W k) :
    Tendsto (fun k ↦ Metric.infDist (bdaIter Y F f μ s_u s_l α β y₀ k x)
      (simpleBilevelSolSet Y F f x)) atTop (𝓝 0) := by
  classical
  set ySeq := bdaIter Y F f μ s_u s_l α β y₀
  set zU := bdaZUpper F s_u α ySeq
  set zL := bdaZLower f s_l β ySeq
  set S_hat := simpleBilevelSolSet Y F f x
  set Ψ_star := optimisticVal Y F f x
  let comb : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ (1 - μ) • zL (k + 1) x + μ • zU (k + 1) x
  let b : ℕ → ℝ := fun k ↦
    if k₀ ≤ k then
      c₁ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
        c₂ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖comb k - ySeq (k + 1) x‖ ^ 2 + W k
    else 0
  have hb_nonneg : ∀ k, 0 ≤ b k := by
    intro k
    dsimp only [b]
    split_ifs with hk
    · have hW := hk₀ k hk
      positivity
    · rfl
  have h_a_step : ∀ {yBar : EuclideanSpace ℝ (Fin m)}, yBar ∈ S_hat →
      (∃ L : ℝ, Tendsto (fun k ↦ (1 / (2 * s_l)) * ‖yBar - ySeq k x‖ ^ 2) atTop (𝓝 L)) ∧
        Summable b := by
    intro yBar hyBar
    refine nonneg_seq_tendsto_and_summable (n₀ := k₀) (fun _ ↦ by positivity) hb_nonneg
      fun k hk ↦ ?_
    have hb_eq : b k = c₁ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
        c₂ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖comb k - ySeq (k + 1) x‖ ^ 2 + W k :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
    rw [hb_eq]
    have hfk := hfund hyBar k
    dsimp only at hfk
    linarith
  have ⟨y0Bar, hy0Bar⟩ := hSol
  have hsumm_b_shift : Summable (fun j ↦ b (j + k₀)) :=
    (summable_nat_add_iff k₀).mpr (h_a_step hy0Bar).2
  have hb_shift_eq : ∀ j, b (j + k₀) =
      c₁ * ‖ySeq (j + k₀) x - zL (j + k₀ + 1) x‖ ^ 2 +
        c₂ * ‖ySeq (j + k₀) x - zU (j + k₀ + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖comb (j + k₀) - ySeq (j + k₀ + 1) x‖ ^ 2 + W (j + k₀) :=
    fun j ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.le_add_left k₀ j) hnot
  have hsumm_zL : Summable (fun k ↦ ‖ySeq k x - zL (k + 1) x‖ ^ 2) := by
    rw [← summable_nat_add_iff k₀]
    have hsumm_c1 : Summable (fun j ↦ c₁ * ‖ySeq (j + k₀) x - zL (j + k₀ + 1) x‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun j ↦ by
          rw [hb_shift_eq j]
          have hW := hk₀ (j + k₀) (Nat.le_add_left k₀ j)
          have : 0 ≤ c₂ * ‖ySeq (j + k₀) x - zU (j + k₀ + 1) x‖ ^ 2 +
              (1 / (4 * s_l)) * ‖comb (j + k₀) - ySeq (j + k₀ + 1) x‖ ^ 2 + W (j + k₀) := by
            positivity
          linarith)
        hsumm_b_shift
    exact (hsumm_c1.mul_left c₁⁻¹).congr fun j ↦ inv_mul_cancel_left₀ hc₁_pos.ne' _
  have hsumm_zU : Summable (fun k ↦ ‖ySeq k x - zU (k + 1) x‖ ^ 2) := by
    rw [← summable_nat_add_iff k₀]
    have hsumm_c2 : Summable (fun j ↦ c₂ * ‖ySeq (j + k₀) x - zU (j + k₀ + 1) x‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun j ↦ by
          rw [hb_shift_eq j]
          have hW := hk₀ (j + k₀) (Nat.le_add_left k₀ j)
          have : 0 ≤ c₁ * ‖ySeq (j + k₀) x - zL (j + k₀ + 1) x‖ ^ 2 +
              (1 / (4 * s_l)) * ‖comb (j + k₀) - ySeq (j + k₀ + 1) x‖ ^ 2 + W (j + k₀) := by
            positivity
          linarith)
        hsumm_b_shift
    exact (hsumm_c2.mul_left c₂⁻¹).congr fun j ↦ inv_mul_cancel_left₀ hc₂_pos.ne' _
  have hsumm_W : Summable (fun j ↦ W (j + k₀)) :=
    Summable.of_nonneg_of_le (fun j ↦ hk₀ (j + k₀) (Nat.le_add_left k₀ j))
      (fun j ↦ by
        rw [hb_shift_eq j]
        have : 0 ≤ c₁ * ‖ySeq (j + k₀) x - zL (j + k₀ + 1) x‖ ^ 2 +
            c₂ * ‖ySeq (j + k₀) x - zU (j + k₀ + 1) x‖ ^ 2 +
            (1 / (4 * s_l)) * ‖comb (j + k₀) - ySeq (j + k₀ + 1) x‖ ^ 2 := by positivity
        linarith)
      hsumm_b_shift
  have hzL_to0 : Tendsto (fun k ↦ ‖ySeq k x - zL (k + 1) x‖) atTop (𝓝 0) :=
    tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) hsumm_zL.tendsto_atTop_zero
  have hzU_to0 : Tendsto (fun k ↦ ‖ySeq k x - zU (k + 1) x‖) atTop (𝓝 0) :=
    tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) hsumm_zU.tendsto_atTop_zero
  have hF_diff_to0 : Tendsto (fun k ↦ |F x (ySeq k x) - F x (zU (k + 1) x)|) atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hY.isBounded.exists_norm_le
    have hy_mem : ∀ k, ySeq k x ∈ Y :=
      fun k ↦ bdaIter_mem hY.isClosed hYconv F f μ s_u s_l α β hy₀ k x
    set M_g : ℝ := ‖gradient (F x) y₀‖ + L_F * (2 * R)
    have hgrad_le : ∀ k, ‖gradient (F x) (ySeq k x)‖ ≤ M_g := by
      intro k
      have hd : ‖ySeq k x - y₀‖ ≤ 2 * R := by
        calc ‖ySeq k x - y₀‖ ≤ ‖ySeq k x‖ + ‖y₀‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hR _ (hy_mem k)) (hR _ hy₀)
          _ = 2 * R := by ring
      have h1 : ‖gradient (F x) (ySeq k x)‖ ≤
          ‖gradient (F x) y₀‖ + ‖gradient (F x) (ySeq k x) - gradient (F x) y₀‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (gradient (F x) y₀) (gradient (F x) (ySeq k x) - gradient (F x) y₀)
      exact h1.trans (add_le_add le_rfl
        ((hFsmooth.lipschitz (ySeq k x) y₀).trans
          (mul_le_mul_of_nonneg_left hd hFsmooth.nonneg)))
    have hbd : ∀ k, |F x (ySeq k x) - F x (zU (k + 1) x)| ≤
        M_g * ‖ySeq k x - zU (k + 1) x‖ + (L_F / 2) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 := by
      intro k
      have h1 := hFsmooth.abs_sub_sub_inner_le (ySeq k x) (zU (k + 1) x)
      have hcs : |⟪gradient (F x) (ySeq k x), zU (k + 1) x - ySeq k x⟫_ℝ| ≤
          M_g * ‖ySeq k x - zU (k + 1) x‖ := by
        calc |⟪gradient (F x) (ySeq k x), zU (k + 1) x - ySeq k x⟫_ℝ|
            ≤ ‖gradient (F x) (ySeq k x)‖ * ‖zU (k + 1) x - ySeq k x‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖gradient (F x) (ySeq k x)‖ * ‖ySeq k x - zU (k + 1) x‖ := by
              rw [norm_sub_rev]
          _ ≤ M_g * ‖ySeq k x - zU (k + 1) x‖ :=
              mul_le_mul_of_nonneg_right (hgrad_le k) (norm_nonneg _)
      rw [norm_sub_rev (zU (k + 1) x) (ySeq k x)] at h1
      have htri := abs_add_le
        (F x (zU (k + 1) x) - F x (ySeq k x) -
          ⟪gradient (F x) (ySeq k x), zU (k + 1) x - ySeq k x⟫_ℝ)
        ⟪gradient (F x) (ySeq k x), zU (k + 1) x - ySeq k x⟫_ℝ
      rw [sub_add_cancel, abs_sub_comm] at htri
      linarith
    have hrhs0 : Tendsto (fun k ↦
        M_g * ‖ySeq k x - zU (k + 1) x‖ + (L_F / 2) * ‖ySeq k x - zU (k + 1) x‖ ^ 2)
        atTop (𝓝 0) := by
      simpa using (hzU_to0.const_mul M_g).add ((hzU_to0.pow 2).const_mul (L_F / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ abs_nonneg _) hbd
  have h_inf : ∀ m N : ℕ, ∃ k ≥ N, F x (ySeq k x) ≤ Ψ_star + 1 / ((m : ℝ) + 1) := by
    intro m N
    by_contra h_all
    push Not at h_all
    set ε := (1 / ((m : ℝ) + 1)) / 2
    have hε_pos : 0 < ε := by positivity
    have hev_diff : ∀ᶠ k in atTop, |F x (ySeq k x) - F x (zU (k + 1) x)| < ε :=
      hF_diff_to0.eventually (gt_mem_nhds hε_pos)
    rw [Filter.eventually_atTop] at hev_diff
    rcases hev_diff with ⟨k₁, hk₁⟩
    set k₂ := max (max N k₀) k₁
    have hzU_ge : ∀ k ≥ k₂, ε ≤ F x (zU (k + 1) x) - Ψ_star := by
      intro k hk
      have hN : N ≤ k := (le_max_left N k₀).trans ((le_max_left _ _).trans hk)
      have hk1 : k₁ ≤ k := (le_max_right _ _).trans hk
      have hF_yk := h_all k hN
      have h_abs := abs_lt.mp (hk₁ k hk1)
      have h2ε : 1 / ((m : ℝ) + 1) = 2 * ε := by dsimp [ε]; ring
      linarith
    have hsumm_W_k2 : Summable (fun j ↦ W (j + k₂)) := by
      have hk0_le : k₀ ≤ k₂ := (le_max_right N k₀).trans (le_max_left _ _)
      have hshift := (summable_nat_add_iff (k₂ - k₀)).mpr hsumm_W
      exact hshift.congr fun j ↦ by rw [Nat.add_assoc, Nat.sub_add_cancel hk0_le]
    have hμ_pos : 0 < μ := hμ.1
    have hcoef_pos : 0 < μ * s_u * ε / s_l :=
      div_pos (mul_pos (mul_pos hμ_pos hs_u) hε_pos) hs_l
    have hsumm_cα : Summable (fun j ↦ (μ * s_u * ε / s_l) * α (j + k₂)) := by
      refine Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg hcoef_pos.le (hα_mem (j + k₂)).1.le)
        (fun j ↦ ?_) hsumm_W_k2
      have hj_ge : ε ≤ F x (zU (j + k₂ + 1) x) - Ψ_star :=
        hzU_ge (j + k₂) (Nat.le_add_left k₂ j)
      have hmul : (μ * s_u * ε / s_l) * α (j + k₂) ≤
          (μ * s_u * α (j + k₂) / s_l) * (F x (zU (j + k₂ + 1) x) - Ψ_star) := by
        have hrew : (μ * s_u * ε / s_l) * α (j + k₂) =
            (μ * s_u * α (j + k₂) / s_l) * ε := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hj_ge
          (div_nonneg (mul_nonneg (mul_nonneg hμ_pos.le hs_u.le) (hα_mem (j + k₂)).1.le) hs_l.le)
      rw [hW_def (j + k₂)]
      dsimp only
      have : 0 ≤ δ * ‖ySeq (j + k₂) x - zL (j + k₂ + 1) x‖ ^ 2 +
          δ * ‖ySeq (j + k₂) x - zU (j + k₂ + 1) x‖ ^ 2 +
          (1 / (4 * s_l)) * ‖comb (j + k₂) - ySeq (j + k₂ + 1) x‖ ^ 2 := by positivity
      linarith
    have hsumm_α_k2 : Summable (fun j ↦ α (j + k₂)) :=
      (hsumm_cα.mul_left (μ * s_u * ε / s_l)⁻¹).congr fun j ↦
        inv_mul_cancel_left₀ hcoef_pos.ne' _
    exact hα_not_summable ((summable_nat_add_iff k₂).mp hsumm_α_k2)
  obtain ⟨φ, hφ_strict, hφ_val⟩ := exists_strictMono_of_forall_ge h_inf
  obtain ⟨yTilde, _, ψ, hψ_mono, hy_sub⟩ := hY.tendsto_subseq
    (fun m ↦ bdaIter_mem hY.isClosed hYconv F f μ s_u s_l α β hy₀ (φ m) x)
  set θ := φ ∘ ψ
  have hθ_mono : StrictMono θ := hφ_strict.comp hψ_mono
  have hF_yTilde : F x yTilde ≤ Ψ_star := by
    have hF_lim : Tendsto (fun ℓ ↦ F x (ySeq (θ ℓ) x)) atTop (𝓝 (F x yTilde)) :=
      hFsmooth.continuous.continuousAt.tendsto.comp hy_sub
    have hrhs_lim : Tendsto (fun ℓ ↦ Ψ_star + 1 / ((ψ ℓ : ℝ) + 1)) atTop (𝓝 Ψ_star) := by
      have h1 : Tendsto (fun ℓ : ℕ ↦ 1 / ((ℓ : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h1.comp hψ_mono.tendsto_atTop).const_add Ψ_star
    exact le_of_tendsto_of_tendsto hF_lim hrhs_lim
      (Filter.Eventually.of_forall fun ℓ ↦ hφ_val (ψ ℓ))
  have hyTilde_mem : yTilde ∈ S_hat :=
    cluster_mem_simpleBilevelSolSet hY.isClosed hYconv hy₀ hfconv hfsmooth hs_l hβ_min hβ_mem
      hSol hy_sub (hzL_to0.comp hθ_mono.tendsto_atTop) hF_yTilde
  obtain ⟨L_bar, hL_bar⟩ := (h_a_step hyTilde_mem).1
  have hL_sub0 :
      Tendsto (fun ℓ ↦ (1 / (2 * s_l)) * ‖yTilde - ySeq (θ ℓ) x‖ ^ 2) atTop (𝓝 0) := by
    have hn : Tendsto (fun ℓ ↦ ‖yTilde - ySeq (θ ℓ) x‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hy_sub).congr fun _ ↦ norm_sub_rev _ _
    simpa using (hn.pow 2).const_mul (1 / (2 * s_l))
  have hL_zero : L_bar = 0 :=
    tendsto_nhds_unique (hL_bar.comp hθ_mono.tendsto_atTop) hL_sub0
  rw [hL_zero] at hL_bar
  have hnorm_sq0 : Tendsto (fun k ↦ ‖ySeq k x - yTilde‖ ^ 2) atTop (𝓝 0) := by
    have hm : Tendsto (fun k ↦ (2 * s_l) * ((1 / (2 * s_l)) * ‖yTilde - ySeq k x‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using hL_bar.const_mul (2 * s_l)
    refine hm.congr fun k ↦ ?_
    rw [norm_sub_rev yTilde (ySeq k x)]
    field_simp [hs_l.ne']
  have hnorm0 : Tendsto (fun k ↦ ‖ySeq k x - yTilde‖) atTop (𝓝 0) :=
    tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) hnorm_sq0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm0
    (fun _ ↦ Metric.infDist_nonneg) fun k ↦ ?_
  simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hyTilde_mem

/-- Case (b) of Cabot's convergence argument: when `W k < 0` infinitely often, tracking the last
negative index `jSeq m < m + k_init + 1` forces `dist(y_k(x), \hat{S}(x)) → 0`. -/
private lemma simple_bilevel_convergence_case_b {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hY : IsCompact Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f M₀ β_min δ c₁ c₂ : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y)
    {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)))
    (hFbdd : ∀ y, M₀ ≤ F x y)
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hα_mem : ∀ k, α k ∈ Set.Ioc 0 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hs_u : 0 < s_u) (hs_l : 0 < s_l) (hμ : μ ∈ Set.Ioo 0 1)
    (hδ_pos : 0 < δ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hSol : (simpleBilevelSolSet Y F f x).Nonempty)
    {W : ℕ → ℝ}
    (hW_def : ∀ k, W k =
      let ySeq := bdaIter Y F f μ s_u s_l α β y₀
      let zU := bdaZUpper F s_u α ySeq
      let zL := bdaZLower f s_l β ySeq
      δ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
        δ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2 +
        (μ * s_u * α k / s_l) * (F x (zU (k + 1) x) - optimisticVal Y F f x))
    (hfund : ∀ {yBar : EuclideanSpace ℝ (Fin m)}, yBar ∈ simpleBilevelSolSet Y F f x →
      ∀ k : ℕ,
        let ySeq := bdaIter Y F f μ s_u s_l α β y₀
        let zU := bdaZUpper F s_u α ySeq
        let zL := bdaZLower f s_l β ySeq
        (1 / (2 * s_l)) * ‖yBar - ySeq (k + 1) x‖ ^ 2 +
          c₁ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
          c₂ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
          (1 / (4 * s_l)) * ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2 +
          W k ≤ (1 / (2 * s_l)) * ‖yBar - ySeq k x‖ ^ 2)
    (hCaseB : ∀ k₀ : ℕ, ∃ k ≥ k₀, W k < 0) :
    Tendsto (fun k ↦ Metric.infDist (bdaIter Y F f μ s_u s_l α β y₀ k x)
      (simpleBilevelSolSet Y F f x)) atTop (𝓝 0) := by
  classical
  set ySeq := bdaIter Y F f μ s_u s_l α β y₀
  set zU := bdaZUpper F s_u α ySeq
  set zL := bdaZLower f s_l β ySeq
  set S_hat := simpleBilevelSolSet Y F f x
  set Ψ_star := optimisticVal Y F f x
  have hμ_pos : 0 < μ := hμ.1
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  let comb : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ (1 - μ) • zL (k + 1) x + μ • zU (k + 1) x
  have hS_comp : IsCompact S_hat :=
    isCompact_simpleBilevelSolSet hY hFsmooth.continuous hfsmooth.continuous
  have hS_cl : IsClosed S_hat := hS_comp.isClosed
  have hS_conv : Convex ℝ S_hat := convex_simpleBilevelSolSet hYconv hFconv hfconv
  let h : ℕ → ℝ := fun k ↦ (1 / (2 * s_l)) * (Metric.infDist (ySeq k x) S_hat) ^ 2
  have hh_nonneg : ∀ k, 0 ≤ h k := fun _ ↦ by positivity
  have hh_mono : ∀ {k : ℕ}, 0 ≤ W k → h (k + 1) ≤ h k := by
    intro k hWk
    set p_k := Optimization.metricProj S_hat (ySeq k x)
    have hp_mem : p_k ∈ S_hat := Optimization.metricProj_mem hSol hS_cl hS_conv (ySeq k x)
    have hp_dist : ‖p_k - ySeq k x‖ = Metric.infDist (ySeq k x) S_hat :=
      norm_sub_metricProj_eq_infDist hSol hS_cl hS_conv (ySeq k x)
    have hnext_le : Metric.infDist (ySeq (k + 1) x) S_hat ≤ ‖p_k - ySeq (k + 1) x‖ := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hp_mem
    have hnext_sq :
        h (k + 1) ≤ (1 / (2 * s_l)) * ‖p_k - ySeq (k + 1) x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ Metric.infDist_nonneg hnext_le 2) (by positivity)
    have hf_pk := hfund hp_mem k
    dsimp only at hf_pk
    rw [hp_dist] at hf_pk
    have hpos_terms : 0 ≤ c₁ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
        c₂ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖comb k - ySeq (k + 1) x‖ ^ 2 + W k := by positivity
    dsimp only [h]
    linarith
  obtain ⟨k_init, _, hk_init⟩ := hCaseB 0
  let A : ℕ → Finset ℕ := fun n ↦ (Finset.range n).filter (fun j ↦ W j < 0)
  have hA_nonempty : ∀ m : ℕ, (A (m + k_init + 1)).Nonempty := by
    intro m
    exact ⟨k_init, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_init⟩⟩
  let jSeq : ℕ → ℕ := fun m ↦ (A (m + k_init + 1)).max' (hA_nonempty m)
  have hj_mem : ∀ m : ℕ, jSeq m < m + k_init + 1 ∧ W (jSeq m) < 0 := by
    intro m
    have hm := Finset.mem_filter.mp (Finset.max'_mem (A (m + k_init + 1)) (hA_nonempty m))
    exact ⟨Finset.mem_range.mp hm.1, hm.2⟩
  have hj_ge_W : ∀ m k : ℕ, jSeq m + 1 ≤ k → k < m + k_init + 1 → 0 ≤ W k := by
    intro m k hjk hkn
    by_contra hlt
    push Not at hlt
    have hkA : k ∈ A (m + k_init + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hlt⟩
    have hkle : k ≤ jSeq m := Finset.le_max' _ _ hkA
    omega
  have hh_le_j : ∀ m : ℕ, h (m + k_init + 1) ≤ h (jSeq m + 1) := by
    intro m
    have hle_ab : jSeq m + 1 ≤ m + k_init + 1 := (hj_mem m).1
    have hchain : ∀ d : ℕ, jSeq m + 1 ≤ d → d ≤ m + k_init + 1 → h d ≤ h (jSeq m + 1) := by
      intro d hd1 hd2
      induction d with
      | zero => omega
      | succ d ih =>
        rcases eq_or_lt_of_le hd1 with heq | hlt
        · rw [← heq]
        · have hd_ge : jSeq m + 1 ≤ d := Nat.le_of_lt_succ hlt
          have hstep_d : h (d + 1) ≤ h d :=
            hh_mono (hj_ge_W m d hd_ge (Nat.lt_of_succ_le hd2))
          exact hstep_d.trans (ih hd_ge (Nat.le_of_succ_le hd2))
    exact hchain (m + k_init + 1) hle_ab le_rfl
  have hj_atTop : Tendsto jSeq atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro K
    obtain ⟨k₁, hk₁K, hk₁W⟩ := hCaseB K
    refine ⟨k₁ + 1, fun m hm ↦ ?_⟩
    have hk₁A : k₁ ∈ A (m + k_init + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk₁W⟩
    exact hk₁K.trans (Finset.le_max' _ _ hk₁A)
  have hW_neg_props : ∀ m : ℕ,
      F x (zU (jSeq m + 1) x) < Ψ_star ∧
        δ * ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖ ^ 2 +
          δ * ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖ ^ 2 +
          (1 / (4 * s_l)) * ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ ^ 2 ≤
        (μ * s_u * (Ψ_star - M₀) / s_l) * α (jSeq m) := by
    intro m
    have hWm := (hj_mem m).2
    rw [hW_def (jSeq m)] at hWm
    dsimp only at hWm
    have hsq_nonneg : 0 ≤ δ * ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖ ^ 2 +
        δ * ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ ^ 2 := by positivity
    have hcoef_pos : 0 < μ * s_u * α (jSeq m) / s_l :=
      div_pos (mul_pos (mul_pos hμ_pos hs_u) (hα_mem (jSeq m)).1) hs_l
    have hprod_neg : (μ * s_u * α (jSeq m) / s_l) * (F x (zU (jSeq m + 1) x) - Ψ_star) < 0 := by
      linarith
    have hF_lt : F x (zU (jSeq m + 1) x) < Ψ_star := by
      by_contra hge
      push Not at hge
      have : 0 ≤ (μ * s_u * α (jSeq m) / s_l) * (F x (zU (jSeq m + 1) x) - Ψ_star) :=
        mul_nonneg hcoef_pos.le (sub_nonneg.mpr hge)
      linarith
    have hM0_le : Ψ_star - F x (zU (jSeq m + 1) x) ≤ Ψ_star - M₀ :=
      sub_le_sub_left (hFbdd (zU (jSeq m + 1) x)) Ψ_star
    have hrhs_le :
        (μ * s_u * α (jSeq m) / s_l) * (Ψ_star - F x (zU (jSeq m + 1) x)) ≤
          (μ * s_u * (Ψ_star - M₀) / s_l) * α (jSeq m) := by
      have hrew : (μ * s_u * (Ψ_star - M₀) / s_l) * α (jSeq m) =
          (μ * s_u * α (jSeq m) / s_l) * (Ψ_star - M₀) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hM0_le hcoef_pos.le
    exact ⟨hF_lt, by linarith⟩
  let S_sq : ℕ → ℝ := fun m ↦
    δ * ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖ ^ 2 +
      δ * ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖ ^ 2 +
      (1 / (4 * s_l)) * ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ ^ 2
  have hS_sq_to0 : Tendsto S_sq atTop (𝓝 0) := by
    have hα_j_to0 : Tendsto (fun m ↦ α (jSeq m)) atTop (𝓝 0) := hα_zero.comp hj_atTop
    have hrhs0 : Tendsto (fun m ↦ (μ * s_u * (Ψ_star - M₀) / s_l) * α (jSeq m))
        atTop (𝓝 0) := by
      simpa using hα_j_to0.const_mul (μ * s_u * (Ψ_star - M₀) / s_l)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ by dsimp [S_sq]; positivity) (fun m ↦ (hW_neg_props m).2)
  have hzL_j_to0 : Tendsto (fun m ↦ ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) ?_
    have hrhs0 : Tendsto (fun m ↦ δ⁻¹ * S_sq m) atTop (𝓝 0) := by
      simpa using hS_sq_to0.const_mul δ⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ sq_nonneg _) fun m ↦ (le_inv_mul_iff₀ hδ_pos).mpr ?_
    dsimp only [S_sq]
    have : 0 ≤ δ * ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ ^ 2 := by positivity
    linarith
  have hzU_j_to0 : Tendsto (fun m ↦ ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) ?_
    have hrhs0 : Tendsto (fun m ↦ δ⁻¹ * S_sq m) atTop (𝓝 0) := by
      simpa using hS_sq_to0.const_mul δ⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ sq_nonneg _) fun m ↦ (le_inv_mul_iff₀ hδ_pos).mpr ?_
    dsimp only [S_sq]
    have : 0 ≤ δ * ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ ^ 2 := by positivity
    linarith
  have hcomb_j_to0 : Tendsto (fun m ↦ ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) ?_
    have hrhs0 : Tendsto (fun m ↦ (4 * s_l) * S_sq m) atTop (𝓝 0) := by
      simpa using hS_sq_to0.const_mul (4 * s_l)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    have hle : (1 / (4 * s_l)) * ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ ^ 2 ≤ S_sq m := by
      dsimp only [S_sq]
      have : 0 ≤ δ * ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖ ^ 2 +
          δ * ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖ ^ 2 := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * s_l)
    have hcancel : (4 * s_l) * ((1 / (4 * s_l)) * ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ ^ 2) =
        ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ ^ 2 := by
      field_simp [hs_l.ne']
    linarith
  have hstep_j_to0 : Tendsto (fun m ↦ ‖ySeq (jSeq m) x - ySeq (jSeq m + 1) x‖) atTop (𝓝 0) := by
    have htri : ∀ m, ‖ySeq (jSeq m) x - ySeq (jSeq m + 1) x‖ ≤
        (1 - μ) * ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖ +
          μ * ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖ +
          ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ := by
      intro m
      have hdecomp : ySeq (jSeq m) x - ySeq (jSeq m + 1) x =
          ((1 - μ) • (ySeq (jSeq m) x - zL (jSeq m + 1) x) +
            μ • (ySeq (jSeq m) x - zU (jSeq m + 1) x)) +
          (comb (jSeq m) - ySeq (jSeq m + 1) x) := by
        ext i
        simp only [comb, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hdecomp]
      calc ‖((1 - μ) • (ySeq (jSeq m) x - zL (jSeq m + 1) x) +
              μ • (ySeq (jSeq m) x - zU (jSeq m + 1) x)) +
            (comb (jSeq m) - ySeq (jSeq m + 1) x)‖
          ≤ ‖(1 - μ) • (ySeq (jSeq m) x - zL (jSeq m + 1) x) +
              μ • (ySeq (jSeq m) x - zU (jSeq m + 1) x)‖ +
            ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ := norm_add_le _ _
        _ ≤ (‖(1 - μ) • (ySeq (jSeq m) x - zL (jSeq m + 1) x)‖ +
              ‖μ • (ySeq (jSeq m) x - zU (jSeq m + 1) x)‖) +
            ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = (1 - μ) * ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖ +
            μ * ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖ +
            ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1μ_pos.le,
              Real.norm_of_nonneg hμ_pos.le]
    have hrhs0 : Tendsto (fun m ↦
        (1 - μ) * ‖ySeq (jSeq m) x - zL (jSeq m + 1) x‖ +
          μ * ‖ySeq (jSeq m) x - zU (jSeq m + 1) x‖ +
          ‖comb (jSeq m) - ySeq (jSeq m + 1) x‖) atTop (𝓝 0) := by
      simpa using ((hzL_j_to0.const_mul (1 - μ)).add (hzU_j_to0.const_mul μ)).add hcomb_j_to0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ norm_nonneg _) htri
  have hh_j_to0 : Tendsto (fun m ↦ h (jSeq m + 1)) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    rcases hnot with ⟨ε, hε, hfreq⟩
    have hfreq_ge : ∀ q N : ℕ, ∃ k ≥ N, ε ≤ h (jSeq k + 1) := by
      intro _ N
      obtain ⟨k, hkN, hdk⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh_nonneg _)] at hdk
      exact ⟨k, hkN, hdk⟩
    obtain ⟨ψ₁, hψ₁_mono, hψ₁_ge⟩ := exists_strictMono_of_forall_ge hfreq_ge
    obtain ⟨yTilde, _, ψ₂, hψ₂_mono, hy_succ_lim⟩ := hY.tendsto_subseq
      (fun q ↦ bdaIter_mem hY.isClosed hYconv F f μ s_u s_l α β hy₀ (jSeq (ψ₁ q) + 1) x)
    set θ := ψ₁ ∘ ψ₂
    have hθ_mono : StrictMono θ := hψ₁_mono.comp hψ₂_mono
    have hy_j_lim : Tendsto (fun ℓ ↦ ySeq (jSeq (θ ℓ)) x) atTop (𝓝 yTilde) := by
      have hdiff0 : Tendsto (fun ℓ ↦ ySeq (jSeq (θ ℓ)) x - ySeq (jSeq (θ ℓ) + 1) x)
          atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (hstep_j_to0.comp hθ_mono.tendsto_atTop)
      have hsum := hy_succ_lim.add hdiff0
      rw [add_zero] at hsum
      exact hsum.congr fun ℓ ↦ add_sub_cancel _ _
    have hzU_lim : Tendsto (fun ℓ ↦ zU (jSeq (θ ℓ) + 1) x) atTop (𝓝 yTilde) := by
      have hdiff0 : Tendsto (fun ℓ ↦ zU (jSeq (θ ℓ) + 1) x - ySeq (jSeq (θ ℓ)) x)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 := hzU_j_to0.comp hθ_mono.tendsto_atTop
        exact h1.congr fun ℓ ↦ norm_sub_rev _ _
      have hsum := hy_j_lim.add hdiff0
      rw [add_zero] at hsum
      exact hsum.congr fun ℓ ↦ add_sub_cancel _ _
    have hF_yTilde : F x yTilde ≤ Ψ_star := by
      have hF_lim : Tendsto (fun ℓ ↦ F x (zU (jSeq (θ ℓ) + 1) x)) atTop (𝓝 (F x yTilde)) :=
        hFsmooth.continuous.continuousAt.tendsto.comp hzU_lim
      exact le_of_tendsto hF_lim
        (Filter.Eventually.of_forall fun ℓ ↦ (hW_neg_props (θ ℓ)).1.le)
    have hyTilde_mem : yTilde ∈ S_hat :=
      cluster_mem_simpleBilevelSolSet hY.isClosed hYconv hy₀ hfconv hfsmooth hs_l hβ_min hβ_mem
        hSol hy_j_lim (hzL_j_to0.comp hθ_mono.tendsto_atTop) hF_yTilde
    have hh_sub0 : Tendsto (fun ℓ ↦ h (jSeq (θ ℓ) + 1)) atTop (𝓝 0) := by
      have hn : Tendsto (fun ℓ ↦ ‖ySeq (jSeq (θ ℓ) + 1) x - yTilde‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hy_succ_lim
      have hbound : ∀ ℓ, h (jSeq (θ ℓ) + 1) ≤
          (1 / (2 * s_l)) * ‖ySeq (jSeq (θ ℓ) + 1) x - yTilde‖ ^ 2 := by
        intro ℓ
        have hd : Metric.infDist (ySeq (jSeq (θ ℓ) + 1) x) S_hat ≤
            ‖ySeq (jSeq (θ ℓ) + 1) x - yTilde‖ := by
          rw [← dist_eq_norm]
          exact Metric.infDist_le_dist_of_mem hyTilde_mem
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ Metric.infDist_nonneg hd 2) (by positivity)
      have hrhs0 : Tendsto (fun ℓ ↦
          (1 / (2 * s_l)) * ‖ySeq (jSeq (θ ℓ) + 1) x - yTilde‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hn.pow 2).const_mul (1 / (2 * s_l))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
        (fun ℓ ↦ hh_nonneg (jSeq (θ ℓ) + 1)) hbound
    have hev := hh_sub0.eventually (gt_mem_nhds hε)
    obtain ⟨ℓ, hℓ⟩ := hev.exists
    have hθ_eq : θ ℓ = ψ₁ (ψ₂ ℓ) := rfl
    rw [hθ_eq] at hℓ
    linarith [hψ₁_ge (ψ₂ ℓ)]
  have hh_shift0 : Tendsto (fun m ↦ h (m + (k_init + 1))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh_j_to0
      (fun m ↦ hh_nonneg (m + (k_init + 1))) fun m ↦ ?_
    simpa only [Nat.add_assoc] using hh_le_j m
  have hh_to0 : Tendsto h atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (k_init + 1)).mp hh_shift0
  have hsq_to0 : Tendsto (fun k ↦ (Metric.infDist (ySeq k x) S_hat) ^ 2) atTop (𝓝 0) := by
    have hm : Tendsto (fun k ↦ (2 * s_l) * h k) atTop (𝓝 0) := by
      simpa using hh_to0.const_mul (2 * s_l)
    refine hm.congr fun k ↦ ?_
    dsimp only [h]
    field_simp [hs_l.ne']
  exact tendsto_zero_of_sq_tendsto_zero (fun _ ↦ Metric.infDist_nonneg) hsq_to0

/-- Distance convergence of the inner BDA sequence `{y_k(x)}` to the simple bi-level optimal
solution set `simpleBilevelSolSet Y F f x` under diminishing non-summable upper-level weights
`α_k → 0`, `∑ α_k = ∞` and uniformly positive lower-level weights `β_k ∈ [β_min, 1]`. -/
theorem simple_bilevel_convergence_dist {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hY : IsCompact Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f M₀ β_min : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y)
    {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)))
    (hFbdd : ∀ y, M₀ ≤ F x y)
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hα_mem : ∀ k, α k ∈ Set.Ioc 0 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_not_summable : ¬ Summable α)
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hSol : (simpleBilevelSolSet Y F f x).Nonempty) :
    Tendsto (fun k ↦ Metric.infDist (bdaIter Y F f μ s_u s_l α β y₀ k x)
      (simpleBilevelSolSet Y F f x)) atTop (𝓝 0) := by
  set ySeq := bdaIter Y F f μ s_u s_l α β y₀
  set zU := bdaZUpper F s_u α ySeq
  set zL := bdaZLower f s_l β ySeq
  have hβ_Ioc : ∀ k, β k ∈ Set.Ioc 0 1 :=
    fun k ↦ ⟨lt_of_lt_of_le hβ_min (hβ_mem k).1, (hβ_mem k).2⟩
  have hμ_pos : 0 < μ := hμ.1
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  have h1sl_pos : 0 < 1 - s_l * L_f := sub_pos.mpr hs_lL
  have h1su_pos : 0 < 1 - s_u * L_F := sub_pos.mpr hs_uL
  set δ : ℝ := (1 / (4 * s_l)) * min ((1 - μ) * (1 - s_l * L_f)) (μ * (1 - s_u * L_F))
  have hδ_pos : 0 < δ := by
    have hmin_pos : 0 < min ((1 - μ) * (1 - s_l * L_f)) (μ * (1 - s_u * L_F)) :=
      lt_min (mul_pos h1μ_pos h1sl_pos) (mul_pos hμ_pos h1su_pos)
    exact mul_pos (by positivity) hmin_pos
  set c₁ : ℝ := ((1 - μ) * (1 - s_l * L_f)) / (2 * s_l) - δ
  set c₂ : ℝ := (μ * (1 - s_u * L_F)) / (2 * s_l) - δ
  have hc₁_pos : 0 < c₁ := by
    have hδ_le : δ ≤ (1 / (4 * s_l)) * ((1 - μ) * (1 - s_l * L_f)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have hquarter : 0 < ((1 - μ) * (1 - s_l * L_f)) / (4 * s_l) :=
      div_pos (mul_pos h1μ_pos h1sl_pos) (by positivity)
    have hrew : ((1 - μ) * (1 - s_l * L_f)) / (2 * s_l) -
        (1 / (4 * s_l)) * ((1 - μ) * (1 - s_l * L_f)) =
        ((1 - μ) * (1 - s_l * L_f)) / (4 * s_l) := by
      field_simp [hs_l.ne']
      ring
    linarith
  have hc₂_pos : 0 < c₂ := by
    have hδ_le : δ ≤ (1 / (4 * s_l)) * (μ * (1 - s_u * L_F)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hquarter : 0 < (μ * (1 - s_u * L_F)) / (4 * s_l) :=
      div_pos (mul_pos hμ_pos h1su_pos) (by positivity)
    have hrew : (μ * (1 - s_u * L_F)) / (2 * s_l) -
        (1 / (4 * s_l)) * (μ * (1 - s_u * L_F)) =
        (μ * (1 - s_u * L_F)) / (4 * s_l) := by
      field_simp [hs_l.ne']
      ring
    linarith
  let comb : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ (1 - μ) • zL (k + 1) x + μ • zU (k + 1) x
  let W : ℕ → ℝ := fun k ↦
    δ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
      δ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
      (1 / (4 * s_l)) * ‖comb k - ySeq (k + 1) x‖ ^ 2 +
      (μ * s_u * α k / s_l) * (F x (zU (k + 1) x) - optimisticVal Y F f x)
  have hfund : ∀ {yBar : EuclideanSpace ℝ (Fin m)},
      yBar ∈ simpleBilevelSolSet Y F f x → ∀ k : ℕ,
      (1 / (2 * s_l)) * ‖yBar - ySeq (k + 1) x‖ ^ 2 +
        c₁ * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
        c₂ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
        (1 / (4 * s_l)) * ‖comb k - ySeq (k + 1) x‖ ^ 2 +
        W k ≤ (1 / (2 * s_l)) * ‖yBar - ySeq k x‖ ^ 2 := by
    intro yBar hyBar k
    obtain ⟨hyBarY, hyBarS, _⟩ := mem_simpleBilevelSolSet_iff.mp hyBar
    have hF_yBar : F x yBar = optimisticVal Y F f x :=
      eq_optimisticVal_of_mem_simpleBilevelSolSet hyBar
    have hf_ge : 0 ≤ (1 - μ) * β k * (f x (zL (k + 1) x) - f x yBar) :=
      mul_nonneg (mul_nonneg h1μ_pos.le (hβ_Ioc k).1.le)
        (sub_nonneg.mpr (mem_lowerSolSet_iff.mp hyBarS (zL (k + 1) x)))
    have hlem1 := simple_bilevel_lem hY.isClosed hYconv y₀ hFconv hFsmooth hfconv hfsmooth
      (hα_mem k) (hβ_Ioc k) hs_u hs_l hμ hyBarY
    dsimp only at hlem1
    have hα_coef : 1 - s_u * L_F ≤ 1 - α k * s_u * L_F := by
      have : α k * s_u * L_F ≤ s_u * L_F := by
        calc α k * s_u * L_F = α k * (s_u * L_F) := by ring
          _ ≤ 1 * (s_u * L_F) :=
              mul_le_mul_of_nonneg_right (hα_mem k).2 (mul_nonneg hs_u.le hFsmooth.nonneg)
          _ = s_u * L_F := one_mul _
      linarith
    have hβ_coef : 1 - s_l * L_f ≤ 1 - β k * s_l * L_f := by
      have : β k * s_l * L_f ≤ s_l * L_f := by
        calc β k * s_l * L_f = β k * (s_l * L_f) := by ring
          _ ≤ 1 * (s_l * L_f) :=
              mul_le_mul_of_nonneg_right (hβ_Ioc k).2 (mul_nonneg hs_l.le hfsmooth.nonneg)
          _ = s_l * L_f := one_mul _
      linarith
    have htermU :
        (c₂ + δ) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 ≤
          (μ / (2 * s_l)) * (1 - α k * s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 := by
      have hc2d : c₂ + δ = (μ / (2 * s_l)) * (1 - s_u * L_F) := by
        dsimp [c₂]; ring
      rw [hc2d]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα_coef (by positivity)) (sq_nonneg _)
    have htermL :
        (c₁ + δ) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤
          ((1 - μ) / (2 * s_l)) * (1 - β k * s_l * L_f) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 := by
      have hc1d : c₁ + δ = ((1 - μ) / (2 * s_l)) * (1 - s_l * L_f) := by
        dsimp [c₁]; ring
      rw [hc1d]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hβ_coef (by positivity)) (sq_nonneg _)
    have hcomb_half :
        (1 / (4 * s_l)) * ‖comb k - ySeq (k + 1) x‖ ^ 2 +
          (1 / (4 * s_l)) * ‖comb k - ySeq (k + 1) x‖ ^ 2 =
        (1 / (2 * s_l)) * ‖comb k - ySeq (k + 1) x‖ ^ 2 := by
      field_simp [hs_l.ne']; ring
    dsimp only [W, comb] at hcomb_half ⊢
    rw [hF_yBar] at hlem1
    linarith
  by_cases hCase : ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 ≤ W k
  · rcases hCase with ⟨k₀, hk₀⟩
    exact simple_bilevel_convergence_case_a hY hYconv hy₀ hFsmooth hfconv hfsmooth
      hα_mem hα_not_summable hβ_min hβ_mem hs_u hs_l hμ hδ_pos hc₁_pos hc₂_pos hSol
      (fun _ ↦ rfl) hfund hk₀
  · push Not at hCase
    exact simple_bilevel_convergence_case_b hY hYconv hy₀ hFconv hFsmooth hFbdd hfconv hfsmooth
      hα_mem hα_zero hβ_min hβ_mem hs_u hs_l hμ hδ_pos hc₁_pos hc₂_pos hSol
      (fun _ ↦ rfl) hfund hCase

/-- Upper-level objective convergence `lim_{k → ∞} F(x, y_k(x)) = φ(x)` for the inner BDA
sequence under the hypotheses of `simple_bilevel_convergence_dist`. -/
theorem simple_bilevel_convergence_obj {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hY : IsCompact Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f M₀ β_min : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y)
    {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)))
    (hFbdd : ∀ y, M₀ ≤ F x y)
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hα_mem : ∀ k, α k ∈ Set.Ioc 0 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_not_summable : ¬ Summable α)
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hSol : (simpleBilevelSolSet Y F f x).Nonempty) :
    Tendsto (fun k ↦ F x (bdaIter Y F f μ s_u s_l α β y₀ k x))
      atTop (𝓝 (optimisticVal Y F f x)) := by
  set ySeq := bdaIter Y F f μ s_u s_l α β y₀
  set S_hat := simpleBilevelSolSet Y F f x
  have hdist0 : Tendsto (fun k ↦ Metric.infDist (ySeq k x) S_hat) atTop (𝓝 0) :=
    simple_bilevel_convergence_dist hY hYconv hy₀ hFconv hFsmooth hFbdd hfconv hfsmooth
      hα_mem hα_zero hα_not_summable hβ_min hβ_mem hs_u hs_uL hs_l hs_lL hμ hSol
  have hS_cl : IsClosed S_hat :=
    (isCompact_simpleBilevelSolSet hY hFsmooth.continuous hfsmooth.continuous).isClosed
  have hS_conv : Convex ℝ S_hat := convex_simpleBilevelSolSet hYconv hFconv hfconv
  let p : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Optimization.metricProj S_hat (ySeq k x)
  have hp_mem : ∀ k, p k ∈ S_hat :=
    fun k ↦ Optimization.metricProj_mem hSol hS_cl hS_conv (ySeq k x)
  have hp_val : ∀ k, F x (p k) = optimisticVal Y F f x :=
    fun k ↦ eq_optimisticVal_of_mem_simpleBilevelSolSet (hp_mem k)
  have hp_dist : ∀ k, ‖ySeq k x - p k‖ = Metric.infDist (ySeq k x) S_hat := by
    intro k
    rw [norm_sub_rev]
    exact norm_sub_metricProj_eq_infDist hSol hS_cl hS_conv (ySeq k x)
  obtain ⟨R, hR⟩ := hY.isBounded.exists_norm_le
  set M_g : ℝ := ‖gradient (F x) y₀‖ + L_F * (2 * R)
  have hgrad_le : ∀ k, ‖gradient (F x) (p k)‖ ≤ M_g := by
    intro k
    have hpY : p k ∈ Y := simpleBilevelSolSet_subset_Y (hp_mem k)
    have hd : ‖p k - y₀‖ ≤ 2 * R := by
      calc ‖p k - y₀‖ ≤ ‖p k‖ + ‖y₀‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hR _ hpY) (hR _ hy₀)
        _ = 2 * R := by ring
    have h1 : ‖gradient (F x) (p k)‖ ≤
        ‖gradient (F x) y₀‖ + ‖gradient (F x) (p k) - gradient (F x) y₀‖ := by
      simpa only [add_sub_cancel] using
        norm_add_le (gradient (F x) y₀) (gradient (F x) (p k) - gradient (F x) y₀)
    exact h1.trans (add_le_add le_rfl
      ((hFsmooth.lipschitz (p k) y₀).trans
        (mul_le_mul_of_nonneg_left hd hFsmooth.nonneg)))
  have habs_to0 :
      Tendsto (fun k ↦ |F x (ySeq k x) - optimisticVal Y F f x|) atTop (𝓝 0) := by
    have hbd : ∀ k, |F x (ySeq k x) - optimisticVal Y F f x| ≤
        M_g * Metric.infDist (ySeq k x) S_hat +
          (L_F / 2) * (Metric.infDist (ySeq k x) S_hat) ^ 2 := by
      intro k
      rw [← hp_val k, ← hp_dist k]
      have h1 := hFsmooth.abs_sub_sub_inner_le (p k) (ySeq k x)
      have hcs : |⟪gradient (F x) (p k), ySeq k x - p k⟫_ℝ| ≤ M_g * ‖ySeq k x - p k‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hgrad_le k) (norm_nonneg _))
      have htri := abs_add_le
        (F x (ySeq k x) - F x (p k) - ⟪gradient (F x) (p k), ySeq k x - p k⟫_ℝ)
        ⟪gradient (F x) (p k), ySeq k x - p k⟫_ℝ
      rw [sub_add_cancel] at htri
      linarith
    have hrhs0 : Tendsto (fun k ↦
        M_g * Metric.infDist (ySeq k x) S_hat +
          (L_F / 2) * (Metric.infDist (ySeq k x) S_hat) ^ 2) atTop (𝓝 0) := by
      simpa using (hdist0.const_mul M_g).add ((hdist0.pow 2).const_mul (L_F / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ abs_nonneg _) hbd
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [habs_to0.eventually (gt_mem_nhds hε)] with k hk
  simpa [Real.dist_eq] using hk

/-- Combined upper-level convergence theorem for the inner BDA iteration at fixed `x`: both the
distance `dist(y_k(x), \hat{S}(x)) → 0` and the upper-level objective `F(x, y_k(x)) → φ(x)`
converge as `k → ∞`. -/
theorem simple_bilevel_convergence {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hY : IsCompact Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f M₀ β_min : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y)
    {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)))
    (hFbdd : ∀ y, M₀ ≤ F x y)
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hα_mem : ∀ k, α k ∈ Set.Ioc 0 1)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_not_summable : ¬ Summable α)
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hSol : (simpleBilevelSolSet Y F f x).Nonempty) :
    Tendsto (fun k ↦ Metric.infDist (bdaIter Y F f μ s_u s_l α β y₀ k x)
      (simpleBilevelSolSet Y F f x)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ F x (bdaIter Y F f μ s_u s_l α β y₀ k x))
      atTop (𝓝 (optimisticVal Y F f x)) :=
  ⟨simple_bilevel_convergence_dist hY hYconv hy₀ hFconv hFsmooth hFbdd hfconv hfsmooth
    hα_mem hα_zero hα_not_summable hβ_min hβ_mem hs_u hs_uL hs_l hs_lL hμ hSol,
   simple_bilevel_convergence_obj hY hYconv hy₀ hFconv hFsmooth hFbdd hfconv hfsmooth
    hα_mem hα_zero hα_not_summable hβ_min hβ_mem hs_u hs_uL hs_l hs_lL hμ hSol⟩

end Papers.arxiv_2102_07976
