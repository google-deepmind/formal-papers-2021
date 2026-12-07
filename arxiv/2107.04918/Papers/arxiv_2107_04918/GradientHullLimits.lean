module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2107_04918.DirectionallyLipschitz

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Outer Gradient Convex Hulls and Gradient Limits (`eq:ex1`, `eq:G`, `lem:osc G`)

Formalizes the first half of Section 2.4 (`eq:ex1` through Lemma `lem:osc G`, lines 884–973)
of Burke and Lin (`arXiv:2107.04918`):

1. **Discontinuous directionally Lipschitz model function (`eq:ex1`)**: `realCubeRoot` and
   `jumpCubeRootFun η` (`x^{1/3} - η` for `x ≤ 0`, `x^{1/3} + η` for `x > 0`), proved
   directionally Lipschitz at `0` for every `η ≥ 0` and continuous at `0` iff `η = 0`.
2. **Outer gradient convex hull (`eq:G`)**: `gradHull f Q δ x := cl(conv(∇f((x + δ B°) ∩ Q)))`.
3. **Limits of gradients (`lem:osc G`)**: `tendsto_mem_innerErealClarkeSubdiff_of_gradHull` and
   `tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2107_04918

/-! ### Cube-Root Jump Example (`eq:ex1`) -/

section CubeRootExample

/-- Odd real cube root `x ↦ x^{1/3}` defined on all of `ℝ`. -/
@[expose]
noncomputable def realCubeRoot (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

lemma realCubeRoot_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ realCubeRoot x := by
  simp only [realCubeRoot, hx, ↓reduceIte]
  exact Real.rpow_nonneg hx _

lemma realCubeRoot_neg_of_neg {x : ℝ} (hx : x < 0) : realCubeRoot x < 0 := by
  simp only [realCubeRoot, not_le.2 hx, ↓reduceIte, Left.neg_neg_iff]
  exact Real.rpow_pos_of_pos (neg_pos.2 hx) _

lemma realCubeRoot_zero : realCubeRoot 0 = 0 := by
  simp [realCubeRoot]

lemma realCubeRoot_monotone : Monotone realCubeRoot := by
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · have hb : 0 ≤ b := ha.trans hab
    simp only [realCubeRoot, ha, hb, ↓reduceIte]
    exact Real.rpow_le_rpow ha hab (by norm_num)
  · rcases le_or_gt 0 b with hb | hb
    · exact (realCubeRoot_neg_of_neg ha).le.trans (realCubeRoot_nonneg hb)
    · simp only [realCubeRoot, not_le.2 ha, not_le.2 hb, ↓reduceIte, neg_le_neg_iff]
      exact Real.rpow_le_rpow (neg_nonneg.2 hb.le) (neg_le_neg hab) (by norm_num)

lemma realCubeRoot_continuous : Continuous realCubeRoot := by
  have h1 : Continuous (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) :=
    Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h2 : Continuous (fun x : ℝ ↦ -((-x) ^ ((1 : ℝ) / 3))) :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp continuous_neg).neg
  have hmatch : ∀ x : ℝ, (0 : ℝ) = id x →
      x ^ ((1 : ℝ) / 3) = -((-x) ^ ((1 : ℝ) / 3)) := by
    intro x hx
    have hx0 : x = 0 := hx.symm
    simp [hx0]
  exact Continuous.if_le h1 h2 continuous_const continuous_id hmatch

/-- Burke–Lin Equation `(8)`: for `η ≥ 0`, `f(x) = x^{1/3} - η` for `x ≤ 0`
and `f(x) = x^{1/3} + η` for `x > 0`. -/
@[expose]
noncomputable def jumpCubeRootFun (η : ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then realCubeRoot x - η else realCubeRoot x + η

/-- For every `η ≥ 0`, `jumpCubeRootFun η` is directionally Lipschitz at `x̄ = 0` (in direction
`u = -1` with upper slope bound `M = 0`). -/
theorem jumpCubeRootFun_directionallyLipschitzAt_zero {η : ℝ} (_hη : 0 ≤ η) :
    IsDirectionallyLipschitzAt (fun x : ℝ ↦ (jumpCubeRootFun η x : EReal)) 0 := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, -1, 1 / 2, 0,
    by norm_num, by norm_num, ?_⟩
  intro v z t hv _ _ _ _ ht
  rw [Metric.mem_ball, Real.dist_eq] at hv
  have hv_neg : v < 0 := by linarith [(abs_lt.1 hv).2]
  have hstep_le : z + t * v ≤ z := by nlinarith [ht.1]
  have hcube : realCubeRoot (z + t * v) ≤ realCubeRoot z := realCubeRoot_monotone hstep_le
  have hval : jumpCubeRootFun η (z + t * v) ≤ jumpCubeRootFun η z := by
    dsimp [jumpCubeRootFun]
    split_ifs with h1 h2 h2
    · linarith
    · linarith
    · exfalso; linarith
    · linarith
  simp only [EReal.toReal_coe, smul_eq_mul, mul_zero, add_zero]
  exact EReal.coe_le_coe_iff.2 hval

/-- `jumpCubeRootFun η` is continuous at `x̄ = 0` if and only if `η = 0`. -/
theorem continuousAt_jumpCubeRootFun_zero_iff (η : ℝ) :
    ContinuousAt (jumpCubeRootFun η) 0 ↔ η = 0 := by
  refine ⟨fun hcont ↦ ?_, ?_⟩
  · have h0 : jumpCubeRootFun η 0 = -η := by simp [jumpCubeRootFun, realCubeRoot_zero]
    have hlim_right : Tendsto (jumpCubeRootFun η) (𝓝[>] 0) (𝓝 η) := by
      have hcongr : jumpCubeRootFun η =ᶠ[𝓝[>] 0] fun x ↦ realCubeRoot x + η := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [jumpCubeRootFun, not_le.2 hx]
      rw [tendsto_congr' hcongr]
      simpa [realCubeRoot_zero] using
        ((realCubeRoot_continuous.tendsto 0).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    have hlim0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [h0] at hlim0
    have heq : η = -η := tendsto_nhds_unique hlim_right hlim0
    linarith
  · rintro rfl
    have heq : jumpCubeRootFun 0 = realCubeRoot := by
      ext x; simp [jumpCubeRootFun]
    rw [heq]
    exact realCubeRoot_continuous.continuousAt

end CubeRootExample

/-! ### General Sequence and Convexity Helpers -/

section Helpers

lemma isLocallyLowerSemicontinuousAt_coe_of_continuousOn
    {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {V : Set E} {x : E} (hV_open : IsOpen V) (hxV : x ∈ V)
    (hf_cont : ContinuousOn f V) :
    VariationalAnalysis.IsLocallyLowerSemicontinuousAt (fun z ↦ (f z : EReal)) x := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hV_open x hxV
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, r / 2, half_pos hr, fun α _ ↦ ?_⟩
  have hcl_ball : IsClosed (Metric.closedBall x (r / 2)) := Metric.isClosed_closedBall
  have hsub : Metric.closedBall x (r / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub
  have hcont_on : ContinuousOn f (Metric.closedBall x (r / 2)) := hf_cont.mono hsub
  have heq : {v : E | ‖v - x‖ ≤ r / 2 ∧ ((f v : EReal) ≤ (α : EReal))} =
      {v ∈ Metric.closedBall x (r / 2) | f v ≤ α} := by
    ext v; simp [Metric.mem_closedBall, dist_eq_norm, EReal.coe_le_coe_iff]
  rw [heq]
  exact hcont_on.preimage_isClosed_of_isClosed hcl_ball isClosed_Iic

lemma isCone_innerHorizonSubdiff_of_lsc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H}
    (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x) :
    IsCone (VariationalAnalysis.innerHorizonSubdiff f x) := by
  have h0 : (0 : H) ∈ VariationalAnalysis.innerHorizonSubdiff f x := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero,
      ← VariationalAnalysis.mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf]
    refine ⟨fun _ ↦ (x, (f x).toReal), fun _ ↦ 0, fun _ ↦ ⟨?_,
      fun _ hε ↦ Eventually.of_forall fun _ ↦ by simp only [zero_apply]; positivity⟩,
      tendsto_const_nhds, tendsto_const_nhds⟩
    exact le_of_eq (EReal.coe_toReal hf.ne_top hf.ne_bot).symm
  refine ⟨h0, fun w hw c hc ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa using h0
  · rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_smul]
    exact VariationalAnalysis.smul_mem_horizonSubdiff hpos hw

lemma isCone_convexHull_of_isCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : IsCone K) : IsCone (convexHull ℝ K) := by
  refine ⟨subset_convexHull ℝ K hK.1, fun x hx t ht ↦ ?_⟩
  rw [mem_convexHull_iff_exists_fintype] at hx ⊢
  obtain ⟨ι, _, w, y, hw_nn, hw_sum, hyK, rfl⟩ := hx
  refine ⟨ι, inferInstance, w, fun i ↦ t • y i, hw_nn, hw_sum,
    fun i ↦ hK.2 (y i) (hyK i) t ht, ?_⟩
  simp_rw [smul_comm (w _) t (y _), ← Finset.smul_sum]

lemma exists_caratheodory_combo
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} {v : H} (hv : v ∈ convexHull ℝ S) :
    ∃ (w : Fin (Module.finrank ℝ H + 1) → ℝ) (y : Fin (Module.finrank ℝ H + 1) → H),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, y i ∈ S) ∧ ∑ i, w i • y i = v := by
  let d := Module.finrank ℝ H
  obtain ⟨ι, _, z, w, hzS, haff, hw_pos, hw_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hw_sum
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin]
    exact haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Function.extend g w 0, Function.extend g z (fun _ ↦ z i₀),
    fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact (hw_pos i).le
    · rw [Function.extend_apply' _ _ _ hj]; rfl
  · rw [← hw_sum]
    exact (Fintype.sum_of_injective g g.injective w (Function.extend g w 0)
      (fun j hj ↦ Function.extend_apply' w (0 : Fin (d + 1) → ℝ) j hj)
      fun i ↦ (g.injective.extend_apply w 0 i).symm).symm
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact hzS (mem_range_self i)
    · rw [Function.extend_apply' _ _ _ hj]; exact hzS (mem_range_self i₀)
  · rw [← hcomb]
    exact (Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
      (fun j ↦ Function.extend g w 0 j • Function.extend g z (fun _ ↦ z i₀) j)
      (fun j hj ↦ by simp [Function.extend_apply' w (0 : Fin (d + 1) → ℝ) j hj])
      fun i ↦ by simp [g.injective.extend_apply]).symm

lemma exists_strictMono_subseq_of_frequently {p : ℕ → Prop} (hp : ∃ᶠ k in atTop, p k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, p (φ k) := by
  have hex : ∀ N : ℕ, ∃ n ≥ N, p n := Filter.frequently_atTop.1 hp
  choose next hnext_ge hnext_p using hex
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnext_ge (φ k + 1)), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_p 0
  | succ k' => exact hnext_p (φ k' + 1)

lemma exists_unbounded_subseq {E : Type*} [NormedAddCommGroup E] (z : ℕ → E)
    (hunbdd : ¬ Bornology.IsBounded (range z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 0 < ‖z (φ k)‖) ∧
      Tendsto (fun k ↦ ‖z (φ k)‖) atTop atTop := by
  have hstep : ∀ N : ℕ, ∃ n > N, ((N : ℝ) + 1) < ‖z n‖ := by
    intro N
    by_contra hall
    push Not at hall
    apply hunbdd
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max ((N : ℝ) + 1) (∑ i ∈ Finset.range (N + 1), ‖z i‖), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ≤ N
    · exact (Finset.single_le_sum (f := fun i ↦ ‖z i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · exact (hall n (Nat.lt_of_not_ge hn)).trans (le_max_left _ _)
  choose next hnext_gt hnext_norm using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k)
  refine ⟨φ, hφ_mono, fun k ↦ ?_, tendsto_atTop_atTop.2 fun b ↦ ?_⟩
  · cases k with
    | zero => change 0 < ‖z (next 0)‖; linarith [hnext_norm 0]
    | succ k' =>
      change 0 < ‖z (next (φ k'))‖
      linarith [Nat.cast_nonneg (α := ℝ) (φ k'), hnext_norm (φ k')]
  · obtain ⟨M, _⟩ := exists_nat_gt b
    refine ⟨M + 1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ k' =>
      have h1 : (Nat.cast (φ k') : ℝ) + 1 < ‖z (φ (k' + 1))‖ := hnext_norm (φ k')
      have hk'_cast : (M : ℝ) ≤ (Nat.cast (φ k') : ℝ) :=
        Nat.cast_le.2 (le_trans (Nat.le_of_lt_succ hk) (hφ_mono.id_le k'))
      linarith

lemma tendsto_finset_sum_nhds_local {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma sum_mem_cone_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hconv : Convex ℝ K) (hcone : IsCone K)
    {ι : Type*} (s : Finset ι) {x : ι → E} (hx : ∀ i ∈ s, x i ∈ K) :
    ∑ i ∈ s, x i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hcone.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have haK : (2 : ℝ) • x a ∈ K :=
      hcone.2 (x a) (hx a (Finset.mem_insert_self a s)) 2 (by norm_num)
    have hsK : (2 : ℝ) • ∑ i ∈ s, x i ∈ K :=
      hcone.2 _ (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)) 2 (by norm_num)
    have hcomb := hconv haK hsK (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert hcomb using 1
    module

end Helpers

/-! ### Outer Gradient Convex Hull (`eq:G`) and Gradient Limits (`lem:osc G`) -/

section GradientHull

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Burke–Lin Equation `(9)`: the closed convex hull of gradients of `f` over
`(x + δ B°) ∩ Q`. -/
@[expose]
noncomputable def gradHull (f : H → ℝ) (Q : Set H) (δ : ℝ) (x : H) : Set H :=
  closure (convexHull ℝ ((gradient f) '' (Metric.ball x δ ∩ Q)))

lemma gradHull_def (f : H → ℝ) (Q : Set H) (δ : ℝ) (x : H) :
    gradHull f Q δ x = closure (convexHull ℝ ((gradient f) '' (Metric.ball x δ ∩ Q))) := rfl

lemma isClosed_gradHull (f : H → ℝ) (Q : Set H) (δ : ℝ) (x : H) :
    IsClosed (gradHull f Q δ x) :=
  isClosed_closure

lemma convex_gradHull (f : H → ℝ) (Q : Set H) (δ : ℝ) (x : H) :
    Convex ℝ (gradHull f Q δ x) :=
  (convex_convexHull ℝ _).closure

lemma gradHull_subset_of_ball_subset (f : H → ℝ) (Q : Set H) {x₁ x₂ : H} {δ₁ δ₂ : ℝ}
    (hsub : Metric.ball x₁ δ₁ ⊆ Metric.ball x₂ δ₂) :
    gradHull f Q δ₁ x₁ ⊆ gradHull f Q δ₂ x₂ :=
  closure_mono (convexHull_mono (image_mono (inter_subset_inter_left Q hsub)))

lemma gradHull_mono_radius (f : H → ℝ) (Q : Set H) (x : H) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    gradHull f Q δ₁ x ⊆ gradHull f Q δ₂ x :=
  gradHull_subset_of_ball_subset f Q (Metric.ball_subset_ball hδ)

lemma gradient_mem_gradHull (f : H → ℝ) (Q : Set H) {δ : ℝ} {x y : H}
    (hy_ball : y ∈ Metric.ball x δ) (hy_Q : y ∈ Q) :
    gradient f y ∈ gradHull f Q δ x :=
  subset_closure (subset_convexHull ℝ _ ⟨y, ⟨hy_ball, hy_Q⟩, rfl⟩)

private lemma gradient_mem_innerFrechetSubdiff_coe {f : H → ℝ} {y : H}
    (hf : DifferentiableAt ℝ f y) :
    gradient f y ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) y := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  have hgrad := Asymptotics.isLittleO_iff.1 hf.hasGradientAt.hasFDerivAt.isLittleO
  intro c hc
  filter_upwards [hgrad hc] with z hz
  rw [Real.norm_eq_abs] at hz
  change |f z - f y - ⟪gradient f y, z - y⟫_ℝ| ≤ c * ‖z - y‖ at hz
  simp only [EReal.coe_sub, EReal.toReal_coe, innerSL_apply_apply]
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hsub := neg_le_abs (f z - f y - ⟪gradient f y, z - y⟫_ℝ)
  linarith

lemma mem_innerHorizonSubdiff_of_gradient_tendsto
    {f : H → ℝ} {V Q : Set H} {xbar v : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y)
    {y : ℕ → H} {t : ℕ → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hy_Q : ∀ k, y k ∈ Q) (hy_lim : Tendsto y atTop (𝓝 xbar))
    (htg_lim : Tendsto (fun k ↦ t k • gradient f (y k)) atTop (𝓝 v)) :
    v ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar := by
  have hf_at : ContinuousAt f xbar := hf_cont.continuousAt (hV_open.mem_nhds hxbar_V)
  rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, VariationalAnalysis.mem_horizonSubdiff_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, y,
    fun k ↦ innerSL ℝ (gradient f (y k)), t, ht_pos, ht_lim,
    fun k ↦ VariationalAnalysis.mem_innerFrechetSubdiff_iff.1
      (gradient_mem_innerFrechetSubdiff_coe (hQ_diff _ (hy_Q k))),
    hy_lim, by simpa [Function.comp_def] using hf_at.tendsto.comp hy_lim, ?_⟩
  have heq : (fun k ↦ t k • innerSL ℝ (gradient f (y k))) =
      fun k ↦ innerSL ℝ (t k • gradient f (y k)) := by
    ext k w; simp [innerSL_apply_apply]
  rw [heq]
  exact ((innerSL ℝ).continuous.tendsto v).comp htg_lim

omit [CompleteSpace H] in
private lemma innerErealClarkeSubdiff_add_horizon_subset [FiniteDimensional ℝ H]
    {f : H → EReal} {x g v : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff f x))
    (hg : g ∈ VariationalAnalysis.innerErealClarkeSubdiff f x)
    (hv : v ∈ innerErealClarkeHorizonSubdiff f x) :
    g + v ∈ VariationalAnalysis.innerErealClarkeSubdiff f x := by
  rw [innerErealClarkeSubdiff_eq_convexHull_add_of_isPointedCone hf hpt] at hg ⊢
  rw [innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone hf hpt] at hv
  obtain ⟨g₀, hg₀, v₁, hv₁, rfl⟩ := hg
  have hv_sum : v₁ + v ∈ convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x) := by
    have hcone := isCone_convexHull_of_isCone (isCone_innerHorizonSubdiff_of_lsc hf)
    have hconv := convex_convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x)
    have hcomb := hconv (hcone.2 v₁ hv₁ 2 (by norm_num)) (hcone.2 v hv 2 (by norm_num))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert hcomb using 1
    module
  exact ⟨g₀, hg₀, v₁ + v, hv_sum, (add_assoc g₀ v₁ v).symm⟩

/-- **Lemma `lem:osc G` (a)** (Limits of Gradients): if `∂^∞ f(x̄)` is pointed, `f` is continuous
on an open neighborhood `V` of `x̄` and differentiable on `Q ⊆ V`, and `w^k ∈ G_{δ_k}(x^k)` with
`x^k → x̄`, `δ_k ↓ 0`, and `w^k → w̄`, then `w̄ ∈ ∂̄ f(x̄)`. -/
theorem tendsto_mem_innerErealClarkeSubdiff_of_gradHull [FiniteDimensional ℝ H]
    {f : H → ℝ} {V Q : Set H} {xbar wbar : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y)
    (hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))
    {x : ℕ → H} {δ : ℕ → ℝ} {w : ℕ → H}
    (hx_lim : Tendsto x atTop (𝓝 xbar))
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hw_mem : ∀ k, w k ∈ gradHull f Q (δ k) (x k))
    (hw_lim : Tendsto w atTop (𝓝 wbar)) :
    wbar ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar := by
  let d := Module.finrank ℝ H
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hf_at : ContinuousAt f xbar := hf_cont.continuousAt (hV_open.mem_nhds hxbar_V)
  have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt F xbar :=
    isLocallyLowerSemicontinuousAt_coe_of_continuousOn hV_open hxbar_V hf_cont
  have hex_approx : ∀ k : ℕ, ∃ w' ∈ convexHull ℝ ((gradient f) '' (Metric.ball (x k) (δ k) ∩ Q)),
      ‖w k - w'‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨w', hw'_mem, hw'_dist⟩ := Metric.mem_closure_iff.1 (hw_mem k)
      (1 / ((k : ℝ) + 1)) (by positivity)
    rw [dist_eq_norm] at hw'_dist
    exact ⟨w', hw'_mem, hw'_dist⟩
  choose w' hw'_conv hw'_dist using hex_approx
  have hw'_lim : Tendsto w' atTop (𝓝 wbar) := by
    have hdiff_lim : Tendsto (fun k ↦ w' k - w k) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa [norm_sub_rev] using (hw'_dist k).le
    have heq : w' = fun k ↦ (w' k - w k) + w k := by ext k; abel
    rw [heq]; simpa using hdiff_lim.add hw_lim
  have hcara : ∀ k : ℕ, ∃ (α : Fin (d + 1) → ℝ) (y : Fin (d + 1) → H),
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∀ i, y i ∈ Metric.ball (x k) (δ k) ∩ Q) ∧
      ∑ i, α i • gradient f (y i) = w' k := by
    intro k
    obtain ⟨α, g, hα_nn, hα_sum, hg_img, hcomb⟩ := exists_caratheodory_combo (hw'_conv k)
    choose y hy_mem hg_eq using hg_img
    exact ⟨α, y, hα_nn, hα_sum, hy_mem, by simpa [hg_eq] using hcomb⟩
  choose α y hα_nn hα_sum hy_mem hcomb using hcara
  have hy_lim (i : Fin (d + 1)) : Tendsto (fun k ↦ y k i) atTop (𝓝 xbar) := by
    have hdiff : Tendsto (fun k ↦ y k i - x k) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := δ) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hδ_lim)
      have hb := Metric.mem_ball.1 (hy_mem k i).1
      rw [dist_eq_norm] at hb
      simpa using hb.le
    have heq : (fun k ↦ y k i) = fun k ↦ (y k i - x k) + x k := by ext k; abel
    rw [heq]; simpa using hdiff.add hx_lim
  let Z : ℕ → Fin (d + 1) → H := fun k i ↦ α k i • gradient f (y k i)
  have hZ_bdd : Bornology.IsBounded (range Z) := by
    by_contra hunbdd
    obtain ⟨φ, hφ, hnorm_pos, hnorm_top⟩ := exists_unbounded_subseq Z hunbdd
    let u : ℕ → Fin (d + 1) → H := fun k i ↦ ‖Z (φ k)‖⁻¹ • Z (φ k) i
    have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : Fin (d + 1) → H) 1 := by
      intro k
      have hu_eq : u k = ‖Z (φ k)‖⁻¹ • Z (φ k) := rfl
      rw [Metric.mem_sphere, dist_zero_right, hu_eq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos k).le), inv_mul_cancel₀ (hnorm_pos k).ne']
    obtain ⟨ubar, hubar_sph, ψ, hψ, hu_lim⟩ :=
      (isCompact_sphere (0 : Fin (d + 1) → H) 1).tendsto_subseq hu_sph
    let ns : ℕ → ℕ := fun k ↦ φ (ψ k)
    have hns_top : Tendsto ns atTop atTop :=
      (StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ)
    have hinv_lim : Tendsto (fun k ↦ ‖Z (ns k)‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hnorm_top.comp (StrictMono.tendsto_atTop hψ))
    have hubar_hzn (i : Fin (d + 1)) :
        ubar i ∈ VariationalAnalysis.innerHorizonSubdiff F xbar := by
      by_cases hfreq0 : ∃ᶠ k in atTop, α (ns k) i = 0
      · obtain ⟨χ, hχ, hχ0⟩ := exists_strictMono_subseq_of_frequently hfreq0
        have hu_zero : ubar i = 0 := by
          have h1 : Tendsto (fun k ↦ u (ψ (χ k)) i) atTop (𝓝 (ubar i)) :=
            (((continuous_apply i).tendsto ubar).comp hu_lim).comp (StrictMono.tendsto_atTop hχ)
          have h2 : (fun k ↦ u (ψ (χ k)) i) = fun _ ↦ (0 : H) := by
            ext k; simp [u, Z, ns, hχ0 k]
          rw [h2] at h1
          exact tendsto_nhds_unique h1 tendsto_const_nhds
        rw [hu_zero]
        exact (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1
      · rw [Filter.not_frequently, eventually_atTop] at hfreq0
        obtain ⟨N, hN⟩ := hfreq0
        have hpos_shift : ∀ k, 0 < ‖Z (ns (k + N))‖⁻¹ * α (ns (k + N)) i := by
          intro k
          have hα_pos : 0 < α (ns (k + N)) i :=
            lt_of_le_of_ne (hα_nn _ _) (Ne.symm (hN (k + N) (Nat.le_add_left N k)))
          have hZ_pos : 0 < ‖Z (ns (k + N))‖ := by
            have := hnorm_pos (ψ (k + N)); simpa [ns] using this
          exact mul_pos (inv_pos.2 hZ_pos) hα_pos
        have hs_lim : Tendsto (fun k ↦ ‖Z (ns (k + N))‖⁻¹ * α (ns (k + N)) i) atTop (𝓝 0) := by
          refine squeeze_zero (g := fun k ↦ ‖Z (ns (k + N))‖⁻¹)
            (fun k ↦ (hpos_shift k).le) (fun k ↦ ?_)
            (hinv_lim.comp (tendsto_add_atTop_nat N))
          have hα_le1 : α (ns (k + N)) i ≤ 1 := by
            rw [← hα_sum (ns (k + N))]
            exact Finset.single_le_sum (fun j _ ↦ hα_nn _ j) (Finset.mem_univ i)
          calc ‖Z (ns (k + N))‖⁻¹ * α (ns (k + N)) i ≤ ‖Z (ns (k + N))‖⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hα_le1 (inv_nonneg.2 (norm_nonneg _))
            _ = ‖Z (ns (k + N))‖⁻¹ := mul_one _
        have htg_lim : Tendsto
            (fun k ↦ (‖Z (ns (k + N))‖⁻¹ * α (ns (k + N)) i) • gradient f (y (ns (k + N)) i))
            atTop (𝓝 (ubar i)) := by
          have heq : (fun k ↦ (‖Z (ns (k + N))‖⁻¹ * α (ns (k + N)) i) •
              gradient f (y (ns (k + N)) i)) = fun k ↦ u (ψ (k + N)) i := by
            ext k; simp [u, Z, ns, mul_smul]
          rw [heq]
          exact (((continuous_apply i).tendsto ubar).comp hu_lim).comp (tendsto_add_atTop_nat N)
        exact mem_innerHorizonSubdiff_of_gradient_tendsto hV_open hxbar_V hf_cont hQ_diff
          hpos_shift hs_lim (fun k ↦ (hy_mem (ns (k + N)) i).2)
          ((hy_lim i).comp (hns_top.comp (tendsto_add_atTop_nat N))) htg_lim
    have hubar_sum : ∑ i, ubar i = 0 := by
      have h1 : Tendsto (fun k ↦ ∑ i, u (ψ k) i) atTop (𝓝 (∑ i, ubar i)) :=
        tendsto_finset_sum_nhds_local Finset.univ fun i _ ↦
          ((continuous_apply i).tendsto ubar).comp hu_lim
      have h2 : Tendsto (fun k ↦ ‖Z (ns k)‖⁻¹ • w' (ns k)) atTop (𝓝 0) := by
        simpa [zero_smul] using hinv_lim.smul (hw'_lim.comp hns_top)
      have hcongr : (fun k ↦ ∑ i, u (ψ k) i) = fun k ↦ ‖Z (ns k)‖⁻¹ • w' (ns k) := by
        ext k; dsimp [u, Z, ns]; rw [← Finset.smul_sum, hcomb]
      rw [hcongr] at h1
      exact tendsto_nhds_unique h1 h2
    let pad : Fin (d + 2) → H := Fin.snoc ubar (0 : H)
    have hpad_mem (j : Fin (d + 2)) : pad j ∈ VariationalAnalysis.innerHorizonSubdiff F xbar :=
      Fin.lastCases (by dsimp [pad]; simp [(isCone_innerHorizonSubdiff_of_lsc hF_lsc).1])
        (fun i ↦ by dsimp [pad]; simp [hubar_hzn i]) j
    have hpad_sum : ∑ j, pad j = 0 := by
      rw [Fin.sum_univ_castSucc]; simpa [pad] using hubar_sum
    have hpad0 := (hpt.2 (d + 2) pad (by omega) hpad_mem).1 hpad_sum
    have hubar0 : ubar = 0 := funext fun i ↦ by
      have h1 := hpad0 i.castSucc; simpa [pad] using h1
    rw [hubar0, Metric.mem_sphere, dist_self] at hubar_sph
    norm_num at hubar_sph
  obtain ⟨zbar, _, φ, hφ, hz_lim⟩ :=
    (hZ_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
  have hα_mem_Icc (k : ℕ) : α (φ k) ∈ Set.pi univ (fun _ : Fin (d + 1) ↦ Icc (0 : ℝ) 1) := by
    intro i _
    refine ⟨hα_nn (φ k) i, ?_⟩
    rw [← hα_sum (φ k)]
    exact Finset.single_le_sum (fun j _ ↦ hα_nn (φ k) j) (Finset.mem_univ i)
  obtain ⟨αbar, _, ψ, hψ, hα_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin (d + 1) ↦ isCompact_Icc).tendsto_subseq hα_mem_Icc
  let ns : ℕ → ℕ := fun k ↦ φ (ψ k)
  have hns_top : Tendsto ns atTop atTop :=
    (StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ)
  have hαbar_nn (i : Fin (d + 1)) : 0 ≤ αbar i :=
    ge_of_tendsto' (((continuous_apply i).tendsto αbar).comp hα_lim) fun k ↦ hα_nn (ns k) i
  have hαbar_sum : ∑ i, αbar i = 1 := by
    have h1 : Tendsto (fun k ↦ ∑ i, α (ns k) i) atTop (𝓝 (∑ i, αbar i)) :=
      tendsto_finset_sum_nhds_local Finset.univ fun i _ ↦
        ((continuous_apply i).tendsto αbar).comp hα_lim
    have hcongr : (fun k ↦ ∑ i, α (ns k) i) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hα_sum (ns k)
    rw [hcongr] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ)))
  have hwbar_eq : ∑ i, zbar i = wbar := by
    have h1 : Tendsto (fun k ↦ ∑ i, Z (ns k) i) atTop (𝓝 (∑ i, zbar i)) :=
      tendsto_finset_sum_nhds_local Finset.univ fun i _ ↦
        ((continuous_apply i).tendsto zbar).comp (hz_lim.comp (StrictMono.tendsto_atTop hψ))
    have hcongr : (fun k ↦ ∑ i, Z (ns k) i) = fun k ↦ w' (ns k) := funext fun k ↦ hcomb (ns k)
    rw [hcongr] at h1
    exact tendsto_nhds_unique h1 (hw'_lim.comp hns_top)
  let Spos : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ 0 < αbar i)
  have hSpos_sum : ∑ i ∈ Spos, αbar i = 1 := by
    rw [← hαbar_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hαbar_nn i)
  have hpos_mem : ∀ i ∈ Spos, (αbar i)⁻¹ • zbar i ∈
      VariationalAnalysis.innerErealClarkeSubdiff F xbar := by
    intro i hi
    simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hαi_lim : Tendsto (fun k ↦ α (ns k) i) atTop (𝓝 (αbar i)) :=
      ((continuous_apply i).tendsto αbar).comp hα_lim
    have hzi_lim : Tendsto (fun k ↦ Z (ns k) i) atTop (𝓝 (zbar i)) :=
      ((continuous_apply i).tendsto zbar).comp (hz_lim.comp (StrictMono.tendsto_atTop hψ))
    have hev_pos : ∀ᶠ k in atTop, 0 < α (ns k) i := hαi_lim.eventually (Ioi_mem_nhds hi)
    have hgi_lim : Tendsto (fun k ↦ gradient f (y (ns k) i)) atTop (𝓝 ((αbar i)⁻¹ • zbar i)) := by
      have hlim := (hαi_lim.inv₀ hi.ne').smul hzi_lim
      refine hlim.congr' ?_
      filter_upwards [hev_pos] with k hk
      dsimp [Z]; rw [inv_smul_smul₀ hk.ne']
    have hlim_sub : (αbar i)⁻¹ • zbar i ∈ VariationalAnalysis.innerLimitingSubdiff F xbar := by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        VariationalAnalysis.mem_limitingSubdiff_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun k ↦ y (ns k) i,
        fun k ↦ innerSL ℝ (gradient f (y (ns k) i)),
        fun k ↦ VariationalAnalysis.mem_innerFrechetSubdiff_iff.1
          (gradient_mem_innerFrechetSubdiff_coe (hQ_diff _ (hy_mem (ns k) i).2)),
        (hy_lim i).comp hns_top,
        by simpa [F, Function.comp_def] using hf_at.tendsto.comp ((hy_lim i).comp hns_top),
        ((innerSL ℝ).continuous.tendsto _).comp hgi_lim⟩
    rw [innerErealClarkeSubdiff_eq_convexHull_add_of_isPointedCone hF_lsc hpt]
    simpa using add_mem_add (subset_convexHull ℝ _ hlim_sub)
      (subset_convexHull ℝ _ (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1)
  have hzero_mem : ∀ i ∉ Spos, zbar i ∈ innerErealClarkeHorizonSubdiff F xbar := by
    intro i hi
    simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have hα0 : αbar i = 0 := le_antisymm hi (hαbar_nn i)
    have hαi_lim : Tendsto (fun k ↦ α (ns k) i) atTop (𝓝 0) := by
      rw [← hα0]; exact ((continuous_apply i).tendsto αbar).comp hα_lim
    have hzi_lim : Tendsto (fun k ↦ Z (ns k) i) atTop (𝓝 (zbar i)) :=
      ((continuous_apply i).tendsto zbar).comp (hz_lim.comp (StrictMono.tendsto_atTop hψ))
    have hhzn : zbar i ∈ VariationalAnalysis.innerHorizonSubdiff F xbar := by
      by_cases hfreq0 : ∃ᶠ k in atTop, α (ns k) i = 0
      · obtain ⟨χ, hχ, hχ0⟩ := exists_strictMono_subseq_of_frequently hfreq0
        have hz0 : zbar i = 0 := by
          have h1 : Tendsto (fun k ↦ Z (ns (χ k)) i) atTop (𝓝 (zbar i)) :=
            hzi_lim.comp (StrictMono.tendsto_atTop hχ)
          have h2 : (fun k ↦ Z (ns (χ k)) i) = fun _ ↦ (0 : H) := by
            ext k; simp [Z, hχ0 k]
          rw [h2] at h1
          exact tendsto_nhds_unique h1 tendsto_const_nhds
        rw [hz0]
        exact (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1
      · rw [Filter.not_frequently, eventually_atTop] at hfreq0
        obtain ⟨N, hN⟩ := hfreq0
        have hpos_shift : ∀ k, 0 < α (ns (k + N)) i := fun k ↦
          lt_of_le_of_ne (hα_nn _ _) (Ne.symm (hN (k + N) (Nat.le_add_left N k)))
        exact mem_innerHorizonSubdiff_of_gradient_tendsto hV_open hxbar_V hf_cont hQ_diff
          hpos_shift (hαi_lim.comp (tendsto_add_atTop_nat N))
          (fun k ↦ (hy_mem (ns (k + N)) i).2)
          ((hy_lim i).comp (hns_top.comp (tendsto_add_atTop_nat N)))
          (hzi_lim.comp (tendsto_add_atTop_nat N))
    exact innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc hhzn
  have hsum_pos : ∑ i ∈ Spos, zbar i ∈ VariationalAnalysis.innerErealClarkeSubdiff F xbar := by
    have heq : ∑ i ∈ Spos, zbar i = ∑ i ∈ Spos, αbar i • ((αbar i)⁻¹ • zbar i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [smul_inv_smul₀ hi.ne']
    rw [heq]
    exact (VariationalAnalysis.convex_innerErealClarkeSubdiff F xbar).sum_mem
      (fun i _ ↦ hαbar_nn i) hSpos_sum hpos_mem
  have hsum_zero : ∑ i ∈ Finset.univ \ Spos, zbar i ∈ innerErealClarkeHorizonSubdiff F xbar :=
    sum_mem_cone_of_convex (convex_innerErealClarkeHorizonSubdiff F xbar)
      (isCone_innerErealClarkeHorizonSubdiff_of_nonempty
        ⟨0, innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc
          (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1⟩)
      _ fun i hi ↦ hzero_mem i (Finset.mem_sdiff.1 hi).2
  have hsplit : wbar = (∑ i ∈ Spos, zbar i) + (∑ i ∈ Finset.univ \ Spos, zbar i) := by
    rw [← hwbar_eq, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  rw [hsplit]
  exact innerErealClarkeSubdiff_add_horizon_subset hF_lsc hpt hsum_pos hsum_zero

lemma tendsto_horizonSubdiff_of_scaled_caratheodory [FiniteDimensional ℝ H]
    {f : H → ℝ} {V Q : Set H} {xbar vbar : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y)
    (hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))
    {t : ℕ → ℝ} {α : ℕ → Fin (Module.finrank ℝ H + 1) → ℝ}
    {y : ℕ → Fin (Module.finrank ℝ H + 1) → H} {v : ℕ → H} {err : ℕ → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hα_nn : ∀ k i, 0 ≤ α k i) (hα_sum : ∀ k, ∑ i, α k i = 1)
    (hy_Q : ∀ k i, y k i ∈ Q) (hy_lim : ∀ i, Tendsto (fun k ↦ y k i) atTop (𝓝 xbar))
    (herr_lim : Tendsto err atTop (𝓝 0))
    (hv_approx : ∀ k, ‖v k - t k • ∑ i, α k i • gradient f (y k i)‖ ≤ err k)
    (hv_lim : Tendsto v atTop (𝓝 vbar)) :
    vbar ∈ innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar := by
  let d := Module.finrank ℝ H
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt F xbar :=
    isLocallyLowerSemicontinuousAt_coe_of_continuousOn hV_open hxbar_V hf_cont
  let W : ℕ → Fin (d + 1) → H := fun k i ↦ (t k * α k i) • gradient f (y k i)
  have hW_sum (k : ℕ) : ∑ i, W k i = t k • ∑ i, α k i • gradient f (y k i) := by
    dsimp [W]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul]
  have hW_bdd : Bornology.IsBounded (range W) := by
    by_contra hunbdd
    obtain ⟨φ, hφ, hnorm_pos, hnorm_top⟩ := exists_unbounded_subseq W hunbdd
    let u : ℕ → Fin (d + 1) → H := fun k i ↦ ‖W (φ k)‖⁻¹ • W (φ k) i
    have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : Fin (d + 1) → H) 1 := by
      intro k
      have hu_eq : u k = ‖W (φ k)‖⁻¹ • W (φ k) := rfl
      rw [Metric.mem_sphere, dist_zero_right, hu_eq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos k).le), inv_mul_cancel₀ (hnorm_pos k).ne']
    obtain ⟨ubar, hubar_sph, ψ, hψ, hu_lim⟩ :=
      (isCompact_sphere (0 : Fin (d + 1) → H) 1).tendsto_subseq hu_sph
    let ns : ℕ → ℕ := fun k ↦ φ (ψ k)
    have hns_top : Tendsto ns atTop atTop :=
      (StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ)
    have hinv_lim : Tendsto (fun k ↦ ‖W (ns k)‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hnorm_top.comp (StrictMono.tendsto_atTop hψ))
    have ht_ns_lim : Tendsto (fun k ↦ t (ns k)) atTop (𝓝 0) := ht_lim.comp hns_top
    have hubar_hzn (i : Fin (d + 1)) :
        ubar i ∈ VariationalAnalysis.innerHorizonSubdiff F xbar := by
      by_cases hfreq0 : ∃ᶠ k in atTop, α (ns k) i = 0
      · obtain ⟨χ, hχ, hχ0⟩ := exists_strictMono_subseq_of_frequently hfreq0
        have hu_zero : ubar i = 0 := by
          have h1 : Tendsto (fun k ↦ u (ψ (χ k)) i) atTop (𝓝 (ubar i)) :=
            (((continuous_apply i).tendsto ubar).comp hu_lim).comp (StrictMono.tendsto_atTop hχ)
          have h2 : (fun k ↦ u (ψ (χ k)) i) = fun _ ↦ (0 : H) := by
            ext k; simp [u, W, ns, hχ0 k]
          rw [h2] at h1
          exact tendsto_nhds_unique h1 tendsto_const_nhds
        rw [hu_zero]
        exact (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1
      · rw [Filter.not_frequently, eventually_atTop] at hfreq0
        obtain ⟨N, hN⟩ := hfreq0
        have hpos_shift : ∀ k, 0 < ‖W (ns (k + N))‖⁻¹ * (t (ns (k + N)) * α (ns (k + N)) i) := by
          intro k
          have hα_pos : 0 < α (ns (k + N)) i :=
            lt_of_le_of_ne (hα_nn _ _) (Ne.symm (hN (k + N) (Nat.le_add_left N k)))
          have hW_pos : 0 < ‖W (ns (k + N))‖ := by
            have := hnorm_pos (ψ (k + N)); simpa [ns] using this
          exact mul_pos (inv_pos.2 hW_pos) (mul_pos (ht_pos _) hα_pos)
        have hprod_lim : Tendsto (fun k ↦ ‖W (ns (k + N))‖⁻¹ * t (ns (k + N))) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (hinv_lim.mul ht_ns_lim).comp (tendsto_add_atTop_nat N)
        have hs_lim : Tendsto
            (fun k ↦ ‖W (ns (k + N))‖⁻¹ * (t (ns (k + N)) * α (ns (k + N)) i)) atTop (𝓝 0) := by
          refine squeeze_zero (g := fun k ↦ ‖W (ns (k + N))‖⁻¹ * t (ns (k + N)))
            (fun k ↦ (hpos_shift k).le) (fun k ↦ ?_) hprod_lim
          have hα_le1 : α (ns (k + N)) i ≤ 1 := by
            rw [← hα_sum (ns (k + N))]
            exact Finset.single_le_sum (fun j _ ↦ hα_nn _ j) (Finset.mem_univ i)
          have hta_le : t (ns (k + N)) * α (ns (k + N)) i ≤ t (ns (k + N)) := by
            calc t (ns (k + N)) * α (ns (k + N)) i ≤ t (ns (k + N)) * 1 :=
                  mul_le_mul_of_nonneg_left hα_le1 (ht_pos _).le
              _ = t (ns (k + N)) := mul_one _
          exact mul_le_mul_of_nonneg_left hta_le (inv_nonneg.2 (norm_nonneg _))
        have htg_lim : Tendsto
            (fun k ↦ (‖W (ns (k + N))‖⁻¹ * (t (ns (k + N)) * α (ns (k + N)) i)) •
              gradient f (y (ns (k + N)) i)) atTop (𝓝 (ubar i)) := by
          have heq : (fun k ↦ (‖W (ns (k + N))‖⁻¹ * (t (ns (k + N)) * α (ns (k + N)) i)) •
              gradient f (y (ns (k + N)) i)) = fun k ↦ u (ψ (k + N)) i := by
            ext k; simp [u, W, ns, mul_smul]
          rw [heq]
          exact (((continuous_apply i).tendsto ubar).comp hu_lim).comp (tendsto_add_atTop_nat N)
        exact mem_innerHorizonSubdiff_of_gradient_tendsto hV_open hxbar_V hf_cont hQ_diff
          hpos_shift hs_lim (fun k ↦ hy_Q (ns (k + N)) i)
          ((hy_lim i).comp (hns_top.comp (tendsto_add_atTop_nat N))) htg_lim
    have hdiff_lim :
        Tendsto (fun k ↦ ‖W (ns k)‖⁻¹ • (∑ i, W (ns k) i - v (ns k))) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun k : ℕ ↦ ‖W (ns k)‖⁻¹ * err (ns k))
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa using hinv_lim.mul (herr_lim.comp hns_top)))
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        hW_sum (ns k), norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hv_approx (ns k)) (inv_nonneg.2 (norm_nonneg _))
    have hv_scaled_lim : Tendsto (fun k ↦ ‖W (ns k)‖⁻¹ • v (ns k)) atTop (𝓝 0) := by
      simpa [zero_smul] using hinv_lim.smul (hv_lim.comp hns_top)
    have hubar_sum : ∑ i, ubar i = 0 := by
      have h1 : Tendsto (fun k ↦ ∑ i, u (ψ k) i) atTop (𝓝 (∑ i, ubar i)) :=
        tendsto_finset_sum_nhds_local Finset.univ fun i _ ↦
          ((continuous_apply i).tendsto ubar).comp hu_lim
      have hcongr : (fun k ↦ ∑ i, u (ψ k) i) =
          fun k ↦ ‖W (ns k)‖⁻¹ • (∑ i, W (ns k) i - v (ns k)) + ‖W (ns k)‖⁻¹ • v (ns k) := by
        ext k; dsimp [u, ns]; rw [← Finset.smul_sum, ← smul_add, sub_add_cancel]
      rw [hcongr] at h1
      simpa using tendsto_nhds_unique h1 (hdiff_lim.add hv_scaled_lim)
    let pad : Fin (d + 2) → H := Fin.snoc ubar (0 : H)
    have hpad_mem (j : Fin (d + 2)) : pad j ∈ VariationalAnalysis.innerHorizonSubdiff F xbar :=
      Fin.lastCases (by dsimp [pad]; simp [(isCone_innerHorizonSubdiff_of_lsc hF_lsc).1])
        (fun i ↦ by dsimp [pad]; simp [hubar_hzn i]) j
    have hpad_sum : ∑ j, pad j = 0 := by
      rw [Fin.sum_univ_castSucc]; simpa [pad] using hubar_sum
    have hpad0 := (hpt.2 (d + 2) pad (by omega) hpad_mem).1 hpad_sum
    have hubar0 : ubar = 0 := funext fun i ↦ by
      have h1 := hpad0 i.castSucc; simpa [pad] using h1
    rw [hubar0, Metric.mem_sphere, dist_self] at hubar_sph
    norm_num at hubar_sph
  obtain ⟨wbar, _, φ, hφ, hw_lim⟩ :=
    (hW_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
  have hφ_top : Tendsto φ atTop atTop := StrictMono.tendsto_atTop hφ
  have ht_φ_lim : Tendsto (fun k ↦ t (φ k)) atTop (𝓝 0) := ht_lim.comp hφ_top
  have hwbar_hzn (i : Fin (d + 1)) :
      wbar i ∈ VariationalAnalysis.innerHorizonSubdiff F xbar := by
    by_cases hfreq0 : ∃ᶠ k in atTop, α (φ k) i = 0
    · obtain ⟨χ, hχ, hχ0⟩ := exists_strictMono_subseq_of_frequently hfreq0
      have hw_zero : wbar i = 0 := by
        have h1 : Tendsto (fun k ↦ W (φ (χ k)) i) atTop (𝓝 (wbar i)) :=
          (((continuous_apply i).tendsto wbar).comp hw_lim).comp (StrictMono.tendsto_atTop hχ)
        have h2 : (fun k ↦ W (φ (χ k)) i) = fun _ ↦ (0 : H) := by
          ext k; simp [W, hχ0 k]
        rw [h2] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      rw [hw_zero]
      exact (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1
    · rw [Filter.not_frequently, eventually_atTop] at hfreq0
      obtain ⟨N, hN⟩ := hfreq0
      have hpos_shift : ∀ k, 0 < t (φ (k + N)) * α (φ (k + N)) i := fun k ↦
        mul_pos (ht_pos _) (lt_of_le_of_ne (hα_nn _ _) (Ne.symm (hN (k + N) (Nat.le_add_left N k))))
      have hs_lim : Tendsto (fun k ↦ t (φ (k + N)) * α (φ (k + N)) i) atTop (𝓝 0) := by
        refine squeeze_zero (g := fun k ↦ t (φ (k + N))) (fun k ↦ (hpos_shift k).le)
          (fun k ↦ ?_) (ht_φ_lim.comp (tendsto_add_atTop_nat N))
        have hα_le1 : α (φ (k + N)) i ≤ 1 := by
          rw [← hα_sum (φ (k + N))]
          exact Finset.single_le_sum (fun j _ ↦ hα_nn _ j) (Finset.mem_univ i)
        calc t (φ (k + N)) * α (φ (k + N)) i ≤ t (φ (k + N)) * 1 :=
              mul_le_mul_of_nonneg_left hα_le1 (ht_pos _).le
          _ = t (φ (k + N)) := mul_one _
      have htg_lim : Tendsto
          (fun k ↦ (t (φ (k + N)) * α (φ (k + N)) i) • gradient f (y (φ (k + N)) i))
          atTop (𝓝 (wbar i)) :=
        (((continuous_apply i).tendsto wbar).comp hw_lim).comp (tendsto_add_atTop_nat N)
      exact mem_innerHorizonSubdiff_of_gradient_tendsto hV_open hxbar_V hf_cont hQ_diff
        hpos_shift hs_lim (fun k ↦ hy_Q (φ (k + N)) i)
        ((hy_lim i).comp (hφ_top.comp (tendsto_add_atTop_nat N))) htg_lim
  have hvbar_eq : ∑ i, wbar i = vbar := by
    have h1 : Tendsto (fun k ↦ ∑ i, W (φ k) i) atTop (𝓝 (∑ i, wbar i)) :=
      tendsto_finset_sum_nhds_local Finset.univ fun i _ ↦
        ((continuous_apply i).tendsto wbar).comp hw_lim
    have h2 : Tendsto (fun k ↦ ∑ i, W (φ k) i - v (φ k)) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun k : ℕ ↦ err (φ k)) (fun _ ↦ norm_nonneg _)
          (fun k ↦ by rw [sub_zero, hW_sum, norm_sub_rev]; exact hv_approx (φ k))
          (herr_lim.comp hφ_top))
    have h3 : Tendsto (fun k ↦ ∑ i, W (φ k) i) atTop (𝓝 vbar) := by
      have heq : (fun k ↦ ∑ i, W (φ k) i) = fun k ↦ (∑ i, W (φ k) i - v (φ k)) + v (φ k) := by
        ext k; abel
      rw [heq]; simpa using h2.add (hv_lim.comp hφ_top)
    exact tendsto_nhds_unique h1 h3
  rw [← hvbar_eq]
  exact sum_mem_cone_of_convex (convex_innerErealClarkeHorizonSubdiff F xbar)
    (isCone_innerErealClarkeHorizonSubdiff_of_nonempty
      ⟨0, innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc
        (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1⟩)
    Finset.univ fun i _ ↦ innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc
      (hwbar_hzn i)

/-- **Lemma `lem:osc G` (b)** (Limits of Horizon Directions of Gradients): if `∂^∞ f(x̄)` is
pointed, `f` is continuous on an open neighborhood `V` of `x̄` and differentiable on `Q ⊆ V`, and
`v^k ∈ G_{δ_k}(x^k)^∞` with `x^k → x̄`, `δ_k ↓ 0`, and `v^k → v̄`, then `v̄ ∈ ∂̄^∞ f(x̄)`. -/
theorem tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull
    [FiniteDimensional ℝ H] {f : H → ℝ} {V Q : Set H} {xbar vbar : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y)
    (hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))
    {x : ℕ → H} {δ : ℕ → ℝ} {v : ℕ → H}
    (hx_lim : Tendsto x atTop (𝓝 xbar))
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hv_mem : ∀ k, v k ∈ horizonCone (gradHull f Q (δ k) (x k)))
    (hv_lim : Tendsto v atTop (𝓝 vbar)) :
    vbar ∈ innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar := by
  let d := Module.finrank ℝ H
  have happrox : ∀ k : ℕ, ∃ (t : ℝ) (α : Fin (d + 1) → ℝ) (y : Fin (d + 1) → H),
      0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∀ i, y i ∈ Metric.ball (x k) (δ k) ∩ Q) ∧
      ‖v k - t • ∑ i, α i • gradient f (y i)‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨u, s, hu_mem, hs_pos, hs_lim, hsu_lim⟩ :=
      mem_horizonCone_iff_exists_seq.1 (hv_mem k)
    have h1k_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev : ∀ᶠ j in atTop, s j < 1 / ((k : ℝ) + 1) ∧
        dist (s j • u j) (v k) < (1 / ((k : ℝ) + 1)) / 2 :=
      (hs_lim.eventually (Iio_mem_nhds h1k_pos)).and
        (hsu_lim.eventually (Metric.ball_mem_nhds (v k) (half_pos h1k_pos)))
    obtain ⟨j, hsj_lt, hsu_dist⟩ := hev.exists
    rw [dist_eq_norm] at hsu_dist
    have hsj_pos : 0 < s j := hs_pos j
    obtain ⟨u', hu'_conv, hu'_dist⟩ := Metric.mem_closure_iff.1 (hu_mem j)
      ((1 / ((k : ℝ) + 1)) / (2 * s j)) (by positivity)
    rw [dist_eq_norm] at hu'_dist
    obtain ⟨α, g, hα_nn, hα_sum, hg_img, hcomb⟩ := exists_caratheodory_combo hu'_conv
    choose y hy_mem hg_eq using hg_img
    refine ⟨s j, α, y, hsj_pos, hsj_lt, hα_nn, hα_sum, hy_mem, ?_⟩
    have hsum_eq : ∑ i, α i • gradient f (y i) = u' := by simpa [hg_eq] using hcomb
    rw [hsum_eq]
    calc ‖v k - s j • u'‖ ≤ ‖v k - s j • u j‖ + ‖s j • u j - s j • u'‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (v k - s j • u j) (s j • u j - s j • u')
      _ = ‖s j • u j - v k‖ + s j * ‖u j - u'‖ := by
          rw [norm_sub_rev (v k), ← smul_sub, norm_smul, Real.norm_of_nonneg hsj_pos.le]
      _ ≤ (1 / ((k : ℝ) + 1)) / 2 + s j * ((1 / ((k : ℝ) + 1)) / (2 * s j)) := by gcongr
      _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
  choose t α y ht_pos ht_lt hα_nn hα_sum hy_mem hv_approx using happrox
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hy_lim (i : Fin (d + 1)) : Tendsto (fun k ↦ y k i) atTop (𝓝 xbar) := by
    have hdiff : Tendsto (fun k ↦ y k i - x k) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := δ) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hδ_lim)
      have hb := Metric.mem_ball.1 (hy_mem k i).1
      rw [dist_eq_norm] at hb
      simpa using hb.le
    have heq : (fun k ↦ y k i) = fun k ↦ (y k i - x k) + x k := by ext k; abel
    rw [heq]; simpa using hdiff.add hx_lim
  exact tendsto_horizonSubdiff_of_scaled_caratheodory hV_open hxbar_V hf_cont hQ_diff hpt
    ht_pos ht_lim hα_nn hα_sum (fun k i ↦ (hy_mem k i).2) hy_lim
    tendsto_one_div_add_atTop_nhds_zero_nat hv_approx hv_lim

end GradientHull

end Papers.arxiv_2107_04918
