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

/-
Source paper attribution (adapted work):
- Authors: James V. Burke, Qiuying Lin
- Title: Convergence of the Gradient Sampling Algorithm on Directionally Lipschitz Functions
- Identifier: arXiv:2107.04918 (v1, submitted 2021-07-10)
- Source URL: https://arxiv.org/abs/2107.04918
- Copyright: Copyright (c) 2021 James V. Burke, Qiuying Lin (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties or conditions of any kind
  (CC BY 4.0 Section 5).
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; statements and proofs have been formalized and restructured for Lean 4.
- Non-endorsement: Neither the original authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2107_04918.ConesAndSubdifferentials

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Pointed Clarke Decomposition, Steepest Descent Duality, and Subderivative Continuity

This module formalizes the remaining results of Sections 2.1–2.3 of Burke and Lin
(`arXiv:2107.04918`) (for the general normed-space Minimum Norm Duality Theorem, see
`Papers.arxiv_2107_04918.MinimumNormDuality`):

- `innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone` and
  `innerErealClarkeSubdiff_eq_convexHull_add_of_isPointedCone` (`thm:basic sd` (4)): when
  `∂^∞ f(x)` is pointed, `∂̄^∞ f(x) = conv(∂^∞ f(x))` and
  `∂̄ f(x) = conv(∂ f(x)) + conv(∂^∞ f(x))`.
- `regularSubderiv_eq_supportFunEReal` (`thm:basic sd` (5)): when `∂̄ f(x) ≠ ∅`,
  `d̂ f(x) = δ^*_{∂̄ f(x)}`.
- `infDist_eq_iSup_sub_supportFun`, `iInf_supportFun_unitBall_eq_neg_infDist`, and
  `infDist_sub_supportFun_attained_unique` (`thm:MND`): the Minimum Norm Duality Theorem in
  Hilbert spaces with unique maximizer attainment.
- `iInf_regularSubderiv_unitBall_eq_neg_infDist` and `steepestDescent_minimizer_eq_neg_unit_proj`
  (`cor:sd dual`): Steepest Descent Duality
  `inf_{‖d‖ ≤ 1} d̂ f(x)(d) = -dist(0 | ∂̄ f(x))` and the minimum-norm steepest descent
  direction `d̄_x = -proj_{∂̄ f(x)}(0) / ‖proj_{∂̄ f(x)}(0)‖`.
- `interior_polarSet_horizonSubdiff_eq_interior_dom_regularSubderiv` and
  `continuousOn_regularSubderiv_toReal_interior_polarSet` (`lem:interior equiv`): equality of
  `int[(∂̄^∞ f(x̄))^*]` and `int[dom(d̂ f(x̄))]`, and continuity of `d̂ f(x̄)` on this open
  convex cone.
- `example1Fun` (Example 1): explicit 2D example `h(x) = ⟪(-1, β), x⟫ + dist(x | ℝ²_+)^{1/2}`
  illustrating the non-degeneracy condition `-proj_{∂̄ h(0)}(0) ∈ int (∂̄^∞ h(0))^*` iff `β < 0`.
-/

public section

open Filter Set Topology
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2107_04918

section SteepestDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma le_supportFunEReal {C : Set H} {v x : H} (hx : x ∈ C) :
    (⟪v, x⟫_ℝ : EReal) ≤ supportFunEReal C v :=
  le_iSup₂ (f := fun y (_ : y ∈ C) ↦ (⟪v, y⟫_ℝ : EReal)) x hx

private lemma supportFunEReal_le {C : Set H} {v : H} {z : EReal}
    (hz : ∀ x ∈ C, (⟪v, x⟫_ℝ : EReal) ≤ z) :
    supportFunEReal C v ≤ z :=
  iSup₂_le hz

private lemma sum_mem_of_convex_isCone {E : Type*} [AddCommGroup E] [Module ℝ E]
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

private lemma tendsto_finset_sum_nhds {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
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

private lemma convexHull_isCone_of_isCone {K : Set H} (hK : IsCone K) :
    IsCone (convexHull ℝ K) := by
  refine ⟨subset_convexHull ℝ K hK.1, fun x hx t ht ↦ ?_⟩
  let L : H →ₗ[ℝ] H := t • LinearMap.id
  have hmem : L x ∈ L '' convexHull ℝ K := ⟨x, hx, rfl⟩
  rw [L.image_convexHull] at hmem
  exact convexHull_mono (by rintro _ ⟨y, hy, rfl⟩; exact hK.2 y hy t ht) hmem

private lemma exists_strictMono_tendsto_norm_atTop {E : Type*} [NormedAddCommGroup E]
    {z : ℕ → E} (hunbdd : ¬ Bornology.IsBounded (range z)) :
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
    | zero =>
      change 0 < ‖z (next 0)‖
      linarith [hnext_norm 0]
    | succ k' =>
      change 0 < ‖z (next (φ k'))‖
      exact lt_of_lt_of_le (by positivity) (hnext_norm (φ k')).le
  · obtain ⟨M, _⟩ := exists_nat_gt b
    refine ⟨M + 1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ k' =>
      have h1 : (Nat.cast (φ k') : ℝ) + 1 < ‖z (φ (k' + 1))‖ := by
        change (Nat.cast (φ k') : ℝ) + 1 < ‖z (next (φ k'))‖
        exact hnext_norm (φ k')
      have hk'_cast : (M : ℝ) ≤ (Nat.cast (φ k') : ℝ) :=
        Nat.cast_le.2 (le_trans (Nat.le_of_lt_succ hk) (hφ_mono.id_le k'))
      linarith

private lemma isClosed_convexHull_of_isClosed_isPointedCone [FiniteDimensional ℝ H]
    {K : Set H} (hclosed : IsClosed K) (hpointed : IsPointedCone K) :
    IsClosed (convexHull ℝ K) := by
  rw [← isSeqClosed_iff_isClosed]
  intro v vbar hv hv_lim
  let d := Module.finrank ℝ H
  have hex (k : ℕ) : ∃ (w : Fin (d + 1) → ℝ) (y : Fin (d + 1) → H),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, y i ∈ K) ∧ ∑ i, w i • y i = v k := by
    obtain ⟨ι, _, z, w, hzK, haff, hw_pos, hw_sum, hcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull (hv k)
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
      · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact hzK (mem_range_self i)
      · rw [Function.extend_apply' _ _ _ hj]; exact hzK (mem_range_self i₀)
    · rw [← hcomb]
      exact (Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
        (fun j ↦ Function.extend g w 0 j • Function.extend g z (fun _ ↦ z i₀) j)
        (fun j hj ↦ by simp [Function.extend_apply' w (0 : Fin (d + 1) → ℝ) j hj])
        fun i ↦ by simp [g.injective.extend_apply]).symm
  choose w y hw_nn hw_sum hyK hcomb using hex
  let z : ℕ → Fin (d + 1) → H := fun k i ↦ w k i • y k i
  have hzK (k : ℕ) (i : Fin (d + 1)) : z k i ∈ K :=
    hpointed.1.2 (y k i) (hyK k i) (w k i) (hw_nn k i)
  have hz_bdd : Bornology.IsBounded (range z) := by
    by_contra hunbdd
    obtain ⟨φ, hφ, hnorm_pos, hnorm_top⟩ := exists_strictMono_tendsto_norm_atTop hunbdd
    let u : ℕ → Fin (d + 1) → H := fun k i ↦ ‖z (φ k)‖⁻¹ • z (φ k) i
    have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : Fin (d + 1) → H) 1 := by
      intro k
      have hu_eq : u k = ‖z (φ k)‖⁻¹ • z (φ k) := rfl
      rw [Metric.mem_sphere, dist_zero_right, hu_eq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos k).le), inv_mul_cancel₀ (hnorm_pos k).ne']
    obtain ⟨ubar, hubar_sph, ψ, hψ, hu_lim⟩ :=
      (isCompact_sphere (0 : Fin (d + 1) → H) 1).tendsto_subseq hu_sph
    have hubar_memK (i : Fin (d + 1)) : ubar i ∈ K :=
      hclosed.mem_of_tendsto ((continuous_apply i).tendsto ubar |>.comp hu_lim)
        (Eventually.of_forall fun k ↦
          hpointed.1.2 _ (hzK (φ (ψ k)) i) _ (inv_nonneg.2 (hnorm_pos _).le))
    have hubar_sum : ∑ i, ubar i = 0 := by
      have hlim_sum : Tendsto (fun k ↦ ∑ i, u (ψ k) i) atTop (𝓝 (∑ i, ubar i)) :=
        tendsto_finset_sum_nhds Finset.univ fun i _ ↦
          ((continuous_apply i).tendsto ubar).comp hu_lim
      have hlim_zero : Tendsto (fun k ↦ ‖z (φ (ψ k))‖⁻¹ • v (φ (ψ k))) atTop (𝓝 0) := by
        simpa [zero_smul] using
          (tendsto_inv_atTop_zero.comp (hnorm_top.comp hψ.tendsto_atTop)).smul
            (hv_lim.comp (hφ.comp hψ).tendsto_atTop)
      have hcongr : (fun k ↦ ∑ i, u (ψ k) i) = fun k ↦ ‖z (φ (ψ k))‖⁻¹ • v (φ (ψ k)) := by
        ext k; dsimp [u, z]; rw [← Finset.smul_sum, hcomb]
      rw [hcongr] at hlim_sum
      exact tendsto_nhds_unique hlim_sum hlim_zero
    let pad : Fin (d + 2) → H := Fin.snoc ubar (0 : H)
    have hpadK (j : Fin (d + 2)) : pad j ∈ K :=
      Fin.lastCases (by dsimp [pad]; simp [hpointed.1.1])
        (fun i ↦ by dsimp [pad]; simp [hubar_memK i]) j
    have hpad_sum : ∑ j, pad j = 0 := by
      rw [Fin.sum_univ_castSucc]
      simpa [pad] using hubar_sum
    have hpad_zero := (hpointed.2 (d + 2) pad (by omega) hpadK).1 hpad_sum
    have hcontra : ubar = 0 := funext fun i ↦ by
      have h1 := hpad_zero i.castSucc
      simpa [pad] using h1
    rw [hcontra, Metric.mem_sphere, dist_self] at hubar_sph
    norm_num at hubar_sph
  obtain ⟨zbar, _, φ, hφ, hz_lim⟩ :=
    (hz_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
  have hzbar_memK (i : Fin (d + 1)) : zbar i ∈ K :=
    hclosed.mem_of_tendsto ((continuous_apply i).tendsto zbar |>.comp hz_lim)
      (Eventually.of_forall fun k ↦ hzK (φ k) i)
  have hvbar_eq : ∑ i, zbar i = vbar := by
    have h1 : Tendsto (fun k ↦ ∑ i, z (φ k) i) atTop (𝓝 (∑ i, zbar i)) :=
      tendsto_finset_sum_nhds Finset.univ fun i _ ↦ (continuous_apply i).tendsto zbar |>.comp hz_lim
    have h2 : (fun k ↦ ∑ i, z (φ k) i) = fun k ↦ v (φ k) := funext fun k ↦ hcomb (φ k)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hv_lim.comp hφ.tendsto_atTop)
  rw [← hvbar_eq]
  exact sum_mem_of_convex_isCone (convex_convexHull ℝ K) (convexHull_isCone_of_isCone hpointed.1)
    Finset.univ fun i _ ↦ subset_convexHull ℝ K (hzbar_memK i)

private lemma mem_innerHorizonSubdiff_of_tendsto_nonneg_smul
    {f : H → EReal} {x u : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    {t : ℕ → ℝ} {g : ℕ → H} (ht_nn : ∀ k, 0 ≤ t k) (ht0 : Tendsto t atTop (𝓝 0))
    (hg : ∀ k, g k ∈ VariationalAnalysis.innerLimitingSubdiff f x)
    (htg : Tendsto (fun k ↦ t k • g k) atTop (𝓝 u)) :
    u ∈ VariationalAnalysis.innerHorizonSubdiff f x := by
  by_cases hfreq : ∃ᶠ k in atTop, t k = 0
  · have hex : ∀ N : ℕ, ∃ n ≥ N, t n = 0 := Filter.frequently_atTop.1 hfreq
    choose next hnext_ge hnext_0 using hex
    let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hnext_ge (φ k + 1))
    have hφ0 : ∀ k, t (φ k) = 0 := fun k ↦ by
      cases k with
      | zero => exact hnext_0 0
      | succ k' => exact hnext_0 (φ k' + 1)
    have hlim0 : Tendsto (fun k ↦ t (φ k) • g (φ k)) atTop (𝓝 0) := by
      have hcongr : (fun k ↦ t (φ k) • g (φ k)) = fun _ ↦ (0 : H) := by
        ext k; simp [hφ0 k]
      rw [hcongr]
      exact tendsto_const_nhds
    have hu0 : u = 0 := tendsto_nhds_unique (htg.comp hφ_mono.tendsto_atTop) hlim0
    subst hu0
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero]
    exact VariationalAnalysis.zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff
      ⟨innerSL ℝ (g 0), VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 (hg 0)⟩
  · rw [Filter.not_frequently, eventually_atTop] at hfreq
    obtain ⟨N, hN⟩ := hfreq
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff]
    refine VariationalAnalysis.mem_horizonSubdiff_of_tendsto_limitingSubdiff hf.ne_bot hf.ne_top
      (u := fun _ ↦ x) (η := fun k ↦ innerSL ℝ (g (k + N)))
      (t := fun k ↦ t (k + N))
      (fun k ↦ lt_of_le_of_ne (ht_nn (k + N)) (Ne.symm (hN (k + N) (Nat.le_add_left N k))))
      (ht0.comp (tendsto_add_atTop_nat N))
      (fun k ↦ hg (k + N))
      tendsto_const_nhds tendsto_const_nhds ?_
    have hcongr : (fun k ↦ t (k + N) • innerSL ℝ (g (k + N))) =
        fun k ↦ innerSL ℝ (t (k + N) • g (k + N)) := by
      ext k; simp [map_smul]
    rw [hcongr]
    exact ((innerSL ℝ).continuous.tendsto u).comp (htg.comp (tendsto_add_atTop_nat N))

private lemma isPointedCone_convexHull_of_isPointedCone
    {K : Set H} (hpointed : IsPointedCone K) :
    IsPointedCone (convexHull ℝ K) := by
  classical
  refine (isPointedCone_iff_inter_neg_eq_singleton_zero
    (convex_convexHull ℝ K) (convexHull_isCone_of_isCone hpointed.1)).2 ?_
  ext w
  simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff]
  refine ⟨fun ⟨hw1, hw2⟩ ↦ ?_, by
    rintro rfl
    exact ⟨subset_convexHull ℝ K hpointed.1.1, by simpa using subset_convexHull ℝ K hpointed.1.1⟩⟩
  obtain ⟨ι₁, _, c₁, y₁, hc₁, hc₁_sum, hy₁, hsum₁⟩ := mem_convexHull_iff_exists_fintype.1 hw1
  obtain ⟨ι₂, _, c₂, y₂, hc₂, hc₂_sum, hy₂, hsum₂⟩ := mem_convexHull_iff_exists_fintype.1 hw2
  have hcard : 2 ≤ Fintype.card (ι₁ ⊕ ι₂) := by
    have h1 : 0 < Fintype.card ι₁ := by
      by_contra h0
      have hemp : IsEmpty ι₁ := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_not_pos h0)
      simp [Finset.univ_eq_empty] at hc₁_sum
    have h2 : 0 < Fintype.card ι₂ := by
      by_contra h0
      have hemp : IsEmpty ι₂ := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_not_pos h0)
      simp [Finset.univ_eq_empty] at hc₂_sum
    rw [Fintype.card_sum]; omega
  let e := Fintype.equivFin (ι₁ ⊕ ι₂)
  let fsum : ι₁ ⊕ ι₂ → H := fun s ↦
    match s with
    | Sum.inl i => c₁ i • y₁ i
    | Sum.inr i => c₂ i • y₂ i
  let vec : Fin (Fintype.card (ι₁ ⊕ ι₂)) → H := fun j ↦ fsum (e.symm j)
  have hvecK (j : Fin (Fintype.card (ι₁ ⊕ ι₂))) : vec j ∈ K := by
    dsimp [vec, fsum]
    cases h : e.symm j with
    | inl i =>
      dsimp
      rcases eq_or_lt_of_le (hc₁ i) with h0 | hpos
      · rw [← h0, zero_smul]; exact hpointed.1.1
      · exact hpointed.1.2 (y₁ i) (hy₁ i) (c₁ i) hpos.le
    | inr i =>
      dsimp
      rcases eq_or_lt_of_le (hc₂ i) with h0 | hpos
      · rw [← h0, zero_smul]; exact hpointed.1.1
      · exact hpointed.1.2 (y₂ i) (hy₂ i) (c₂ i) hpos.le
  have hvec_sum : ∑ j, vec j = 0 := by
    change ∑ j, fsum (e.symm j) = 0
    rw [Equiv.sum_comp e.symm fsum]
    simp [fsum, Fintype.sum_sum_type, hsum₁, hsum₂]
  have hzero_all := (hpointed.2 _ vec hcard hvecK).1 hvec_sum
  rw [← hsum₁]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 := hzero_all (e (Sum.inl i))
  simpa [vec, fsum] using h1

/-- **Subdifferential Relationships — pointed Clarke horizon hull** (`thm:basic sd` (4)):
if `f` is locally lsc at `x` in finite dimension and `∂^∞ f(x)` is pointed, then
`∂̄^∞ f(x) = convexHull ℝ (∂^∞ f(x))`. -/
theorem innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hpointed : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff f x)) :
    innerErealClarkeHorizonSubdiff f x =
      convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x) := by
  classical
  let K := convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x)
  have hK_closed : IsClosed K :=
    isClosed_convexHull_of_isClosed_isPointedCone
      (VariationalAnalysis.isClosed_innerHorizonSubdiff f x) hpointed
  have hK_cone : IsCone K := convexHull_isCone_of_isCone hpointed.1
  have hK_pointed : IsPointedCone K := isPointedCone_convexHull_of_isPointedCone hpointed
  refine Subset.antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)
  · obtain ⟨Ψ, hΨ_conv, hΨ_lim⟩ := mem_closure_iff_seq_limit.1 hg.2.2
    let L : ((H × ℝ) →L[ℝ] ℝ) →ₗ[ℝ] H :=
      { toFun := fun Ξ ↦ (InnerProductSpace.toDual ℝ H).symm (Ξ.comp (.inl ℝ H ℝ))
        map_add' := fun _ _ ↦ (InnerProductSpace.toDual ℝ H).injective (by ext v; simp)
        map_smul' := fun _ _ ↦ (InnerProductSpace.toDual ℝ H).injective (by ext v; simp) }
    have hL_cont : Continuous L :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.comp
        (((ContinuousLinearMap.compL ℝ H (H × ℝ) ℝ).flip (.inl ℝ H ℝ)).continuous)
    have hfst : Tendsto (fun k ↦ L (Ψ k)) atTop (𝓝 g) := by
      have h1 := (hL_cont.tendsto ((innerSL ℝ g).comp (.fst ℝ H ℝ))).comp hΨ_lim
      have hge : L ((innerSL ℝ g).comp (.fst ℝ H ℝ)) = g :=
        (InnerProductSpace.toDual ℝ H).symm_apply_eq.2 (by ext v; simp [innerSL_apply_apply])
      rwa [hge] at h1
    have hsnd0 : Tendsto (fun k ↦ Ψ k (0, 1)) atTop (𝓝 0) := by
      have h1 := (((ContinuousLinearMap.apply ℝ ℝ ((0 : H), (1 : ℝ))).continuous.tendsto _).comp
        hΨ_lim)
      simpa [Function.comp_def, innerSL_apply_apply] using h1
    let m := Module.finrank ℝ ((H × ℝ) →L[ℝ] ℝ)
    have hex (k : ℕ) : ∃ (w : Fin (m + 1) → ℝ) (z : Fin (m + 1) → (H × ℝ) →L[ℝ] ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, z i ∈ VariationalAnalysis.limitingNormalCone
          (VariationalAnalysis.epigraph f) (x, (f x).toReal)) ∧
        ∑ i, w i • z i = Ψ k := by
      obtain ⟨ι, _, z, w, hzN, haff, hw_pos, hw_sum, hcomb⟩ :=
        eq_pos_convex_span_of_mem_convexHull (hΨ_conv k)
      obtain ⟨i₀⟩ : Nonempty ι := by
        by_contra h
        simp [not_nonempty_iff.1 h] at hw_sum
      have hcard : Fintype.card ι ≤ Fintype.card (Fin (m + 1)) := by
        rw [Fintype.card_fin]
        exact haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      refine ⟨Function.extend e w 0, Function.extend e z (fun _ ↦ z i₀),
        fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
      · by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj; rw [e.injective.extend_apply]; exact (hw_pos i).le
        · rw [Function.extend_apply' _ _ _ hj]; rfl
      · rw [← hw_sum]
        exact (Fintype.sum_of_injective e e.injective w (Function.extend e w 0)
          (fun j hj ↦ Function.extend_apply' w (0 : Fin (m + 1) → ℝ) j hj)
          fun i ↦ (e.injective.extend_apply w 0 i).symm).symm
      · by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj; rw [e.injective.extend_apply]; exact hzN (mem_range_self i)
        · rw [Function.extend_apply' _ _ _ hj]; exact hzN (mem_range_self i₀)
      · rw [← hcomb]
        exact (Fintype.sum_of_injective e e.injective (fun i ↦ w i • z i)
          (fun j ↦ Function.extend e w 0 j • Function.extend e z (fun _ ↦ z i₀) j)
          (fun j hj ↦ by simp [Function.extend_apply' w (0 : Fin (m + 1) → ℝ) j hj])
          fun i ↦ by simp [e.injective.extend_apply]).symm
    choose w z hw_nn hw_sum hzN hΨk using hex
    have hzi_snd (k : ℕ) (i : Fin (m + 1)) : z k i (0, 1) ≤ 0 := by
      rcases hzN k i with ⟨p, Φ, hmem, _, hΦ⟩
      refine le_of_tendsto'
        (((ContinuousLinearMap.apply ℝ ℝ ((0 : H), (1 : ℝ))).continuous.tendsto _).comp hΦ)
        fun n ↦ ?_
      have hn := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 (hmem n)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hn.2 ε hε
      let t : ℝ := δ / 2
      have hsub : ((p n).1, (p n).2 + t) - (p n) = t • ((0 : H), (1 : ℝ)) := by ext <;> simp
      have hnorm : ‖((p n).1, (p n).2 + t) - (p n)‖ = t := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (half_pos hδ).le, Prod.norm_def]; simp [t]
      have hineq := hball ((p n).1, (p n).2 + t)
        (hn.1.trans (EReal.coe_le_coe_iff.2 (by dsimp [t]; linarith [half_pos hδ])))
        (by rw [hnorm]; exact half_lt_self hδ)
      rw [hnorm, hsub, (Φ n).map_smul, smul_eq_mul] at hineq
      have hΦn : (Φ n) (0, 1) ≤ ε :=
        (mul_le_mul_iff_right₀ (half_pos hδ)).1 (by linarith : t * Φ n (0, 1) ≤ t * ε)
      simpa [Function.comp_def] using add_le_add_left hΦn 0
    have h0_in_hzn (k : ℕ) (i : Fin (m + 1)) (hneg : z k i (0, 1) < 0) :
        (-(z k i (0, 1)))⁻¹ • L (z k i) ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
      have hc : 0 < -(z k i (0, 1)) := neg_pos.2 hneg
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        VariationalAnalysis.mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone
          (EReal.coe_toReal hf.ne_top hf.ne_bot).symm]
      have heq : VariationalAnalysis.epigraphLinear (innerSL ℝ ((-(z k i (0, 1)))⁻¹ • L (z k i))) =
          (-(z k i (0, 1)))⁻¹ • z k i := by
        ext
        · simp [VariationalAnalysis.epigraphLinear_apply, innerSL_apply_apply, L,
            InnerProductSpace.toDual_symm_apply]
        · simp only [inv_neg, neg_smul, map_neg, map_smul, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.inr_apply, VariationalAnalysis.epigraphLinear_apply, neg_apply,
            smul_apply, coe_innerSL_apply, inner_zero_right, smul_eq_mul, mul_zero, neg_zero,
            zero_sub, ContinuousLinearMap.neg_comp, ContinuousLinearMap.smul_comp, neg_inj]
          exact (inv_mul_cancel₀ hneg.ne).symm
      rw [heq]
      exact VariationalAnalysis.smul_mem_limitingNormalCone (inv_nonneg.2 hc.le) (hzN k i)
    have hsnd_eq (k : ℕ) : Ψ k (0, 1) = ∑ i, w k i * z k i (0, 1) := by
      rw [← hΨk k]
      simp [sum_apply, smul_eq_mul]
    have ht_lim (i : Fin (m + 1)) : Tendsto (fun k ↦ w k i * -(z k i (0, 1))) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ mul_nonneg (hw_nn k i) (neg_nonneg.2 (hzi_snd k i)))
        (fun k ↦ ?_) (by simpa using hsnd0.neg)
      have hterm_le : w k i * -(z k i (0, 1)) ≤ ∑ j, w k j * -(z k j (0, 1)) :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw_nn k j) (neg_nonneg.2 (hzi_snd k j)))
          (Finset.mem_univ i)
      have hsum_neg : ∑ j, w k j * -(z k j (0, 1)) = -(Ψ k (0, 1)) := by
        rw [hsnd_eq k, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    by_cases hex_neg : ∃ (k : ℕ) (i : Fin (m + 1)), z k i (0, 1) < 0
    · obtain ⟨k₀, i₀, hneg₀⟩ := hex_neg
      let g₀ : H := (-(z k₀ i₀ (0, 1)))⁻¹ • L (z k₀ i₀)
      have hg₀ : g₀ ∈ VariationalAnalysis.innerLimitingSubdiff f x := h0_in_hzn k₀ i₀ hneg₀
      let t : ℕ → Fin (m + 1) → ℝ := fun k i ↦ w k i * -(z k i (0, 1))
      let gseq : ℕ → Fin (m + 1) → H := fun k i ↦
        if hneg : z k i (0, 1) < 0 then (-(z k i (0, 1)))⁻¹ • L (z k i) else g₀
      have hgseq_mem (k : ℕ) (i : Fin (m + 1)) :
          gseq k i ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
        dsimp [gseq]
        split_ifs with hneg
        · exact h0_in_hzn k i hneg
        · exact hg₀
      let a : ℕ → Fin (m + 1) → H := fun k i ↦
        if z k i (0, 1) < 0 then w k i • L (z k i) else 0
      let b : ℕ → H := fun k ↦
        ∑ i, (if z k i (0, 1) = 0 then w k i • L (z k i) else 0)
      have ha_eq_tg (k : ℕ) (i : Fin (m + 1)) : a k i = t k i • gseq k i := by
        dsimp [a, t, gseq]
        by_cases hneg : z k i (0, 1) < 0
        · rw [ite_eq_left hneg, ite_eq_left hneg]
          have hc : -(z k i (0, 1)) ≠ 0 := (neg_pos.2 hneg).ne'
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ hc, mul_one]
        · have hz0 : z k i (0, 1) = 0 := le_antisymm (hzi_snd k i) (not_lt.1 hneg)
          simp [hz0]
      have hb_mem (k : ℕ) : b k ∈ K := by
        refine sum_mem_of_convex_isCone (convex_convexHull ℝ _) hK_cone Finset.univ fun i _ ↦ ?_
        by_cases hz0 : z k i (0, 1) = 0
        · rw [ite_eq_left hz0]
          have hLi : L (z k i) ∈ VariationalAnalysis.innerHorizonSubdiff f x := by
            rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
              ← VariationalAnalysis.mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf]
            have heq : (innerSL ℝ (L (z k i))).comp (.fst ℝ H ℝ) = z k i := by
              ext <;> simp [L, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply, hz0]
            rw [heq]
            exact hzN k i
          exact subset_convexHull ℝ _
            (hpointed.1.2 (L (z k i)) hLi (w k i) (hw_nn k i))
        · rw [ite_eq_right hz0]
          exact hK_cone.1
      have hab_sum (k : ℕ) : ∑ i, a k i + b k = L (Ψ k) := by
        rw [← hΨk k, map_sum]
        simp_rw [map_smul]
        dsimp [a, b]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases lt_or_eq_of_le (hzi_snd k i) with hneg | hz0
        · simp [hneg, hneg.ne]
        · simp [hz0]
      let pack : ℕ → (Fin (m + 1) → H) × H := fun k ↦ (a k, b k)
      have hpack_bdd : Bornology.IsBounded (range pack) := by
        by_contra hunbdd
        obtain ⟨φ, hφ, hnorm_pos, hnorm_top⟩ := exists_strictMono_tendsto_norm_atTop hunbdd
        let u : ℕ → (Fin (m + 1) → H) × H := fun k ↦ ‖pack (φ k)‖⁻¹ • pack (φ k)
        have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : (Fin (m + 1) → H) × H) 1 := by
          intro k
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos k).le), inv_mul_cancel₀ (hnorm_pos k).ne']
        obtain ⟨ubar, hubar_sph, ψ, hψ, hu_lim⟩ :=
          (isCompact_sphere (0 : (Fin (m + 1) → H) × H) 1).tendsto_subseq hu_sph
        have hubar1_mem (i : Fin (m + 1)) : ubar.1 i ∈ K := by
          refine subset_convexHull ℝ _ ?_
          have ht_scal : Tendsto (fun k ↦ ‖pack (φ (ψ k))‖⁻¹ * t (φ (ψ k)) i) atTop (𝓝 0) := by
            have hmul := (tendsto_inv_atTop_zero.comp (hnorm_top.comp hψ.tendsto_atTop)).mul
              ((ht_lim i).comp (hφ.comp hψ).tendsto_atTop)
            simpa [t] using hmul
          have hsmul_lim : Tendsto (fun k ↦
              (‖pack (φ (ψ k))‖⁻¹ * t (φ (ψ k)) i) • gseq (φ (ψ k)) i) atTop (𝓝 (ubar.1 i)) := by
            have h1 := ((continuous_apply i).tendsto ubar.1).comp
              (continuous_fst.tendsto ubar |>.comp hu_lim)
            refine h1.congr fun k ↦ ?_
            change ‖pack (φ (ψ k))‖⁻¹ • a (φ (ψ k)) i =
              (‖pack (φ (ψ k))‖⁻¹ * t (φ (ψ k)) i) • gseq (φ (ψ k)) i
            rw [ha_eq_tg]
            dsimp [t]
            module
          exact mem_innerHorizonSubdiff_of_tendsto_nonneg_smul hf
            (fun k ↦ mul_nonneg (inv_nonneg.2 (hnorm_pos _).le)
              (mul_nonneg (hw_nn _ i) (neg_nonneg.2 (hzi_snd _ i))))
            ht_scal (fun k ↦ hgseq_mem (φ (ψ k)) i) hsmul_lim
        have hubar2_mem : ubar.2 ∈ K :=
          hK_closed.mem_of_tendsto (continuous_snd.tendsto ubar |>.comp hu_lim)
            (Eventually.of_forall fun k ↦
              hK_cone.2 _ (hb_mem (φ (ψ k))) _ (inv_nonneg.2 (hnorm_pos _).le))
        have hubar_sum : ∑ i, ubar.1 i + ubar.2 = 0 := by
          have h1 : Tendsto (fun k ↦ ∑ i, (u (ψ k)).1 i + (u (ψ k)).2) atTop
              (𝓝 (∑ i, ubar.1 i + ubar.2)) :=
            (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
              (continuous_apply i).tendsto ubar.1 |>.comp
                (continuous_fst.tendsto ubar |>.comp hu_lim)).add
              (continuous_snd.tendsto ubar |>.comp hu_lim)
          have h2 : Tendsto (fun k ↦ ‖pack (φ (ψ k))‖⁻¹ • L (Ψ (φ (ψ k)))) atTop (𝓝 0) := by
            simpa [zero_smul] using
              (tendsto_inv_atTop_zero.comp (hnorm_top.comp hψ.tendsto_atTop)).smul
                (hfst.comp (hφ.comp hψ).tendsto_atTop)
          have hcongr : (fun k ↦ ∑ i, (u (ψ k)).1 i + (u (ψ k)).2) =
              fun k ↦ ‖pack (φ (ψ k))‖⁻¹ • L (Ψ (φ (ψ k))) := by
            ext k; dsimp [u, pack]
            rw [← Finset.smul_sum, ← smul_add, hab_sum]
          rw [hcongr] at h1
          exact tendsto_nhds_unique h1 h2
        have hcard : 2 ≤ m + 2 := by omega
        let vec : Fin (m + 2) → H := Fin.snoc ubar.1 ubar.2
        have hvecK (j : Fin (m + 2)) : vec j ∈ K :=
          Fin.lastCases (by dsimp [vec]; simp [hubar2_mem])
            (fun i ↦ by dsimp [vec]; simp [hubar1_mem i]) j
        have hvec_sum : ∑ j, vec j = 0 := by
          rw [Fin.sum_univ_castSucc]
          simpa [vec] using hubar_sum
        have hall0 := (hK_pointed.2 (m + 2) vec hcard hvecK).1 hvec_sum
        have hubar0 : ubar = 0 := by
          ext i
          · have h1 := hall0 i.castSucc; simpa [vec] using h1
          · have h2 := hall0 (Fin.last (m + 1)); simpa [vec] using h2
        rw [hubar0, Metric.mem_sphere, dist_self] at hubar_sph
        norm_num at hubar_sph
      obtain ⟨pbar, _, φ, hφ, hp_lim⟩ :=
        (hpack_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
      have hp1_mem (i : Fin (m + 1)) : pbar.1 i ∈ K := by
        refine subset_convexHull ℝ _ ?_
        have hp_i_lim : Tendsto (fun k ↦ t (φ k) i • gseq (φ k) i) atTop (𝓝 (pbar.1 i)) := by
          have h1 := ((continuous_apply i).tendsto pbar.1).comp
            (continuous_fst.tendsto pbar |>.comp hp_lim)
          refine h1.congr fun k ↦ ?_
          dsimp [pack]
          exact ha_eq_tg (φ k) i
        exact mem_innerHorizonSubdiff_of_tendsto_nonneg_smul hf
          (fun k ↦ mul_nonneg (hw_nn (φ k) i) (neg_nonneg.2 (hzi_snd (φ k) i)))
          ((ht_lim i).comp hφ.tendsto_atTop) (fun k ↦ hgseq_mem (φ k) i) hp_i_lim
      have hp2_mem : pbar.2 ∈ K :=
        hK_closed.mem_of_tendsto (continuous_snd.tendsto pbar |>.comp hp_lim)
          (Eventually.of_forall fun k ↦ hb_mem (φ k))
      have hg_eq : g = ∑ i, pbar.1 i + pbar.2 := by
        have h1 : Tendsto (fun k ↦ ∑ i, (pack (φ k)).1 i + (pack (φ k)).2) atTop
            (𝓝 (∑ i, pbar.1 i + pbar.2)) :=
          (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
            ((continuous_apply i).tendsto pbar.1).comp
              (continuous_fst.tendsto pbar |>.comp hp_lim)).add
            (continuous_snd.tendsto pbar |>.comp hp_lim)
        have hcongr : (fun k ↦ ∑ i, (pack (φ k)).1 i + (pack (φ k)).2) = fun k ↦ L (Ψ (φ k)) := by
          ext k; dsimp [pack]; exact hab_sum (φ k)
        rw [hcongr] at h1
        exact tendsto_nhds_unique (hfst.comp hφ.tendsto_atTop) h1
      rw [hg_eq]
      have hsum1 : ∑ i, pbar.1 i ∈ K :=
        sum_mem_of_convex_isCone (convex_convexHull ℝ _) hK_cone Finset.univ fun i _ ↦ hp1_mem i
      have hcomb := (convex_convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x))
        (hK_cone.2 _ hsum1 2 (by norm_num)) (hK_cone.2 _ hp2_mem 2 (by norm_num))
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      convert hcomb using 1
      module
    · push Not at hex_neg
      refine hK_closed.mem_of_tendsto hfst (Eventually.of_forall fun k ↦ ?_)
      rw [← hΨk k, map_sum]
      simp_rw [map_smul]
      refine sum_mem_of_convex_isCone (convex_convexHull ℝ _) hK_cone Finset.univ fun i _ ↦ ?_
      have hz0 : z k i (0, 1) = 0 := le_antisymm (hzi_snd k i) (hex_neg k i)
      have hLi : L (z k i) ∈ VariationalAnalysis.innerHorizonSubdiff f x := by
        rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
          ← VariationalAnalysis.mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf]
        have heq : (innerSL ℝ (L (z k i))).comp (.fst ℝ H ℝ) = z k i := by
          ext <;> simp [L, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply, hz0]
        rw [heq]
        exact hzN k i
      exact subset_convexHull ℝ _
        (hpointed.1.2 (L (z k i)) hLi (w k i) (hw_nn k i))
  · exact convexHull_min (innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hf)
      (convex_innerErealClarkeHorizonSubdiff f x) hg

/-- **Subdifferential Relationships — pointed Clarke decomposition** (`thm:basic sd` (4)):
if `f` is locally lsc at `x` in finite dimension and `∂^∞ f(x)` is pointed, then
`∂̄ f(x) = convexHull ℝ (∂ f(x)) + convexHull ℝ (∂^∞ f(x))`. -/
theorem innerErealClarkeSubdiff_eq_convexHull_add_of_isPointedCone [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hpointed : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff f x)) :
    VariationalAnalysis.innerErealClarkeSubdiff f x =
      convexHull ℝ (VariationalAnalysis.innerLimitingSubdiff f x) +
        convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x) := by
  classical
  rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hf]
  refine Subset.antisymm ?_ subset_closure
  by_cases hlim : (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty
  · have hclosed_sum : IsClosed (convexHull ℝ (VariationalAnalysis.innerLimitingSubdiff f x) +
        convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x)) := by
      rw [← isSeqClosed_iff_isClosed]
      intro z zbar hz hz_lim
      choose a ha b hb hab using hz
      let K := convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x)
      have hK_closed : IsClosed K :=
        isClosed_convexHull_of_isClosed_isPointedCone
          (VariationalAnalysis.isClosed_innerHorizonSubdiff f x) hpointed
      have hK_cone : IsCone K := convexHull_isCone_of_isCone hpointed.1
      have hK_pointed : IsPointedCone K := isPointedCone_convexHull_of_isPointedCone hpointed
      let d := Module.finrank ℝ H
      have hex_a (k : ℕ) : ∃ (w : Fin (d + 1) → ℝ) (g : Fin (d + 1) → H),
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
          (∀ i, g i ∈ VariationalAnalysis.innerLimitingSubdiff f x) ∧ ∑ i, w i • g i = a k := by
        obtain ⟨ι, _, z, w, hzL, haff, hw_pos, hw_sum, hcomb⟩ :=
          eq_pos_convex_span_of_mem_convexHull (ha k)
        obtain ⟨i₀⟩ : Nonempty ι := by
          by_contra h; simp [not_nonempty_iff.1 h] at hw_sum
        have hcard : Fintype.card ι ≤ Fintype.card (Fin (d + 1)) := by
          rw [Fintype.card_fin]
          exact haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
        refine ⟨Function.extend e w 0, Function.extend e z (fun _ ↦ z i₀),
          fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
        · by_cases hj : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hj; rw [e.injective.extend_apply]; exact (hw_pos i).le
          · rw [Function.extend_apply' _ _ _ hj]; rfl
        · rw [← hw_sum]
          exact (Fintype.sum_of_injective e e.injective w (Function.extend e w 0)
            (fun j hj ↦ Function.extend_apply' w (0 : Fin (d + 1) → ℝ) j hj)
            fun i ↦ (e.injective.extend_apply w 0 i).symm).symm
        · by_cases hj : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hj; rw [e.injective.extend_apply]; exact hzL (mem_range_self i)
          · rw [Function.extend_apply' _ _ _ hj]; exact hzL (mem_range_self i₀)
        · rw [← hcomb]
          exact (Fintype.sum_of_injective e e.injective (fun i ↦ w i • z i)
            (fun j ↦ Function.extend e w 0 j • Function.extend e z (fun _ ↦ z i₀) j)
            (fun j hj ↦ by simp [Function.extend_apply' w (0 : Fin (d + 1) → ℝ) j hj])
            fun i ↦ by simp [e.injective.extend_apply]).symm
      choose w g hw_nn hw_sum hgL ha_eq using hex_a
      let pack : ℕ → (Fin (d + 1) → H) × H := fun k ↦ (fun i ↦ w k i • g k i, b k)
      have hpack_bdd : Bornology.IsBounded (range pack) := by
        by_contra hunbdd
        obtain ⟨φ, hφ, hnorm_pos, hnorm_top⟩ := exists_strictMono_tendsto_norm_atTop hunbdd
        let u : ℕ → (Fin (d + 1) → H) × H := fun k ↦ ‖pack (φ k)‖⁻¹ • pack (φ k)
        have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : (Fin (d + 1) → H) × H) 1 := by
          intro k
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos k).le), inv_mul_cancel₀ (hnorm_pos k).ne']
        obtain ⟨ubar, hubar_sph, ψ, hψ, hu_lim⟩ :=
          (isCompact_sphere (0 : (Fin (d + 1) → H) × H) 1).tendsto_subseq hu_sph
        have hubar1_mem (i : Fin (d + 1)) : ubar.1 i ∈ K := by
          refine subset_convexHull ℝ _ ?_
          have hw_le1 : ∀ k, w (φ (ψ k)) i ≤ 1 := fun k ↦
            hw_sum (φ (ψ k)) ▸ Finset.single_le_sum (fun j _ ↦ hw_nn _ j) (Finset.mem_univ i)
          have ht_lim : Tendsto (fun k ↦ ‖pack (φ (ψ k))‖⁻¹ * w (φ (ψ k)) i) atTop (𝓝 0) :=
            squeeze_zero (fun k ↦ mul_nonneg (inv_nonneg.2 (hnorm_pos _).le) (hw_nn _ i))
              (fun k ↦ mul_le_of_le_one_right (inv_nonneg.2 (hnorm_pos _).le) (hw_le1 k))
              (tendsto_inv_atTop_zero.comp (hnorm_top.comp hψ.tendsto_atTop))
          have hsmul_lim : Tendsto (fun k ↦
              (‖pack (φ (ψ k))‖⁻¹ * w (φ (ψ k)) i) • g (φ (ψ k)) i) atTop (𝓝 (ubar.1 i)) := by
            have h1 := ((continuous_apply i).tendsto ubar.1).comp
              (continuous_fst.tendsto ubar |>.comp hu_lim)
            refine h1.congr fun k ↦ ?_
            simp [u, pack, mul_smul]
          exact mem_innerHorizonSubdiff_of_tendsto_nonneg_smul hf
            (fun k ↦ mul_nonneg (inv_nonneg.2 (hnorm_pos _).le) (hw_nn _ i))
            ht_lim (fun k ↦ hgL (φ (ψ k)) i) hsmul_lim
        have hubar2_mem : ubar.2 ∈ K :=
          hK_closed.mem_of_tendsto (continuous_snd.tendsto ubar |>.comp hu_lim)
            (Eventually.of_forall fun k ↦
              hK_cone.2 _ (hb (φ (ψ k))) _ (inv_nonneg.2 (hnorm_pos _).le))
        have hubar_sum : ∑ i, ubar.1 i + ubar.2 = 0 := by
          have h1 : Tendsto (fun k ↦ ∑ i, (u (ψ k)).1 i + (u (ψ k)).2) atTop
              (𝓝 (∑ i, ubar.1 i + ubar.2)) :=
            (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
              (continuous_apply i).tendsto ubar.1 |>.comp
                (continuous_fst.tendsto ubar |>.comp hu_lim)).add
              (continuous_snd.tendsto ubar |>.comp hu_lim)
          have h2 : Tendsto (fun k ↦ ‖pack (φ (ψ k))‖⁻¹ • z (φ (ψ k))) atTop (𝓝 0) := by
            simpa [zero_smul] using
              (tendsto_inv_atTop_zero.comp (hnorm_top.comp hψ.tendsto_atTop)).smul
                (hz_lim.comp (hφ.comp hψ).tendsto_atTop)
          have hcongr : (fun k ↦ ∑ i, (u (ψ k)).1 i + (u (ψ k)).2) =
              fun k ↦ ‖pack (φ (ψ k))‖⁻¹ • z (φ (ψ k)) := by
            ext k; dsimp [u, pack]
            rw [← Finset.smul_sum, ha_eq, ← smul_add]
            exact congrArg (‖pack (φ (ψ k))‖⁻¹ • ·) (hab (φ (ψ k)))
          rw [hcongr] at h1
          exact tendsto_nhds_unique h1 h2
        have hcard : 2 ≤ d + 2 := by omega
        let vec : Fin (d + 2) → H := Fin.snoc ubar.1 ubar.2
        have hvecK (j : Fin (d + 2)) : vec j ∈ K :=
          Fin.lastCases (by dsimp [vec]; simp [hubar2_mem])
            (fun i ↦ by dsimp [vec]; simp [hubar1_mem i]) j
        have hvec_sum : ∑ j, vec j = 0 := by
          rw [Fin.sum_univ_castSucc]
          simpa [vec] using hubar_sum
        have hall0 := (hK_pointed.2 (d + 2) vec hcard hvecK).1 hvec_sum
        have hubar0 : ubar = 0 := by
          ext i
          · have h1 := hall0 i.castSucc; simpa [vec] using h1
          · have h2 := hall0 (Fin.last (d + 1)); simpa [vec] using h2
        rw [hubar0, Metric.mem_sphere, dist_self] at hubar_sph
        norm_num at hubar_sph
      obtain ⟨pbar, _, φ, hφ, hp_lim⟩ :=
        (hpack_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
      have hw_cpt : IsCompact (Set.univ.pi fun _ : Fin (d + 1) ↦ Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      obtain ⟨wbar, hwbar_mem, ψ, hψ, hw_lim⟩ :=
        hw_cpt.tendsto_subseq (x := fun k ↦ w (φ k)) fun k i _ ↦
          ⟨hw_nn (φ k) i, hw_sum (φ k) ▸ Finset.single_le_sum (fun j _ ↦ hw_nn _ j)
            (Finset.mem_univ i)⟩
      have hwbar_sum : ∑ i, wbar i = 1 := by
        have h1 : Tendsto (fun k ↦ ∑ i, w (φ (ψ k)) i) atTop (𝓝 (∑ i, wbar i)) :=
          tendsto_finset_sum_nhds Finset.univ fun i _ ↦
            (continuous_apply i).tendsto wbar |>.comp hw_lim
        simp_rw [hw_sum] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      have hbbar_mem : pbar.2 ∈ K :=
        hK_closed.mem_of_tendsto
          ((continuous_snd.tendsto pbar |>.comp hp_lim).comp hψ.tendsto_atTop)
          (Eventually.of_forall fun k ↦ hb (φ (ψ k)))
      let sPos : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ 0 < wbar i
      have hsPos_sum : ∑ i ∈ sPos, wbar i = 1 := by
        rw [← hwbar_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < wbar i)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < wbar i), wbar i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hle := not_lt.1 (Finset.mem_filter.1 hi).2
          exact le_antisymm hle (hwbar_mem i (mem_univ i)).1
        linarith
      have hg_pos_mem : ∀ i ∈ sPos,
          (wbar i)⁻¹ • pbar.1 i ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
        intro i hi
        have hwi : 0 < wbar i := (Finset.mem_filter.1 hi).2
        have hw_ev : ∀ᶠ k in atTop, 0 < w (φ (ψ k)) i :=
          ((continuous_apply i).tendsto wbar |>.comp hw_lim).eventually (Ioi_mem_nhds hwi)
        have hinv_lim : Tendsto (fun k ↦ (w (φ (ψ k)) i)⁻¹) atTop (𝓝 (wbar i)⁻¹) :=
          (((continuous_apply i).tendsto wbar |>.comp hw_lim).inv₀ hwi.ne')
        have hp_i_lim : Tendsto (fun k ↦ w (φ (ψ k)) i • g (φ (ψ k)) i) atTop (𝓝 (pbar.1 i)) :=
          ((continuous_apply i).tendsto pbar.1 |>.comp
            (continuous_fst.tendsto pbar |>.comp hp_lim)).comp hψ.tendsto_atTop
        have hg_lim : Tendsto (fun k ↦ g (φ (ψ k)) i) atTop (𝓝 ((wbar i)⁻¹ • pbar.1 i)) := by
          have h1 := hinv_lim.smul hp_i_lim
          refine h1.congr' ?_
          filter_upwards [hw_ev] with k hk
          rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
        exact (VariationalAnalysis.isClosed_innerLimitingSubdiff f x).mem_of_tendsto hg_lim
          (Eventually.of_forall fun k ↦ hgL (φ (ψ k)) i)
      have ha_part : ∑ i ∈ sPos, pbar.1 i ∈
          convexHull ℝ (VariationalAnalysis.innerLimitingSubdiff f x) := by
        have heq : ∑ i ∈ sPos, pbar.1 i =
            sPos.centerMass wbar (fun i ↦ (wbar i)⁻¹ • pbar.1 i) := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hsPos_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hwi : 0 < wbar i := (Finset.mem_filter.1 hi).2
          rw [smul_smul, mul_inv_cancel₀ hwi.ne', one_smul]
        rw [heq]
        exact (convex_convexHull ℝ _).centerMass_mem
          (fun i hi ↦ (Finset.mem_filter.1 hi).2.le) (hsPos_sum.symm ▸ zero_lt_one)
          fun i hi ↦ subset_convexHull ℝ _ (hg_pos_mem i hi)
      have hb_part : pbar.2 + ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < wbar i), pbar.1 i ∈ K := by
        have hsum : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < wbar i), pbar.1 i ∈ K := by
          refine sum_mem_of_convex_isCone (convex_convexHull ℝ _) hK_cone _ fun i hi ↦ ?_
          have hwi0 : wbar i = 0 :=
            le_antisymm (not_lt.1 (Finset.mem_filter.1 hi).2) (hwbar_mem i (mem_univ i)).1
          have hw_lim_i : Tendsto (fun k ↦ w (φ (ψ k)) i) atTop (𝓝 0) := by
            have h1 : Tendsto (fun k ↦ w (φ (ψ k)) i) atTop (𝓝 (wbar i)) :=
              ((continuous_apply i).tendsto wbar).comp hw_lim
            rwa [hwi0] at h1
          have hp_i_lim : Tendsto (fun k ↦ w (φ (ψ k)) i • g (φ (ψ k)) i) atTop (𝓝 (pbar.1 i)) :=
            ((continuous_apply i).tendsto pbar.1 |>.comp
              (continuous_fst.tendsto pbar |>.comp hp_lim)).comp hψ.tendsto_atTop
          exact subset_convexHull ℝ _
            (mem_innerHorizonSubdiff_of_tendsto_nonneg_smul hf (fun k ↦ hw_nn (φ (ψ k)) i)
              hw_lim_i (fun k ↦ hgL (φ (ψ k)) i) hp_i_lim)
        have hcomb := (convex_convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x))
          (hK_cone.2 pbar.2 hbbar_mem 2 (by norm_num))
          (hK_cone.2 _ hsum 2 (by norm_num))
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
        convert hcomb using 1
        module
      have hz_eq : zbar = (∑ i ∈ sPos, pbar.1 i) +
          (pbar.2 + ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < wbar i), pbar.1 i) := by
        have h1 : Tendsto (fun k ↦ ∑ i, (pack (φ (ψ k))).1 i + (pack (φ (ψ k))).2) atTop
            (𝓝 (∑ i, pbar.1 i + pbar.2)) :=
          (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
            ((continuous_apply i).tendsto pbar.1 |>.comp
              (continuous_fst.tendsto pbar |>.comp hp_lim)).comp hψ.tendsto_atTop).add
            ((continuous_snd.tendsto pbar |>.comp hp_lim).comp hψ.tendsto_atTop)
        have hcongr : (fun k ↦ ∑ i, (pack (φ (ψ k))).1 i + (pack (φ (ψ k))).2) =
            fun k ↦ z (φ (ψ k)) := by
          ext k; dsimp [pack]; rw [ha_eq]; exact hab (φ (ψ k))
        rw [hcongr] at h1
        have hlim_eq : ∑ i, pbar.1 i + pbar.2 = zbar :=
          tendsto_nhds_unique h1 (hz_lim.comp (hφ.comp hψ).tendsto_atTop)
        rw [← hlim_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < wbar i)]
        abel
      rw [hz_eq]
      exact Set.add_mem_add ha_part hb_part
    exact closure_minimal subset_rfl hclosed_sum
  · rw [Set.not_nonempty_iff_eq_empty] at hlim
    simp [hlim]

/-- **Subdifferential Relationships — regular subderivative as support function**
(`thm:basic sd` (5)): if `f : H → EReal` is locally lsc and finite at `x` in finite dimension
and `∂̄ f(x) ≠ ∅`, then `d̂ f(x) = δ^*_{∂̄ f(x)}`. -/
theorem regularSubderiv_eq_supportFunEReal [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hne : (VariationalAnalysis.innerErealClarkeSubdiff f x).Nonempty) :
    regularSubderiv f x = supportFunEReal (VariationalAnalysis.innerErealClarkeSubdiff f x) := by
  ext d
  let C := VariationalAnalysis.innerErealClarkeSubdiff f x
  let N := VariationalAnalysis.limitingNormalCone (VariationalAnalysis.epigraph f) (x, (f x).toReal)
  have hC_closed : IsClosed C := VariationalAnalysis.isClosed_innerErealClarkeSubdiff f x
  have hC_conv : Convex ℝ C := VariationalAnalysis.convex_innerErealClarkeSubdiff f x
  have hclN_iff : ∀ μ : ℝ, (d, μ) ∈ regularTangentCone (VariationalAnalysis.epigraph f)
      (x, (f x).toReal) ↔ ∀ Φ ∈ closure (convexHull ℝ N), Φ (d, μ) ≤ 0 := by
    intro μ
    constructor
    · intro hT Φ hΦ
      have hconv_sub : convexHull ℝ N ⊆ {Ψ : (H × ℝ) →L[ℝ] ℝ | Ψ (d, μ) ≤ 0} :=
        convexHull_min (fun Ψ hΨ ↦ hT Ψ hΨ) fun Ψ₁ hΨ₁ Ψ₂ hΨ₂ a b ha hb _ ↦ by
          change (a • Ψ₁ + b • Ψ₂) (d, μ) ≤ 0
          simp only [add_apply, smul_apply, smul_eq_mul]
          nlinarith [show Ψ₁ (d, μ) ≤ 0 from hΨ₁, show Ψ₂ (d, μ) ≤ 0 from hΨ₂]
      exact (isClosed_le ((ContinuousLinearMap.apply ℝ ℝ (d, μ)).continuous)
        continuous_const).closure_subset_iff.2 hconv_sub hΦ
    · intro hcl Φ hΦ
      exact hcl Φ (subset_closure (subset_convexHull ℝ N hΦ))
  have hmem_iff : ∀ μ : ℝ, (d, μ) ∈ regularTangentCone (VariationalAnalysis.epigraph f)
      (x, (f x).toReal) ↔ ∀ g ∈ C, ⟪g, d⟫_ℝ ≤ μ := by
    intro μ
    rw [hclN_iff]
    constructor
    · intro hcl g hg
      have h1 := hcl (VariationalAnalysis.epigraphLinear (innerSL ℝ g)) hg.2.2
      simp only [VariationalAnalysis.epigraphLinear_apply, innerSL_apply_apply] at h1
      linarith
    · intro hsup Φ hΦ
      let u : H := (InnerProductSpace.toDual ℝ H).symm (Φ.comp (.inl ℝ H ℝ))
      let α : ℝ := Φ (0, 1)
      have hΦ_apply (v : H) (s : ℝ) : Φ (v, s) = ⟪u, v⟫_ℝ + α * s := by
        have hdecomp : (v, s) = (v, 0) + s • ((0 : H), (1 : ℝ)) := by ext <;> simp
        calc Φ (v, s) = Φ ((v, 0) + s • ((0 : H), (1 : ℝ))) := by rw [← hdecomp]
          _ = Φ (v, 0) + s * Φ (0, 1) := by rw [Φ.map_add, Φ.map_smul, smul_eq_mul]
          _ = ⟪u, v⟫_ℝ + α * s := by
              simp [u, α, InnerProductSpace.toDual_symm_apply]; ring
      have hα_le : α ≤ 0 := by
        obtain ⟨Ψ, hΨ_conv, hΨ_lim⟩ := mem_closure_iff_seq_limit.1 hΦ
        refine le_of_tendsto'
          (((ContinuousLinearMap.apply ℝ ℝ ((0 : H), (1 : ℝ))).continuous.tendsto _).comp hΨ_lim)
          fun n ↦ ?_
        have hsub : convexHull ℝ N ⊆ {Ξ : (H × ℝ) →L[ℝ] ℝ | Ξ (0, 1) ≤ 0} :=
          convexHull_min (fun Ξ hΞ ↦ ?_) fun Ξ₁ hΞ₁ Ξ₂ hΞ₂ a b ha hb _ ↦ by
            change (a • Ξ₁ + b • Ξ₂) (0, 1) ≤ 0
            simp only [add_apply, smul_apply, smul_eq_mul]
            nlinarith [show Ξ₁ (0, 1) ≤ 0 from hΞ₁, show Ξ₂ (0, 1) ≤ 0 from hΞ₂]
        · exact hsub (hΨ_conv n)
        · rcases hΞ with ⟨p, Θ, hmem, _, hΘ⟩
          refine le_of_tendsto'
            (((ContinuousLinearMap.apply ℝ ℝ ((0 : H), (1 : ℝ))).continuous.tendsto _).comp hΘ)
            fun m ↦ ?_
          have hm := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 (hmem m)
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨δ, hδ, hball⟩ := hm.2 ε hε
          let t : ℝ := δ / 2
          have hsubp : ((p m).1, (p m).2 + t) - (p m) = t • ((0 : H), (1 : ℝ)) := by ext <;> simp
          have hnorm : ‖((p m).1, (p m).2 + t) - (p m)‖ = t := by
            rw [hsubp, norm_smul, Real.norm_of_nonneg (half_pos hδ).le, Prod.norm_def]; simp [t]
          have hineq := hball ((p m).1, (p m).2 + t)
            (hm.1.trans (EReal.coe_le_coe_iff.2 (by dsimp [t]; linarith [half_pos hδ])))
            (by rw [hnorm]; exact half_lt_self hδ)
          rw [hnorm, hsubp, (Θ m).map_smul, smul_eq_mul] at hineq
          have hΘm : (Θ m) (0, 1) ≤ ε :=
            (mul_le_mul_iff_right₀ (half_pos hδ)).1 (by linarith : t * Θ m (0, 1) ≤ t * ε)
          simpa [Function.comp_def] using add_le_add_left hΘm 0
      rcases eq_or_lt_of_le hα_le with hα0 | hα_neg
      · have hu_hzn : u ∈ horizonCone C := by
          rw [horizonCone_innerErealClarkeSubdiff_eq hne]
          refine ⟨hf.ne_bot, hf.ne_top, ?_⟩
          have heq : (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H ℝ) = Φ := by
            ext <;> simp [innerSL_apply_apply, hΦ_apply, hα0]
          rwa [heq]
        rw [horizonCone_eq_recessionCone hC_conv hC_closed hne] at hu_hzn
        obtain ⟨g₀, hg₀⟩ := hne
        have hud_le : ⟪u, d⟫_ℝ ≤ 0 := by
          by_contra hpos
          push Not at hpos
          let t : ℝ := (|μ - ⟪g₀, d⟫_ℝ| + 1) / ⟪u, d⟫_ℝ
          have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
          have hle := hsup (g₀ + t • u) (Set.mem_recessionCone.1 hu_hzn g₀ hg₀ t ht)
          rw [inner_add_left, real_inner_smul_left] at hle
          have hcancel : t * ⟪u, d⟫_ℝ = |μ - ⟪g₀, d⟫_ℝ| + 1 := div_mul_cancel₀ _ hpos.ne'
          linarith [le_abs_self (μ - ⟪g₀, d⟫_ℝ)]
        rw [hΦ_apply, hα0, zero_mul, add_zero]
        exact hud_le
      · have hc : 0 < -α := neg_pos.2 hα_neg
        have hg_mem : (-α)⁻¹ • u ∈ C := by
          refine ⟨hf.ne_bot, hf.ne_top, ?_⟩
          have heq : VariationalAnalysis.epigraphLinear (innerSL ℝ ((-α)⁻¹ • u)) = (-α)⁻¹ • Φ := by
            ext
            · simp [VariationalAnalysis.epigraphLinear_apply, innerSL_apply_apply, hΦ_apply]
            · simp only [inv_neg, neg_smul, map_neg, map_smul, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.inr_apply, VariationalAnalysis.epigraphLinear_apply, neg_apply,
                smul_apply, coe_innerSL_apply, inner_zero_right, smul_eq_mul, mul_zero, neg_zero,
                zero_sub, ContinuousLinearMap.neg_comp, ContinuousLinearMap.smul_comp, neg_inj]
              exact (inv_mul_cancel₀ hα_neg.ne).symm
          rw [heq]
          let L : ((H × ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ((H × ℝ) →L[ℝ] ℝ) := (-α)⁻¹ • LinearMap.id
          have hcont : Continuous (fun Ξ : (H × ℝ) →L[ℝ] ℝ ↦ (-α)⁻¹ • Ξ) :=
            (continuous_const : Continuous fun _ : (H × ℝ) →L[ℝ] ℝ ↦ (-α)⁻¹).smul continuous_id
          have h1 : (-α)⁻¹ • Φ ∈ closure (L '' convexHull ℝ N) :=
            image_closure_subset_closure_image hcont ⟨Φ, hΦ, rfl⟩
          rw [L.image_convexHull] at h1
          exact closure_mono (convexHull_mono (by
            rintro _ ⟨_, hN, rfl⟩
            exact VariationalAnalysis.smul_mem_limitingNormalCone (inv_nonneg.2 hc.le) hN)) h1
        have hle := hsup ((-α)⁻¹ • u) hg_mem
        rw [real_inner_smul_left] at hle
        have hmul := mul_le_mul_of_nonneg_left hle hc.le
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
        rw [hΦ_apply]
        linarith
  rw [regularSubderiv_def]
  by_cases hbdd : BddAbove ((fun g ↦ ⟪g, d⟫_ℝ) '' C)
  · obtain ⟨g₀, hg₀⟩ := hne
    have hne_im : ((fun g ↦ ⟪g, d⟫_ℝ) '' C).Nonempty := ⟨⟪g₀, d⟫_ℝ, g₀, hg₀, rfl⟩
    let r : ℝ := sSup ((fun g ↦ ⟪g, d⟫_ℝ) '' C)
    have hset_eq : {μ : ℝ | (d, μ) ∈ regularTangentCone (VariationalAnalysis.epigraph f)
        (x, (f x).toReal)} = Set.Ici r := by
      ext μ
      rw [Set.mem_ofPred_eq, hmem_iff, Set.mem_Ici]
      constructor
      · intro hμ
        exact csSup_le hne_im (by rintro _ ⟨g, hg, rfl⟩; exact hμ g hg)
      · intro hr g hg
        exact (le_csSup hbdd ⟨g, hg, rfl⟩).trans hr
    rw [hset_eq]
    have h_lhs : sInf ((fun μ : ℝ ↦ (μ : EReal)) '' Set.Ici r) = (r : EReal) := by
      refine le_antisymm (sInf_le ⟨r, le_rfl, rfl⟩) (le_sInf ?_)
      rintro _ ⟨μ, hμ, rfl⟩
      exact EReal.coe_le_coe_iff.2 hμ
    have h_rhs : supportFunEReal C d = (r : EReal) := by
      refine le_antisymm (supportFunEReal_le fun g hg ↦ ?_) ?_
      · rw [real_inner_comm]
        exact EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨g, hg, rfl⟩)
      · refine le_of_forall_lt fun y hy ↦ ?_
        cases y with
        | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunEReal hg₀)
        | top => exact (not_lt_of_ge le_top hy).elim
        | coe y₀ =>
          rw [EReal.coe_lt_coe_iff] at hy
          obtain ⟨_, ⟨g, hg, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_im hy
          dsimp only at hgt
          rw [real_inner_comm] at hgt
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hgt) (le_supportFunEReal hg)
    rw [h_lhs, ← h_rhs]
  · have hemp : {μ : ℝ | (d, μ) ∈ regularTangentCone (VariationalAnalysis.epigraph f)
        (x, (f x).toReal)} = ∅ := by
      ext μ
      rw [Set.mem_ofPred_eq, hmem_iff]
      simp only [Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      by_contra hall
      push Not at hall
      exact hbdd ⟨μ, by rintro _ ⟨g, hg, rfl⟩; exact hall g hg⟩
    rw [hemp, image_empty, sInf_empty]
    symm
    rw [eq_top_iff]
    refine le_of_forall_lt fun y hy ↦ ?_
    cases y with
    | bot =>
      obtain ⟨g₀, hg₀⟩ := hne
      exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunEReal hg₀)
    | top => exact (lt_irrefl _ hy).elim
    | coe y₀ =>
      have hnot : ¬ ∀ g ∈ C, ⟪g, d⟫_ℝ ≤ y₀ := fun hall ↦
        hbdd ⟨y₀, by rintro _ ⟨g, hg, rfl⟩; exact hall g hg⟩
      push Not at hnot
      obtain ⟨g, hg, hgt⟩ := hnot
      rw [real_inner_comm] at hgt
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hgt) (le_supportFunEReal hg)

/-- **Minimum Norm Duality Theorem** (`thm:MND` [Nir61]): for a nonempty closed convex set `C` in
a Hilbert space `H` and any `z̄ ∈ H`,
`Metric.infDist z̄ C = sSup {r | ∃ v ∈ Metric.closedBall 0 1, δ^*_C(v) ≠ ⊤ ∧
  r = ⟪v, z̄⟫ - (δ^*_C(v)).toReal}`. -/
theorem infDist_eq_iSup_sub_supportFun [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (zbar : H) :
    Metric.infDist zbar C =
      sSup {r : ℝ | ∃ v ∈ Metric.closedBall (0 : H) 1,
        supportFunEReal C v ≠ ⊤ ∧ r = ⟪v, zbar⟫_ℝ - (supportFunEReal C v).toReal} := by
  obtain ⟨zhat, hzhatC, hzhat_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv zbar
  have hzhat_proj : ∀ y ∈ C, ⟪zbar - zhat, y - zhat⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hzhatC).1 hzhat_inf
  have hdist_eq : Metric.infDist zbar C = ‖zbar - zhat‖ := by
    refine le_antisymm (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hzhatC) ?_
    rw [Metric.le_infDist hne]
    intro y hy
    rw [dist_eq_norm]
    have hpy : ⟪zbar - zhat, y - zhat⟫_ℝ ≤ 0 := hzhat_proj y hy
    have hsq : ‖zbar - zhat‖ ^ 2 ≤ ‖zbar - y‖ ^ 2 := by
      have hdecomp : zbar - y = (zbar - zhat) - (y - zhat) := by abel
      have hnorm_sub : ‖(zbar - zhat) - (y - zhat)‖ ^ 2 =
          ‖zbar - zhat‖ ^ 2 - 2 * ⟪zbar - zhat, y - zhat⟫_ℝ + ‖y - zhat‖ ^ 2 :=
        norm_sub_sq_real (zbar - zhat) (y - zhat)
      rw [hdecomp, hnorm_sub]
      have hnn : 0 ≤ ‖y - zhat‖ ^ 2 := sq_nonneg _
      nlinarith
    nlinarith [norm_nonneg (zbar - zhat), norm_nonneg (zbar - y)]
  have h0_sup : supportFunEReal C 0 = 0 := by
    refine le_antisymm (supportFunEReal_le fun y _ ↦ by simp) ?_
    simpa using (le_supportFunEReal (v := (0 : H)) hzhatC)
  have hne_set : {r : ℝ | ∃ v ∈ Metric.closedBall (0 : H) 1,
      supportFunEReal C v ≠ ⊤ ∧ r = ⟪v, zbar⟫_ℝ - (supportFunEReal C v).toReal}.Nonempty :=
    ⟨-(supportFunEReal C 0).toReal, 0, Metric.mem_closedBall_self zero_le_one,
      by simp [h0_sup], by simp⟩
  have hbdd_set : BddAbove {r : ℝ | ∃ v ∈ Metric.closedBall (0 : H) 1,
      supportFunEReal C v ≠ ⊤ ∧ r = ⟪v, zbar⟫_ℝ - (supportFunEReal C v).toReal} := by
    refine ⟨‖zbar - zhat‖, ?_⟩
    rintro r ⟨v, hv, htop, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hge : ⟪v, zhat⟫_ℝ ≤ (supportFunEReal C v).toReal := by
      have h1 : (⟪v, zhat⟫_ℝ : EReal) ≤ supportFunEReal C v := le_supportFunEReal hzhatC
      have hbot : supportFunEReal C v ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) h1)
      exact EReal.coe_le_coe_iff.1 (by rwa [EReal.coe_toReal htop hbot])
    calc ⟪v, zbar⟫_ℝ - (supportFunEReal C v).toReal
        ≤ ⟪v, zbar⟫_ℝ - ⟪v, zhat⟫_ℝ := by linarith
      _ = ⟪v, zbar - zhat⟫_ℝ := (inner_sub_right v zbar zhat).symm
      _ ≤ ‖v‖ * ‖zbar - zhat‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖zbar - zhat‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = ‖zbar - zhat‖ := one_mul _
  rw [hdist_eq]
  refine le_antisymm ?_ (csSup_le hne_set fun r hr ↦ ?_)
  · by_cases hzero : zbar - zhat = 0
    · rw [hzero, norm_zero]
      refine le_csSup hbdd_set ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [h0_sup], ?_⟩
      simp [h0_sup]
    · have hpos : 0 < ‖zbar - zhat‖ := norm_pos_iff.2 hzero
      let v : H := ‖zbar - zhat‖⁻¹ • (zbar - zhat)
      have hv_ball : v ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
      have hsup_le : supportFunEReal C v ≤ (⟪v, zhat⟫_ℝ : EReal) := by
        refine supportFunEReal_le fun y hy ↦ ?_
        rw [EReal.coe_le_coe_iff]
        have h1 : ⟪v, y - zhat⟫_ℝ ≤ 0 := by
          rw [real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos.le) (hzhat_proj y hy)
        rw [inner_sub_right] at h1
        linarith
      have htop_v : supportFunEReal C v ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) hsup_le
      have hsup_eq : (supportFunEReal C v).toReal ≤ ⟪v, zhat⟫_ℝ := by
        have hbot : supportFunEReal C v ≠ ⊥ :=
          ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunEReal hzhatC))
        exact EReal.coe_le_coe_iff.1 (by rwa [EReal.coe_toReal htop_v hbot])
      refine le_trans ?_ (le_csSup hbdd_set ⟨v, hv_ball, htop_v, rfl⟩)
      have hv_diff : ⟪v, zbar⟫_ℝ - ⟪v, zhat⟫_ℝ = ‖zbar - zhat‖ := by
        rw [← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      linarith
  · rcases hr with ⟨v, hv, htop, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hge : ⟪v, zhat⟫_ℝ ≤ (supportFunEReal C v).toReal := by
      have h1 : (⟪v, zhat⟫_ℝ : EReal) ≤ supportFunEReal C v := le_supportFunEReal hzhatC
      have hbot : supportFunEReal C v ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) h1)
      exact EReal.coe_le_coe_iff.1 (by rwa [EReal.coe_toReal htop hbot])
    calc ⟪v, zbar⟫_ℝ - (supportFunEReal C v).toReal
        ≤ ⟪v, zbar⟫_ℝ - ⟪v, zhat⟫_ℝ := by linarith
      _ = ⟪v, zbar - zhat⟫_ℝ := (inner_sub_right v zbar zhat).symm
      _ ≤ ‖v‖ * ‖zbar - zhat‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖zbar - zhat‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = ‖zbar - zhat‖ := one_mul _

/-- **Minimum Norm Duality at the Origin** (`thm:MND`, `z̄ = 0`): for a nonempty closed convex set
`C` in a Hilbert space,
`⨅ v ∈ Metric.closedBall (0 : H) 1, supportFunEReal C v = (-Metric.infDist 0 C : EReal)`. -/
theorem iInf_supportFun_unitBall_eq_neg_infDist [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    (⨅ v ∈ Metric.closedBall (0 : H) 1, supportFunEReal C v) =
      ((-Metric.infDist 0 C : ℝ) : EReal) := by
  obtain ⟨zhat, hzhatC, hzhat_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  have hzhat_proj : ∀ y ∈ C, ⟪-zhat, y - zhat⟫_ℝ ≤ 0 := by
    simpa using (norm_eq_iInf_iff_real_inner_le_zero hconv hzhatC).1 hzhat_inf
  have hdist_eq : Metric.infDist 0 C = ‖zhat‖ := by
    refine le_antisymm
      (by simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hzhatC) ?_
    rw [Metric.le_infDist hne]
    intro y hy
    rw [dist_zero_left]
    have hpy : ⟪-zhat, y - zhat⟫_ℝ ≤ 0 := hzhat_proj y hy
    have hsq : ‖zhat‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hdecomp : y = zhat + (y - zhat) := by abel
      have hnorm_add : ‖zhat + (y - zhat)‖ ^ 2 =
          ‖zhat‖ ^ 2 + 2 * ⟪zhat, y - zhat⟫_ℝ + ‖y - zhat‖ ^ 2 :=
        norm_add_sq_real zhat (y - zhat)
      rw [hdecomp, hnorm_add]
      rw [inner_neg_left] at hpy
      have hnn : 0 ≤ ‖y - zhat‖ ^ 2 := sq_nonneg _
      nlinarith
    nlinarith [norm_nonneg zhat, norm_nonneg y]
  rw [hdist_eq]
  refine le_antisymm ?_ (le_iInf fun v ↦ le_iInf fun hv ↦ ?_)
  · by_cases hzero : zhat = 0
    · rw [hzero, norm_zero, neg_zero]
      have h0_sup : supportFunEReal C 0 = 0 := by
        refine le_antisymm (supportFunEReal_le fun y _ ↦ by simp) ?_
        simpa using (le_supportFunEReal (v := (0 : H)) hzhatC)
      exact (iInf₂_le 0 (Metric.mem_closedBall_self zero_le_one)).trans (by simp [h0_sup])
    · have hpos : 0 < ‖zhat‖ := norm_pos_iff.2 hzero
      let v : H := ‖zhat‖⁻¹ • (-zhat)
      have hv_ball : v ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hpos.le), norm_neg, inv_mul_cancel₀ hpos.ne']
      refine (iInf₂_le v hv_ball).trans (supportFunEReal_le fun y hy ↦ ?_)
      rw [EReal.coe_le_coe_iff]
      have h1 : ⟪v, y - zhat⟫_ℝ ≤ 0 := by
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos.le) (hzhat_proj y hy)
      rw [inner_sub_right] at h1
      have hvz : ⟪v, zhat⟫_ℝ = -‖zhat‖ := by
        rw [real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      linarith
  · rw [Metric.mem_closedBall, dist_zero_right] at hv
    refine le_trans ?_ (le_supportFunEReal (v := v) hzhatC)
    rw [EReal.coe_le_coe_iff]
    have h2 := real_inner_le_norm (-v) zhat
    rw [inner_neg_left, norm_neg] at h2
    have h3 : ‖v‖ * ‖zhat‖ ≤ 1 * ‖zhat‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    linarith

/-- **Minimum Norm Duality — Unique Maximizer** (`thm:MND`, `main.tex` lines 767–773):
for a nonempty closed convex set `C` in a Hilbert space `H` and `z̄ ∉ C`, there is a unique
nearest point `ẑ ∈ C` (`∀ y ∈ C, ⟪z̄ - ẑ, y - ẑ⟫ ≤ 0`), and
`v̄ := ‖z̄ - ẑ‖⁻¹ • (z̄ - ẑ)` is the unique maximizer of `⟪v, z̄⟫ - (δ^*_C(v)).toReal` on
`Metric.closedBall (0 : H) 1`, attaining `Metric.infDist z̄ C`. -/
theorem infDist_sub_supportFun_attained_unique [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) {zbar : H} (hzbar : zbar ∉ C) :
    ∃! zhat : H, zhat ∈ C ∧ (∀ y ∈ C, ⟪zbar - zhat, y - zhat⟫_ℝ ≤ 0) ∧
      ‖‖zbar - zhat‖⁻¹ • (zbar - zhat)‖ = 1 ∧
      supportFunEReal C (‖zbar - zhat‖⁻¹ • (zbar - zhat)) ≠ ⊤ ∧
      ⟪‖zbar - zhat‖⁻¹ • (zbar - zhat), zbar⟫_ℝ -
        (supportFunEReal C (‖zbar - zhat‖⁻¹ • (zbar - zhat))).toReal = Metric.infDist zbar C ∧
      ∀ v ∈ Metric.closedBall (0 : H) 1, supportFunEReal C v ≠ ⊤ →
        ⟪v, zbar⟫_ℝ - (supportFunEReal C v).toReal = Metric.infDist zbar C →
        v = ‖zbar - zhat‖⁻¹ • (zbar - zhat) := by
  obtain ⟨zhat, hzhatC, hzhat_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv zbar
  have hzhat_proj : ∀ y ∈ C, ⟪zbar - zhat, y - zhat⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hzhatC).1 hzhat_inf
  have huniq_proj :
      ∀ z' ∈ C, (∀ y ∈ C, ⟪zbar - z', y - z'⟫_ℝ ≤ 0) → z' = zhat := fun z' hz' hproj' ↦ by
    have h1 := hzhat_proj z' hz'
    have h2 := hproj' zhat hzhatC
    have hsq : ‖z' - zhat‖ ^ 2 ≤ 0 := by
      have heq : ‖z' - zhat‖ ^ 2 = ⟪zbar - zhat, z' - zhat⟫_ℝ + ⟪zbar - z', zhat - z'⟫_ℝ := by
        have hsub : zhat - z' = -(z' - zhat) := (neg_sub z' zhat).symm
        have hdiff : (zbar - zhat) - (zbar - z') = z' - zhat := by abel
        rw [hsub, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, hdiff,
          real_inner_self_eq_norm_sq]
      linarith
    have h0 : ‖z' - zhat‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (z' - zhat)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hdist_eq : Metric.infDist zbar C = ‖zbar - zhat‖ := by
    refine le_antisymm (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hzhatC) ?_
    rw [Metric.le_infDist hne]
    intro y hy
    rw [dist_eq_norm]
    have hdecomp : zbar - y = (zbar - zhat) - (y - zhat) := by abel
    have hsq : ‖zbar - zhat‖ ^ 2 ≤ ‖zbar - y‖ ^ 2 := by
      have hnorm_sub := norm_sub_sq_real (zbar - zhat) (y - zhat)
      rw [hdecomp, hnorm_sub]
      nlinarith [hzhat_proj y hy, sq_nonneg ‖y - zhat‖]
    nlinarith [norm_nonneg (zbar - zhat), norm_nonneg (zbar - y)]
  have hne0 : zbar - zhat ≠ 0 := sub_ne_zero.2 fun h ↦ hzbar (h ▸ hzhatC)
  have hpos : 0 < ‖zbar - zhat‖ := norm_pos_iff.2 hne0
  let vbar : H := ‖zbar - zhat‖⁻¹ • (zbar - zhat)
  have hvbar_n : ‖vbar‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  have hsup_le : supportFunEReal C vbar ≤ (⟪vbar, zhat⟫_ℝ : EReal) :=
    supportFunEReal_le fun y hy ↦ by
      rw [EReal.coe_le_coe_iff]
      have h1 : ⟪vbar, y - zhat⟫_ℝ ≤ 0 := by
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos.le) (hzhat_proj y hy)
      rw [inner_sub_right] at h1
      linarith
  have htop : supportFunEReal C vbar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hsup_le
  have hbot : supportFunEReal C vbar ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunEReal hzhatC))
  have hsup_eq : (supportFunEReal C vbar).toReal = ⟪vbar, zhat⟫_ℝ := le_antisymm
    (EReal.coe_le_coe_iff.1 (by rwa [EReal.coe_toReal htop hbot]))
    (EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal htop hbot]; exact le_supportFunEReal hzhatC))
  have hval : ⟪vbar, zbar⟫_ℝ - (supportFunEReal C vbar).toReal = Metric.infDist zbar C := by
    rw [hsup_eq, hdist_eq, ← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hpos.ne']
  refine ⟨zhat, ⟨hzhatC, hzhat_proj, hvbar_n, htop, hval, fun v hv hvtop hveq ↦ ?_⟩,
    fun z' ⟨hz'C, hproj', _⟩ ↦ huniq_proj z' hz'C hproj'⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hvbot : supportFunEReal C v ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunEReal hzhatC))
  have hv_le : ⟪v, zhat⟫_ℝ ≤ (supportFunEReal C v).toReal :=
    EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal hvtop hvbot]; exact le_supportFunEReal hzhatC)
  have hinner_ge : ‖zbar - zhat‖ ≤ ⟪v, zbar - zhat⟫_ℝ := by
    rw [inner_sub_right]; linarith [hdist_eq]
  have hdiff_sq : ‖v - vbar‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hvbar_n, real_inner_smul_right]
    have hcs := real_inner_le_norm v (zbar - zhat)
    have hv_norm1 : 1 ≤ ‖v‖ := by nlinarith
    have hvv : ‖v‖ ^ 2 ≤ 1 := by nlinarith
    have hmul : 2 * (‖zbar - zhat‖⁻¹ * ⟪v, zbar - zhat⟫_ℝ) ≥ 2 := by
      have : 1 ≤ ‖zbar - zhat‖⁻¹ * ⟪v, zbar - zhat⟫_ℝ := by
        rw [← inv_mul_cancel₀ hpos.ne']
        exact mul_le_mul_of_nonneg_left hinner_ge (inv_nonneg.2 hpos.le)
      linarith
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (by nlinarith [norm_nonneg (v - vbar)]) (norm_nonneg _)))

/-- **Steepest Descent Duality** (`cor:sd dual` [Burke83, Theorem 2.8]): if `f : H → EReal` is
locally lsc and finite at `x` in finite dimension and `∂ f(x) ≠ ∅`, then
`⨅ d ∈ Metric.closedBall (0 : H) 1, d̂ f(x)(d) = -Metric.infDist 0 (∂̄ f(x))`. -/
theorem iInf_regularSubderiv_unitBall_eq_neg_infDist [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hne : (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty) :
    (⨅ d ∈ Metric.closedBall (0 : H) 1, regularSubderiv f x d) =
      ((-Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff f x) : ℝ) : EReal) := by
  have hneC : (VariationalAnalysis.innerErealClarkeSubdiff f x).Nonempty :=
    (nonempty_innerErealClarkeSubdiff_iff_nonempty_innerLimitingSubdiff hf).2 hne
  rw [regularSubderiv_eq_supportFunEReal hf hneC]
  exact iInf_supportFun_unitBall_eq_neg_infDist hneC
    (VariationalAnalysis.isClosed_innerErealClarkeSubdiff f x)
    (VariationalAnalysis.convex_innerErealClarkeSubdiff f x)

/-- **Steepest Descent Direction Formula** (`cor:sd dual` [Burke83, Theorem 2.8]): under the
hypotheses of `iInf_regularSubderiv_unitBall_eq_neg_infDist`, there is a unique projection
`p = proj_{∂̄ f(x)}(0)` and `d̄_x := -‖p‖⁻¹ • p` attains the minimum in
`⨅ d ∈ Metric.closedBall 0 1, d̂ f(x)(d)` (and is the unique minimizer when `0 ∉ ∂̄ f(x)`). -/
theorem steepestDescent_minimizer_eq_neg_unit_proj [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hne : (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty) :
    ∃! p : H, p ∈ VariationalAnalysis.innerErealClarkeSubdiff f x ∧
      (∀ y ∈ VariationalAnalysis.innerErealClarkeSubdiff f x, ⟪-p, y - p⟫_ℝ ≤ 0) ∧
      (-‖p‖⁻¹ • p) ∈ Metric.closedBall (0 : H) 1 ∧
      regularSubderiv f x (-‖p‖⁻¹ • p) =
        ((-Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff f x) : ℝ) : EReal) ∧
      ((0 : H) ∉ VariationalAnalysis.innerErealClarkeSubdiff f x →
        ‖-‖p‖⁻¹ • p‖ = 1 ∧
        ∀ d ∈ Metric.closedBall (0 : H) 1,
          regularSubderiv f x d =
            ((-Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff f x) : ℝ) : EReal) →
          d = -‖p‖⁻¹ • p) := by
  let C := VariationalAnalysis.innerErealClarkeSubdiff f x
  have hneC : C.Nonempty :=
    (nonempty_innerErealClarkeSubdiff_iff_nonempty_innerLimitingSubdiff hf).2 hne
  have hclC : IsClosed C := VariationalAnalysis.isClosed_innerErealClarkeSubdiff f x
  have hconvC : Convex ℝ C := VariationalAnalysis.convex_innerErealClarkeSubdiff f x
  have hreg : regularSubderiv f x = supportFunEReal C := regularSubderiv_eq_supportFunEReal hf hneC
  by_cases h0C : (0 : H) ∈ C
  · refine ⟨0, ⟨h0C, fun y _ ↦ by simp, by simp, ?_, fun hnot ↦ (hnot h0C).elim⟩,
        fun p ⟨hpC, hproj, _⟩ ↦ ?_⟩
    · rw [Metric.infDist_zero_of_mem h0C, neg_zero, EReal.coe_zero, hreg]
      simp only [norm_zero, inv_zero, neg_zero, zero_smul]
      exact le_antisymm (supportFunEReal_le fun y _ ↦ by simp)
        (by simpa using le_supportFunEReal (v := 0) h0C)
    · have hp0 := hproj 0 h0C
      simp only [zero_sub, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_self_eq_norm_sq] at hp0
      exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg p]) (norm_nonneg p))
  · obtain ⟨p, ⟨hpC, hproj, hvn, htop, hval, huniq_v⟩, _⟩ :=
      infDist_sub_supportFun_attained_unique hneC hclC hconvC h0C
    have hdbar_eq : -‖p‖⁻¹ • p = ‖(0 : H) - p‖⁻¹ • ((0 : H) - p) := by
      simp [norm_neg, smul_neg, neg_smul]
    have hbot : supportFunEReal C (-‖p‖⁻¹ • p) ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunEReal hpC))
    have htop' : supportFunEReal C (-‖p‖⁻¹ • p) ≠ ⊤ := by rwa [hdbar_eq]
    have hproj_neg : ∀ y ∈ C, ⟪-p, y - p⟫_ℝ ≤ 0 := fun y hy ↦ by
      simpa only [zero_sub] using hproj y hy
    refine ⟨p, ⟨hpC, hproj_neg, ?_, ?_, fun _ ↦ ⟨?_, fun d hd hdeq ↦ ?_⟩⟩,
        fun p' ⟨hp'C, hproj', _⟩ ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hdbar_eq, hvn]
    · rw [hreg, ← EReal.coe_toReal htop' hbot, hdbar_eq]
      congr 1
      have h0 : -(supportFunEReal C (‖(0 : H) - p‖⁻¹ • ((0 : H) - p))).toReal =
          Metric.infDist 0 C := by
        simpa only [inner_zero_right, zero_sub] using hval
      change (supportFunEReal C (‖(0 : H) - p‖⁻¹ • ((0 : H) - p))).toReal =
        -Metric.infDist 0 C
      linarith
    · rw [hdbar_eq, hvn]
    · rw [hreg] at hdeq
      have hdv : supportFunEReal C d ≠ ⊤ := by rw [hdeq]; exact EReal.coe_ne_top _
      have hdeq' : ⟪d, (0 : H)⟫_ℝ - (supportFunEReal C d).toReal = Metric.infDist 0 C := by
        change supportFunEReal C d = ((-Metric.infDist 0 C : ℝ) : EReal) at hdeq
        simp only [inner_zero_right, zero_sub, hdeq, EReal.toReal_coe, neg_neg]
      simpa [hdbar_eq] using huniq_v d hd hdv hdeq'
    · have h1 := hproj_neg p' hp'C
      have h2 := hproj' p hpC
      have hsq : ‖p' - p‖ ^ 2 ≤ 0 := by
        have hdiff : p - p' = -(p' - p) := (neg_sub p' p).symm
        rw [hdiff, inner_neg_right, inner_neg_left, neg_neg] at h2
        rw [inner_neg_left] at h1
        rw [← real_inner_self_eq_norm_sq, inner_sub_left]
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1
        (le_antisymm (by nlinarith [norm_nonneg (p' - p)]) (norm_nonneg _)))

/-- **Interior Domain Equivalence for Regular Subderivative** (`lem:interior equiv`): if
`f : H → EReal` is locally lsc and finite at `x` in finite dimension and `∂ f(x) ≠ ∅`, then
`interior (polarSet (∂̄^∞ f(x))) = interior {d | regularSubderiv f x d < ⊤}`. -/
theorem interior_polarSet_horizonSubdiff_eq_interior_dom_regularSubderiv [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hne : (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty) :
    interior (polarSet (innerErealClarkeHorizonSubdiff f x)) =
      interior {d : H | regularSubderiv f x d < ⊤} := by
  let C := VariationalAnalysis.innerErealClarkeSubdiff f x
  have hneC : C.Nonempty :=
    (nonempty_innerErealClarkeSubdiff_iff_nonempty_innerLimitingSubdiff hf).2 hne
  have hC_closed : IsClosed C := VariationalAnalysis.isClosed_innerErealClarkeSubdiff f x
  have hC_conv : Convex ℝ C := VariationalAnalysis.convex_innerErealClarkeSubdiff f x
  have hdom_eq : {d : H | regularSubderiv f x d < ⊤} = barrierCone C := by
    ext d
    rw [regularSubderiv_eq_supportFunEReal hf hneC]
    simp only [Set.mem_ofPred_eq, mem_barrierCone_iff]
    constructor
    · intro hlt
      by_contra hnot
      push Not at hnot
      have htop : supportFunEReal C d = ⊤ := by
        rw [eq_top_iff]
        refine le_of_forall_lt fun y hy ↦ ?_
        cases y with
        | bot =>
          obtain ⟨g₀, hg₀⟩ := hneC
          exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunEReal hg₀)
        | top => exact (lt_irrefl _ hy).elim
        | coe y₀ =>
          obtain ⟨g, hg, hgt⟩ := hnot y₀
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hgt) (le_supportFunEReal hg)
      rw [htop] at hlt
      exact (lt_irrefl _ hlt).elim
    · rintro ⟨M, hM⟩
      refine lt_of_le_of_lt (supportFunEReal_le fun g hg ↦ ?_) (EReal.coe_lt_top M)
      exact EReal.coe_le_coe_iff.2 (hM g hg)
  rw [hdom_eq, ← horizonCone_innerErealClarkeSubdiff_eq hneC,
    ← closure_barrierCone_eq_polarSet_horizonCone hneC hC_closed hC_conv]
  by_cases hint_ne : (interior (barrierCone C)).Nonempty
  · exact Convex.interior_closure_eq_interior_of_nonempty_interior (convex_barrierCone C) hint_ne
  · have hcl_emp : interior (closure (barrierCone C)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty,
        (convex_barrierCone C).closure.interior_nonempty_iff_affineSpan_eq_top,
        ← intrinsicClosure_eq_closure ℝ, affineSpan_intrinsicClosure,
        ← (convex_barrierCone C).interior_nonempty_iff_affineSpan_eq_top]
      exact hint_ne
    rw [hcl_emp, Set.not_nonempty_iff_eq_empty.1 hint_ne]

/-- **Continuity of Regular Subderivative on Interior Polar Cone** (`lem:interior equiv`):
under the hypotheses of `interior_polarSet_horizonSubdiff_eq_interior_dom_regularSubderiv`,
`d ↦ (d̂ f(x)(d)).toReal` is continuous on `interior (polarSet (∂̄^∞ f(x)))`. -/
theorem continuousOn_regularSubderiv_toReal_interior_polarSet [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x)
    (hne : (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty) :
    ContinuousOn (fun d : H ↦ (regularSubderiv f x d).toReal)
      (interior (polarSet (innerErealClarkeHorizonSubdiff f x))) := by
  let U := interior (polarSet (innerErealClarkeHorizonSubdiff f x))
  let C := VariationalAnalysis.innerErealClarkeSubdiff f x
  have hneC : C.Nonempty :=
    (nonempty_innerErealClarkeSubdiff_iff_nonempty_innerLimitingSubdiff hf).2 hne
  obtain ⟨g₀, hg₀⟩ := hneC
  have hU_sub : U ⊆ {d : H | regularSubderiv f x d < ⊤} := by
    have hdom := interior_polarSet_horizonSubdiff_eq_interior_dom_regularSubderiv hf hne
    exact fun d hd ↦ interior_subset (hdom ▸ hd)
  have hconv_on : ConvexOn ℝ U (fun d : H ↦ (regularSubderiv f x d).toReal) := by
    refine ⟨(convex_polarSet _).interior, fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
    have hd_mem : a • d₁ + b • d₂ ∈ U := (convex_polarSet _).interior hd₁ hd₂ ha hb hab
    have hfin (d : H) (hd : d ∈ U) :
        ((regularSubderiv f x d).toReal : EReal) = regularSubderiv f x d := by
      have htop : regularSubderiv f x d ≠ ⊤ := (hU_sub hd).ne
      have hbot : regularSubderiv f x d ≠ ⊥ := by
        rw [regularSubderiv_eq_supportFunEReal hf ⟨g₀, hg₀⟩]
        exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunEReal hg₀))
      exact EReal.coe_toReal htop hbot
    have hall_le : supportFunEReal (VariationalAnalysis.innerErealClarkeSubdiff f x)
        (a • d₁ + b • d₂) ≤ ((a * (regularSubderiv f x d₁).toReal +
          b * (regularSubderiv f x d₂).toReal : ℝ) : EReal) := by
      refine supportFunEReal_le fun g hg ↦ ?_
      rw [EReal.coe_le_coe_iff]
      have hd1_le : (⟪d₁, g⟫_ℝ : EReal) ≤ regularSubderiv f x d₁ := by
        rw [regularSubderiv_eq_supportFunEReal hf ⟨g₀, hg₀⟩]
        exact le_supportFunEReal hg
      have hd2_le : (⟪d₂, g⟫_ℝ : EReal) ≤ regularSubderiv f x d₂ := by
        rw [regularSubderiv_eq_supportFunEReal hf ⟨g₀, hg₀⟩]
        exact le_supportFunEReal hg
      rw [← hfin d₁ hd₁, EReal.coe_le_coe_iff] at hd1_le
      rw [← hfin d₂ hd₂, EReal.coe_le_coe_iff] at hd2_le
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    have hcoe_le : regularSubderiv f x (a • d₁ + b • d₂) ≤
        ((a * (regularSubderiv f x d₁).toReal +
          b * (regularSubderiv f x d₂).toReal : ℝ) : EReal) := by
      conv_lhs => rw [regularSubderiv_eq_supportFunEReal hf ⟨g₀, hg₀⟩]
      exact hall_le
    rw [← hfin _ hd_mem, EReal.coe_le_coe_iff] at hcoe_le
    simpa [smul_eq_mul] using hcoe_le
  exact ConvexOn.continuousOn isOpen_interior hconv_on

end SteepestDescent

end Papers.arxiv_2107_04918
