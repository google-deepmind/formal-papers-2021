module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00902.TruncationCutoff

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tight Sublinear Distributions and Compact-Convex Credal Representation (eq. `(4.1)`)

This module formalizes the tightness criterion `IsTightDist` and the Hu–Li / Li–Lin compact-convex
credal set representation (eq. `(4.1)`) for sublinear distributions on $\mathbb{R}$ in Section 4
of Li and Zong (`arXiv:2106.00902`), proving via one-point compactification `OnePoint ℝ`, the
Riesz–Markov–Kakutani theorem, and Hahn–Banach separation in `WeakDual ℝ (ℝ →ᵇ ℝ)` that every
random variable $X \in \mathcal{H}$ is automatically tight (`IsTightDist.of_mem_vars`) and admits
a unique nonempty, convex, narrowly compact set $\mathcal{P}_0$ of Borel probability measures on
$\mathbb{R}$ such that $\mathbb{E}[\varphi(X)] = \mathbb{E}^{\mathcal{P}_0}[\varphi]$ for all
$\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_2106_00902.IsTightDist`: tightness of the sublinear distribution of $X$.
* `Papers.arxiv_2106_00902.IsTightDist.of_mem_vars`: every $X \in \mathcal{H}$ automatically
  satisfies `IsTightDist S X` via $|X| \in \mathcal{H}$ and Markov's inequality.
* `Papers.arxiv_2106_00902.IsTightDist.of_psiCutoff_tendsto`: vanishing of
  $\mathbb{E}[\psi_n(X)]$ as $n \to \infty$ implies tightness of $X$.
* `Papers.arxiv_2106_00902.exp_comp_eq_upperExpectation_of_boundedLip_eq`: extension of
  $C_{b,\mathrm{Lip}}(\mathbb{R})$ expectation identities to $C_b(\mathbb{R})$ test functions
  whose compositions lie in $\mathcal{H}$.
* `Papers.arxiv_2106_00902.exists_weaklyCompact_convex_credal_rep`: existence and uniqueness of a
  nonempty, convex, narrowly compact credal set $\mathcal{P}_0$ representing
  $\mathbb{E}[\varphi(X)]$ for all $\varphi \in C_{b,\mathrm{Lip}}(\mathbb{R})$ (eq. `(4.1)`).

## Source correspondence

* Section 4, equation `(4.1)` (`main.tex` lines 324–329): `IsTightDist`,
  `IsTightDist.of_mem_vars`, `IsTightDist.of_psiCutoff_tendsto`,
  `exists_weaklyCompact_convex_credal_rep`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Topology

namespace Papers.arxiv_2106_00902

/-! ### 5. Hu–Li / Li–Lin compact-convex credal representation (eq. `(4.1)`) -/

section TightnessDef

/-- Tightness of the sublinear distribution of `X` under `S` (`(4.1)`):
for every `ε > 0`, there exists `M > 0` such that `𝔼[max 0 (min 1 (|X| - M))] < ε`. -/
def IsTightDist {Ω : Type*} (S : SublinearExpectationSpace Ω) (X : Ω → ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ S.exp (fun ω ↦ max 0 (min 1 (|X ω| - M))) < ε

/-- Definitional unfolding of `IsTightDist S X`. -/
theorem isTightDist_def {Ω : Type*} (S : SublinearExpectationSpace Ω) (X : Ω → ℝ) :
    IsTightDist S X =
      (∀ ε > 0, ∃ M : ℝ, 0 < M ∧ S.exp (fun ω ↦ max 0 (min 1 (|X ω| - M))) < ε) := by
  rfl

/-- Characterization of `IsTightDist S X`. -/
@[simp, grind =] theorem isTightDist_iff {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : Ω → ℝ} :
    IsTightDist S X ↔
      ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ S.exp (fun ω ↦ max 0 (min 1 (|X ω| - M))) < ε := by
  rfl

/-- Every random variable `X ∈ S.vars` on a sublinear expectation space automatically has a tight
sublinear distribution (`|X| ∈ S.vars` yields `𝔼[max 0 (min 1 (|X| - M))] ≤ 𝔼[|X|] / M`). -/
theorem IsTightDist.of_mem_vars {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : Ω → ℝ} (hX : X ∈ S.vars) :
    IsTightDist S X := by
  intro ε hε
  have habs : (fun ω ↦ |X ω|) ∈ S.vars := S.abs_mem X hX
  set a : ℝ := S.exp (fun ω ↦ |X ω|)
  have ha : 0 ≤ a := S.const_le_exp_of_const_le habs (fun ω ↦ abs_nonneg (X ω))
  let M : ℝ := (a + 1) / ε
  have hM : 0 < M := by positivity
  have hcomp : ∀ (ψ : ℝ → ℝ), IsBoundedLip ψ → ψ ∘ X ∈ S.vars := fun ψ hψ ↦
    S.comp_lip_mem (fun v : Fin 1 → ℝ ↦ ψ (v 0))
      (hψ.comp (LipschitzWith.of_dist_le_mul fun u v ↦ by
        calc dist (u 0) (v 0) ≤ dist u v := dist_le_pi_dist u v 0
          _ = ↑(1 : NNReal) * dist u v := by simp))
      (fun _ ↦ X) (fun _ ↦ hX)
  have hramp_mem : (fun ω ↦ max 0 (min 1 (|X ω| - M))) ∈ S.vars :=
    hcomp _ (isBoundedLip_rampUp M)
  have hsmul_mem : M⁻¹ • (fun ω ↦ |X ω|) ∈ S.vars := S.vars.smul_mem M⁻¹ habs
  have hpt : (fun ω ↦ max 0 (min 1 (|X ω| - M))) ≤ M⁻¹ • (fun ω ↦ |X ω|) := by
    intro ω
    change max 0 (min 1 (|X ω| - M)) ≤ M⁻¹ * |X ω|
    rcases le_or_gt |X ω| M with hle | hgt
    · have hmin0 : min 1 (|X ω| - M) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left hmin0]
      exact mul_nonneg (inv_nonneg.mpr hM.le) (abs_nonneg (X ω))
    · have h1 : 1 < M⁻¹ * |X ω| := by
        rw [inv_mul_eq_div, one_lt_div hM]
        exact hgt
      exact (max_le zero_le_one (min_le_left _ _)).trans h1.le
  refine ⟨M, hM, ?_⟩
  have hmono := (S.mono hramp_mem hsmul_mem hpt).trans_eq (S.pos_hom (inv_nonneg.mpr hM.le) habs)
  have hlt : M⁻¹ * a < ε := by
    have hinv : M⁻¹ = ε / (a + 1) := by simp [M]
    rw [hinv, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < a + 1)]
    nlinarith
  exact hmono.trans_lt hlt

end TightnessDef

end Papers.arxiv_2106_00902

end

section OnePointHelpers

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Topology

namespace Papers.arxiv_2106_00902

private lemma uniformContinuous_onePoint_coe (f : C(OnePoint ℝ, ℝ)) :
    UniformContinuous (fun x : ℝ ↦ f (x : OnePoint ℝ)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hinf := OnePoint.continuousAt_infty.mp (f.continuous.continuousAt (x := OnePoint.infty))
    (Metric.ball (f OnePoint.infty) (ε / 2)) (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨t, _, ht_comp, ht_maps⟩ := hinf
  obtain ⟨R₀, hR₀⟩ := ht_comp.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hcomp_uc : UniformContinuousOn (fun x : ℝ ↦ f (x : OnePoint ℝ))
      (Set.Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (f.continuous.comp OnePoint.continuous_coe).continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hcomp_uc ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun {x y} hxy ↦ ?_⟩
  have hxy_d1 : dist x y < δ₁ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy_1 : dist x y < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  by_cases hxR : |x| ≤ R
  · have hxI : x ∈ Set.Icc (-(R + 1)) (R + 1) := abs_le.mp (hxR.trans (by linarith))
    have hyI : y ∈ Set.Icc (-(R + 1)) (R + 1) := by
      refine abs_le.mp ?_
      have htri : |y| ≤ |x| + |y - x| := by
        simpa [sub_add_cancel] using abs_add_le x (y - x)
      rw [Real.dist_eq, abs_sub_comm] at hxy_1
      linarith
    exact hδ₁ x hxI y hyI hxy_d1
  · by_cases hyR : |y| ≤ R
    · have hyI : y ∈ Set.Icc (-(R + 1)) (R + 1) := abs_le.mp (hyR.trans (by linarith))
      have hxI : x ∈ Set.Icc (-(R + 1)) (R + 1) := by
        refine abs_le.mp ?_
        have htri : |x| ≤ |y| + |x - y| := by
          simpa [sub_add_cancel] using abs_add_le y (x - y)
        rw [Real.dist_eq] at hxy_1
        linarith
      exact hδ₁ x hxI y hyI hxy_d1
    · push Not at hxR hyR
      have hxt : x ∉ t := fun hxt ↦ by
        have hmem := hR₀ hxt
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
        linarith [le_max_left R₀ (1 : ℝ)]
      have hyt : y ∉ t := fun hyt ↦ by
        have hmem := hR₀ hyt
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
        linarith [le_max_left R₀ (1 : ℝ)]
      have hfx : dist (f (x : OnePoint ℝ)) (f OnePoint.infty) < ε / 2 :=
        Metric.mem_ball.mp (ht_maps hxt)
      have hfy : dist (f (y : OnePoint ℝ)) (f OnePoint.infty) < ε / 2 :=
        Metric.mem_ball.mp (ht_maps hyt)
      calc dist (f (x : OnePoint ℝ)) (f (y : OnePoint ℝ))
        _ ≤ dist (f (x : OnePoint ℝ)) (f OnePoint.infty) +
              dist (f OnePoint.infty) (f (y : OnePoint ℝ)) := dist_triangle _ _ _
        _ = dist (f (x : OnePoint ℝ)) (f OnePoint.infty) +
              dist (f (y : OnePoint ℝ)) (f OnePoint.infty) := by rw [dist_comm (f OnePoint.infty)]
        _ < ε / 2 + ε / 2 := add_lt_add hfx hfy
        _ = ε := add_halves ε

private lemma exists_isBoundedLip_dist_le_of_uniformContinuous {g : ℝ → ℝ}
    (hg : UniformContinuous g) (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, IsBoundedLip φ ∧ ∀ x : ℝ, |φ x - g x| ≤ ε := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ x, |g x| ≤ C := fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hg ε hε
  let K : NNReal := ⟨(2 * C + 1) / δ, by positivity⟩
  let φ : ℝ → ℝ := fun x ↦ sInf (Set.range fun y : ℝ ↦ g y + (K : ℝ) * |x - y|)
  have hbelow : ∀ x : ℝ, BddBelow (Set.range fun y : ℝ ↦ g y + (K : ℝ) * |x - y|) := fun x ↦ by
    refine ⟨-C, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hgy : -C ≤ g y := (abs_le.mp (hC y)).1
    have hK : 0 ≤ (K : ℝ) * |x - y| := mul_nonneg K.coe_nonneg (abs_nonneg _)
    linarith
  have hle_g : ∀ x : ℝ, φ x ≤ g x := fun x ↦
    csInf_le (hbelow x) ⟨x, by simp⟩
  have hge_g : ∀ x : ℝ, g x - ε ≤ φ x := fun x ↦ by
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    by_cases hxy : |x - y| < δ
    · have hdist : dist (g x) (g y) < ε := hδ (by simpa [Real.dist_eq] using hxy)
      rw [Real.dist_eq] at hdist
      have hK : 0 ≤ (K : ℝ) * |x - y| := mul_nonneg K.coe_nonneg (abs_nonneg _)
      linarith [(abs_lt.mp hdist).2]
    · push Not at hxy
      have hKd : 2 * C + 1 ≤ (K : ℝ) * δ := by
        change 2 * C + 1 ≤ ((2 * C + 1) / δ) * δ
        rw [div_mul_cancel₀ _ hδ_pos.ne']
      have hKx : 2 * C + 1 ≤ (K : ℝ) * |x - y| :=
        hKd.trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
      have hgx : g x ≤ C := (abs_le.mp (hC x)).2
      have hgy : -C ≤ g y := (abs_le.mp (hC y)).1
      linarith
  refine ⟨φ, isBoundedLip_iff.mpr ⟨⟨C + ε, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩, ⟨K, ?_⟩⟩,
    fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [(abs_le.mp (hC x)).1, hge_g x]
  · linarith [(abs_le.mp (hC x)).2, hle_g x]
  · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hstep : ∀ a b : ℝ, φ a - φ b ≤ (K : ℝ) * |a - b| := fun a b ↦ by
      have hsub : φ a - (K : ℝ) * |a - b| ≤ φ b := by
        refine le_csInf (range_nonempty _) ?_
        rintro _ ⟨y, rfl⟩
        have hle : φ a ≤ g y + (K : ℝ) * |a - y| := csInf_le (hbelow a) ⟨y, rfl⟩
        have htri : |a - y| ≤ |a - b| + |b - y| := by
          simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - y)
        have hmul : (K : ℝ) * |a - y| ≤ (K : ℝ) * |a - b| + (K : ℝ) * |b - y| := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left htri K.coe_nonneg
        linarith
      linarith
    exact abs_le.mpr ⟨by have := hstep x₂ x₁; rw [abs_sub_comm] at this; linarith, hstep x₁ x₂⟩
  · linarith [hge_g x]
  · linarith [hle_g x]

private noncomputable def onePointUpperExp {Ω : Type*} (S : SublinearExpectationSpace Ω)
    (X : Ω → ℝ) (f : C(OnePoint ℝ, ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ (φ : ℝ → ℝ) (C : ℝ), IsBoundedLip φ ∧
    (∀ x : ℝ, |φ x - f (x : OnePoint ℝ)| ≤ C) ∧ r = S.exp (φ ∘ X) + C}

private lemma onePointUpperExp_nonempty {Ω : Type*} (S : SublinearExpectationSpace Ω)
    (X : Ω → ℝ) (f : C(OnePoint ℝ, ℝ)) :
    {r : ℝ | ∃ (φ : ℝ → ℝ) (C : ℝ), IsBoundedLip φ ∧
      (∀ x : ℝ, |φ x - f (x : OnePoint ℝ)| ≤ C) ∧ r = S.exp (φ ∘ X) + C}.Nonempty :=
  ⟨S.exp ((fun _ : ℝ ↦ (0 : ℝ)) ∘ X) + ‖f‖,
    fun _ ↦ 0, ‖f‖, isBoundedLip_const 0, fun x ↦ by
      simpa using f.norm_coe_le_norm (x : OnePoint ℝ), rfl⟩

private lemma comp_mem_of_isBoundedLip {Ω : Type*} (S : SublinearExpectationSpace Ω)
    {X : Ω → ℝ} (hX : X ∈ S.vars) {ψ : ℝ → ℝ} (hψ : IsBoundedLip ψ) :
    ψ ∘ X ∈ S.vars :=
  S.comp_lip_mem (fun v : Fin 1 → ℝ ↦ ψ (v 0))
    (hψ.comp (LipschitzWith.of_dist_le_mul fun u v ↦ by
      calc dist (u 0) (v 0) ≤ dist u v := dist_le_pi_dist u v 0
        _ = ↑(1 : NNReal) * dist u v := by simp))
    (fun _ ↦ X) (fun _ ↦ hX)

private lemma onePointUpperExp_bddBelow {Ω : Type*} (S : SublinearExpectationSpace Ω)
    {X : Ω → ℝ} (hX : X ∈ S.vars) (f : C(OnePoint ℝ, ℝ)) :
    BddBelow {r : ℝ | ∃ (φ : ℝ → ℝ) (C : ℝ), IsBoundedLip φ ∧
      (∀ x : ℝ, |φ x - f (x : OnePoint ℝ)| ≤ C) ∧ r = S.exp (φ ∘ X) + C} := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨φ, C, hφ, hC, rfl⟩
  have hmem : φ ∘ X ∈ S.vars := comp_mem_of_isBoundedLip S hX hφ
  have hlow : -‖f‖ - C ≤ S.exp (φ ∘ X) := by
    refine S.const_le_exp_of_const_le hmem fun ω ↦ ?_
    have h1 := (abs_le.mp (hC (X ω))).1
    have h2 := neg_le_of_abs_le (f.norm_coe_le_norm (X ω : OnePoint ℝ))
    dsimp [Function.comp]
    linarith
  linarith

private lemma onePointUpperExp_eq_exp_of_isBoundedLip {Ω : Type*} (S : SublinearExpectationSpace Ω)
    {X : Ω → ℝ} (hX : X ∈ S.vars) {f : C(OnePoint ℝ, ℝ)} {φ : ℝ → ℝ} (hφ : IsBoundedLip φ)
    (hfφ : ∀ x : ℝ, f (x : OnePoint ℝ) = φ x) :
    onePointUpperExp S X f = S.exp (φ ∘ X) := by
  have hmem_of : ∀ ψ : ℝ → ℝ, IsBoundedLip ψ → ψ ∘ X ∈ S.vars := fun _ hψ ↦
    comp_mem_of_isBoundedLip S hX hψ
  apply le_antisymm
  · refine csInf_le (onePointUpperExp_bddBelow S hX f) ?_
    exact ⟨φ, 0, hφ, fun x ↦ by simp [hfφ x], by ring⟩
  · refine le_csInf (onePointUpperExp_nonempty S X f) ?_
    rintro _ ⟨ψ, C, hψ, hC, rfl⟩
    have hle : φ ∘ X ≤ fun ω ↦ (ψ ∘ X) ω + C := fun ω ↦ by
      have h1 := (abs_le.mp (hC (X ω))).1
      rw [hfφ (X ω)] at h1
      dsimp [Function.comp]
      linarith
    exact (S.mono (hmem_of φ hφ) (S.vars.add_mem (hmem_of ψ hψ) (S.const_mem C)) hle).trans_eq
      (S.exp_add_const (hmem_of ψ hψ) C)

private lemma isSublinearExpectation_onePointUpperExp {Ω : Type*} (S : SublinearExpectationSpace Ω)
    {X : Ω → ℝ} (hX : X ∈ S.vars) :
    ProbabilityTheory.IsSublinearExpectation (1 : C(OnePoint ℝ, ℝ)) (onePointUpperExp S X) := by
  have hmem_of : ∀ ψ : ℝ → ℝ, IsBoundedLip ψ → ψ ∘ X ∈ S.vars := fun _ hψ ↦
    comp_mem_of_isBoundedLip S hX hψ
  refine ProbabilityTheory.isSublinearExpectation_iff.mpr
    ⟨ProbabilityTheory.isNonlinearExpectation_iff.mpr ⟨fun f g hfg ↦ ?_, fun c ↦ ?_⟩,
     Subadditive.isSublinear_iff.mpr ⟨fun f g ↦ ?_, fun c f hc ↦ ?_⟩⟩
  · refine le_csInf (onePointUpperExp_nonempty S X g) ?_
    rintro _ ⟨ψ, C, hψ, hC, rfl⟩
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨φ, hφ, hφf⟩ := exists_isBoundedLip_dist_le_of_uniformContinuous
      (uniformContinuous_onePoint_coe f)
      ⟨‖f‖, fun x ↦ f.norm_coe_le_norm (x : OnePoint ℝ)⟩ (half_pos hδ)
    have hle : φ ∘ X ≤ fun ω ↦ (ψ ∘ X) ω + (C + δ / 2) := fun ω ↦ by
      have h1 := (abs_le.mp (hφf (X ω))).2
      have h2 := (abs_le.mp (hC (X ω))).1
      have h3 : f (X ω : OnePoint ℝ) ≤ g (X ω : OnePoint ℝ) := hfg _
      dsimp [Function.comp]
      linarith
    have hexp : S.exp (φ ∘ X) ≤ S.exp (ψ ∘ X) + C + δ / 2 := by
      have hm := (S.mono (hmem_of φ hφ)
        (S.vars.add_mem (hmem_of ψ hψ) (S.const_mem (C + δ / 2))) hle).trans_eq
        (S.exp_add_const (hmem_of ψ hψ) (C + δ / 2))
      linarith
    have hinf : onePointUpperExp S X f ≤ S.exp (φ ∘ X) + δ / 2 :=
      csInf_le (onePointUpperExp_bddBelow S hX f) ⟨φ, δ / 2, hφ, hφf, rfl⟩
    linarith
  · exact onePointUpperExp_eq_exp_of_isBoundedLip S hX (isBoundedLip_const c)
      (fun _ ↦ by simp) |>.trans (S.const_preserving c)
  · rw [← sub_le_iff_le_add]
    refine le_csInf (onePointUpperExp_nonempty S X f) ?_
    rintro _ ⟨φ₁, C₁, hφ₁, hC₁, rfl⟩
    rw [sub_le_iff_le_add, add_comm (S.exp (φ₁ ∘ X) + C₁), ← sub_le_iff_le_add]
    refine le_csInf (onePointUpperExp_nonempty S X g) ?_
    rintro _ ⟨φ₂, C₂, hφ₂, hC₂, rfl⟩
    rw [sub_le_iff_le_add]
    have hmem : S.exp ((fun x ↦ φ₁ x + φ₂ x) ∘ X) + (C₁ + C₂) ∈
        {r : ℝ | ∃ (φ : ℝ → ℝ) (C : ℝ), IsBoundedLip φ ∧
          (∀ x : ℝ, |φ x - (f + g) (x : OnePoint ℝ)| ≤ C) ∧ r = S.exp (φ ∘ X) + C} := by
      refine ⟨fun x ↦ φ₁ x + φ₂ x, C₁ + C₂, hφ₁.add hφ₂, fun x ↦ ?_, rfl⟩
      simp only [ContinuousMap.add_apply]
      calc |φ₁ x + φ₂ x - (f x + g x)|
        _ = |(φ₁ x - f x) + (φ₂ x - g x)| := by ring_nf
        _ ≤ |φ₁ x - f x| + |φ₂ x - g x| := abs_add_le _ _
        _ ≤ C₁ + C₂ := add_le_add (hC₁ x) (hC₂ x)
    have hsub : S.exp ((fun x ↦ φ₁ x + φ₂ x) ∘ X) ≤ S.exp (φ₁ ∘ X) + S.exp (φ₂ ∘ X) :=
      S.subadditive (hmem_of φ₁ hφ₁) (hmem_of φ₂ hφ₂)
    calc onePointUpperExp S X (f + g)
      _ ≤ S.exp ((fun x ↦ φ₁ x + φ₂ x) ∘ X) + (C₁ + C₂) :=
          csInf_le (onePointUpperExp_bddBelow S hX (f + g)) hmem
      _ ≤ (S.exp (φ₁ ∘ X) + S.exp (φ₂ ∘ X)) + (C₁ + C₂) := add_le_add hsub le_rfl
      _ = (S.exp (φ₂ ∘ X) + C₂) + (S.exp (φ₁ ∘ X) + C₁) := by ring
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_smul, zero_mul]
      exact onePointUpperExp_eq_exp_of_isBoundedLip S hX (isBoundedLip_const 0)
        (fun _ ↦ rfl) |>.trans S.exp_zero
    · apply le_antisymm
      · rw [← div_le_iff₀' hc_pos]
        refine le_csInf (onePointUpperExp_nonempty S X f) ?_
        rintro _ ⟨φ, C, hφ, hC, rfl⟩
        rw [div_le_iff₀' hc_pos]
        have hmem : S.exp ((fun x ↦ c * φ x) ∘ X) + c * C ∈
            {r : ℝ | ∃ (ψ : ℝ → ℝ) (D : ℝ), IsBoundedLip ψ ∧
              (∀ x : ℝ, |ψ x - (c • f) (x : OnePoint ℝ)| ≤ D) ∧ r = S.exp (ψ ∘ X) + D} := by
          refine ⟨fun x ↦ c * φ x, c * C, hφ.smul c, fun x ↦ ?_, rfl⟩
          simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
            abs_of_pos hc_pos]
          exact mul_le_mul_of_nonneg_left (hC x) hc
        have hhom : S.exp ((fun x ↦ c * φ x) ∘ X) = c * S.exp (φ ∘ X) :=
          S.pos_hom hc (hmem_of φ hφ)
        exact (csInf_le (onePointUpperExp_bddBelow S hX (c • f)) hmem).trans
          (by rw [hhom]; ring_nf; exact le_rfl)
      · refine le_csInf (onePointUpperExp_nonempty S X (c • f)) ?_
        rintro _ ⟨ψ, D, hψ, hD, rfl⟩
        have hmem : S.exp ((fun x ↦ c⁻¹ * ψ x) ∘ X) + c⁻¹ * D ∈
            {r : ℝ | ∃ (φ : ℝ → ℝ) (C : ℝ), IsBoundedLip φ ∧
              (∀ x : ℝ, |φ x - f (x : OnePoint ℝ)| ≤ C) ∧ r = S.exp (φ ∘ X) + C} := by
          refine ⟨fun x ↦ c⁻¹ * ψ x, c⁻¹ * D, hψ.smul c⁻¹, fun x ↦ ?_, rfl⟩
          have hfx : f (x : OnePoint ℝ) = c⁻¹ * (c • f) (x : OnePoint ℝ) := by
            simp [inv_mul_cancel_left₀ hc_pos.ne']
          rw [hfx, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
          exact mul_le_mul_of_nonneg_left (hD x) (inv_nonneg.mpr hc)
        have hhom : S.exp ((fun x ↦ c⁻¹ * ψ x) ∘ X) = c⁻¹ * S.exp (ψ ∘ X) :=
          S.pos_hom (inv_nonneg.mpr hc) (hmem_of ψ hψ)
        have hle := csInf_le (onePointUpperExp_bddBelow S hX f) hmem
        rw [hhom] at hle
        have hmul := mul_le_mul_of_nonneg_left hle hc
        have hcancel : c * (c⁻¹ * S.exp (ψ ∘ X) + c⁻¹ * D) = S.exp (ψ ∘ X) + D := by
          field_simp [hc_pos.ne']
        change c * onePointUpperExp S X f ≤ _ at hmul
        linarith

local instance instOnePointMeas : MeasurableSpace (OnePoint ℝ) := borel (OnePoint ℝ)

local instance instOnePointBorel : BorelSpace (OnePoint ℝ) := ⟨rfl⟩

private lemma tendsto_coclosedCompact_of_eq_outside {f : ℝ → ℝ} {c : ℝ} {R : ℝ}
    (hout : ∀ x : ℝ, R < |x| → f x = c) :
    Tendsto f (coclosedCompact ℝ) (𝓝 c) := by
  rw [hasBasis_coclosedCompact.tendsto_left_iff]
  intro s hs
  refine ⟨Set.Icc (-R) R, ⟨isClosed_Icc, isCompact_Icc⟩, fun x hx ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
  have habs : R < |x| := by
    rcases hx with hlt | hgt
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  rw [hout x habs]
  exact mem_of_mem_nhds hs

private def onePointCredalSet {Ω : Type*} (S : SublinearExpectationSpace Ω)
    (X : Ω → ℝ) : Set (ProbabilityMeasure (OnePoint ℝ)) :=
  {μ | ∀ f : C(OnePoint ℝ, ℝ), ∫ z, f z ∂(μ : Measure (OnePoint ℝ)) ≤ onePointUpperExp S X f}

private lemma exists_mem_onePointCredalSet_integral_eq {Ω : Type*} (S : SublinearExpectationSpace Ω)
    {X : Ω → ℝ} (hX : X ∈ S.vars) (f₀ : C(OnePoint ℝ, ℝ)) :
    ∃ μ ∈ onePointCredalSet S X,
      ∫ z, f₀ z ∂(μ : Measure (OnePoint ℝ)) = onePointUpperExp S X f₀ := by
  have hsub := isSublinearExpectation_onePointUpperExp S hX
  obtain ⟨φ, hφ, hφf₀⟩ := hsub.exists_mem_dominatingExpectations_apply_eq f₀
  rw [ProbabilityTheory.mem_dominatingExpectations_iff] at hφ
  let Λ : C_c(OnePoint ℝ, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun g ↦ φ g.toContinuousMap
        map_add' := fun g₁ g₂ ↦ map_add φ g₁.toContinuousMap g₂.toContinuousMap
        map_smul' := fun c g ↦ map_smul φ c g.toContinuousMap }
      fun g hg ↦ by
        have h0 : (0 : C(OnePoint ℝ, ℝ)) ≤ g.toContinuousMap := hg
        simpa using φ.monotone' h0
  let ν : Measure (OnePoint ℝ) := RealRMK.rieszMeasure Λ
  have hint_eq : ∀ f : C(OnePoint ℝ, ℝ), ∫ z, f z ∂ν = φ f := fun f ↦
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have h1 : ν.real Set.univ = 1 := by
      simpa [Measure.real] using (hint_eq (1 : C(OnePoint ℝ, ℝ))).trans hφ.1
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), ← Measure.real, h1, ENNReal.ofReal_one]
  refine ⟨⟨ν, hprob⟩, fun f ↦ (hint_eq f).trans_le (hφ.2 f), (hint_eq f₀).trans hφf₀⟩

private lemma isCompact_onePointCredalSet {Ω : Type*} (S : SublinearExpectationSpace Ω)
    (X : Ω → ℝ) : IsCompact (onePointCredalSet S X) := by
  have heq : onePointCredalSet S X =
      ⋂ f : C(OnePoint ℝ, ℝ),
        {μ : ProbabilityMeasure (OnePoint ℝ) |
          ∫ z, f z ∂(μ : Measure (OnePoint ℝ)) ≤ onePointUpperExp S X f} := by
    ext μ; simp only [onePointCredalSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  have hclosed : IsClosed (⋂ f : C(OnePoint ℝ, ℝ),
      {μ : ProbabilityMeasure (OnePoint ℝ) |
        ∫ z, f z ∂(μ : Measure (OnePoint ℝ)) ≤ onePointUpperExp S X f}) :=
    isClosed_iInter fun f ↦ isClosed_le
      (ProbabilityMeasure.continuous_integral_continuousMap f) continuous_const
  exact isCompact_univ.of_isClosed_subset hclosed (subset_univ _)

private lemma measure_infty_eq_zero_of_mem_onePointCredalSet {Ω : Type*}
    (S : SublinearExpectationSpace Ω) {X : Ω → ℝ} (hX : X ∈ S.vars) (htight : IsTightDist S X)
    {μ : ProbabilityMeasure (OnePoint ℝ)} (hμ : μ ∈ onePointCredalSet S X) :
    (μ : Measure (OnePoint ℝ)) {OnePoint.infty} = 0 := by
  have hne_top : (μ : Measure (OnePoint ℝ)) {OnePoint.infty} ≠ ⊤ := measure_ne_top _ _
  suffices hreal : ((μ : Measure (OnePoint ℝ)) {OnePoint.infty}).toReal ≤ 0 by
    have h0 : ((μ : Measure (OnePoint ℝ)) {OnePoint.infty}).toReal = 0 :=
      le_antisymm hreal ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hne_top, h0, ENNReal.ofReal_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M, _, hM_lt⟩ := htight ε hε
  let gM : ℝ → ℝ := fun x ↦ max 0 (min 1 (|x| - M))
  have hgM_lip : IsBoundedLip gM := isBoundedLip_rampUp M
  have htend : Tendsto gM (coclosedCompact ℝ) (𝓝 1) :=
    tendsto_coclosedCompact_of_eq_outside (R := M + 1) fun x hx ↦ by
      simp only [gM]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let fM : C(OnePoint ℝ, ℝ) := OnePoint.continuousMapMk ⟨gM, hgM_lip.continuous⟩ 1 htend
  have hind_le : Set.indicator ({OnePoint.infty} : Set (OnePoint ℝ)) 1 ≤ fM := fun z ↦ by
    induction z using OnePoint.rec with
    | infty => simp [fM, OnePoint.continuousMapMk]
    | coe x =>
      have hnmem : (x : OnePoint ℝ) ∉ ({OnePoint.infty} : Set (OnePoint ℝ)) := by
        simp [OnePoint.coe_ne_infty]
      rw [Set.indicator_of_notMem hnmem]
      dsimp only [fM, OnePoint.continuousMapMk, ContinuousMap.coe_mk, OnePoint.elim_some, gM]
      exact le_max_left 0 _
  have hint_ind :
      Integrable (Set.indicator ({OnePoint.infty} : Set (OnePoint ℝ)) (1 : OnePoint ℝ → ℝ))
        (μ : Measure (OnePoint ℝ)) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      OnePoint.isClosed_infty.measurableSet
  calc ((μ : Measure (OnePoint ℝ)) {OnePoint.infty}).toReal
    _ = ∫ z, Set.indicator ({OnePoint.infty} : Set (OnePoint ℝ)) (1 : OnePoint ℝ → ℝ) z
          ∂(μ : Measure (OnePoint ℝ)) := by
        rw [integral_indicator_one OnePoint.isClosed_infty.measurableSet, Measure.real]
    _ ≤ ∫ z, fM z ∂(μ : Measure (OnePoint ℝ)) :=
        integral_mono hint_ind
          (Integrable.of_bound fM.continuous.aestronglyMeasurable ‖fM‖
            (Eventually.of_forall fun z ↦ fM.norm_coe_le_norm z)) hind_le
    _ ≤ onePointUpperExp S X fM := hμ fM
    _ = S.exp (fun ω ↦ max 0 (min 1 (|X ω| - M))) :=
        onePointUpperExp_eq_exp_of_isBoundedLip S hX hgM_lip (fun _ ↦ rfl)
    _ ≤ 0 + ε := by linarith [hM_lt.le]

private def onePointProj (z : OnePoint ℝ) : ℝ :=
  z.elim 0 id

private lemma measurable_onePointProj : Measurable onePointProj := by
  classical
  intro s hs
  have himg : MeasurableSet (((↑) : ℝ → OnePoint ℝ) '' s) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image' hs
  have hpre : onePointProj ⁻¹' s =
      if (0 : ℝ) ∈ s then (((↑) : ℝ → OnePoint ℝ) '' s) ∪ {OnePoint.infty}
      else ((↑) : ℝ → OnePoint ℝ) '' s := by
    ext z
    induction z using OnePoint.rec with
    | infty => by_cases h0 : (0 : ℝ) ∈ s <;> simp [onePointProj, h0]
    | coe x => by_cases h0 : (0 : ℝ) ∈ s <;> simp [onePointProj, h0]
  rw [hpre]
  split_ifs with h0
  · exact himg.union OnePoint.isClosed_infty.measurableSet
  · exact himg

private lemma integral_map_onePointProj_eq {Ω : Type*} (S : SublinearExpectationSpace Ω)
    {X : Ω → ℝ} (hX : X ∈ S.vars) (htight : IsTightDist S X)
    {μ : ProbabilityMeasure (OnePoint ℝ)} (hμ : μ ∈ onePointCredalSet S X)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (f : C(OnePoint ℝ, ℝ))
    (hfg : ∀ x : ℝ, f (x : OnePoint ℝ) = g x) :
    ∫ x, g x ∂((μ : Measure (OnePoint ℝ)).map onePointProj) =
      ∫ z, f z ∂(μ : Measure (OnePoint ℝ)) := by
  rw [integral_map (measurable_onePointProj.aemeasurable (μ := (μ : Measure (OnePoint ℝ))))
    hg_cont.aestronglyMeasurable]
  refine integral_congr_ae ?_
  simp only [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_)
    (measure_infty_eq_zero_of_mem_onePointCredalSet S hX htight hμ)
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    exfalso; apply hz
    simp [onePointProj, hfg x]

private lemma continuousOn_map_onePointProj {Ω : Type*} (S : SublinearExpectationSpace Ω)
    {X : Ω → ℝ} (hX : X ∈ S.vars) (htight : IsTightDist S X) :
    ContinuousOn (fun μ : ProbabilityMeasure (OnePoint ℝ) ↦ μ.map onePointProj)
      (onePointCredalSet S X) := by
  intro μ₀ hμ₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := ‖g‖ + 1
  have hC_pos : 0 < C := by positivity
  let B : ℕ → Set (OnePoint ℝ) :=
    fun n ↦ {z : OnePoint ℝ | ∀ x : ℝ, z = (x : OnePoint ℝ) → (n : ℝ) ≤ |x|}
  have hB_closed : ∀ n : ℕ, IsClosed (B n) := fun n ↦ by
    have hcompl : (B n)ᶜ = ((↑) : ℝ → OnePoint ℝ) '' {x : ℝ | |x| < (n : ℝ)} := by
      ext z; induction z using OnePoint.rec <;> simp [B]
    rw [← isOpen_compl_iff, hcompl]
    exact OnePoint.isOpen_image_coe.mpr (isOpen_lt continuous_abs continuous_const)
  have hB_anti : Antitone B := fun m n hmn z hz x hzx ↦
    (Nat.cast_le.mpr hmn).trans (hz x hzx)
  have hB_inter : (⋂ n : ℕ, B n) = {OnePoint.infty} := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [B]
    | coe x =>
      simp only [mem_iInter, mem_ofPred_eq, OnePoint.coe_eq_coe, forall_eq',
        mem_singleton_iff, OnePoint.coe_ne_infty, iff_false, not_forall, not_le, B]
      exact exists_nat_gt |x|
  have htend_B : Tendsto (fun n : ℕ ↦ (μ₀ : Measure (OnePoint ℝ)).real (B n)) atTop
      (𝓝 ((μ₀ : Measure (OnePoint ℝ)).real {OnePoint.infty})) := by
    rw [← hB_inter]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (tendsto_measure_iInter_atTop (fun n ↦ (hB_closed n).measurableSet.nullMeasurableSet)
        hB_anti ⟨0, measure_ne_top _ _⟩)
  have hlim_zero : (μ₀ : Measure (OnePoint ℝ)).real {OnePoint.infty} = 0 := by
    simp [Measure.real, measure_infty_eq_zero_of_mem_onePointCredalSet S hX htight hμ₀]
  rw [hlim_zero, Metric.tendsto_atTop] at htend_B
  obtain ⟨M, hM⟩ := htend_B (ε / (4 * C)) (by positivity)
  have hBM : (μ₀ : Measure (OnePoint ℝ)).real (B M) < ε / (4 * C) := by
    have h := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 ((M + 1 : ℝ) - |x|))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hχ_bounds : ∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_zero_of_gt : ∀ x : ℝ, (M + 1 : ℝ) < |x| → χ x = 0 := fun x hx ↦ by
    simp only [χ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hχ_one_of_le : ∀ x : ℝ, |x| ≤ (M : ℝ) → χ x = 1 := fun x hx ↦ by
    simp only [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let f₁ : C(OnePoint ℝ, ℝ) :=
    OnePoint.continuousMapMk ⟨fun x ↦ χ x * g x, hχ_cont.mul g.continuous⟩ 0
      (tendsto_coclosedCompact_of_eq_outside (R := M + 1) fun x hx ↦ by
        simp only [ContinuousMap.coe_mk]; rw [hχ_zero_of_gt x hx, zero_mul])
  let f₂ : C(OnePoint ℝ, ℝ) :=
    OnePoint.continuousMapMk ⟨fun x ↦ 1 - χ x, continuous_const.sub hχ_cont⟩ 1
      (tendsto_coclosedCompact_of_eq_outside (R := M + 1) fun x hx ↦ by
        simp only [ContinuousMap.coe_mk]; rw [hχ_zero_of_gt x hx, sub_zero])
  have hdiff_bound : ∀ (μ : ProbabilityMeasure (OnePoint ℝ)),
      |∫ x, g x ∂(μ.map onePointProj : Measure ℝ) - ∫ z, f₁ z ∂(μ : Measure (OnePoint ℝ))| ≤
        C * ∫ z, f₂ z ∂(μ : Measure (OnePoint ℝ)) := fun μ ↦ by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_onePointProj.aemeasurable (μ := (μ : Measure (OnePoint ℝ))))
        g.continuous.aestronglyMeasurable]
    have hint_g : Integrable (fun z ↦ g (onePointProj z)) (μ : Measure (OnePoint ℝ)) :=
      Integrable.of_bound
        (g.continuous.measurable.comp measurable_onePointProj).aestronglyMeasurable
        ‖g‖ (Eventually.of_forall fun z ↦ g.norm_coe_le_norm _)
    have hint_f1 : Integrable f₁ (μ : Measure (OnePoint ℝ)) :=
      Integrable.of_bound f₁.continuous.aestronglyMeasurable ‖f₁‖
        (Eventually.of_forall fun z ↦ f₁.norm_coe_le_norm z)
    have hint_f2 : Integrable f₂ (μ : Measure (OnePoint ℝ)) :=
      Integrable.of_bound f₂.continuous.aestronglyMeasurable ‖f₂‖
        (Eventually.of_forall fun z ↦ f₂.norm_coe_le_norm z)
    rw [← integral_sub hint_g hint_f1]
    calc |∫ z, (g (onePointProj z) - f₁ z) ∂(μ : Measure (OnePoint ℝ))|
      _ ≤ ∫ z, |g (onePointProj z) - f₁ z| ∂(μ : Measure (OnePoint ℝ)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, C * f₂ z ∂(μ : Measure (OnePoint ℝ)) := by
          refine integral_mono (hint_g.sub hint_f1).norm
            (hint_f2.const_mul C) fun z ↦ ?_
          induction z using OnePoint.rec with
          | infty =>
            simp only [onePointProj, OnePoint.elim_infty, f₁, f₂,
              OnePoint.continuousMapMk, ContinuousMap.coe_mk, sub_zero, mul_one, C]
            exact (Real.norm_eq_abs _).symm.trans_le
              ((g.norm_coe_le_norm 0).trans (le_add_of_nonneg_right zero_le_one))
          | coe x =>
            simp only [onePointProj, OnePoint.elim_some, id_eq, f₁, f₂,
              OnePoint.continuousMapMk, ContinuousMap.coe_mk, C]
            have hfactor : g x - χ x * g x = (1 - χ x) * g x := by ring
            rw [hfactor, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_bounds x).2)]
            have hgx : |g x| ≤ ‖g‖ + 1 :=
              (Real.norm_eq_abs _).symm.trans_le
                ((g.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one))
            calc (1 - χ x) * |g x|
              _ ≤ (1 - χ x) * (‖g‖ + 1) :=
                  mul_le_mul_of_nonneg_left hgx (sub_nonneg.mpr (hχ_bounds x).2)
              _ = (‖g‖ + 1) * (1 - χ x) := mul_comm _ _
      _ = C * ∫ z, f₂ z ∂(μ : Measure (OnePoint ℝ)) := integral_const_mul C _
  have hf2_μ₀ : C * ∫ z, f₂ z ∂(μ₀ : Measure (OnePoint ℝ)) < ε / 4 := by
    have hle_ind : ∀ z : OnePoint ℝ, f₂ z ≤ Set.indicator (B M) (1 : OnePoint ℝ → ℝ) z := fun z ↦ by
      induction z using OnePoint.rec with
      | infty => simp [f₂, OnePoint.continuousMapMk, B]
      | coe x =>
        by_cases hx : (M : ℝ) ≤ |x|
        · have hmem : (x : OnePoint ℝ) ∈ B M := by simp [B, hx]
          simp only [f₂, OnePoint.continuousMapMk, ContinuousMap.coe_mk, OnePoint.elim_some,
            Set.indicator_of_mem hmem, Pi.one_apply]
          linarith [(hχ_bounds x).1]
        · push Not at hx
          have hnmem : (x : OnePoint ℝ) ∉ B M := by simp [B, hx]
          simp [f₂, OnePoint.continuousMapMk, hnmem, hχ_one_of_le x hx.le]
    have hint_f2₀ : Integrable f₂ (μ₀ : Measure (OnePoint ℝ)) :=
      Integrable.of_bound f₂.continuous.aestronglyMeasurable ‖f₂‖
        (Eventually.of_forall fun z ↦ f₂.norm_coe_le_norm z)
    have hint_ind : Integrable (Set.indicator (B M) (1 : OnePoint ℝ → ℝ))
        (μ₀ : Measure (OnePoint ℝ)) :=
      (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
        (hB_closed M).measurableSet
    have hint_le : ∫ z, f₂ z ∂(μ₀ : Measure (OnePoint ℝ)) ≤
        (μ₀ : Measure (OnePoint ℝ)).real (B M) := by
      calc ∫ z, f₂ z ∂(μ₀ : Measure (OnePoint ℝ))
        _ ≤ ∫ z, Set.indicator (B M) (1 : OnePoint ℝ → ℝ) z ∂(μ₀ : Measure (OnePoint ℝ)) :=
            integral_mono hint_f2₀ hint_ind hle_ind
        _ = (μ₀ : Measure (OnePoint ℝ)).real (B M) :=
            integral_indicator_one (hB_closed M).measurableSet
    calc C * ∫ z, f₂ z ∂(μ₀ : Measure (OnePoint ℝ))
      _ ≤ C * (μ₀ : Measure (OnePoint ℝ)).real (B M) :=
          mul_le_mul_of_nonneg_left hint_le hC_pos.le
      _ < C * (ε / (4 * C)) := mul_lt_mul_of_pos_left hBM hC_pos
      _ = ε / 4 := by field_simp [hC_pos.ne']
  have hev1 : ∀ᶠ (μ : ProbabilityMeasure (OnePoint ℝ)) in 𝓝 μ₀,
      |∫ z, f₁ z ∂(μ : Measure (OnePoint ℝ)) - ∫ z, f₁ z ∂(μ₀ : Measure (OnePoint ℝ))| < ε / 4 :=
    Metric.tendsto_nhds.mp
      (ProbabilityMeasure.continuous_integral_continuousMap f₁).continuousAt (ε / 4) (by positivity)
  have hev2 : ∀ᶠ (μ : ProbabilityMeasure (OnePoint ℝ)) in 𝓝 μ₀,
      C * ∫ z, f₂ z ∂(μ : Measure (OnePoint ℝ)) < ε / 2 := by
    have hcont : Continuous (fun μ : ProbabilityMeasure (OnePoint ℝ) ↦
        C * ∫ z, f₂ z ∂(μ : Measure (OnePoint ℝ))) :=
      continuous_const.mul (ProbabilityMeasure.continuous_integral_continuousMap f₂)
    have hball := Metric.tendsto_nhds.mp (hcont.continuousAt (x := μ₀)) (ε / 4) (by positivity)
    filter_upwards [hball] with μ hμ
    rw [Real.dist_eq] at hμ
    linarith [(abs_lt.mp hμ).2]
  filter_upwards [hev1, hev2] with μ hμ1 hμ2
  rw [Real.dist_eq]
  have hd1 := hdiff_bound μ
  have hd0 := hdiff_bound μ₀
  have htri : |∫ x, g x ∂(μ.map onePointProj : Measure ℝ) -
      ∫ x, g x ∂(μ₀.map onePointProj : Measure ℝ)| ≤
      |∫ x, g x ∂(μ.map onePointProj : Measure ℝ) - ∫ z, f₁ z ∂(μ : Measure (OnePoint ℝ))| +
      |∫ z, f₁ z ∂(μ : Measure (OnePoint ℝ)) - ∫ z, f₁ z ∂(μ₀ : Measure (OnePoint ℝ))| +
      |∫ z, f₁ z ∂(μ₀ : Measure (OnePoint ℝ)) - ∫ x, g x ∂(μ₀.map onePointProj : Measure ℝ)| := by
    have hsplit : ∫ x, g x ∂(μ.map onePointProj : Measure ℝ) -
        ∫ x, g x ∂(μ₀.map onePointProj : Measure ℝ) =
        (∫ x, g x ∂(μ.map onePointProj : Measure ℝ) - ∫ z, f₁ z ∂(μ : Measure (OnePoint ℝ))) +
        (∫ z, f₁ z ∂(μ : Measure (OnePoint ℝ)) - ∫ z, f₁ z ∂(μ₀ : Measure (OnePoint ℝ))) +
        (∫ z, f₁ z ∂(μ₀ : Measure (OnePoint ℝ)) - ∫ x, g x ∂(μ₀.map onePointProj : Measure ℝ)) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (∫ z, f₁ z ∂(μ₀ : Measure (OnePoint ℝ)))] at htri
  linarith

private lemma bddAbove_integral_map_onePointProj {Ω : Type*} (S : SublinearExpectationSpace Ω)
    (X : Ω → ℝ) {ψ : ℝ → ℝ} (hψ : IsBoundedLip ψ) :
    BddAbove ((fun ν : Measure ℝ ↦ ∫ x, ψ x ∂ν) ''
      ((fun μ : ProbabilityMeasure (OnePoint ℝ) ↦
        (μ : Measure (OnePoint ℝ)).map onePointProj) ''
        onePointCredalSet S X)) := by
  obtain ⟨D, _, hD⟩ := hψ.bdd_nonneg
  refine ⟨D, ?_⟩
  rintro _ ⟨_, ⟨μ, _, rfl⟩, rfl⟩
  have hprob : IsProbabilityMeasure ((μ : Measure (OnePoint ℝ)).map onePointProj) :=
    ⟨by rw [Measure.map_apply measurable_onePointProj MeasurableSet.univ]; simp⟩
  have hint : Integrable ψ ((μ : Measure (OnePoint ℝ)).map onePointProj) :=
    Integrable.of_bound hψ.continuous.aestronglyMeasurable D
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hD x)
  calc ∫ x, ψ x ∂((μ : Measure (OnePoint ℝ)).map onePointProj)
    _ ≤ ∫ _ : ℝ, D ∂((μ : Measure (OnePoint ℝ)).map onePointProj) :=
        integral_mono hint (integrable_const D) fun x ↦ (abs_le.mp (hD x)).2
    _ = D := by simp [probReal_univ]

private lemma upperExpectation_map_onePointProj_trunc_eq {Ω : Type*}
    (S : SublinearExpectationSpace Ω) {X : Ω → ℝ} (hX : X ∈ S.vars) (htight : IsTightDist S X)
    {φ : ℝ → ℝ} (hφ : IsBoundedLip φ) (n : ℕ) :
    let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 ((n + 1 : ℝ) - |x|))
    S.exp ((fun x ↦ χ x * φ x) ∘ X) =
      ProbabilityTheory.upperExpectation
        ((fun μ : ProbabilityMeasure (OnePoint ℝ) ↦
          (μ : Measure (OnePoint ℝ)).map onePointProj) ''
          onePointCredalSet S X)
        (fun x ↦ χ x * φ x) := by
  intro χ
  let M_hat := onePointCredalSet S X
  have hM_ne : M_hat.Nonempty := by
    obtain ⟨μ, hμ, _⟩ := exists_mem_onePointCredalSet_integral_eq S hX 0
    exact ⟨μ, hμ⟩
  have hχφ_lip : IsBoundedLip (fun x ↦ χ x * φ x) := (isBoundedLip_rampDown (n + 1)).mul hφ
  have htend : Tendsto (fun x : ℝ ↦ χ x * φ x) (coclosedCompact ℝ) (𝓝 0) :=
    tendsto_coclosedCompact_of_eq_outside (R := n + 1) fun x hx ↦ by
      have hχ0 : χ x = 0 := by
        simp only [χ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hχ0, zero_mul]
  let fn : C(OnePoint ℝ, ℝ) :=
    OnePoint.continuousMapMk ⟨fun x ↦ χ x * φ x, hχφ_lip.continuous⟩ 0 htend
  have h1 : S.exp ((fun x ↦ χ x * φ x) ∘ X) = onePointUpperExp S X fn :=
    (onePointUpperExp_eq_exp_of_isBoundedLip S hX hχφ_lip (fun _ ↦ rfl)).symm
  obtain ⟨μ₀, hμ₀, hμ₀_eq⟩ := exists_mem_onePointCredalSet_integral_eq S hX fn
  rw [h1, ← hμ₀_eq, ProbabilityTheory.upperExpectation_apply]
  apply le_antisymm
  · rw [← integral_map_onePointProj_eq S hX htight hμ₀ hχφ_lip.continuous fn (fun _ ↦ rfl)]
    exact le_csSup (bddAbove_integral_map_onePointProj S X hχφ_lip) ⟨_, ⟨μ₀, hμ₀, rfl⟩, rfl⟩
  · refine csSup_le ((hM_ne.image _).image _) ?_
    rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
    dsimp only
    rw [integral_map_onePointProj_eq S hX htight hμ hχφ_lip.continuous fn (fun _ ↦ rfl)]
    simpa [hμ₀_eq] using hμ fn

public section

/-- If `Y ∈ S.vars` on `(Ω, ℋ, 𝔼)` and a measurable `Z : Ω' → ℝ` under a nonempty credal family
`P₀` of probability measures share the same expectations on all `ψ ∈ C_{b,Lip}(ℝ)`, then they also
share the same expectation on any `φ ∈ C_b(ℝ)` such that `φ ∘ Y ∈ S.vars`. -/
theorem exp_comp_eq_upperExpectation_of_boundedLip_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω']
    {S : SublinearExpectationSpace Ω} {Y : Ω → ℝ} (hY : Y ∈ S.vars)
    {P₀ : Set (Measure Ω')} (hne : P₀.Nonempty) (hprob : ∀ P ∈ P₀, IsProbabilityMeasure P)
    {Z : Ω' → ℝ} (hZ : Measurable Z)
    (hrep : ∀ ψ : ℝ → ℝ, IsBoundedLip ψ →
      S.exp (ψ ∘ Y) = ProbabilityTheory.upperExpectation P₀ (ψ ∘ Z))
    (φ : ℝ →ᵇ ℝ) (hφY : (fun ω ↦ φ (Y ω)) ∈ S.vars) :
    S.exp (fun ω ↦ φ (Y ω)) = ProbabilityTheory.upperExpectation P₀ (fun ω' ↦ φ (Z ω')) := by
  let M : ℝ := ‖φ‖
  have hM0 : 0 ≤ M := norm_nonneg φ
  have hφ_bdd : ∀ x : ℝ, |φ x| ≤ M := fun x ↦ by
    simpa [Real.norm_eq_abs, M] using φ.norm_coe_le_norm x
  have hdiff : ∀ ε > 0,
      |S.exp (fun ω ↦ φ (Y ω)) -
        ProbabilityTheory.upperExpectation P₀ (fun ω' ↦ φ (Z ω'))| ≤ ε := by
    intro ε hε
    obtain ⟨R, _, hR_lt⟩ := IsTightDist.of_mem_vars hY (ε / (8 * (M + 1))) (by positivity)
    let η : ℝ → ℝ := fun x ↦ max 0 (min 1 (|x| - R))
    have hη_lip : IsBoundedLip η := isBoundedLip_rampUp R
    have hη_nonneg : ∀ x : ℝ, 0 ≤ η x := fun _ ↦ le_max_left 0 _
    have hη_le1 : ∀ x : ℝ, η x ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
    obtain ⟨ψ, hψ_lip, hψ_bdd, hψ_near⟩ :=
      exists_isBoundedLip_approx_on_Icc φ (R + 1) (show 0 < ε / 4 by positivity)
    have hpt : ∀ x : ℝ, |φ x - ψ x| ≤ ε / 4 + 2 * M * η x := fun x ↦ by
      rcases le_or_gt |x| (R + 1) with hle | hgt
      · have h1 := hψ_near x hle
        have h2 : 0 ≤ 2 * M * η x := mul_nonneg (by positivity) (hη_nonneg x)
        linarith
      · have hη1 : η x = 1 := by
          dsimp only [η]
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        have h1 : |φ x - ψ x| ≤ 2 * M := by
          calc |φ x - ψ x| ≤ |φ x| + |ψ x| := abs_sub _ _
            _ ≤ M + M := add_le_add (hφ_bdd x) (hψ_bdd x)
            _ = 2 * M := by ring
        rw [hη1, mul_one]; linarith
    have hηY_mem : η ∘ Y ∈ S.vars := comp_mem_of_isBoundedLip S hY hη_lip
    have hψY_mem : ψ ∘ Y ∈ S.vars := comp_mem_of_isBoundedLip S hY hψ_lip
    have hS_bound :
        |S.exp (fun ω ↦ φ (Y ω)) - S.exp (ψ ∘ Y)| ≤ ε / 4 + 2 * M * S.exp (η ∘ Y) := by
      have habs_mem : (fun ω ↦ |φ (Y ω) - ψ (Y ω)|) ∈ S.vars :=
        S.abs_mem _ (S.vars.sub_mem hφY hψY_mem)
      have h_abs : |S.exp (fun ω ↦ φ (Y ω)) - S.exp (ψ ∘ Y)| ≤
          S.exp (fun ω ↦ |φ (Y ω) - ψ (Y ω)|) := by
        have h1 := (S.mono hφY (S.vars.add_mem hψY_mem habs_mem) fun ω ↦ by
          change φ (Y ω) ≤ ψ (Y ω) + |φ (Y ω) - ψ (Y ω)|
          linarith [le_abs_self (φ (Y ω) - ψ (Y ω))]).trans (S.subadditive hψY_mem habs_mem)
        have h2 := (S.mono hψY_mem (S.vars.add_mem hφY habs_mem) fun ω ↦ by
          change ψ (Y ω) ≤ φ (Y ω) + |φ (Y ω) - ψ (Y ω)|
          linarith [neg_abs_le (φ (Y ω) - ψ (Y ω))]).trans (S.subadditive hφY habs_mem)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hrhs_mem : (fun ω ↦ ε / 4 + 2 * M * η (Y ω)) ∈ S.vars :=
        S.vars.add_mem (S.const_mem (ε / 4)) (S.vars.smul_mem (2 * M) hηY_mem)
      have hmono := S.mono habs_mem hrhs_mem fun ω ↦ hpt (Y ω)
      have hrhs_eq : S.exp (fun ω ↦ ε / 4 + 2 * M * η (Y ω)) = ε / 4 + 2 * M * S.exp (η ∘ Y) := by
        have hcomm : (fun ω ↦ ε / 4 + 2 * M * η (Y ω)) =
            fun ω ↦ ((2 * M) • (η ∘ Y)) ω + ε / 4 := by
          ext ω; simp [add_comm]
        rw [hcomm, S.exp_add_const (S.vars.smul_mem (2 * M) hηY_mem) (ε / 4),
          S.pos_hom (by positivity) hηY_mem, add_comm]
      exact h_abs.trans (hmono.trans_eq hrhs_eq)
    have hP_bound :
        |ProbabilityTheory.upperExpectation P₀ (fun ω' ↦ φ (Z ω')) -
          ProbabilityTheory.upperExpectation P₀ (ψ ∘ Z)| ≤
        ε / 4 + 2 * M * ProbabilityTheory.upperExpectation P₀ (η ∘ Z) := by
      have hint_φ : ∀ P ∈ P₀, Integrable (fun ω' ↦ φ (Z ω')) P := fun P hP ↦ by
        have := hprob P hP
        exact Integrable.of_bound (φ.continuous.measurable.comp hZ).aestronglyMeasurable M
          (Eventually.of_forall fun ω' ↦ by simpa [Real.norm_eq_abs] using hφ_bdd (Z ω'))
      have hint_ψ : ∀ P ∈ P₀, Integrable (ψ ∘ Z) P := fun P hP ↦ by
        have := hprob P hP
        exact Integrable.of_bound (hψ_lip.continuous.measurable.comp hZ).aestronglyMeasurable M
          (Eventually.of_forall fun ω' ↦ by simpa [Real.norm_eq_abs] using hψ_bdd (Z ω'))
      have hint_η : ∀ P ∈ P₀, Integrable (η ∘ Z) P := fun P hP ↦ by
        have := hprob P hP
        exact Integrable.of_bound (hη_lip.continuous.measurable.comp hZ).aestronglyMeasurable 1
          (Eventually.of_forall fun ω' ↦ by
            rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (hη_nonneg _)]
            exact hη_le1 _)
      have hbdd_φ : BddAbove ((fun P : Measure Ω' ↦ ∫ ω', φ (Z ω') ∂P) '' P₀) :=
        ⟨M, by
          rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
          exact (integral_mono (hint_φ P hP) (integrable_const M) fun ω' ↦
            (abs_le.mp (hφ_bdd _)).2).trans_eq (by simp [probReal_univ])⟩
      have hbdd_ψ : BddAbove ((fun P : Measure Ω' ↦ ∫ ω', (ψ ∘ Z) ω' ∂P) '' P₀) :=
        ⟨M, by
          rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
          exact (integral_mono (hint_ψ P hP) (integrable_const M) fun ω' ↦
            (abs_le.mp (hψ_bdd _)).2).trans_eq (by simp [probReal_univ])⟩
      have hbdd_η : BddAbove ((fun P : Measure Ω' ↦ ∫ ω', (η ∘ Z) ω' ∂P) '' P₀) :=
        ⟨1, by
          rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
          exact (integral_mono (hint_η P hP) (integrable_const 1) fun ω' ↦
            hη_le1 _).trans_eq (by simp [probReal_univ])⟩
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · rw [sub_le_iff_le_add, ProbabilityTheory.upperExpectation_apply]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        have := hprob P hP
        have hle_P : ∫ ω', φ (Z ω') ∂P ≤
            (∫ ω', (ψ ∘ Z) ω' ∂P) + ε / 4 + 2 * M * ∫ ω', (η ∘ Z) ω' ∂P := by
          have hadd : Integrable (fun ω' ↦ ε / 4 + 2 * M * (η ∘ Z) ω') P :=
            (integrable_const (ε / 4)).add ((hint_η P hP).const_mul (2 * M))
          calc ∫ ω', φ (Z ω') ∂P
            _ ≤ ∫ ω', ((ψ ∘ Z) ω' + (ε / 4 + 2 * M * (η ∘ Z) ω')) ∂P :=
                integral_mono (hint_φ P hP) ((hint_ψ P hP).add hadd) fun ω' ↦ by
                  dsimp only [Function.comp_apply]
                  linarith [(abs_le.mp (hpt (Z ω'))).2]
            _ = (∫ ω', (ψ ∘ Z) ω' ∂P) + ε / 4 + 2 * M * ∫ ω', (η ∘ Z) ω' ∂P := by
                rw [integral_add (hint_ψ P hP) hadd,
                  integral_add (integrable_const (ε / 4)) ((hint_η P hP).const_mul (2 * M)),
                  integral_const_mul]; simp [probReal_univ]; ring
        have h1 := ProbabilityTheory.le_upperExpectation_of_mem hbdd_ψ hP
        have h2 := ProbabilityTheory.le_upperExpectation_of_mem hbdd_η hP
        nlinarith
      · rw [sub_le_iff_le_add, ProbabilityTheory.upperExpectation_apply]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        have := hprob P hP
        have hle_P : ∫ ω', (ψ ∘ Z) ω' ∂P ≤
            (∫ ω', φ (Z ω') ∂P) + ε / 4 + 2 * M * ∫ ω', (η ∘ Z) ω' ∂P := by
          have hadd : Integrable (fun ω' ↦ ε / 4 + 2 * M * (η ∘ Z) ω') P :=
            (integrable_const (ε / 4)).add ((hint_η P hP).const_mul (2 * M))
          calc ∫ ω', (ψ ∘ Z) ω' ∂P
            _ ≤ ∫ ω', (φ (Z ω') + (ε / 4 + 2 * M * (η ∘ Z) ω')) ∂P :=
                integral_mono (hint_ψ P hP) ((hint_φ P hP).add hadd) fun ω' ↦ by
                  dsimp only [Function.comp_apply]
                  linarith [(abs_le.mp (hpt (Z ω'))).1]
            _ = (∫ ω', φ (Z ω') ∂P) + ε / 4 + 2 * M * ∫ ω', (η ∘ Z) ω' ∂P := by
                rw [integral_add (hint_φ P hP) hadd,
                  integral_add (integrable_const (ε / 4)) ((hint_η P hP).const_mul (2 * M)),
                  integral_const_mul]; simp [probReal_univ]; ring
        have h1 := ProbabilityTheory.le_upperExpectation_of_mem hbdd_φ hP
        have h2 := ProbabilityTheory.le_upperExpectation_of_mem hbdd_η hP
        nlinarith
    have hη_eq : ProbabilityTheory.upperExpectation P₀ (η ∘ Z) = S.exp (η ∘ Y) :=
      (hrep η hη_lip).symm
    have hψ_eq : S.exp (ψ ∘ Y) = ProbabilityTheory.upperExpectation P₀ (ψ ∘ Z) := hrep ψ hψ_lip
    have h2M_lt : 2 * M * S.exp (η ∘ Y) ≤ ε / 4 := by
      have h0 : 0 ≤ S.exp (η ∘ Y) := S.const_le_exp_of_const_le hηY_mem fun ω ↦ hη_nonneg _
      have hM_le : 2 * M ≤ 2 * (M + 1) := by linarith
      calc 2 * M * S.exp (η ∘ Y)
        _ ≤ 2 * (M + 1) * S.exp (η ∘ Y) := mul_le_mul_of_nonneg_right hM_le h0
        _ ≤ 2 * (M + 1) * (ε / (8 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hR_lt.le (by positivity)
        _ = ε / 4 := by field_simp [show M + 1 ≠ 0 by positivity]; ring
    rw [hη_eq] at hP_bound
    calc |S.exp (fun ω ↦ φ (Y ω)) -
            ProbabilityTheory.upperExpectation P₀ (fun ω' ↦ φ (Z ω'))|
      _ ≤ |S.exp (fun ω ↦ φ (Y ω)) - S.exp (ψ ∘ Y)| +
            |ProbabilityTheory.upperExpectation P₀ (fun ω' ↦ φ (Z ω')) -
              ProbabilityTheory.upperExpectation P₀ (ψ ∘ Z)| := by
          rw [hψ_eq, abs_sub_comm (ProbabilityTheory.upperExpectation P₀ (fun ω' ↦ φ (Z ω')))]
          simpa [sub_add_sub_cancel] using abs_add_le
            (S.exp (fun ω ↦ φ (Y ω)) - ProbabilityTheory.upperExpectation P₀ (ψ ∘ Z))
            (ProbabilityTheory.upperExpectation P₀ (ψ ∘ Z) -
              ProbabilityTheory.upperExpectation P₀ (fun ω' ↦ φ (Z ω')))
      _ ≤ (ε / 4 + 2 * M * S.exp (η ∘ Y)) + (ε / 4 + 2 * M * S.exp (η ∘ Y)) :=
          add_le_add hS_bound hP_bound
      _ ≤ (ε / 4 + ε / 4) + (ε / 4 + ε / 4) := by linarith
      _ = ε := by ring
  exact eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hdiff ε hε])

end

private noncomputable def probToWeakDual (μ : ProbabilityMeasure ℝ) :
    WeakDual ℝ (ℝ →ᵇ ℝ) :=
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous
      { toFun := fun f : ℝ →ᵇ ℝ ↦ ∫ x, f x ∂(μ : Measure ℝ)
        map_add' := fun f g ↦ integral_add (f.integrable (μ : Measure ℝ))
          (g.integrable (μ : Measure ℝ))
        map_smul' := fun c f ↦ by
          change ∫ x, c * f x ∂(μ : Measure ℝ) = c * ∫ x, f x ∂(μ : Measure ℝ)
          exact integral_const_mul c (⇑f) }
      1
      (fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
        have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := (μ : Measure ℝ))
          (C := ‖f‖) (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
        simpa [Real.norm_eq_abs, probReal_univ] using h)

private lemma continuous_probToWeakDual : Continuous probToWeakDual :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

private lemma injective_probToWeakDual : Function.Injective probToWeakDual := by
  intro μ₁ μ₂ h
  have hint : ∀ f : ℝ →ᵇ ℝ, ∫ x, f x ∂(μ₁ : Measure ℝ) = ∫ x, f x ∂(μ₂ : Measure ℝ) :=
    fun f ↦ congrArg (fun L : WeakDual ℝ (ℝ →ᵇ ℝ) ↦ L f) h
  have ht2 : Tendsto (fun _ : ℕ ↦ μ₁) atTop (𝓝 μ₂) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
      simp [hint f]
  exact tendsto_nhds_unique tendsto_const_nhds ht2

private lemma subset_of_upperExpectation_eq_boundedLip
    {Ω : Type*} {S : SublinearExpectationSpace Ω} {X : Ω → ℝ} (hX : X ∈ S.vars)
    {P₀ Q₀ : Set (Measure ℝ)}
    (hPne : P₀.Nonempty) (hPconv : Convex ℝ≥0 P₀)
    (hPprob : ∀ ν ∈ P₀, IsProbabilityMeasure ν)
    (hPcomp : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ P₀})
    (hQprob : ∀ ν ∈ Q₀, IsProbabilityMeasure ν)
    (hPrep : ∀ φ : ℝ → ℝ, IsBoundedLip φ →
      S.exp (φ ∘ X) = ProbabilityTheory.upperExpectation P₀ φ)
    (hQrep : ∀ φ : ℝ → ℝ, IsBoundedLip φ →
      S.exp (φ ∘ X) = ProbabilityTheory.upperExpectation Q₀ φ) :
    Q₀ ⊆ P₀ := by
  intro ν₀ hν₀
  by_contra hν₀_not
  let μ₀ : ProbabilityMeasure ℝ := ⟨ν₀, hQprob ν₀ hν₀⟩
  let K : Set (ProbabilityMeasure ℝ) := {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ P₀}
  let s : Set (WeakDual ℝ (ℝ →ᵇ ℝ)) := probToWeakDual '' K
  have hμ₀_notK : μ₀ ∉ K := hν₀_not
  have hs_closed : IsClosed s := (hPcomp.image continuous_probToWeakDual).isClosed
  have hs_conv : Convex ℝ s := by
    rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    have hν_mem : a' • (μ₁ : Measure ℝ) + b' • (μ₂ : Measure ℝ) ∈ P₀ :=
      hPconv hμ₁ hμ₂ zero_le zero_le hab'
    let μ : ProbabilityMeasure ℝ := ⟨a' • (μ₁ : Measure ℝ) + b' • (μ₂ : Measure ℝ),
      hPprob _ hν_mem⟩
    refine ⟨μ, hν_mem, ?_⟩
    apply DFunLike.ext
    intro f
    have hint1 : Integrable (⇑f) (μ₁ : Measure ℝ) := f.integrable _
    have hint2 : Integrable (⇑f) (μ₂ : Measure ℝ) := f.integrable _
    change ∫ x, f x ∂((a' : ℝ≥0∞) • (μ₁ : Measure ℝ) + (b' : ℝ≥0∞) • (μ₂ : Measure ℝ)) =
      a * ∫ x, f x ∂(μ₁ : Measure ℝ) + b * ∫ x, f x ∂(μ₂ : Measure ℝ)
    rw [integral_add_measure (hint1.smul_measure ENNReal.coe_ne_top)
          (hint2.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    simp only [smul_eq_mul]; rfl
  have hnotmem : probToWeakDual μ₀ ∉ s := by
    rintro ⟨μ, hμ, hEq⟩
    exact hμ₀_notK (injective_probToWeakDual hEq ▸ hμ)
  let : LocallyConvexSpace ℝ (WeakDual ℝ (ℝ →ᵇ ℝ)) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ (ℝ →ᵇ ℝ))
  obtain ⟨Φ, u, hΦs, hΦμ₀⟩ := geometric_hahn_banach_closed_point hs_conv hs_closed hnotmem
  obtain ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ (ℝ →ᵇ ℝ)) Φ
  have hf_P : ∀ ν ∈ P₀, ∫ x, f x ∂ν < u := fun ν hν ↦ by
    have h := hΦs _ ⟨⟨ν, hPprob ν hν⟩, hν, rfl⟩; rw [← hf] at h; exact h
  have hf_μ₀ : u < ∫ x, f x ∂ν₀ := by
    have h := hΦμ₀; rw [← hf] at h; exact h
  let δ : ℝ := (∫ x, f x ∂ν₀) - u
  have hδ : 0 < δ := sub_pos.mpr hf_μ₀
  let M : ℝ := ‖f‖
  have hM0 : 0 ≤ M := norm_nonneg f
  have hf_bdd : ∀ x : ℝ, |f x| ≤ M := fun x ↦ by
    simpa [Real.norm_eq_abs, M] using f.norm_coe_le_norm x
  obtain ⟨R, _, hR_lt⟩ := IsTightDist.of_mem_vars hX (δ / (8 * (M + 1))) (by positivity)
  let η : ℝ → ℝ := fun x ↦ max 0 (min 1 (|x| - R))
  have hη_lip : IsBoundedLip η := isBoundedLip_rampUp R
  have hη_nonneg : ∀ x : ℝ, 0 ≤ η x := fun _ ↦ le_max_left 0 _
  have hη_le1 : ∀ x : ℝ, η x ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
  obtain ⟨φ, hφ_lip, hφ_bdd, hφ_near⟩ :=
    exists_isBoundedLip_approx_on_Icc f (R + 1) (show 0 < δ / 4 by positivity)
  have hpt : ∀ x : ℝ, |f x - φ x| ≤ δ / 4 + 2 * M * η x := fun x ↦ by
    rcases le_or_gt |x| (R + 1) with hle | hgt
    · have h1 := hφ_near x hle
      have h2 : 0 ≤ 2 * M * η x := mul_nonneg (by positivity) (hη_nonneg x)
      linarith
    · have hη1 : η x = 1 := by
        dsimp only [η]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have h1 : |f x - φ x| ≤ 2 * M := by
        calc |f x - φ x| ≤ |f x| + |φ x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hf_bdd x) (hφ_bdd x)
          _ = 2 * M := by ring
      rw [hη1, mul_one]; linarith
  have hint_φ : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable φ ν := fun ν _ ↦
    Integrable.of_bound hφ_lip.continuous.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bdd x)
  have hint_η : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable η ν := fun ν _ ↦
    Integrable.of_bound hη_lip.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hη_nonneg x)]; exact hη_le1 x)
  have hbdd_η : ∀ (R₀ : Set (Measure ℝ)), (∀ ν ∈ R₀, IsProbabilityMeasure ν) →
      BddAbove ((fun ν : Measure ℝ ↦ ∫ x, η x ∂ν) '' R₀) := fun R₀ hRprob ↦
    ⟨1, by rintro _ ⟨ν, hν, rfl⟩; have := hRprob ν hν; exact (integral_mono (hint_η ν ‹_›)
      (integrable_const 1) hη_le1).trans_eq (by simp [probReal_univ])⟩
  have hbdd_φ_Q : BddAbove ((fun ν : Measure ℝ ↦ ∫ x, φ x ∂ν) '' Q₀) :=
    ⟨M, by rintro _ ⟨ν, hν, rfl⟩; have := hQprob ν hν; exact (integral_mono (hint_φ ν ‹_›)
      (integrable_const M) fun x ↦ (abs_le.mp (hφ_bdd x)).2).trans_eq (by simp [probReal_univ])⟩
  have h2M_lt : 2 * M * S.exp (η ∘ X) < δ / 4 := by
    have hη_mem : η ∘ X ∈ S.vars := comp_mem_of_isBoundedLip S hX hη_lip
    have h0 : 0 ≤ S.exp (η ∘ X) := S.const_le_exp_of_const_le hη_mem fun ω ↦ hη_nonneg _
    have hM_lt : 2 * M < 2 * (M + 1) := by linarith
    calc 2 * M * S.exp (η ∘ X)
      _ ≤ 2 * (M + 1) * S.exp (η ∘ X) := mul_le_mul_of_nonneg_right hM_lt.le h0
      _ < 2 * (M + 1) * (δ / (8 * (M + 1))) := mul_lt_mul_of_pos_left hR_lt (by positivity)
      _ = δ / 4 := by field_simp [show M + 1 ≠ 0 by positivity]; ring
  have hP_le : ProbabilityTheory.upperExpectation P₀ φ ≤ u + δ / 2 := by
    rw [ProbabilityTheory.upperExpectation_apply]
    refine csSup_le (hPne.image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    have := hPprob ν hν
    have hη_le : ∫ x, η x ∂ν ≤ S.exp (η ∘ X) := by
      rw [hPrep η hη_lip]; exact ProbabilityTheory.le_upperExpectation_of_mem (hbdd_η P₀ hPprob) hν
    have hadd : Integrable (fun x ↦ δ / 4 + 2 * M * η x) ν :=
      (integrable_const (δ / 4)).add ((hint_η ν ‹_›).const_mul (2 * M))
    have hle_ν : ∫ x, φ x ∂ν ≤ (∫ x, f x ∂ν) + δ / 4 + 2 * M * ∫ x, η x ∂ν := by
      calc ∫ x, φ x ∂ν
        _ ≤ ∫ x, (f x + (δ / 4 + 2 * M * η x)) ∂ν :=
            integral_mono (hint_φ ν ‹_›) ((f.integrable ν).add hadd) fun x ↦ by
              linarith [(abs_le.mp (hpt x)).1]
        _ = (∫ x, f x ∂ν) + δ / 4 + 2 * M * ∫ x, η x ∂ν := by
            rw [integral_add (f.integrable ν) hadd,
              integral_add (integrable_const (δ / 4)) ((hint_η ν ‹_›).const_mul (2 * M)),
              integral_const_mul]; simp [probReal_univ]; ring
    have hf_lt := hf_P ν hν
    nlinarith
  have hQ_gt : u + δ / 2 < ProbabilityTheory.upperExpectation Q₀ φ := by
    have := hQprob ν₀ hν₀
    have hη_le : ∫ x, η x ∂ν₀ ≤ S.exp (η ∘ X) := by
      rw [hQrep η hη_lip]
      exact ProbabilityTheory.le_upperExpectation_of_mem (hbdd_η Q₀ hQprob) hν₀
    have hadd : Integrable (fun x ↦ δ / 4 + 2 * M * η x) ν₀ :=
      (integrable_const (δ / 4)).add ((hint_η ν₀ ‹_›).const_mul (2 * M))
    have hle_ν₀ : ∫ x, f x ∂ν₀ ≤ (∫ x, φ x ∂ν₀) + δ / 4 + 2 * M * ∫ x, η x ∂ν₀ := by
      calc ∫ x, f x ∂ν₀
        _ ≤ ∫ x, (φ x + (δ / 4 + 2 * M * η x)) ∂ν₀ :=
            integral_mono (f.integrable ν₀) ((hint_φ ν₀ ‹_›).add hadd) fun x ↦ by
              linarith [(abs_le.mp (hpt x)).2]
        _ = (∫ x, φ x ∂ν₀) + δ / 4 + 2 * M * ∫ x, η x ∂ν₀ := by
            rw [integral_add (hint_φ ν₀ ‹_›) hadd,
              integral_add (integrable_const (δ / 4)) ((hint_η ν₀ ‹_›).const_mul (2 * M)),
              integral_const_mul]; simp [probReal_univ]; ring
    have hle_Q := ProbabilityTheory.le_upperExpectation_of_mem hbdd_φ_Q hν₀
    dsimp only [δ] at hle_ν₀ h2M_lt ⊢
    nlinarith
  have hEq : ProbabilityTheory.upperExpectation P₀ φ = ProbabilityTheory.upperExpectation Q₀ φ :=
    (hPrep φ hφ_lip).symm.trans (hQrep φ hφ_lip)
  linarith

private lemma exists_credal_rep_aux {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : Ω → ℝ} (hX : X ∈ S.vars) :
    ∃ P₀ : Set (Measure ℝ),
      P₀.Nonempty ∧
      Convex ℝ≥0 P₀ ∧
      (∀ ν ∈ P₀, IsProbabilityMeasure ν) ∧
      IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ P₀} ∧
      ∀ φ : ℝ → ℝ, IsBoundedLip φ →
        S.exp (φ ∘ X) = ProbabilityTheory.upperExpectation P₀ φ := by
  have htight : IsTightDist S X := IsTightDist.of_mem_vars hX
  let M_hat := onePointCredalSet S X
  have hM_ne : M_hat.Nonempty := by
    obtain ⟨μ, hμ, _⟩ := exists_mem_onePointCredalSet_integral_eq S hX 0
    exact ⟨μ, hμ⟩
  let P₀ : Set (Measure ℝ) :=
    (fun μ : ProbabilityMeasure (OnePoint ℝ) ↦ ((μ : Measure (OnePoint ℝ)).map onePointProj)) ''
      M_hat
  refine ⟨P₀, hM_ne.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
    let ν : Measure (OnePoint ℝ) :=
      a • (μ₁ : Measure (OnePoint ℝ)) + b • (μ₂ : Measure (OnePoint ℝ))
    have hprob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, add_apply, smul_apply, measure_univ]
      change (a : ℝ≥0∞) * 1 + (b : ℝ≥0∞) * 1 = 1
      rw [mul_one, mul_one]
      exact_mod_cast hab
    have hν_mem : (⟨ν, hprob⟩ : ProbabilityMeasure (OnePoint ℝ)) ∈ M_hat := by
      dsimp only [M_hat, onePointCredalSet]
      intro f
      have hint1 : Integrable f (μ₁ : Measure (OnePoint ℝ)) :=
        Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
          (Eventually.of_forall fun z ↦ f.norm_coe_le_norm z)
      have hint2 : Integrable f (μ₂ : Measure (OnePoint ℝ)) :=
        Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
          (Eventually.of_forall fun z ↦ f.norm_coe_le_norm z)
      dsimp only [ProbabilityMeasure.coe_mk, ν]
      change ∫ z, f z ∂((a : ℝ≥0∞) • (μ₁ : Measure (OnePoint ℝ)) +
        (b : ℝ≥0∞) • (μ₂ : Measure (OnePoint ℝ))) ≤ onePointUpperExp S X f
      rw [integral_add_measure (hint1.smul_measure ENNReal.coe_ne_top)
            (hint2.smul_measure ENNReal.coe_ne_top),
        integral_smul_measure, integral_smul_measure]
      simp only [ENNReal.coe_toReal, smul_eq_mul]
      have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
      calc (a : ℝ) * ∫ z, f z ∂(μ₁ : Measure (OnePoint ℝ)) +
            (b : ℝ) * ∫ z, f z ∂(μ₂ : Measure (OnePoint ℝ))
        _ ≤ (a : ℝ) * onePointUpperExp S X f + (b : ℝ) * onePointUpperExp S X f :=
            add_le_add (mul_le_mul_of_nonneg_left (hμ₁ f) a.coe_nonneg)
              (mul_le_mul_of_nonneg_left (hμ₂ f) b.coe_nonneg)
        _ = onePointUpperExp S X f := by rw [← add_mul, hab_real, one_mul]
    refine ⟨⟨ν, hprob⟩, hν_mem, ?_⟩
    dsimp only [ProbabilityMeasure.coe_mk, ν]
    rw [Measure.map_add _ _ measurable_onePointProj,
      Measure.map_smul _ _, Measure.map_smul _ _] <;>
      exact measurable_onePointProj.aemeasurable
  · rintro _ ⟨μ, _, rfl⟩
    exact ⟨by rw [Measure.map_apply measurable_onePointProj MeasurableSet.univ]; simp⟩
  · have hset : {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ P₀} =
        (fun μ : ProbabilityMeasure (OnePoint ℝ) ↦ μ.map onePointProj) '' M_hat := by
      ext ν
      simp only [mem_ofPred_eq, mem_image, P₀]
      constructor
      · rintro ⟨μ, hμ, hmap⟩
        exact ⟨μ, hμ, ProbabilityMeasure.toMeasure_injective hmap⟩
      · rintro ⟨μ, hμ, rfl⟩
        exact ⟨μ, hμ, rfl⟩
    rw [hset]
    exact (isCompact_onePointCredalSet S X).image_of_continuousOn
      (continuousOn_map_onePointProj S hX htight)
  · intro φ hφ
    obtain ⟨C, _, hC⟩ := hφ.bdd_nonneg
    have hmem_of : ∀ ψ : ℝ → ℝ, IsBoundedLip ψ → ψ ∘ X ∈ S.vars := fun _ hψ ↦
      comp_mem_of_isBoundedLip S hX hψ
    have hint_of : ∀ (ψ : ℝ → ℝ) (ν : Measure ℝ), IsBoundedLip ψ → IsProbabilityMeasure ν →
        Integrable ψ ν := fun ψ ν hψ _ ↦ by
      obtain ⟨D, _, hD⟩ := hψ.bdd_nonneg
      exact Integrable.of_bound hψ.continuous.aestronglyMeasurable D
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hD x)
    have hdiff_zero : ∀ ε > 0, |S.exp (φ ∘ X) - ProbabilityTheory.upperExpectation P₀ φ| ≤ ε := by
      intro ε hε
      obtain ⟨M, _, hM_lt⟩ := htight (ε / (2 * (C + 1))) (by positivity)
      obtain ⟨n, hn⟩ := exists_nat_gt M
      let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 ((n + 1 : ℝ) - |x|))
      let η : ℝ → ℝ := fun x ↦ max 0 (min 1 (|x| - (n : ℝ)))
      have hη_lip : IsBoundedLip η := isBoundedLip_rampUp n
      have hχφ_lip : IsBoundedLip (fun x ↦ χ x * φ x) := (isBoundedLip_rampDown (n + 1)).mul hφ
      have hη_exp : S.exp (η ∘ X) < ε / (2 * (C + 1)) :=
        (S.mono (hmem_of η hη_lip) (hmem_of _ (isBoundedLip_rampUp M)) fun ω ↦
          max_le_max_left 0 (min_le_min_left 1 (by linarith))).trans_lt hM_lt
      have hpt : ∀ x : ℝ, |χ x * φ x - φ x| ≤ (C + 1) * η x := fun x ↦ by
        have hfac : χ x * φ x - φ x = -(1 - χ x) * φ x := by ring
        rw [hfac, abs_mul, abs_neg]
        have h1_sub : 1 - χ x = η x := by
          simp only [χ, η]
          rcases le_or_gt |x| (n : ℝ) with hle | hgt
          · rw [min_eq_left (by linarith), max_eq_right zero_le_one,
              min_eq_right (by linarith), max_eq_left (by linarith), sub_self]
          · rcases le_or_gt (n + 1 : ℝ) |x| with hge | hlt
            · rw [min_eq_right (by linarith), max_eq_left (by linarith),
                min_eq_left (by linarith), max_eq_right zero_le_one, sub_zero]
            · rw [min_eq_right (by linarith), max_eq_right (by linarith),
                min_eq_right (by linarith), max_eq_right (by linarith)]
              ring
        rw [abs_of_nonneg (by rw [h1_sub]; exact le_max_left 0 _), h1_sub, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hC x).trans (le_add_of_nonneg_right zero_le_one))
          (le_max_left 0 _)
      have hexp1 : |S.exp (φ ∘ X) - S.exp ((fun x ↦ χ x * φ x) ∘ X)| ≤
          (C + 1) * S.exp (η ∘ X) := by
        have habs_mem : (fun ω ↦ |φ (X ω) - χ (X ω) * φ (X ω)|) ∈ S.vars :=
          S.abs_mem _ (S.vars.sub_mem (hmem_of φ hφ) (hmem_of _ hχφ_lip))
        have h_abs : |S.exp (φ ∘ X) - S.exp ((fun x ↦ χ x * φ x) ∘ X)| ≤
            S.exp (fun ω ↦ |φ (X ω) - χ (X ω) * φ (X ω)|) := by
          have h1 := (S.mono (hmem_of φ hφ) (S.vars.add_mem (hmem_of _ hχφ_lip) habs_mem)
            fun ω ↦ by
              change φ (X ω) ≤ χ (X ω) * φ (X ω) + |φ (X ω) - χ (X ω) * φ (X ω)|
              linarith [le_abs_self (φ (X ω) - χ (X ω) * φ (X ω))]).trans
            (S.subadditive (hmem_of _ hχφ_lip) habs_mem)
          have h2 := (S.mono (hmem_of _ hχφ_lip) (S.vars.add_mem (hmem_of φ hφ) habs_mem)
            fun ω ↦ by
              change χ (X ω) * φ (X ω) ≤ φ (X ω) + |φ (X ω) - χ (X ω) * φ (X ω)|
              linarith [neg_abs_le (φ (X ω) - χ (X ω) * φ (X ω))]).trans
            (S.subadditive (hmem_of φ hφ) habs_mem)
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        exact h_abs.trans ((S.mono habs_mem
          (hmem_of _ (hη_lip.smul (C + 1))) fun ω ↦ by
            dsimp only [Function.comp]; rw [abs_sub_comm]; exact hpt (X ω)).trans_eq
          (S.pos_hom (by positivity) (hmem_of η hη_lip)))
      have hexp2 : |ProbabilityTheory.upperExpectation P₀ (fun x ↦ χ x * φ x) -
          ProbabilityTheory.upperExpectation P₀ φ| ≤ (C + 1) * S.exp (η ∘ X) := by
        have hint_ν : ∀ ν ∈ P₀, ∫ x, (C + 1) * η x ∂ν ≤ (C + 1) * S.exp (η ∘ X) := by
          rintro _ ⟨μ, hμ, rfl⟩
          let fη : C(OnePoint ℝ, ℝ) :=
            OnePoint.continuousMapMk ⟨fun x ↦ (C + 1) * η x, (hη_lip.smul (C + 1)).continuous⟩
              (C + 1) (tendsto_coclosedCompact_of_eq_outside (R := n + 1) fun x hx ↦ by
                have hη1 : η x = 1 := by
                  simp only [η]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
                change (C + 1) * η x = C + 1
                rw [hη1, mul_one])
          rw [integral_map_onePointProj_eq S hX htight hμ
            (hη_lip.smul (C + 1)).continuous fη (fun _ ↦ rfl)]
          exact (hμ fη).trans_eq
            ((onePointUpperExp_eq_exp_of_isBoundedLip S hX (hη_lip.smul (C + 1))
              (fun _ ↦ rfl)).trans (S.pos_hom (by positivity) (hmem_of η hη_lip)))
        apply abs_sub_le_iff.mpr
        refine ⟨?_, ?_⟩
        · rw [sub_le_iff_le_add, ProbabilityTheory.upperExpectation_apply]
          refine csSup_le ((hM_ne.image _).image _) ?_
          rintro _ ⟨ν, hν, rfl⟩
          have hprob : IsProbabilityMeasure ν :=
            let ⟨μ, _, hμν⟩ := hν
            hμν ▸ ⟨by rw [Measure.map_apply measurable_onePointProj MeasurableSet.univ]; simp⟩
          calc ∫ x, χ x * φ x ∂ν
            _ ≤ ∫ x, (φ x + (C + 1) * η x) ∂ν :=
                integral_mono (hint_of _ ν hχφ_lip hprob)
                  ((hint_of φ ν hφ hprob).add (hint_of _ ν (hη_lip.smul (C + 1)) hprob))
                  fun x ↦ by linarith [(abs_le.mp (hpt x)).2]
            _ = (∫ x, φ x ∂ν) + (∫ x, (C + 1) * η x ∂ν) :=
                integral_add (hint_of φ ν hφ hprob) (hint_of _ ν (hη_lip.smul (C + 1)) hprob)
            _ ≤ ProbabilityTheory.upperExpectation P₀ φ + (C + 1) * S.exp (η ∘ X) :=
                add_le_add (ProbabilityTheory.le_upperExpectation_of_mem
                  (bddAbove_integral_map_onePointProj S X hφ) hν) (hint_ν ν hν)
            _ = (C + 1) * S.exp (η ∘ X) + ProbabilityTheory.upperExpectation P₀ φ := add_comm _ _
        · rw [sub_le_iff_le_add, ProbabilityTheory.upperExpectation_apply]
          refine csSup_le ((hM_ne.image _).image _) ?_
          rintro _ ⟨ν, hν, rfl⟩
          have hprob : IsProbabilityMeasure ν :=
            let ⟨μ, _, hμν⟩ := hν
            hμν ▸ ⟨by rw [Measure.map_apply measurable_onePointProj MeasurableSet.univ]; simp⟩
          calc ∫ x, φ x ∂ν
            _ ≤ ∫ x, (χ x * φ x + (C + 1) * η x) ∂ν :=
                integral_mono (hint_of φ ν hφ hprob)
                  ((hint_of _ ν hχφ_lip hprob).add (hint_of _ ν (hη_lip.smul (C + 1)) hprob))
                  fun x ↦ by linarith [(abs_le.mp (hpt x)).1]
            _ = (∫ x, χ x * φ x ∂ν) + (∫ x, (C + 1) * η x ∂ν) :=
                integral_add (hint_of _ ν hχφ_lip hprob) (hint_of _ ν (hη_lip.smul (C + 1)) hprob)
            _ ≤ ProbabilityTheory.upperExpectation P₀ (fun x ↦ χ x * φ x) +
                  (C + 1) * S.exp (η ∘ X) :=
                add_le_add (ProbabilityTheory.le_upperExpectation_of_mem
                  (bddAbove_integral_map_onePointProj S X hχφ_lip) hν) (hint_ν ν hν)
            _ = (C + 1) * S.exp (η ∘ X) +
                  ProbabilityTheory.upperExpectation P₀ (fun x ↦ χ x * φ x) := add_comm _ _
      have hmid := upperExpectation_map_onePointProj_trunc_eq S hX htight hφ n
      have hprod_lt : (C + 1) * S.exp (η ∘ X) < ε / 2 := by
        calc (C + 1) * S.exp (η ∘ X)
          _ < (C + 1) * (ε / (2 * (C + 1))) :=
              mul_lt_mul_of_pos_left hη_exp (by positivity)
          _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
      calc |S.exp (φ ∘ X) - ProbabilityTheory.upperExpectation P₀ φ|
        _ ≤ |S.exp (φ ∘ X) - S.exp ((fun x ↦ χ x * φ x) ∘ X)| +
              |ProbabilityTheory.upperExpectation P₀ (fun x ↦ χ x * φ x) -
                ProbabilityTheory.upperExpectation P₀ φ| := by
            rw [← hmid]
            simpa [sub_add_sub_cancel] using abs_add_le
              (S.exp (φ ∘ X) - S.exp ((fun x ↦ χ x * φ x) ∘ X))
              (S.exp ((fun x ↦ χ x * φ x) ∘ X) - ProbabilityTheory.upperExpectation P₀ φ)
        _ ≤ (C + 1) * S.exp (η ∘ X) + (C + 1) * S.exp (η ∘ X) := add_le_add hexp1 hexp2
        _ ≤ ε / 2 + ε / 2 := add_le_add hprod_lt.le hprod_lt.le
        _ = ε := add_halves ε
    exact eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [hdiff_zero ε hε])

public section

/-- **Hu–Li / Li–Lin compact-convex credal representation (eq. `(4.1)`)**:
for every `X ∈ S.vars`, there exists a unique nonempty, convex, narrowly compact set `P₀` of
Borel probability measures on `ℝ` such that `𝔼[φ(X)] = 𝔼^{P₀}[φ]` for every `φ ∈ C_{b,Lip}(ℝ)`. -/
theorem exists_weaklyCompact_convex_credal_rep {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : Ω → ℝ} (hX : X ∈ S.vars) :
    ∃! P₀ : Set (Measure ℝ),
      P₀.Nonempty ∧
      Convex ℝ≥0 P₀ ∧
      (∀ ν ∈ P₀, IsProbabilityMeasure ν) ∧
      IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ P₀} ∧
      ∀ φ : ℝ → ℝ, IsBoundedLip φ →
        S.exp (φ ∘ X) = ProbabilityTheory.upperExpectation P₀ φ := by
  obtain ⟨P₀, hPne, hPconv, hPprob, hPcomp, hPrep⟩ := exists_credal_rep_aux hX
  refine ⟨P₀, ⟨hPne, hPconv, hPprob, hPcomp, hPrep⟩, fun Q₀ hQ₀ ↦ ?_⟩
  obtain ⟨hQne, hQconv, hQprob, hQcomp, hQrep⟩ := hQ₀
  exact Set.Subset.antisymm
    (subset_of_upperExpectation_eq_boundedLip hX hPne hPconv hPprob hPcomp hQprob hPrep hQrep)
    (subset_of_upperExpectation_eq_boundedLip hX hQne hQconv hQprob hQcomp hPprob hQrep hPrep)

end

end Papers.arxiv_2106_00902

end OnePointHelpers

public section

open scoped Topology

namespace Papers.arxiv_2106_00902

/-- Vanishing of `𝔼[ψₙ(X)]` as `n → ∞` implies tightness `IsTightDist S X` of `X`. -/
theorem IsTightDist.of_psiCutoff_tendsto {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : Ω → ℝ} (hX : X ∈ S.vars)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ S.exp (psiCutoff n ∘ X)) Filter.atTop (𝓝 0)) :
    IsTightDist S X := by
  intro ε hε
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hmem_ramp : (fun x : ℝ ↦ max 0 (min 1 (|x| - (n : ℝ)))) ∘ X ∈ S.vars :=
    S.comp_lip_mem (fun v : Fin 1 → ℝ ↦ (fun x : ℝ ↦ max 0 (min 1 (|x| - (n : ℝ)))) (v 0))
      ((isBoundedLip_rampUp (n : ℝ)).comp (LipschitzWith.of_dist_le_mul fun u v ↦ by
        calc dist (u 0) (v 0) ≤ dist u v := dist_le_pi_dist u v 0
          _ = ↑(1 : NNReal) * dist u v := by simp))
      (fun _ ↦ X) (fun _ ↦ hX)
  have hmem_psi : psiCutoff n ∘ X ∈ S.vars :=
    S.comp_lip_mem (fun v : Fin 1 → ℝ ↦ psiCutoff n (v 0))
      ((psiCutoff_isBoundedLip n).comp (LipschitzWith.of_dist_le_mul fun u v ↦ by
        calc dist (u 0) (v 0) ≤ dist u v := dist_le_pi_dist u v 0
          _ = ↑(1 : NNReal) * dist u v := by simp))
      (fun _ ↦ X) (fun _ ↦ hX)
  have hpt : ((fun x : ℝ ↦ max 0 (min 1 (|x| - (n : ℝ)))) ∘ X) ≤ psiCutoff n ∘ X := by
    intro ω
    dsimp only [Function.comp]
    rw [psiCutoff_apply]
    rcases le_total (|X ω| - (n : ℝ)) 0 with hle | hge
    · have hmin0 : min 1 (|X ω| - (n : ℝ)) ≤ 0 := (min_le_right _ _).trans hle
      rw [max_eq_left hmin0]
      exact le_max_left 0 _
    · have h1 : min 1 (|X ω| - (n : ℝ)) ≤ min (n : ℝ) (|X ω| - (n : ℝ)) :=
        min_le_min_right _ hn_real
      have h2 : min (n : ℝ) (|X ω| - (n : ℝ)) ≤ min (n : ℝ) ((n : ℝ) * (|X ω| - ((n : ℝ) - 1))) :=
        min_le_min_left (n : ℝ) (by nlinarith)
      exact max_le_max le_rfl (h1.trans h2)
  have hexp_lt : S.exp (psiCutoff n ∘ X) < ε := by
    have h := hN n (le_max_left N 1)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  refine ⟨(n : ℝ), by positivity, (S.mono hmem_ramp hmem_psi hpt).trans_lt hexp_lt⟩

end Papers.arxiv_2106_00902

end
