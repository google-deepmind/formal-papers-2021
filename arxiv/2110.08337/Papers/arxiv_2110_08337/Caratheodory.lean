module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro F. da Silva Júnior, "On the
   Integrability of Pfaffian Forms on ${\mathbb R}^{n}$", arXiv:2110.08337 (v3),
   https://arxiv.org/abs/2110.08337. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08337.Defs
public import Papers.arxiv_2110_08337.PfaffCurves

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Papers.arxiv_2110_08337.BuchdahlVariation
import Papers.arxiv_2110_08337.ClairautFrobenius

/-!
# Carathéodory's Local Integrability Theorem on `ℝⁿ`

This module completes the formalization of Theorem 4 (Carathéodory's Theorem) in Section 2.2 of
`arXiv:2110.08337v3` on open subsets `B ⊆ EuclideanSpace ℝ (Fin n)`, under standard Lean axioms:

1. **Sufficiency**: Combining the algebraic Clairaut pivot identity
   `F_k ℜ_{abc} = F_a ℜ_{bck} + F_b ℜ_{cak} + F_c ℜ_{abk}` with Buchdahl's variational ball
   reachability theorem (`exists_ball_pfaffReachable_of_clairautTerm_ne_zero`), ball
   connectedness, and Clairaut–Frobenius local sufficiency
   (`locallyIntegrableOn_of_clairautTerm_eq_zero`), all three forms of Carathéodory horizontal
   inaccessibility (ambient, local neighborhood, and neighborhood-restricted curves) imply
   `IsLocallyIntegrableOn ω B` for every smooth pointwise non-singular Pfaffian `1`-form `ω` on `B`.
2. **Necessity**: Using Frobenius plaque charts (`exists_frobenius_plaque_chart`), countable
   rational ball coverings, Lebesgue's number lemma, rational hyperplane transitions across
   overlapping plaque charts, and the Baire Category Theorem (`EuclideanSpace ℝ (Fin n)` is
   completely metrizable), every locally integrable pointwise non-singular `1`-form satisfies
   `HasAmbientCaratheodoryInaccessibilityOn ω B` (and hence `HasCaratheodoryInaccessibilityOn ω B`).
3. **Full characterization and singular-point counterexample**: Equivalence theorems relating local
   integrability to Carathéodory horizontal inaccessibility, plus the explicit polynomial form
   `x_1 dx_0 + 2 x_0 dx_1` on `ℝ²` satisfying ambient Carathéodory inaccessibility and
   `IsNotIdenticallyNullOn` yet failing local integrability at the origin.

## Main declarations

* `Papers.«arxiv-2110.08337».HasLocalCaratheodoryInaccessibilityOn`: local neighborhood form of
  Carathéodory horizontal inaccessibility around every point of `B`.
* `Papers.«arxiv-2110.08337».clairautTerm_mul_pfaffianComponent_eq` /
  `exists_clairautTerm_ne_zero_with_index`: algebraic pivot identity isolating a nonzero
  `clairautTerm ω i₀ j₀ k x` whenever `F_k(x) ≠ 0` and some `ℜ_{abc}(x) ≠ 0`.
* `Papers.«arxiv-2110.08337».locallyIntegrableOn_of_hasAmbientCaratheodoryInaccessibilityOn` /
  `locallyIntegrableOn_of_hasLocalCaratheodoryInaccessibilityOn` /
  `locallyIntegrableOn_of_hasCaratheodoryInaccessibilityOn`: sufficiency of Carathéodory
  horizontal inaccessibility for local integrability.
* `Papers.«arxiv-2110.08337».hasAmbientCaratheodoryInaccessibilityOn_of_isLocallyIntegrableOn` /
  `IsLocallyIntegrableOn.hasCaratheodoryInaccessibilityOn`: Baire-category necessity of Carathéodory
  horizontal inaccessibility.
* `Papers.«arxiv-2110.08337».locallyIntegrableOn_iff_hasAmbientCaratheodoryInaccessibilityOn` /
  `locallyIntegrableOn_iff_hasLocalCaratheodoryInaccessibilityOn` /
  `locallyIntegrableOn_iff_hasCaratheodoryInaccessibilityOn`: Carathéodory's Theorem.
* `Papers.«arxiv-2110.08337».caratheodorySkewForm` /
  `counterexample_caratheodory_notIdenticallyNull`: polynomial counterexample showing that pointwise
  non-singularity (`IsNonsingularOn`) cannot be weakened to `IsNotIdenticallyNullOn`.

## Source correspondence

* `arXiv:2110.08337v3`, Theorem 4 (`main.tex:376-507`):
  `clairautTerm_mul_pfaffianComponent_eq`, `exists_clairautTerm_ne_zero_with_index`,
  `locallyIntegrableOn_of_hasAmbientCaratheodoryInaccessibilityOn`,
  `locallyIntegrableOn_of_hasCaratheodoryInaccessibilityOn`,
  `hasAmbientCaratheodoryInaccessibilityOn_of_isLocallyIntegrableOn`,
  `locallyIntegrableOn_iff_hasAmbientCaratheodoryInaccessibilityOn`,
  `locallyIntegrableOn_iff_hasLocalCaratheodoryInaccessibilityOn`,
  `locallyIntegrableOn_iff_hasCaratheodoryInaccessibilityOn`.

## Formalization notes

Carathéodory's Theorem requires pointwise non-singularity (`IsNonsingularOn ω B`): at a zero of `ω`,
`F_k = 0` for all `k` (`main.tex:506`). Under `IsNotIdenticallyNullOn` alone, the smooth `1`-form
`caratheodorySkewForm = x_1 dx_0 + 2 x_0 dx_1` on `ℝ²` satisfies ambient Carathéodory
inaccessibility everywhere (since `d(x_0 x_1^2) = x_1 ω`), yet fails to be locally integrable at
the origin (`counterexample_caratheodory_notIdenticallyNull`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2110_08337

open Filter Set Topology

/-! ### Local Carathéodory inaccessibility predicate and algebraic pivot identity -/

/-- Local neighborhood Carathéodory horizontal-inaccessibility predicate on `B`: every point
`p ∈ B` admits an open neighborhood `U ⊆ B` satisfying
`HasAmbientCaratheodoryInaccessibilityOn ω U`. -/
def HasLocalCaratheodoryInaccessibilityOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ B, ∃ U ⊆ B, IsOpen U ∧ p ∈ U ∧ HasAmbientCaratheodoryInaccessibilityOn ω U

@[simp]
theorem hasLocalCaratheodoryInaccessibilityOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    HasLocalCaratheodoryInaccessibilityOn ω B ↔
      ∀ p ∈ B, ∃ U ⊆ B, IsOpen U ∧ p ∈ U ∧ HasAmbientCaratheodoryInaccessibilityOn ω U := by
  rfl

/-- Ambient Carathéodory horizontal inaccessibility on an open set `B` implies the local
neighborhood version (`U = B`). -/
theorem HasAmbientCaratheodoryInaccessibilityOn.hasLocalCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B)
    (h : HasAmbientCaratheodoryInaccessibilityOn ω B) :
    HasLocalCaratheodoryInaccessibilityOn ω B :=
  fun _ hp ↦ ⟨B, Subset.rfl, hB, hp, h⟩

/-- Algebraic Clairaut pivot identity:
`F_k ℜ_{abc} = F_a ℜ_{bck} + F_b ℜ_{cak} + F_c ℜ_{abk}`. -/
theorem clairautTerm_mul_pfaffianComponent_eq {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (a b c k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pfaffianComponent ω k x * clairautTerm ω a b c x =
      pfaffianComponent ω a x * clairautTerm ω b c k x +
        pfaffianComponent ω b x * clairautTerm ω c a k x +
        pfaffianComponent ω c x * clairautTerm ω a b k x := by
  simp only [clairautTerm_apply]
  ring

/-- Whenever `F_k(x) ≠ 0` and some Clairaut expression `ℜ_{abc}(x)` is nonzero, there exist
indices `i₀, j₀ : Fin n` with `ℜ_{i₀ j₀ k}(x) ≠ 0`. -/
theorem exists_clairautTerm_ne_zero_with_index {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {a b c k : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (hFk : pfaffianComponent ω k x ≠ 0) (hR : clairautTerm ω a b c x ≠ 0) :
    ∃ i₀ j₀ : Fin n, clairautTerm ω i₀ j₀ k x ≠ 0 := by
  by_contra! hzero
  have hmul := clairautTerm_mul_pfaffianComponent_eq ω a b c k x
  rw [hzero b c, hzero c a, hzero a b] at hmul
  simp only [mul_zero, add_zero] at hmul
  exact mul_ne_zero hFk hR hmul

/-! ### Sufficiency of Carathéodory horizontal inaccessibility -/

/-- Under ambient Carathéodory horizontal inaccessibility on `B`, every Clairaut quantity
`clairautTerm ω a b c x` vanishes at every point `x ∈ B`. -/
theorem clairautTerm_eq_zero_of_hasAmbientCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hcar : HasAmbientCaratheodoryInaccessibilityOn ω B) :
    ∀ x ∈ B, ∀ a b c : Fin n, clairautTerm ω a b c x = 0 := by
  intro x hx a b c
  by_contra hR
  obtain ⟨k, hFk⟩ := isNonsingularOn_iff_exists_component_ne_zero.mp hns x hx
  obtain ⟨i₀, j₀, hR'⟩ := exists_clairautTerm_ne_zero_with_index hFk hR
  obtain ⟨δ, hδ, hball⟩ := exists_ball_pfaffReachable_of_clairautTerm_ne_zero hω hx hFk hR'
  have hBo : IsOpen B := ((isPfaffianFormOn_iff ω B).mp hω).1
  let M : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x δ ∩ B
  have hMo : IsOpen M := Metric.isOpen_ball.inter hBo
  have hxM : x ∈ M := ⟨Metric.mem_ball_self hδ, hx⟩
  obtain ⟨q, hqM, hnr⟩ :=
    (hasAmbientCaratheodoryInaccessibilityOn_iff ω B).mp hcar x hx M inter_subset_right hMo hxM
  exact hnr (hball q hqM.1)

/-- **Carathéodory sufficiency (ambient curves)**: if a smooth pointwise non-singular Pfaffian
`1`-form `ω` on an open set `B ⊆ ℝⁿ` satisfies `HasAmbientCaratheodoryInaccessibilityOn ω B`, then
`ω` is locally integrable on `B`. -/
theorem locallyIntegrableOn_of_hasAmbientCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hcar : HasAmbientCaratheodoryInaccessibilityOn ω B) :
    IsLocallyIntegrableOn ω B :=
  locallyIntegrableOn_of_clairautTerm_eq_zero hω hns
    (clairautTerm_eq_zero_of_hasAmbientCaratheodoryInaccessibilityOn hω hns hcar)

/-- **Carathéodory sufficiency (local neighborhoods)**: if a smooth pointwise non-singular Pfaffian
`1`-form `ω` on an open set `B ⊆ ℝⁿ` satisfies `HasLocalCaratheodoryInaccessibilityOn ω B`, then `ω`
is locally integrable on `B`. -/
theorem locallyIntegrableOn_of_hasLocalCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hcar : HasLocalCaratheodoryInaccessibilityOn ω B) :
    IsLocallyIntegrableOn ω B := by
  have hBo : IsOpen B := ((isPfaffianFormOn_iff ω B).mp hω).1
  refine (isLocallyIntegrableOn_iff ω B).mpr ⟨hBo, fun p hp ↦ ?_⟩
  obtain ⟨U, hUB, hUo, hpU, hcarU⟩ :=
    (hasLocalCaratheodoryInaccessibilityOn_iff ω B).mp hcar p hp
  have hlocU : IsLocallyIntegrableOn ω U :=
    locallyIntegrableOn_of_hasAmbientCaratheodoryInaccessibilityOn
      (hω.mono_open hUo hUB)
      ((isNonsingularOn_iff ω U).mpr fun x hx ↦ (isNonsingularOn_iff ω B).mp hns x (hUB hx))
      hcarU
  obtain ⟨M, hMU, hMo, hpM, hintM⟩ := ((isLocallyIntegrableOn_iff ω U).mp hlocU).2 p hpU
  exact ⟨M, hMU.trans hUB, hMo, hpM, hintM⟩

private theorem continuousOn_clairautTerm_loc {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hω : IsPfaffianFormOn ω U) (i j k : Fin n) :
    ContinuousOn (clairautTerm ω i j k) U := by
  rcases isPfaffianFormOn_iff_components.mp hω with ⟨hU, hc⟩
  have hd : ∀ m l : Fin n, ContinuousOn (partialDeriv (pfaffianComponent ω m) l) U := by
    intro m l
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ (pfaffianComponent ω m) U) U :=
      (hc m).fderivWithin hU.uniqueDiffOn (by simp)
    have hclm : Continuous fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single l 1) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).continuous
    refine (hclm.comp_continuousOn hf.continuousOn).congr fun x hx ↦ ?_
    simp [partialDeriv_apply, fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
      (((hc m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  rw [clairautTerm_def]
  exact ContinuousOn.add (ContinuousOn.add
    ((hc i).continuousOn.mul ((hd k j).sub (hd j k)))
    ((hc j).continuousOn.mul ((hd i k).sub (hd k i))))
    ((hc k).continuousOn.mul ((hd j i).sub (hd i j)))

/-- **Carathéodory sufficiency (neighborhood-restricted curves)**: if a smooth pointwise
non-singular Pfaffian `1`-form `ω` on an open set `B ⊆ ℝⁿ` satisfies
`HasCaratheodoryInaccessibilityOn ω B`, then `ω` is locally integrable on `B`. -/
theorem locallyIntegrableOn_of_hasCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hcar : HasCaratheodoryInaccessibilityOn ω B) :
    IsLocallyIntegrableOn ω B := by
  refine locallyIntegrableOn_of_clairautTerm_eq_zero hω hns fun x₀ hx₀ a b c ↦ ?_
  by_contra hR
  obtain ⟨k, hFk⟩ := isNonsingularOn_iff_exists_component_ne_zero.mp hns x₀ hx₀
  obtain ⟨i₀, j₀, hR'⟩ := exists_clairautTerm_ne_zero_with_index hFk hR
  have hBo : IsOpen B := ((isPfaffianFormOn_iff ω B).mp hω).1
  have hFk_cont : ContinuousOn (pfaffianComponent ω k) B :=
    ((isPfaffianFormOn_iff_components.mp hω).2 k).continuousOn
  have hR_cont : ContinuousOn (clairautTerm ω i₀ j₀ k) B :=
    continuousOn_clairautTerm_loc hω i₀ j₀ k
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := B ∩ (pfaffianComponent ω k) ⁻¹' {0}ᶜ
  let U₂ : Set (EuclideanSpace ℝ (Fin n)) := B ∩ (clairautTerm ω i₀ j₀ k) ⁻¹' {0}ᶜ
  have hU₁ : IsOpen U₁ := hFk_cont.isOpen_inter_preimage hBo isOpen_compl_singleton
  have hU₂ : IsOpen U₂ := hR_cont.isOpen_inter_preimage hBo isOpen_compl_singleton
  have hx₀U : x₀ ∈ U₁ ∩ U₂ := ⟨⟨hx₀, hFk⟩, ⟨hx₀, hR'⟩⟩
  obtain ⟨R, hRpos, hball_U⟩ := Metric.isOpen_iff.mp (hU₁.inter hU₂) x₀ hx₀U
  let M : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ R
  have hMB : M ⊆ B := fun _ hy ↦ (hball_U hy).1.1
  have hωM : IsPfaffianFormOn ω M := hω.mono_open Metric.isOpen_ball hMB
  have hstep : ∀ y ∈ M, ∃ δ > 0, ∀ q ∈ Metric.ball y δ, IsPfaffReachable ω M y q := by
    intro y hy
    exact exists_ball_pfaffReachable_of_clairautTerm_ne_zero hωM hy
      (hball_U hy).1.2 (hball_U hy).2.2
  let C : Set (EuclideanSpace ℝ (Fin n)) := {q ∈ M | IsPfaffReachable ω M x₀ q}
  let D : Set (EuclideanSpace ℝ (Fin n)) := {q ∈ M | ¬ IsPfaffReachable ω M x₀ q}
  have hC_open : IsOpen C := by
    refine Metric.isOpen_iff.mpr fun q ⟨hqM, hxq⟩ ↦ ?_
    obtain ⟨δ, hδ, hqball⟩ := hstep q hqM
    obtain ⟨ε, hε, hMball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball q hqM
    refine ⟨min δ ε, lt_min hδ hε, fun z hz ↦ ?_⟩
    have hz1 : z ∈ Metric.ball q δ := (Metric.ball_subset_ball (min_le_left _ _)) hz
    have hz2 : z ∈ M := hMball ((Metric.ball_subset_ball (min_le_right _ _)) hz)
    exact ⟨hz2, hxq.trans (hqball z hz1)⟩
  have hD_open : IsOpen D := by
    refine Metric.isOpen_iff.mpr fun q ⟨hqM, hnxq⟩ ↦ ?_
    obtain ⟨δ, hδ, hqball⟩ := hstep q hqM
    obtain ⟨ε, hε, hMball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball q hqM
    refine ⟨min δ ε, lt_min hδ hε, fun z hz ↦ ?_⟩
    have hz1 : z ∈ Metric.ball q δ := (Metric.ball_subset_ball (min_le_left _ _)) hz
    have hz2 : z ∈ M := hMball ((Metric.ball_subset_ball (min_le_right _ _)) hz)
    exact ⟨hz2, fun hxz ↦ hnxq (hxz.trans (hqball z hz1).symm)⟩
  have hCD_disj : Disjoint C D :=
    Set.disjoint_left.mpr fun _ hC hD ↦ hD.2 hC.2
  have hM_cov : M ⊆ C ∪ D := fun q hqM ↦ by
    by_cases hq : IsPfaffReachable ω M x₀ q
    · exact Or.inl ⟨hqM, hq⟩
    · exact Or.inr ⟨hqM, hq⟩
  have hMC_ne : (M ∩ C).Nonempty :=
    ⟨x₀, Metric.mem_ball_self hRpos, Metric.mem_ball_self hRpos,
      isPfaffReachable_refl (Metric.mem_ball_self hRpos)⟩
  have hM_sub_C : M ⊆ C :=
    (convex_ball x₀ R).isPreconnected.subset_left_of_subset_union
      hC_open hD_open hCD_disj hM_cov hMC_ne
  obtain ⟨q, hqM, hnr⟩ :=
    (hasCaratheodoryInaccessibilityOn_iff ω B).mp hcar x₀ hx₀ M hMB
      Metric.isOpen_ball (Metric.mem_ball_self hRpos)
  exact hnr (hM_sub_C hqM).2

/-! ### Private Euclidean approximation and plaque-transition helpers for necessity -/

private theorem norm_le_sum_abs_euclidean {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ≤ ∑ i : Fin n, |w i| := by
  have hw : w = ∑ i : Fin n, (w i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc
    ‖w‖ = ‖∑ i : Fin n, (w i) • EuclideanSpace.single i (1 : ℝ)‖ := congrArg norm hw
    _ ≤ ∑ i : Fin n, ‖(w i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |w i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hn1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [norm_smul, Real.norm_eq_abs, hn1, mul_one]

private theorem exists_rat_approx_ball {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → ℚ, dist (WithLp.toLp 2 fun i ↦ (q i : ℝ)) x < δ := by
  let ε : ℝ := δ / ((n : ℝ) + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hcoord : ∀ i : Fin n, ∃ r : ℚ, |(r : ℝ) - x i| < ε := fun i ↦ by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x i - ε < x i + ε by linarith)
    exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hcoord
  refine ⟨q, ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (q i : ℝ)
  calc
    dist y x = ‖y - x‖ := dist_eq_norm y x
    _ ≤ ∑ i : Fin n, |(y - x) i| := norm_le_sum_abs_euclidean (y - x)
    _ ≤ (Finset.univ : Finset (Fin n)).card • ε :=
      Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ (hq i).le
    _ = (n : ℝ) * ε := by simp [nsmul_eq_mul]
    _ < ((n : ℝ) + 1) * ε := by
      gcongr
      linarith
    _ = δ := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp [ε]
      field_simp [hn1]

private theorem plaque_transition_const {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {Φ₁ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {a₁ : EuclideanSpace ℝ (Fin n)} {ρ₁ : ℝ} {k₁ : Fin n}
    {μ₁ μ₂ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {W₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hball₁ : Metric.ball a₁ ρ₁ ⊆ Φ₁.source)
    (hΦ₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ₁ Φ₁.source)
    (hIF₁ : IsIntegratingFactorOn ω μ₁ (fun z ↦ Φ₁.symm z k₁) (Φ₁ '' Metric.ball a₁ ρ₁))
    (hW₂_open : IsOpen W₂)
    (hIF₂ : IsIntegratingFactorOn ω μ₂ ψ₂ W₂)
    {z : EuclideanSpace ℝ (Fin n)}
    (hz₁ : z ∈ Φ₁ '' Metric.ball a₁ ρ₁) (hz₂ : z ∈ W₂) :
    ∃ q : Fin n → ℚ,
      let y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (Function.update (fun j ↦ (q j : ℝ)) k₁ (Φ₁.symm z k₁))
      y ∈ Metric.ball a₁ ρ₁ ∧ Φ₁ y ∈ Φ₁ '' Metric.ball a₁ ρ₁ ∩ W₂ ∧
        ψ₂ z = ψ₂ (Φ₁ y) := by
  let W₁ : Set (EuclideanSpace ℝ (Fin n)) := Φ₁ '' Metric.ball a₁ ρ₁
  let ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ Φ₁.symm w k₁
  obtain ⟨u, hu, rfl⟩ := hz₁
  have hy₀_eq : Φ₁.symm (Φ₁ u) = u := Φ₁.left_inv (hball₁ hu)
  let y₀ : EuclideanSpace ℝ (Fin n) := Φ₁.symm (Φ₁ u)
  have hy₀_ball : y₀ ∈ Metric.ball a₁ ρ₁ := by simpa [y₀, hy₀_eq] using hu
  have hΦy₀ : Φ₁ y₀ = Φ₁ u := by simp [y₀, hy₀_eq]
  let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball a₁ ρ₁ ∩ Φ₁ ⁻¹' W₂
  have hU_open : IsOpen U :=
    (hΦ₁_smooth.continuousOn.mono hball₁).isOpen_inter_preimage Metric.isOpen_ball hW₂_open
  have hy₀U : y₀ ∈ U := ⟨hy₀_ball, by simpa [hΦy₀] using hz₂⟩
  obtain ⟨δ, hδ, hball_U⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀U
  obtain ⟨q, hq_ball⟩ := exists_rat_approx_ball y₀ hδ
  let y_raw : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (q j : ℝ)
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Function.update (fun j ↦ (q j : ℝ)) k₁ (Φ₁.symm (Φ₁ u) k₁))
  have hy_dist : dist y y₀ ≤ dist y_raw y₀ := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hjk : j = k₁
    · subst hjk
      have hyk : y j = y₀ j := by simp [y, y₀]
      rw [hyk, dist_self]
      simp
    · have hyj : y j = y_raw j := by simp [y, y_raw, hjk]
      rw [hyj]
  have hy_ball : y ∈ Metric.ball y₀ δ :=
    Metric.mem_ball.mpr (lt_of_le_of_lt hy_dist (Metric.mem_ball.mp hq_ball))
  have hy_U : y ∈ U := hball_U hy_ball
  refine ⟨q, hy_U.1, ⟨⟨y, hy_U.1, rfl⟩, hy_U.2⟩, ?_⟩
  let σ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • y₀ + t • y
  have hσ_U : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ U := by
    intro t ht
    refine hball_U (Metric.mem_ball.mpr ?_)
    have hsub : σ t - y₀ = t • (y - y₀) := by
      dsimp [σ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      t * ‖y - y₀‖ ≤ 1 * ‖y - y₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = dist y y₀ := by rw [one_mul, dist_eq_norm]
      _ < δ := Metric.mem_ball.mp hy_ball
  have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  let α : ℝ → EuclideanSpace ℝ (Fin n) := Φ₁ ∘ σ
  have hα_c1 : ContDiffOn ℝ 1 α (Icc (0 : ℝ) 1) :=
    (hΦ₁_smooth.comp hσ_smooth.contDiffOn
      fun t ht ↦ hball₁ (hσ_U t ht).1).of_le (by simp)
  have hα_W₁ : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ W₁ :=
    fun t ht ↦ ⟨σ t, (hσ_U t ht).1, rfl⟩
  have hα_W₂ : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ W₂ := fun t ht ↦ (hσ_U t ht).2
  have hψ₁_const : ∀ t ∈ Icc (0 : ℝ) 1, ψ₁ (α t) = y₀ k₁ := by
    intro t ht
    dsimp [ψ₁, α]
    rw [Φ₁.left_inv (hball₁ (hσ_U t ht).1)]
    have hyk : y k₁ = y₀ k₁ := by simp [y, y₀]
    simp [σ, hyk]
    ring
  have hW₁_open : IsOpen W₁ :=
    Φ₁.isOpen_image_of_subset_source Metric.isOpen_ball hball₁
  obtain ⟨_, hψ₁_smooth, _, hω₁⟩ := (isIntegratingFactorOn_iff ω μ₁ ψ₁ W₁).mp hIF₁
  have hhoriz : ∀ t ∈ Icc (0 : ℝ) 1, ω (α t) (fun _ ↦ derivWithin α (Icc (0 : ℝ) 1) t) = 0 := by
    intro t ht
    have hψ₁_diff : DifferentiableAt ℝ ψ₁ (α t) :=
      (hψ₁_smooth.contDiffAt (hW₁_open.mem_nhds (hα_W₁ t ht))).differentiableAt (by simp)
    have hα_d : HasDerivWithinAt α (derivWithin α (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) t :=
      (hα_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (ψ₁ ∘ α)
        (fderiv ℝ ψ₁ (α t) (derivWithin α (Icc (0 : ℝ) 1) t)) (Icc (0 : ℝ) 1) t :=
      hψ₁_diff.hasFDerivAt.comp_hasDerivWithinAt t hα_d
    have hconst_d : HasDerivWithinAt (ψ₁ ∘ α) 0 (Icc (0 : ℝ) 1) t := by
      refine (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (y₀ k₁)).congr ?_ (hψ₁_const t ht)
      intro s hs
      exact hψ₁_const s hs
    have hzero : fderiv ℝ ψ₁ (α t) (derivWithin α (Icc (0 : ℝ) 1) t) = 0 :=
      (hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm.trans
        (hconst_d.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
    rw [hω₁ (α t) (hα_W₁ t ht)]
    simp [TauCeti.differentialOneForm_apply, hzero]
  have hreach12 : IsPfaffReachable ω (W₁ ∩ W₂) (α 0) (α 1) :=
    isPfaffReachable_of_contDiffOn_Icc zero_lt_one hα_c1
      (fun t ht ↦ ⟨hα_W₁ t ht, hα_W₂ t ht⟩) hhoriz
  have hreach2 : IsPfaffReachable ω W₂ (α 0) (α 1) := hreach12.mono inter_subset_right
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := (isPfaffReachable_iff ω W₂ (α 0) (α 1)).mp hreach2
  have hconst2 :=
    integrable_constant_on_pfaffSolution hW₂_open hIF₂ hγ ⟨zero_le_one, le_rfl⟩
  have hα0 : α 0 = Φ₁ u := by
    simp [α, σ, hΦy₀]
  have hα1 : α 1 = Φ₁ y := by
    simp [α, σ]
  rw [hγ0, hγ1, hα0, hα1] at hconst2
  exact hconst2.symm

/-! ### Necessity of Carathéodory horizontal inaccessibility via Baire Category -/

/-- **Carathéodory necessity (ambient curves)**: every locally integrable smooth pointwise
non-singular Pfaffian `1`-form `ω` on an open set `B ⊆ ℝⁿ` satisfies
`HasAmbientCaratheodoryInaccessibilityOn ω B`. -/
theorem hasAmbientCaratheodoryInaccessibilityOn_of_isLocallyIntegrableOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hloc : IsLocallyIntegrableOn ω B) :
    HasAmbientCaratheodoryInaccessibilityOn ω B := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | _
  · refine (hasAmbientCaratheodoryInaccessibilityOn_iff ω B).mpr fun p hp ↦ ?_
    exfalso
    apply (isNonsingularOn_iff ω B).mp hns p hp
    ext v
    rw [oneForm_apply_eq_sum_pfaffianComponent]
    simp
  · have hR : ∀ x ∈ B, ∀ i j k : Fin n, clairautTerm ω i j k x = 0 :=
      clairautTerm_eq_zero_of_isLocallyIntegrableOn hloc
    let center : ((Fin n → ℚ) × ℕ) → EuclideanSpace ℝ (Fin n) :=
      fun b ↦ WithLp.toLp 2 fun i ↦ (b.1 i : ℝ)
    let rad : ((Fin n → ℚ) × ℕ) → ℝ := fun b ↦ 1 / ((b.2 : ℝ) + 1)
    let GoodBall : ((Fin n → ℚ) × ℕ) → Prop := fun b ↦
      ∃ (k : Fin n)
        (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (a : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
        (μ : EuclideanSpace ℝ (Fin n) → ℝ),
        0 < ρ ∧
        Metric.ball a ρ ⊆ Φ.source ∧
        Φ '' Metric.ball a ρ ⊆ B ∧
        IsOpen (Φ '' Metric.ball a ρ) ∧
        Metric.closedBall (center b) (rad b) ⊆ Φ '' Metric.ball a ρ ∧
        Φ '' Metric.ball a ρ ⊆ Φ.target ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target ∧
        IsIntegratingFactorOn ω μ (fun z ↦ Φ.symm z k) (Φ '' Metric.ball a ρ)
    let ChartIdx : Type := { b : (Fin n → ℚ) × ℕ // GoodBall b }
    let k_c : ChartIdx → Fin n := fun b ↦ Classical.choose b.2
    let Φ_c : ChartIdx →
        OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      fun b ↦ Classical.choose (Classical.choose_spec b.2)
    let a_c : ChartIdx → EuclideanSpace ℝ (Fin n) :=
      fun b ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec b.2))
    let ρ_c : ChartIdx → ℝ :=
      fun b ↦ Classical.choose
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec b.2)))
    let μ_c : ChartIdx → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun b ↦ Classical.choose
        (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec b.2))))
    have hprop : ∀ b : ChartIdx,
        0 < ρ_c b ∧
        Metric.ball (a_c b) (ρ_c b) ⊆ (Φ_c b).source ∧
        Φ_c b '' Metric.ball (a_c b) (ρ_c b) ⊆ B ∧
        IsOpen (Φ_c b '' Metric.ball (a_c b) (ρ_c b)) ∧
        Metric.closedBall (center b.1) (rad b.1) ⊆ Φ_c b '' Metric.ball (a_c b) (ρ_c b) ∧
        Φ_c b '' Metric.ball (a_c b) (ρ_c b) ⊆ (Φ_c b).target ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Φ_c b) (Φ_c b).source ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Φ_c b).symm (Φ_c b).target ∧
        IsIntegratingFactorOn ω (μ_c b) (fun z ↦ (Φ_c b).symm z (k_c b))
          (Φ_c b '' Metric.ball (a_c b) (ρ_c b)) :=
      fun b ↦ Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec b.2))))
    let W_c : ChartIdx → Set (EuclideanSpace ℝ (Fin n)) :=
      fun b ↦ Φ_c b '' Metric.ball (a_c b) (ρ_c b)
    let K_c : ChartIdx → Set (EuclideanSpace ℝ (Fin n)) :=
      fun b ↦ Metric.closedBall (center b.1) (rad b.1)
    let ψ_c : ChartIdx → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun b z ↦ (Φ_c b).symm z (k_c b)
    have hB_cov : B ⊆ ⋃ b : ChartIdx, Metric.ball (center b.1) (rad b.1) := by
      intro x hx
      obtain ⟨k, Φ, a, ρ, μ, hρ, hsrc, hWB, hWopen, hxW, hWtgt, hΦs, hΦsym, hIF⟩ :=
        exists_frobenius_plaque_chart hω hns hR hx
      obtain ⟨ε, hε, hball_W⟩ := Metric.isOpen_iff.mp hWopen x hxW
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨q, hq⟩ :=
        exists_rat_approx_ball x (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
      have hcb_W : Metric.closedBall (center (q, m)) (rad (q, m)) ⊆ Φ '' Metric.ball a ρ := by
        intro z hz
        refine hball_W (Metric.mem_ball.mpr ?_)
        have hz1 : dist z (center (q, m)) ≤ rad (q, m) := Metric.mem_closedBall.mp hz
        have htri : dist z x ≤ dist z (center (q, m)) + dist (center (q, m)) x :=
          dist_triangle z (center (q, m)) x
        dsimp [rad] at hz1 ⊢
        linarith
      have hgood : GoodBall (q, m) :=
        ⟨k, Φ, a, ρ, μ, hρ, hsrc, hWB, hWopen, hcb_W, hWtgt, hΦs, hΦsym, hIF⟩
      refine mem_iUnion.mpr ⟨⟨(q, m), hgood⟩, ?_⟩
      change dist x (center (q, m)) < rad (q, m)
      dsimp only [center, rad]
      rw [dist_comm]
      exact hq
    rw [hasAmbientCaratheodoryInaccessibilityOn_iff]
    intro p hp M _ hMo hpM
    let nextVal : ChartIdx → ChartIdx → ℝ → (Fin n → ℚ) → ℝ := fun b₁ b₂ c q ↦
      ψ_c b₂ (Φ_c b₁ (WithLp.toLp 2 (Function.update (fun j ↦ (q j : ℝ)) (k_c b₁) c)))
    let S : ℕ → Set (ChartIdx × ℝ) := Nat.rec
      { mc | p ∈ W_c mc.1 ∧ mc.2 = ψ_c mc.1 p }
      fun _ prev ↦ prev ∪
        ⋃ mc ∈ prev, ⋃ b₂ : ChartIdx, ⋃ q : Fin n → ℚ, {(b₂, nextVal mc.1 b₂ mc.2 q)}
    have hS_count : ∀ r : ℕ, (S r).Countable := by
      intro r
      induction r with
      | zero =>
        have hsub : S 0 ⊆ Set.range fun b : ChartIdx ↦ (b, ψ_c b p) := by
          rintro ⟨b, c⟩ ⟨_, hc⟩
          exact ⟨b, Prod.ext rfl hc.symm⟩
        exact (Set.countable_range _).mono hsub
      | succ r ih =>
        refine ih.union (ih.biUnion fun mc _ ↦ ?_)
        refine Set.countable_iUnion fun b₂ ↦ ?_
        exact Set.countable_iUnion fun q ↦ Set.countable_singleton _
    let R : Set (ChartIdx × ℝ) := ⋃ r : ℕ, S r
    have hR_count : R.Countable := Set.countable_iUnion hS_count
    have hR_mono : ∀ {r : ℕ}, S r ⊆ R := fun {r} ↦ Set.subset_iUnion S r
    have htrace : ∀ (q : EuclideanSpace ℝ (Fin n)), IsPfaffReachable ω B p q →
        ∃ mc ∈ R, q ∈ K_c mc.1 ∧ ψ_c mc.1 q = mc.2 := by
      intro q hreach
      obtain ⟨γ, hγ, hγ0, hγ1⟩ := (isPfaffReachable_iff ω B p q).mp hreach
      obtain ⟨hγc1, hγB, hγω⟩ := (isPfaffSolutionCurve_iff ω B γ).mp hγ
      let cov : ChartIdx → Set ℝ := fun b ↦ γ ⁻¹' Metric.ball (center b.1) (rad b.1)
      have hcov_open : ∀ b : ChartIdx, IsOpen (cov b) :=
        fun b ↦ Metric.isOpen_ball.preimage hγc1.continuous
      have hcov_sub : Icc (0 : ℝ) 1 ⊆ ⋃ b : ChartIdx, cov b := by
        intro t ht
        obtain ⟨b, hb⟩ := mem_iUnion.mp (hB_cov (hγB t ht))
        exact mem_iUnion.mpr ⟨b, hb⟩
      obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hcov_open hcov_sub
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      let Mstep : ℕ := N + 1
      have hMpos : (0 : ℝ) < (Mstep : ℝ) := by positivity
      let tpt : ℕ → ℝ := fun k ↦ (k : ℝ) / (Mstep : ℝ)
      have ht_mem : ∀ {k : ℕ}, k ≤ Mstep → tpt k ∈ Icc (0 : ℝ) 1 := fun {k} hk ↦ by
        refine ⟨div_nonneg (Nat.cast_nonneg k) hMpos.le, ?_⟩
        exact (div_le_one hMpos).mpr (Nat.cast_le.mpr hk)
      have ht_lt : ∀ k : ℕ, tpt k < tpt (k + 1) := fun k ↦ by
        dsimp [tpt]
        gcongr
        exact Nat.lt_succ_self k
      have hstep_cov : ∀ k : ℕ, k ≤ N →
          ∃ b : ChartIdx, ∀ s ∈ Icc (tpt k) (tpt (k + 1)),
            γ s ∈ Metric.ball (center b.1) (rad b.1) := by
        intro k hk
        obtain ⟨b, hb⟩ := hleb (tpt k) (ht_mem (Nat.le_trans hk (Nat.le_succ N)))
        refine ⟨b, fun s hs ↦ hb ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have hdiff : tpt (k + 1) - tpt k = 1 / ((N : ℝ) + 1) := by
          dsimp [tpt, Mstep]
          push_cast
          ring
        linarith [hs.2, hN, hdiff]
      choose bSeq hbSeq using hstep_cov
      have hconst_seg : ∀ (k : ℕ) (hk : k ≤ N),
          ψ_c (bSeq k hk) (γ (tpt (k + 1))) = ψ_c (bSeq k hk) (γ (tpt k)) := by
        intro k hk
        let b := bSeq k hk
        have hsubW : ∀ s ∈ Icc (tpt k) (tpt (k + 1)), γ s ∈ W_c b := fun s hs ↦
          (Metric.ball_subset_closedBall.trans (hprop b).2.2.2.2.1) (hbSeq k hk s hs)
        have hderiv : ∀ s ∈ Icc (tpt k) (tpt (k + 1)),
            ω (γ s) (fun _ ↦ derivWithin γ (Icc (tpt k) (tpt (k + 1))) s) = 0 := by
          intro s hs
          have hs01 : s ∈ Icc (0 : ℝ) 1 :=
            ⟨le_trans (ht_mem (by omega)).1 hs.1, le_trans hs.2 (ht_mem (by omega)).2⟩
          have hd : derivWithin γ (Icc (tpt k) (tpt (k + 1))) s = deriv γ s :=
            ((hγc1.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt).derivWithin
              (uniqueDiffOn_Icc (ht_lt k) s hs)
          rw [hd]
          exact hγω s hs01
        have hreach_seg : IsPfaffReachable ω (W_c b) (γ (tpt k)) (γ (tpt (k + 1))) :=
          isPfaffReachable_of_contDiffOn_Icc (ht_lt k) (hγc1.contDiffOn) hsubW hderiv
        obtain ⟨γ', hγ', hγ'0, hγ'1⟩ := (isPfaffReachable_iff _ _ _ _).mp hreach_seg
        have hconst := integrable_constant_on_pfaffSolution (hprop b).2.2.2.1
          (hprop b).2.2.2.2.2.2.2.2 hγ' ⟨zero_le_one, le_rfl⟩
        rwa [hγ'0, hγ'1] at hconst
      have hinv : ∀ (k : ℕ) (hk : k ≤ N),
          (bSeq k hk, ψ_c (bSeq k hk) (γ (tpt (k + 1)))) ∈ S k := by
        intro k hk
        induction k with
        | zero =>
          have ht0 : tpt 0 = 0 := by simp [tpt]
          have hpW : p ∈ W_c (bSeq 0 hk) := by
            rw [← hγ0, ← ht0]
            exact (Metric.ball_subset_closedBall.trans (hprop _).2.2.2.2.1)
              (hbSeq 0 hk (tpt 0) ⟨le_rfl, (ht_lt 0).le⟩)
          have hval : ψ_c (bSeq 0 hk) (γ (tpt 1)) = ψ_c (bSeq 0 hk) p := by
            rw [hconst_seg 0 hk, ht0, hγ0]
          exact ⟨hpW, hval⟩
        | succ k ih =>
          have hkN : k ≤ N := Nat.le_of_succ_le hk
          have hprev := ih hkN
          let b₁ := bSeq k hkN
          let b₂ := bSeq (k + 1) hk
          let z := γ (tpt (k + 1))
          have hz1 : z ∈ W_c b₁ :=
            (Metric.ball_subset_closedBall.trans (hprop b₁).2.2.2.2.1)
              (hbSeq k hkN (tpt (k + 1)) ⟨(ht_lt k).le, le_rfl⟩)
          have hz2 : z ∈ W_c b₂ :=
            (Metric.ball_subset_closedBall.trans (hprop b₂).2.2.2.2.1)
              (hbSeq (k + 1) hk (tpt (k + 1)) ⟨le_rfl, (ht_lt (k + 1)).le⟩)
          obtain ⟨q_rat, -, -, hψ_eq⟩ := plaque_transition_const
            (hprop b₁).2.1 (hprop b₁).2.2.2.2.2.2.1
            (hprop b₁).2.2.2.2.2.2.2.2 (hprop b₂).2.2.2.1
            (hprop b₂).2.2.2.2.2.2.2.2 hz1 hz2
          have hnext : ψ_c b₂ (γ (tpt (k + 1 + 1))) = nextVal b₁ b₂ (ψ_c b₁ z) q_rat := by
            rw [hconst_seg (k + 1) hk]
            exact hψ_eq
          refine Or.inr ?_
          rw [mem_iUnion₂]
          refine ⟨(b₁, ψ_c b₁ z), hprev, ?_⟩
          rw [mem_iUnion]
          refine ⟨b₂, ?_⟩
          rw [mem_iUnion]
          refine ⟨q_rat, ?_⟩
          exact Prod.ext rfl hnext
      have hlast_mem := hinv N le_rfl
      have htN : tpt (N + 1) = 1 := by
        dsimp [tpt, Mstep]
        exact div_self hMpos.ne'
      let bN := bSeq N le_rfl
      have hqK : q ∈ K_c bN := by
        rw [← hγ1, ← htN]
        exact Metric.ball_subset_closedBall
          (hbSeq N le_rfl (tpt (N + 1)) ⟨(ht_lt N).le, le_rfl⟩)
      refine ⟨(bN, ψ_c bN q), hR_mono (by simpa [htN, hγ1] using hlast_mem), hqK, rfl⟩
    let P : { mc : ChartIdx × ℝ // mc ∈ R } → Set (EuclideanSpace ℝ (Fin n)) :=
      fun mc ↦ { z ∈ K_c mc.1.1 | ψ_c mc.1.1 z = mc.1.2 }
    have hP_closed : ∀ mc : { mc : ChartIdx × ℝ // mc ∈ R }, IsClosed (P mc) := fun mc ↦ by
      let b := mc.1.1
      have hψ_cont : ContinuousOn (ψ_c b) (K_c b) := by
        obtain ⟨_, hψ_sm, _, _⟩ :=
          (isIntegratingFactorOn_iff ω (μ_c b) (ψ_c b) (W_c b)).mp (hprop b).2.2.2.2.2.2.2.2
        exact hψ_sm.continuousOn.mono (hprop b).2.2.2.2.1
      exact hψ_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
    have hP_empty_int : ∀ mc : { mc : ChartIdx × ℝ // mc ∈ R }, interior (P mc) = ∅ := by
      intro mc
      let b := mc.1.1
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hxP : x ∈ P mc := interior_subset (hball (Metric.mem_ball_self hr))
      have hxW : x ∈ W_c b := (hprop b).2.2.2.2.1 hxP.1
      have hxB : x ∈ B := (hprop b).2.2.1 hxW
      obtain ⟨_, _, _, hωb⟩ :=
        (isIntegratingFactorOn_iff ω (μ_c b) (ψ_c b) (W_c b)).mp (hprop b).2.2.2.2.2.2.2.2
      have hev : (fun _ : EuclideanSpace ℝ (Fin n) ↦ mc.1.2) =ᶠ[𝓝 x] ψ_c b := by
        filter_upwards [Metric.ball_mem_nhds x hr] with y hy
        exact (interior_subset (hball hy)).2.symm
      have hdf0 : fderiv ℝ (ψ_c b) x = 0 := by
        rw [← hev.fderiv_eq]
        exact (hasFDerivAt_const mc.1.2 x).fderiv
      have hω0 : ω x = 0 := by
        rw [hωb x hxW]
        ext v
        have hv : v = fun _ ↦ v 0 := by
          ext m
          rw [Fin.eq_zero m]
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          hv, TauCeti.differentialOneForm_apply, hdf0, zero_apply, mul_zero]
        rfl
      exact (isNonsingularOn_iff ω B).mp hns x hxB hω0
    have hP_nd : ∀ mc : { mc : ChartIdx × ℝ // mc ∈ R }, IsNowhereDense (P mc) :=
      fun mc ↦ (hP_closed mc).isNowhereDense_iff.mpr (hP_empty_int mc)
    have hinter_empty : interior (⋃ mc : { mc : ChartIdx × ℝ // mc ∈ R }, P mc) = ∅ :=
      @interior_iUnion_of_isClosed _ _ _ _ hR_count.to_subtype P hP_closed hP_nd
    by_contra! hall
    have hM_sub : M ⊆ ⋃ mc : { mc : ChartIdx × ℝ // mc ∈ R }, P mc := fun q hqM ↦ by
      obtain ⟨mc, hmcR, hqK, hqψ⟩ := htrace q (hall q hqM)
      exact mem_iUnion.mpr ⟨⟨mc, hmcR⟩, hqK, hqψ⟩
    have hM_int : M ⊆ interior (⋃ mc : { mc : ChartIdx × ℝ // mc ∈ R }, P mc) :=
      interior_maximal hM_sub hMo
    rw [hinter_empty] at hM_int
    exact hM_int hpM

/-- **Carathéodory necessity (neighborhood-restricted curves)**: every locally integrable smooth
pointwise non-singular Pfaffian `1`-form `ω` on an open set `B ⊆ ℝⁿ` satisfies
`HasCaratheodoryInaccessibilityOn ω B`. -/
theorem IsLocallyIntegrableOn.hasCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B)
    (hloc : IsLocallyIntegrableOn ω B) :
    HasCaratheodoryInaccessibilityOn ω B :=
  (hasAmbientCaratheodoryInaccessibilityOn_of_isLocallyIntegrableOn hω hns
    hloc).hasCaratheodoryInaccessibilityOn

/-! ### Carathéodory's Theorem equivalences -/

/-- **Theorem 4 (`arXiv:2110.08337v3`, Theorem 4 — Carathéodory's Theorem, ambient form)**: a
smooth pointwise non-singular Pfaffian `1`-form `ω` on an open set `B ⊆ ℝⁿ` is locally integrable on
`B` if and only if `ω` satisfies `HasAmbientCaratheodoryInaccessibilityOn ω B`. -/
theorem locallyIntegrableOn_iff_hasAmbientCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B) :
    IsLocallyIntegrableOn ω B ↔ HasAmbientCaratheodoryInaccessibilityOn ω B :=
  ⟨hasAmbientCaratheodoryInaccessibilityOn_of_isLocallyIntegrableOn hω hns,
    locallyIntegrableOn_of_hasAmbientCaratheodoryInaccessibilityOn hω hns⟩

/-- **Theorem 4 (`arXiv:2110.08337v3`, Theorem 4 — Carathéodory's Theorem, local neighborhood
form)**: a smooth pointwise non-singular Pfaffian `1`-form `ω` on an open set `B ⊆ ℝⁿ` is locally
integrable on `B` if and only if `ω` satisfies `HasLocalCaratheodoryInaccessibilityOn ω B`. -/
theorem locallyIntegrableOn_iff_hasLocalCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B) :
    IsLocallyIntegrableOn ω B ↔ HasLocalCaratheodoryInaccessibilityOn ω B :=
  ⟨fun hloc ↦
    (hasAmbientCaratheodoryInaccessibilityOn_of_isLocallyIntegrableOn hω hns
      hloc).hasLocalCaratheodoryInaccessibilityOn ((isPfaffianFormOn_iff ω B).mp hω).1,
    locallyIntegrableOn_of_hasLocalCaratheodoryInaccessibilityOn hω hns⟩

/-- **Theorem 4 (`arXiv:2110.08337v3`, Theorem 4 — Carathéodory's Theorem, neighborhood-curve
form)**: a smooth pointwise non-singular Pfaffian `1`-form `ω` on an open set `B ⊆ ℝⁿ` is locally
integrable on `B` if and only if `ω` satisfies `HasCaratheodoryInaccessibilityOn ω B`. -/
theorem locallyIntegrableOn_iff_hasCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hω : IsPfaffianFormOn ω B) (hns : IsNonsingularOn ω B) :
    IsLocallyIntegrableOn ω B ↔ HasCaratheodoryInaccessibilityOn ω B :=
  ⟨fun hloc ↦ IsLocallyIntegrableOn.hasCaratheodoryInaccessibilityOn hω hns hloc,
    locallyIntegrableOn_of_hasCaratheodoryInaccessibilityOn hω hns⟩

/-! ### Singular polynomial counterexample under `IsNotIdenticallyNullOn` -/

/-- The polynomial `1`-form `ω = x_1 dx_0 + 2 x_0 dx_1` on `ℝ²`, admitting the global conservation
law `x_1 ω = d(x_0 x_1^2)` while vanishing at the origin. -/
noncomputable def caratheodorySkewForm (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
  pfaffianFormOfComponents ![fun y ↦ y 1, fun y ↦ 2 * y 0] x

theorem caratheodorySkewForm_def :
    caratheodorySkewForm =
      pfaffianFormOfComponents ![fun y ↦ y 1, fun y ↦ 2 * y 0] := by
  rfl

@[simp]
theorem caratheodorySkewForm_apply (x : EuclideanSpace ℝ (Fin 2))
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    caratheodorySkewForm x v = x 1 * v 0 0 + 2 * x 0 * v 0 1 := by
  simp [caratheodorySkewForm, Fin.sum_univ_two, mul_assoc]

/-- Polynomial counterexample showing that Carathéodory's Theorem fails if pointwise
non-singularity (`IsNonsingularOn`) is weakened to `IsNotIdenticallyNullOn`: `caratheodorySkewForm`
is smooth on `ℝ²`, not identically null, and satisfies `HasAmbientCaratheodoryInaccessibilityOn` on
`ℝ²` (every horizontal curve preserves `x_0 x_1^2`), yet fails to be locally integrable around `0`.
-/
theorem counterexample_caratheodory_notIdenticallyNull :
    IsPfaffianFormOn caratheodorySkewForm Set.univ ∧
      IsNotIdenticallyNullOn caratheodorySkewForm Set.univ ∧
      HasAmbientCaratheodoryInaccessibilityOn caratheodorySkewForm Set.univ ∧
      ¬ IsLocallyIntegrableOn caratheodorySkewForm Set.univ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hc0 : pfaffianComponent caratheodorySkewForm 0 = fun x ↦ p1 x := by
    ext x
    simp [caratheodorySkewForm_def, p1]
  have hc1 : pfaffianComponent caratheodorySkewForm 1 = fun x ↦ 2 * p0 x := by
    ext x
    simp [caratheodorySkewForm_def, p0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isPfaffianFormOn_iff_components.mpr ⟨isOpen_univ, fun i ↦ ?_⟩
    fin_cases i
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent caratheodorySkewForm 0) univ
      rw [hc0]
      exact p1.contDiff.contDiffOn
    · change ContDiffOn ℝ (⊤ : ℕ∞) (pfaffianComponent caratheodorySkewForm 1) univ
      rw [hc1]
      exact (contDiff_const.mul p0.contDiff).contDiffOn
  · refine (isNotIdenticallyNullOn_iff caratheodorySkewForm Set.univ).mpr
      ⟨EuclideanSpace.single 0 1, mem_univ _, fun h0 ↦ ?_⟩
    have h1 := DFunLike.congr_fun h0 (fun _ ↦ EuclideanSpace.single 1 1)
    simp at h1
  · let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 * (x 1) ^ 2
    have hψ_const : ∀ {p q : EuclideanSpace ℝ (Fin 2)},
        IsPfaffReachable caratheodorySkewForm Set.univ p q → ψ q = ψ p := by
      intro p q hreach
      obtain ⟨γ, hγ, rfl, rfl⟩ := (isPfaffReachable_iff _ _ _ _).mp hreach
      obtain ⟨hγc1, _, hγω⟩ := (isPfaffSolutionCurve_iff _ _ _).mp hγ
      have hdψ : ∀ t : ℝ, HasDerivAt (ψ ∘ γ)
          ((γ t 1) * caratheodorySkewForm (γ t) (fun _ ↦ deriv γ t)) t := by
        intro t
        have hγd : HasDerivAt γ (deriv γ t) t := (hγc1.differentiable (by simp) t).hasDerivAt
        have h0 : HasDerivAt (fun s ↦ γ s 0) (deriv γ t 0) t :=
          p0.hasFDerivAt.comp_hasDerivAt t hγd
        have h1 : HasDerivAt (fun s ↦ γ s 1) (deriv γ t 1) t :=
          p1.hasFDerivAt.comp_hasDerivAt t hγd
        have h1sq : HasDerivAt (fun s ↦ (γ s 1) ^ 2) (2 * γ t 1 * deriv γ t 1) t := by
          have hfn : (fun s ↦ (γ s 1) ^ 2) = fun s ↦ γ s 1 * γ s 1 := funext fun s ↦ sq _
          rw [hfn]
          exact (h1.mul h1).congr_deriv (by ring)
        have hmul : HasDerivAt (ψ ∘ γ)
            (deriv γ t 0 * (γ t 1) ^ 2 + γ t 0 * (2 * γ t 1 * deriv γ t 1)) t :=
          h0.mul h1sq
        refine hmul.congr_deriv ?_
        rw [caratheodorySkewForm_apply]
        ring
      have hdiff : DifferentiableOn ℝ (ψ ∘ γ) (Icc (0 : ℝ) 1) :=
        fun t _ ↦ (hdψ t).differentiableAt.differentiableWithinAt
      have hfd : ∀ t ∈ Icc (0 : ℝ) 1, fderivWithin ℝ (ψ ∘ γ) (Icc (0 : ℝ) 1) t = 0 := by
        intro t ht
        have hdw : HasDerivWithinAt (ψ ∘ γ) 0 (Icc (0 : ℝ) 1) t := by
          have h0 := (hdψ t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
          rwa [hγω t ht, mul_zero] at h0
        rw [hdw.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        simp
      exact Convex.is_const_of_fderivWithin_eq_zero (f := ψ ∘ γ) (convex_Icc (0 : ℝ) 1) hdiff hfd
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    refine (hasAmbientCaratheodoryInaccessibilityOn_iff _ _).mpr fun p _ M _ hMo hpM ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hMo p hpM
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    by_cases hp1 : p 1 = 0
    · let q : EuclideanSpace ℝ (Fin 2) :=
        if p 0 = 0 then p + (δ / 4) • e₀ + (δ / 4) • e₁ else p + (δ / 4) • e₁
      have hq_ball : q ∈ Metric.ball p δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        by_cases hp0 : p 0 = 0
        · have hsub : q - p = (δ / 4) • e₀ + (δ / 4) • e₁ := by
            simp [q, hp0, add_assoc]
          have hn0 : ‖e₀‖ = 1 := by simp [e₀]
          have hn1 : ‖e₁‖ = 1 := by simp [e₁]
          rw [hsub]
          calc
            ‖(δ / 4) • e₀ + (δ / 4) • e₁‖ ≤ ‖(δ / 4) • e₀‖ + ‖(δ / 4) • e₁‖ :=
              norm_add_le _ _
            _ = δ / 4 + δ / 4 := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hn0, hn1]
              ring
            _ < δ := by linarith
        · have hsub : q - p = (δ / 4) • e₁ := by simp [q, hp0]
          have hn1 : ‖e₁‖ = 1 := by simp [e₁]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hn1, mul_one]
          linarith
      refine ⟨q, hball hq_ball, fun hreach ↦ ?_⟩
      have heq := hψ_const hreach
      by_cases hp0 : p 0 = 0
      · have hval : ψ q = (δ / 4) ^ 3 := by
          simp [ψ, q, hp0, hp1, e₀, e₁]
          ring
        have hpval : ψ p = 0 := by simp [ψ, hp0]
        rw [hval, hpval] at heq
        exact (pow_ne_zero 3 (by positivity : δ / 4 ≠ 0)) heq
      · have hval : ψ q = p 0 * (δ / 4) ^ 2 := by
          simp [ψ, q, hp0, hp1, e₁]
        have hpval : ψ p = 0 := by simp [ψ, hp1]
        rw [hval, hpval] at heq
        exact mul_ne_zero hp0 (pow_ne_zero 2 (by positivity : δ / 4 ≠ 0)) heq
    · let q : EuclideanSpace ℝ (Fin 2) := p + (δ / 2) • e₀
      have hq_ball : q ∈ Metric.ball p δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : q - p = (δ / 2) • e₀ := by simp [q]
        have hn0 : ‖e₀‖ = 1 := by simp [e₀]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hn0, mul_one]
        linarith
      refine ⟨q, hball hq_ball, fun hreach ↦ ?_⟩
      have heq := hψ_const hreach
      have hq0 : q 0 = p 0 + δ / 2 := by simp [q, e₀]
      have hq1 : q 1 = p 1 := by simp [q, e₀]
      have hdiff : (δ / 2) * (p 1) ^ 2 = 0 := by
        have hp' : ψ q = ψ p := heq
        dsimp [ψ] at hp'
        rw [hq0, hq1] at hp'
        linarith
      exact mul_ne_zero (by positivity) (pow_ne_zero 2 hp1) hdiff
  · intro hloc
    obtain ⟨_, hcov⟩ := (isLocallyIntegrableOn_iff caratheodorySkewForm Set.univ).mp hloc
    obtain ⟨M, -, hMopen, h0M, hintM⟩ := hcov 0 (mem_univ 0)
    obtain ⟨_, μ, φ, hif⟩ := (isIntegrableOn_iff caratheodorySkewForm M).mp hintM
    obtain ⟨hμ, hφ, hμ0, -⟩ := (isIntegratingFactorOn_iff caratheodorySkewForm μ φ M).mp hif
    have hMnhds : M ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := hMopen.mem_nhds h0M
    have hμAt : ContDiffAt ℝ (⊤ : ℕ∞) μ 0 := hμ.contDiffAt hMnhds
    have hφAt : ContDiffAt ℝ (⊤ : ℕ∞) φ 0 := hφ.contDiffAt hMnhds
    have hμ0_ne : μ 0 ≠ 0 := hμ0 0 h0M
    have heq0 : ∀ x ∈ M, x 1 = μ x * partialDeriv φ 0 x := fun x hx ↦ by
      have hc := hif.pfaffianComponent_eq 0 hx
      simpa [hc0, p1] using hc
    have heq1 : ∀ x ∈ M, 2 * x 0 = μ x * partialDeriv φ 1 x := fun x hx ↦ by
      have hc := hif.pfaffianComponent_eq 1 hx
      simpa [hc1, p0] using hc
    have hdφ0_zero : partialDeriv φ 0 0 = 0 := by
      have h0 := heq0 0 h0M
      simp only [PiLp.zero_apply, zero_eq_mul] at h0
      exact h0.resolve_left hμ0_ne
    have hdφ1_zero : partialDeriv φ 1 0 = 0 := by
      have h1 := heq1 0 h0M
      simp only [PiLp.zero_apply, mul_zero, zero_eq_mul] at h1
      exact h1.resolve_left hμ0_ne
    have hfderivφ : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
      (hφAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    let ev (i : Fin 2) : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
    have hdφ : ∀ i : Fin 2, DifferentiableAt ℝ (partialDeriv φ i) 0 := fun i ↦ by
      rw [partialDeriv_def]
      exact (ev i).differentiableAt.comp 0 hfderivφ
    have hμd : DifferentiableAt ℝ μ 0 := hμAt.differentiableAt (by simp)
    have hgerms0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ p1 x) =ᶠ[𝓝 0]
        fun x ↦ μ x * partialDeriv φ 0 x :=
      eventually_of_mem hMnhds fun x hx ↦ heq0 x hx
    have hgerms1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * p0 x) =ᶠ[𝓝 0]
        fun x ↦ μ x * partialDeriv φ 1 x :=
      eventually_of_mem hMnhds fun x hx ↦ heq1 x hx
    have hpart0 : partialDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ μ x * partialDeriv φ 0 x) 1 0 =
        μ 0 * fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
      rw [partialDeriv_apply, fderiv_fun_mul hμd (hdφ 0)]
      have hev1 : partialDeriv (partialDeriv φ 0) 1 0 =
          fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
        rw [partialDeriv_apply, partialDeriv_def]
        have hf0 := ((ev 0).hasFDerivAt.comp 0 hfderivφ.hasFDerivAt).fderiv
        rw [show (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single 0 1)) = ev 0 ∘ fderiv ℝ φ from rfl,
          hf0]
        rfl
      simp only [add_apply, smul_apply, smul_eq_mul,
        hdφ0_zero, ← partialDeriv_apply (partialDeriv φ 0) 1 0, hev1]
      ring
    have hpart1 : partialDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ μ x * partialDeriv φ 1 x) 0 0 =
        μ 0 * fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
      rw [partialDeriv_apply, fderiv_fun_mul hμd (hdφ 1)]
      have hev0 : partialDeriv (partialDeriv φ 1) 0 0 =
          fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
        rw [partialDeriv_apply, partialDeriv_def]
        have hf1 := ((ev 1).hasFDerivAt.comp 0 hfderivφ.hasFDerivAt).fderiv
        rw [show (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single 1 1)) = ev 1 ∘ fderiv ℝ φ from rfl,
          hf1]
        rfl
      simp only [add_apply, smul_apply, smul_eq_mul,
        hdφ1_zero, ← partialDeriv_apply (partialDeriv φ 1) 0 0, hev0]
      ring
    have hlhs0 : partialDeriv p1 1 0 = 1 := by
      rw [partialDeriv_apply, p1.fderiv]
      simp [p1]
    have hlhs1 : partialDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * p0 x) 0 0 = 2 := by
      have hp2 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * p0 x) = ⇑((2 : ℝ) • p0) := rfl
      rw [hp2, partialDeriv_apply, ((2 : ℝ) • p0).fderiv]
      simp [p0]
    have hcongr0 : partialDeriv p1 1 0 =
        partialDeriv (fun x ↦ μ x * partialDeriv φ 0 x) 1 0 := by
      simp only [partialDeriv_apply, hgerms0.fderiv_eq]
    have hcongr1 : partialDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * p0 x) 0 0 =
        partialDeriv (fun x ↦ μ x * partialDeriv φ 1 x) 0 0 := by
      simp only [partialDeriv_apply, hgerms1.fderiv_eq]
    have eqA : 1 =
        μ 0 * fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) :=
      (hlhs0.symm.trans hcongr0).trans hpart0
    have eqB : 2 =
        μ 0 * fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
      (hlhs1.symm.trans hcongr1).trans hpart1
    have hsymm :
        fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
          fderiv ℝ (fderiv ℝ φ) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
      (hφAt.isSymmSndFDerivAt (by simp)).eq
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    rw [hsymm] at eqA
    linarith

end Papers.arxiv_2110_08337
