module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Dynamics.Torus.KroneckerClosure
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2108_01642.IntDensity
public import Papers.arxiv_2108_01642.TorusBoxes
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Uniform Distribution and Denseness on the Unit Torus

Uniform distribution (Portmanteau criterion for Jordan-measurable sets and Weyl's criterion),
density of return times of dense orbits to finite disjoint unions of boxes, and Baire-category
existence of elements $\alpha \in \mathbb{T}^d$ whose multiples along any given infinite set
$E \subseteq \mathbb{Z}$ are dense in $\mathbb{T}^d$, formalized under standard Lean axioms.

## Main declarations

- **Uniform distribution**: `Papers.arxiv_2108_01642.IsUniformlyDistributedTorus`,
  `Papers.arxiv_2108_01642.hasIntDensity_of_isUniformlyDistributedTorus_of_volume_frontier_zero`,
  `Papers.arxiv_2108_01642.hasIntDensity_of_isUniformlyDistributedTorus_boxes`,
  `Papers.arxiv_2108_01642.isUniformlyDistributedTorus_iff_weyl`,
  `Papers.arxiv_2108_01642.hasIntDensity_zsmul_of_dense_orbit`.
- **Denseness via Baire category**:
  `Papers.arxiv_2108_01642.eventually_exists_openTorusBox_subset_preimage_nsmul_inter`,
  `Papers.arxiv_2108_01642.exists_openTorusBox_subset_preimage_zsmul_inter_of_natAbs_ge`,
  `Papers.arxiv_2108_01642.isOpen_and_dense_setOf_exists_mem_zsmul_mem`,
  `Papers.arxiv_2108_01642.exists_dense_zsmul_image`.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- `\label{sec:UD}` (Section 7): module overview.
- `\label{lem:UDDensity}`: `hasIntDensity_of_isUniformlyDistributedTorus_boxes`.
- `\label{eqn:Weyl}`: `isUniformlyDistributedTorus_iff_weyl`.
- `\label{lem:BoxDensity}`: `hasIntDensity_zsmul_of_dense_orbit`.
- `\label{lem:Mixing}`: `eventually_exists_openTorusBox_subset_preimage_nsmul_inter`,
  `exists_openTorusBox_subset_preimage_zsmul_inter_of_natAbs_ge`.
- `\label{lem:HitInterval}`: `isOpen_and_dense_setOf_exists_mem_zsmul_mem`.
- `\label{lem:InfiniteDense}`: `exists_dense_zsmul_image`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2108_01642

/-! ### Uniform distribution and Weyl's criterion on `UnitAddTorus (Fin d)` -/

section UniformDistribution

/-- A sequence $x : \mathbb{N} \to \mathbb{T}^d$ is uniformly distributed if the Cesàro averages
$\frac{1}{N}\sum_{n=1}^N f(x_n)$ converge to $\int_{\mathbb{T}^d} f \, d\mu$ for every
continuous function $f : \mathbb{T}^d \to \mathbb{C}$. -/
def IsUniformlyDistributedTorus {d : ℕ} (x : ℕ → UnitAddTorus (Fin d)) : Prop :=
  ∀ f : C(UnitAddTorus (Fin d), ℂ),
    Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (x n))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin d), f y))

/-- Unfolding equation for `IsUniformlyDistributedTorus`. -/
lemma isUniformlyDistributedTorus_def {d : ℕ} (x : ℕ → UnitAddTorus (Fin d)) :
    IsUniformlyDistributedTorus x =
      ∀ f : C(UnitAddTorus (Fin d), ℂ),
        Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (x n))
          Filter.atTop (nhds (∫ y : UnitAddTorus (Fin d), f y)) := by
  rfl

/-- Characterization of `IsUniformlyDistributedTorus`. -/
@[simp, grind =]
lemma isUniformlyDistributedTorus_iff {d : ℕ} {x : ℕ → UnitAddTorus (Fin d)} :
    IsUniformlyDistributedTorus x ↔
      ∀ f : C(UnitAddTorus (Fin d), ℂ),
        Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (x n))
          Filter.atTop (nhds (∫ y : UnitAddTorus (Fin d), f y)) := by
  exact Iff.rfl

private lemma tendsto_cesaro_real_of_isUniformlyDistributedTorus {d : ℕ}
    {x : ℕ → UnitAddTorus (Fin d)} (hx : IsUniformlyDistributedTorus x)
    (f : C(UnitAddTorus (Fin d), ℝ)) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (x n))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin d), f y)) := by
  let fc : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hlim := (Complex.continuous_re.continuousAt.tendsto.comp (hx fc))
  have hint : (∫ y : UnitAddTorus (Fin d), fc y).re = ∫ y : UnitAddTorus (Fin d), f y := by
    have hEq : ∫ y : UnitAddTorus (Fin d), fc y = ((∫ y : UnitAddTorus (Fin d), f y : ℝ) : ℂ) := by
      simpa [fc] using (integral_ofReal (𝕜 := ℂ) (f := fun y : UnitAddTorus (Fin d) ↦ f y))
    rw [hEq, Complex.ofReal_re]
  rw [hint] at hlim
  refine hlim.congr fun N ↦ ?_
  have hcast : ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fc (x n)) =
      (((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (x n) : ℝ) : ℂ) := by
    simp [fc]
  change ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fc (x n)).re = _
  rw [hcast, Complex.ofReal_re]

private lemma integrable_continuousMap_torus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : C(UnitAddTorus (Fin d), E)) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **Portmanteau theorem for Jordan-measurable sets**: if a sequence $x : \mathbb{N} \to
\mathbb{T}^d$ is uniformly distributed and $A \subseteq \mathbb{T}^d$ has Haar-null frontier, then
the return-time set $\{n \in \mathbb{N} : x_n \in A\}$ (viewed in $\mathbb{Z}$) has asymptotic
density equal to the Haar measure $\mu(A)$. -/
theorem hasIntDensity_of_isUniformlyDistributedTorus_of_volume_frontier_zero {d : ℕ}
    {x : ℕ → UnitAddTorus (Fin d)} (hx : IsUniformlyDistributedTorus x)
    {A : Set (UnitAddTorus (Fin d))} (hA : volume (frontier A) = 0) :
    HasIntDensity {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ A} (volume.real A) := by
  classical
  have hcl_eq : volume (closure A) = volume A := by
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc volume (closure A) ≤ volume (interior A ∪ frontier A) :=
          measure_mono fun y hy ↦ by
            by_cases hi : y ∈ interior A
            · exact Or.inl hi
            · exact Or.inr ⟨hy, hi⟩
      _ ≤ volume (interior A) + volume (frontier A) := measure_union_le _ _
      _ = volume (interior A) := by rw [hA, add_zero]
      _ ≤ volume A := measure_mono interior_subset
  have hint_eq : volume (interior A) = volume A := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc volume A ≤ volume (closure A) := measure_mono subset_closure
      _ ≤ volume (interior A ∪ frontier A) :=
          measure_mono fun y hy ↦ by
            by_cases hi : y ∈ interior A
            · exact Or.inl hi
            · exact Or.inr ⟨hy, hi⟩
      _ ≤ volume (interior A) + volume (frontier A) := measure_union_le _ _
      _ = volume (interior A) := by rw [hA, add_zero]
  let S : Set ℤ := {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ A}
  have hS_nat : {m : ℕ | (m : ℤ) ∈ S} = {m : ℕ | x m ∈ A} := by
    ext m
    simp [S]
  have hratio : ∀ N : ℕ, (intPrefixCard S N : ℝ) / (N : ℝ) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, A.indicator (1 : UnitAddTorus (Fin d) → ℝ) (x n) := by
    intro N
    rw [intPrefixCard_def, hS_nat, Dynamics.prefixCardIcc_eq_card_filter, div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : x n ∈ A <;> simp [hn]
  rw [hasIntDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  -- Outer approximation of `closure A` by an open set `U` and a continuous majorant `h`.
  have hcl_lt : volume (closure A) < volume (closure A) + ENNReal.ofReal (ε / 2) :=
    ENNReal.lt_add_right (measure_ne_top volume _) (ENNReal.ofReal_pos.mpr hε2).ne'
  obtain ⟨U, hclU, hU_open, hU_lt⟩ := (closure A).exists_isOpen_lt_of_lt _ hcl_lt
  obtain ⟨h, hh0, hh1, hhIcc⟩ := exists_continuous_zero_one_of_isClosed
    hU_open.isClosed_compl isClosed_closure (Set.disjoint_compl_left_iff_subset.mpr hclU)
  have hh_ge : ∀ y, A.indicator (1 : UnitAddTorus (Fin d) → ℝ) y ≤ h y := fun y ↦ by
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Pi.one_apply, hh1 (subset_closure hy), Pi.one_apply]
    · rw [Set.indicator_of_notMem hy]
      exact (hhIcc y).1
  have hh_le : ∀ y, h y ≤ U.indicator (1 : UnitAddTorus (Fin d) → ℝ) y := fun y ↦ by
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      exact (hhIcc y).2
    · rw [Set.indicator_of_notMem hy, hh0 hy, Pi.zero_apply]
  have hh_int : ∫ y : UnitAddTorus (Fin d), h y ≤ volume.real A + ε / 2 := by
    have hle1 : ∫ y : UnitAddTorus (Fin d), h y ≤
        ∫ y : UnitAddTorus (Fin d), U.indicator (1 : UnitAddTorus (Fin d) → ℝ) y :=
      integral_mono (integrable_continuousMap_torus h)
        ((integrable_const (1 : ℝ)).indicator hU_open.measurableSet) hh_le
    have hU_int : ∫ y : UnitAddTorus (Fin d), U.indicator (1 : UnitAddTorus (Fin d) → ℝ) y =
        volume.real U := by
      rw [integral_indicator_one hU_open.measurableSet]
    have hU_real : volume.real U ≤ volume.real A + ε / 2 := by
      rw [Measure.real_def, Measure.real_def, ← hcl_eq]
      have htoReal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top volume _, ENNReal.ofReal_ne_top⟩) hU_lt.le
      rwa [ENNReal.toReal_add (measure_ne_top volume _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε2.le] at htoReal
    exact (hle1.trans_eq hU_int).trans hU_real
  -- Inner approximation of `interior A` by a closed set `K` and a continuous minorant `g`.
  have hcomp_lt : volume (interior A)ᶜ < volume (interior A)ᶜ + ENNReal.ofReal (ε / 2) :=
    ENNReal.lt_add_right (measure_ne_top volume _) (ENNReal.ofReal_pos.mpr hε2).ne'
  obtain ⟨V, hcompV, hV_open, hV_lt⟩ := (interior A)ᶜ.exists_isOpen_lt_of_lt _ hcomp_lt
  let K : Set (UnitAddTorus (Fin d)) := Vᶜ
  have hK_closed : IsClosed K := hV_open.isClosed_compl
  have hK_sub : K ⊆ interior A := Set.compl_subset_comm.mp hcompV
  obtain ⟨g, hg0, hg1, hgIcc⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hK_closed (Set.disjoint_compl_left_iff_subset.mpr hK_sub)
  have hg_le : ∀ y, g y ≤ A.indicator (1 : UnitAddTorus (Fin d) → ℝ) y := fun y ↦ by
    by_cases hy : y ∈ interior A
    · rw [Set.indicator_of_mem (interior_subset hy), Pi.one_apply]
      exact (hgIcc y).2
    · rw [hg0 hy, Pi.zero_apply]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hg_ge : ∀ y, K.indicator (1 : UnitAddTorus (Fin d) → ℝ) y ≤ g y := fun y ↦ by
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, Pi.one_apply, hg1 hy, Pi.one_apply]
    · rw [Set.indicator_of_notMem hy]
      exact (hgIcc y).1
  have hg_int : volume.real A - ε / 2 ≤ ∫ y : UnitAddTorus (Fin d), g y := by
    have hge1 : ∫ y : UnitAddTorus (Fin d), K.indicator (1 : UnitAddTorus (Fin d) → ℝ) y ≤
        ∫ y : UnitAddTorus (Fin d), g y :=
      integral_mono ((integrable_const (1 : ℝ)).indicator hK_closed.measurableSet)
        (integrable_continuousMap_torus g) hg_ge
    have hK_int : ∫ y : UnitAddTorus (Fin d), K.indicator (1 : UnitAddTorus (Fin d) → ℝ) y =
        volume.real K := by
      rw [integral_indicator_one hK_closed.measurableSet]
    have hK_real : volume.real A - ε / 2 ≤ volume.real K := by
      have hV_add : volume.real K + volume.real V = 1 := by
        have h1 : volume K + volume V = 1 := by
          rw [← measure_union disjoint_compl_left hV_open.measurableSet,
            Set.compl_union_self, measure_univ]
        have := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (measure_ne_top volume _) (measure_ne_top volume _),
          ENNReal.toReal_one] at this
      have hint_add : volume.real (interior A) + volume.real (interior A)ᶜ = 1 := by
        have h1 : volume (interior A) + volume (interior A)ᶜ = 1 := by
          rw [← measure_union disjoint_compl_right isOpen_interior.measurableSet.compl,
            Set.union_compl_self, measure_univ]
        have := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (measure_ne_top volume _) (measure_ne_top volume _),
          ENNReal.toReal_one] at this
      have hV_real : volume.real V ≤ volume.real (interior A)ᶜ + ε / 2 := by
        rw [Measure.real_def, Measure.real_def]
        have htoReal := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top volume _, ENNReal.ofReal_ne_top⟩) hV_lt.le
        rwa [ENNReal.toReal_add (measure_ne_top volume _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hε2.le] at htoReal
      have hint_real : volume.real (interior A) = volume.real A := by
        rw [Measure.real_def, Measure.real_def, hint_eq]
      linarith
    exact hK_real.trans (hK_int.symm.trans_le hge1)
  -- Apply uniform distribution to `g` and `h`.
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_cesaro_real_of_isUniformlyDistributedTorus hx g) (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_cesaro_real_of_isUniformlyDistributedTorus hx h) (ε / 2) hε2
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hgN := (abs_lt.mp (by simpa [Real.dist_eq] using hN₁ N (le_of_max_le_left hN))).1
  have hhN := (abs_lt.mp (by simpa [Real.dist_eq] using hN₂ N (le_of_max_le_right hN))).2
  have hlow : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (x n) ≤ (intPrefixCard S N : ℝ) / (N : ℝ) := by
    rw [hratio N]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦ hg_le (x n)) (by positivity)
  have hup : (intPrefixCard S N : ℝ) / (N : ℝ) ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, h (x n) := by
    rw [hratio N]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦ hh_ge (x n)) (by positivity)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- If $x : \mathbb{N} \to \mathbb{T}^d$ is uniformly distributed and $A \subseteq \mathbb{T}^d$
is a finite disjoint union of boxes, then the return-time set has asymptotic density $\mu(A)$. -/
theorem hasIntDensity_of_isUniformlyDistributedTorus_boxes {d : ℕ}
    {x : ℕ → UnitAddTorus (Fin d)} (hx : IsUniformlyDistributedTorus x)
    {A : Set (UnitAddTorus (Fin d))} (hA : IsFiniteDisjointUnionOfBoxes A) :
    HasIntDensity {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ A} (volume.real A) :=
  hasIntDensity_of_isUniformlyDistributedTorus_of_volume_frontier_zero hx
    (volume_frontier_eq_zero_of_isFiniteDisjointUnionOfBoxes hA)

private lemma tendsto_cesaro_Icc_span_mFourier {d : ℕ} {x : ℕ → UnitAddTorus (Fin d)}
    (hweyl : ∀ k : Fin d → ℤ, k ≠ 0 →
      Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier k (x n))
        Filter.atTop (nhds 0))
    {P : C(UnitAddTorus (Fin d), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P (x n))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin d), P y)) := by
  induction hP using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨k, rfl⟩
    rw [TauCeti.UnitAddTorus.integral_mFourier]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')).symm
    · simpa [hk] using hweyl k hk
  | zero => simp
  | add f g _ _ ihf ihg =>
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add,
      integral_add (integrable_continuousMap_torus f) (integrable_continuousMap_torus g)]
    exact ihf.add ihg
  | smul c f _ ihf =>
    have h_int : (∫ y : UnitAddTorus (Fin d), (c • f) y) = c * ∫ y, f y := by
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using
        integral_const_mul c (fun y : UnitAddTorus (Fin d) ↦ f y)
    rw [h_int]
    refine (ihf.const_mul c).congr fun N ↦ ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

/-- **Weyl's criterion** for uniform distribution on $\mathbb{T}^d$: a sequence
$x : \mathbb{N} \to \mathbb{T}^d$ is uniformly distributed if and only if the Cesàro averages
of every nontrivial Fourier character `UnitAddTorus.mFourier k` ($k \ne 0$) vanish in the limit. -/
theorem isUniformlyDistributedTorus_iff_weyl {d : ℕ} (x : ℕ → UnitAddTorus (Fin d)) :
    IsUniformlyDistributedTorus x ↔
      ∀ k : Fin d → ℤ, k ≠ 0 →
        Filter.Tendsto
          (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier k (x n))
          Filter.atTop (nhds 0) := by
  constructor
  · intro hx k hk
    have hlim := hx (UnitAddTorus.mFourier k)
    rwa [TauCeti.UnitAddTorus.integral_mFourier, ite_eq_right (fun h ↦ False.elim (hk h))] at hlim
  · intro hweyl f
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcl : f ∈
        (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]
      trivial
    obtain ⟨P, hP_mem, hfP⟩ := Metric.mem_closure_iff.mp hcl (ε / 3) (by positivity)
    rw [dist_eq_norm] at hfP
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_cesaro_Icc_span_mFourier hweyl hP_mem) (ε / 3) (by positivity)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_of_max_le_right hN))
    have hP_N : ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (x n)) -
        ∫ y : UnitAddTorus (Fin d), P y‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₀ N (le_of_max_le_left hN)
    have h1 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f - P) (x n)‖ ≤ ‖f - P‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ n ∈ Finset.Icc 1 N, (f - P) (x n)‖ ≤ (N : ℝ) * ‖f - P‖ :=
        (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun n _ ↦ (f - P).norm_coe_le_norm _).trans_eq
            (by simp [Nat.card_Icc]))
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (inv_mul_cancel_left₀ hN_pos.ne' _)
    have h2 : ‖∫ y : UnitAddTorus (Fin d), (f - P) y‖ ≤ ‖f - P‖ := by
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin d))))
          (C := ‖f - P‖) (Eventually.of_forall fun y ↦ (f - P).norm_coe_le_norm y)
    have he1 : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f - P) (x n) =
        (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (x n)) -
        (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (x n)) := by
      simp only [ContinuousMap.sub_apply, Finset.sum_sub_distrib, mul_sub]
    have he2 : ∫ y : UnitAddTorus (Fin d), (f - P) y = (∫ y, f y) - ∫ y, P y :=
      integral_sub (integrable_continuousMap_torus f) (integrable_continuousMap_torus P)
    rw [dist_eq_norm]
    calc ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (x n)) - ∫ y, f y‖
        = ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f - P) (x n)) +
            ((N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (x n)) - ∫ y, P y) -
            ∫ y, (f - P) y‖ := by rw [he1, he2]; ring_nf
      _ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (f - P) (x n)‖ +
            ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (x n)) - ∫ y, P y‖ +
            ‖∫ y, (f - P) y‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
      _ < ε := by linarith

private lemma mFourier_zero_apply {d : ℕ} (k : Fin d → ℤ) :
    UnitAddTorus.mFourier k 0 = 1 := by
  simp [UnitAddTorus.mFourier]

private lemma mFourier_eq_one_zsmul {d : ℕ} {k : Fin d → ℤ} {α : UnitAddTorus (Fin d)}
    (h1 : UnitAddTorus.mFourier k α = 1) (n : ℤ) : UnitAddTorus.mFourier k (n • α) = 1 := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, UnitAddTorus.mFourier_nsmul, h1, one_pow]
  | negSucc m =>
    have hneg : UnitAddTorus.mFourier k (-α) = 1 := by
      have hmul := UnitAddTorus.mFourier_apply_add k (-α) α
      rw [neg_add_cancel, mFourier_zero_apply, h1, mul_one] at hmul
      exact hmul.symm
    rw [negSucc_zsmul, ← smul_neg, UnitAddTorus.mFourier_nsmul, hneg, one_pow]

private lemma isUniformlyDistributedTorus_nsmul_of_dense_zsmul {d : ℕ}
    {α : UnitAddTorus (Fin d)} (hα : Dense (Set.range fun n : ℤ ↦ n • α)) :
    IsUniformlyDistributedTorus (fun n : ℕ ↦ n • α) := by
  rw [isUniformlyDistributedTorus_iff_weyl]
  intro k hk
  let z : ℂ := UnitAddTorus.mFourier k α
  have hz1 : z ≠ 1 := by
    intro heq
    have hconst : ∀ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier k y = 1 := by
      have hdr : DenseRange (fun n : ℤ ↦ n • α) := hα
      have hfun : (UnitAddTorus.mFourier k : UnitAddTorus (Fin d) → ℂ) = fun _ ↦ (1 : ℂ) :=
        hdr.equalizer (UnitAddTorus.mFourier k).continuous continuous_const
          (funext fun n ↦ mFourier_eq_one_zsmul heq n)
      exact congr_fun hfun
    have hint1 : ∫ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier k y = 1 := by
      simp [hconst]
    have hint0 : ∫ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier k y = 0 := by
      rw [TauCeti.UnitAddTorus.integral_mFourier, ite_eq_right (fun h ↦ False.elim (hk h))]
    exact one_ne_zero (hint1.symm.trans hint0)
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hbound : ∀ N : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier k (n • α)‖ ≤ 2 / ‖z - 1‖ := by
    intro N
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier k (n • α) =
        z * ∑ m ∈ Finset.range N, z ^ m := by
      have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, hN⟩
          exact ⟨n - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩
          omega
      rw [hIcc, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, UnitAddTorus.mFourier_nsmul, pow_succ', z]
    rw [hsum_eq, le_div_iff₀ hpos, mul_comm, ← norm_mul]
    have hgeom : (z - 1) * (z * ∑ m ∈ Finset.range N, z ^ m) = z * (z ^ N - 1) := by
      have hg : (z - 1) * ∑ m ∈ Finset.range N, z ^ m = z ^ N - 1 := by
        simpa [mul_comm] using geom_sum_mul z N
      calc (z - 1) * (z * ∑ m ∈ Finset.range N, z ^ m)
          = z * ((z - 1) * ∑ m ∈ Finset.range N, z ^ m) := by ring
        _ = z * (z ^ N - 1) := by rw [hg]
    rw [hgeom, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, UnitAddTorus.norm_mFourier_apply, one_pow, norm_one]; norm_num
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / ‖z - 1‖)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖z - 1‖)
  refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_) hlim
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hbound N) (by positivity)

/-- If $\alpha \in \mathbb{T}^d$ generates a dense $\mathbb{Z}$-orbit and
$A \subseteq \mathbb{T}^d$ is a finite disjoint union of boxes, then the return-time set
$\{n \in \mathbb{Z} : n\alpha \in A\}$ has asymptotic density equal to $\mu(A)$. -/
theorem hasIntDensity_zsmul_of_dense_orbit {d : ℕ} {α : UnitAddTorus (Fin d)}
    (hα : Dense (Set.range fun n : ℤ ↦ n • α))
    {A : Set (UnitAddTorus (Fin d))} (hA : IsFiniteDisjointUnionOfBoxes A) :
    HasIntDensity {n : ℤ | n • α ∈ A} (volume.real A) := by
  have hud := hasIntDensity_of_isUniformlyDistributedTorus_boxes
    (isUniformlyDistributedTorus_nsmul_of_dense_zsmul hα) hA
  rw [hasIntDensity_iff] at hud ⊢
  refine hud.congr fun N ↦ ?_
  have hset : {m : ℕ | (m : ℤ) ∈ {n : ℤ | ∃ k : ℕ, (k : ℤ) = n ∧ k • α ∈ A}} =
      {m : ℕ | (m : ℤ) ∈ {n : ℤ | n • α ∈ A}} := by
    ext m
    simp
  rw [intPrefixCard_def, intPrefixCard_def, hset]

end UniformDistribution

/-! ### Denseness via Baire category -/

section BaireDenseness

private lemma exists_openTorusBox_subset_preimage_nsmul_inter_of_ge {d : ℕ}
    {I J : Set (UnitAddTorus (Fin d))} (hI : IsOpenTorusBox I) (hJ : IsOpenTorusBox J) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ K : Set (UnitAddTorus (Fin d)), IsOpenTorusBox K ∧ K ⊆ (fun x ↦ n • x) ⁻¹' I ∩ J := by
  rcases isOpenTorusBox_iff.mp hI with ⟨a, b, hab, rfl⟩
  rcases isOpenTorusBox_iff.mp hJ with ⟨c, e, hce, rfl⟩
  have harch : ∀ j : Fin d, ∃ M : ℕ, 1 + (b j - a j) ≤ (M : ℝ) * (e j - c j) := fun j ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 + (b j - a j)) / (e j - c j))
    refine ⟨M, ?_⟩
    have hpos : 0 < e j - c j := sub_pos.mpr (hce j)
    exact ((div_lt_iff₀ hpos).mp hM).le
  choose M hM using harch
  refine ⟨max (Finset.univ.sup M) 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_of_max_le_right hn))
  let k : Fin d → ℤ := fun j ↦ ⌈(n : ℝ) * c j - a j⌉
  let u : Fin d → ℝ := fun j ↦ (a j + (k j : ℝ)) / (n : ℝ)
  let v : Fin d → ℝ := fun j ↦ (b j + (k j : ℝ)) / (n : ℝ)
  have huv : ∀ j, u j < v j := fun j ↦
    div_lt_div_of_pos_right (add_lt_add_left (hab j) _) hn_pos
  refine ⟨openTorusBox u v, isOpenTorusBox_iff.mpr ⟨u, v, huv, rfl⟩, fun y hy ↦ ?_⟩
  rw [mem_openTorusBox] at hy
  refine ⟨?_, ?_⟩
  · rw [Set.mem_preimage, mem_openTorusBox]
    intro j
    obtain ⟨r, ⟨hru, hrv⟩, hrj⟩ := mem_openCircleInterval.mp (hy j)
    have hru' : a j + (k j : ℝ) < (n : ℝ) * r := by
      have := (div_lt_iff₀ hn_pos).mp hru
      linarith
    have hrv' : (n : ℝ) * r < b j + (k j : ℝ) := by
      have := (lt_div_iff₀ hn_pos).mp hrv
      linarith
    rw [mem_openCircleInterval]
    refine ⟨(n : ℝ) * r - (k j : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    change (((n : ℝ) * r - (k j : ℝ) : ℝ) : UnitAddCircle) = n • y j
    have hk0 : ((k j : ℝ) : UnitAddCircle) = 0 := by simp
    rw [← hrj, AddCircle.coe_sub, hk0, sub_zero, ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
  · rw [mem_openTorusBox]
    intro j
    obtain ⟨r, ⟨hru, hrv⟩, hrj⟩ := mem_openCircleInterval.mp (hy j)
    have hMn : (M j : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((Finset.le_sup (Finset.mem_univ j)).trans (le_of_max_le_left hn))
    have hlen : 1 + (b j - a j) ≤ (n : ℝ) * (e j - c j) :=
      (hM j).trans (mul_le_mul_of_nonneg_right hMn (sub_nonneg.mpr (hce j).le))
    have hkc : (n : ℝ) * c j - a j ≤ (k j : ℝ) := Int.le_ceil _
    have hke : (k j : ℝ) < (n : ℝ) * c j - a j + 1 := Int.ceil_lt_add_one _
    have hcu : c j ≤ u j := (le_div_iff₀ hn_pos).mpr (by linarith)
    have hve : v j ≤ e j := (div_le_iff₀ hn_pos).mpr (by linarith)
    rw [mem_openCircleInterval]
    exact ⟨r, ⟨lt_of_le_of_lt hcu hru, lt_of_lt_of_le hrv hve⟩, hrj⟩

/-- For any two open torus boxes $I, J \subseteq \mathbb{T}^d$, for all sufficiently large
$n \in \mathbb{N}$ the set $n^{-1} I \cap J$ contains an open torus box. -/
theorem eventually_exists_openTorusBox_subset_preimage_nsmul_inter {d : ℕ}
    {I J : Set (UnitAddTorus (Fin d))} (hI : IsOpenTorusBox I) (hJ : IsOpenTorusBox J) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ K : Set (UnitAddTorus (Fin d)), IsOpenTorusBox K ∧ K ⊆ (fun x ↦ n • x) ⁻¹' I ∩ J := by
  obtain ⟨N, hN⟩ := exists_openTorusBox_subset_preimage_nsmul_inter_of_ge hI hJ
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

private lemma isOpenTorusBox_neg {d : ℕ} {I : Set (UnitAddTorus (Fin d))}
    (hI : IsOpenTorusBox I) : IsOpenTorusBox ((-·) ⁻¹' I) := by
  rw [isOpenTorusBox_iff] at hI ⊢
  rcases hI with ⟨a, b, hab, rfl⟩
  refine ⟨-b, -a, fun j ↦ neg_lt_neg (hab j), ?_⟩
  ext x
  simp only [Set.mem_preimage, mem_openTorusBox, Pi.neg_apply, mem_openCircleInterval]
  refine forall_congr' fun j ↦ ⟨?_, ?_⟩
  · rintro ⟨r, ⟨har, hrb⟩, hr⟩
    refine ⟨-r, ⟨neg_lt_neg hrb, neg_lt_neg har⟩, ?_⟩
    rw [AddCircle.coe_neg, hr, neg_neg]
  · rintro ⟨r, ⟨hbr, hra⟩, hr⟩
    refine ⟨-r, ⟨lt_neg.mp hra, neg_lt.mp hbr⟩, ?_⟩
    rw [AddCircle.coe_neg, hr]

/-- Integer-multiplier version of box mixing: for any two open torus boxes $I, J \subseteq
\mathbb{T}^d$, there exists $N \in \mathbb{N}$ such that for every $n \in \mathbb{Z}$ with
$|n| \ge N$, the set $n^{-1} I \cap J$ contains an open torus box. -/
theorem exists_openTorusBox_subset_preimage_zsmul_inter_of_natAbs_ge {d : ℕ}
    {I J : Set (UnitAddTorus (Fin d))} (hI : IsOpenTorusBox I) (hJ : IsOpenTorusBox J) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs →
      ∃ K : Set (UnitAddTorus (Fin d)), IsOpenTorusBox K ∧ K ⊆ (fun x ↦ n • x) ⁻¹' I ∩ J := by
  obtain ⟨N₁, hN₁⟩ := exists_openTorusBox_subset_preimage_nsmul_inter_of_ge hI hJ
  obtain ⟨N₂, hN₂⟩ :=
    exists_openTorusBox_subset_preimage_nsmul_inter_of_ge (isOpenTorusBox_neg hI) hJ
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rcases le_or_gt 0 n with hnn | hnn
  · obtain ⟨K, hK, hKsub⟩ := hN₁ n.natAbs ((le_max_left _ _).trans hn)
    refine ⟨K, hK, fun x hx ↦ ?_⟩
    have ⟨hxI, hxJ⟩ := hKsub hx
    refine ⟨?_, hxJ⟩
    have hn_eq : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hnn
    rw [Set.mem_preimage, ← hn_eq, natCast_zsmul]
    exact hxI
  · obtain ⟨K, hK, hKsub⟩ := hN₂ n.natAbs ((le_max_right _ _).trans hn)
    refine ⟨K, hK, fun x hx ↦ ?_⟩
    have ⟨hxI, hxJ⟩ := hKsub hx
    refine ⟨?_, hxJ⟩
    have hn_eq : -((n.natAbs : ℤ)) = n := by omega
    rw [Set.mem_preimage, ← hn_eq, neg_zsmul, natCast_zsmul]
    exact hxI

private lemma exists_rat_openTorusBox_subset_of_isOpen_nonempty {d : ℕ}
    {U : Set (UnitAddTorus (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p q : Fin d → ℚ, (∀ j, p j < q j) ∧
      openTorusBox (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ)) ⊆ U := by
  rcases hne with ⟨x₀, hx₀⟩
  obtain ⟨r₀, hr₀⟩ := UnitAddTorus.surjective_torusMk x₀
  have hpre_open : IsOpen (UnitAddTorus.torusMk ⁻¹' U) :=
    hU.preimage UnitAddTorus.continuous_torusMk
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open r₀ (by simpa [hr₀] using hx₀)
  have hrat : ∀ j : Fin d, ∃ p q : ℚ,
      r₀ j - ε < (p : ℝ) ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < r₀ j + ε := fun j ↦ by
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self (r₀ j) hε)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (r₀ j) hε)
    exact ⟨p, q, hp1, hp2.trans hq1, hq2⟩
  choose p q hpq using hrat
  refine ⟨p, q, fun j ↦ Rat.cast_lt.mp (hpq j).2.1, fun y hy ↦ ?_⟩
  rw [mem_openTorusBox] at hy
  have hcoords : ∀ j : Fin d,
      ∃ r : ℝ, (p j : ℝ) < r ∧ r < (q j : ℝ) ∧ (r : UnitAddCircle) = y j := fun j ↦ by
    obtain ⟨r, ⟨hr1, hr2⟩, hry⟩ := mem_openCircleInterval.mp (hy j)
    exact ⟨r, hr1, hr2, hry⟩
  choose r hr1 hr2 hry using hcoords
  have hr_ball : r ∈ Metric.ball r₀ ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hpq j).1, hr1 j], by linarith [(hpq j).2.2, hr2 j]⟩
  have hy_eq : UnitAddTorus.torusMk r = y := funext hry
  rw [← hy_eq]
  exact hball hr_ball

/-- For any open torus box $I \subseteq \mathbb{T}^d$ and any infinite set $E \subseteq \mathbb{Z}$,
the set $\{\alpha \in \mathbb{T}^d : E\alpha \cap I \neq \varnothing\}$ is open and dense in
$\mathbb{T}^d$. -/
theorem isOpen_and_dense_setOf_exists_mem_zsmul_mem {d : ℕ}
    {I : Set (UnitAddTorus (Fin d))} (hI : IsOpenTorusBox I)
    {E : Set ℤ} (hE : E.Infinite) :
    IsOpen {α : UnitAddTorus (Fin d) | ∃ n ∈ E, n • α ∈ I} ∧
      Dense {α : UnitAddTorus (Fin d) | ∃ n ∈ E, n • α ∈ I} := by
  have hI_open : IsOpen I := by
    rcases isOpenTorusBox_iff.mp hI with ⟨a, b, _, rfl⟩
    exact isOpen_openTorusBox a b
  have hset_eq : {α : UnitAddTorus (Fin d) | ∃ n ∈ E, n • α ∈ I} =
      ⋃ n ∈ E, (fun α : UnitAddTorus (Fin d) ↦ n • α) ⁻¹' I := by
    ext α
    simp
  refine ⟨?_, ?_⟩
  · rw [hset_eq]
    exact isOpen_biUnion fun n _ ↦ hI_open.preimage (continuous_zsmul n)
  · rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨p, q, hpq, hJsub⟩ := exists_rat_openTorusBox_subset_of_isOpen_nonempty hU hUne
    let J := openTorusBox (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ))
    have hJ : IsOpenTorusBox J := isOpenTorusBox_iff.mpr ⟨fun j ↦ (p j : ℝ), fun j ↦ (q j : ℝ),
      fun j ↦ Rat.cast_lt.mpr (hpq j), rfl⟩
    obtain ⟨N, hN⟩ := exists_openTorusBox_subset_preimage_zsmul_inter_of_natAbs_ge hI hJ
    have hnot_sub : ¬ E ⊆ Set.Icc (-(N : ℤ)) (N : ℤ) :=
      fun hsub ↦ hE ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset hsub)
    obtain ⟨n, hnE, hn_not⟩ := Set.not_subset.mp hnot_sub
    have hn_abs : N ≤ n.natAbs := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hn_not
      omega
    obtain ⟨K, hK, hKsub⟩ := hN n hn_abs
    rcases isOpenTorusBox_iff.mp hK with ⟨u, v, huv, rfl⟩
    obtain ⟨α, hα⟩ := nonempty_openTorusBox huv
    have ⟨hαI, hαJ⟩ := hKsub hα
    exact ⟨α, hJsub hαJ, n, hnE, hαI⟩

/-- For every infinite set $E \subseteq \mathbb{Z}$ and every $d \in \mathbb{N}$, there exists
$\alpha \in \mathbb{T}^d$ such that $\{n\alpha : n \in E\}$ is dense in $\mathbb{T}^d$. -/
theorem exists_dense_zsmul_image {E : Set ℤ} (hE : E.Infinite) (d : ℕ) :
    ∃ α : UnitAddTorus (Fin d), Dense ((fun n : ℤ ↦ n • α) '' E) := by
  let Index := {pq : (Fin d → ℚ) × (Fin d → ℚ) // ∀ j, pq.1 j < pq.2 j}
  let I : Index → Set (UnitAddTorus (Fin d)) :=
    fun i ↦ openTorusBox (fun j ↦ (i.1.1 j : ℝ)) (fun j ↦ (i.1.2 j : ℝ))
  let Q : Index → Set (UnitAddTorus (Fin d)) :=
    fun i ↦ {α : UnitAddTorus (Fin d) | ∃ n ∈ E, n • α ∈ I i}
  have hQ : ∀ i : Index, IsOpen (Q i) ∧ Dense (Q i) := fun i ↦
    isOpen_and_dense_setOf_exists_mem_zsmul_mem
      (isOpenTorusBox_iff.mpr ⟨fun j ↦ (i.1.1 j : ℝ), fun j ↦ (i.1.2 j : ℝ),
        fun j ↦ Rat.cast_lt.mpr (i.2 j), rfl⟩) hE
  have hdense : Dense (⋂ i : Index, Q i) :=
    dense_iInter_of_isOpen (fun i ↦ (hQ i).1) (fun i ↦ (hQ i).2)
  obtain ⟨α, hα⟩ := hdense.nonempty
  refine ⟨α, dense_iff_inter_open.mpr fun U hU hUne ↦ ?_⟩
  obtain ⟨p, q, hpq, hIsub⟩ := exists_rat_openTorusBox_subset_of_isOpen_nonempty hU hUne
  let idx : Index := ⟨(p, q), hpq⟩
  obtain ⟨n, hnE, hnI⟩ := Set.mem_iInter.mp hα idx
  exact ⟨n • α, hIsub hnI, n, hnE, rfl⟩

end BaireDenseness

end Papers.arxiv_2108_01642
