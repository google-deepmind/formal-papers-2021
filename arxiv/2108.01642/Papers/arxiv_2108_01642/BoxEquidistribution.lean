module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2108_01642.UniformDistribution

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Topology.UniformSpace.Compact

/-!
# Box Equidistribution Criterion and Denseness on the Unit Torus

Characterization of uniform distribution of sequences in $\mathbb{T}^d$ via asymptotic return-time
density to closed boxes $R = \prod_{j=1}^d [a_j, b_j]$, together with the consequence that the
terms of any uniformly distributed sequence form a dense subset of $\mathbb{T}^d$, formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01642.isUniformlyDistributedTorus_iff_closedTorusBox`: a sequence in
  $\mathbb{T}^d$ is uniformly distributed if and only if for every closed box $R$, the set of
  indices $n \ge 1$ with $x_n \in R$ has asymptotic density $\mu(R)$.
- `Papers.arxiv_2108_01642.IsUniformlyDistributedTorus.dense_image_Ici_one`: for any uniformly
  distributed sequence $x : \mathbb{N} \to \mathbb{T}^d$, the positive-index image
  $\{x_n : n \ge 1\}$ is dense in $\mathbb{T}^d$.
- `Papers.arxiv_2108_01642.IsUniformlyDistributedTorus.dense_range`: the full range of a
  uniformly distributed sequence in $\mathbb{T}^d$ is dense.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- `\label{sec:UD}` (Section 7.1, lines 825–829): box equidistribution characterization of
  uniform distribution (`isUniformlyDistributedTorus_iff_closedTorusBox`) and denseness of
  uniformly distributed sequences (`IsUniformlyDistributedTorus.dense_image_Ici_one`,
  `IsUniformlyDistributedTorus.dense_range`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2108_01642

section BoxEquidistribution

private noncomputable def shrunkGridBox {d M : ℕ} (η : ℝ) (k : Fin d → Fin M) :
    Set (UnitAddTorus (Fin d)) :=
  closedTorusBox (fun j ↦ ((k j : ℕ) : ℝ) / (M : ℝ) + η)
    (fun j ↦ (((k j : ℕ) : ℝ) + 1) / (M : ℝ) - η)

private noncomputable def gridCenter {d M : ℕ} (k : Fin d → Fin M) :
    UnitAddTorus (Fin d) :=
  fun j ↦ (((((k j : ℕ) : ℝ) + 1 / 2) / (M : ℝ) : ℝ) : UnitAddCircle)

private lemma dist_coe_unitAddCircle_le (r s : ℝ) :
    dist (r : UnitAddCircle) (s : UnitAddCircle) ≤ |r - s| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

private lemma integrable_sum_torus {d : ℕ} {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {g : ι → UnitAddTorus (Fin d) → E} (hg : ∀ i ∈ s, Integrable (g i)) :
    Integrable (fun y ↦ ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_torus {d : ℕ} {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {g : ι → UnitAddTorus (Fin d) → E} (hg : ∀ i ∈ s, Integrable (g i)) :
    ∫ y : UnitAddTorus (Fin d), (∑ i ∈ s, g i y) =
      ∑ i ∈ s, ∫ y : UnitAddTorus (Fin d), g i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_torus s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_sum_atTop {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {g : ι → ℕ → E} {l : ι → E}
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, g i N) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma disjoint_shrunkGridBox {d M : ℕ} {η : ℝ} (hM : 2 ≤ M) (hη0 : 0 < η)
    {k₁ k₂ : Fin d → Fin M} (hne : k₁ ≠ k₂) :
    Disjoint (shrunkGridBox η k₁) (shrunkGridBox η k₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨j, hkj⟩ := Function.ne_iff.mp hne
  have hM_pos : (0 : ℝ) < M := by positivity
  rw [shrunkGridBox, mem_closedTorusBox] at hy₁ hy₂
  obtain ⟨r₁, ⟨hr₁_lo, hr₁_hi⟩, hr₁_eq⟩ := mem_closedCircleInterval.mp (hy₁ j)
  obtain ⟨r₂, ⟨hr₂_lo, hr₂_hi⟩, hr₂_eq⟩ := mem_closedCircleInterval.mp (hy₂ j)
  have hk₁_le : ((k₁ j : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt (k₁ j).isLt
  have hk₂_le : ((k₂ j : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt (k₂ j).isLt
  have hr₁_gt0 : 0 < r₁ := by
    have h0 : 0 ≤ ((k₁ j : ℕ) : ℝ) / (M : ℝ) := by positivity
    linarith
  have hr₂_gt0 : 0 < r₂ := by
    have h0 : 0 ≤ ((k₂ j : ℕ) : ℝ) / (M : ℝ) := by positivity
    linarith
  have hr₁_lt1 : r₁ < 1 := by
    have h1 : (((k₁ j : ℕ) : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hk₁_le
    linarith
  have hr₂_lt1 : r₂ < 1 := by
    have h1 : (((k₂ j : ℕ) : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hk₂_le
    linarith
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (QuotientAddGroup.eq_iff_sub_mem.mp (hr₁_eq.trans hr₂_eq.symm))
  simp only [zsmul_eq_mul, mul_one] at hm
  have hm_gt : (-1 : ℤ) < m := by
    exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by linarith)
  have hm_lt : m < (1 : ℤ) := by
    exact_mod_cast (show (m : ℝ) < 1 by linarith)
  have hm0 : m = 0 := by omega
  subst hm0
  simp only [Int.cast_zero] at hm
  have hr_eq : r₁ = r₂ := by linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
  · have hstep : (((k₁ j : ℕ) : ℝ) + 1) / (M : ℝ) ≤ ((k₂ j : ℕ) : ℝ) / (M : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hM_pos.le
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hstep : (((k₂ j : ℕ) : ℝ) + 1) / (M : ℝ) ≤ ((k₁ j : ℕ) : ℝ) / (M : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hM_pos.le
      exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private lemma dist_gridCenter_lt_of_mem_shrunkGridBox {d M : ℕ} {η δ₀ : ℝ}
    (hM : 2 ≤ M) (hη0 : 0 < η) (hMδ : (1 : ℝ) / (M : ℝ) < δ₀)
    {k : Fin d → Fin M} {y : UnitAddTorus (Fin d)} (hy : y ∈ shrunkGridBox η k) :
    dist y (gridCenter k) < δ₀ := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have hδ₀_pos : 0 < δ₀ := lt_trans (by positivity) hMδ
  rw [dist_pi_lt_iff hδ₀_pos]
  intro j
  rw [shrunkGridBox, mem_closedTorusBox] at hy
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr_eq⟩ := mem_closedCircleInterval.mp (hy j)
  rw [← hr_eq, gridCenter]
  calc dist (r : UnitAddCircle) (((((k j : ℕ) : ℝ) + 1 / 2) / (M : ℝ) : ℝ) : UnitAddCircle)
      ≤ |r - (((k j : ℕ) : ℝ) + 1 / 2) / (M : ℝ)| := dist_coe_unitAddCircle_le _ _
    _ ≤ 1 / (2 * (M : ℝ)) := by
        rw [abs_le]
        have hlo : -(1 / (2 * (M : ℝ))) ≤ r - (((k j : ℕ) : ℝ) + 1 / 2) / (M : ℝ) := by
          have heq : ((k j : ℕ) : ℝ) / (M : ℝ) - (((k j : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
              -(1 / (2 * (M : ℝ))) := by field_simp; ring
          linarith
        have hhi : r - (((k j : ℕ) : ℝ) + 1 / 2) / (M : ℝ) ≤ 1 / (2 * (M : ℝ)) := by
          have heq : (((k j : ℕ) : ℝ) + 1) / (M : ℝ) - (((k j : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
              1 / (2 * (M : ℝ)) := by field_simp; ring
          linarith
        exact ⟨hlo, hhi⟩
    _ < 1 / (M : ℝ) := by
        have h2 : 1 / (2 * (M : ℝ)) < 2 / (2 * (M : ℝ)) :=
          div_lt_div_of_pos_right one_lt_two (by positivity)
        have heq : 2 / (2 * (M : ℝ)) = 1 / (M : ℝ) := by field_simp
        linarith
    _ < δ₀ := hMδ

private lemma volume_real_shrunkGridBox_sum {d M : ℕ} {η : ℝ}
    (hM : 2 ≤ M) (hη0 : 0 < η) (hηM : 4 * (M : ℝ) * η < 1) :
    ∑ k : Fin d → Fin M, volume.real (shrunkGridBox η k) = (1 - 2 * (M : ℝ) * η) ^ d := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hvol : ∀ k : Fin d → Fin M,
      volume.real (shrunkGridBox η k) = (1 / (M : ℝ) - 2 * η) ^ d := fun k ↦ by
    have hdiff : ∀ j : Fin d,
        ((((k j : ℕ) : ℝ) + 1) / (M : ℝ) - η) - (((k j : ℕ) : ℝ) / (M : ℝ) + η) =
          1 / (M : ℝ) - 2 * η := fun j ↦ by field_simp; ring
    have hab : ∀ j : Fin d,
        ((k j : ℕ) : ℝ) / (M : ℝ) + η ≤ (((k j : ℕ) : ℝ) + 1) / (M : ℝ) - η := fun j ↦ by
      have h2η : 2 * η < 1 / (M : ℝ) := by
        rw [lt_div_iff₀ hM_pos]
        linarith
      linarith [hdiff j]
    have hle1 : ∀ j : Fin d,
        ((((k j : ℕ) : ℝ) + 1) / (M : ℝ) - η) -
          (((k j : ℕ) : ℝ) / (M : ℝ) + η) ≤ 1 := fun j ↦ by
      rw [hdiff j]
      have hM1 : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M))
        hM_pos.le
      linarith
    rw [shrunkGridBox, volume_real_closedTorusBox hab hle1]
    simp [hdiff]
  simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_pow]
  congr 1
  field_simp

private lemma indicator_shrunkGridBox_sum_add_compl {d M : ℕ} {η : ℝ}
    (hM : 2 ≤ M) (hη0 : 0 < η)
    {E : Type*} [AddCommMonoid E] (g : UnitAddTorus (Fin d) → E)
    (y : UnitAddTorus (Fin d)) :
    (∑ k : Fin d → Fin M, (shrunkGridBox η k).indicator g y) +
      (⋃ k : Fin d → Fin M, shrunkGridBox η k)ᶜ.indicator g y = g y := by
  by_cases hy : y ∈ ⋃ k : Fin d → Fin M, shrunkGridBox η k
  · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hy
    have hnot : y ∉ (⋃ k : Fin d → Fin M, shrunkGridBox η k)ᶜ := fun hc ↦ hc hy
    rw [Set.indicator_of_notMem hnot, add_zero, Finset.sum_eq_single k₀]
    · exact Set.indicator_of_mem hk₀ g
    · intro k _ hne
      have hnotk : y ∉ shrunkGridBox η k :=
        Set.disjoint_left.mp (disjoint_shrunkGridBox hM hη0 hne.symm) hk₀
      exact Set.indicator_of_notMem hnotk g
    · intro habs
      exact False.elim (habs (Finset.mem_univ k₀))
  · have hmemc : y ∈ (⋃ k : Fin d → Fin M, shrunkGridBox η k)ᶜ := hy
    rw [Set.indicator_of_mem hmemc, Finset.sum_eq_zero, zero_add]
    intro k _
    have hnotk : y ∉ shrunkGridBox η k := fun hk ↦ hy (Set.mem_iUnion.mpr ⟨k, hk⟩)
    exact Set.indicator_of_notMem hnotk g

private lemma prefix_sum_indicator {d : ℕ} (x : ℕ → UnitAddTorus (Fin d))
    (A : Set (UnitAddTorus (Fin d))) (N : ℕ) :
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        A.indicator (fun _ ↦ (1 : ℝ)) (x n) =
      (intPrefixCard {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ A} N : ℝ) / (N : ℝ) := by
  classical
  let S : Set ℤ := {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ A}
  have hS_nat : {m : ℕ | (m : ℤ) ∈ S} = {m : ℕ | x m ∈ A} := by
    ext m
    simp [S]
  rw [intPrefixCard_def, hS_nat, Dynamics.prefixCardIcc_eq_card_filter, div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : x n ∈ A <;> simp [hn]

/-- **Box equidistribution criterion**: a sequence $x : \mathbb{N} \to \mathbb{T}^d$ is uniformly
distributed if and only if for every closed box $R = \prod_{j=1}^d [a_j, b_j]$ in $\mathbb{T}^d$,
the set of positive indices $n$ with $x_n \in R$ has asymptotic density $\mu(R)$. -/
theorem isUniformlyDistributedTorus_iff_closedTorusBox {d : ℕ}
    (x : ℕ → UnitAddTorus (Fin d)) :
    IsUniformlyDistributedTorus x ↔
      ∀ a b : Fin d → ℝ,
        HasIntDensity {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ closedTorusBox a b}
          (volume.real (closedTorusBox a b)) := by
  constructor
  · intro hx a b
    exact hasIntDensity_of_isUniformlyDistributedTorus_of_volume_frontier_zero hx
      (volume_frontier_eq_zero_of_isTorusBox (isTorusBox_closedTorusBox a b))
  · intro hbox
    rw [isUniformlyDistributedTorus_iff]
    intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hf_uc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 4) (by positivity)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ₀)
    let M : ℕ := max M₀ 2
    have hM2 : 2 ≤ M := le_max_right M₀ 2
    have hM_pos : (0 : ℝ) < M := by positivity
    have hMδ : (1 : ℝ) / (M : ℝ) < δ₀ := by
      have hlt : 1 / δ₀ < (M : ℝ) := hM₀.trans_le (Nat.cast_le.mpr (le_max_left M₀ 2))
      exact (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ₀).mp hlt |> fun h ↦ by linarith)
    let τ : ℝ := ε / (8 * (‖f‖ + 1))
    have hτ_pos : 0 < τ := by positivity
    have hcont : Continuous (fun t : ℝ ↦ (1 - 2 * (M : ℝ) * t) ^ d) := by fun_prop
    have htend : Filter.Tendsto (fun t : ℝ ↦ (1 - 2 * (M : ℝ) * t) ^ d) (nhds 0) (nhds 1) := by
      simpa using hcont.continuousAt.tendsto (x := 0)
    obtain ⟨δ₁, hδ₁, hη_close⟩ := Metric.tendsto_nhds_nhds.mp htend τ hτ_pos
    let η : ℝ := min (δ₁ / 2) (1 / (8 * (M : ℝ)))
    have hη0 : 0 < η := lt_min (half_pos hδ₁) (by positivity)
    have hηM : 4 * (M : ℝ) * η < 1 := by
      have hle : η ≤ 1 / (8 * (M : ℝ)) := min_le_right _ _
      have hmul : 4 * (M : ℝ) * (1 / (8 * (M : ℝ))) = 1 / 2 := by field_simp; ring
      have h1 : 4 * (M : ℝ) * η ≤ 1 / 2 := by
        calc 4 * (M : ℝ) * η ≤ 4 * (M : ℝ) * (1 / (8 * (M : ℝ))) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 / 2 := hmul
      linarith
    have hη_pow : 1 - τ < (1 - 2 * (M : ℝ) * η) ^ d := by
      have hdist : dist η 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
      have hlt := hη_close hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    let B : (Fin d → Fin M) → Set (UnitAddTorus (Fin d)) := shrunkGridBox η
    let c : (Fin d → Fin M) → UnitAddTorus (Fin d) := gridCenter
    let U : Set (UnitAddTorus (Fin d)) := ⋃ k : Fin d → Fin M, B k
    have hB_meas : ∀ k : Fin d → Fin M, MeasurableSet (B k) := fun k ↦
      (isClosed_closedTorusBox _ _).measurableSet
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion hB_meas
    have hf_int : Integrable f :=
      f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    -- Partition-of-unity measure identity `(∑ k, μ(B k)) + μ(Uᶜ) = 1`.
    have hvol_compl : volume.real Uᶜ = 1 - (1 - 2 * (M : ℝ) * η) ^ d := by
      have hpt : (fun y : UnitAddTorus (Fin d) ↦
          (∑ k : Fin d → Fin M, (B k).indicator (fun _ ↦ (1 : ℝ)) y) +
            Uᶜ.indicator (fun _ ↦ (1 : ℝ)) y) = fun _ ↦ (1 : ℝ) :=
        funext fun y ↦ indicator_shrunkGridBox_sum_add_compl hM2 hη0 (fun _ ↦ (1 : ℝ)) y
      have hint1 := congrArg (fun g : UnitAddTorus (Fin d) → ℝ ↦ ∫ y, g y) hpt
      have hsum_int : ∫ y : UnitAddTorus (Fin d),
          ((∑ k : Fin d → Fin M, (B k).indicator (fun _ ↦ (1 : ℝ)) y) +
            Uᶜ.indicator (fun _ ↦ (1 : ℝ)) y) =
          (∑ k : Fin d → Fin M, volume.real (B k)) + volume.real Uᶜ := by
        rw [integral_add
            (integrable_sum_torus _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hB_meas k))
            ((integrable_const (1 : ℝ)).indicator hU_meas.compl),
          integral_sum_torus _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hB_meas k)]
        simp_rw [integral_indicator_const (1 : ℝ) (hB_meas _),
          integral_indicator_const (1 : ℝ) hU_meas.compl, smul_eq_mul, mul_one]
      have hconst1 : ∫ _ : UnitAddTorus (Fin d), (1 : ℝ) = 1 := by simp
      rw [hsum_int, hconst1, volume_real_shrunkGridBox_sum hM2 hη0 hηM] at hint1
      linarith
    have hvol_compl_lt : volume.real Uᶜ < τ := by linarith
    -- Integral bounds on `B k` and `Uᶜ`.
    have hint_decomp : ∫ y : UnitAddTorus (Fin d), f y =
        (∑ k : Fin d → Fin M, ∫ y, (B k).indicator f y) + ∫ y, Uᶜ.indicator f y := by
      have hpt : (f : UnitAddTorus (Fin d) → ℂ) = fun y ↦
          (∑ k : Fin d → Fin M, (B k).indicator f y) + Uᶜ.indicator f y :=
        funext fun y ↦ (indicator_shrunkGridBox_sum_add_compl hM2 hη0 f y).symm
      conv_lhs => rw [hpt]
      rw [integral_add (integrable_sum_torus _ fun k _ ↦ hf_int.indicator (hB_meas k))
        (hf_int.indicator hU_meas.compl),
        integral_sum_torus _ fun k _ ↦ hf_int.indicator (hB_meas k)]
    have hint_osc : ‖(∑ k : Fin d → Fin M, ∫ y : UnitAddTorus (Fin d), (B k).indicator f y) -
        ∑ k : Fin d → Fin M, (volume.real (B k) : ℂ) * f (c k)‖ ≤ ε / 4 := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k : Fin d → Fin M,
          ‖(∫ y : UnitAddTorus (Fin d), (B k).indicator f y) -
              (volume.real (B k) : ℂ) * f (c k)‖ ≤ volume.real (B k) * (ε / 4) := fun k ↦ by
        have hc_int : (volume.real (B k) : ℂ) * f (c k) =
            ∫ y : UnitAddTorus (Fin d), (B k).indicator (fun _ ↦ f (c k)) y := by
          rw [integral_indicator_const _ (hB_meas k), Complex.real_smul]
        rw [hc_int, ← integral_sub (hf_int.indicator (hB_meas k))
          ((integrable_const (f (c k))).indicator (hB_meas k))]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle_pt : ∀ y : UnitAddTorus (Fin d),
            ‖(B k).indicator f y - (B k).indicator (fun _ ↦ f (c k)) y‖ ≤
              (B k).indicator (fun _ ↦ ε / 4) y := fun y ↦ by
          by_cases hy : y ∈ B k
          · simp only [Set.indicator_of_mem hy, ← dist_eq_norm]
            exact (hf_uc (dist_gridCenter_lt_of_mem_shrunkGridBox hM2 hη0 hMδ hy)).le
          · simp [hy]
        have hint_mono := integral_mono
          ((hf_int.indicator (hB_meas k)).sub
            ((integrable_const (f (c k))).indicator (hB_meas k))).norm
          ((integrable_const (ε / 4)).indicator (hB_meas k)) hle_pt
        rwa [integral_indicator_const _ (hB_meas k), smul_eq_mul] at hint_mono
      calc ∑ k : Fin d → Fin M,
            ‖(∫ y : UnitAddTorus (Fin d), (B k).indicator f y) -
                (volume.real (B k) : ℂ) * f (c k)‖
          ≤ ∑ k : Fin d → Fin M, volume.real (B k) * (ε / 4) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k : Fin d → Fin M, volume.real (B k)) * (ε / 4) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (ε / 4) := by
            have hle1 : ∑ k : Fin d → Fin M, volume.real (B k) ≤ 1 := by
              have hnn : 0 ≤ volume.real Uᶜ := ENNReal.toReal_nonneg
              rw [volume_real_shrunkGridBox_sum hM2 hη0 hηM]
              linarith
            exact mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = ε / 4 := one_mul _
    have hint_compl : ‖∫ y : UnitAddTorus (Fin d), Uᶜ.indicator f y‖ ≤ ε / 8 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle_pt : ∀ y : UnitAddTorus (Fin d),
          ‖Uᶜ.indicator f y‖ ≤ Uᶜ.indicator (fun _ ↦ ‖f‖) y := fun y ↦ by
        by_cases hy : y ∈ Uᶜ
        · simp only [Set.indicator_of_mem hy]
          exact f.norm_coe_le_norm y
        · simp [hy]
      have hint_mono := integral_mono (hf_int.indicator hU_meas.compl).norm
        ((integrable_const ‖f‖).indicator hU_meas.compl) hle_pt
      rw [integral_indicator_const _ hU_meas.compl, smul_eq_mul] at hint_mono
      have hbound : volume.real Uᶜ * ‖f‖ ≤ ε / 8 := by
        calc volume.real Uᶜ * ‖f‖ ≤ τ * (‖f‖ + 1) := by
              refine mul_le_mul hvol_compl_lt.le (by linarith) (norm_nonneg f) hτ_pos.le
          _ = ε / 8 := by
              have hne : ‖f‖ + 1 ≠ 0 := by positivity
              dsimp only [τ]
              field_simp
      exact hint_mono.trans hbound
    -- Asymptotic density convergence on each cell `B k`.
    let S : (Fin d → Fin M) → Set ℤ :=
      fun k ↦ {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ B k}
    have hS_lim : ∀ k : Fin d → Fin M,
        Filter.Tendsto (fun N : ℕ ↦ (intPrefixCard (S k) N : ℝ) / (N : ℝ))
          Filter.atTop (nhds (volume.real (B k))) := fun k ↦
      hasIntDensity_iff.mp
        (hbox (fun j ↦ ((k j : ℕ) : ℝ) / (M : ℝ) + η)
          (fun j ↦ (((k j : ℕ) : ℝ) + 1) / (M : ℝ) - η))
    have hriem_lim : Filter.Tendsto
        (fun N : ℕ ↦ ∑ k : Fin d → Fin M,
          (((intPrefixCard (S k) N : ℝ) / (N : ℝ) : ℝ) : ℂ) * f (c k))
        Filter.atTop
        (nhds (∑ k : Fin d → Fin M, (volume.real (B k) : ℂ) * f (c k))) :=
      tendsto_sum_atTop _ fun k _ ↦
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (hS_lim k)).mul_const (f (c k))
    have hcompl_lim : Filter.Tendsto
        (fun N : ℕ ↦ 1 - ∑ k : Fin d → Fin M, (intPrefixCard (S k) N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (volume.real Uᶜ)) := by
      have heq : volume.real Uᶜ = 1 - ∑ k : Fin d → Fin M, volume.real (B k) := by
        rw [hvol_compl, volume_real_shrunkGridBox_sum hM2 hη0 hηM]
      rw [heq]
      exact tendsto_const_nhds.sub (tendsto_sum_atTop _ fun k _ ↦ hS_lim k)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hriem_lim (ε / 8) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hcompl_lim).2 τ hvol_compl_lt)
    refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
    have hN_ge1 : 1 ≤ N := le_of_max_le_right hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hriem_N : ‖(∑ k : Fin d → Fin M,
          (((intPrefixCard (S k) N : ℝ) / (N : ℝ) : ℝ) : ℂ) * f (c k)) -
        ∑ k : Fin d → Fin M, (volume.real (B k) : ℂ) * f (c k)‖ < ε / 8 := by
      simpa [dist_eq_norm] using hN₁ N (le_of_max_le_left (le_of_max_le_left hN))
    have hcompl_N : 1 - ∑ k : Fin d → Fin M, (intPrefixCard (S k) N : ℝ) / (N : ℝ) < τ :=
      hN₂ N (le_of_max_le_right (le_of_max_le_left hN))
    -- Decompose the Cesàro average across `B k` and `Uᶜ`.
    have hces_decomp : (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (x n)) =
        (∑ k : Fin d → Fin M, (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (B k).indicator f (x n)) +
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator f (x n) := by
      have hsum : ∑ n ∈ Finset.Icc 1 N, f (x n) =
          (∑ k : Fin d → Fin M, ∑ n ∈ Finset.Icc 1 N, (B k).indicator f (x n)) +
            ∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator f (x n) := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦
          (indicator_shrunkGridBox_sum_add_compl hM2 hη0 f (x n)).symm
      rw [hsum, mul_add, Finset.mul_sum]
    have hces_osc : ‖(∑ k : Fin d → Fin M,
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (B k).indicator f (x n)) -
        ∑ k : Fin d → Fin M,
          (((intPrefixCard (S k) N : ℝ) / (N : ℝ) : ℝ) : ℂ) * f (c k)‖ ≤ ε / 4 := by
      have hterm_eq : ∀ k : Fin d → Fin M,
          (((intPrefixCard (S k) N : ℝ) / (N : ℝ) : ℝ) : ℂ) * f (c k) =
            (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (B k).indicator (fun _ ↦ f (c k)) (x n) := fun k ↦ by
        have hrat := prefix_sum_indicator x (B k) N
        have hind : ∀ y : UnitAddTorus (Fin d),
            (B k).indicator (fun _ ↦ f (c k)) y =
              Complex.ofReal ((B k).indicator (fun _ ↦ (1 : ℝ)) y) * f (c k) := fun y ↦ by
          by_cases hy : y ∈ B k <;> simp [hy]
        simp_rw [hind, ← Finset.sum_mul, ← mul_assoc]
        congr 1
        change (((intPrefixCard {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ B k} N : ℝ) /
          (N : ℝ) : ℝ) : ℂ) = _
        rw [← hrat]
        push_cast
        rfl
      simp_rw [hterm_eq, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hpt_sum : ∀ n ∈ Finset.Icc 1 N,
          ‖∑ k : Fin d → Fin M,
              ((B k).indicator f (x n) - (B k).indicator (fun _ ↦ f (c k)) (x n))‖ ≤ ε / 4 := by
        intro n _
        refine (norm_sum_le _ _).trans ?_
        have hle_k : ∀ k : Fin d → Fin M,
            ‖(B k).indicator f (x n) - (B k).indicator (fun _ ↦ f (c k)) (x n)‖ ≤
              (B k).indicator (fun _ ↦ ε / 4) (x n) := fun k ↦ by
          by_cases hxB : x n ∈ B k
          · simp only [Set.indicator_of_mem hxB, ← dist_eq_norm]
            exact (hf_uc (dist_gridCenter_lt_of_mem_shrunkGridBox hM2 hη0 hMδ hxB)).le
          · simp [hxB]
        calc ∑ k : Fin d → Fin M,
              ‖(B k).indicator f (x n) - (B k).indicator (fun _ ↦ f (c k)) (x n)‖
            ≤ ∑ k : Fin d → Fin M, (B k).indicator (fun _ ↦ ε / 4) (x n) :=
              Finset.sum_le_sum fun k _ ↦ hle_k k
          _ ≤ (∑ k : Fin d → Fin M, (B k).indicator (fun _ ↦ ε / 4) (x n)) +
                Uᶜ.indicator (fun _ ↦ ε / 4) (x n) :=
              le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
          _ = ε / 4 := indicator_shrunkGridBox_sum_add_compl hM2 hη0 (fun _ ↦ ε / 4) (x n)
      have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, ∑ k : Fin d → Fin M,
          ((B k).indicator f (x n) - (B k).indicator (fun _ ↦ f (c k)) (x n))‖ ≤
            (N : ℝ) * (ε / 4) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt_sum).trans_eq (by simp [Nat.card_Icc]))
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (inv_mul_cancel_left₀ hN_ne _)
    have hces_compl : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator f (x n)‖ ≤ ε / 8 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcompl_eq : (N : ℝ)⁻¹ *
          (∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator (fun _ ↦ (1 : ℝ)) (x n)) =
            1 - ∑ k : Fin d → Fin M, (intPrefixCard (S k) N : ℝ) / (N : ℝ) := by
        have hpart : (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N,
            ((∑ k : Fin d → Fin M, (B k).indicator (fun _ ↦ (1 : ℝ)) (x n)) +
              Uᶜ.indicator (fun _ ↦ (1 : ℝ)) (x n))) = 1 := by
          rw [Finset.sum_congr rfl fun n _ ↦
            indicator_shrunkGridBox_sum_add_compl hM2 hη0 (fun _ ↦ (1 : ℝ)) (x n)]
          have hsum1 : ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) = (N : ℝ) := by simp [Nat.card_Icc]
          rw [hsum1, inv_mul_cancel₀ hN_ne]
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_comm, Finset.mul_sum] at hpart
        have hB_sum : ∑ k : Fin d → Fin M,
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              (B k).indicator (fun _ ↦ (1 : ℝ)) (x n) =
            ∑ k : Fin d → Fin M, (intPrefixCard (S k) N : ℝ) / (N : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ prefix_sum_indicator x (B k) N
        linarith
      have hcompl_nonneg : 0 ≤ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator (fun _ ↦ (1 : ℝ)) (x n) :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have hnorm_sum : ‖∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator f (x n)‖ ≤
          (∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator (fun _ ↦ (1 : ℝ)) (x n)) * ‖f‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        by_cases hxn : x n ∈ Uᶜ
        · simp only [Set.indicator_of_mem hxn, one_mul]
          exact f.norm_coe_le_norm (x n)
        · simp [hxn]
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator f (x n)‖
          ≤ (N : ℝ)⁻¹ *
              ((∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator (fun _ ↦ (1 : ℝ)) (x n)) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
        _ = ((N : ℝ)⁻¹ *
              ∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator (fun _ ↦ (1 : ℝ)) (x n)) * ‖f‖ :=
            (mul_assoc _ _ _).symm
        _ ≤ τ * (‖f‖ + 1) := by
            rw [hcompl_eq] at hcompl_nonneg ⊢
            exact mul_le_mul hcompl_N.le (by linarith) (norm_nonneg f) hτ_pos.le
        _ = ε / 8 := by
            have hne : ‖f‖ + 1 ≠ 0 := by positivity
            dsimp only [τ]
            field_simp
    -- Combine all five error terms (`ε/4 + ε/8 + ε/8 + ε/4 + ε/8 = 7ε/8 < ε`).
    rw [dist_eq_norm, hces_decomp, hint_decomp]
    let A₁ : ℂ := ∑ k : Fin d → Fin M, (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (B k).indicator f (x n)
    let A₂ : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Uᶜ.indicator f (x n)
    let R₁ : ℂ := ∑ k : Fin d → Fin M,
      (((intPrefixCard (S k) N : ℝ) / (N : ℝ) : ℝ) : ℂ) * f (c k)
    let R₂ : ℂ := ∑ k : Fin d → Fin M, (volume.real (B k) : ℂ) * f (c k)
    let I₁ : ℂ := ∑ k : Fin d → Fin M, ∫ y : UnitAddTorus (Fin d), (B k).indicator f y
    let I₂ : ℂ := ∫ y : UnitAddTorus (Fin d), Uᶜ.indicator f y
    have hsplit : (A₁ + A₂) - (I₁ + I₂) =
        (A₁ - R₁) + A₂ + (R₁ - R₂) - (I₁ - R₂) - I₂ := by ring
    change ‖(A₁ + A₂) - (I₁ + I₂)‖ < ε
    rw [hsplit]
    linarith [norm_sub_le ((A₁ - R₁) + A₂ + (R₁ - R₂) - (I₁ - R₂)) I₂,
      norm_sub_le ((A₁ - R₁) + A₂ + (R₁ - R₂)) (I₁ - R₂),
      norm_add_le ((A₁ - R₁) + A₂) (R₁ - R₂),
      norm_add_le (A₁ - R₁) A₂,
      hces_osc, hces_compl, hriem_N, hint_osc, hint_compl]

/-- For any uniformly distributed sequence $x : \mathbb{N} \to \mathbb{T}^d$, the set of
positive-index terms $\{x_n : n \ge 1\}$ is dense in $\mathbb{T}^d$. -/
theorem IsUniformlyDistributedTorus.dense_image_Ici_one {d : ℕ}
    {x : ℕ → UnitAddTorus (Fin d)} (hx : IsUniformlyDistributedTorus x) :
    Dense (x '' Set.Ici 1) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨x₀, hx₀⟩
  obtain ⟨r₀, hr₀⟩ := UnitAddTorus.surjective_torusMk x₀
  have hpre_open : IsOpen (UnitAddTorus.torusMk ⁻¹' U) :=
    hU.preimage UnitAddTorus.continuous_torusMk
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre_open r₀ (by simpa [hr₀] using hx₀)
  let η : ℝ := min (δ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by positivity)
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let a : Fin d → ℝ := fun j ↦ r₀ j - η
  let b : Fin d → ℝ := fun j ↦ r₀ j + η
  have hB_sub : closedTorusBox a b ⊆ U := by
    intro y hy
    rw [mem_closedTorusBox] at hy
    have hcoords : ∀ j : Fin d,
        ∃ r : ℝ, r₀ j - η ≤ r ∧ r ≤ r₀ j + η ∧ (r : UnitAddCircle) = y j := fun j ↦ by
      obtain ⟨r, ⟨hr1, hr2⟩, hry⟩ := mem_closedCircleInterval.mp (hy j)
      exact ⟨r, hr1, hr2, hry⟩
    choose r hr1 hr2 hry using hcoords
    have hr_ball : r ∈ Metric.ball r₀ δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro j
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr1 j], by linarith [hr2 j]⟩
    have hy_eq : UnitAddTorus.torusMk r = y := funext hry
    rw [← hy_eq]
    exact hball hr_ball
  have hvol_pos : 0 < volume.real (closedTorusBox a b) := by
    have hab : ∀ j : Fin d, a j ≤ b j := fun j ↦ by dsimp only [a, b]; linarith
    have hle1 : ∀ j : Fin d, b j - a j ≤ 1 := fun j ↦ by
      have hη4 : η ≤ 1 / 4 := min_le_right _ _
      dsimp only [a, b]
      linarith
    rw [volume_real_closedTorusBox hab hle1]
    have hdiff : ∀ j : Fin d, b j - a j = 2 * η := fun j ↦ by dsimp only [a, b]; ring
    simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    positivity
  let S : Set ℤ := {n : ℤ | ∃ m : ℕ, (m : ℤ) = n ∧ x m ∈ closedTorusBox a b}
  have hdens : HasIntDensity S (volume.real (closedTorusBox a b)) :=
    (isUniformlyDistributedTorus_iff_closedTorusBox x).mp hx a b
  have hS_pos : 0 < intUpperDensity S := by
    rw [hdens.intUpperDensity_eq]
    exact hvol_pos
  have hS_inf : S.Infinite := infinite_of_intUpperDensity_pos hS_pos
  obtain ⟨n, hnS, hn0⟩ := (hS_inf.sdiff (Set.finite_singleton (0 : ℤ))).nonempty
  obtain ⟨m, rfl, hxm⟩ := hnS
  have hm1 : m ∈ Set.Ici 1 := by
    rw [Set.mem_Ici]
    have hm_ne : m ≠ 0 := fun h ↦ hn0 (by simp [h])
    omega
  exact ⟨x m, hB_sub hxm, m, hm1, rfl⟩

/-- The full range of any uniformly distributed sequence in $\mathbb{T}^d$ is dense. -/
theorem IsUniformlyDistributedTorus.dense_range {d : ℕ}
    {x : ℕ → UnitAddTorus (Fin d)} (hx : IsUniformlyDistributedTorus x) :
    Dense (Set.range x) :=
  hx.dense_image_Ici_one.mono (Set.image_subset_range x (Set.Ici 1))

end BoxEquidistribution

end Papers.arxiv_2108_01642
