module

/- Source paper attribution (adapted work):
Source: Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram,
"Planning for Package Deliveries in Risky Environments Over Multiple Epochs",
arXiv:2110.09917 (arXiv:2110.09917v1, 2021-10-19), https://arxiv.org/abs/2110.09917.
Copyright © 2021 Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided as-is without warranties (CC BY 4.0 Section 5).
This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
No endorsement by the original authors or arXiv is implied. -/

public import PaperLib.Probability.MarkovChain.CesaroLimit

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sequences

/-!
# Positive Recurrent Class Count and Cesàro Projection Continuity (Schweitzer–Cavazos-Cadena)

Proves the trace identity equating `Matrix.trace hP.cesaroLimit` with the number of closed
communicating (positive recurrent) classes `numPosRecurrentClasses P` for any finite-state
stochastic matrix `P`, and deduces Schweitzer's continuity criterion: if `P_k → P` entrywise and
`numPosRecurrentClasses (P_k) → numPosRecurrentClasses P`, then `P_k^* → P^*`.

## Main declarations

* `Papers.arxiv_2110_09917.closedCommClasses`,
  `Papers.arxiv_2110_09917.numPosRecurrentClasses`: the set and cardinality `N^P` of closed
  communicating (positive recurrent) classes of a finite stochastic matrix `P`.
* `Papers.arxiv_2110_09917.trace_cesaroLimit_eq_numPosRecurrentClasses`: trace identity
  $\mathrm{tr}(P^*) = \mathbf{N}^P$.
* `Papers.arxiv_2110_09917.tendsto_cesaroLimit_of_tendsto_numPosRecurrentClasses`: continuity of
  the Cesàro limit matrix $P \mapsto P^*$ along any sequence where $\mathbf{N}^{P_k} \to
  \mathbf{N}^P$.

## Source correspondence

Supports Condition 3 of Theorem 1 (`variants.tex` lines 213–222, citing Cavazos-Cadena, Feinberg,
and Montes-De-Oca 2000) of `arXiv:2110.09917v1`.
-/

public section
noncomputable section

open Filter Finset ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2110_09917

section RecurrentClassTrace

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The set of closed communicating classes of a finite matrix `P : Matrix S S ℝ`, matching the
canonical unichain predicate from `PaperLib.Probability.MarkovChain.Unichain`. -/
def closedCommClasses (P : Matrix S S ℝ) : Set (Set S) :=
  { C : Set S |
    (∃ y : S, C = { z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y) }) ∧
    ∀ x ∈ C, ∀ z ∉ C, P x z = 0 }

/-- Number $\mathbf{N}^P$ of positive recurrent (closed communicating) classes of a finite
stochastic matrix `P`. -/
def numPosRecurrentClasses (P : Matrix S S ℝ) : ℕ :=
  Nat.card (closedCommClasses P)

lemma closedCommClasses_def (P : Matrix S S ℝ) :
    closedCommClasses P =
      { C : Set S |
        (∃ y : S, C = { z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y) }) ∧
        ∀ x ∈ C, ∀ z ∉ C, P x z = 0 } := by rfl

lemma numPosRecurrentClasses_def (P : Matrix S S ℝ) :
    numPosRecurrentClasses P = Nat.card (closedCommClasses P) := by rfl

private lemma pow_nonneg_of_isStochasticMatrix {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    ∀ m : ℕ, ∀ x y : S, 0 ≤ (P ^ m) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | m + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (pow_nonneg_of_isStochasticMatrix hP m x z) (hP.nonneg z y)

private lemma pow_add_pos_of_pos {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {m n : ℕ}
    {x y z : S} (hxy : 0 < (P ^ m) x y) (hyz : 0 < (P ^ n) y z) :
    0 < (P ^ (m + n)) x z := by
  rw [pow_add, Matrix.mul_apply]
  have hterm : 0 < (P ^ m) x y * (P ^ n) y z := mul_pos hxy hyz
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun w ↦ (P ^ m) x w * (P ^ n) w z)
    (fun w _ ↦ mul_nonneg (pow_nonneg_of_isStochasticMatrix hP m x w)
      (pow_nonneg_of_isStochasticMatrix hP n w z))
    (Finset.mem_univ y))

private lemma self_mem_commClass (P : Matrix S S ℝ) (y : S) :
    y ∈ { z : S | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y) } := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> simp

private lemma closedCommClasses_pairwise_disjoint {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    Set.Pairwise (closedCommClasses P) Disjoint := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases hC₁.1 with ⟨y₁, rfl⟩
  rcases hC₂.1 with ⟨y₂, rfl⟩
  apply hne
  ext w
  constructor
  · intro hw
    have hy₂y₁ : (∃ m, 0 < (P ^ m) y₂ y₁) ∧ ∃ n, 0 < (P ^ n) y₁ y₂ := by
      rcases hz₁ with ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩
      rcases hz₂ with ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩
      exact ⟨⟨m₂ + n₁, pow_add_pos_of_pos hP hm₂ hn₁⟩,
        ⟨m₁ + n₂, pow_add_pos_of_pos hP hm₁ hn₂⟩⟩
    rcases hw with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨⟨hy₂y₁.1.choose + m, pow_add_pos_of_pos hP hy₂y₁.1.choose_spec hm⟩,
      ⟨n + hy₂y₁.2.choose, pow_add_pos_of_pos hP hn hy₂y₁.2.choose_spec⟩⟩
  · intro hw
    have hy₁y₂ : (∃ m, 0 < (P ^ m) y₁ y₂) ∧ ∃ n, 0 < (P ^ n) y₂ y₁ := by
      rcases hz₁ with ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩
      rcases hz₂ with ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩
      exact ⟨⟨m₁ + n₂, pow_add_pos_of_pos hP hm₁ hn₂⟩,
        ⟨m₂ + n₁, pow_add_pos_of_pos hP hm₂ hn₁⟩⟩
    rcases hw with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨⟨hy₁y₂.1.choose + m, pow_add_pos_of_pos hP hy₁y₂.1.choose_spec hm⟩,
      ⟨n + hy₁y₂.2.choose, pow_add_pos_of_pos hP hn hy₁y₂.2.choose_spec⟩⟩

private lemma pow_eq_zero_of_closed {P : Matrix S S ℝ} {C : Set S}
    (hClosed : ∀ x ∈ C, ∀ z ∉ C, P x z = 0) :
    ∀ m : ℕ, ∀ x ∈ C, ∀ z ∉ C, (P ^ m) x z = 0
  | 0, x, hx, z, hz => by
    have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
    simp [hxz]
  | m + 1, x, hx, z, hz => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ C
    · rw [hClosed w hw z hz, mul_zero]
    · rw [pow_eq_zero_of_closed hClosed m x hx w hw, zero_mul]

private lemma sum_diag_cesaroLimit_of_mem_closedCommClasses {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {C : Set S} [Fintype C] (hC : C ∈ closedCommClasses P) :
    ∑ u : C, hP.cesaroLimit u.1 u.1 = 1 := by
  classical
  let P_C : Matrix C C ℝ := Matrix.of fun u v ↦ P u.1 v.1
  have hP_C : IsStochasticMatrix P_C := by
    refine ⟨fun u v ↦ hP.nonneg u.1 v.1, fun u ↦ ?_⟩
    have hsum : ∑ v : C, P u.1 v.1 = ∑ z ∈ Finset.univ.filter (· ∈ C), P u.1 z := by
      refine Finset.sum_bij (fun v _ ↦ v.1)
        (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩,
          Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [show (∑ v : C, P_C u v) = ∑ v : C, P u.1 v.1 from rfl, hsum]
    calc
      ∑ z ∈ Finset.univ.filter (· ∈ C), P u.1 z
        = ∑ z ∈ Finset.univ.filter (· ∈ C), P u.1 z +
            ∑ z ∈ Finset.univ.filter (· ∉ C), P u.1 z := by
          rw [Finset.sum_eq_zero (fun z hz ↦ hC.2 u.1 u.2 z (Finset.mem_filter.mp hz).2),
            add_zero]
      _ = ∑ z : S, P u.1 z := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C) (P u.1)
      _ = 1 := hP.row_sum u.1
  have hpow_C : ∀ (m : ℕ) (u v : C), (P_C ^ m) u v = (P ^ m) u.1 v.1 := by
    intro m
    induction m with
    | zero =>
      intro u v
      simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
    | succ m ih =>
      intro u v
      rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
      have hfilter : ∑ z : S, (P ^ m) u.1 z * P z v.1 =
          ∑ z ∈ Finset.univ.filter (· ∈ C), (P ^ m) u.1 z * P z v.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)
          (fun z ↦ (P ^ m) u.1 z * P z v.1)]
        have hzero : ∑ z ∈ Finset.univ.filter (· ∉ C), (P ^ m) u.1 z * P z v.1 = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by
            rw [pow_eq_zero_of_closed hC.2 m u.1 u.2 z (Finset.mem_filter.mp hz).2, zero_mul]
        rw [hzero, add_zero]
      rw [hfilter]
      refine Finset.sum_bij (fun w _ ↦ w.1)
        (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ ?_)
      simp [P_C, ih u w]
  rcases hC.1 with ⟨y₀, hy₀_eq⟩
  have hy₀_mem : y₀ ∈ C := hy₀_eq.symm ▸ self_mem_commClass P y₀
  have hU_C : P_C.IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hP_C]
    refine ⟨⟨y₀, hy₀_mem⟩, fun x ↦ ?_⟩
    have hx : x.1 ∈ { z : S | (∃ m : ℕ, 0 < (P ^ m) y₀ z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y₀) } :=
      hy₀_eq ▸ x.2
    obtain ⟨n, hn⟩ := hx.2
    exact ⟨n, by rwa [hpow_C n x ⟨y₀, hy₀_mem⟩]⟩
  have hlim_eq : ∀ u v : C, hP.cesaroLimit u.1 v.1 = hP_C.cesaroLimit u v := fun u v ↦ by
    have h₁ := hP.tendsto_cesaro_pow u.1 v.1
    have h₂ : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (P ^ t) u.1 v.1)
        atTop (𝓝 (hP_C.cesaroLimit u v)) := by
      simpa only [← hpow_C _ u v] using hP_C.tendsto_cesaro_pow u v
    exact tendsto_nhds_unique h₁ h₂
  have hstat := hU_C.cesaroLimit_eq_stationaryMatrix
  calc
    ∑ u : C, hP.cesaroLimit u.1 u.1
      = ∑ u : C, hP_C.cesaroLimit u u := Finset.sum_congr rfl fun u _ ↦ hlim_eq u u
    _ = ∑ u : C, hU_C.stationary u := Finset.sum_congr rfl fun u _ ↦ by
        rw [hstat, Matrix.IsUnichain.stationaryMatrix_apply]
    _ = 1 := hU_C.isProbDist_stationary.sum_eq_one

private lemma cesaroLimit_eq_zero_of_forall_pow_eq_zero {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {u z : S} (hzero : ∀ k : ℕ, (P ^ k) u z = 0) :
    hP.cesaroLimit u z = 0 := by
  have h₁ := hP.tendsto_cesaro_pow u z
  have hconst : (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (P ^ t) u z) = 0 := by
    ext T
    simp [hzero]
  rw [hconst] at h₁
  exact tendsto_nhds_unique h₁ tendsto_const_nhds

private lemma exists_mem_closedCommClasses_of_cesaroLimit_diag_pos {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {z : S} (hz : 0 < hP.cesaroLimit z z) :
    ∃ C ∈ closedCommClasses P, z ∈ C := by
  classical
  have hneS : Nonempty S := ⟨z⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u : S ↦ hP.cesaroLimit u z
  have hM_ge : ∀ u : S, hP.cesaroLimit u z ≤ M := fun u ↦
    Finset.le_sup' (f := fun u : S ↦ hP.cesaroLimit u z) (Finset.mem_univ u)
  have hM_pos : 0 < M := lt_of_lt_of_le hz (hM_ge z)
  let A : Set S := { u : S | hP.cesaroLimit u z = M }
  obtain ⟨u₀, -, hu₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u : S ↦ hP.cesaroLimit u z)
  have hu₀A : u₀ ∈ A := hu₀_eq.symm
  have hA_step : ∀ u ∈ A, ∀ v : S, 0 < P u v → v ∈ A := by
    intro u hu v huv
    change hP.cesaroLimit v z = M
    by_contra hne
    have hlt : hP.cesaroLimit v z < M := lt_of_le_of_ne (hM_ge v) hne
    have hmul : (P * hP.cesaroLimit) u z = M := by
      rw [hP.mul_cesaroLimit]
      exact hu
    have hsum_lt : (P * hP.cesaroLimit) u z < ∑ w : S, P u w * M := by
      rw [Matrix.mul_apply]
      refine Finset.sum_lt_sum (fun w _ ↦ mul_le_mul_of_nonneg_left (hM_ge w) (hP.nonneg u w))
        ⟨v, Finset.mem_univ v, mul_lt_mul_of_pos_left hlt huv⟩
    have hsum_eq : ∑ w : S, P u w * M = M := by
      rw [← Finset.sum_mul, hP.row_sum u, one_mul]
    linarith
  have hA_pow : ∀ (k : ℕ) {u v : S}, u ∈ A → 0 < (P ^ k) u v → v ∈ A := by
    intro k
    induction k with
    | zero =>
      intro u v hu hpos
      simp only [pow_zero, Matrix.one_apply] at hpos
      split_ifs at hpos with huv
      · rwa [← huv]
      · linarith
    | succ k ih =>
      intro u v hu hpos
      rw [pow_succ, Matrix.mul_apply] at hpos
      have hex : ∃ w ∈ Finset.univ, 0 < (P ^ k) u w * P w v := by
        by_contra hno
        push Not at hno
        have hle : ∑ w : S, (P ^ k) u w * P w v ≤ 0 := Finset.sum_nonpos fun w hw ↦ hno w hw
        linarith
      obtain ⟨w, -, hwpos⟩ := hex
      have h₁ : 0 < (P ^ k) u w := by
        by_contra hle
        push Not at hle
        have := le_antisymm hle (pow_nonneg_of_isStochasticMatrix hP k u w)
        rw [this, zero_mul] at hwpos
        linarith
      have h₂ : 0 < P w v := by
        by_contra hle
        push Not at hle
        have := le_antisymm hle (hP.nonneg w v)
        rw [this, mul_zero] at hwpos
        linarith
      exact hA_step w (ih hu h₁) v h₂
  have hA_reaches_z : ∀ u ∈ A, ∃ k : ℕ, 0 < (P ^ k) u z := by
    intro u hu
    by_contra hno
    push Not at hno
    have hzero : ∀ k : ℕ, (P ^ k) u z = 0 := fun k ↦
      le_antisymm (hno k) (pow_nonneg_of_isStochasticMatrix hP k u z)
    have hcz := cesaroLimit_eq_zero_of_forall_pow_eq_zero hP hzero
    have heq : hP.cesaroLimit u z = M := hu
    linarith
  obtain ⟨k₀, hk₀⟩ := hA_reaches_z u₀ hu₀A
  have hzA : z ∈ A := hA_pow k₀ hu₀A hk₀
  let C : Set S := { w : S | (∃ m : ℕ, 0 < (P ^ m) z w) ∧ (∃ n : ℕ, 0 < (P ^ n) w z) }
  refine ⟨C, ⟨⟨z, rfl⟩, fun x hx w hw ↦ ?_⟩, self_mem_commClass P z⟩
  by_contra hne
  have hpos : 0 < P x w := lt_of_le_of_ne (hP.nonneg x w) (Ne.symm hne)
  obtain ⟨m, hm⟩ := hx.1
  have hzw : 0 < (P ^ (m + 1)) z w := pow_add_pos_of_pos hP hm (by simpa using hpos)
  have hwA : w ∈ A := hA_pow (m + 1) hzA hzw
  obtain ⟨n, hn⟩ := hA_reaches_z w hwA
  have hwC : w ∈ C := ⟨⟨m + 1, hzw⟩, ⟨n, hn⟩⟩
  exact hw hwC

/-- **Trace identity for finite stochastic matrices**: for every row-stochastic matrix
`P : Matrix S S ℝ`, $\mathrm{tr}(P^*) = \mathbf{N}^P$, where $\mathbf{N}^P$ is the number
of positive recurrent (closed communicating) classes of `P`. -/
theorem trace_cesaroLimit_eq_numPosRecurrentClasses {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    Matrix.trace hP.cesaroLimit = (numPosRecurrentClasses P : ℝ) := by
  classical
  let F : Finset (Set S) := (Set.toFinite (closedCommClasses P)).toFinset
  have hF_mem : ∀ C : Set S, C ∈ F ↔ C ∈ closedCommClasses P := fun C ↦
    Set.Finite.mem_toFinset _
  have hdisj : (F : Set (Set S)).PairwiseDisjoint id := by
    intro C₁ h₁ C₂ h₂ hne
    exact closedCommClasses_pairwise_disjoint hP ((hF_mem C₁).mp h₁) ((hF_mem C₂).mp h₂) hne
  let partFin : Set S → Finset S := fun C ↦ Finset.univ.filter (· ∈ C)
  have hdisj_fin : (F : Set (Set S)).PairwiseDisjoint partFin := by
    intro C₁ h₁ C₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (hdisj h₁ h₂ hne)
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hzero_outside : ∀ x ∉ F.biUnion partFin, hP.cesaroLimit x x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < hP.cesaroLimit x x :=
      lt_of_le_of_ne (hP.cesaroLimit_nonneg x x) (Ne.symm hne)
    obtain ⟨C, hC, hxC⟩ := exists_mem_closedCommClasses_of_cesaroLimit_diag_pos hP hpos
    exact hx (Finset.mem_biUnion.mpr ⟨C, (hF_mem C).mpr hC,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxC⟩⟩)
  have hsum_C : ∀ C ∈ F, ∑ x ∈ partFin C, hP.cesaroLimit x x = 1 := fun C hC ↦ by
    let _ : Fintype C := Fintype.ofFinite C
    calc
      ∑ x ∈ partFin C, hP.cesaroLimit x x
        = ∑ u : C, hP.cesaroLimit u.1 u.1 := by
          refine (Finset.sum_bij (fun u _ ↦ u.1)
            (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)).symm
      _ = 1 := sum_diag_cesaroLimit_of_mem_closedCommClasses hP ((hF_mem C).mp hC)
  calc
    Matrix.trace hP.cesaroLimit
      = ∑ x : S, hP.cesaroLimit x x := rfl
    _ = ∑ x ∈ F.biUnion partFin, hP.cesaroLimit x x := by
        rw [← Finset.sum_subset (Finset.subset_univ (F.biUnion partFin))
          (fun x _ hx ↦ hzero_outside x hx)]
    _ = ∑ C ∈ F, ∑ x ∈ partFin C, hP.cesaroLimit x x :=
        Finset.sum_biUnion hdisj_fin
    _ = ∑ C ∈ F, (1 : ℝ) := Finset.sum_congr rfl hsum_C
    _ = (F.card : ℝ) := by simp
    _ = (numPosRecurrentClasses P : ℝ) := by
        rw [numPosRecurrentClasses_def]
        congr 1
        let _ : Fintype (closedCommClasses P) := Set.Finite.fintype (Set.toFinite _)
        let eF : F ≃ closedCommClasses P :=
          { toFun := fun C ↦ ⟨C.1, (hF_mem C.1).mp C.2⟩
            invFun := fun C ↦ ⟨C.1, (hF_mem C.1).mpr C.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_coe F, Fintype.card_congr eF, Nat.card_eq_fintype_card]

end RecurrentClassTrace

section SchweitzerContinuity

variable {S : Type*} [Fintype S]

/-- Two idempotent matrices `Q, L : Matrix S S ℝ` satisfying `L * Q = Q`, `Q * L = Q`, and
`Q.trace = L.trace` are equal. -/
theorem eq_of_isIdempotentElem_of_mul_eq_of_trace_eq {Q L : Matrix S S ℝ}
    (hQ : Q * Q = Q) (hL : L * L = L) (hLQ : L * Q = Q) (hQL : Q * L = Q)
    (htr : Matrix.trace Q = Matrix.trace L) : Q = L := by
  classical
  have hQ_idem : IsIdempotentElem Q.toLin' := by
    change Q.toLin' ∘ₗ Q.toLin' = Q.toLin'
    rw [← Matrix.toLin'_mul, hQ]
  have hL_idem : IsIdempotentElem L.toLin' := by
    change L.toLin' ∘ₗ L.toLin' = L.toLin'
    rw [← Matrix.toLin'_mul, hL]
  have hrange_le : LinearMap.range Q.toLin' ≤ LinearMap.range L.toLin' := by
    rintro y ⟨x, rfl⟩
    refine ⟨Q.toLin' x, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hLQ]
  have hQ_proj : LinearMap.IsProj (LinearMap.range Q.toLin') Q.toLin' :=
    (LinearMap.isProj_range_iff_isIdempotentElem Q.toLin').mpr hQ_idem
  have hL_proj : LinearMap.IsProj (LinearMap.range L.toLin') L.toLin' :=
    (LinearMap.isProj_range_iff_isIdempotentElem L.toLin').mpr hL_idem
  have hfin_Q : Matrix.trace Q = (Module.finrank ℝ (LinearMap.range Q.toLin') : ℝ) := by
    rw [← Matrix.trace_toLin'_eq, hQ_proj.trace]
  have hfin_L : Matrix.trace L = (Module.finrank ℝ (LinearMap.range L.toLin') : ℝ) := by
    rw [← Matrix.trace_toLin'_eq, hL_proj.trace]
  have hfin_eq :
      Module.finrank ℝ (LinearMap.range Q.toLin') = Module.finrank ℝ (LinearMap.range L.toLin') :=
    Nat.cast_injective (hfin_Q.symm.trans (htr.trans hfin_L))
  have hrange_eq : LinearMap.range Q.toLin' = LinearMap.range L.toLin' :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hfin_eq
  have hQL_eq_L : Q * L = L := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    refine LinearMap.ext fun v ↦ ?_
    have hv : L.toLin' v ∈ LinearMap.range Q.toLin' := by
      rw [hrange_eq]
      exact LinearMap.mem_range_self _ _
    exact hQ_proj.mem_iff_map_id.mp hv
  exact hQL.symm.trans hQL_eq_L

/-- **Schweitzer / Cavazos-Cadena continuity**: if `P k → P_lim` entrywise for stochastic matrices
`P k` and `P_lim`, and `numPosRecurrentClasses (P k) → numPosRecurrentClasses P_lim`, then the
Cesàro limiting matrices converge `(hP k).cesaroLimit → hP_lim.cesaroLimit`. -/
theorem tendsto_cesaroLimit_of_tendsto_numPosRecurrentClasses [DecidableEq S]
    {P : ℕ → Matrix S S ℝ} {P_lim : Matrix S S ℝ}
    (hP : ∀ k : ℕ, IsStochasticMatrix (P k)) (hP_lim : IsStochasticMatrix P_lim)
    (hTend : Tendsto P atTop (𝓝 P_lim))
    (hNum : Tendsto (fun k : ℕ ↦ numPosRecurrentClasses (P k)) atTop
      (𝓝 (numPosRecurrentClasses P_lim))) :
    Tendsto (fun k : ℕ ↦ (hP k).cesaroLimit) atTop (𝓝 hP_lim.cesaroLimit) := by
  let e : Matrix S S ℝ ≃ₜ (S × S → ℝ) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let K_pi : Set (S × S → ℝ) := Set.univ.pi fun _ : S × S ↦ Set.Icc (0 : ℝ) 1
  have hK_pi_compact : IsCompact K_pi := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmemK : ∀ k : ℕ, e (hP k).cesaroLimit ∈ K_pi := fun k p _ ↦
    ⟨(hP k).cesaroLimit_nonneg p.1 p.2, by
      have hle : (hP k).cesaroLimit p.1 p.2 ≤ ∑ j' : S, (hP k).cesaroLimit p.1 j' :=
        Finset.single_le_sum (fun j' _ ↦ (hP k).cesaroLimit_nonneg p.1 j') (Finset.mem_univ p.2)
      rw [(hP k).sum_cesaroLimit_eq_one p.1] at hle
      exact hle⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨Q_pi, -, ψ, hψ, hQ_pi_tend⟩ := hK_pi_compact.tendsto_subseq (fun k ↦ hmemK (ns k))
  let Q : Matrix S S ℝ := e.symm Q_pi
  have hQ_tend : Tendsto (fun m : ℕ ↦ (hP (ns (ψ m))).cesaroLimit) atTop (𝓝 Q) := by
    convert (e.symm.continuous.tendsto Q_pi).comp hQ_pi_tend
    ext i j
    rfl
  refine ⟨ψ, ?_⟩
  have hcomp_tend : Tendsto (fun m : ℕ ↦ P (ns (ψ m))) atTop (𝓝 P_lim) :=
    hTend.comp (hns.comp hψ.tendsto_atTop)
  have hQQ : Q * Q = Q := by
    have h₁ : Tendsto (fun m ↦ (hP (ns (ψ m))).cesaroLimit * (hP (ns (ψ m))).cesaroLimit)
        atTop (𝓝 (Q * Q)) := hQ_tend.mul hQ_tend
    have h₂ : Tendsto (fun m ↦ (hP (ns (ψ m))).cesaroLimit * (hP (ns (ψ m))).cesaroLimit)
        atTop (𝓝 Q) := by
      simpa only [IsStochasticMatrix.cesaroLimit_mul_self] using hQ_tend
    exact tendsto_nhds_unique h₁ h₂
  have hPQ : P_lim * Q = Q := by
    have h₁ : Tendsto (fun m ↦ P (ns (ψ m)) * (hP (ns (ψ m))).cesaroLimit)
        atTop (𝓝 (P_lim * Q)) := hcomp_tend.mul hQ_tend
    have h₂ : Tendsto (fun m ↦ P (ns (ψ m)) * (hP (ns (ψ m))).cesaroLimit)
        atTop (𝓝 Q) := by
      simpa only [IsStochasticMatrix.mul_cesaroLimit] using hQ_tend
    exact tendsto_nhds_unique h₁ h₂
  have hQP : Q * P_lim = Q := by
    have h₁ : Tendsto (fun m ↦ (hP (ns (ψ m))).cesaroLimit * P (ns (ψ m)))
        atTop (𝓝 (Q * P_lim)) := hQ_tend.mul hcomp_tend
    have h₂ : Tendsto (fun m ↦ (hP (ns (ψ m))).cesaroLimit * P (ns (ψ m)))
        atTop (𝓝 Q) := by
      simpa only [IsStochasticMatrix.cesaroLimit_mul] using hQ_tend
    exact tendsto_nhds_unique h₁ h₂
  have hLQ : hP_lim.cesaroLimit * Q = Q := by
    have hpow : ∀ t : ℕ, (P_lim ^ t) * Q = Q := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, Matrix.mul_assoc, hPQ, ih]
    have havg : ∀ T : ℕ, T ≠ 0 → ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, P_lim ^ t) * Q = Q :=
      fun T hT ↦ by
        rw [Matrix.smul_mul, Finset.sum_mul]
        simp_rw [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          one_div, inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hT), one_smul]
    have h₁ : Tendsto (fun T : ℕ ↦ ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, P_lim ^ t) * Q)
        atTop (𝓝 (hP_lim.cesaroLimit * Q)) :=
      hP_lim.tendsto_cesaro_pow_matrix.mul tendsto_const_nhds
    have h₂ : Tendsto (fun T : ℕ ↦ ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, P_lim ^ t) * Q)
        atTop (𝓝 Q) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ (havg T (by omega)).symm⟩)
    exact tendsto_nhds_unique h₁ h₂
  have hQL : Q * hP_lim.cesaroLimit = Q := by
    have hpow : ∀ t : ℕ, Q * (P_lim ^ t) = Q := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', ← Matrix.mul_assoc, hQP, ih]
    have havg : ∀ T : ℕ, T ≠ 0 → Q * ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, P_lim ^ t) = Q :=
      fun T hT ↦ by
        rw [Matrix.mul_smul, Matrix.mul_sum]
        simp_rw [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          one_div, inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hT), one_smul]
    have h₁ : Tendsto (fun T : ℕ ↦ Q * ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, P_lim ^ t))
        atTop (𝓝 (Q * hP_lim.cesaroLimit)) :=
      tendsto_const_nhds.mul hP_lim.tendsto_cesaro_pow_matrix
    have h₂ : Tendsto (fun T : ℕ ↦ Q * ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, P_lim ^ t))
        atTop (𝓝 Q) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ (havg T (by omega)).symm⟩)
    exact tendsto_nhds_unique h₁ h₂
  have htr : Matrix.trace Q = Matrix.trace hP_lim.cesaroLimit := by
    have h₁ : Tendsto (fun m : ℕ ↦ Matrix.trace ((hP (ns (ψ m))).cesaroLimit))
        atTop (𝓝 (Matrix.trace Q)) := by
      simp_rw [Matrix.trace, Matrix.diag]
      suffices h : ∀ s : Finset S,
          Tendsto (fun m : ℕ ↦ ∑ i ∈ s, (hP (ns (ψ m))).cesaroLimit i i)
            atTop (𝓝 (∑ i ∈ s, Q i i)) from h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hQ_tend) i)) i).add ih
    have hnum_tend : Tendsto (fun m : ℕ ↦ ((numPosRecurrentClasses (P (ns (ψ m))) : ℕ) : ℝ))
        atTop (𝓝 ((numPosRecurrentClasses P_lim : ℕ) : ℝ)) :=
      (continuous_of_discreteTopology.tendsto _).comp
        (hNum.comp (hns.comp hψ.tendsto_atTop))
    have h₂ : Tendsto (fun m : ℕ ↦ Matrix.trace ((hP (ns (ψ m))).cesaroLimit))
        atTop (𝓝 (Matrix.trace hP_lim.cesaroLimit)) := by
      simpa only [trace_cesaroLimit_eq_numPosRecurrentClasses] using hnum_tend
    exact tendsto_nhds_unique h₁ h₂
  have hQ_eq : Q = hP_lim.cesaroLimit :=
    eq_of_isIdempotentElem_of_mul_eq_of_trace_eq hQQ hP_lim.cesaroLimit_mul_self hLQ hQL htr
  rwa [← hQ_eq]

end SchweitzerContinuity

end Papers.arxiv_2110_09917

end
end
