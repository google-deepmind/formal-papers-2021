module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10494.Defs

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2104_10494.SubspaceApprox

/-!
# Szlenk Trees, Mazur's Lemma, and Almost Biorthogonal Trees (`arXiv:2104.10494v1`)

Section 2.1 of Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual
spaces* (`arXiv:2104.10494v1`), formalized strictly under standard Lean axioms:

1. Lancien's submultiplicativity and `ε`-amplification for `Sz(X) > ω`
   (`szlenkIter_nonempty_of_omega_lt_szlenkIndex`).
2. Lemma 2.1 (`omega_lt_szlenkIndex_iff_exists_weakStarNull_tree`), quantitative tree extraction
   (`exists_weakStarNull_tree_of_szlenkIter_nonempty`,
   `exists_unitSeparated_weakStarNull_tree_of_omega_lt_szlenkIndex`), and the weak-topology forward
   direction (`exists_weakNull_tree_of_omega_lt_weakSzlenkIndex`).
3. Lemma 2.3 (Mazur's kernel lemma: `mazur_weakStarNull_kernel_lemma`,
   `mazur_weakStarNull_kernel_lemma_of_completeSpace`).
4. Propositions 2.2 and 2.4 (`exists_almostBiorthogonal_tree_of_omega_lt_szlenkIndex`,
   `exists_almostBiorthogonal_weakNull_tree_of_omega_lt_szlenkIndex`, together with
   `separableSpace_of_separableSpace_strongDual`).

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Section 2.1, Lemma 2.1 (`L294–298`):
    `omega_lt_szlenkIndex_iff_exists_weakStarNull_tree`.
  - Section 2.1, Proposition 2.2 (`L303–316`):
    `exists_almostBiorthogonal_tree_of_omega_lt_szlenkIndex`.
  - Section 2.1, Lemma 2.3 (Mazur, `L320–324`):
    `mazur_weakStarNull_kernel_lemma`, `mazur_weakStarNull_kernel_lemma_of_completeSpace`.
  - Section 2.1, Proposition 2.4 (`L328–360`):
    `exists_almostBiorthogonal_weakNull_tree_of_omega_lt_szlenkIndex`.

## Formalization notes

* Proposition 2.4 (`L330, 347`): includes the implicit positivity guard `0 < δ` used in the proof
  (`L347`) and matching Proposition 2.2 (`L305`).
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

universe u

open NormedSpace

/-! ### 1. Lancien Submultiplicativity and `ε`-Amplification -/

private lemma isCompact_weakStarClosedUnitBall {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : IsCompact (weakStarClosedUnitBall ℝ X) := by
  have h : weakStarClosedUnitBall ℝ X =
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' closedBall (0 : StrongDual ℝ X) 1 := by
    ext w; simp [mem_weakStarClosedUnitBall_iff, Metric.mem_closedBall, dist_zero_right]
  rw [h]; exact WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1

private lemma szlenkDeriv_inter_isOpen {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ} {K V : Set (WeakDual ℝ X)} (hV : IsOpen V) :
    szlenkDeriv ℝ η K ∩ V ⊆ szlenkDeriv ℝ η (K ∩ V) := by
  intro w ⟨hw, hwV⟩
  rw [mem_szlenkDeriv_iff] at hw ⊢
  refine ⟨⟨hw.1, hwV⟩, fun U hU ↦ ?_⟩
  obtain ⟨u, ⟨huUV, huK⟩, v, ⟨hvUV, hvK⟩, hdist⟩ :=
    hw.2 (U ∩ V) (Filter.inter_mem hU (hV.mem_nhds hwV))
  exact ⟨u, ⟨huUV.1, huK, huUV.2⟩, v, ⟨hvUV.1, hvK, hvUV.2⟩, hdist⟩

private lemma szlenkIter_nat_inter_isOpen {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ} {K V : Set (WeakDual ℝ X)} (hV : IsOpen V) (k : ℕ) :
    szlenkIter ℝ η K (k : Ordinal.{u}) ∩ V ⊆ szlenkIter ℝ η (K ∩ V) (k : Ordinal.{u}) := by
  induction k with
  | zero => simp [szlenkIter_zero]
  | succ k ih =>
    rw [Nat.cast_succ, szlenkIter_add_one, szlenkIter_add_one]
    exact (szlenkDeriv_inter_isOpen hV).trans (szlenkDeriv_mono ih)

private lemma szlenkIter_add_nat {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : ℝ) (K : Set (WeakDual ℝ X)) (a b : ℕ) :
    szlenkIter ℝ η K ((a + b : ℕ) : Ordinal.{u}) =
      szlenkIter ℝ η (szlenkIter ℝ η K (a : Ordinal.{u})) (b : Ordinal.{u}) := by
  induction b with
  | zero => simp [szlenkIter_zero]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.cast_succ, Nat.cast_succ,
      szlenkIter_add_one, szlenkIter_add_one, ih]

private lemma szlenkDeriv_affine_image_subset {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (x₀ : WeakDual ℝ X) {r δ : ℝ} (hr : 0 < r) (K : Set (WeakDual ℝ X)) :
    szlenkDeriv ℝ (r * δ) ((fun y ↦ x₀ + r • y) '' K) ⊆
      (fun y ↦ x₀ + r • y) '' szlenkDeriv ℝ δ K := by
  let T : WeakDual ℝ X ≃ₜ WeakDual ℝ X :=
    (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x₀)
  have hT : ∀ y : WeakDual ℝ X, T y = x₀ + r • y := fun _ ↦ rfl
  intro z hz
  rw [mem_szlenkDeriv_iff] at hz
  obtain ⟨⟨w, hwK, rfl⟩, hcond⟩ := hz
  refine ⟨w, mem_szlenkDeriv_iff.mpr ⟨hwK, fun U hU ↦ ?_⟩, rfl⟩
  have hTU : T '' U ∈ 𝓝 (x₀ + r • w) := by
    have h1 : T '' U ∈ 𝓝 (T w) := by
      rw [← T.preimage_symm]
      exact T.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    simpa [hT] using h1
  obtain ⟨u', ⟨⟨u, huU, rfl⟩, ⟨u₁, hu₁K, hu₁eq⟩⟩, v', ⟨⟨v, hvU, rfl⟩, ⟨v₁, hv₁K, hv₁eq⟩⟩, hdist⟩ :=
    hcond (T '' U) hTU
  have hu_eq : u = u₁ := T.injective (by simpa [hT] using hu₁eq.symm)
  have hv_eq : v = v₁ := T.injective (by simpa [hT] using hv₁eq.symm)
  subst hu_eq; subst hv_eq
  refine ⟨u, ⟨huU, hu₁K⟩, v, ⟨hvU, hv₁K⟩, ?_⟩
  have hsub : WeakDual.toStrongDual (T u) - WeakDual.toStrongDual (T v) =
      r • (WeakDual.toStrongDual u - WeakDual.toStrongDual v) := by
    ext x; change (x₀ x + r * u x) - (x₀ x + r * v x) = r * (u x - v x); ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hdist
  exact lt_of_mul_lt_mul_left hdist hr.le

private lemma szlenkIter_nat_affine_image_subset {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (x₀ : WeakDual ℝ X) {r δ : ℝ} (hr : 0 < r) (K : Set (WeakDual ℝ X))
    (k : ℕ) :
    szlenkIter ℝ (r * δ) ((fun y ↦ x₀ + r • y) '' K) (k : Ordinal.{u}) ⊆
      (fun y ↦ x₀ + r • y) '' szlenkIter ℝ δ K (k : Ordinal.{u}) := by
  induction k with
  | zero => simp [szlenkIter_zero]
  | succ k ih =>
    rw [Nat.cast_succ, szlenkIter_add_one, szlenkIter_add_one]
    exact (szlenkDeriv_mono ih).trans (szlenkDeriv_affine_image_subset x₀ hr _)

private lemma szlenkIter_mul_subset_deriv {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : ℝ} {k : ℕ}
    (hempty : szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) (k : Ordinal.{u}) = ∅)
    {ε : ℝ} (hε : 0 < ε) (K : Set (WeakDual ℝ X)) :
    szlenkIter ℝ (ε * δ) K (k : Ordinal.{u}) ⊆ szlenkDeriv ℝ ε K := by
  intro w hw
  have hwK : w ∈ K := by
    have hsub := szlenkIter_antitone_ord (𝕜 := ℝ) (ε := ε * δ) (K := K)
      (zero_le : (0 : Ordinal.{u}) ≤ (k : Ordinal.{u}))
    rw [szlenkIter_zero] at hsub; exact hsub hw
  by_contra hnot
  rw [mem_szlenkDeriv_iff] at hnot; push Not at hnot
  obtain ⟨V, hV, hVle⟩ := hnot hwK
  obtain ⟨U, hUV, hUopen, hwU⟩ := mem_nhds_iff.mp hV
  have hKU_sub : K ∩ U ⊆ (fun y ↦ w + ε • y) '' weakStarClosedUnitBall ℝ X := by
    intro u ⟨huK, huU⟩
    refine ⟨ε⁻¹ • (u - w), ?_, ?_⟩
    · rw [mem_weakStarClosedUnitBall_iff]
      have hsub : WeakDual.toStrongDual (ε⁻¹ • (u - w)) =
          ε⁻¹ • (WeakDual.toStrongDual u - WeakDual.toStrongDual w) := rfl
      rw [hsub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε]
      exact (inv_mul_le_iff₀ hε).mpr
        (by simpa [mul_one] using hVle u ⟨hUV huU, huK⟩ w ⟨hUV hwU, hwK⟩)
    · apply WeakDual.toStrongDual.injective; ext x
      change w x + ε * (ε⁻¹ * (u x - w x)) = u x; field_simp [hε.ne']; ring
  have h3 := szlenkIter_nat_affine_image_subset w hε (weakStarClosedUnitBall ℝ X) k
    (szlenkIter_mono hKU_sub (k : Ordinal.{u}) (szlenkIter_nat_inter_isOpen hUopen k ⟨hw, hwU⟩))
  rw [hempty, Set.image_empty] at h3; exact h3

private lemma szlenkIter_mul_subset_iter {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : ℝ} {k : ℕ}
    (hempty : szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) (k : Ordinal.{u}) = ∅)
    {ε : ℝ} (hε : 0 < ε) (K : Set (WeakDual ℝ X)) (j : ℕ) :
    szlenkIter ℝ (ε * δ) K ((k * j : ℕ) : Ordinal.{u}) ⊆
      szlenkIter ℝ ε K (j : Ordinal.{u}) := by
  induction j with
  | zero => simp [szlenkIter_zero]
  | succ j ih =>
    rw [Nat.mul_succ, szlenkIter_add_nat, Nat.cast_succ, szlenkIter_add_one]
    exact (szlenkIter_mono ih _).trans (szlenkIter_mul_subset_deriv hempty hε _)

private lemma szlenkIter_pow_eq_empty {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hempty : szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) (k : Ordinal.{u}) = ∅) (m : ℕ) :
    szlenkIter ℝ (δ ^ (m + 1)) (weakStarClosedUnitBall ℝ X) ((k ^ (m + 1) : ℕ) : Ordinal.{u}) =
      ∅ := by
  induction m with
  | zero => simpa using hempty
  | succ m ih =>
    apply Set.eq_empty_of_subset_empty
    rw [pow_succ, show k ^ (m + 1 + 1) = k * k ^ (m + 1) by ring]
    exact (szlenkIter_mul_subset_iter hempty (pow_pos hδ (m + 1)) _ (k ^ (m + 1))).trans
      (by rw [ih])

private lemma szlenkIter_omega0_eq_iInter_nat {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (δ : ℝ) (K : Set (WeakDual ℝ X)) :
    szlenkIter ℝ δ K Ordinal.omega0 = ⋂ n : ℕ, szlenkIter ℝ δ K (n : Ordinal.{u}) := by
  rw [szlenkIter_limit ℝ δ K Ordinal.isSuccLimit_omega0]
  ext w; simp only [Set.mem_iInter]
  exact ⟨fun h n ↦ h ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩,
    fun h ⟨β, hβ⟩ ↦ by obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; exact h n⟩

private lemma szlenkIter_omega0_nonempty_iff_forall_nat {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (δ : ℝ) :
    (szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) Ordinal.omega0).Nonempty ↔
      ∀ n : ℕ, (szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) (n : Ordinal.{u})).Nonempty := by
  rw [szlenkIter_omega0_eq_iInter_nat]
  refine ⟨fun ⟨w, hw⟩ n ↦ ⟨w, Set.mem_iInter.mp hw n⟩, fun hne ↦ ?_⟩
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ ↦ szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) (n : Ordinal.{u}))
    (fun n ↦ szlenkIter_antitone_ord (by exact_mod_cast Nat.le_succ n)) hne
    (isCompact_szlenkIter isCompact_weakStarClosedUnitBall 0)
    (fun n ↦ isClosed_szlenkIter isCompact_weakStarClosedUnitBall.isClosed (n : Ordinal.{u}))

/-- Lancien's submultiplicativity / `ε`-amplification: if `Sz(X) > ω`, then for every
`δ ∈ (0, 1)`, the `ω`-th Szlenk derivative `s_δ^ω(B_{X^*})` is nonempty. -/
theorem szlenkIter_nonempty_of_omega_lt_szlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) Ordinal.omega0).Nonempty := by
  obtain ⟨ε, hε, hε_ne⟩ := lt_szlenkIndex_iff.mp hSz
  by_contra hnot
  rw [szlenkIter_omega0_nonempty_iff_forall_nat] at hnot; push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  have htend : Tendsto (fun m : ℕ ↦ δ ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).comp (tendsto_add_atTop_nat 1)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hpow_le : δ ^ (m + 1) ≤ ε := by
    have h1 := hm m (le_refl m)
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hδ0 (m + 1))] at h1; exact h1.le
  have hsub := (szlenkIter_antitone_ord (𝕜 := ℝ) (ε := ε) (K := weakStarClosedUnitBall ℝ X)
      (le_of_lt (Ordinal.natCast_lt_omega0 (k ^ (m + 1))))).trans
    (szlenkIter_antitone_eps hpow_le ((k ^ (m + 1) : ℕ) : Ordinal.{u}))
  exact Set.nonempty_iff_ne_empty.mp hε_ne
    (Set.eq_empty_of_subset_empty (hsub.trans (by rw [szlenkIter_pow_eq_empty hδ0 hk m])))

/-! ### 2. Lemma 2.1: Characterization of `Sz(X) > ω` via Weak$^*$-Null Trees -/

private lemma sum_trunc_child {n : ℕ} {E : Type*} [AddCommMonoid E]
    (f : CountableTreeSeq n → E) (t : CountableTreeSeq n) (m : ℕ) (ht : t.1.length < n) :
    ∑ i : Fin ((childTreeSeq t m ht).1.length + 1), f (truncTreeSeq (childTreeSeq t m ht) i.1) =
      (∑ i : Fin (t.1.length + 1), f (truncTreeSeq t i.1)) + f (childTreeSeq t m ht) := by
  have hcast : ∑ i : Fin ((childTreeSeq t m ht).1.length + 1),
      f (truncTreeSeq (childTreeSeq t m ht) i.1) =
      ∑ i : Fin ((t.1.length + 1) + 1), f (truncTreeSeq (childTreeSeq t m ht) i.1) :=
    Fintype.sum_equiv (finCongr (by simp)) _ _ fun i ↦ by simp
  rw [hcast, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext
    have hi : i.1 ≤ t.1.length := Nat.lt_succ_iff.mp i.2
    simp [val_childTreeSeq, List.take_append_of_le_length hi]
  · congr 1; exact truncTreeSeq_of_length_le _ (by simp)

private lemma exists_childTreeSeq_of_ne_root {n : ℕ} {s : CountableTreeSeq n}
    (hs : s ≠ rootTreeSeq n) :
    ∃ (t : CountableTreeSeq n) (a : ℕ) (ht : t.1.length < n), s = childTreeSeq t a ht := by
  have hne : s.1 ≠ [] := fun h ↦ hs (Subtype.ext (by simp [h]))
  have hua : s.1.dropLast ++ [s.1.getLast hne] = s.1 := List.dropLast_append_getLast hne
  have hu_lt : s.1.dropLast.length < n := by
    have h := s.2; rw [← hua] at h
    simp only [List.length_append, List.length_singleton] at h; omega
  exact ⟨⟨s.1.dropLast, by omega⟩, s.1.getLast hne, hu_lt,
    Subtype.ext (by simp [val_childTreeSeq, hua])⟩

private lemma sum_branch_eq_root_add {n : ℕ} {E : Type*} [AddCommMonoid E]
    (f : CountableTreeSeq n → E) (s : CountableTreeSeq n) (hs : s.1.length = n) :
    ∑ i : Fin (s.1.length + 1), f (truncTreeSeq s i.1) =
      f (rootTreeSeq n) + ∑ i : Fin n, f (truncTreeSeq s (i.1 + 1)) := by
  have hcast : ∑ i : Fin (s.1.length + 1), f (truncTreeSeq s i.1) =
      ∑ i : Fin (n + 1), f (truncTreeSeq s i.1) :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ by simp
  rw [hcast, Fin.sum_univ_succ]; simp [truncTreeSeq_zero]

private def branchTreeRev {α : Type*} (S : ℕ → Set α) (n : ℕ) (w₀ : α) (hw₀ : w₀ ∈ S n)
    (branch : ∀ k : ℕ, ∀ w ∈ S (k + 1), ℕ → α)
    (hbranch : ∀ k w hw m, branch k w hw m ∈ S k) :
    (l : List ℕ) → l.length ≤ n → {w : α // w ∈ S (n - l.length)}
  | [], _ => ⟨w₀, by simpa using hw₀⟩
  | k :: r, hlen =>
    let prev := branchTreeRev S n w₀ hw₀ branch hbranch r (by simp at hlen; omega)
    have heq : n - r.length = (n - (k :: r).length) + 1 := by simp at hlen ⊢; omega
    have hprev : prev.1 ∈ S ((n - (k :: r).length) + 1) := heq ▸ prev.2
    ⟨branch (n - (k :: r).length) prev.1 hprev k, hbranch _ prev.1 hprev k⟩

private lemma branchTreeRev_val_eq {α : Type*} (S : ℕ → Set α) (n : ℕ) (w₀ : α) (hw₀ : w₀ ∈ S n)
    (branch : ∀ k : ℕ, ∀ w ∈ S (k + 1), ℕ → α)
    (hbranch : ∀ k w hw m, branch k w hw m ∈ S k)
    {l₁ l₂ : List ℕ} (h : l₁ = l₂) (h₁ : l₁.length ≤ n) (h₂ : l₂.length ≤ n) :
    (branchTreeRev S n w₀ hw₀ branch hbranch l₁ h₁).1 =
      (branchTreeRev S n w₀ hw₀ branch hbranch l₂ h₂).1 := by
  subst h; rfl

private lemma exists_telescopic_tree_of_step {α E : Type*} [AddCommGroup E]
    (toE : α → E) (S : ℕ → Set α) (P : α → (ℕ → α) → Prop)
    (n : ℕ) (w₀ : α) (hw₀ : w₀ ∈ S n)
    (hstep : ∀ k : ℕ, ∀ w ∈ S (k + 1), ∃ z : ℕ → α, (∀ m, z m ∈ S k) ∧ P w z) :
    ∃ (y : CountableTreeSeq n → α) (x : CountableTreeSeq n → E),
      (∀ s, y s ∈ S (n - s.1.length)) ∧
      (∀ (t : CountableTreeSeq n) (ht : t.1.length < n),
        P (y t) (fun m ↦ y (childTreeSeq t m ht))) ∧
      (∀ (t : CountableTreeSeq n) (m : ℕ) (ht : t.1.length < n),
        x (childTreeSeq t m ht) = toE (y (childTreeSeq t m ht)) - toE (y t)) ∧
      (∀ s : CountableTreeSeq n,
        ∑ i : Fin (s.1.length + 1), x (truncTreeSeq s i.1) = toE (y s)) := by
  let branch : ∀ k : ℕ, ∀ w ∈ S (k + 1), ℕ → α := fun k w hw ↦ (hstep k w hw).choose
  have hbranch_mem : ∀ k w hw m, branch k w hw m ∈ S k := fun k w hw ↦ (hstep k w hw).choose_spec.1
  have hbranch_P : ∀ k w hw, P w (branch k w hw) := fun k w hw ↦ (hstep k w hw).choose_spec.2
  let y : CountableTreeSeq n → α :=
    fun s ↦ (branchTreeRev S n w₀ hw₀ branch hbranch_mem s.1.reverse (by simpa using s.2)).1
  let x : CountableTreeSeq n → E := fun s ↦
    if s.1.length = 0 then toE (y s)
    else toE (y s) - toE (y (truncTreeSeq s (s.1.length - 1)))
  have hx_child : ∀ (t : CountableTreeSeq n) (m : ℕ) (ht : t.1.length < n),
      x (childTreeSeq t m ht) = toE (y (childTreeSeq t m ht)) - toE (y t) := by
    intro t m ht
    have hlen : (childTreeSeq t m ht).1.length ≠ 0 := by simp
    have htrunc : truncTreeSeq (childTreeSeq t m ht) ((childTreeSeq t m ht).1.length - 1) = t := by
      ext; simp [val_childTreeSeq]
    simp only [x, hlen, ↓reduceIte, htrunc]
  refine ⟨y, x, ?_, ?_, hx_child, ?_⟩
  · intro s
    simpa [y] using
      (branchTreeRev S n w₀ hw₀ branch hbranch_mem s.1.reverse (by simpa using s.2)).2
  · intro t ht
    let r := t.1.reverse
    have hr_len : r.length ≤ n := by simp [r]; omega
    let prev := branchTreeRev S n w₀ hw₀ branch hbranch_mem r hr_len
    have heq : n - r.length = (n - (t.1.length + 1)) + 1 := by simp [r]; omega
    have hprev : prev.1 ∈ S ((n - (t.1.length + 1)) + 1) := heq ▸ prev.2
    have hfun : (fun m ↦ y (childTreeSeq t m ht)) = branch (n - (t.1.length + 1)) prev.1 hprev := by
      ext m
      have hrev : (childTreeSeq t m ht).1.reverse = m :: r := by simp [r, val_childTreeSeq]
      have hlen : (m :: r).length ≤ n := by simp [r]; omega
      have h1 := branchTreeRev_val_eq S n w₀ hw₀ branch hbranch_mem hrev
        (by simpa using (childTreeSeq t m ht).2) hlen
      simpa [y, branchTreeRev, prev, r] using h1
    rw [hfun]; exact hbranch_P _ prev.1 hprev
  · intro ⟨l, hl⟩
    induction l using List.reverseRecOn with
    | nil =>
      have hr : (⟨[], hl⟩ : CountableTreeSeq n) = rootTreeSeq n := Subtype.ext (by simp)
      simp [hr, x]
    | append_singleton u a ih =>
      have hu_lt : u.length < n := by simp at hl; omega
      let t : CountableTreeSeq n := ⟨u, by omega⟩
      have hchild : (⟨u ++ [a], hl⟩ : CountableTreeSeq n) = childTreeSeq t a hu_lt :=
        Subtype.ext (by simp [val_childTreeSeq, t])
      rw [hchild, sum_trunc_child, ih (by omega), hx_child, add_sub_cancel]

private lemma exists_weakStar_branch {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeparableSpace X] {δ : ℝ} {K : Set (WeakDual ℝ X)}
    (hK_sub : K ⊆ weakStarClosedUnitBall ℝ X) {w : WeakDual ℝ X}
    (hw : w ∈ szlenkDeriv ℝ δ K) :
    ∃ z : ℕ → WeakDual ℝ X,
      (∀ m : ℕ, z m ∈ K) ∧
      (∀ m : ℕ, δ / 2 ≤ ‖WeakDual.toStrongDual (z m) - WeakDual.toStrongDual w‖) ∧
      (∀ y : X, Tendsto (fun m : ℕ ↦ (z m - w) y) atTop (𝓝 0)) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  have hw_norm : ‖WeakDual.toStrongDual w‖ ≤ 1 :=
    mem_weakStarClosedUnitBall_iff.mp (hK_sub (szlenkDeriv_subset hw))
  have hstep : ∀ m : ℕ, ∃ z ∈ K,
      (∀ i < m, |z (d i) - w (d i)| < ((m : ℝ) + 1)⁻¹) ∧
      δ / 2 ≤ ‖WeakDual.toStrongDual z - WeakDual.toStrongDual w‖ := fun m ↦ by
    let V : Set (WeakDual ℝ X) :=
      ⋂ i ∈ Finset.range m, {u : WeakDual ℝ X | |u (d i) - w (d i)| < ((m : ℝ) + 1)⁻¹}
    have hV_open : IsOpen V := isOpen_biInter_finset fun i _ ↦
      isOpen_lt (((WeakDual.eval_continuous (d i)).sub continuous_const).abs) continuous_const
    have hwV : w ∈ V := Set.mem_iInter₂.mpr fun i _ ↦ by
      change |w (d i) - w (d i)| < ((m : ℝ) + 1)⁻¹; rw [sub_self, abs_zero]; positivity
    obtain ⟨u, ⟨huV, huK⟩, v, ⟨hvV, hvK⟩, hdist⟩ :=
      (mem_szlenkDeriv_iff.mp hw).2 V (hV_open.mem_nhds hwV)
    have htri : δ < ‖WeakDual.toStrongDual u - WeakDual.toStrongDual w‖ +
        ‖WeakDual.toStrongDual v - WeakDual.toStrongDual w‖ := by
      calc δ < ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖ := hdist
        _ = ‖(WeakDual.toStrongDual u - WeakDual.toStrongDual w) -
              (WeakDual.toStrongDual v - WeakDual.toStrongDual w)‖ := by abel_nf
        _ ≤ ‖WeakDual.toStrongDual u - WeakDual.toStrongDual w‖ +
              ‖WeakDual.toStrongDual v - WeakDual.toStrongDual w‖ := norm_sub_le _ _
    by_cases hu : δ / 2 ≤ ‖WeakDual.toStrongDual u - WeakDual.toStrongDual w‖
    · exact ⟨u, huK, fun i hi ↦ Set.mem_iInter₂.mp huV i (Finset.mem_range.mpr hi), hu⟩
    · exact ⟨v, hvK, fun i hi ↦ Set.mem_iInter₂.mp hvV i (Finset.mem_range.mpr hi), by linarith⟩
  choose z hzK hzsmall hzsep using hstep
  refine ⟨z, hzK, hzsep, fun y ↦ Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (hd y) (η / 4) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  refine ⟨max (i + 1) N, fun m hm ↦ ?_⟩
  have hi_lt : i < m := lt_of_lt_of_le (Nat.lt_succ_self i) ((le_max_left _ _).trans hm)
  have hN_le : N ≤ m := (le_max_right _ _).trans hm
  have hdiff_norm : ‖WeakDual.toStrongDual (z m) - WeakDual.toStrongDual w‖ ≤ 2 := by
    have hzm : ‖WeakDual.toStrongDual (z m)‖ ≤ 1 :=
      mem_weakStarClosedUnitBall_iff.mp (hK_sub (hzK m))
    linarith [norm_sub_le (WeakDual.toStrongDual (z m)) (WeakDual.toStrongDual w)]
  have h1 : |(z m - w) (y - d i)| ≤ 2 * ‖y - d i‖ :=
    ((WeakDual.toStrongDual (z m) - WeakDual.toStrongDual w).le_opNorm (y - d i)).trans
      (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _))
  have h2 : ‖y - d i‖ < η / 4 := by simpa [dist_eq_norm] using hi
  have h3 : |(z m - w) (d i)| < ((m : ℝ) + 1)⁻¹ := hzsmall m i hi_lt
  have h4 : ((m : ℝ) + 1)⁻¹ < η / 2 := by
    rw [inv_lt_comm₀ (by positivity) (by positivity)]
    have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hN_le
    simpa [one_div, inv_div] using (by linarith : 2 / η < (m : ℝ) + 1)
  rw [Real.dist_eq, sub_zero,
    show (z m - w) y = (z m - w) (y - d i) + (z m - w) (d i) by rw [← map_add, sub_add_cancel]]
  linarith [abs_add_le ((z m - w) (y - d i)) ((z m - w) (d i))]

private lemma szlenkIter_subset_ball {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (δ : ℝ) (α : Ordinal.{u}) :
    szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) α ⊆ weakStarClosedUnitBall ℝ X := by
  have h := szlenkIter_antitone_ord (𝕜 := ℝ) (ε := δ) (K := weakStarClosedUnitBall ℝ X)
    (zero_le : (0 : Ordinal.{u}) ≤ α)
  rwa [szlenkIter_zero] at h

/-- Quantitative forward extraction from a nonempty `n`-th Szlenk derivative `s_δ^n(B_{X^*})`:
produces a weak$^*$-null tree `(x^*_s)_{s ∈ T_n}` with `‖x^*_s‖ ≥ δ / 2` for `s ≠ ∅`,
`‖x^*_s‖ ≤ 2` for all `s`, and `‖∑_{t ≤ s} x^*_t‖ ≤ 1` for all `s ∈ T_n`. -/
theorem exists_weakStarNull_tree_of_szlenkIter_nonempty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    {δ : ℝ} {n : ℕ}
    (hne : (szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) (n : Ordinal.{u})).Nonempty) :
    ∃ xStar : CountableTreeSeq n → StrongDual ℝ X,
      IsWeakStarNullTree xStar ∧
      (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → δ / 2 ≤ ‖xStar s‖) ∧
      (∀ s : CountableTreeSeq n, ‖xStar s‖ ≤ 2) ∧
      (∀ s : CountableTreeSeq n,
        ‖∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)‖ ≤ 1) := by
  obtain ⟨w₀, hw₀⟩ := hne
  let S : ℕ → Set (WeakDual ℝ X) := fun k ↦
    szlenkIter ℝ δ (weakStarClosedUnitBall ℝ X) (k : Ordinal.{u})
  let P : WeakDual ℝ X → (ℕ → WeakDual ℝ X) → Prop := fun w z ↦
    (∀ m : ℕ, δ / 2 ≤ ‖WeakDual.toStrongDual (z m) - WeakDual.toStrongDual w‖) ∧
    (∀ v : X, Tendsto (fun m : ℕ ↦ (z m - w) v) atTop (𝓝 0))
  obtain ⟨y, xStar, hy_mem, hy_P, hx_child, hsum_eq⟩ :=
    exists_telescopic_tree_of_step WeakDual.toStrongDual S P n w₀ hw₀ fun k w hw ↦
      exists_weakStar_branch (szlenkIter_subset_ball δ (k : Ordinal.{u}))
        (by dsimp only [S] at hw; rwa [Nat.cast_succ, szlenkIter_add_one] at hw)
  have hy_norm : ∀ s : CountableTreeSeq n, ‖WeakDual.toStrongDual (y s)‖ ≤ 1 := fun s ↦
    mem_weakStarClosedUnitBall_iff.mp (szlenkIter_subset_ball δ _ (hy_mem s))
  refine ⟨xStar, isWeakStarNullTree_iff.mpr fun t ht v ↦ ?_, ?_, ?_,
    fun s ↦ by rw [hsum_eq s]; exact hy_norm s⟩
  · have hfun : (fun m : ℕ ↦ xStar (childTreeSeq t m ht) v) =
        (fun m : ℕ ↦ (y (childTreeSeq t m ht) - y t) v) := by
      ext m; rw [hx_child t m ht]; rfl
    rw [hfun]; exact (hy_P t ht).2 v
  · intro s hs
    obtain ⟨t, a, ht, rfl⟩ := exists_childTreeSeq_of_ne_root hs
    rw [hx_child t a ht]; exact (hy_P t ht).1 a
  · intro s
    by_cases hs : s = rootTreeSeq n
    · subst hs
      have h1 : xStar (rootTreeSeq n) = WeakDual.toStrongDual (y (rootTreeSeq n)) := by
        simpa using hsum_eq (rootTreeSeq n)
      rw [h1]; linarith [hy_norm (rootTreeSeq n)]
    · obtain ⟨t, a, ht, rfl⟩ := exists_childTreeSeq_of_ne_root hs
      rw [hx_child t a ht]
      linarith [norm_sub_le (WeakDual.toStrongDual (y (childTreeSeq t a ht)))
        (WeakDual.toStrongDual (y t)), hy_norm (childTreeSeq t a ht), hy_norm t]

/-- Quantitative scaled weak$^*$-null tree from `Sz(X) > ω`: choosing `δ = 3 / 4` and scaling by
`8 / 3` yields a bounded weak$^*$-null tree `(x^*_s)_{s ∈ T_n}` with `‖x^*_s‖ ≥ 1` for `s ≠ ∅`,
`‖x^*_s‖ ≤ 6` for all `s`, and `‖∑_{t ≤ s} x^*_t‖ ≤ 3` for all `s ∈ T_n`. -/
theorem exists_unitSeparated_weakStarNull_tree_of_omega_lt_szlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X) (n : ℕ) :
    ∃ xStar : CountableTreeSeq n → StrongDual ℝ X,
      IsWeakStarNullTree xStar ∧
      (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → 1 ≤ ‖xStar s‖) ∧
      (∀ s : CountableTreeSeq n, ‖xStar s‖ ≤ 6) ∧
      (∀ s : CountableTreeSeq n,
        ‖∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)‖ ≤ 3) := by
  have hω := szlenkIter_nonempty_of_omega_lt_szlenkIndex hSz (δ := 3 / 4)
    (by norm_num) (by norm_num)
  have hn := (szlenkIter_omega0_nonempty_iff_forall_nat (3 / 4)).mp hω n
  obtain ⟨zStar, hz_null, hz_sep, hz_bdd, hz_sum⟩ :=
    exists_weakStarNull_tree_of_szlenkIter_nonempty hn
  refine ⟨fun s ↦ (8 / 3 : ℝ) • zStar s, isWeakStarNullTree_iff.mpr fun t ht v ↦ ?_,
    fun s hs ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · change Tendsto (fun m ↦ (8 / 3 : ℝ) * zStar (childTreeSeq t m ht) v) atTop (𝓝 0)
    simpa using ((isWeakStarNullTree_iff.mp hz_null) t ht v).const_mul (8 / 3 : ℝ)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
    linarith [hz_sep s hs]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
    linarith [hz_bdd s]
  · rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
    linarith [hz_sum s]

private lemma partialSum_in_szlenkIter {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) {xStar : CountableTreeSeq n → StrongDual ℝ X}
    (hnull : IsWeakStarNullTree xStar)
    (hsep : ∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → ε ≤ ‖xStar s‖)
    (hmax : ∀ (s : CountableTreeSeq n), s.1.length = n →
      ‖xStar (rootTreeSeq n) + ∑ i : Fin n, xStar (truncTreeSeq s (i.1 + 1))‖ ≤ 1)
    (m : ℕ) :
    ∀ s : CountableTreeSeq n, s.1.length + m = n →
      StrongDual.toWeakDual (∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)) ∈
        szlenkIter ℝ (ε / 2) (weakStarClosedUnitBall ℝ X) (m : Ordinal.{u}) := by
  let S : CountableTreeSeq n → WeakDual ℝ X := fun s ↦
    StrongDual.toWeakDual (∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1))
  change ∀ s : CountableTreeSeq n, s.1.length + m = n →
    S s ∈ szlenkIter ℝ (ε / 2) (weakStarClosedUnitBall ℝ X) (m : Ordinal.{u})
  induction m with
  | zero =>
    intro s hs
    have hsn : s.1.length = n := by omega
    rw [Nat.cast_zero, szlenkIter_zero, mem_weakStarClosedUnitBall_iff]
    change ‖∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)‖ ≤ 1
    rw [sum_branch_eq_root_add xStar s hsn]; exact hmax s hsn
  | succ m ih =>
    intro s hs
    have hslt : s.1.length < n := by omega
    have hchild_mem : ∀ k : ℕ, S (childTreeSeq s k hslt) ∈
        szlenkIter ℝ (ε / 2) (weakStarClosedUnitBall ℝ X) (m : Ordinal.{u}) := fun k ↦
      ih (childTreeSeq s k hslt) (by simp; omega)
    have hchild_eq : ∀ k : ℕ, S (childTreeSeq s k hslt) =
        S s + StrongDual.toWeakDual (xStar (childTreeSeq s k hslt)) := by
      intro k; apply WeakDual.toStrongDual.injective; ext y
      change (∑ i : Fin ((childTreeSeq s k hslt).1.length + 1),
          xStar (truncTreeSeq (childTreeSeq s k hslt) i.1)) y =
        (∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)) y +
          xStar (childTreeSeq s k hslt) y
      rw [sum_trunc_child, add_apply]
    have htend : Tendsto (fun k : ℕ ↦ S (childTreeSeq s k hslt)) atTop (𝓝 (S s)) := by
      refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ X)
        (fun f g h ↦ ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun h y)).mpr fun y ↦ ?_
      have hfun : (fun k : ℕ ↦ (S (childTreeSeq s k hslt)) y) =
          (fun k : ℕ ↦ (S s) y + xStar (childTreeSeq s k hslt) y) := by
        ext k; rw [hchild_eq k]; rfl
      change Tendsto (fun k : ℕ ↦ (S (childTreeSeq s k hslt)) y) atTop (𝓝 ((S s) y))
      rw [hfun]
      simpa using (tendsto_const_nhds (x := (S s) y)).add
        ((isWeakStarNullTree_iff.mp hnull) s hslt y)
    have hSs_mem : S s ∈ szlenkIter ℝ (ε / 2) (weakStarClosedUnitBall ℝ X) (m : Ordinal.{u}) :=
      (isClosed_szlenkIter isCompact_weakStarClosedUnitBall.isClosed _).mem_of_tendsto htend
        (Eventually.of_forall hchild_mem)
    rw [Nat.cast_succ, szlenkIter_add_one, mem_szlenkDeriv_iff]
    refine ⟨hSs_mem, fun V hV ↦ ?_⟩
    obtain ⟨k, hkV⟩ := (htend.eventually hV).exists
    refine ⟨S (childTreeSeq s k hslt), ⟨hkV, hchild_mem k⟩, S s, ⟨mem_of_mem_nhds hV, hSs_mem⟩, ?_⟩
    have hdiff : WeakDual.toStrongDual (S (childTreeSeq s k hslt)) - WeakDual.toStrongDual (S s) =
        xStar (childTreeSeq s k hslt) := by
      ext y
      have hval := congrArg (fun w : WeakDual ℝ X ↦ w y) (hchild_eq k)
      change (S (childTreeSeq s k hslt)) y = (S s) y + xStar (childTreeSeq s k hslt) y at hval
      change (S (childTreeSeq s k hslt)) y - (S s) y = xStar (childTreeSeq s k hslt) y
      linarith
    rw [hdiff]; linarith [hsep (childTreeSeq s k hslt) (childTreeSeq_ne_root s k hslt)]

/-- **Lemma 2.1** (`L294–298`) of Perreau (`arXiv:2104.10494v1`): for a separable
Banach space `X`, `Sz(X) > ω` if and only if there exists `ε > 0` such that for every `n ≥ 1`,
`X^*` contains a weak$^*$-null tree `(x^*_s)_{s ∈ T_n}` with `‖x^*_∅‖ ≤ 1`, `‖x^*_s‖ ≥ ε` for
`s ≠ ∅`, and `‖x^*_∅ + ∑_{i=1}^n x^*_{s|_i}‖ ≤ 1` for all maximal `s ∈ T_n`. -/
theorem omega_lt_szlenkIndex_iff_exists_weakStarNull_tree
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X] :
    (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ xStar : CountableTreeSeq n → StrongDual ℝ X,
          IsWeakStarNullTree xStar ∧
          ‖xStar (rootTreeSeq n)‖ ≤ 1 ∧
          (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → ε ≤ ‖xStar s‖) ∧
          (∀ (s : CountableTreeSeq n) (_hs : s.1.length = n),
            ‖xStar (rootTreeSeq n) + ∑ i : Fin n, xStar (truncTreeSeq s (i.1 + 1))‖ ≤ 1) := by
  constructor
  · intro hSz
    obtain ⟨δ, hδ, hδ_ne⟩ := lt_szlenkIndex_iff.mp hSz
    refine ⟨δ / 2, by linarith, fun n _ ↦ ?_⟩
    obtain ⟨xStar, hnull, hsep, _, hsum⟩ := exists_weakStarNull_tree_of_szlenkIter_nonempty
      ((szlenkIter_omega0_nonempty_iff_forall_nat δ).mp hδ_ne n)
    refine ⟨xStar, hnull, by simpa using hsum (rootTreeSeq n), hsep, fun s hs ↦ ?_⟩
    rw [← sum_branch_eq_root_add xStar s hs]; exact hsum s
  · rintro ⟨ε, hε, htrees⟩
    rw [lt_szlenkIndex_iff]
    refine ⟨ε / 2, by linarith, (szlenkIter_omega0_nonempty_iff_forall_nat _).mpr fun n ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn; rw [Nat.cast_zero, szlenkIter_zero]
      exact ⟨0, by rw [mem_weakStarClosedUnitBall_iff]; simp⟩
    · obtain ⟨xStar, hnull, _, hsep, hmax⟩ := htrees n (Nat.pos_of_ne_zero hn)
      exact ⟨_, partialSum_in_szlenkIter hε hnull hsep hmax n (rootTreeSeq n) (by simp)⟩

private lemma exists_weak_branch {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeparableSpace (StrongDual ℝ X)] {δ : ℝ} {K : Set (WeakSpace ℝ X)}
    (hK_sub : K ⊆ weakClosedUnitBall ℝ X) {w : WeakSpace ℝ X}
    (hw : w ∈ weakSzlenkDeriv ℝ δ K) :
    ∃ z : ℕ → WeakSpace ℝ X,
      (∀ m : ℕ, z m ∈ K) ∧
      (∀ m : ℕ, δ / 2 ≤ ‖(toWeakSpace ℝ X).symm (z m) - (toWeakSpace ℝ X).symm w‖) ∧
      (∀ f : StrongDual ℝ X,
        Tendsto (fun m : ℕ ↦ f ((toWeakSpace ℝ X).symm (z m) - (toWeakSpace ℝ X).symm w))
          atTop (𝓝 0)) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ X)
  have hw_norm : ‖(toWeakSpace ℝ X).symm w‖ ≤ 1 :=
    mem_weakClosedUnitBall_iff.mp (hK_sub (mem_weakSzlenkDeriv_iff.mp hw).1)
  have hstep : ∀ m : ℕ, ∃ z ∈ K,
      (∀ i < m, |d i ((toWeakSpace ℝ X).symm z) - d i ((toWeakSpace ℝ X).symm w)| <
        ((m : ℝ) + 1)⁻¹) ∧
      δ / 2 ≤ ‖(toWeakSpace ℝ X).symm z - (toWeakSpace ℝ X).symm w‖ := fun m ↦ by
    let V : Set (WeakSpace ℝ X) :=
      ⋂ i ∈ Finset.range m,
        {u : WeakSpace ℝ X |
          |d i ((toWeakSpace ℝ X).symm u) - d i ((toWeakSpace ℝ X).symm w)| < ((m : ℝ) + 1)⁻¹}
    have hV_open : IsOpen V := isOpen_biInter_finset fun i _ ↦
      isOpen_lt ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip (d i)).sub
        continuous_const).abs continuous_const
    have hwV : w ∈ V := Set.mem_iInter₂.mpr fun i _ ↦ by
      change |d i ((toWeakSpace ℝ X).symm w) - d i ((toWeakSpace ℝ X).symm w)| < ((m : ℝ) + 1)⁻¹
      rw [sub_self, abs_zero]; positivity
    obtain ⟨u, ⟨huV, huK⟩, v, ⟨hvV, hvK⟩, hdist⟩ :=
      (mem_weakSzlenkDeriv_iff.mp hw).2 V (hV_open.mem_nhds hwV)
    have htri : δ < ‖(toWeakSpace ℝ X).symm u - (toWeakSpace ℝ X).symm w‖ +
        ‖(toWeakSpace ℝ X).symm v - (toWeakSpace ℝ X).symm w‖ := by
      calc δ < ‖(toWeakSpace ℝ X).symm u - (toWeakSpace ℝ X).symm v‖ := hdist
        _ = ‖((toWeakSpace ℝ X).symm u - (toWeakSpace ℝ X).symm w) -
              ((toWeakSpace ℝ X).symm v - (toWeakSpace ℝ X).symm w)‖ := by abel_nf
        _ ≤ ‖(toWeakSpace ℝ X).symm u - (toWeakSpace ℝ X).symm w‖ +
              ‖(toWeakSpace ℝ X).symm v - (toWeakSpace ℝ X).symm w‖ := norm_sub_le _ _
    by_cases hu : δ / 2 ≤ ‖(toWeakSpace ℝ X).symm u - (toWeakSpace ℝ X).symm w‖
    · exact ⟨u, huK, fun i hi ↦ Set.mem_iInter₂.mp huV i (Finset.mem_range.mpr hi), hu⟩
    · exact ⟨v, hvK, fun i hi ↦ Set.mem_iInter₂.mp hvV i (Finset.mem_range.mpr hi), by linarith⟩
  choose z hzK hzsmall hzsep using hstep
  refine ⟨z, hzK, hzsep, fun f ↦ Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (hd f) (η / 4) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  refine ⟨max (i + 1) N, fun m hm ↦ ?_⟩
  have hi_lt : i < m := lt_of_lt_of_le (Nat.lt_succ_self i) ((le_max_left _ _).trans hm)
  have hN_le : N ≤ m := (le_max_right _ _).trans hm
  let diff : X := (toWeakSpace ℝ X).symm (z m) - (toWeakSpace ℝ X).symm w
  have hdiff_norm : ‖diff‖ ≤ 2 := by
    have hzm : ‖(toWeakSpace ℝ X).symm (z m)‖ ≤ 1 :=
      mem_weakClosedUnitBall_iff.mp (hK_sub (hzK m))
    linarith [norm_sub_le ((toWeakSpace ℝ X).symm (z m)) ((toWeakSpace ℝ X).symm w)]
  have h1 : |(f - d i) diff| ≤ ‖f - d i‖ * 2 :=
    ((f - d i).le_opNorm diff).trans (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _))
  have h2 : ‖f - d i‖ < η / 4 := by simpa [dist_eq_norm] using hi
  have h3 : |d i diff| < ((m : ℝ) + 1)⁻¹ := by simpa [diff, map_sub] using hzsmall m i hi_lt
  have h4 : ((m : ℝ) + 1)⁻¹ < η / 2 := by
    rw [inv_lt_comm₀ (by positivity) (by positivity)]
    have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hN_le
    simpa [one_div, inv_div] using (by linarith : 2 / η < (m : ℝ) + 1)
  rw [Real.dist_eq, sub_zero, show f diff = (f - d i) diff + d i diff by simp]
  linarith [abs_add_le ((f - d i) diff) (d i diff)]

private lemma weakSzlenkIter_nat_subset_ball {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (δ : ℝ) (k : ℕ) :
    weakSzlenkIter ℝ δ (weakClosedUnitBall ℝ X) (k : Ordinal.{u}) ⊆ weakClosedUnitBall ℝ X := by
  induction k with
  | zero => simp [weakSzlenkIter_zero]
  | succ k ih =>
    rw [Nat.cast_succ, weakSzlenkIter_add_one]
    exact fun w hw ↦ ih (mem_weakSzlenkDeriv_iff.mp hw).1

/-- Weak-topology forward counterpart of Lemma 2.1: if `StrongDual ℝ X` is separable and
`weakSzlenkIndex ℝ X > ω`, then there exists `ε > 0` such that for every `n ≥ 1`, `X` contains
a weakly null tree `(x_s)_{s ∈ T_n}` with `‖x_∅‖ ≤ 1`, `‖x_s‖ ≥ ε` for `s ≠ ∅`, and
`‖x_∅ + ∑_{i=1}^n x_{s|_i}‖ ≤ 1` for all maximal `s ∈ T_n`. -/
theorem exists_weakNull_tree_of_omega_lt_weakSzlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)]
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < weakSzlenkIndex ℝ X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ x : CountableTreeSeq n → X,
        IsWeakNullTree x ∧
        ‖x (rootTreeSeq n)‖ ≤ 1 ∧
        (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → ε ≤ ‖x s‖) ∧
        (∀ (s : CountableTreeSeq n) (_hs : s.1.length = n),
          ‖x (rootTreeSeq n) + ∑ i : Fin n, x (truncTreeSeq s (i.1 + 1))‖ ≤ 1) := by
  obtain ⟨δ, hδ, ⟨w₀, hw₀_ω⟩⟩ := lt_weakSzlenkIndex_iff.mp hSz
  rw [weakSzlenkIter_limit ℝ δ _ Ordinal.isSuccLimit_omega0] at hw₀_ω
  refine ⟨δ / 2, by linarith, fun n _ ↦ ?_⟩
  let S : ℕ → Set (WeakSpace ℝ X) := fun k ↦
    weakSzlenkIter ℝ δ (weakClosedUnitBall ℝ X) (k : Ordinal.{u})
  let P : WeakSpace ℝ X → (ℕ → WeakSpace ℝ X) → Prop := fun w z ↦
    (∀ m : ℕ, δ / 2 ≤ ‖(toWeakSpace ℝ X).symm (z m) - (toWeakSpace ℝ X).symm w‖) ∧
    (∀ f : StrongDual ℝ X,
      Tendsto (fun m : ℕ ↦ f ((toWeakSpace ℝ X).symm (z m) - (toWeakSpace ℝ X).symm w))
        atTop (𝓝 0))
  have hw₀ : w₀ ∈ S n := Set.mem_iInter.mp hw₀_ω ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩
  obtain ⟨y, x, hy_mem, hy_P, hx_child, hsum_eq⟩ :=
    exists_telescopic_tree_of_step (toWeakSpace ℝ X).symm S P n w₀ hw₀ fun k w hw ↦
      exists_weak_branch (weakSzlenkIter_nat_subset_ball δ k)
        (by dsimp only [S] at hw; rwa [Nat.cast_succ, weakSzlenkIter_add_one] at hw)
  have hy_norm : ∀ s : CountableTreeSeq n, ‖(toWeakSpace ℝ X).symm (y s)‖ ≤ 1 := fun s ↦
    mem_weakClosedUnitBall_iff.mp (weakSzlenkIter_nat_subset_ball δ _ (hy_mem s))
  refine ⟨x, isWeakNullTree_iff.mpr fun t ht f ↦ ?_, ?_, ?_, fun s hs ↦ ?_⟩
  · have hfun : (fun m : ℕ ↦ f (x (childTreeSeq t m ht))) =
        (fun m : ℕ ↦ f ((toWeakSpace ℝ X).symm (y (childTreeSeq t m ht)) -
          (toWeakSpace ℝ X).symm (y t))) := by ext m; rw [hx_child t m ht]
    rw [hfun]; exact (hy_P t ht).2 f
  · have h1 : x (rootTreeSeq n) = (toWeakSpace ℝ X).symm (y (rootTreeSeq n)) := by
      simpa using hsum_eq (rootTreeSeq n)
    rw [h1]; exact hy_norm (rootTreeSeq n)
  · intro s hs
    obtain ⟨t, a, ht, rfl⟩ := exists_childTreeSeq_of_ne_root hs
    rw [hx_child t a ht]; exact (hy_P t ht).1 a
  · rw [← sum_branch_eq_root_add x s hs, hsum_eq s]; exact hy_norm s

/-! ### 3. Lemma 2.3: Mazur's Lemma -/

private lemma exists_unit_eval_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (hf : 0 < ‖f‖) {r : ℝ} (hr : r < ‖f‖) :
    ∃ x : E, ‖x‖ = 1 ∧ r < f x := by
  have hnot : ¬ ∀ x : E, ‖f x‖ ≤ max r 0 * ‖x‖ := fun hall ↦ by
    have hle := ContinuousLinearMap.opNorm_le_bound f (le_max_right r 0) hall
    rcases le_total r 0 with hr0 | hr0
    · rw [max_eq_right hr0] at hle; linarith
    · rw [max_eq_left hr0] at hle; linarith
  push Not at hnot; obtain ⟨y, hy⟩ := hnot
  have hy_pos : 0 < ‖y‖ := by
    by_contra h
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h) (norm_nonneg y))
    rw [hy0, map_zero, norm_zero, norm_zero, mul_zero] at hy
    exact lt_irrefl (0 : ℝ) hy
  let u : E := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, norm_inv, inv_mul_cancel₀ hy_pos.ne']
  have hfu : r < |f u| := by
    have h1 : r * ‖y‖ < |f y| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left r 0) hy_pos.le)
        (by simpa [Real.norm_eq_abs] using hy)
    have h2 : |f u| = ‖y‖⁻¹ * |f y| := by
      simp [u, map_smul, abs_mul, abs_of_pos (inv_pos.mpr hy_pos)]
    rw [h2, lt_inv_mul_iff₀ hy_pos]; linarith
  rcases le_total 0 (f u) with hpos | hneg
  · exact ⟨u, hu_norm, by rwa [abs_of_nonneg hpos] at hfu⟩
  · refine ⟨-u, by simpa using hu_norm, ?_⟩; rw [map_neg]; rwa [abs_of_nonpos hneg] at hfu

private lemma not_finiteDimensional_of_weakStarNull_norm_ge_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {xStar : ℕ → StrongDual ℝ X}
    (hnull : ∀ y : X, Tendsto (fun k ↦ xStar k y) atTop (𝓝 0))
    (hnorm : ∀ k : ℕ, 1 ≤ ‖xStar k‖) :
    ¬ FiniteDimensional ℝ X := by
  intro hfin
  let d := Module.finrank ℝ X
  let b : Module.Basis (Fin d) ℝ X := Module.finBasis ℝ X
  obtain ⟨M, hM_pos, hMl1⟩ := exists_l1_bound_of_linearIndependent b.linearIndependent
  have hsum : ∀ s : Finset (Fin d),
      Tendsto (fun k ↦ ∑ i ∈ s, |xStar k (b i)|) atTop (𝓝 0) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.sum_insert ha]; simpa using (hnull (b a)).abs.add ih
  have hlim : Tendsto (fun k ↦ M * ∑ i : Fin d, |xStar k (b i)|) atTop (𝓝 0) := by
    simpa using (hsum Finset.univ).const_mul M
  have hle : ∀ k : ℕ, ‖xStar k‖ ≤ M * ∑ i : Fin d, |xStar k (b i)| := fun k ↦ by
    refine ContinuousLinearMap.opNorm_le_bound (xStar k)
      (mul_nonneg hM_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) fun y ↦ ?_
    have hy_repr : y = ∑ i : Fin d, b.repr y i • b i := (b.sum_repr y).symm
    have hcoord_sum : ∑ i : Fin d, |b.repr y i| ≤ M * ‖y‖ := by
      simpa [← hy_repr] using hMl1 (fun i ↦ b.repr y i)
    calc ‖xStar k y‖ = |xStar k (∑ i : Fin d, b.repr y i • b i)| := by
            rw [← hy_repr, Real.norm_eq_abs]
      _ = |∑ i : Fin d, b.repr y i * xStar k (b i)| := by
            congr 1; rw [map_sum]; simp only [map_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin d, |b.repr y i * xStar k (b i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |b.repr y i| * |xStar k (b i)| :=
            Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin d, |b.repr y i| * (∑ j : Fin d, |xStar k (b j)|) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j ↦ |xStar k (b j)|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ i)) (abs_nonneg _)
      _ = (∑ i : Fin d, |b.repr y i|) * (∑ j : Fin d, |xStar k (b j)|) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (M * ‖y‖) * (∑ j : Fin d, |xStar k (b j)|) :=
            mul_le_mul_of_nonneg_right hcoord_sum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = M * (∑ j : Fin d, |xStar k (b j)|) * ‖y‖ := by ring
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  have h1 := hk k (le_refl k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg hM_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at h1
  linarith [hnorm k, hle k]

private lemma mem_span_of_ker_inter_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Finset (StrongDual ℝ X)) (g : StrongDual ℝ X)
    (hker : ∀ y : X, (∀ f ∈ F, f y = 0) → g y = 0) :
    g ∈ Submodule.span ℝ (F : Set (StrongDual ℝ X)) := by
  let eFin : Fin F.card ≃ F := F.equivFin.symm
  let f : Fin F.card → StrongDual ℝ X := fun i ↦ (eFin i).1
  let T : X →ₗ[ℝ] (Fin F.card → ℝ) :=
    { toFun := fun x i ↦ f i x
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp }
  have hkerT : LinearMap.ker T ≤ LinearMap.ker g.toLinearMap := fun y hy ↦ by
    rw [LinearMap.mem_ker] at hy ⊢
    refine hker y fun φ hφ ↦ ?_
    have hfi : f (eFin.symm ⟨φ, hφ⟩) = φ := congrArg Subtype.val (eFin.apply_symm_apply ⟨φ, hφ⟩)
    simpa [T, hfi] using congrFun hy (eFin.symm ⟨φ, hφ⟩)
  let r : LinearMap.range T →ₗ[ℝ] ℝ :=
    ((LinearMap.ker T).liftQ g.toLinearMap hkerT).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend r
  have hg_eq : g = ∑ i : Fin F.card, L (Pi.single i (1 : ℝ)) • f i := by
    ext x
    have hTx : T x = ∑ i : Fin F.card, f i x • Pi.single i (1 : ℝ) := by
      ext j; simp [T, Finset.sum_apply, Pi.single_apply]
    have hgx : g x = L (T x) := by
      have h1 : L (T x) = r ⟨T x, LinearMap.mem_range_self T x⟩ :=
        LinearMap.congr_fun hL ⟨T x, LinearMap.mem_range_self T x⟩
      rw [h1]; dsimp only [r, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [show T.quotKerEquivRange.symm ⟨T x, LinearMap.mem_range_self T x⟩ =
        Submodule.Quotient.mk x from T.quotKerEquivRange.injective (by simp)]; rfl
    rw [hgx, hTx, map_sum]
    simp only [map_smul, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hg_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (eFin i).2)

private lemma mazur_norm_restrict_eventually_gt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {uStar : ℕ → StrongDual ℝ X}
    (hnull : ∀ y : X, Tendsto (fun k ↦ uStar k y) atTop (𝓝 0))
    (hnorm : ∀ k : ℕ, ‖uStar k‖ = 1)
    (F : Finset (StrongDual ℝ X))
    (Y : Submodule ℝ X)
    (hY_iff : ∀ x : X, x ∈ Y ↔ ∀ f ∈ F, f x = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, 1 / 2 - η < ‖(uStar k).comp Y.subtypeL‖ := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ_le⟩ :=
    Filter.extraction_of_frequently_atTop (hnot.mono fun _ hk ↦ le_of_not_gt hk)
  have hv_ex : ∀ j : ℕ, ∃ v : StrongDual ℝ X,
      (∀ y : Y, v y = uStar (φ j) y) ∧ ‖v‖ = ‖(uStar (φ j)).comp Y.subtypeL‖ := fun j ↦
    exists_extension_norm_eq Y ((uStar (φ j)).comp Y.subtypeL)
  choose v hv_eq hv_norm using hv_ex
  let g : ℕ → StrongDual ℝ X := fun j ↦ uStar (φ j) - v j
  let W : Submodule ℝ (StrongDual ℝ X) := Submodule.span ℝ (F : Set (StrongDual ℝ X))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ F.finite_toSet
  have hg_mem : ∀ j : ℕ, g j ∈ W := fun j ↦
    mem_span_of_ker_inter_le F (g j) fun y hy ↦ by
      change uStar (φ j) y - v j y = 0
      rw [hv_eq j ⟨y, (hY_iff y).mpr hy⟩, sub_self]
  have hv_le : ∀ j : ℕ, ‖v j‖ ≤ 1 / 2 - η := fun j ↦ (hv_norm j).symm ▸ hφ_le j
  have hg_bdd : ∀ j : ℕ, (⟨g j, hg_mem j⟩ : W) ∈ closedBall (0 : W) (3 / 2) := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖uStar (φ j) - v j‖ ≤ 3 / 2
    linarith [norm_sub_le (uStar (φ j)) (v j), hnorm (φ j), hv_le j]
  obtain ⟨g₀, _, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closedBall (0 : W) (3 / 2)).tendsto_subseq hg_bdd
  have hg_tend : Tendsto (fun m : ℕ ↦ g (ψ m)) atTop (𝓝 (g₀ : StrongDual ℝ X)) :=
    (continuous_subtype_val.tendsto g₀).comp hψ_tend
  have hg₀_norm : ‖(g₀ : StrongDual ℝ X)‖ ≤ 1 / 2 - η := by
    refine ContinuousLinearMap.opNorm_le_bound (g₀ : StrongDual ℝ X)
      (le_trans (norm_nonneg (v 0)) (hv_le 0)) fun x ↦ ?_
    have hv_tend_x : Tendsto (fun m : ℕ ↦ v (ψ m) x) atTop (𝓝 (-(g₀ : StrongDual ℝ X) x)) := by
      have hu_x := (hnull x).comp (hφ_mono.comp hψ_mono).tendsto_atTop
      have hg_x := ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto _).comp hg_tend
      have hsub : (fun m : ℕ ↦ v (ψ m) x) = fun m ↦ uStar (φ (ψ m)) x - g (ψ m) x := by
        ext m; simp [g]
      rw [hsub]; simpa using hu_x.sub hg_x
    exact le_of_tendsto (by simpa [abs_neg] using hv_tend_x.abs) (Eventually.of_forall fun m ↦
      ((v (ψ m)).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hv_le (ψ m)) (norm_nonneg x)))
  have hcontra : (1 : ℝ) ≤ (1 / 2 - η) + ‖(g₀ : StrongDual ℝ X)‖ :=
    ge_of_tendsto (tendsto_const_nhds.add hg_tend.norm) (Eventually.of_forall fun m ↦ by
      have htri : ‖uStar (φ (ψ m))‖ ≤ ‖v (ψ m)‖ + ‖g (ψ m)‖ := by
        rw [show uStar (φ (ψ m)) = v (ψ m) + g (ψ m) by simp [g]]; exact norm_add_le _ _
      rw [hnorm (φ (ψ m))] at htri; linarith [hv_le (ψ m)])
  linarith

/-- **Lemma 2.3 (Mazur)** of Perreau (`arXiv:2104.10494v1`): given a weak$^*$-null sequence
`(x^*_k)` in `X^*` with `‖x^*_k‖ ≥ 1` and a finite subset `F ⊆ X^*`, there exists a normalized
sequence `(x_k)` in `⋂_{y^* ∈ F} ker y^*` such that for every `ε > 0`, eventually
`x^*_k(x_k) ≥ (1 / 2 - ε) * ‖x^*_k‖`, and consequently `liminf x^*_k(x_k) ≥ 1 / 2` in `EReal`. -/
theorem mazur_weakStarNull_kernel_lemma
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {xStar : ℕ → StrongDual ℝ X}
    (hnull : ∀ y : X, Tendsto (fun k ↦ xStar k y) atTop (𝓝 0))
    (hnorm : ∀ k : ℕ, 1 ≤ ‖xStar k‖)
    (F : Finset (StrongDual ℝ X)) :
    ∃ x : ℕ → X,
      (∀ k : ℕ, ‖x k‖ = 1) ∧
      (∀ k : ℕ, ∀ yStar ∈ F, yStar (x k) = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, (1 / 2 - ε) * ‖xStar k‖ ≤ xStar k (x k)) ∧
      ((1 / 2 : EReal) ≤ Filter.liminf (fun k ↦ (xStar k (x k) : EReal)) atTop) := by
  have hinf := not_finiteDimensional_of_weakStarNull_norm_ge_one hnull hnorm
  let eFin : Fin F.card ≃ F := F.equivFin.symm
  let f : Fin F.card → StrongDual ℝ X := fun i ↦ (eFin i).1
  let Y : Submodule ℝ X := AsymptoticConvexity.kerInterSubspace ℝ X f
  have hY_iff : ∀ x : X, x ∈ Y ↔ ∀ φ ∈ F, φ x = 0 := fun x ↦ by
    rw [AsymptoticConvexity.mem_kerInterSubspace_iff]
    refine ⟨fun h φ hφ ↦ ?_, fun h i ↦ h (f i) (eFin i).2⟩
    have hfi : f (eFin.symm ⟨φ, hφ⟩) = φ := congrArg Subtype.val (eFin.apply_symm_apply ⟨φ, hφ⟩)
    simpa [hfi] using h (eFin.symm ⟨φ, hφ⟩)
  obtain ⟨y₀, hy₀_norm⟩ := AsymptoticConvexity.exists_unit_mem_of_mem_cofSubspaces ℝ hinf
    (AsymptoticConvexity.kerInterSubspace_mem_cofSubspaces ℝ X f)
  let uStar : ℕ → StrongDual ℝ X := fun k ↦ ‖xStar k‖⁻¹ • xStar k
  have hu_norm : ∀ k : ℕ, ‖uStar k‖ = 1 := fun k ↦ by
    have hk_pos : 0 < ‖xStar k‖ := lt_of_lt_of_le zero_lt_one (hnorm k)
    simp [uStar, norm_smul, norm_inv, inv_mul_cancel₀ hk_pos.ne']
  have hu_null : ∀ y : X, Tendsto (fun k ↦ uStar k y) atTop (𝓝 0) := fun y ↦ by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using (hnull y).norm)
    have hk_pos : 0 < ‖xStar k‖ := lt_of_lt_of_le zero_lt_one (hnorm k)
    change |‖xStar k‖⁻¹ * xStar k y| ≤ |xStar k y|
    rw [abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (hnorm k))
  have hy_ex : ∀ k : ℕ, ∃ y : Y, ‖(y : X)‖ = 1 ∧
      ‖(uStar k).comp Y.subtypeL‖ - ((k : ℝ) + 1)⁻¹ ≤ uStar k y := fun k ↦ by
    by_cases hpos : 0 < ‖(uStar k).comp Y.subtypeL‖
    · have hlt : ‖(uStar k).comp Y.subtypeL‖ - ((k : ℝ) + 1)⁻¹ < ‖(uStar k).comp Y.subtypeL‖ := by
        have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
      obtain ⟨y, hy_norm, hy_gt⟩ := exists_unit_eval_gt ((uStar k).comp Y.subtypeL) hpos hlt
      exact ⟨y, hy_norm, hy_gt.le⟩
    · have hzero : ‖(uStar k).comp Y.subtypeL‖ = 0 :=
        le_antisymm (not_lt.mp hpos) (norm_nonneg _)
      have hval : uStar k y₀ = 0 := by
        change ((uStar k).comp Y.subtypeL) y₀ = 0; rw [norm_eq_zero.mp hzero]; simp
      refine ⟨y₀, hy₀_norm, ?_⟩
      rw [hzero, hval]
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
  choose y hy_norm hy_ge using hy_ex
  have hev_eps : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (1 / 2 - ε) * ‖xStar k‖ ≤ xStar k (y k : X) := fun ε hε ↦ by
    have h1 := mazur_norm_restrict_eventually_gt hu_null hu_norm F Y hY_iff (η := ε / 2)
      (by linarith)
    have h2 : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ < ε / 2 := by
      have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (by linarith)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by
        have h := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h⟩
    refine (h1.and h2).mono fun k ⟨hk1, hk2⟩ ↦ ?_
    have hk_pos : 0 < ‖xStar k‖ := lt_of_lt_of_le zero_lt_one (hnorm k)
    have hmul := mul_le_mul_of_nonneg_right (by linarith [hy_ge k] : 1 / 2 - ε ≤ uStar k (y k : X))
      hk_pos.le
    have hrew : uStar k (y k : X) * ‖xStar k‖ = xStar k (y k : X) := by
      change (‖xStar k‖⁻¹ * xStar k (y k : X)) * ‖xStar k‖ = xStar k (y k : X)
      field_simp [hk_pos.ne']
    rwa [hrew] at hmul
  refine ⟨fun k ↦ (y k : X), hy_norm, fun k φ hφ ↦ (hY_iff (y k : X)).mp (y k).2 φ hφ,
    hev_eps, le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_⟩
  induction a using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    have hr_lt : r < 1 / 2 := EReal.coe_lt_coe_iff.mp (by
      have hhalf : ((1 / 2 : ℝ) : EReal) = (1 / 2 : EReal) := by
        rw [one_div, one_div, EReal.coe_inv]; norm_cast
      rwa [hhalf])
    let ε : ℝ := 1 / 2 - r
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hev : ∀ᶠ k : ℕ in atTop, (r : EReal) ≤ (xStar k (y k : X) : EReal) := by
      refine (hev_eps (min (ε / 2) (1 / 4)) (lt_min (by linarith) (by norm_num))).mono fun k hk ↦ ?_
      have h1 : (1 / 2 - min (ε / 2) (1 / 4)) * 1 ≤
          (1 / 2 - min (ε / 2) (1 / 4)) * ‖xStar k‖ :=
        mul_le_mul_of_nonneg_left (hnorm k) (by linarith [min_le_right (ε / 2) (1 / 4)])
      have h2 : r ≤ 1 / 2 - min (ε / 2) (1 / 4) := by
        have := min_le_left (ε / 2) (1 / 4); dsimp only [ε] at *; linarith
      exact_mod_cast (by linarith : r ≤ xStar k (y k : X))
    exact Filter.le_liminf_of_le (by isBoundedDefault) hev
  | top => exact absurd ha (not_lt_of_ge le_top)

/-- Banach-space `ℝ`-valued `liminf` form of Mazur's Lemma 2.3 (`arXiv:2104.10494v1`, `L320–324`):
under `[CompleteSpace X]`, the Uniform Boundedness Principle ensures `x^*_k(x_k)` is bounded,
giving `1 / 2 ≤ Filter.liminf (fun k ↦ xStar k (x k)) atTop` in `ℝ`. -/
theorem mazur_weakStarNull_kernel_lemma_of_completeSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {xStar : ℕ → StrongDual ℝ X}
    (hnull : ∀ y : X, Tendsto (fun k ↦ xStar k y) atTop (𝓝 0))
    (hnorm : ∀ k : ℕ, 1 ≤ ‖xStar k‖)
    (F : Finset (StrongDual ℝ X)) :
    ∃ x : ℕ → X,
      (∀ k : ℕ, ‖x k‖ = 1) ∧
      (∀ k : ℕ, ∀ yStar ∈ F, yStar (x k) = 0) ∧
      (1 / 2 : ℝ) ≤ Filter.liminf (fun k ↦ xStar k (x k)) atTop := by
  obtain ⟨x, hx_norm, hx_ker, hx_eps, _⟩ := mazur_weakStarNull_kernel_lemma hnull hnorm F
  obtain ⟨M, hM⟩ := banach_steinhaus (g := xStar) fun y ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hnull y) 1 zero_lt_one
    let B : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k ↦ |xStar k y|)
    refine ⟨B, fun k ↦ ?_⟩
    by_cases hk : N ≤ k
    · have hlt := hN k hk; rw [Real.dist_eq, sub_zero] at hlt
      exact le_trans (by simpa [Real.norm_eq_abs] using hlt.le) (le_max_left _ _)
    · have hle : |xStar k y| ≤
          (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun j ↦ |xStar j y|) :=
        Finset.le_sup' (fun j ↦ |xStar j y|) (Finset.mem_range.mpr (by omega))
      exact le_trans (by simpa [Real.norm_eq_abs] using hle) (le_max_right _ _)
  refine ⟨x, hx_norm, hx_ker, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ xStar k (x k)) := by
    refine ⟨M, fun b hb ↦ ?_⟩
    obtain ⟨k, hk⟩ := (Filter.eventually_map.mp hb).exists
    have hle : xStar k (x k) ≤ M :=
      (le_abs_self _).trans
        (((xStar k).le_opNorm (x k)).trans (by rw [hx_norm k, mul_one]; exact hM k))
    linarith
  have h1 : 1 / 2 - ε ≤ Filter.liminf (fun k ↦ xStar k (x k)) atTop := by
    refine Filter.le_liminf_of_le hcobdd ?_
    refine (hx_eps (min ε (1 / 4)) (lt_min hε (by norm_num))).mono fun k hk ↦ ?_
    have : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have : 1 / 2 - min ε (1 / 4) ≤ (1 / 2 - min ε (1 / 4)) * ‖xStar k‖ := by nlinarith [hnorm k]
    linarith [min_le_left ε (1 / 4)]
  linarith

/-! ### 4. Propositions 2.2 and 2.4: Almost Biorthogonal Trees -/

/-- If `StrongDual ℝ X` is separable, then `X` is separable. -/
theorem separableSpace_of_separableSpace_strongDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)] :
    SeparableSpace X := by
  obtain ⟨f, hf_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ X)
  have hx_ex : ∀ k : ℕ, ∃ x : X, ‖x‖ ≤ 1 ∧ (1 / 2) * ‖f k‖ ≤ f k x := fun k ↦ by
    by_cases h0 : f k = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · have hpos : 0 < ‖f k‖ := norm_pos_iff.mpr h0
      obtain ⟨x, hx1, hxgt⟩ := exists_unit_eval_gt (f k) hpos (r := (1 / 2) * ‖f k‖) (by linarith)
      exact ⟨x, hx1.le, hxgt.le⟩
  choose x hx_norm hx_eval using hx_ex
  let S : Submodule ℝ X := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hS_top : S = ⊤ := by
    by_contra hne
    have hne' : ∃ v : X, v ∉ S := by
      by_contra hall; push Not at hall; exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨v, hv⟩ := hne'
    obtain ⟨g, u, hgv, hgS⟩ := geometric_hahn_banach_point_closed S.convex
      (Submodule.span ℝ (Set.range x)).isClosed_topologicalClosure hv
    have hg_zero_S : ∀ b ∈ S, g b = 0 := fun b hb ↦ by
      by_contra hgb
      have hbad := hgS (((u - 1) / g b) • b) (S.smul_mem _ hb)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hgb] at hbad; linarith
    have hu0 : u < 0 := by simpa using hgS 0 S.zero_mem
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hgv; linarith
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hf_dense g) (‖g‖ / 4) (by linarith)
    have hk' : ‖g - f k‖ < ‖g‖ / 4 := by simpa [dist_eq_norm] using hk
    have hfk_ge : (3 / 4) * ‖g‖ < ‖f k‖ := by linarith [norm_sub_norm_le g (f k)]
    have hgxk : g (x k) = 0 := hg_zero_S (x k)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self k)))
    have hfk_le : f k (x k) ≤ ‖g - f k‖ := by
      calc f k (x k) = -(g - f k) (x k) := by simp [hgxk]
        _ ≤ |(g - f k) (x k)| := neg_le_abs _
        _ ≤ ‖g - f k‖ * ‖x k‖ := (g - f k).le_opNorm (x k)
        _ ≤ ‖g - f k‖ * 1 := mul_le_mul_of_nonneg_left (hx_norm k) (norm_nonneg _)
        _ = ‖g - f k‖ := mul_one _
    linarith [hx_eval k]
  let qmap : List (ℕ × ℚ) → X := fun l ↦ (l.map fun p ↦ (p.2 : ℝ) • x p.1).sum
  refine ⟨⟨Set.range qmap, Set.countable_range qmap, Metric.dense_iff.mpr fun v r hr ↦ ?_⟩⟩
  obtain ⟨w, hw_span, hvw⟩ := Metric.mem_closure_iff.mp (hS_top ▸ trivial : v ∈ S) (r / 2)
    (by linarith)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw_span
  let N : ℕ := c.support.card + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let η : ℝ := r / (2 * (N : ℝ))
  have hη_pos : 0 < η := by positivity
  have hq_ex : ∀ k : ℕ, ∃ q : ℚ, |(q : ℝ) - c k| < η := fun k ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c k - η < c k + η by linarith)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq_ex
  let l : List (ℕ × ℚ) := c.support.toList.map fun k ↦ (k, q k)
  refine ⟨qmap l, ?_, ⟨l, rfl⟩⟩
  have hsum_l : qmap l = ∑ k ∈ c.support, (q k : ℝ) • x k := by
    simp only [qmap, l, List.map_map, Function.comp_def]
    change ((c.support.toList.map fun k ↦ (q k : ℝ) • x k : List X) : Multiset X).sum = _
    rw [← Multiset.map_coe, Finset.coe_toList]; rfl
  have hdist_wq : dist (c.sum fun k a ↦ a • x k) (qmap l) < r / 2 := by
    rw [dist_eq_norm, show (c.sum fun k a ↦ a • x k) = ∑ k ∈ c.support, c k • x k from rfl,
      hsum_l, ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ c.support, (c k • x k - (q k : ℝ) • x k)‖
        ≤ ∑ k ∈ c.support, ‖c k • x k - (q k : ℝ) • x k‖ := norm_sum_le _ _
      _ = ∑ k ∈ c.support, |(q k : ℝ) - c k| * ‖x k‖ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ ∑ k ∈ c.support, η * 1 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (hq k).le (hx_norm k) (norm_nonneg _) hη_pos.le
      _ = (c.support.card : ℝ) * η := by simp
      _ < (N : ℝ) * η := mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) hη_pos
      _ = r / 2 := by dsimp only [η]; field_simp [hN_pos.ne']
  rw [Metric.mem_ball]
  calc dist (qmap l) v
      ≤ dist (qmap l) (c.sum fun k a ↦ a • x k) + dist (c.sum fun k a ↦ a • x k) v :=
        dist_triangle _ _ _
    _ = dist (c.sum fun k a ↦ a • x k) (qmap l) + dist v (c.sum fun k a ↦ a • x k) := by
        rw [dist_comm (qmap l), dist_comm _ v]
    _ < r / 2 + r / 2 := add_lt_add hdist_wq hvw
    _ = r := by ring

/-! #### Sibling-Monotone Compatible Tree Ordering -/

private def listCode (W : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: r => a + 1 + (W + 2) * listCode W r

private lemma listCode_lt (W : ℕ) : ∀ l : List ℕ, (∀ a ∈ l, a ≤ W) →
    listCode W l < (W + 2) ^ l.length
  | [], _ => by simp [listCode]
  | a :: r, h => by
    have ha : a ≤ W := h a List.mem_cons_self
    have hr := listCode_lt W r fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    simp only [listCode, List.length_cons, pow_succ']
    have h2 : (W + 2) * (listCode W r + 1) ≤ (W + 2) * (W + 2) ^ r.length :=
      Nat.mul_le_mul_left (W + 2) hr
    nlinarith

private lemma listCode_inj (W : ℕ) : ∀ {l₁ l₂ : List ℕ},
    (∀ a ∈ l₁, a ≤ W) → (∀ a ∈ l₂, a ≤ W) → listCode W l₁ = listCode W l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], a :: r, _, _, h => by simp [listCode] at h; omega
  | a :: r, [], _, _, h => by simp [listCode] at h
  | a :: r, b :: s, h₁, h₂, h => by
    have ha : a ≤ W := h₁ a List.mem_cons_self
    have hb : b ≤ W := h₂ b List.mem_cons_self
    simp only [listCode] at h
    have hmod := congrArg (fun m ↦ m % (W + 2)) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : a + 1 < W + 2),
      Nat.mod_eq_of_lt (by omega : b + 1 < W + 2)] at hmod
    have hab : a = b := by omega
    subst hab
    have hq : listCode W r = listCode W s :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < W + 2) (by omega)
    rw [listCode_inj W (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)) hq]

private lemma exists_siblingMonotone_compatibleOrder {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : ℕ ≃ CountableTreeSeq n,
      σ 0 = rootTreeSeq n ∧
      IsCompatibleTreeOrder σ ∧
      ∀ (p : CountableTreeSeq n) (hp : p.1.length < n) {m₁ m₂ : ℕ}, m₁ < m₂ →
        σ.symm (childTreeSeq p m₁ hp) < σ.symm (childTreeSeq p m₂ hp) := by
  let w : CountableTreeSeq n → ℕ := fun s ↦ s.1.length + s.1.sum
  let code : CountableTreeSeq n → ℕ := fun s ↦
    (∑ k ∈ Finset.range (w s), (k + 2) ^ n) + listCode (w s) s.1
  have hmem_le : ∀ (s : CountableTreeSeq n) (a : ℕ), a ∈ s.1 → a ≤ w s := fun s a ha ↦ by
    have : a ≤ s.1.sum := List.le_sum_of_mem ha; dsimp only [w]; omega
  have hcode_lt_of_w_lt : ∀ {a b : CountableTreeSeq n}, w a < w b → code a < code b := by
    intro a b hab
    have hlc : listCode (w a) a.1 < (w a + 2) ^ n :=
      lt_of_lt_of_le (listCode_lt (w a) a.1 (hmem_le a)) (Nat.pow_le_pow_right (by omega) a.2)
    have hsum_le : ∑ k ∈ Finset.range (w a + 1), (k + 2) ^ n ≤
        ∑ k ∈ Finset.range (w b), (k + 2) ^ n :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hab))
    have hsum_succ : ∑ k ∈ Finset.range (w a + 1), (k + 2) ^ n =
        (∑ k ∈ Finset.range (w a), (k + 2) ^ n) + (w a + 2) ^ n := Finset.sum_range_succ _ _
    dsimp only [code]; omega
  have hcode_inj : Function.Injective code := fun a b hab ↦ by
    rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
    · exact absurd hab (ne_of_lt (hcode_lt_of_w_lt hlt))
    · dsimp only [code] at hab; rw [heq] at hab
      exact Subtype.ext (listCode_inj (w b) (fun x hx ↦ heq ▸ hmem_le a x hx) (hmem_le b)
        (Nat.add_left_cancel hab))
    · exact absurd hab (ne_of_gt (hcode_lt_of_w_lt hgt))
  have hinf : Infinite (CountableTreeSeq n) :=
    Infinite.of_injective (fun k : ℕ ↦ (⟨[k], by simpa using hn⟩ : CountableTreeSeq n))
      fun _ _ h ↦ by simpa using congrArg Subtype.val h
  have : Infinite (Set.range code) := (Set.infinite_range_of_injective hcode_inj).to_subtype
  let isoNat : ℕ ≃o Set.range code := Nat.Subtype.orderIsoOfNat (Set.range code)
  let eqvRange : CountableTreeSeq n ≃ Set.range code := Equiv.ofInjective code hcode_inj
  let σ : ℕ ≃ CountableTreeSeq n := isoNat.toEquiv.trans eqvRange.symm
  have hσ_lt : ∀ {a b : CountableTreeSeq n}, w a < w b → σ.symm a < σ.symm b := fun {a b} hab ↦
    isoNat.symm.strictMono (show (eqvRange a : ℕ) < (eqvRange b : ℕ) from hcode_lt_of_w_lt hab)
  have hσ0 : σ 0 = rootTreeSeq n := by
    have hsymm0 : σ.symm (rootTreeSeq n) = 0 := by
      by_contra hne
      have hne_root : σ 0 ≠ rootTreeSeq n := fun h ↦ hne (by simp [← h])
      have hlen_pos : 1 ≤ (σ 0).1.length :=
        List.length_pos_of_ne_nil fun h ↦ hne_root (Subtype.ext (by simp [h]))
      have hw_lt : w (rootTreeSeq n) < w (σ 0) := by
        dsimp only [w]; simp only [val_rootTreeSeq, List.length_nil, List.sum_nil, add_zero]; omega
      have hlt := hσ_lt hw_lt; simp at hlt
    rw [← hsymm0, σ.apply_symm_apply]
  refine ⟨σ, hσ0, isCompatibleTreeOrder_iff_symm_lt.mpr fun s t hst ↦ ?_, fun p hp m₁ m₂ hm ↦ ?_⟩
  · rcases isTreeStrictAncestor_iff_prefix_and_length_lt.mp hst with ⟨⟨u, hu⟩, hlt⟩
    have hsum : s.1.sum ≤ t.1.sum := by rw [← hu, List.sum_append]; exact Nat.le_add_right _ _
    exact hσ_lt (by dsimp only [w]; omega)
  · exact hσ_lt (by simp [w, val_childTreeSeq]; omega)

/-! #### Unified BKL Construction -/

private structure BKLState (n : ℕ) (X : Type u) [NormedAddCommGroup X]
    (σ : ℕ ≃ CountableTreeSeq n) (i : ℕ) where
  node : CountableTreeSeq n
  vec : X
  length_eq : node.1.length = (σ i).1.length
  norm_eq : ‖vec‖ = 1

private lemma bkl_unified_construction {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {zStar : CountableTreeSeq n → StrongDual ℝ X}
    (hz_null : IsWeakStarNullTree zStar)
    (hz_sep : ∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → 1 ≤ ‖zStar s‖)
    (hz_bdd : ∀ s : CountableTreeSeq n, ‖zStar s‖ ≤ 6)
    (hz_sum : ∀ s : CountableTreeSeq n,
      ‖∑ i : Fin (s.1.length + 1), zStar (truncTreeSeq s i.1)‖ ≤ 3)
    (yStar : ℕ → StrongDual ℝ X) :
    ∃ (xStar : CountableTreeSeq n → StrongDual ℝ X) (x : CountableTreeSeq n → X),
      IsWeakStarNullTree xStar ∧
      (∀ s : CountableTreeSeq n, ‖xStar s‖ ≤ 6) ∧
      (∀ s : CountableTreeSeq n, ‖x s‖ = 1) ∧
      (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → 1 ≤ ‖xStar s‖) ∧
      (∀ s : CountableTreeSeq n,
        ‖∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)‖ ≤ 3) ∧
      (∀ s : CountableTreeSeq n, (1 / 3) * ‖xStar s‖ ≤ xStar s (x s)) ∧
      (∀ s t : CountableTreeSeq n, s ≠ t → |xStar s (x t)| ≤ δ) ∧
      (∀ (p : CountableTreeSeq n) (hp : p.1.length < n) (k r : ℕ),
        r < k → yStar r (x (childTreeSeq p k hp)) = 0) := by
  classical
  obtain ⟨σ, hσ0, hσ_compat, hσ_sib⟩ := exists_siblingMonotone_compatibleOrder hn
  have hσ_pos_len : ∀ {i : ℕ}, 0 < i → 0 < (σ i).1.length := fun {i} hi ↦
    List.length_pos_of_ne_nil fun h ↦ by
      have hne : σ i ≠ rootTreeSeq n := fun hr ↦ by
        have := σ.injective (hr.trans hσ0.symm); omega
      exact hne (Subtype.ext (by simp [h]))
  have hσ_child_pos : ∀ (s : CountableTreeSeq n) (hs : s.1.length < n) (k : ℕ),
      0 < σ.symm (childTreeSeq s k hs) := fun s hs k ↦ by
    by_contra h0
    have h1 := σ.apply_symm_apply (childTreeSeq s k hs)
    rw [show σ.symm (childTreeSeq s k hs) = 0 by omega, hσ0] at h1
    exact childTreeSeq_ne_root s k hs h1.symm
  have hX_unit : ∃ u : X, ‖u‖ = 1 := by
    have hge := hz_sep _ (childTreeSeq_ne_root (rootTreeSeq n) 0 (by simpa using hn))
    obtain ⟨u, hu1, _⟩ := exists_unit_eval_gt
      (zStar (childTreeSeq (rootTreeSeq n) 0 (by simpa using hn))) (by linarith) (r := 0)
      (by linarith)
    exact ⟨u, hu1⟩
  have hroot_ex : ∃ x₀ : X, ‖x₀‖ = 1 ∧
      (1 / 3) * ‖zStar (rootTreeSeq n)‖ ≤ zStar (rootTreeSeq n) x₀ := by
    by_cases h0 : zStar (rootTreeSeq n) = 0
    · obtain ⟨u, hu1⟩ := hX_unit; exact ⟨u, hu1, by simp [h0]⟩
    · have hpos : 0 < ‖zStar (rootTreeSeq n)‖ := norm_pos_iff.mpr h0
      obtain ⟨u, hu1, hugt⟩ := exists_unit_eval_gt (zStar (rootTreeSeq n)) hpos
        (r := (1 / 3) * ‖zStar (rootTreeSeq n)‖) (by linarith)
      exact ⟨u, hu1, hugt.le⟩
  obtain ⟨x₀, hx₀_norm, hx₀_eval⟩ := hroot_ex
  have hparent_lt : ∀ i : ℕ, 0 < i →
      σ.symm (truncTreeSeq (σ i) ((σ i).1.length - 1)) < i := fun i hi ↦ by
    have hlen_pos := hσ_pos_len hi
    have hanc : IsTreeStrictAncestor (truncTreeSeq (σ i) ((σ i).1.length - 1)) (σ i) := by
      rw [isTreeStrictAncestor_iff_prefix_and_length_lt]
      refine ⟨by rw [val_truncTreeSeq]; exact List.take_prefix _ _, ?_⟩
      simp only [val_truncTreeSeq, List.length_take]; omega
    simpa using (isCompatibleTreeOrder_iff_symm_lt.mp hσ_compat) hanc
  let StepPred (i : ℕ) (prev : ∀ j < i, BKLState n X σ j) (st : BKLState n X σ i) : Prop :=
    ((1 / 3) * ‖zStar st.node‖ ≤ zStar st.node st.vec) ∧
    (i = 0 → st.node = rootTreeSeq n) ∧
    (∀ hi : 0 < i,
      let p := truncTreeSeq (σ i) ((σ i).1.length - 1)
      let i₀ := σ.symm p
      have hi₀ : i₀ < i := hparent_lt i hi
      have hlen_lt : (prev i₀ hi₀).node.1.length < n := by
        rw [(prev i₀ hi₀).length_eq, σ.apply_symm_apply]
        have := hσ_pos_len hi; have := (σ i).2
        simp only [p, val_truncTreeSeq, List.length_take]; omega
      ∃ m' : ℕ,
        st.node = childTreeSeq (prev i₀ hi₀).node m' hlen_lt ∧
        (∀ (j : ℕ) (hj : j < i), (prev j hj).node.1.getLastD 0 < m') ∧
        (∀ (j : ℕ) (hj : j < i), |zStar st.node (prev j hj).vec| ≤ δ) ∧
        (∀ (j : ℕ) (hj : j < i), zStar (prev j hj).node st.vec = 0) ∧
        (∀ r < (σ i).1.getLastD 0, yStar r st.vec = 0))
  have hstep_ex : ∀ (i : ℕ) (prev : ∀ j < i, BKLState n X σ j), ∃ st, StepPred i prev st := by
    intro i prev
    by_cases hi : i = 0
    · exact ⟨⟨rootTreeSeq n, x₀, by rw [hi, hσ0], hx₀_norm⟩, hx₀_eval, fun _ ↦ rfl,
        fun hpos ↦ absurd hi (ne_of_gt hpos)⟩
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi
      let p := truncTreeSeq (σ i) ((σ i).1.length - 1)
      let i₀ := σ.symm p
      have hi₀ : i₀ < i := hparent_lt i hi_pos
      have hlen_pos : 0 < (σ i).1.length := hσ_pos_len hi_pos
      have hp_len : p.1.length = (σ i).1.length - 1 := by
        simp only [p, val_truncTreeSeq, List.length_take]; omega
      have hlen_lt : (prev i₀ hi₀).node.1.length < n := by
        rw [(prev i₀ hi₀).length_eq, σ.apply_symm_apply, hp_len]
        have := (σ i).2; omega
      let parentNode := (prev i₀ hi₀).node
      let seqStar : ℕ → StrongDual ℝ X := fun k ↦ zStar (childTreeSeq parentNode k hlen_lt)
      have hseq_null : ∀ y : X, Tendsto (fun k ↦ seqStar k y) atTop (𝓝 0) :=
        (isWeakStarNullTree_iff.mp hz_null) parentNode hlen_lt
      have hseq_norm : ∀ k : ℕ, 1 ≤ ‖seqStar k‖ := fun k ↦
        hz_sep _ (childTreeSeq_ne_root parentNode k hlen_lt)
      let F : Finset (StrongDual ℝ X) :=
        (Finset.univ.image (fun j : Fin i ↦ zStar (prev j.1 j.2).node)) ∪
          ((Finset.range ((σ i).1.getLastD 0)).image yStar)
      obtain ⟨w, hw_norm, hw_ker, hw_eps, _⟩ :=
        mazur_weakStarNull_kernel_lemma hseq_null hseq_norm F
      have hev_eval : ∀ᶠ k in atTop, (1 / 3) * ‖seqStar k‖ ≤ seqStar k (w k) :=
        (hw_eps (1 / 6) (by norm_num)).mono fun k hk ↦ by linarith
      let M₀ : ℕ := Finset.univ.sup (fun j : Fin i ↦ (prev j.1 j.2).node.1.getLastD 0)
      have hev_small : ∀ᶠ k in atTop, ∀ j : Fin i, |seqStar k (prev j.1 j.2).vec| ≤ δ := by
        refine Filter.eventually_all.mpr fun j ↦ ?_
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hseq_null (prev j.1 j.2).vec) δ hδ
        exact eventually_atTop.mpr ⟨K, fun k hk ↦ by
          have := hK k hk; rw [Real.dist_eq, sub_zero] at this; exact this.le⟩
      obtain ⟨m', hm'_eval, hm'_gt, hm'_small⟩ :=
        (hev_eval.and ((eventually_gt_atTop M₀).and hev_small)).exists
      let node' : CountableTreeSeq n := childTreeSeq parentNode m' hlen_lt
      have hnode'_len : node'.1.length = (σ i).1.length := by
        calc node'.1.length = parentNode.1.length + 1 := by simp [node']
          _ = (σ i₀).1.length + 1 := by rw [(prev i₀ hi₀).length_eq]
          _ = p.1.length + 1 := by rw [σ.apply_symm_apply]
          _ = (σ i).1.length := by omega
      refine ⟨⟨node', w m', hnode'_len, hw_norm m'⟩, hm'_eval, fun h0 ↦ absurd h0 hi, fun _ ↦ ?_⟩
      refine ⟨m', rfl, fun j hj ↦ lt_of_le_of_lt
          (Finset.le_sup (f := fun t : Fin i ↦ (prev t.1 t.2).node.1.getLastD 0)
            (Finset.mem_univ ⟨j, hj⟩)) hm'_gt,
        fun j hj ↦ hm'_small ⟨j, hj⟩,
        fun j hj ↦ hw_ker m' (zStar (prev j hj).node)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)),
        fun r hr ↦ hw_ker m' (yStar r)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩))⟩
  let build : ∀ i : ℕ, BKLState n X σ i :=
    Nat.strongRec fun i prev ↦ (hstep_ex i prev).choose
  have hbuild_spec : ∀ i : ℕ, StepPred i (fun j _ ↦ build j) (build i) := fun i ↦ by
    have heq : build i = (hstep_ex i fun j _ ↦ build j).choose := Nat.strongRec_eq _ i
    rw [heq]; exact (hstep_ex i fun j _ ↦ build j).choose_spec
  let φ : FullSubtreeEmb n Set.univ :=
    { toFun := fun s ↦ (build (σ.symm s)).node
      mem_range' := fun _ ↦ trivial
      length_eq := fun s ↦ by rw [(build (σ.symm s)).length_eq, σ.apply_symm_apply]
      map_root := by
        have h0 : σ.symm (rootTreeSeq n) = 0 := σ.injective (by simp [hσ0])
        rw [h0]; exact (hbuild_spec 0).2.1 rfl
      childIdx := fun s hs k ↦ (build (σ.symm (childTreeSeq s k hs))).node.1.getLastD 0
      strictMono_childIdx := fun s hs k₁ k₂ hk ↦ by
        let j := σ.symm (childTreeSeq s k₁ hs)
        let i := σ.symm (childTreeSeq s k₂ hs)
        have hji : j < i := hσ_sib s hs hk
        obtain ⟨m', hm'_eq, hm'_gt, _, _, _⟩ :=
          (hbuild_spec i).2.2 (lt_of_le_of_lt (Nat.zero_le _) hji)
        have hlast : (build i).node.1.getLastD 0 = m' := by
          rw [hm'_eq, val_childTreeSeq, List.getLastD_concat]
        dsimp only
        rw [show (build (σ.symm (childTreeSeq s k₂ hs))).node.1.getLastD 0 = m' from hlast]
        exact hm'_gt j hji
      map_child := fun s hs k ↦ by
        let i := σ.symm (childTreeSeq s k hs)
        obtain ⟨m', hm'_eq, _, _, _, _⟩ := (hbuild_spec i).2.2 (hσ_child_pos s hs k)
        have hlast : (build i).node.1.getLastD 0 = m' := by
          rw [hm'_eq, val_childTreeSeq, List.getLastD_concat]
        have hp_eq : truncTreeSeq (σ i) ((σ i).1.length - 1) = s := by
          rw [show σ i = childTreeSeq s k hs from σ.apply_symm_apply _]
          ext; simp [val_childTreeSeq]
        apply Subtype.ext
        have hnode := congrArg Subtype.val hm'_eq
        dsimp only at hnode
        rw [val_childTreeSeq, hp_eq] at hnode
        rw [val_childTreeSeq,
          show (build (σ.symm (childTreeSeq s k hs))).node.1.getLastD 0 = m' from hlast]
        exact hnode }
  let xStar : CountableTreeSeq n → StrongDual ℝ X := fun s ↦ zStar (φ.toFun s)
  let xTree : CountableTreeSeq n → X := fun s ↦ (build (σ.symm s)).vec
  refine ⟨xStar, xTree, φ.isWeakStarNullTree_comp hz_null, fun s ↦ hz_bdd (φ.toFun s),
    fun s ↦ (build (σ.symm s)).norm_eq, ?_, ?_, fun s ↦ (hbuild_spec (σ.symm s)).1, ?_, ?_⟩
  · intro s hs
    exact hz_sep (φ.toFun s) fun hroot ↦ hs (φ.injective (hroot.trans φ.map_root.symm))
  · intro s
    have hlen : (φ.toFun s).1.length = s.1.length := φ.length_eq s
    have hsum_eq : ∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1) =
        ∑ i : Fin ((φ.toFun s).1.length + 1), zStar (truncTreeSeq (φ.toFun s) i.1) :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ by simp [xStar, φ.map_trunc]
    rw [hsum_eq]; exact hz_sum (φ.toFun s)
  · intro s t hst
    have hne : σ.symm s ≠ σ.symm t := fun h ↦ hst (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨_, _, _, _, hzero, _⟩ :=
        (hbuild_spec (σ.symm t)).2.2 (lt_of_le_of_lt (Nat.zero_le _) hlt)
      have h0 : xStar s (xTree t) = 0 := hzero (σ.symm s) hlt
      rw [h0, abs_zero]; exact hδ.le
    · obtain ⟨_, _, _, hsmall, _, _⟩ :=
        (hbuild_spec (σ.symm s)).2.2 (lt_of_le_of_lt (Nat.zero_le _) hgt)
      exact hsmall (σ.symm t) hgt
  · intro p hp k r hr
    let i := σ.symm (childTreeSeq p k hp)
    obtain ⟨_, _, _, _, _, hy⟩ := (hbuild_spec i).2.2 (hσ_child_pos p hp k)
    have hlast : (σ i).1.getLastD 0 = k := by
      rw [show σ i = childTreeSeq p k hp from σ.apply_symm_apply _, val_childTreeSeq,
        List.getLastD_concat]
    exact hy r (hlast.symm ▸ hr)

/-- **Proposition 2.2** (`L303–316`) of Perreau (`arXiv:2104.10494v1`): if `X` is a
separable Banach space with `Sz(X) > ω`, then for every `n ≥ 1` and `δ > 0`, there exist a
bounded weak$^*$-null tree `(x^*_s)_{s ∈ T_n}` in `X^*` and a normalized tree `(x_s)_{s ∈ T_n}`
in `X` that are `δ`-almost biorthogonal with `‖x^*_s‖ ≥ 1` (`s ≠ ∅`), `‖∑_{t ≤ s} x^*_t‖ ≤ 3`,
and `x^*_s(x_s) ≥ (1 / 3) * ‖x^*_s‖`. -/
theorem exists_almostBiorthogonal_tree_of_omega_lt_szlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (xStar : CountableTreeSeq n → StrongDual ℝ X) (x : CountableTreeSeq n → X),
      IsWeakStarNullTree xStar ∧
      (∃ M : ℝ, ∀ s : CountableTreeSeq n, ‖xStar s‖ ≤ M) ∧
      (∀ s : CountableTreeSeq n, ‖x s‖ = 1) ∧
      (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → 1 ≤ ‖xStar s‖) ∧
      (∀ s : CountableTreeSeq n,
        ‖∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)‖ ≤ 3) ∧
      (∀ s : CountableTreeSeq n, (1 / 3) * ‖xStar s‖ ≤ xStar s (x s)) ∧
      (∀ s t : CountableTreeSeq n, s ≠ t → |xStar s (x t)| ≤ δ) := by
  obtain ⟨zStar, hz_null, hz_sep, hz_bdd, hz_sum⟩ :=
    exists_unitSeparated_weakStarNull_tree_of_omega_lt_szlenkIndex hSz n
  obtain ⟨xStar, x, hx_null, hx_bdd, hx_norm, hx_sep, hx_sum, hx_diag, hx_off, _⟩ :=
    bkl_unified_construction hn hδ hz_null hz_sep hz_bdd hz_sum (fun _ ↦ 0)
  exact ⟨xStar, x, hx_null, ⟨6, hx_bdd⟩, hx_norm, hx_sep, hx_sum, hx_diag, hx_off⟩

/-- **Proposition 2.4** (`L328–360`) of Perreau (`arXiv:2104.10494v1`): if `X` has
separable dual and `Sz(X) > ω`, then for every `n ≥ 1` and `δ > 0`, the normalized tree
`(x_s)_{s ∈ T_n}` in Proposition 2.2 can additionally be chosen to be weakly null. -/
theorem exists_almostBiorthogonal_weakNull_tree_of_omega_lt_szlenkIndex
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)]
    (hSz : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex ℝ X)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (xStar : CountableTreeSeq n → StrongDual ℝ X) (x : CountableTreeSeq n → X),
      IsWeakStarNullTree xStar ∧
      (∃ M : ℝ, ∀ s : CountableTreeSeq n, ‖xStar s‖ ≤ M) ∧
      IsWeakNullTree x ∧
      (∀ s : CountableTreeSeq n, ‖x s‖ = 1) ∧
      (∀ s : CountableTreeSeq n, s ≠ rootTreeSeq n → 1 ≤ ‖xStar s‖) ∧
      (∀ s : CountableTreeSeq n,
        ‖∑ i : Fin (s.1.length + 1), xStar (truncTreeSeq s i.1)‖ ≤ 3) ∧
      (∀ s : CountableTreeSeq n, (1 / 3) * ‖xStar s‖ ≤ xStar s (x s)) ∧
      (∀ s t : CountableTreeSeq n, s ≠ t → |xStar s (x t)| ≤ δ) := by
  have : SeparableSpace X := separableSpace_of_separableSpace_strongDual
  obtain ⟨yStar, hy_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ X)
  obtain ⟨zStar, hz_null, hz_sep, hz_bdd, hz_sum⟩ :=
    exists_unitSeparated_weakStarNull_tree_of_omega_lt_szlenkIndex hSz n
  obtain ⟨xStar, x, hx_null, hx_bdd, hx_norm, hx_sep, hx_sum, hx_diag, hx_off, hx_ker⟩ :=
    bkl_unified_construction hn hδ hz_null hz_sep hz_bdd hz_sum yStar
  refine ⟨xStar, x, hx_null, ⟨6, hx_bdd⟩, isWeakNullTree_iff.mpr fun p hp f ↦ ?_,
    hx_norm, hx_sep, hx_sum, hx_diag, hx_off⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨r, hr⟩ := Metric.mem_closure_range_iff.mp (hy_dense f) η hη
  have hr' : ‖f - yStar r‖ < η := by simpa [dist_eq_norm] using hr
  refine ⟨r + 1, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hker0 : yStar r (x (childTreeSeq p k hp)) = 0 := hx_ker p hp k r (by omega)
  rw [show f (x (childTreeSeq p k hp)) = (f - yStar r) (x (childTreeSeq p k hp)) by simp [hker0]]
  calc |(f - yStar r) (x (childTreeSeq p k hp))|
      ≤ ‖f - yStar r‖ * ‖x (childTreeSeq p k hp)‖ := (f - yStar r).le_opNorm _
    _ = ‖f - yStar r‖ := by rw [hx_norm _, mul_one]
    _ < η := hr'

end Papers.arxiv_2104_10494

end
