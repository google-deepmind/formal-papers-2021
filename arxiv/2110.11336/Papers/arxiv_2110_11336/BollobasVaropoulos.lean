module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylanger S. Pittman, "A constructive proof of
   the Bollobás-Varopoulos theorem", arXiv:2110.11336v2, https://arxiv.org/abs/2110.11336.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2110_11336.Background

/-!
# Constructive Proof of the Bollobás–Varopoulos Theorem

This module formalizes Pittman's constructive proof of the finite Bollobás–Varopoulos theorem
(`arXiv:2110.11336v2`, Sections 1 and 3) on a finite atomless measure space $(\Omega, \nu)$,
using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Starting from the Venn-diagram minterm decomposition of a finite measurable family
$(S_i)_{i < n}$, the $\xi$-discretization splits each atom into equimeasurable pieces of mass
$\xi$ and applies the equimeasurable subcollection Hall theorem from
`Papers.arxiv_2110_11336.Background` with shifted integer demands
`shiftedDemand n m ξ k = ⌊m k / ξ⌋₊ - 2 ^ (n + 1)`. Taking dyadic refinements $\xi_r = \xi / 2^r$
and extracting a convergent subsequence of the Venn-atom mass matrix in the compact box
$\prod_{k, Q} [0, \nu_{\mathbb{R}}(\mathrm{vennAtom}\,S\,Q)]$ via sequential compactness, followed
by Sierpiński partitioning inside each Venn atom, yields the exact target disjoint subsets
$B_k \subseteq S_k$ with $\nu_{\mathbb{R}}(B_k) = m_k$.

## Main declarations

- `Papers.arxiv_2110_11336.vennAtom`, `Papers.arxiv_2110_11336.vennAtom_def`,
  `Papers.arxiv_2110_11336.mem_vennAtom_iff`,
  `Papers.arxiv_2110_11336.measurableSet_vennAtom`,
  `Papers.arxiv_2110_11336.disjoint_vennAtom`,
  `Papers.arxiv_2110_11336.eq_biUnion_vennAtom`,
  `Papers.arxiv_2110_11336.biUnion_eq_biUnion_vennAtom`,
  `Papers.arxiv_2110_11336.iUnion_eq_biUnion_vennAtom`,
  `Papers.arxiv_2110_11336.card_filter_inter_nonempty`: Venn-diagram minterm atoms,
  measurability, pairwise disjointness, union identities, and minterm counting.
- `Papers.arxiv_2110_11336.shiftedDemand`, `Papers.arxiv_2110_11336.shiftedDemand_def`,
  `Papers.arxiv_2110_11336.shiftedDemand_pos`,
  `Papers.arxiv_2110_11336.cast_shiftedDemand`,
  `Papers.arxiv_2110_11336.exists_disjoint_measurableSet_subset_measureReal_eq_mul_shiftedDemand`,
  `Papers.arxiv_2110_11336.tendsto_dyadic_mul_shiftedDemand`: $\xi$-discretization,
  disjoint subset selection for shifted integer demands, and dyadic convergence to $m_k$.
- `Papers.arxiv_2110_11336.bollobas_varopoulos`,
  `Papers.arxiv_2110_11336.exists_disjoint_measurableSet_subset_measureReal_eq_iff`,
  `Papers.arxiv_2110_11336.bollobas_varopoulos_of_subset_lt_top`: the finite
  Bollobás–Varopoulos theorem (for positive demands, nonnegative demands, and ambient finite
  measurable subsets).
- `Papers.arxiv_2110_11336.exists_disjoint_subset_Icc_overlap_three`,
  `Papers.arxiv_2110_11336.not_exists_disjoint_subset_Icc_overlap_three_infeasible`: concrete
  feasible and infeasible benchmarks on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$.
- `Papers.arxiv_2110_11336.rawVennAtom`, `Papers.arxiv_2110_11336.rawVennAtom_def`,
  `Papers.arxiv_2110_11336.not_disjoint_rawVennAtom_example`,
  `Papers.arxiv_2110_11336.not_exists_nested_disjoint_dyadic_extension_example`: explicit
  counterexamples for the two Section 3 intermediate proof-step discrepancies.

## Source correspondence

Corresponds to `Boll-Vara.tex`, Section 1 (`\label{conthall}`,
lines 82–90) and Section 3 (lines 176–282):
- `\label{conthall}`: `bollobas_varopoulos`, `bollobas_varopoulos_of_subset_lt_top`, and the
  nonnegative-demand extension `exists_disjoint_measurableSet_subset_measureReal_eq_iff`.
- Section 3 (`Boll-Vara.tex`, lines 184–196): `vennAtom`, `mem_vennAtom_iff`,
  `measurableSet_vennAtom`, `disjoint_vennAtom`, `eq_biUnion_vennAtom`,
  `biUnion_eq_biUnion_vennAtom`, `iUnion_eq_biUnion_vennAtom`, `card_filter_inter_nonempty`.
- Section 3 (`Boll-Vara.tex`, lines 198–256): `shiftedDemand`, `shiftedDemand_pos`,
  `cast_shiftedDemand`, `exists_disjoint_measurableSet_subset_measureReal_eq_mul_shiftedDemand`,
  `tendsto_dyadic_mul_shiftedDemand`.
- Section 3 completion (replacing lines 258–280 via sequential compactness and Sierpiński
  partitioning): `bollobas_varopoulos`.

## Formalization notes

Two intermediate proof steps in Section 3 of `arXiv:2110.11336v2` (`Boll-Vara.tex`) require
repair while preserving the main statement (`\label{conthall}`):
1. At `Boll-Vara.tex`, line 186, the minterm sets are defined as
   $S_Q = (\bigcap_{i \in Q} A_i) \setminus (\bigcap_{i \notin Q} A_i)$ (`rawVennAtom`), which
   need not be pairwise disjoint for distinct nonempty $Q \neq P$; on
   $\nu = \lambda|_{[0, 3]}$ with $S = ([0, 2], [0, 2], [2, 3])$ and $m = (1, 1, 1)$,
   `rawVennAtom S {0}` and `rawVennAtom S {0, 1}` both contain $[0, 2)$ and share intersection
   measure $2 > 0$ (`not_disjoint_rawVennAtom_example`). Replacing $\bigcap_{i \notin Q} A_i$
   with $\bigcup_{i \notin Q} A_i$ (`vennAtom`) restores disjointness and the union identities.
2. At `Boll-Vara.tex`, lines 258–263, the proof claims that disjoint approximations $B_{k,\xi_i}$
   at scales $\xi_i = \xi / 2^i$ can be chosen nested ($B_{k,\xi_0} \subseteq B_{k,\xi_1} \subseteq
   \cdots$) directly from monotonicity of $\xi_i d_{k,\xi_i}$. In fact, a valid level-$0$ disjoint
   choice $B_0$ can occupy overlap space in a way that admits no simultaneous nested disjoint
   extension (`not_exists_nested_disjoint_dyadic_extension_example` on $[0, 3]$ with
   $S = ([0, 2], [0, 1])$, $m = (1, 1)$, $\xi = 1/100$). In Lean, this step is replaced by
   extracting a convergent subsequence of the Venn-atom mass vectors in the compact box
   $\prod_{k, Q} [0, \nu_{\mathbb{R}}(\mathrm{vennAtom}\,S\,Q)]$ and realizing the limit masses
   inside each `vennAtom` via Sierpiński partitioning.
-/

public section

open MeasureTheory Set
open scoped ENNReal Finset

namespace Papers.arxiv_2110_11336

/-! ### Venn-diagram minterm atoms -/

/-- The Venn-diagram minterm atom of a family $S : \mathrm{Fin}\,n \to \mathrm{Set}\,\Omega$
associated with an index subset $Q \subseteq \mathrm{Fin}\,n$, consisting of all points belonging to
$S_i$ for every $i \in Q$ and to none of $S_i$ for $i \notin Q$. -/
def vennAtom {Ω : Type*} {n : ℕ} (S : Fin n → Set Ω) (Q : Finset (Fin n)) : Set Ω :=
  (⋂ i ∈ Q, S i) \ (⋃ i ∈ Qᶜ, S i)

/-- Definitional expansion of `vennAtom`. -/
theorem vennAtom_def {Ω : Type*} {n : ℕ} (S : Fin n → Set Ω) (Q : Finset (Fin n)) :
    vennAtom S Q = (⋂ i ∈ Q, S i) \ (⋃ i ∈ Qᶜ, S i) := by
  rfl

/-- Membership characterization of `vennAtom`: $x$ lies in the $Q$-atom iff $x \in S_i$ for all
$i \in Q$ and $x \notin S_i$ for all $i \notin Q$. -/
@[simp, grind =]
theorem mem_vennAtom_iff {Ω : Type*} {n : ℕ} {S : Fin n → Set Ω} {Q : Finset (Fin n)}
    {x : Ω} : x ∈ vennAtom S Q ↔ (∀ i ∈ Q, x ∈ S i) ∧ ∀ i ∉ Q, x ∉ S i := by
  simp [vennAtom_def, Finset.mem_compl]

/-- Each `vennAtom S Q` is measurable whenever every $S_i$ is measurable. -/
theorem measurableSet_vennAtom {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {S : Fin n → Set Ω}
    (hS : ∀ i, MeasurableSet (S i)) (Q : Finset (Fin n)) : MeasurableSet (vennAtom S Q) := by
  rw [vennAtom_def]
  exact (MeasurableSet.biInter Q.countable_toSet fun i _ ↦ hS i).diff
    (MeasurableSet.biUnion Qᶜ.countable_toSet fun i _ ↦ hS i)

/-- Distinct index subsets $Q \neq P$ yield disjoint Venn-diagram minterm atoms. -/
theorem disjoint_vennAtom {Ω : Type*} {n : ℕ} (S : Fin n → Set Ω) {Q P : Finset (Fin n)}
    (hQP : Q ≠ P) : Disjoint (vennAtom S Q) (vennAtom S P) := by
  rw [disjoint_left]
  intro x hxQ hxP
  rw [mem_vennAtom_iff] at hxQ hxP
  apply hQP
  ext i
  exact ⟨fun hiQ ↦ by_contra fun hiP ↦ hxP.2 i hiP (hxQ.1 i hiQ),
    fun hiP ↦ by_contra fun hiQ ↦ hxQ.2 i hiQ (hxP.1 i hiP)⟩

/-- Each set $S_k$ equals the disjoint union of all `vennAtom S Q` with $k \in Q$. -/
theorem eq_biUnion_vennAtom {Ω : Type*} {n : ℕ} (S : Fin n → Set Ω) (k : Fin n) :
    S k = ⋃ Q ∈ Finset.univ.filter (k ∈ ·), vennAtom S Q := by
  classical
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
    mem_vennAtom_iff]
  exact ⟨fun hxk ↦ ⟨Finset.univ.filter (fun i ↦ x ∈ S i), by simpa using hxk, by simp⟩,
    fun ⟨Q, hkQ, hxQ, _⟩ ↦ hxQ k hkQ⟩

/-- Any finite union $\bigcup_{i \in I} S_i$ equals the union of all `vennAtom S Q` whose index
set $Q$ meets $I$. -/
theorem biUnion_eq_biUnion_vennAtom {Ω : Type*} {n : ℕ} (S : Fin n → Set Ω)
    (I : Finset (Fin n)) :
    (⋃ i ∈ I, S i) = ⋃ Q ∈ Finset.univ.filter (fun Q ↦ (Q ∩ I).Nonempty), vennAtom S Q := by
  classical
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
    mem_vennAtom_iff]
  refine ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨Finset.univ.filter (fun j ↦ x ∈ S j), ?_, by simp⟩, ?_⟩
  · exact ⟨i, Finset.mem_inter.mpr ⟨by simp [hxi], hi⟩⟩
  · rintro ⟨Q, ⟨i, hi⟩, hxQ, _⟩
    rw [Finset.mem_inter] at hi
    exact ⟨i, hi.2, hxQ i hi.1⟩

/-- The full union $\bigcup_{i < n} S_i$ equals the union of all nonempty-index Venn atoms. -/
theorem iUnion_eq_biUnion_vennAtom {Ω : Type*} {n : ℕ} (S : Fin n → Set Ω) :
    (⋃ i, S i) = ⋃ Q ∈ Finset.univ.filter Finset.Nonempty, vennAtom S Q := by
  have h := biUnion_eq_biUnion_vennAtom S Finset.univ
  simpa [Finset.inter_univ] using h

/-- The number of subsets $T \subseteq \mathrm{Fin}\,n$ meeting a fixed subset $Q$ equals
$2^n - 2^{n - |Q|}$. -/
theorem card_filter_inter_nonempty {n : ℕ} (Q : Finset (Fin n)) :
    #(Finset.univ.filter fun T : Finset (Fin n) ↦ (T ∩ Q).Nonempty) = 2 ^ n - 2 ^ (n - #Q) := by
  have hpart :
      Finset.univ.filter (fun T : Finset (Fin n) ↦ (T ∩ Q).Nonempty) =
        (Finset.univ : Finset (Finset (Fin n))) \ Qᶜ.powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_powerset, Finset.subset_iff, Finset.mem_compl, Finset.Nonempty,
      Finset.mem_inter]
    constructor
    · rintro ⟨i, hiT, hiQ⟩ hsub
      exact (hsub hiT) hiQ
    · intro hnot
      by_contra hnone
      push Not at hnone
      exact hnot fun i hiT ↦ hnone i hiT
  rw [hpart, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin, Finset.card_powerset, Finset.card_compl,
    Fintype.card_fin]

/-! ### $\xi$-discretization and shifted integer demands -/

/-- The shifted integer demand $d_{k,\xi} := \lfloor m_k / \xi \rfloor_+ - 2^{n+1}$ at step
scale $\xi$. -/
noncomputable def shiftedDemand (n : ℕ) (m : Fin n → ℝ) (ξ : ℝ) (k : Fin n) : ℕ :=
  ⌊m k / ξ⌋₊ - 2 ^ (n + 1)

/-- Definitional expansion of `shiftedDemand`. -/
theorem shiftedDemand_def (n : ℕ) (m : Fin n → ℝ) (ξ : ℝ) (k : Fin n) :
    shiftedDemand n m ξ k = ⌊m k / ξ⌋₊ - 2 ^ (n + 1) := by
  rfl

private lemma two_pow_add_one_add_one_le_floor {n : ℕ} {m : Fin n → ℝ} {ξ : ℝ} {k : Fin n}
    (hξ₀ : 0 < ξ) (hξ : ξ ≤ m k / (2 ^ (n + 1) + 1 : ℝ)) :
    2 ^ (n + 1) + 1 ≤ ⌊m k / ξ⌋₊ := by
  have hden : (0 : ℝ) < 2 ^ (n + 1) + 1 := by positivity
  have hmul : ξ * (2 ^ (n + 1) + 1 : ℝ) ≤ m k := (le_div_iff₀ hden).mp hξ
  have hdiv : (2 ^ (n + 1) + 1 : ℝ) ≤ m k / ξ := (le_div_iff₀ hξ₀).mpr (by linarith)
  refine Nat.le_floor ?_
  push_cast
  exact hdiv

/-- For $0 < \xi \le m_k / (2^{n+1} + 1)$, the shifted integer demand `shiftedDemand n m ξ k` is
strictly positive. -/
theorem shiftedDemand_pos {n : ℕ} {m : Fin n → ℝ} {ξ : ℝ} {k : Fin n} (hξ₀ : 0 < ξ)
    (hξ : ξ ≤ m k / (2 ^ (n + 1) + 1 : ℝ)) : 0 < shiftedDemand n m ξ k := by
  have hle := two_pow_add_one_add_one_le_floor hξ₀ hξ
  rw [shiftedDemand_def]
  exact Nat.sub_pos_of_lt (Nat.lt_of_succ_le hle)

/-- For $0 < \xi \le m_k / (2^{n+1} + 1)$, casting `shiftedDemand n m ξ k` to $\mathbb{R}$
expands without natural-number truncation as $\lfloor m_k / \xi \rfloor_+ - 2^{n+1}$. -/
theorem cast_shiftedDemand {n : ℕ} {m : Fin n → ℝ} {ξ : ℝ} {k : Fin n} (hξ₀ : 0 < ξ)
    (hξ : ξ ≤ m k / (2 ^ (n + 1) + 1 : ℝ)) :
    (shiftedDemand n m ξ k : ℝ) = (⌊m k / ξ⌋₊ : ℝ) - (2 ^ (n + 1) : ℝ) := by
  have hle : 2 ^ (n + 1) ≤ ⌊m k / ξ⌋₊ :=
    Nat.le_of_succ_le (two_pow_add_one_add_one_le_floor hξ₀ hξ)
  rw [shiftedDemand_def, Nat.cast_sub hle]
  push_cast
  rfl

private lemma measureReal_biUnion_disjoint {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {ι : Type*} (F : Finset ι) {f : ι → Set Ω}
    (hf_meas : ∀ i ∈ F, MeasurableSet (f i)) (hf_disj : (F : Set ι).PairwiseDisjoint f) :
    ν.real (⋃ i ∈ F, f i) = ∑ i ∈ F, ν.real (f i) :=
  measureReal_biUnion_finset hf_disj hf_meas

private lemma exists_atom_pieces_of_scale {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] [IsAtomless ν] {n : ℕ} {S : Fin n → Set Ω}
    (hS : ∀ i, MeasurableSet (S i)) {ξ : ℝ} (hξ₀ : 0 < ξ) (Q : Finset (Fin n)) :
    ∃ E : Set Ω, ∃ R : Fin ⌊ν.real (vennAtom S Q) / ξ⌋₊ → Set Ω,
      MeasurableSet E ∧ E ⊆ vennAtom S Q ∧
        ν.real E = ξ * (⌊ν.real (vennAtom S Q) / ξ⌋₊ : ℝ) ∧
        (∀ j, MeasurableSet (R j)) ∧ Pairwise (fun j₁ j₂ ↦ Disjoint (R j₁) (R j₂)) ∧
        (⋃ j, R j) = E ∧ ∀ j, ν.real (R j) = ξ := by
  set N : ℕ := ⌊ν.real (vennAtom S Q) / ξ⌋₊
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · refine ⟨∅, fun j ↦ Fin.elim0 (j.cast hN0), MeasurableSet.empty, empty_subset _,
      by simp [hN0], fun j ↦ Fin.elim0 (j.cast hN0), fun j ↦ Fin.elim0 (j.cast hN0),
      ?_, fun j ↦ Fin.elim0 (j.cast hN0)⟩
    ext x
    simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
    intro j
    exact Fin.elim0 (j.cast hN0)
  · have hnonneg : 0 ≤ ν.real (vennAtom S Q) / ξ := div_nonneg measureReal_nonneg hξ₀.le
    have hle : ξ * (N : ℝ) ≤ ν.real (vennAtom S Q) := by
      rw [mul_comm]
      exact (le_div_iff₀ hξ₀).mp (Nat.floor_le hnonneg)
    obtain ⟨E, hE_meas, hE_sub, hE_eq⟩ := exists_measurableSet_subset_measureReal_eq
      (measurableSet_vennAtom hS Q) (mul_nonneg hξ₀.le (Nat.cast_nonneg N)) hle
    have hE_pos : 0 < ν.real E := hE_eq.symm ▸ mul_pos hξ₀ (Nat.cast_pos.mpr hNpos)
    have hsum : ∑ _ : Fin N, ξ = ν.real E := by simp [hE_eq, mul_comm]
    obtain ⟨R, hR_meas, hR_disj, hR_union, hR_eq⟩ :=
      exists_disjoint_measurableSet_iUnion_measureReal_eq hE_meas hE_pos (fun _ ↦ hξ₀) hsum
    exact ⟨E, R, hE_meas, hE_sub, hE_eq, hR_meas, hR_disj, hR_union, hR_eq⟩

/-- Under Hall's condition $\sum_{i \in I} m_i \le \nu_{\mathbb{R}}(\bigcup_{i \in I} S_i)$, for
every sufficiently small scale $0 < \xi \le \min_k m_k / (2^{n+1} + 1)$ there exist pairwise
disjoint measurable subsets $B_k \subseteq S_k$ of exact real measure
$\nu_{\mathbb{R}}(B_k) = \xi \cdot \mathrm{shiftedDemand}\,n\,m\,\xi\,k$. -/
theorem exists_disjoint_measurableSet_subset_measureReal_eq_mul_shiftedDemand
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] [IsAtomless ν]
    {n : ℕ} {S : Fin n → Set Ω} (hS : ∀ i, MeasurableSet (S i)) {m : Fin n → ℝ}
    (hhall : ∀ I : Finset (Fin n), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i))
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ : ∀ k, ξ ≤ m k / (2 ^ (n + 1) + 1 : ℝ)) :
    ∃ B : Fin n → Set Ω, (∀ k, MeasurableSet (B k)) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ (∀ k, B k ⊆ S k) ∧
      ∀ k, ν.real (B k) = ξ * (shiftedDemand n m ξ k : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact ⟨Fin.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  choose E R hE_meas hE_sub hE_eq hR_meas hR_disj hR_union hR_eq using
    fun Q ↦ exists_atom_pieces_of_scale (ν := ν) hS hξ₀ Q
  let N : Finset (Fin n) → ℕ := fun Q ↦ ⌊ν.real (vennAtom S Q) / ξ⌋₊
  let 𝒜 : Set (Set Ω) := {B | ∃ (Q : Finset (Fin n)) (j : Fin (N Q)), R Q j = B}
  let α : Fin n → Set (Set Ω) :=
    fun k ↦ {B | ∃ (Q : Finset (Fin n)), k ∈ Q ∧ ∃ j : Fin (N Q), R Q j = B}
  have h𝒜_eq_range :
      𝒜 = Set.range (fun p : (Q : Finset (Fin n)) × Fin (N Q) ↦ R p.1 p.2) := by
    ext B
    simp [𝒜]
  have h𝒜_fin : 𝒜.Finite := h𝒜_eq_range ▸ Set.finite_range _
  have h𝒜_meas : ∀ B ∈ 𝒜, MeasurableSet B := by
    rintro B ⟨Q, j, rfl⟩
    exact hR_meas Q j
  have h𝒜_disj : 𝒜.PairwiseDisjoint id := by
    rintro B₁ ⟨Q₁, j₁, rfl⟩ B₂ ⟨Q₂, j₂, rfl⟩ hne
    by_cases hQ : Q₁ = Q₂
    · subst hQ
      exact hR_disj Q₁ (fun h ↦ hne (congrArg (R Q₁) h))
    · exact (disjoint_vennAtom S hQ).mono
        (((subset_iUnion (R Q₁) j₁).trans_eq (hR_union Q₁)).trans (hE_sub Q₁))
        (((subset_iUnion (R Q₂) j₂).trans_eq (hR_union Q₂)).trans (hE_sub Q₂))
  have h𝒜_eq : ∀ B ∈ 𝒜, ν.real B = ξ := by
    rintro B ⟨Q, j, rfl⟩
    exact hR_eq Q j
  have hα : ∀ k, α k ⊆ 𝒜 := by
    rintro k B ⟨Q, _, j, rfl⟩
    exact ⟨Q, j, rfl⟩
  have h_sub_S : ∀ k, (⋃ B ∈ α k, B) ⊆ S k := by
    intro k x hx
    simp only [mem_iUnion, α, mem_ofPred_eq, exists_prop] at hx
    rcases hx with ⟨B, ⟨Q, hkQ, j, rfl⟩, hxB⟩
    have hxQ : x ∈ vennAtom S Q := hE_sub Q (hR_union Q ▸ mem_iUnion.mpr ⟨j, hxB⟩)
    exact (mem_vennAtom_iff.mp hxQ).1 k hkQ
  have h_union_alpha : ∀ I : Finset (Fin n),
      (⋃ i ∈ I, ⋃ B ∈ α i, B) =
        ⋃ Q ∈ Finset.univ.filter (fun Q ↦ (Q ∩ I).Nonempty), E Q := by
    intro I
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, α,
      mem_ofPred_eq]
    constructor
    · rintro ⟨i, hiI, B, ⟨Q, hiQ, j, rfl⟩, hx⟩
      refine ⟨Q, ⟨i, Finset.mem_inter.mpr ⟨hiQ, hiI⟩⟩, ?_⟩
      rw [← hR_union Q]
      exact mem_iUnion.mpr ⟨j, hx⟩
    · rintro ⟨Q, ⟨i, hi⟩, hx⟩
      rw [Finset.mem_inter] at hi
      rw [← hR_union Q] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨i, hi.2, R Q j, ⟨Q, hi.1, j, rfl⟩, hj⟩
  have hhall_sub : ∀ I : Finset (Fin n),
      ξ * ∑ i ∈ I, (shiftedDemand n m ξ i : ℝ) ≤ ν.real (⋃ i ∈ I, ⋃ B ∈ α i, B) := by
    intro I
    rcases I.eq_empty_or_nonempty with rfl | hI
    · simp
    · let F := Finset.univ.filter (fun Q : Finset (Fin n) ↦ (Q ∩ I).Nonempty)
      have hF_ne : F.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hI⟩⟩
      have hmeas_E : ∀ Q ∈ F, MeasurableSet (E Q) := fun Q _ ↦ hE_meas Q
      have hdisj_E : (F : Set (Finset (Fin n))).PairwiseDisjoint E :=
        fun Q₁ _ Q₂ _ hne ↦ (disjoint_vennAtom S hne).mono (hE_sub Q₁) (hE_sub Q₂)
      have h_lhs_E : ν.real (⋃ i ∈ I, ⋃ B ∈ α i, B) = ∑ Q ∈ F, ν.real (E Q) := by
        rw [h_union_alpha I, measureReal_biUnion_disjoint F hmeas_E hdisj_E]
      have hmeas_V : ∀ Q ∈ F, MeasurableSet (vennAtom S Q) :=
        fun Q _ ↦ measurableSet_vennAtom hS Q
      have hdisj_V : (F : Set (Finset (Fin n))).PairwiseDisjoint (vennAtom S) :=
        fun Q₁ _ Q₂ _ hne ↦ disjoint_vennAtom S hne
      have h_rhs_V : ν.real (⋃ i ∈ I, S i) = ∑ Q ∈ F, ν.real (vennAtom S Q) := by
        rw [biUnion_eq_biUnion_vennAtom, measureReal_biUnion_disjoint F hmeas_V hdisj_V]
      have hdiff_lt : ∀ Q ∈ F, ν.real (vennAtom S Q) - ν.real (E Q) < ξ := by
        intro Q _
        have hlt := Nat.lt_floor_add_one (ν.real (vennAtom S Q) / ξ)
        have hmul : ν.real (vennAtom S Q) < ((N Q : ℝ) + 1) * ξ := (div_lt_iff₀ hξ₀).mp hlt
        rw [hE_eq Q]
        linarith
      have hsum_diff :
          ν.real (⋃ i ∈ I, S i) - ν.real (⋃ i ∈ I, ⋃ B ∈ α i, B) < (#F : ℝ) * ξ := by
        rw [h_rhs_V, h_lhs_E, ← Finset.sum_sub_distrib]
        calc
          ∑ Q ∈ F, (ν.real (vennAtom S Q) - ν.real (E Q)) < ∑ _Q ∈ F, ξ :=
            Finset.sum_lt_sum_of_nonempty hF_ne hdiff_lt
          _ = (#F : ℝ) * ξ := by simp [nsmul_eq_mul]
      have hF_le : (#F : ℝ) ≤ (2 ^ (n + 1) : ℝ) := by
        have h1 : #F ≤ 2 ^ n := by
          calc
            #F ≤ #(Finset.univ : Finset (Finset (Fin n))) := Finset.card_filter_le _ _
            _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        have h2 : (2 ^ n : ℕ) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
        exact_mod_cast h1.trans h2
      have hI_card : (1 : ℝ) ≤ (#I : ℝ) := by exact_mod_cast hI.card_pos
      have hm_nonneg : ∀ i, 0 ≤ m i / ξ := fun i ↦ by
        have hden : (0 : ℝ) < 2 ^ (n + 1) + 1 := by positivity
        have hm_pos : 0 < m i := by
          have hmul : 0 < m i / (2 ^ (n + 1) + 1 : ℝ) := lt_of_lt_of_le hξ₀ (hξ i)
          simpa using (lt_div_iff₀ hden).mp hmul
        exact div_nonneg hm_pos.le hξ₀.le
      have hterm : ∀ i ∈ I, ξ * (shiftedDemand n m ξ i : ℝ) ≤ m i - ξ * (2 ^ (n + 1) : ℝ) := by
        intro i _
        rw [cast_shiftedDemand hξ₀ (hξ i), mul_sub]
        have hfl : (⌊m i / ξ⌋₊ : ℝ) * ξ ≤ m i := (le_div_iff₀ hξ₀).mp (Nat.floor_le (hm_nonneg i))
        linarith
      calc
        ξ * ∑ i ∈ I, (shiftedDemand n m ξ i : ℝ)
            = ∑ i ∈ I, ξ * (shiftedDemand n m ξ i : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ I, (m i - ξ * (2 ^ (n + 1) : ℝ)) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ I, m i) - (#I : ℝ) * (ξ * (2 ^ (n + 1) : ℝ)) := by
            simp [Finset.sum_sub_distrib, nsmul_eq_mul]
        _ ≤ ν.real (⋃ i ∈ I, S i) - 1 * (ξ * (2 ^ (n + 1) : ℝ)) := by
            gcongr
            exact hhall I
        _ ≤ ν.real (⋃ i ∈ I, S i) - (#F : ℝ) * ξ := by
            rw [one_mul, mul_comm ξ (2 ^ (n + 1) : ℝ)]
            gcongr
        _ ≤ ν.real (⋃ i ∈ I, ⋃ B ∈ α i, B) := by linarith
  obtain ⟨B, hB_meas, hB_disj, hB_sub, hB_eq⟩ :=
    exists_disjoint_measurableSet_subset_of_subcollection_hall hξ₀ h𝒜_fin h𝒜_meas h𝒜_disj h𝒜_eq hα
      hhall_sub
  exact ⟨B, hB_meas, hB_disj, fun k ↦ (hB_sub k).trans (h_sub_S k), hB_eq⟩

/-- For $m_k \ge 0$ and $0 < \xi \le m_k / (2^{n+1} + 1)$, the dyadic discretized demand
$(\xi / 2^r) \cdot \mathrm{shiftedDemand}\,n\,m\,(\xi / 2^r)\,k$ converges to $m_k$ as
$r \to \infty$. -/
theorem tendsto_dyadic_mul_shiftedDemand {n : ℕ} {m : Fin n → ℝ} (hm : ∀ k, 0 ≤ m k)
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ : ∀ k, ξ ≤ m k / (2 ^ (n + 1) + 1 : ℝ)) (k : Fin n) :
    Filter.Tendsto (fun r : ℕ ↦ (ξ / 2 ^ r) * (shiftedDemand n m (ξ / 2 ^ r) k : ℝ))
      Filter.atTop (nhds (m k)) := by
  have hξr_pos : ∀ r : ℕ, 0 < ξ / 2 ^ r := fun r ↦ div_pos hξ₀ (by positivity)
  have hξr_le : ∀ r : ℕ, ξ / 2 ^ r ≤ m k / (2 ^ (n + 1) + 1 : ℝ) := fun r ↦
    (div_le_self hξ₀.le (one_le_pow₀ (by norm_num))).trans (hξ k)
  have hlower : ∀ r : ℕ,
      m k - (ξ / 2 ^ r) * (2 ^ (n + 1) + 1 : ℝ) ≤
        (ξ / 2 ^ r) * (shiftedDemand n m (ξ / 2 ^ r) k : ℝ) := fun r ↦ by
    rw [cast_shiftedDemand (hξr_pos r) (hξr_le r), mul_sub]
    have hlt := (div_lt_iff₀ (hξr_pos r)).mp (Nat.lt_floor_add_one (m k / (ξ / 2 ^ r)))
    linarith
  have hupper : ∀ r : ℕ,
      (ξ / 2 ^ r) * (shiftedDemand n m (ξ / 2 ^ r) k : ℝ) ≤ m k := fun r ↦ by
    rw [cast_shiftedDemand (hξr_pos r) (hξr_le r), mul_sub]
    have hnonneg : 0 ≤ m k / (ξ / 2 ^ r) := div_nonneg (hm k) (hξr_pos r).le
    have hfl : (⌊m k / (ξ / 2 ^ r)⌋₊ : ℝ) * (ξ / 2 ^ r) ≤ m k :=
      (le_div_iff₀ (hξr_pos r)).mp (Nat.floor_le hnonneg)
    have htail : 0 ≤ (ξ / 2 ^ r) * (2 ^ (n + 1) : ℝ) :=
      mul_nonneg (hξr_pos r).le (by positivity)
    linarith
  have htend_half : Filter.Tendsto (fun r : ℕ ↦ ξ / 2 ^ r) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [div_eq_mul_inv, inv_pow, one_div] using h0.const_mul ξ
  have htend_low :
      Filter.Tendsto (fun r : ℕ ↦ m k - (ξ / 2 ^ r) * (2 ^ (n + 1) + 1 : ℝ))
        Filter.atTop (nhds (m k)) := by
    simpa using tendsto_const_nhds.sub (htend_half.mul_const (2 ^ (n + 1) + 1 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_low tendsto_const_nhds hlower hupper

/-! ### Finite Bollobás–Varopoulos theorem -/

private lemma exists_partition_of_nonneg_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] [IsAtomless ν] {A : Set Ω} (hA : MeasurableSet A)
    {n : ℕ} (f : Fin n → ℝ) (hf_nonneg : ∀ k, 0 ≤ f k) (hsum : ∑ k, f k ≤ ν.real A) :
    ∃ P : Fin n → Set Ω, (∀ k, MeasurableSet (P k)) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (∀ k, P k ⊆ A) ∧
      (∀ k, ν.real (P k) = f k) ∧ ∀ k, f k = 0 → P k = ∅ := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter (fun k ↦ 0 < f k)
  rcases I.eq_empty_or_nonempty with hI | hI
  · refine ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ disjoint_empty _,
      fun _ ↦ empty_subset _, fun k ↦ ?_, fun _ _ ↦ rfl⟩
    have hfk_not_pos : ¬ 0 < f k := by
      have hk := Finset.eq_empty_iff_forall_notMem.mp hI k
      simpa [I] using hk
    rw [measureReal_empty, le_antisymm (not_lt.mp hfk_not_pos) (hf_nonneg k)]
  · let s : ℝ := ∑ k ∈ I, f k
    have hs_pos : 0 < s := Finset.sum_pos (fun k hk ↦ (Finset.mem_filter.mp hk).2) hI
    have hs_le : s ≤ ν.real A :=
      (Finset.sum_le_univ_sum_of_nonneg hf_nonneg).trans hsum
    obtain ⟨E, hE_meas, hE_sub, hE_eq⟩ :=
      exists_measurableSet_subset_measureReal_eq hA hs_pos.le hs_le
    let e := Fintype.equivFin {k : Fin n // k ∈ I}
    let r : Fin (Fintype.card {k : Fin n // k ∈ I}) → ℝ := fun j ↦ f (e.symm j).1
    have hr_pos : ∀ j, 0 < r j := fun j ↦ (Finset.mem_filter.mp (e.symm j).2).2
    have hr_sum : ∑ j, r j = ν.real E := by
      rw [hE_eq, Fintype.sum_equiv e.symm r (fun x ↦ f x.1) (fun _ ↦ rfl)]
      exact Finset.sum_coe_sort I f
    obtain ⟨R, hR_meas, hR_disj, hR_union, hR_eq⟩ :=
      exists_disjoint_measurableSet_iUnion_measureReal_eq hE_meas (hE_eq.symm ▸ hs_pos) hr_pos
        hr_sum
    refine ⟨fun k ↦ if hk : k ∈ I then R (e ⟨k, hk⟩) else ∅, fun k ↦ ?_, fun i j hij ↦ ?_,
      fun k ↦ ?_, fun k ↦ ?_, fun k hk0 ↦ ?_⟩
    · dsimp only
      split_ifs with hk
      · exact hR_meas _
      · exact MeasurableSet.empty
    · dsimp only
      split_ifs with hi hj hj
      · exact hR_disj (fun h ↦ hij (congrArg Subtype.val (e.injective h)))
      · exact disjoint_empty _
      · exact (disjoint_empty _).symm
      · exact disjoint_empty _
    · dsimp only
      split_ifs with hk
      · exact ((subset_iUnion R _).trans_eq hR_union).trans hE_sub
      · exact empty_subset _
    · dsimp only
      split_ifs with hk
      · rw [hR_eq (e ⟨k, hk⟩)]
        simp [r]
      · have hfk_not_pos : ¬ 0 < f k := by simpa [I] using hk
        rw [measureReal_empty, le_antisymm (not_lt.mp hfk_not_pos) (hf_nonneg k)]
    · have hk_not : k ∉ I := by simp [I, hk0]
      exact dite_eq_right hk_not

/-- The finite Bollobás–Varopoulos theorem on a finite atomless measure space $(\Omega, \nu)$:
given measurable subsets $S_0, \dots, S_{n-1}$ and positive real demands $m_0, \dots, m_{n-1} > 0$,
there exist pairwise disjoint measurable subsets $B_k \subseteq S_k$ with
$\nu_{\mathbb{R}}(B_k) = m_k$ for all $k$ if and only if
$\sum_{i \in I} m_i \le \nu_{\mathbb{R}}(\bigcup_{i \in I} S_i)$ for every
$I \subseteq \mathrm{Fin}\,n$. -/
theorem bollobas_varopoulos
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] [IsAtomless ν]
    {n : ℕ} {S : Fin n → Set Ω} (hS : ∀ i, MeasurableSet (S i))
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    (∃ B : Fin n → Set Ω, (∀ k, MeasurableSet (B k)) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ k, B k ⊆ S k) ∧ ∀ k, ν.real (B k) = m k) ↔
    ∀ I : Finset (Fin n), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i) := by
  constructor
  · rintro ⟨B, hB_meas, hB_disj, hB_sub, hB_eq⟩ I
    calc
      ∑ i ∈ I, m i = ∑ i ∈ I, ν.real (B i) := Finset.sum_congr rfl fun i _ ↦ (hB_eq i).symm
      _ = ν.real (⋃ i ∈ I, B i) :=
          (measureReal_biUnion_disjoint I (fun i _ ↦ hB_meas i)
            (fun i _ j _ hij ↦ hB_disj hij)).symm
      _ ≤ ν.real (⋃ i ∈ I, S i) :=
          measureReal_mono (iUnion₂_mono fun i _ ↦ hB_sub i) (measure_ne_top ν _)
  · intro hhall
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Fin.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let m_min : ℝ := Finset.univ.inf' Finset.univ_nonempty m
      have hm_min_pos : 0 < m_min := by
        simpa [m_min, Finset.lt_inf'_iff] using fun i ↦ hm i
      let ξ : ℝ := m_min / (2 ^ (n + 1) + 1 : ℝ)
      have hξ₀ : 0 < ξ := div_pos hm_min_pos (by positivity)
      have hξ_le : ∀ k, ξ ≤ m k / (2 ^ (n + 1) + 1 : ℝ) := fun k ↦
        div_le_div_of_nonneg_right (Finset.inf'_le m (Finset.mem_univ k)) (by positivity)
      have hξr₀ : ∀ r : ℕ, 0 < ξ / 2 ^ r := fun r ↦ div_pos hξ₀ (by positivity)
      have hξr_le : ∀ r k, ξ / 2 ^ r ≤ m k / (2 ^ (n + 1) + 1 : ℝ) := fun r k ↦
        (div_le_self hξ₀.le (one_le_pow₀ (by norm_num))).trans (hξ_le k)
      choose Bseq hB_meas hB_disj hB_sub hB_eq using
        fun r : ℕ ↦ exists_disjoint_measurableSet_subset_measureReal_eq_mul_shiftedDemand hS hhall
          (hξr₀ r) (hξr_le r)
      let K : Set (Fin n × Finset (Fin n) → ℝ) :=
        Set.pi Set.univ fun p ↦ Set.Icc 0 (ν.real (vennAtom S p.2))
      have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
      let x : ℕ → Fin n × Finset (Fin n) → ℝ :=
        fun r p ↦ ν.real (Bseq r p.1 ∩ vennAtom S p.2)
      have hx_mem : ∀ r, x r ∈ K := fun r p _ ↦
        ⟨measureReal_nonneg, measureReal_mono inter_subset_right⟩
      obtain ⟨c, hcK, φ, hφ_strict, hφ_tendsto⟩ := hK_compact.tendsto_subseq hx_mem
      have hc_nonneg : ∀ p, 0 ≤ c p := fun p ↦ (hcK p (mem_univ p)).1
      have hφ_coord : ∀ p, Filter.Tendsto (fun j ↦ x (φ j) p) Filter.atTop (nhds (c p)) :=
        fun p ↦ (tendsto_pi_nhds.mp hφ_tendsto) p
      have hc_le_atom : ∀ Q : Finset (Fin n), ∑ k : Fin n, c (k, Q) ≤ ν.real (vennAtom S Q) := by
        intro Q
        have htend_sum :
            Filter.Tendsto (fun j ↦ ∑ k : Fin n, x (φ j) (k, Q)) Filter.atTop
              (nhds (∑ k : Fin n, c (k, Q))) :=
          tendsto_finsetSum _ fun k _ ↦ hφ_coord (k, Q)
        refine le_of_tendsto htend_sum (Filter.Eventually.of_forall fun j ↦ ?_)
        have hmeas_j : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            MeasurableSet (Bseq (φ j) k ∩ vennAtom S Q) := fun k _ ↦
          (hB_meas (φ j) k).inter (measurableSet_vennAtom hS Q)
        have hdisj_j :
            ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
              (fun k ↦ Bseq (φ j) k ∩ vennAtom S Q) := fun k₁ _ k₂ _ hne ↦
          (hB_disj (φ j) hne).mono inter_subset_left inter_subset_left
        calc
          ∑ k : Fin n, x (φ j) (k, Q)
              = ν.real (⋃ k ∈ (Finset.univ : Finset (Fin n)),
                  Bseq (φ j) k ∩ vennAtom S Q) :=
                (measureReal_biUnion_disjoint Finset.univ hmeas_j hdisj_j).symm
          _ ≤ ν.real (vennAtom S Q) :=
              measureReal_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)
      have hc_sum_eq : ∀ k : Fin n, ∑ Q : Finset (Fin n), c (k, Q) = m k := by
        intro k
        have htend_lhs :
            Filter.Tendsto (fun j ↦ ∑ Q : Finset (Fin n), x (φ j) (k, Q)) Filter.atTop
              (nhds (∑ Q : Finset (Fin n), c (k, Q))) :=
          tendsto_finsetSum _ fun Q _ ↦ hφ_coord (k, Q)
        have htend_rhs :
            Filter.Tendsto
              (fun j ↦ (ξ / 2 ^ (φ j)) * (shiftedDemand n m (ξ / 2 ^ (φ j)) k : ℝ))
              Filter.atTop (nhds (m k)) :=
          (tendsto_dyadic_mul_shiftedDemand (fun i ↦ (hm i).le) hξ₀ hξ_le k).comp
            hφ_strict.tendsto_atTop
        have heq_j : ∀ j,
            ∑ Q : Finset (Fin n), x (φ j) (k, Q) =
              (ξ / 2 ^ (φ j)) * (shiftedDemand n m (ξ / 2 ^ (φ j)) k : ℝ) := by
          intro j
          have hmeas_j : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin n))),
              MeasurableSet (Bseq (φ j) k ∩ vennAtom S Q) := fun Q _ ↦
            (hB_meas (φ j) k).inter (measurableSet_vennAtom hS Q)
          have hdisj_j :
              ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
                (fun Q ↦ Bseq (φ j) k ∩ vennAtom S Q) := fun Q₁ _ Q₂ _ hne ↦
            (disjoint_vennAtom S hne).mono inter_subset_right inter_subset_right
          have hunion_eq :
              (⋃ Q ∈ (Finset.univ : Finset (Finset (Fin n))),
                Bseq (φ j) k ∩ vennAtom S Q) = Bseq (φ j) k := by
            ext y
            simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and, mem_inter_iff]
            refine ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ?_⟩
            have hyS : y ∈ S k := hB_sub (φ j) k hy
            rw [eq_biUnion_vennAtom S k] at hyS
            simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
              at hyS
            obtain ⟨Q, _, hyQ⟩ := hyS
            exact ⟨Q, hy, hyQ⟩
          rw [← measureReal_biUnion_disjoint Finset.univ hmeas_j hdisj_j, hunion_eq,
            hB_eq (φ j) k]
        exact tendsto_nhds_unique (htend_lhs.congr heq_j) htend_rhs
      have hc_zero : ∀ k Q, k ∉ Q → c (k, Q) = 0 := by
        intro k Q hkQ
        have hzero : ∀ j, x (φ j) (k, Q) = 0 := fun j ↦ by
          have hemp : Bseq (φ j) k ∩ vennAtom S Q = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            rintro y ⟨hyB, hyQ⟩
            exact (mem_vennAtom_iff.mp hyQ).2 k hkQ (hB_sub (φ j) k hyB)
          simp [x, hemp]
        exact tendsto_nhds_unique ((hφ_coord (k, Q)).congr hzero) tendsto_const_nhds
      choose P hP_meas hP_disj hP_sub hP_eq hP_zero using
        fun Q : Finset (Fin n) ↦
          exists_partition_of_nonneg_sum_le (measurableSet_vennAtom hS Q) (fun k ↦ c (k, Q))
            (fun k ↦ hc_nonneg (k, Q)) (hc_le_atom Q)
      let B : Fin n → Set Ω := fun k ↦ ⋃ Q : Finset (Fin n), P Q k
      refine ⟨B, fun k ↦ MeasurableSet.iUnion fun Q ↦ hP_meas Q k, fun i j hij ↦ ?_,
        fun k ↦ iUnion_subset fun Q ↦ ?_, fun k ↦ ?_⟩
      · dsimp only
        rw [disjoint_iUnion_left]
        intro Q₁
        rw [disjoint_iUnion_right]
        intro Q₂
        by_cases hQ : Q₁ = Q₂
        · subst hQ
          exact hP_disj Q₁ hij
        · exact (disjoint_vennAtom S hQ).mono (hP_sub Q₁ i) (hP_sub Q₂ j)
      · by_cases hkQ : k ∈ Q
        · exact (hP_sub Q k).trans fun _ hy ↦ (mem_vennAtom_iff.mp hy).1 k hkQ
        · rw [hP_zero Q k (hc_zero k Q hkQ)]
          exact empty_subset _
      · have hunion_k : B k = ⋃ Q ∈ (Finset.univ : Finset (Finset (Fin n))), P Q k := by
          simp [B]
        have hdisj_k :
            ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
              (fun Q ↦ P Q k) := fun Q₁ _ Q₂ _ hne ↦
          (disjoint_vennAtom S hne).mono (hP_sub Q₁ k) (hP_sub Q₂ k)
        rw [hunion_k, measureReal_biUnion_disjoint Finset.univ (fun Q _ ↦ hP_meas Q k) hdisj_k]
        simp_rw [hP_eq]
        exact hc_sum_eq k

/-- Nonnegative-demand generalization of the finite Bollobás–Varopoulos theorem: allowing zero
demands $m_i \ge 0$, pairwise disjoint measurable subsets $B_k \subseteq S_k$ of measures $m_k$
exist if and only if Hall's condition holds for all $I \subseteq \mathrm{Fin}\,n$. -/
theorem exists_disjoint_measurableSet_subset_measureReal_eq_iff
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] [IsAtomless ν]
    {n : ℕ} {S : Fin n → Set Ω} (hS : ∀ i, MeasurableSet (S i))
    {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) :
    (∃ B : Fin n → Set Ω, (∀ k, MeasurableSet (B k)) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ k, B k ⊆ S k) ∧ ∀ k, ν.real (B k) = m k) ↔
    ∀ I : Finset (Fin n), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i) := by
  classical
  constructor
  · rintro ⟨B, hB_meas, hB_disj, hB_sub, hB_eq⟩ I
    calc
      ∑ i ∈ I, m i = ∑ i ∈ I, ν.real (B i) := Finset.sum_congr rfl fun i _ ↦ (hB_eq i).symm
      _ = ν.real (⋃ i ∈ I, B i) :=
          (measureReal_biUnion_disjoint I (fun i _ ↦ hB_meas i)
            (fun i _ j _ hij ↦ hB_disj hij)).symm
      _ ≤ ν.real (⋃ i ∈ I, S i) :=
          measureReal_mono (iUnion₂_mono fun i _ ↦ hB_sub i) (measure_ne_top ν _)
  · intro hhall
    let J : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < m i)
    let e := (Fintype.equivFin {i : Fin n // i ∈ J}).symm
    let S' : Fin (Fintype.card {i : Fin n // i ∈ J}) → Set Ω := fun j ↦ S (e j).1
    let m' : Fin (Fintype.card {i : Fin n // i ∈ J}) → ℝ := fun j ↦ m (e j).1
    have hS' : ∀ j, MeasurableSet (S' j) := fun j ↦ hS (e j).1
    have hm' : ∀ j, 0 < m' j := fun j ↦ (Finset.mem_filter.mp (e j).2).2
    have hhall' : ∀ I' : Finset (Fin (Fintype.card {i : Fin n // i ∈ J})),
        ∑ j ∈ I', m' j ≤ ν.real (⋃ j ∈ I', S' j) := by
      intro I'
      let emb : Fin (Fintype.card {i : Fin n // i ∈ J}) ↪ Fin n :=
        ⟨fun j ↦ (e j).1, Subtype.val_injective.comp e.injective⟩
      have hunion_eq : (⋃ i ∈ I'.map emb, S i) = ⋃ j ∈ I', S' j := by
        ext x
        simp [S', emb]
      have hsum_eq : ∑ j ∈ I', m' j = ∑ i ∈ I'.map emb, m i := by
        rw [Finset.sum_map I' emb m]
        rfl
      rw [← hunion_eq, hsum_eq]
      exact hhall (I'.map emb)
    obtain ⟨B', hB'_meas, hB'_disj, hB'_sub, hB'_eq⟩ :=
      (bollobas_varopoulos hS' hm').mpr hhall'
    refine ⟨fun k ↦ if hk : k ∈ J then B' (e.symm ⟨k, hk⟩) else ∅,
      fun k ↦ ?_, fun i j hij ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp only
      split_ifs with hk
      · exact hB'_meas _
      · exact MeasurableSet.empty
    · dsimp only
      split_ifs with hi hj hj
      · exact hB'_disj (fun h ↦ hij (congrArg Subtype.val (e.symm.injective h)))
      · exact disjoint_empty _
      · exact (disjoint_empty _).symm
      · exact disjoint_empty _
    · dsimp only
      split_ifs with hk
      · simpa [S'] using hB'_sub (e.symm ⟨k, hk⟩)
      · exact empty_subset _
    · dsimp only
      split_ifs with hk
      · simpa [m'] using hB'_eq (e.symm ⟨k, hk⟩)
      · have hmk_not_pos : ¬ 0 < m k := by simpa [J] using hk
        rw [measureReal_empty, le_antisymm (not_lt.mp hmk_not_pos) (hm k)]

/-- Finite Bollobás–Varopoulos theorem for measurable families $S_i \subseteq A$ contained in a
measurable set $A$ of finite measure $\nu(A) < \infty$ on a possibly infinite atomless measure
space $(\Omega, \nu)$. -/
theorem bollobas_varopoulos_of_subset_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsAtomless ν]
    {A : Set Ω} (hA : MeasurableSet A) (hAfin : ν A < ∞)
    {n : ℕ} {S : Fin n → Set Ω} (hSA : ∀ i, S i ⊆ A) (hS : ∀ i, MeasurableSet (S i))
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    (∃ B : Fin n → Set Ω, (∀ k, MeasurableSet (B k)) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ k, B k ⊆ S k) ∧ ∀ k, ν.real (B k) = m k) ↔
    ∀ I : Finset (Fin n), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i) := by
  have : Fact (ν A < ∞) := ⟨hAfin⟩
  have : IsAtomless (ν.restrict A) := IsAtomless.restrict hA
  have h_eq_real : ∀ {E : Set Ω}, MeasurableSet E → E ⊆ A → (ν.restrict A).real E = ν.real E :=
    fun {E} hEm hEA ↦ by rw [measureReal_restrict_apply hEm, inter_eq_left.mpr hEA]
  have hiff := bollobas_varopoulos (ν := ν.restrict A) hS hm
  have hlhs :
      (∃ B : Fin n → Set Ω, (∀ k, MeasurableSet (B k)) ∧
        Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
        (∀ k, B k ⊆ S k) ∧ ∀ k, ν.real (B k) = m k) ↔
      (∃ B : Fin n → Set Ω, (∀ k, MeasurableSet (B k)) ∧
        Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
        (∀ k, B k ⊆ S k) ∧ ∀ k, (ν.restrict A).real (B k) = m k) := by
    refine exists_congr fun B ↦ and_congr_right fun hBm ↦ and_congr_right fun _ ↦
      and_congr_right fun hBS ↦ forall_congr' fun k ↦ ?_
    rw [h_eq_real (hBm k) ((hBS k).trans (hSA k))]
  have hrhs :
      (∀ I : Finset (Fin n), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i)) ↔
      (∀ I : Finset (Fin n), ∑ i ∈ I, m i ≤ (ν.restrict A).real (⋃ i ∈ I, S i)) := by
    refine forall_congr' fun I ↦ ?_
    have hIm : MeasurableSet (⋃ i ∈ I, S i) :=
      I.finite_toSet.measurableSet_biUnion fun i _ ↦ hS i
    rw [h_eq_real hIm (iUnion₂_subset fun i _ ↦ hSA i)]
  exact hlhs.trans (hiff.trans hrhs.symm)

/-! ### Joint non-vacuity benchmarks and Section 3 counterexamples -/

private lemma restrict_Icc_zero_three_isFinite :
    IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 3)) := by
  have : Fact (volume (Icc (0 : ℝ) 3) < ∞) :=
    ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

private lemma measureReal_restrict_Icc_zero_three_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 3) : (volume.restrict (Icc (0 : ℝ) 3)).real (Icc a b) = b - a := by
  rw [measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma measureReal_restrict_Icc_zero_three_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 3) : (volume.restrict (Icc (0 : ℝ) 3)).real (Ico a b) = b - a := by
  rw [measureReal_restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc ha hb)), measureReal_def,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma measureReal_restrict_Icc_zero_three_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 3) : (volume.restrict (Icc (0 : ℝ) 3)).real (Ioc a b) = b - a := by
  rw [measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)), measureReal_def,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma hall_Icc_zero_two_two_Icc {a : ℝ} (ha₀ : 0 ≤ a) (ha₂ : a ≤ 2) :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
    let S : Fin 3 → Set ℝ := ![Icc 0 2, Icc 0 2, Icc a 3]
    let m : Fin 3 → ℝ := ![1, 1, 1]
    ∀ I : Finset (Fin 3), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i) := by
  intro ν S m I
  have : IsFiniteMeasure ν := restrict_Icc_zero_three_isFinite
  have hm : ∀ i, 0 ≤ m i :=
    Fin.forall_fin_succ.mpr ⟨by norm_num [m],
      Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩⟩
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  · by_cases h2 : (2 : Fin 3) ∈ I
    · by_cases h01 : (0 : Fin 3) ∈ I ∨ (1 : Fin 3) ∈ I
      · have hsub : Icc (0 : ℝ) 3 ⊆ ⋃ i ∈ I, S i := by
          intro x hx
          rcases le_total x 2 with hx2 | hx2
          · rcases h01 with h0 | h1
            · exact mem_biUnion h0 ⟨hx.1, hx2⟩
            · exact mem_biUnion h1 ⟨hx.1, hx2⟩
          · exact mem_biUnion h2 ⟨ha₂.trans hx2, hx.2⟩
        have hsum_le : ∑ i ∈ I, m i ≤ 3 := by
          calc
            ∑ i ∈ I, m i ≤ ∑ i : Fin 3, m i :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ ↦ hm i
            _ = 3 := by simp [m, Fin.sum_univ_three]; norm_num
        have hν3 : (3 : ℝ) ≤ ν.real (⋃ i ∈ I, S i) := by
          calc
            (3 : ℝ) = ν.real (Icc 0 3) := by
              rw [measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num)]
              norm_num
            _ ≤ ν.real (⋃ i ∈ I, S i) := measureReal_mono hsub (measure_ne_top ν _)
        exact hsum_le.trans hν3
      · push Not at h01
        have hI2 : I = {2} := by
          ext i
          fin_cases i <;> simp [h2, h01.1, h01.2]
        subst hI2
        rw [Finset.sum_singleton, Finset.set_biUnion_singleton]
        change (1 : ℝ) ≤ ν.real (Icc a 3)
        rw [measureReal_restrict_Icc_zero_three_Icc ha₀ (ha₂.trans (by norm_num)) (by norm_num)]
        linarith
    · have hI01 : I ⊆ {0, 1} := fun i hi ↦ by
        fin_cases i <;> simp_all
      have hsum_le : ∑ i ∈ I, m i ≤ 2 := by
        calc
          ∑ i ∈ I, m i ≤ ∑ i ∈ ({0, 1} : Finset (Fin 3)), m i :=
            Finset.sum_le_sum_of_subset_of_nonneg hI01 fun i _ _ ↦ hm i
          _ = 2 := by rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num [m]
      have h01 : (0 : Fin 3) ∈ I ∨ (1 : Fin 3) ∈ I := by
        obtain ⟨i, hi⟩ := hI
        fin_cases i <;> simp_all
      have hsub : Icc (0 : ℝ) 2 ⊆ ⋃ i ∈ I, S i := by
        intro x hx
        rcases h01 with h0 | h1
        · exact mem_biUnion h0 hx
        · exact mem_biUnion h1 hx
      have hν2 : (2 : ℝ) ≤ ν.real (⋃ i ∈ I, S i) := by
        calc
          (2 : ℝ) = ν.real (Icc 0 2) := by
            rw [measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num)]
            norm_num
          _ ≤ ν.real (⋃ i ∈ I, S i) := measureReal_mono hsub (measure_ne_top ν _)
      exact hsum_le.trans hν2

/-- Positive joint non-vacuity benchmark on
$(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$:
for the overlapping family $S = ([0, 2], [0, 2], [1, 3])$ and unit demands $m = (1, 1, 1)$, all
hypotheses of `bollobas_varopoulos` hold simultaneously and produce pairwise disjoint measurable
subsets $B_k \subseteq S_k$ of measure $1$. -/
theorem exists_disjoint_subset_Icc_overlap_three :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
    let S : Fin 3 → Set ℝ := ![Icc 0 2, Icc 0 2, Icc 1 3]
    let m : Fin 3 → ℝ := ![1, 1, 1]
    IsFiniteMeasure ν ∧ IsAtomless ν ∧ 0 < ν.real (Icc 0 3) ∧
      (∀ i, MeasurableSet (S i)) ∧ (∀ i, 0 < m i) ∧
      (∀ I : Finset (Fin 3), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i)) ∧
      ∃ B : Fin 3 → Set ℝ, (∀ k, MeasurableSet (B k)) ∧
        Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ (∀ k, B k ⊆ S k) ∧
        ∀ k, ν.real (B k) = m k := by
  intro ν S m
  have : IsFiniteMeasure ν := restrict_Icc_zero_three_isFinite
  have : IsAtomless ν := IsAtomless.restrict measurableSet_Icc
  have hνpos : 0 < ν.real (Icc 0 3) := by
    rw [measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hS : ∀ i, MeasurableSet (S i) :=
    Fin.forall_fin_succ.mpr ⟨measurableSet_Icc,
      Fin.forall_fin_two.mpr ⟨measurableSet_Icc, measurableSet_Icc⟩⟩
  have hm : ∀ i, 0 < m i :=
    Fin.forall_fin_succ.mpr ⟨by norm_num [m],
      Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩⟩
  have hhall : ∀ I : Finset (Fin 3), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i) :=
    hall_Icc_zero_two_two_Icc (a := 1) (by norm_num) (by norm_num)
  exact ⟨‹_›, ‹_›, hνpos, hS, hm, hhall, (bollobas_varopoulos hS hm).mpr hhall⟩

/-- Negative benchmark on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$: for the same
overlapping family $S = ([0, 2], [0, 2], [1, 3])$ and infeasible demands $m' = (3/2, 3/2, 1)$,
Hall's condition fails on $\{0, 1\}$ and no pairwise disjoint measurable subsets $B_k \subseteq S_k$
of measures $m'_k$ exist. -/
theorem not_exists_disjoint_subset_Icc_overlap_three_infeasible :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
    let S : Fin 3 → Set ℝ := ![Icc 0 2, Icc 0 2, Icc 1 3]
    let m' : Fin 3 → ℝ := ![3 / 2, 3 / 2, 1]
    ν.real (⋃ i ∈ ({0, 1} : Finset (Fin 3)), S i) <
      ∑ i ∈ ({0, 1} : Finset (Fin 3)), m' i ∧
      ¬ ∃ B : Fin 3 → Set ℝ, (∀ k, MeasurableSet (B k)) ∧
        Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ (∀ k, B k ⊆ S k) ∧
        ∀ k, ν.real (B k) = m' k := by
  intro ν S m'
  have : IsFiniteMeasure ν := restrict_Icc_zero_three_isFinite
  have : IsAtomless ν := IsAtomless.restrict measurableSet_Icc
  have hS : ∀ i, MeasurableSet (S i) :=
    Fin.forall_fin_succ.mpr ⟨measurableSet_Icc,
      Fin.forall_fin_two.mpr ⟨measurableSet_Icc, measurableSet_Icc⟩⟩
  have hm' : ∀ i, 0 < m' i :=
    Fin.forall_fin_succ.mpr ⟨by norm_num [m'],
      Fin.forall_fin_two.mpr ⟨by norm_num [m'], by norm_num [m']⟩⟩
  have hunion : (⋃ i ∈ ({0, 1} : Finset (Fin 3)), S i) = Icc (0 : ℝ) 2 := by
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
    simp [S]
  have hlt :
      ν.real (⋃ i ∈ ({0, 1} : Finset (Fin 3)), S i) <
        ∑ i ∈ ({0, 1} : Finset (Fin 3)), m' i := by
    rw [hunion, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num [m']
  refine ⟨hlt, fun hex ↦ ?_⟩
  have hle := (bollobas_varopoulos hS hm').mp hex {0, 1}
  linarith

/-- The unadjusted minterm expression $(\bigcap_{i \in Q} S_i) \setminus (\bigcap_{i \notin Q} S_i)$
written with an intersection rather than a union in the subtracted term. -/
def rawVennAtom {Ω : Type*} {n : ℕ} (S : Fin n → Set Ω) (Q : Finset (Fin n)) : Set Ω :=
  (⋂ i ∈ Q, S i) \ (⋂ i ∈ Qᶜ, S i)

/-- Definitional expansion of `rawVennAtom`. -/
theorem rawVennAtom_def {Ω : Type*} {n : ℕ} (S : Fin n → Set Ω) (Q : Finset (Fin n)) :
    rawVennAtom S Q = (⋂ i ∈ Q, S i) \ (⋂ i ∈ Qᶜ, S i) := by
  rfl

/-- Explicit counterexample showing that `rawVennAtom` fails pairwise disjointness on distinct
nonempty index subsets even when all standing and local hypotheses of the finite
Bollobás–Varopoulos theorem hold: on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$
with $A = [0, 3]$, $S = ([0, 2], [0, 2], [2, 3])$, and $m = (1, 1, 1)$, `rawVennAtom S {0}` and
`rawVennAtom S {0, 1}` intersect in a set of measure $2 > 0$. -/
theorem not_disjoint_rawVennAtom_example :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
    let A : Set ℝ := Icc (0 : ℝ) 3
    let S : Fin 3 → Set ℝ := ![Icc 0 2, Icc 0 2, Icc 2 3]
    let m : Fin 3 → ℝ := ![1, 1, 1]
    IsFiniteMeasure ν ∧ IsAtomless ν ∧ MeasurableSet A ∧ 0 < ν.real A ∧
      (∀ i, S i ⊆ A) ∧ (∀ i, MeasurableSet (S i)) ∧ (∀ i, 0 < m i) ∧
      (∀ I : Finset (Fin 3), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i)) ∧
      ({0} : Finset (Fin 3)).Nonempty ∧ ({0, 1} : Finset (Fin 3)).Nonempty ∧
      ({0} : Finset (Fin 3)) ≠ {0, 1} ∧
      ¬ Disjoint (rawVennAtom S {0}) (rawVennAtom S {0, 1}) ∧
      0 < ν.real (rawVennAtom S {0} ∩ rawVennAtom S {0, 1}) := by
  intro ν A S m
  have : IsFiniteMeasure ν := restrict_Icc_zero_three_isFinite
  have : IsAtomless ν := IsAtomless.restrict measurableSet_Icc
  have hA : MeasurableSet A := measurableSet_Icc
  have hνpos : 0 < ν.real A := by
    rw [measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hSA : ∀ i, S i ⊆ A := Fin.forall_fin_succ.mpr ⟨Icc_subset_Icc (by norm_num) (by norm_num),
    Fin.forall_fin_two.mpr ⟨Icc_subset_Icc (by norm_num) (by norm_num),
      Icc_subset_Icc (by norm_num) (by norm_num)⟩⟩
  have hS : ∀ i, MeasurableSet (S i) :=
    Fin.forall_fin_succ.mpr ⟨measurableSet_Icc,
      Fin.forall_fin_two.mpr ⟨measurableSet_Icc, measurableSet_Icc⟩⟩
  have hm : ∀ i, 0 < m i :=
    Fin.forall_fin_succ.mpr ⟨by norm_num [m],
      Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩⟩
  have hhall : ∀ I : Finset (Fin 3), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i) :=
    hall_Icc_zero_two_two_Icc (a := 2) (by norm_num) le_rfl
  have hIco_sub : Ico (0 : ℝ) 2 ⊆ rawVennAtom S {0} ∩ rawVennAtom S {0, 1} := by
    intro x hx
    have hxS0 : x ∈ S 0 := ⟨hx.1, hx.2.le⟩
    have hxS1 : x ∈ S 1 := ⟨hx.1, hx.2.le⟩
    have hxnotS2 : x ∉ S 2 := fun h ↦ hx.2.not_ge h.1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [hxS0]
    · intro hmem
      exact hxnotS2 (mem_iInter₂.mp hmem 2 (by simp))
    · simp [hxS0, hxS1]
    · intro hmem
      exact hxnotS2 (mem_iInter₂.mp hmem 2 (by simp))
  have hpos_inter : 0 < ν.real (rawVennAtom S {0} ∩ rawVennAtom S {0, 1}) := by
    have h2 : (2 : ℝ) = ν.real (Ico (0 : ℝ) 2) := by
      rw [measureReal_restrict_Icc_zero_three_Ico (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have hle : ν.real (Ico (0 : ℝ) 2) ≤ ν.real (rawVennAtom S {0} ∩ rawVennAtom S {0, 1}) :=
      measureReal_mono hIco_sub
    linarith
  have hnot_disj : ¬ Disjoint (rawVennAtom S {0}) (rawVennAtom S {0, 1}) :=
    not_disjoint_iff.mpr ⟨0, hIco_sub ⟨le_rfl, by norm_num⟩⟩
  exact ⟨‹_›, ‹_›, hA, hνpos, hSA, hS, hm, hhall, by simp, by simp, by decide, hnot_disj,
    hpos_inter⟩

/-- Explicit counterexample showing that an arbitrary valid level-$0$ disjoint choice $B_0$ at scale
$\xi = 1/100$ need not extend to a nested increasing sequence $B_i$ at dyadic scales $\xi / 2^i$,
even when all standing and local hypotheses of the finite Bollobás–Varopoulos theorem hold: on
$(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$ with $A = [0, 3]$,
$S = ([0, 2], [0, 1])$, and $m = (1, 1)$, choosing
$B_0 = ([0, 5/100] \cup (1, 187/100], (5/100, 97/100])$ satisfies all level-$0$ constraints but
leaves only measure $95/100$ in $S_1$ for coordinate $1$, contradicting the demand $98/100$ at
level $i = 2$. -/
theorem not_exists_nested_disjoint_dyadic_extension_example :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
    let A : Set ℝ := Icc (0 : ℝ) 3
    let S : Fin 2 → Set ℝ := ![Icc 0 2, Icc 0 1]
    let m : Fin 2 → ℝ := ![1, 1]
    let ξ : ℝ := 1 / 100
    let B₀ : Fin 2 → Set ℝ := ![Icc 0 (5 / 100) ∪ Ioc 1 (187 / 100), Ioc (5 / 100) (97 / 100)]
    IsFiniteMeasure ν ∧ IsAtomless ν ∧ MeasurableSet A ∧ 0 < ν.real A ∧
      (∀ i, S i ⊆ A) ∧ (∀ i, MeasurableSet (S i)) ∧ (∀ i, 0 < m i) ∧
      (∀ I : Finset (Fin 2), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i)) ∧
      (0 < ξ ∧ ∀ k, ξ ≤ m k / (2 ^ (2 + 1) + 1 : ℝ)) ∧
      ((∀ k, MeasurableSet (B₀ k)) ∧ Pairwise (fun k k' ↦ Disjoint (B₀ k) (B₀ k')) ∧
        (∀ k, B₀ k ⊆ S k) ∧ ∀ k, ν.real (B₀ k) = ξ * (shiftedDemand 2 m ξ k : ℝ)) ∧
      ¬ ∃ B : ℕ → Fin 2 → Set ℝ, B 0 = B₀ ∧ (∀ i k, B i k ⊆ B (i + 1) k) ∧
        (∀ i k, MeasurableSet (B i k)) ∧
        (∀ i, Pairwise (fun k k' ↦ Disjoint (B i k) (B i k'))) ∧
        (∀ i k, B i k ⊆ S k) ∧
        ∀ i k, ν.real (B i k) = (ξ / 2 ^ i) * (shiftedDemand 2 m (ξ / 2 ^ i) k : ℝ) := by
  intro ν A S m ξ B₀
  have : IsFiniteMeasure ν := restrict_Icc_zero_three_isFinite
  have : IsAtomless ν := IsAtomless.restrict measurableSet_Icc
  have hA : MeasurableSet A := measurableSet_Icc
  have hνpos : 0 < ν.real A := by
    rw [measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hSA : ∀ i, S i ⊆ A :=
    Fin.forall_fin_two.mpr ⟨Icc_subset_Icc (by norm_num) (by norm_num),
      Icc_subset_Icc (by norm_num) (by norm_num)⟩
  have hS : ∀ i, MeasurableSet (S i) :=
    Fin.forall_fin_two.mpr ⟨measurableSet_Icc, measurableSet_Icc⟩
  have hm : ∀ i, 0 < m i := Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩
  have hhall : ∀ I : Finset (Fin 2), ∑ i ∈ I, m i ≤ ν.real (⋃ i ∈ I, S i) := by
    intro I
    rcases I.eq_empty_or_nonempty with rfl | hI
    · simp
    · by_cases h0 : (0 : Fin 2) ∈ I
      · have hsub : Icc (0 : ℝ) 2 ⊆ ⋃ i ∈ I, S i := fun x hx ↦ mem_biUnion h0 hx
        have hsum_le : ∑ i ∈ I, m i ≤ 2 := by
          calc
            ∑ i ∈ I, m i ≤ ∑ i : Fin 2, m i :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ ↦ (hm i).le
            _ = 2 := by rw [Fin.sum_univ_two]; norm_num [m]
        have hν2 : (2 : ℝ) ≤ ν.real (⋃ i ∈ I, S i) := by
          calc
            (2 : ℝ) = ν.real (Icc 0 2) := by
              rw [measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num)]
              norm_num
            _ ≤ ν.real (⋃ i ∈ I, S i) := measureReal_mono hsub (measure_ne_top ν _)
        exact hsum_le.trans hν2
      · have hI1 : I = {1} := by
          ext i
          fin_cases i
          · simp [h0]
          · have h1 : (1 : Fin 2) ∈ I := by
              obtain ⟨j, hj⟩ := hI
              fin_cases j
              · exact (h0 hj).elim
              · exact hj
            simp [h1]
        subst hI1
        rw [Finset.sum_singleton, Finset.set_biUnion_singleton]
        change (1 : ℝ) ≤ ν.real (Icc 0 1)
        rw [measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num)]
        norm_num
  have hξ_cond : 0 < ξ ∧ ∀ k, ξ ≤ m k / (2 ^ (2 + 1) + 1 : ℝ) :=
    ⟨by norm_num [ξ], Fin.forall_fin_two.mpr ⟨by norm_num [ξ, m], by norm_num [ξ, m]⟩⟩
  have hB₀_meas : ∀ k, MeasurableSet (B₀ k) :=
    Fin.forall_fin_two.mpr ⟨measurableSet_Icc.union measurableSet_Ioc, measurableSet_Ioc⟩
  have hB₀_disj : Pairwise (fun k k' ↦ Disjoint (B₀ k) (B₀ k')) := by
    have hd01 : Disjoint (B₀ 0) (B₀ 1) := by
      rw [disjoint_left]
      rintro x (hx0 | hx0) hx1
      · linarith [hx0.2, hx1.1]
      · linarith [hx0.1, hx1.2]
    intro k k' hne
    fin_cases k <;> fin_cases k'
    · exact (hne rfl).elim
    · exact hd01
    · exact hd01.symm
    · exact (hne rfl).elim
  have hB₀_sub : ∀ k, B₀ k ⊆ S k := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine union_subset (Icc_subset_Icc (by norm_num) (by norm_num))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))
    · exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  have hd0 : (shiftedDemand 2 m ξ 0 : ℝ) = 92 := by
    rw [shiftedDemand_def]
    have h100 : ⌊m 0 / ξ⌋₊ = 100 := by
      rw [show m 0 / ξ = ((100 : ℕ) : ℝ) by norm_num [m, ξ]]
      exact Nat.floor_natCast 100
    rw [h100]
    norm_num
  have hd1 : (shiftedDemand 2 m ξ 1 : ℝ) = 92 := by
    rw [shiftedDemand_def]
    have h100 : ⌊m 1 / ξ⌋₊ = 100 := by
      rw [show m 1 / ξ = ((100 : ℕ) : ℝ) by norm_num [m, ξ]]
      exact Nat.floor_natCast 100
    rw [h100]
    norm_num
  have hB₀_eq : ∀ k, ν.real (B₀ k) = ξ * (shiftedDemand 2 m ξ k : ℝ) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hd_pieces : Disjoint (Icc (0 : ℝ) (5 / 100)) (Ioc 1 (187 / 100)) :=
        disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
      rw [show B₀ 0 = Icc 0 (5 / 100) ∪ Ioc 1 (187 / 100) from rfl,
        measureReal_union hd_pieces measurableSet_Ioc,
        measureReal_restrict_Icc_zero_three_Icc (by norm_num) (by norm_num) (by norm_num),
        measureReal_restrict_Icc_zero_three_Ioc (by norm_num) (by norm_num) (by norm_num), hd0]
      norm_num [ξ]
    · rw [show B₀ 1 = Ioc (5 / 100) (97 / 100) from rfl,
        measureReal_restrict_Icc_zero_three_Ioc (by norm_num) (by norm_num) (by norm_num), hd1]
      norm_num [ξ]
  refine ⟨‹_›, ‹_›, hA, hνpos, hSA, hS, hm, hhall, hξ_cond,
    ⟨hB₀_meas, hB₀_disj, hB₀_sub, hB₀_eq⟩, ?_⟩
  rintro ⟨B, hB0, hBmono, _, hBdisj, hBsub, hBeq⟩
  have h0_sub : Icc (0 : ℝ) (5 / 100) ⊆ B 2 0 := by
    have h01 : B₀ 0 ⊆ B 1 0 := hB0 ▸ hBmono 0 0
    have h12 : B 1 0 ⊆ B 2 0 := hBmono 1 0
    exact subset_union_left.trans (h01.trans h12)
  have h1_sub : B 2 1 ⊆ Ioc (5 / 100) 1 := by
    intro x hx
    have hxS : x ∈ Icc (0 : ℝ) 1 := hBsub 2 1 hx
    have hxnot : x ∉ Icc (0 : ℝ) (5 / 100) := fun h ↦
      disjoint_left.mp (hBdisj 2 (by decide : (0 : Fin 2) ≠ 1)) (h0_sub h) hx
    refine ⟨?_, hxS.2⟩
    by_contra hle
    exact hxnot ⟨hxS.1, not_lt.mp hle⟩
  have hle95 : ν.real (B 2 1) ≤ 95 / 100 := by
    calc
      ν.real (B 2 1) ≤ ν.real (Ioc (5 / 100) 1) := measureReal_mono h1_sub
      _ = 95 / 100 := by
          rw [measureReal_restrict_Icc_zero_three_Ioc (by norm_num) (by norm_num) (by norm_num)]
          norm_num
  have hd2 : (shiftedDemand 2 m (ξ / 2 ^ 2) 1 : ℝ) = 392 := by
    rw [shiftedDemand_def]
    have h400 : ⌊m 1 / (ξ / 2 ^ 2)⌋₊ = 400 := by
      rw [show m 1 / (ξ / 2 ^ 2) = ((400 : ℕ) : ℝ) by norm_num [m, ξ]]
      exact Nat.floor_natCast 400
    rw [h400]
    norm_num
  have heq98 : ν.real (B 2 1) = 98 / 100 := by
    rw [hBeq 2 1, hd2]
    norm_num [ξ]
  linarith

end Papers.arxiv_2110_11336
