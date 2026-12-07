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
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Count

import PaperLib.Combinatorics.Hall.Multiplicity
import Mathlib.MeasureTheory.Measure.Real

/-!
# Background on Non-Atomic Measures and Weighted Hall Generalizations

This module formalizes the measure-theoretic and combinatorial preliminaries for Pittman's
constructive proof of the finite Bollobás–Varopoulos theorem (`arXiv:2110.11336v2`, Section 2):

1. Finiteness of atoms under $\sigma$-finite measures and the real-valued splitting
   characterization of `MeasureTheory.IsAtomless` on finite measure spaces.
2. Real-valued Sierpiński intermediate-value and finite prescribed-mass partition results for
   finite atomless measures (`Measure.real`).
3. Hall's matching theorem with multiplicities on `Set A` over a finite ambient type `A`, its
   uniformly weighted discrete-measure extension on $(A, 2^A, \eta)$ with $\eta(X) = \xi |X|$, and
   its equimeasurable disjoint-collection generalization on an arbitrary finite measure space.
4. Concrete non-vacuity witnesses on $\mathbb{R}$ equipped with Lebesgue measure restricted to
   $[0, 3]$ and the unit-interval family $\{[0, 1), [1, 2), [2, 3]\}$.

## Main declarations

- `Papers.arxiv_2110_11336.measure_lt_top_of_isAtom`,
  `Papers.arxiv_2110_11336.isAtomless_iff_measureReal_lt_lt`: finiteness of $\sigma$-finite
  atoms and real-valued characterization of atomlessness on finite measures.
- `Papers.arxiv_2110_11336.exists_measurableSet_subset_measureReal_eq`,
  `Papers.arxiv_2110_11336.exists_disjoint_measurableSet_iUnion_measureReal_eq`: real-valued
  Sierpiński subset selection and prescribed-mass finite measurable partitions.
- `Papers.arxiv_2110_11336.exists_disjoint_subset_ncard_eq_iff`: Hall's theorem with
  multiplicities for `Set A` families over a finite type `A`.
- `Papers.arxiv_2110_11336.discreteWeightedMeasure`,
  `Papers.arxiv_2110_11336.instIsFiniteMeasureDiscreteWeightedMeasure`,
  `Papers.arxiv_2110_11336.discreteWeightedMeasure_real_apply`,
  `Papers.arxiv_2110_11336.discreteWeightedMeasure_real_biUnion`,
  `Papers.arxiv_2110_11336.exists_disjoint_subset_discreteWeightedMeasure_eq_iff`: the weighted
  counting measure $\eta = \xi \cdot \mathrm{count}$ on $(A, 2^A)$ and its Hall characterization.
- `Papers.arxiv_2110_11336.measureReal_biUnion_subcollection_eq`,
  `Papers.arxiv_2110_11336.exists_disjoint_subcollection_measureReal_biUnion_eq_iff`,
  `Papers.arxiv_2110_11336.exists_disjoint_measurableSet_subset_of_subcollection_hall`:
  equimeasurable disjoint-collection Hall theorem and measurable union extraction.
- `Papers.arxiv_2110_11336.exists_disjoint_subcollection_Icc_zero_three`,
  `Papers.arxiv_2110_11336.not_exists_disjoint_subcollection_Icc_zero_three_two`,
  `Papers.arxiv_2110_11336.exists_disjoint_measurableSet_iUnion_Icc_zero_three`: concrete
  benchmarks on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$.

## Source correspondence

Corresponds to `Boll-Vara.tex`, Section 2:
- Section 2.1 prose (`Boll-Vara.tex`, line 100): `measure_lt_top_of_isAtom`,
  `isAtomless_iff_measureReal_lt_lt`.
- `\label{mcoro1}`: `exists_measurableSet_subset_measureReal_eq`.
- `\label{mcoro2}`: `exists_disjoint_measurableSet_iUnion_measureReal_eq`.
- `\label{Gcoro1}`: `exists_disjoint_subset_ncard_eq_iff`.
- `\label{Gcoro2}`: `discreteWeightedMeasure`, `discreteWeightedMeasure_def`,
  `instIsFiniteMeasureDiscreteWeightedMeasure`, `discreteWeightedMeasure_real_apply`,
  `discreteWeightedMeasure_real_biUnion`,
  `exists_disjoint_subset_discreteWeightedMeasure_eq_iff`.
- `\label{Gcoro3}`: `measureReal_biUnion_subcollection_eq`,
  `exists_disjoint_subcollection_measureReal_biUnion_eq_iff`,
  `exists_disjoint_measurableSet_subset_of_subcollection_hall`.
- Concrete benchmarks: `exists_disjoint_subcollection_Icc_zero_three`,
  `not_exists_disjoint_subcollection_Icc_zero_three_two`,
  `exists_disjoint_measurableSet_iUnion_Icc_zero_three`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2110_11336

/-! ### Non-atomic finite measures and Sierpiński partitions -/

/-- Every atom of a $\sigma$-finite measure $\nu$ has strictly finite measure $\nu(A) < \infty$. -/
theorem measure_lt_top_of_isAtom {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν]
    {A : Set Ω} (hA : ν.IsAtom A) : ν A < ∞ := by
  rcases hA with ⟨hAm, hApos, hAsub⟩
  obtain ⟨E, hE, hEA, hEpos, hEfin⟩ := Measure.exists_subset_measure_lt_top hAm hApos
  exact ((hAsub E hEA hE).resolve_left hEpos.ne') ▸ hEfin

private lemma measureReal_pos_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A : Set Ω} : 0 < ν.real A ↔ 0 < ν A := by
  rw [measureReal_def, ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top ν A)]

private lemma measureReal_lt_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A B : Set Ω} : ν.real B < ν.real A ↔ ν B < ν A := by
  rw [measureReal_def, measureReal_def,
    ENNReal.toReal_lt_toReal (measure_ne_top ν B) (measure_ne_top ν A)]

/-- A finite measure $\nu$ is atomless if and only if every measurable set $A$ with
$\nu_{\mathbb{R}}(A) > 0$ contains a measurable subset $B \subseteq A$ satisfying
$0 < \nu_{\mathbb{R}}(B) < \nu_{\mathbb{R}}(A)$. -/
theorem isAtomless_iff_measureReal_lt_lt {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] :
    IsAtomless ν ↔ ∀ ⦃A : Set Ω⦄, MeasurableSet A → 0 < ν.real A →
      ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < ν.real B ∧ ν.real B < ν.real A := by
  rw [isAtomless_iff]
  simp only [measureReal_pos_iff, measureReal_lt_iff]

/-- Real-valued Sierpiński subset theorem for a finite atomless measure $\nu$: for every measurable
set $A$ and every real number $c$ with $0 \le c \le \nu_{\mathbb{R}}(A)$, there exists a measurable
subset $B \subseteq A$ such that $\nu_{\mathbb{R}}(B) = c$. -/
theorem exists_measurableSet_subset_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] [IsAtomless ν] {A : Set Ω} (hA : MeasurableSet A)
    {c : ℝ} (hc₀ : 0 ≤ c) (hcA : c ≤ ν.real A) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ ν.real B = c := by
  have ht : ENNReal.ofReal c ≤ ν A := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hcA
  obtain ⟨B, hBm, hBA, hBeq⟩ := IsAtomless.exists_subset_measure_eq hA ht
  refine ⟨B, hBm, hBA, ?_⟩
  rw [measureReal_def, hBeq, ENNReal.toReal_ofReal hc₀]

/-- Real-valued finite prescribed-mass partition for a finite atomless measure $\nu$: if $A$ is
measurable with $\nu_{\mathbb{R}}(A) > 0$ and $r : \mathrm{Fin}\,n \to \mathbb{R}$ satisfies
$r_i > 0$ for all $i$ and $\sum_{i=0}^{n-1} r_i = \nu_{\mathbb{R}}(A)$, then $A$ decomposes into
pairwise disjoint measurable sets $R_i$ with $\bigcup_i R_i = A$ and $\nu_{\mathbb{R}}(R_i) = r_i$
for every $i$. -/
theorem exists_disjoint_measurableSet_iUnion_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] [IsAtomless ν] {A : Set Ω} (hA : MeasurableSet A)
    (hApos : 0 < ν.real A) {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hsum : ∑ i, r i = ν.real A) :
    ∃ R : Fin n → Set Ω, (∀ i, MeasurableSet (R i)) ∧
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ (⋃ i, R i) = A ∧ ∀ i, ν.real (R i) = r i := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    exact hApos.ne hsum
  have hsum_ennreal : ∑ i ∈ (Finset.univ : Finset (Fin n)), ENNReal.ofReal (r i) = ν A := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hr i).le, hsum, ofReal_measureReal]
  obtain ⟨R, hR_meas, hR_disj, hR_union, hR_eq⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hA (measure_lt_top ν A) huniv_ne hsum_ennreal
  refine ⟨R, fun i ↦ hR_meas i (Finset.mem_univ i),
    fun i j hij ↦ hR_disj (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij,
    by simpa using hR_union, fun i ↦ ?_⟩
  rw [measureReal_def, hR_eq i (Finset.mem_univ i), ENNReal.toReal_ofReal (hr i).le]

/-! ### Hall's matching theorem with multiplicities and weighted discrete measures -/

/-- Hall's matching theorem with multiplicities for set families on a finite type $A$: given
subsets $S : \mathrm{Fin}\,n \to \mathrm{Set}\,A$ and demands $d : \mathrm{Fin}\,n \to \mathbb{N}$,
there exist pairwise disjoint subsets $D_k \subseteq S_k$ with $|D_k| = d_k$ for all $k$ if and
only if $\sum_{i \in I} d_i \le |\bigcup_{i \in I} S_i|$ for every index subset
$I \subseteq \mathrm{Fin}\,n$. -/
theorem exists_disjoint_subset_ncard_eq_iff {A : Type*} [Finite A] {n : ℕ} (S : Fin n → Set A)
    (d : Fin n → ℕ) :
    (∃ D : Fin n → Set A, Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧ (∀ k, D k ⊆ S k) ∧
      ∀ k, (D k).ncard = d k) ↔
      ∀ I : Finset (Fin n), ∑ i ∈ I, d i ≤ (⋃ i ∈ I, S i).ncard := by
  classical
  cases nonempty_fintype A
  let E : Fin n → Finset A := fun i ↦ (S i).toFinset
  have hcard_union : ∀ I : Finset (Fin n), (⋃ i ∈ I, S i).ncard = (I.biUnion E).card := fun I ↦ by
    have hcoe : ((I.biUnion E : Finset A) : Set A) = ⋃ i ∈ I, S i := by
      rw [Finset.coe_biUnion]
      exact iUnion₂_congr fun i _ ↦ Set.coe_toFinset (S i)
    rw [← hcoe, Set.ncard_coe_finset]
  rw [(forall_congr' fun I ↦ by rw [hcard_union I]),
    Finset.all_sum_le_biUnion_card_iff_exists_disjoint_subset_card_eq E d]
  constructor
  · rintro ⟨D, hD_disj, hD_sub, hD_card⟩
    refine ⟨fun i ↦ (D i).toFinset, fun i j hij ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [Function.onFun, ← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
      exact hD_disj hij
    · exact Set.toFinset_subset_toFinset.mpr (hD_sub k)
    · rw [← Set.ncard_eq_toFinset_card' (D k), hD_card k]
  · rintro ⟨V, hV_disj, hV_sub, hV_card⟩
    refine ⟨fun i ↦ (V i : Set A), fun i j hij ↦ Finset.disjoint_coe.mpr (hV_disj hij),
      fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa only [E, Set.coe_toFinset] using Finset.coe_subset.mpr (hV_sub k)
    · rw [Set.ncard_coe_finset, hV_card k]

/-- The uniformly weighted counting measure $\eta = \mathrm{ofReal}(\xi) \cdot \mathrm{count}$ on a
measurable space $A$. On a finite discrete measurable space $(A, 2^A)$ with $\xi \ge 0$, every
subset $X \subseteq A$ has real measure $\eta_{\mathbb{R}}(X) = \xi |X|$. -/
noncomputable def discreteWeightedMeasure (A : Type*) [MeasurableSpace A] (ξ : ℝ) : Measure A :=
  ENNReal.ofReal ξ • Measure.count

/-- Definitional expansion of `discreteWeightedMeasure`. -/
theorem discreteWeightedMeasure_def (A : Type*) [MeasurableSpace A] (ξ : ℝ) :
    discreteWeightedMeasure A ξ = ENNReal.ofReal ξ • Measure.count := by
  rfl

/-- On a finite discrete measurable space $(A, 2^A)$, `discreteWeightedMeasure A ξ` is a finite
measure for every real parameter $\xi$. -/
instance instIsFiniteMeasureDiscreteWeightedMeasure (A : Type*) [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (ξ : ℝ) : IsFiniteMeasure (discreteWeightedMeasure A ξ) := by
  refine ⟨?_⟩
  rw [discreteWeightedMeasure_def, smul_apply,
    Measure.count_apply_finite' (Set.toFinite Set.univ)
      (DiscreteMeasurableSpace.forall_measurableSet Set.univ), smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)

/-- On a finite discrete measurable space $(A, 2^A)$ with $\xi \ge 0$, the real-valued weighted
counting measure evaluates to $\eta_{\mathbb{R}}(X) = \xi |X|$ on every subset $X \subseteq A$. -/
@[simp, grind =]
theorem discreteWeightedMeasure_real_apply {A : Type*} [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {ξ : ℝ} (hξ : 0 ≤ ξ) (X : Set A) :
    (discreteWeightedMeasure A ξ).real X = ξ * (X.ncard : ℝ) := by
  rw [discreteWeightedMeasure_def, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hξ,
    measureReal_def,
    Measure.count_apply_finite' (Set.toFinite X) (DiscreteMeasurableSpace.forall_measurableSet X),
    ENNReal.toReal_natCast, ← Set.ncard_eq_toFinset_card X (Set.toFinite X)]

/-- On a finite discrete measurable space $(A, 2^A)$ with $\xi \ge 0$, the real-valued weighted
counting measure of an indexed union $\bigcup_{i \in I} S_i$ equals
$\xi |\bigcup_{i \in I} S_i|$. -/
theorem discreteWeightedMeasure_real_biUnion {A : Type*} [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {n : ℕ} (S : Fin n → Set A) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (I : Finset (Fin n)) :
    (discreteWeightedMeasure A ξ).real (⋃ i ∈ I, S i) = ξ * ((⋃ i ∈ I, S i).ncard : ℝ) :=
  discreteWeightedMeasure_real_apply hξ (⋃ i ∈ I, S i)

/-- Weighted discrete-measure Hall theorem on $(A, 2^A, \eta)$ for $\xi > 0$: given subsets
$S : \mathrm{Fin}\,n \to \mathrm{Set}\,A$ and demands $d : \mathrm{Fin}\,n \to \mathbb{N}$, there
exist pairwise disjoint subsets $D_k \subseteq S_k$ with $\eta_{\mathbb{R}}(D_k) = \xi d_k$ for all
$k$ if and only if $\xi \sum_{i \in I} d_i \le \eta_{\mathbb{R}}(\bigcup_{i \in I} S_i)$ for every
$I \subseteq \mathrm{Fin}\,n$. -/
theorem exists_disjoint_subset_discreteWeightedMeasure_eq_iff {A : Type*} [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {n : ℕ} (S : Fin n → Set A) (d : Fin n → ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    (∃ D : Fin n → Set A, Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧ (∀ k, D k ⊆ S k) ∧
      ∀ k, (discreteWeightedMeasure A ξ).real (D k) = ξ * (d k : ℝ)) ↔
      ∀ I : Finset (Fin n),
        ξ * ∑ i ∈ I, (d i : ℝ) ≤ (discreteWeightedMeasure A ξ).real (⋃ i ∈ I, S i) := by
  have hlhs : ∀ D : Fin n → Set A,
      (∀ k, (discreteWeightedMeasure A ξ).real (D k) = ξ * (d k : ℝ)) ↔
        ∀ k, (D k).ncard = d k := fun D ↦
    forall_congr' fun k ↦ by
      rw [discreteWeightedMeasure_real_apply hξ.le, mul_right_inj' hξ.ne', Nat.cast_inj]
  have hrhs : ∀ I : Finset (Fin n),
      (ξ * ∑ i ∈ I, (d i : ℝ) ≤ (discreteWeightedMeasure A ξ).real (⋃ i ∈ I, S i)) ↔
        ∑ i ∈ I, d i ≤ (⋃ i ∈ I, S i).ncard := fun I ↦ by
    rw [discreteWeightedMeasure_real_biUnion S hξ.le I, mul_le_mul_iff_right₀ hξ, ← Nat.cast_sum,
      Nat.cast_le]
  simpa only [hlhs, hrhs] using exists_disjoint_subset_ncard_eq_iff S d

/-! ### Equimeasurable disjoint collections on general finite measure spaces -/

private lemma measureReal_biUnion_eq_mul_ncard {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {ξ : ℝ} {𝒜 : Set (Set Ω)} (h𝒜_fin : 𝒜.Finite)
    (h𝒜_meas : ∀ B ∈ 𝒜, MeasurableSet B) (h𝒜_disj : 𝒜.PairwiseDisjoint id)
    (h𝒜_eq : ∀ B ∈ 𝒜, ν.real B = ξ) {𝒟 : Set (Set Ω)} (h𝒟 : 𝒟 ⊆ 𝒜) :
    ν.real (⋃ B ∈ 𝒟, B) = ξ * (𝒟.ncard : ℝ) := by
  have h𝒟_fin : 𝒟.Finite := h𝒜_fin.subset h𝒟
  have hunion : (⋃ B ∈ 𝒟, B) = ⋃ B ∈ h𝒟_fin.toFinset, B := by
    ext x
    simp only [mem_iUnion, Set.Finite.mem_toFinset]
  rw [hunion, measureReal_biUnion_finset]
  · have hsum : ∑ B ∈ h𝒟_fin.toFinset, ν.real B = ∑ _B ∈ h𝒟_fin.toFinset, ξ :=
      Finset.sum_congr rfl fun B hB ↦ h𝒜_eq B (h𝒟 (h𝒟_fin.mem_toFinset.mp hB))
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card 𝒟 h𝒟_fin]
  · rw [Set.Finite.coe_toFinset]
    exact h𝒜_disj.subset h𝒟
  · exact fun B hB ↦ h𝒜_meas B (h𝒟 (h𝒟_fin.mem_toFinset.mp hB))

/-- For a finite pairwise disjoint collection $\mathcal{A}$ of measurable sets each of real measure
$\nu_{\mathbb{R}}(B) = \xi$ and subcollections $\alpha_k \subseteq \mathcal{A}$, the union over
$i \in I$ of $\bigcup_{B \in \alpha_i} B$ has real measure
$\xi |\bigcup_{i \in I} \alpha_i|$. -/
theorem measureReal_biUnion_subcollection_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {ξ : ℝ} {𝒜 : Set (Set Ω)} (h𝒜_fin : 𝒜.Finite)
    (h𝒜_meas : ∀ B ∈ 𝒜, MeasurableSet B) (h𝒜_disj : 𝒜.PairwiseDisjoint id)
    (h𝒜_eq : ∀ B ∈ 𝒜, ν.real B = ξ) {n : ℕ} {α : Fin n → Set (Set Ω)}
    (hα : ∀ k, α k ⊆ 𝒜) (I : Finset (Fin n)) :
    ν.real (⋃ i ∈ I, ⋃ B ∈ α i, B) = ξ * ((⋃ i ∈ I, α i).ncard : ℝ) := by
  have hunion : (⋃ i ∈ I, ⋃ B ∈ α i, B) = ⋃ B ∈ (⋃ i ∈ I, α i), B := by
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, hi, B, hB, hx⟩ ↦ ⟨B, ⟨i, hi, hB⟩, hx⟩,
      fun ⟨B, ⟨i, hi, hB⟩, hx⟩ ↦ ⟨i, hi, B, hB, hx⟩⟩
  rw [hunion]
  exact measureReal_biUnion_eq_mul_ncard h𝒜_fin h𝒜_meas h𝒜_disj h𝒜_eq
    (iUnion₂_subset fun i _ ↦ hα i)

/-- Equimeasurable disjoint-collection Hall theorem on a finite measure space $(\Omega, \nu)$: for
$\xi > 0$, a finite pairwise disjoint collection $\mathcal{A}$ of measurable sets with
$\nu_{\mathbb{R}}(B) = \xi$ for all $B \in \mathcal{A}$, subcollections
$\alpha_k \subseteq \mathcal{A}$, and demands $d_k \in \mathbb{N}$, there exist pairwise disjoint
subcollections $D_k \subseteq \alpha_k$ satisfying
$\nu_{\mathbb{R}}(\bigcup_{B \in D_k} B) = \xi d_k$ for all $k$ if and only if
$\xi \sum_{i \in I} d_i \le \nu_{\mathbb{R}}(\bigcup_{i \in I} \bigcup_{B \in \alpha_i} B)$ for
every $I \subseteq \mathrm{Fin}\,n$. -/
theorem exists_disjoint_subcollection_measureReal_biUnion_eq_iff {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {ξ : ℝ} (hξ : 0 < ξ) {𝒜 : Set (Set Ω)}
    (h𝒜_fin : 𝒜.Finite) (h𝒜_meas : ∀ B ∈ 𝒜, MeasurableSet B)
    (h𝒜_disj : 𝒜.PairwiseDisjoint id) (h𝒜_eq : ∀ B ∈ 𝒜, ν.real B = ξ) {n : ℕ}
    {α : Fin n → Set (Set Ω)} (hα : ∀ k, α k ⊆ 𝒜) (d : Fin n → ℕ) :
    (∃ D : Fin n → Set (Set Ω), Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
      (∀ k, D k ⊆ α k) ∧ ∀ k, ν.real (⋃ B ∈ D k, B) = ξ * (d k : ℝ)) ↔
      ∀ I : Finset (Fin n), ξ * ∑ i ∈ I, (d i : ℝ) ≤ ν.real (⋃ i ∈ I, ⋃ B ∈ α i, B) := by
  have : Finite 𝒜 := h𝒜_fin.to_subtype
  let : MeasurableSpace 𝒜 := ⊤
  have : DiscreteMeasurableSpace 𝒜 := ⟨fun _ ↦ trivial⟩
  let S : Fin n → Set 𝒜 := fun k ↦ Subtype.val ⁻¹' α k
  have hS_img : ∀ k, Subtype.val '' S k = α k := fun k ↦
    image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe_subtype, ofPred_mem_eq] using hα k)
  have hη_eq : ∀ X : Set 𝒜,
      (discreteWeightedMeasure 𝒜 ξ).real X = ν.real (⋃ B ∈ Subtype.val '' X, B) := fun X ↦ by
    rw [discreteWeightedMeasure_real_apply hξ.le X,
      measureReal_biUnion_eq_mul_ncard h𝒜_fin h𝒜_meas h𝒜_disj h𝒜_eq (Subtype.coe_image_subset 𝒜 X),
      ncard_image_of_injective X Subtype.coe_injective]
  have hrhs : ∀ I : Finset (Fin n),
      (discreteWeightedMeasure 𝒜 ξ).real (⋃ i ∈ I, S i) = ν.real (⋃ i ∈ I, ⋃ B ∈ α i, B) :=
    fun I ↦ by
      have himg_union : Subtype.val '' (⋃ i ∈ I, S i) = ⋃ i ∈ I, α i := by
        rw [image_iUnion₂]
        exact iUnion₂_congr fun i _ ↦ hS_img i
      rw [discreteWeightedMeasure_real_biUnion S hξ.le I,
        measureReal_biUnion_subcollection_eq h𝒜_fin h𝒜_meas h𝒜_disj h𝒜_eq hα I, ← himg_union,
        ncard_image_of_injective _ Subtype.coe_injective]
  rw [← (exists_disjoint_subset_discreteWeightedMeasure_eq_iff S d hξ).trans
    (forall_congr' fun I ↦ by rw [hrhs I])]
  constructor
  · rintro ⟨D, hD_disj, hD_sub, hD_meas⟩
    have hD_img : ∀ k, Subtype.val '' (Subtype.val ⁻¹' D k : Set 𝒜) = D k := fun k ↦
      image_preimage_eq_iff.mpr
        (by simpa only [Subtype.range_coe_subtype, ofPred_mem_eq] using (hD_sub k).trans (hα k))
    refine ⟨fun k ↦ Subtype.val ⁻¹' D k, fun i j hij ↦ (hD_disj hij).preimage Subtype.val,
      fun k ↦ preimage_mono (hD_sub k), fun k ↦ ?_⟩
    rw [hη_eq, hD_img k, hD_meas k]
  · rintro ⟨D', hD'_disj, hD'_sub, hD'_meas⟩
    refine ⟨fun k ↦ Subtype.val '' D' k,
      fun i j hij ↦ disjoint_image_of_injective Subtype.coe_injective (hD'_disj hij),
      fun k ↦ (image_mono (hD'_sub k)).trans_eq (hS_img k), fun k ↦ ?_⟩
    rw [← hη_eq, hD'_meas k]

/-- Measurable-set union corollary of the equimeasurable subcollection Hall theorem: under the Hall
expansion bound
$\xi \sum_{i \in I} d_i \le \nu_{\mathbb{R}}(\bigcup_{i \in I} \bigcup_{B \in \alpha_i} B)$
for all $I \subseteq \mathrm{Fin}\,n$, taking $B_k = \bigcup_{E \in D_k} E$ yields pairwise
disjoint measurable subsets $B_k \subseteq \bigcup_{E \in \alpha_k} E$ of exact real measures
$\nu_{\mathbb{R}}(B_k) = \xi d_k$. -/
theorem exists_disjoint_measurableSet_subset_of_subcollection_hall {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {ξ : ℝ} (hξ : 0 < ξ)
    {𝒜 : Set (Set Ω)} (h𝒜_fin : 𝒜.Finite) (h𝒜_meas : ∀ B ∈ 𝒜, MeasurableSet B)
    (h𝒜_disj : 𝒜.PairwiseDisjoint id) (h𝒜_eq : ∀ B ∈ 𝒜, ν.real B = ξ) {n : ℕ}
    {α : Fin n → Set (Set Ω)} (hα : ∀ k, α k ⊆ 𝒜) {d : Fin n → ℕ}
    (hhall : ∀ I : Finset (Fin n), ξ * ∑ i ∈ I, (d i : ℝ) ≤ ν.real (⋃ i ∈ I, ⋃ B ∈ α i, B)) :
    ∃ B : Fin n → Set Ω, (∀ k, MeasurableSet (B k)) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ (∀ k, B k ⊆ ⋃ E ∈ α k, E) ∧
      ∀ k, ν.real (B k) = ξ * (d k : ℝ) := by
  obtain ⟨D, hD_disj, hD_sub, hD_eq⟩ :=
    (exists_disjoint_subcollection_measureReal_biUnion_eq_iff hξ h𝒜_fin h𝒜_meas h𝒜_disj h𝒜_eq
      hα d).mpr hhall
  refine ⟨fun k ↦ ⋃ E ∈ D k, E, fun k ↦ ?_, fun i j hij ↦ ?_,
    fun k ↦ biUnion_mono (hD_sub k) fun _ _ ↦ Subset.rfl, hD_eq⟩
  · exact (h𝒜_fin.subset ((hD_sub k).trans (hα k))).measurableSet_biUnion
      fun E hE ↦ h𝒜_meas E (hα k (hD_sub k hE))
  · dsimp only
    rw [disjoint_iUnion₂_left]
    intro E hEi
    rw [disjoint_iUnion₂_right]
    intro F hFj
    have hEF : E ≠ F := fun h ↦ disjoint_left.mp (hD_disj hij) hEi (h ▸ hFj)
    exact h𝒜_disj (hα i (hD_sub i hEi)) (hα j (hD_sub j hFj)) hEF

/-! ### Concrete non-vacuity benchmarks on `[0, 3]` -/

private lemma restrict_Icc_zero_three_isFinite :
    IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 3)) := by
  have : Fact (volume (Icc (0 : ℝ) 3) < ∞) := ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

private lemma unitIntervals_pairwiseDisjoint :
    ({Ico (0 : ℝ) 1, Ico (1 : ℝ) 2, Icc (2 : ℝ) 3} : Set (Set ℝ)).PairwiseDisjoint id := by
  have hd01 : Disjoint (Ico (0 : ℝ) 1) (Ico (1 : ℝ) 2) :=
    disjoint_left.mpr fun x hx0 hx1 ↦ hx0.2.not_ge hx1.1
  have hd02 : Disjoint (Ico (0 : ℝ) 1) (Icc (2 : ℝ) 3) :=
    disjoint_left.mpr fun x hx0 hx2 ↦ (hx0.2.trans_le (by norm_num)).not_ge hx2.1
  have hd12 : Disjoint (Ico (1 : ℝ) 2) (Icc (2 : ℝ) 3) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ hx1.2.not_ge hx2.1
  rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) hAB
  · exact (hAB rfl).elim
  · exact hd01
  · exact hd02
  · exact hd01.symm
  · exact (hAB rfl).elim
  · exact hd12
  · exact hd02.symm
  · exact hd12.symm
  · exact (hAB rfl).elim

private lemma unitIntervals_measureReal_eq :
    ∀ B ∈ ({Ico (0 : ℝ) 1, Ico (1 : ℝ) 2, Icc (2 : ℝ) 3} : Set (Set ℝ)),
      (volume.restrict (Icc (0 : ℝ) 3)).real B = 1 := by
  rintro B (rfl | rfl | rfl)
  · rw [measureReal_restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))),
      measureReal_def, Real.volume_Ico]
    norm_num
  · rw [measureReal_restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))),
      measureReal_def, Real.volume_Ico]
    norm_num
  · rw [measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_left (by norm_num)),
      measureReal_def, Real.volume_Icc]
    norm_num

private lemma unitIntervals_subcollection_subset :
    ∀ k : Fin 2,
      (![{Ico (0 : ℝ) 1, Ico (1 : ℝ) 2}, {Ico (1 : ℝ) 2, Icc (2 : ℝ) 3}] :
        Fin 2 → Set (Set ℝ)) k ⊆
        {Ico (0 : ℝ) 1, Ico (1 : ℝ) 2, Icc (2 : ℝ) 3} :=
  Fin.forall_fin_two.mpr
    ⟨by rintro B (rfl | rfl) <;> simp, by rintro B (rfl | rfl) <;> simp⟩

/-- Positive concrete benchmark on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$: for
the three disjoint unit-measure intervals $\mathcal{A} = \{[0, 1), [1, 2), [2, 3]\}$, overlapping
subcollections $\alpha_0 = \{[0, 1), [1, 2)\}$ and $\alpha_1 = \{[1, 2), [2, 3]\}$, and demands
$(1, 2)$, `exists_disjoint_subcollection_measureReal_biUnion_eq_iff` produces disjoint
subcollections $D_k \subseteq \alpha_k$ of measures $(1, 2)$. -/
theorem exists_disjoint_subcollection_Icc_zero_three :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
    let α : Fin 2 → Set (Set ℝ) :=
      ![{Ico (0 : ℝ) 1, Ico (1 : ℝ) 2}, {Ico (1 : ℝ) 2, Icc (2 : ℝ) 3}]
    ∃ D : Fin 2 → Set (Set ℝ), Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
      (∀ k, D k ⊆ α k) ∧ ∀ k, ν.real (⋃ B ∈ D k, B) = 1 * (((![1, 2] : Fin 2 → ℕ) k : ℝ)) := by
  intro ν α
  have : IsFiniteMeasure ν := restrict_Icc_zero_three_isFinite
  let 𝒜 : Set (Set ℝ) := {Ico (0 : ℝ) 1, Ico (1 : ℝ) 2, Icc (2 : ℝ) 3}
  have h𝒜_fin : 𝒜.Finite := by simp [𝒜]
  have h𝒜_meas : ∀ B ∈ 𝒜, MeasurableSet B := by
    rintro B (rfl | rfl | rfl)
    · exact measurableSet_Ico
    · exact measurableSet_Ico
    · exact measurableSet_Icc
  have h01 : Ico (0 : ℝ) 1 ≠ Ico (1 : ℝ) 2 := fun h ↦ by
    have hmem : (0 : ℝ) ∈ Ico (1 : ℝ) 2 := h ▸ left_mem_Ico.mpr zero_lt_one
    norm_num at hmem
  have h12 : Ico (1 : ℝ) 2 ≠ Icc (2 : ℝ) 3 := fun h ↦ by
    have hmem : (1 : ℝ) ∈ Icc (2 : ℝ) 3 := h ▸ left_mem_Ico.mpr one_lt_two
    norm_num at hmem
  have h02 : Ico (0 : ℝ) 1 ≠ Icc (2 : ℝ) 3 := fun h ↦ by
    have hmem : (0 : ℝ) ∈ Icc (2 : ℝ) 3 := h ▸ left_mem_Ico.mpr zero_lt_one
    norm_num at hmem
  refine (exists_disjoint_subcollection_measureReal_biUnion_eq_iff (ν := ν) zero_lt_one h𝒜_fin
    h𝒜_meas unitIntervals_pairwiseDisjoint unitIntervals_measureReal_eq
    unitIntervals_subcollection_subset ![1, 2]).mpr fun I ↦ ?_
  rw [measureReal_biUnion_subcollection_eq h𝒜_fin h𝒜_meas unitIntervals_pairwiseDisjoint
    unitIntervals_measureReal_eq unitIntervals_subcollection_subset I]
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · have hI : I = {0, 1} := by
      ext i
      revert i
      exact Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩
    subst hI
    have hunion : (⋃ i ∈ ({0, 1} : Finset (Fin 2)), α i) = 𝒜 := by
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
      ext B
      simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_union,
        mem_insert_iff, mem_singleton_iff, 𝒜]
      tauto
    have hcard3 : 𝒜.ncard = 3 := by
      dsimp only [𝒜]
      rw [ncard_insert_of_notMem (by simp [h01, h02]), ncard_pair h12]
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hunion, hcard3]
    norm_num
  · have hI : I = {0} := by
      ext i
      revert i
      exact Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩
    subst hI
    have hunion : (⋃ i ∈ ({0} : Finset (Fin 2)), α i) = {Ico (0 : ℝ) 1, Ico (1 : ℝ) 2} := by
      simp [α]
    rw [hunion, ncard_pair h01]
    norm_num
  · have hI : I = {1} := by
      ext i
      revert i
      exact Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩
    subst hI
    have hunion : (⋃ i ∈ ({1} : Finset (Fin 2)), α i) = {Ico (1 : ℝ) 2, Icc (2 : ℝ) 3} := by
      simp [α]
    rw [hunion, ncard_pair h12]
    norm_num
  · have hI : I = ∅ := Finset.eq_empty_of_forall_notMem (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    subst hI
    simp

/-- Negative concrete benchmark on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$: for
the same unit-interval collection $\mathcal{A} = \{[0, 1), [1, 2), [2, 3]\}$ and overlapping
subcollections $\alpha_0, \alpha_1$, uniform demand $(2, 2)$ violates the Hall bound on the full
index set ($4 > 3$), so no disjoint subcollections $D_k \subseteq \alpha_k$ of measure $2$ exist. -/
theorem not_exists_disjoint_subcollection_Icc_zero_three_two :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
    let α : Fin 2 → Set (Set ℝ) :=
      ![{Ico (0 : ℝ) 1, Ico (1 : ℝ) 2}, {Ico (1 : ℝ) 2, Icc (2 : ℝ) 3}]
    ¬ ∃ D : Fin 2 → Set (Set ℝ), Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
      (∀ k, D k ⊆ α k) ∧ ∀ k, ν.real (⋃ B ∈ D k, B) = 1 * (2 : ℝ) := by
  intro ν α hex
  have : IsFiniteMeasure ν := restrict_Icc_zero_three_isFinite
  let 𝒜 : Set (Set ℝ) := {Ico (0 : ℝ) 1, Ico (1 : ℝ) 2, Icc (2 : ℝ) 3}
  have h𝒜_fin : 𝒜.Finite := by simp [𝒜]
  have h𝒜_meas : ∀ B ∈ 𝒜, MeasurableSet B := by
    rintro B (rfl | rfl | rfl)
    · exact measurableSet_Ico
    · exact measurableSet_Ico
    · exact measurableSet_Icc
  have hhall := (exists_disjoint_subcollection_measureReal_biUnion_eq_iff (ν := ν) (α := α)
    zero_lt_one h𝒜_fin h𝒜_meas unitIntervals_pairwiseDisjoint unitIntervals_measureReal_eq
    unitIntervals_subcollection_subset (fun _ ↦ 2)).mp hex Finset.univ
  have hle3 : ν.real (⋃ i, ⋃ B ∈ α i, B) ≤ 3 := by
    calc
      ν.real (⋃ i, ⋃ B ∈ α i, B) ≤ ν.real univ := measureReal_mono (subset_univ _)
      _ = 3 := by
        rw [measureReal_restrict_apply_univ, measureReal_def, Real.volume_Icc]
        norm_num
  rw [Fin.sum_univ_two] at hhall
  norm_num at hhall
  linarith

/-- Atomless partition benchmark on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda|_{[0, 3]})$:
`exists_disjoint_measurableSet_iUnion_measureReal_eq` partitions $[0, 3]$ into two disjoint Borel
subsets of exact Lebesgue measures $1$ and $2$. -/
theorem exists_disjoint_measurableSet_iUnion_Icc_zero_three :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
    ∃ R : Fin 2 → Set ℝ, (∀ i, MeasurableSet (R i)) ∧
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ (⋃ i, R i) = Icc (0 : ℝ) 3 ∧
      ∀ i, ν.real (R i) = (![1, 2] : Fin 2 → ℝ) i := by
  intro ν
  have : IsFiniteMeasure ν := restrict_Icc_zero_three_isFinite
  have : IsAtomless ν := IsAtomless.restrict measurableSet_Icc
  have hν_eq : ν.real (Icc (0 : ℝ) 3) = 3 := by
    rw [measureReal_restrict_apply_self, measureReal_def, Real.volume_Icc]
    norm_num
  exact exists_disjoint_measurableSet_iUnion_measureReal_eq (ν := ν) measurableSet_Icc
    (by linarith) (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
    (by rw [Fin.sum_univ_two, hν_eq]; norm_num)

end Papers.arxiv_2110_11336
