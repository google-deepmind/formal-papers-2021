module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Maxwell, "Generalising Kapranov's
   theorem for tropical geometry over hyperfields", arXiv:2108.01524,
   https://arxiv.org/abs/2108.01524, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.018.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01524.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Root Multiplicities at Zero and over the Krasner Hyperfield

This module establishes the general formula for root multiplicity at `0` over any
`KrasnerHyperfield` together with the complete root-multiplicity, multiplicity-equality,
multiplicity-bound, and linear-factor inheritance theory over `KrasnerHyper` (`𝕂`), used in
Section 4 of James Maxwell, *Generalising Kapranov's theorem for tropical geometry over hyperfields*
(`arXiv:2108.01524v3`, *Journal of Algebra* 637 (2024)), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01524.rootMult_zero_eq_min_support`: over any `KrasnerHyperfield`, the root
  multiplicity of `0` in a nonzero univariate polynomial `p` equals the minimal exponent in
  `p.support`.
- `Papers.arxiv_2108_01524.rootMult_krasnerHyper_zero`,
  `Papers.arxiv_2108_01524.rootMult_krasnerHyper_one`: exact root multiplicities at `0` (`k`) and
  `1` (`p.natDegree - k`) over `KrasnerHyper`.
- `Papers.arxiv_2108_01524.krasnerHyper_hasMultiplicityEquality`,
  `Papers.arxiv_2108_01524.krasnerHyper_hasMultiplicityBound`,
  `Papers.arxiv_2108_01524.krasnerHyper_hasInheritance`: multiplicity equality, multiplicity
  bound, and linear-factor inheritance over `KrasnerHyper`.

## Source correspondence

`main.tex` (`arXiv:2108.01524v3`):
- Section 2.4 (`\label{multidef}`, Remark on `𝕂`, `𝕊`, `𝕋` multiplicities, lines 364–386) and
  Section 4 (`\label{PKeg}`, Conjectures on doubly distributive hyperfields, lines 665–689).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_01524

open Hyperstructure

private noncomputable def shiftOne {H : Type*} [Zero H] (q : HyperPoly H) : HyperPoly H :=
  HyperPoly.ofFin (n := q.natDegree + 1) fun k ↦
    match (k : ℕ) with
    | 0 => 0
    | j + 1 => q.coeff j

private lemma coeff_shiftOne_zero {H : Type*} [Zero H] (q : HyperPoly H) :
    (shiftOne q).coeff 0 = 0 := by
  simp [shiftOne]

private lemma coeff_shiftOne_succ {H : Type*} [Zero H] (q : HyperPoly H) (j : ℕ) :
    (shiftOne q).coeff (j + 1) = q.coeff j := by
  simp only [shiftOne, HyperPoly.coeff_ofFin]
  split_ifs with h
  · rfl
  · exact (HyperPoly.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma shiftOne_injective {H : Type*} [Zero H] :
    Function.Injective (shiftOne (H := H)) := by
  intro q₁ q₂ h
  ext j
  simpa [coeff_shiftOne_succ] using congrArg (fun r ↦ r.coeff (j + 1)) h

private noncomputable def unshiftOne {H : Type*} [Zero H] (p : HyperPoly H) : HyperPoly H :=
  HyperPoly.ofFin (n := p.natDegree) fun j ↦ p.coeff ((j : ℕ) + 1)

private lemma coeff_unshiftOne {H : Type*} [Zero H] (p : HyperPoly H) (j : ℕ) :
    (unshiftOne p).coeff j = p.coeff (j + 1) := by
  simp only [unshiftOne, HyperPoly.coeff_ofFin]
  split_ifs with h
  · rfl
  · exact (HyperPoly.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma shiftOne_unshiftOne {H : Type*} [Zero H] {p : HyperPoly H} (hp0 : p.coeff 0 = 0) :
    shiftOne (unshiftOne p) = p := by
  ext k
  cases k with
  | zero => rw [coeff_shiftOne_zero, hp0]
  | succ j => rw [coeff_shiftOne_succ, coeff_unshiftOne]

private lemma mem_hmul_linearFactor_zero_iff {H : Type*} [KrasnerHyperfield H]
    {r q : HyperPoly H} :
    r ∈ HyperPoly.hmul (HyperPoly.linearFactor (0 : H)) q ↔ r = shiftOne q := by
  rw [HyperPoly.mem_hmul_linearFactor_iff, Polygroup.neg_zero]
  simp only [zero_mul, Polygroup.hadd_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, hs⟩ ↦ HyperPoly.ext fun k ↦ ?_, fun h ↦ ?_⟩
  · cases k with
    | zero => rw [h0, coeff_shiftOne_zero]
    | succ j => rw [hs j, coeff_shiftOne_succ]
  · subst h
    exact ⟨coeff_shiftOne_zero q, coeff_shiftOne_succ q⟩

private lemma mem_hmul_linearFactor_shiftOne_iff {H : Type*} [KrasnerHyperfield H]
    {a : H} {r q : HyperPoly H} :
    r ∈ HyperPoly.hmul (HyperPoly.linearFactor a) (shiftOne q) ↔
      ∃ u ∈ HyperPoly.hmul (HyperPoly.linearFactor a) q, r = shiftOne u := by
  constructor
  · intro hr
    rw [HyperPoly.mem_hmul_linearFactor_iff] at hr
    rcases hr with ⟨hr0, hrs⟩
    rw [coeff_shiftOne_zero, mul_zero] at hr0
    have hr1 : r.coeff 1 = (-a) * q.coeff 0 := by
      have h1 := hrs 0
      rw [coeff_shiftOne_zero, coeff_shiftOne_succ, Polygroup.zero_hadd,
        Set.mem_singleton_iff] at h1
      exact h1
    refine ⟨unshiftOne r, HyperPoly.mem_hmul_linearFactor_iff.mpr ⟨?_, fun k ↦ ?_⟩,
      (shiftOne_unshiftOne hr0).symm⟩
    · rw [coeff_unshiftOne, hr1]
    · simpa [coeff_unshiftOne, coeff_shiftOne_succ] using hrs (k + 1)
  · rintro ⟨u, hu, rfl⟩
    rw [HyperPoly.mem_hmul_linearFactor_iff] at hu ⊢
    rcases hu with ⟨hu0, hus⟩
    refine ⟨by rw [coeff_shiftOne_zero, coeff_shiftOne_zero, mul_zero], fun k ↦ ?_⟩
    cases k with
    | zero =>
      rw [coeff_shiftOne_succ, coeff_shiftOne_zero, coeff_shiftOne_succ, Polygroup.zero_hadd,
        Set.mem_singleton_iff]
      exact hu0
    | succ m =>
      simpa [coeff_shiftOne_succ] using hus m

private lemma shiftOne_mem_hmulLinearFactors {H : Type*} [KrasnerHyperfield H]
    {l : List H} {p q : HyperPoly H} (h : p ∈ HyperPoly.hmulLinearFactors l q) :
    shiftOne p ∈ HyperPoly.hmulLinearFactors l (shiftOne q) := by
  induction l generalizing p with
  | nil =>
    rw [HyperPoly.hmulLinearFactors_nil, Set.mem_singleton_iff] at h ⊢
    exact congrArg shiftOne h
  | cons a as ih =>
    rw [HyperPoly.hmulLinearFactors_cons, Set.mem_iUnion₂] at h ⊢
    rcases h with ⟨r, hr, hp⟩
    refine ⟨shiftOne r, ih hr, ?_⟩
    exact mem_hmul_linearFactor_shiftOne_iff.mpr ⟨p, hp, rfl⟩

private lemma shiftOne_iterate_mem_hmulLinearFactors {H : Type*} [KrasnerHyperfield H]
    (m : ℕ) {l : List H} {p q : HyperPoly H} (h : p ∈ HyperPoly.hmulLinearFactors l q) :
    shiftOne^[m] p ∈ HyperPoly.hmulLinearFactors l (shiftOne^[m] q) := by
  induction m generalizing p q with
  | zero => simpa using h
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact shiftOne_mem_hmulLinearFactors (ih h)

private lemma hmulLinearFactors_swap_zero {H : Type*} [KrasnerHyperfield H]
    (a : H) (l : List H) (q : HyperPoly H) :
    HyperPoly.hmulLinearFactors (a :: 0 :: l) q =
      HyperPoly.hmulLinearFactors (0 :: a :: l) q := by
  ext p
  simp only [HyperPoly.hmulLinearFactors_cons, Set.mem_iUnion₂, mem_hmul_linearFactor_zero_iff]
  constructor
  · rintro ⟨r, ⟨s, hs, rfl⟩, hp⟩
    rcases mem_hmul_linearFactor_shiftOne_iff.mp hp with ⟨u, hu, rfl⟩
    exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
  · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
    exact ⟨shiftOne s, ⟨s, hs, rfl⟩, mem_hmul_linearFactor_shiftOne_iff.mpr ⟨u, hu, rfl⟩⟩

private lemma hmulLinearFactors_swap_replicate_zero {H : Type*} [KrasnerHyperfield H]
    (a : H) (m : ℕ) (l : List H) (q : HyperPoly H) :
    HyperPoly.hmulLinearFactors (a :: (List.replicate m 0 ++ l)) q =
      HyperPoly.hmulLinearFactors (List.replicate m 0 ++ a :: l) q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [hmulLinearFactors_swap_zero, HyperPoly.hmulLinearFactors_cons (0 : H), ih,
      ← HyperPoly.hmulLinearFactors_cons]

private lemma hmulLinearFactors_krasner_sort (l : List KrasnerHyper)
    (q : HyperPoly KrasnerHyper) :
    HyperPoly.hmulLinearFactors l q =
      HyperPoly.hmulLinearFactors
        (List.replicate (l.count 0) 0 ++ List.replicate (l.count 1) 1) q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases KrasnerHyper.eq_zero_or_eq_one x with rfl | rfl
    · have hc0 : (0 :: xs : List KrasnerHyper).count 0 = xs.count 0 + 1 := by simp
      have hc1 : (0 :: xs : List KrasnerHyper).count 1 = xs.count 1 :=
        List.count_cons_of_ne KrasnerHyper.zero_ne_one
      rw [hc0, hc1, List.replicate_succ, List.cons_append]
      simp only [HyperPoly.hmulLinearFactors_cons, ih]
    · have hc0 : (1 :: xs : List KrasnerHyper).count 0 = xs.count 0 :=
        List.count_cons_of_ne KrasnerHyper.one_ne_zero
      have hc1 : (1 :: xs : List KrasnerHyper).count 1 = xs.count 1 + 1 := by simp
      rw [hc0, hc1, List.replicate_succ, ← hmulLinearFactors_swap_replicate_zero]
      simp only [HyperPoly.hmulLinearFactors_cons, ih]

private def ordZero {H : Type*} [Zero H] (p : HyperPoly H) : ℕ :=
  if h : p.support.Nonempty then p.support.min' h else 0

private lemma ordZero_eq_min' {H : Type*} [Zero H] {p : HyperPoly H}
    (hne : p.support.Nonempty) : ordZero p = p.support.min' hne := by
  simp [ordZero, hne]

private lemma ordZero_mem_support {H : Type*} [Zero H] {p : HyperPoly H} (hp : p ≠ 0) :
    ordZero p ∈ p.support := by
  have hne : p.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hp)
  rw [ordZero_eq_min' hne]
  exact Finset.min'_mem p.support hne

private lemma ordZero_le_of_coeff_ne_zero {H : Type*} [Zero H] {p : HyperPoly H} {k : ℕ}
    (hk : p.coeff k ≠ 0) : ordZero p ≤ k := by
  have hk_mem : k ∈ p.support := HyperPoly.mem_support_iff.mpr hk
  rw [ordZero_eq_min' ⟨k, hk_mem⟩]
  exact Finset.min'_le p.support k hk_mem

private lemma coeff_eq_zero_of_lt_ordZero {H : Type*} [Zero H] {p : HyperPoly H} {k : ℕ}
    (hk : k < ordZero p) : p.coeff k = 0 := by
  by_contra hne
  exact not_le_of_gt hk (ordZero_le_of_coeff_ne_zero hne)

private lemma ordZero_le_natDegree {H : Type*} [Zero H] {p : HyperPoly H} (hp : p ≠ 0) :
    ordZero p ≤ p.natDegree :=
  HyperPoly.le_natDegree_of_ne_zero (HyperPoly.mem_support_iff.mp (ordZero_mem_support hp))

private lemma ordZero_shiftOne {H : Type*} [Zero H] {q : HyperPoly H} (hq : q ≠ 0) :
    ordZero (shiftOne q) = ordZero q + 1 := by
  have hsq : shiftOne q ≠ 0 := fun h ↦ hq <| by
    ext j
    simpa [coeff_shiftOne_succ] using congrArg (fun r ↦ r.coeff (j + 1)) h
  apply le_antisymm
  · exact ordZero_le_of_coeff_ne_zero (by
      rw [coeff_shiftOne_succ]
      exact HyperPoly.mem_support_iff.mp (ordZero_mem_support hq))
  · have hmem := HyperPoly.mem_support_iff.mp (ordZero_mem_support hsq)
    cases h : ordZero (shiftOne q) with
    | zero =>
      rw [h, coeff_shiftOne_zero] at hmem
      exact absurd rfl hmem
    | succ j =>
      rw [h, coeff_shiftOne_succ] at hmem
      exact Nat.succ_le_succ (ordZero_le_of_coeff_ne_zero hmem)

/-- Over any Krasner hyperfield `H`, the root multiplicity of `0` in a nonzero univariate
polynomial `p` equals the minimal exponent in `p.support`. -/
theorem rootMult_zero_eq_min_support {H : Type*} [KrasnerHyperfield H] {p : HyperPoly H}
    (hp : p ≠ 0) :
    p.rootMult 0 =
      p.support.min' (Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hp)) := by
  rw [← ordZero_eq_min']
  suffices ∀ n : ℕ, ∀ r : HyperPoly H, r ≠ 0 → r.natDegree = n → r.rootMult 0 = ordZero r from
    this p.natDegree p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr hdeg
    by_cases hc0 : r.coeff 0 = 0
    · have h0var : (0 : H) ∈ r.variety := HyperPoly.zero_mem_variety_iff.mpr hc0
      let q := unshiftOne r
      have hrq : shiftOne q = r := shiftOne_unshiftOne hc0
      have hmem_q : r ∈ HyperPoly.hmul (HyperPoly.linearFactor 0) q :=
        mem_hmul_linearFactor_zero_iff.mpr hrq.symm
      obtain ⟨hq0, hdeg_eq⟩ :=
        HyperPoly.ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hr hmem_q
      have hset : {u : HyperPoly H | r ∈ HyperPoly.hmul (HyperPoly.linearFactor 0) u} = {q} := by
        ext u
        rw [Set.mem_ofPred_eq, mem_hmul_linearFactor_zero_iff, Set.mem_singleton_iff, ← hrq]
        exact ⟨fun h ↦ shiftOne_injective h.symm, fun h ↦ h ▸ rfl⟩
      rw [HyperPoly.rootMult_of_mem_variety hr h0var, hset, Set.image_singleton, csSup_singleton,
        ih q.natDegree (by omega) q hq0 rfl, ← hrq, ordZero_shiftOne hq0, add_comm]
    · have hnot : (0 : H) ∉ r.variety := mt HyperPoly.zero_mem_variety_iff.mp hc0
      have hord0 : ordZero r = 0 := Nat.eq_zero_of_le_zero (ordZero_le_of_coeff_ne_zero hc0)
      rw [HyperPoly.rootMult_of_notMem_variety hnot, hord0]

/-- Over `KrasnerHyper`, the root multiplicity of `0` in a nonzero polynomial `p` is the minimal
exponent in `p.support`. -/
theorem rootMult_krasnerHyper_zero {p : HyperPoly KrasnerHyper} (hp : p ≠ 0) :
    p.rootMult 0 =
      p.support.min' (Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hp)) :=
  rootMult_zero_eq_min_support hp

private lemma ordZero_eq_of_mem_hmul_linearFactor_one_krasner {r q : HyperPoly KrasnerHyper}
    (hr : r ≠ 0) (hm : r ∈ HyperPoly.hmul (HyperPoly.linearFactor 1) q) :
    ordZero r = ordZero q := by
  obtain ⟨hq, -⟩ := HyperPoly.ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hr hm
  rw [HyperPoly.mem_hmul_linearFactor_iff, KrasnerHyper.neg_eq_self] at hm
  rcases hm with ⟨hc0, hcs⟩
  have hq_zero_of_r : ∀ m : ℕ, (∀ i < m, r.coeff i = 0) → ∀ i < m, q.coeff i = 0 := by
    intro m
    induction m with
    | zero => intro _ i hi; omega
    | succ m ihm =>
      intro hrm
      have hprev := ihm fun i hi ↦ hrm i (Nat.lt_succ_of_lt hi)
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hprev i hlt
      · cases i with
        | zero =>
          have h0 := hrm 0 Nat.zero_lt_one
          simpa [one_mul] using hc0.symm.trans h0
        | succ j =>
          have hj := hprev j (Nat.lt_succ_self j)
          have hstep := hcs j
          rw [hrm (j + 1) (Nat.lt_succ_self _), hj, one_mul, KrasnerHyper.hadd_zero_left,
            Set.mem_singleton_iff] at hstep
          exact hstep.symm
  apply le_antisymm
  · by_contra hgt
    have hlt : ordZero q < ordZero r := Nat.lt_of_not_ge hgt
    have hqz := hq_zero_of_r (ordZero r) (fun i hi ↦ coeff_eq_zero_of_lt_ordZero hi)
      (ordZero q) hlt
    exact (HyperPoly.mem_support_iff.mp (ordZero_mem_support hq)) hqz
  · by_contra hgt
    have hlt : ordZero r < ordZero q := Nat.lt_of_not_ge hgt
    have hrz : r.coeff (ordZero r) = 0 := by
      cases h : ordZero r with
      | zero =>
        rw [h] at hlt
        rw [hc0, coeff_eq_zero_of_lt_ordZero hlt, mul_zero]
      | succ j =>
        rw [h] at hlt
        have hj1 : q.coeff j = 0 := coeff_eq_zero_of_lt_ordZero (by omega)
        have hj2 : q.coeff (j + 1) = 0 := coeff_eq_zero_of_lt_ordZero hlt
        have hstep := hcs j
        rw [hj1, hj2, mul_zero, KrasnerHyper.hadd_zero_left, Set.mem_singleton_iff] at hstep
        exact hstep
    exact (HyperPoly.mem_support_iff.mp (ordZero_mem_support hr)) hrz

private lemma exists_mem_hmul_linearFactor_one_krasner {r : HyperPoly KrasnerHyper}
    (hc0 : r.coeff 0 = 1) (hdeg : 1 ≤ r.natDegree) :
    ∃ u : HyperPoly KrasnerHyper,
      u.coeff 0 = 1 ∧ u.natDegree = r.natDegree - 1 ∧
        r ∈ HyperPoly.hmul (HyperPoly.linearFactor 1) u := by
  let d := r.natDegree - 1
  let u : HyperPoly KrasnerHyper := HyperPoly.ofFin (n := d) fun _ ↦ 1
  have hu0 : u.coeff 0 = 1 := by simp [u]
  have hud : u.coeff d = 1 := by simp [u]
  have hu_deg : u.natDegree = d := le_antisymm (natDegree_ofFin_le _)
    (HyperPoly.le_natDegree_of_ne_zero (hud ▸ KrasnerHyper.one_ne_zero))
  refine ⟨u, hu0, hu_deg, HyperPoly.mem_hmul_linearFactor_iff.mpr ?_⟩
  rw [KrasnerHyper.neg_eq_self]
  refine ⟨by rw [one_mul, hc0, hu0], fun k ↦ ?_⟩
  rw [one_mul]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · have hk1 : u.coeff k = 1 := by simp [u, show k < d + 1 by omega]
    have hk2 : u.coeff (k + 1) = 1 := by simp [u, show k + 1 < d + 1 by omega]
    rw [hk1, hk2, KrasnerHyper.hadd_one_one]
    rcases KrasnerHyper.eq_zero_or_eq_one (r.coeff (k + 1)) with h0 | h1
    · rw [h0]; exact Set.mem_insert 0 {1}
    · rw [h1]; exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
  · have hk2 : u.coeff (d + 1) = 0 := by simp [u]
    have hr_ne : r ≠ 0 := fun h ↦ by simp [h] at hdeg
    have hrd : r.coeff (d + 1) = 1 := by
      have hcd : d + 1 = r.natDegree := by omega
      rw [hcd]
      exact (KrasnerHyper.eq_zero_or_eq_one _).resolve_left
        (HyperPoly.coeff_natDegree_ne_zero hr_ne)
    rw [hud, hk2, KrasnerHyper.hadd_zero_right, hrd]
    exact Set.mem_singleton 1
  · have hk1 : u.coeff k = 0 := by simp [u, show ¬ k < d + 1 by omega]
    have hk2 : u.coeff (k + 1) = 0 := by simp [u, show ¬ k + 1 < d + 1 by omega]
    have hrk : r.coeff (k + 1) = 0 :=
      HyperPoly.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hk1, hk2, KrasnerHyper.hadd_zero_left, hrk]
    exact Set.mem_singleton 0

private lemma exists_mem_hmulLinearFactors_replicate_one_krasner (m : ℕ) :
    ∀ r : HyperPoly KrasnerHyper, r.coeff 0 = 1 → m ≤ r.natDegree →
      ∃ u : HyperPoly KrasnerHyper,
        r ∈ HyperPoly.hmulLinearFactors (List.replicate m 1) u := by
  induction m with
  | zero =>
    intro r _ _
    exact ⟨r, by simp⟩
  | succ m ih =>
    intro r hc0 hm
    obtain ⟨u₁, hu₁0, hu₁deg, hru₁⟩ :=
      exists_mem_hmul_linearFactor_one_krasner hc0 (by omega)
    obtain ⟨u, hu⟩ := ih u₁ hu₁0 (by omega)
    refine ⟨u, ?_⟩
    rw [List.replicate_succ, HyperPoly.hmulLinearFactors_cons, Set.mem_iUnion₂]
    exact ⟨u₁, hu, hru₁⟩

private lemma hmulLinearFactors_replicate_zero_mem {H : Type*} [KrasnerHyperfield H]
    (m : ℕ) (l : List H) (q p : HyperPoly H) (hp : p ∈ HyperPoly.hmulLinearFactors l q) :
    shiftOne^[m] p ∈ HyperPoly.hmulLinearFactors (List.replicate m 0 ++ l) q := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, Function.iterate_succ_apply',
      HyperPoly.hmulLinearFactors_cons, Set.mem_iUnion₂]
    exact ⟨shiftOne^[m] p, ih, mem_hmul_linearFactor_zero_iff.mpr rfl⟩

private lemma unshiftOne_iterate_properties {H : Type*} [Zero H] (m : ℕ) :
    ∀ p : HyperPoly H, p ≠ 0 → m ≤ ordZero p →
      let q := unshiftOne^[m] p
      shiftOne^[m] q = p ∧ q ≠ 0 ∧ ordZero q = ordZero p - m ∧
        q.natDegree = p.natDegree - m := by
  induction m with
  | zero =>
    intro p hp _
    simp [hp]
  | succ m ih =>
    intro p hp hm
    have hc0 : p.coeff 0 = 0 := coeff_eq_zero_of_lt_ordZero (by omega)
    let p₁ := unshiftOne p
    have hp₁_shift : shiftOne p₁ = p := shiftOne_unshiftOne hc0
    have hp₁_ne : p₁ ≠ 0 := fun h ↦ hp <| by
      rw [← hp₁_shift, h]
      ext (_ | _) <;> simp [shiftOne]
    have hp₁_ord : ordZero p = ordZero p₁ + 1 := by
      rw [← hp₁_shift, ordZero_shiftOne hp₁_ne]
    have hp₁_deg : p.natDegree = p₁.natDegree + 1 := by
      apply le_antisymm
      · refine HyperPoly.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        cases k with
        | zero => omega
        | succ j =>
          rw [← hp₁_shift, coeff_shiftOne_succ]
          exact HyperPoly.coeff_eq_zero_of_natDegree_lt (by omega)
      · have hne := HyperPoly.coeff_natDegree_ne_zero hp₁_ne
        rw [← coeff_shiftOne_succ p₁, hp₁_shift] at hne
        exact HyperPoly.le_natDegree_of_ne_zero hne
    obtain ⟨hsh, hq_ne, hq_ord, hq_deg⟩ := ih p₁ hp₁_ne (by omega)
    have hit : unshiftOne^[m + 1] p = unshiftOne^[m] p₁ :=
      Function.iterate_succ_apply unshiftOne m p
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hit, Function.iterate_succ_apply', hsh, hp₁_shift]
    · rwa [hit]
    · rw [hit, hq_ord]; omega
    · rw [hit, hq_deg]; omega

/-- Over `KrasnerHyper`, the root multiplicity of `1` in a nonzero polynomial `p` equals
`p.natDegree - k`, where `k` is the minimal exponent in `p.support`. -/
theorem rootMult_krasnerHyper_one {p : HyperPoly KrasnerHyper} (hp : p ≠ 0) :
    p.rootMult 1 = p.natDegree - p.support.min'
      (Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hp)) := by
  rw [← ordZero_eq_min']
  apply le_antisymm
  · suffices ∀ n : ℕ, ∀ r : HyperPoly KrasnerHyper, r ≠ 0 → r.natDegree = n →
        r.rootMult 1 ≤ r.natDegree - ordZero r from
      this p.natDegree p hp rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr hdeg
      by_cases h1 : (1 : KrasnerHyper) ∈ r.variety
      · obtain ⟨q, hrq, hmult⟩ := HyperPoly.exists_mem_hmul_linearFactor_rootMult_eq hr h1
        obtain ⟨hq, hrdeg⟩ := HyperPoly.ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hr hrq
        have hord := ordZero_eq_of_mem_hmul_linearFactor_one_krasner hr hrq
        have hqle := ordZero_le_natDegree hq
        have hih := ih q.natDegree (by omega) q hq rfl
        omega
      · rw [HyperPoly.rootMult_of_notMem_variety h1]
        exact Nat.zero_le _
  · let k := ordZero p
    obtain ⟨hsh, hp₁_ne, hp₁_ord, hp₁_deg⟩ := unshiftOne_iterate_properties k p hp le_rfl
    let p₁ := unshiftOne^[k] p
    have hp₁_c0 : p₁.coeff 0 = 1 := by
      have hmem : 0 ∈ p₁.support := by
        have h0 : ordZero p₁ = 0 := by dsimp [p₁]; omega
        exact h0 ▸ ordZero_mem_support hp₁_ne
      exact (KrasnerHyper.eq_zero_or_eq_one _).resolve_left (HyperPoly.mem_support_iff.mp hmem)
    obtain ⟨u, hu⟩ := exists_mem_hmulLinearFactors_replicate_one_krasner (p.natDegree - k) p₁
      hp₁_c0 (le_of_eq hp₁_deg.symm)
    have hshift := shiftOne_iterate_mem_hmulLinearFactors k hu
    rw [hsh] at hshift
    exact HyperPoly.le_rootMult_of_mem_hmulLinearFactors_replicate hp hshift

/-- The Krasner hyperfield `KrasnerHyper` (`𝕂`) satisfies the multiplicity equality
`∑' a, p.rootMult a = p.natDegree` for every nonzero univariate polynomial `p`. -/
theorem krasnerHyper_hasMultiplicityEquality : HyperPoly.HasMultiplicityEquality KrasnerHyper := by
  rw [HyperPoly.hasMultiplicityEquality_iff]
  intro p hp
  have hfin : (Finset.univ : Finset KrasnerHyper) = {0, 1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact KrasnerHyper.eq_zero_or_eq_one x
  rw [HyperPoly.totalRootMult_def, tsum_fintype, hfin,
    Finset.sum_pair KrasnerHyper.zero_ne_one, rootMult_krasnerHyper_zero hp,
    rootMult_krasnerHyper_one hp, ← ordZero_eq_min', ← Nat.cast_add,
    Nat.add_sub_of_le (ordZero_le_natDegree hp)]

/-- The Krasner hyperfield `KrasnerHyper` (`𝕂`) satisfies the multiplicity bound. -/
theorem krasnerHyper_hasMultiplicityBound : HyperPoly.HasMultiplicityBound KrasnerHyper :=
  krasnerHyper_hasMultiplicityEquality.hasMultiplicityBound

/-- The Krasner hyperfield `KrasnerHyper` (`𝕂`) satisfies the inheritance property. -/
theorem krasnerHyper_hasInheritance : HyperPoly.HasInheritance KrasnerHyper := by
  classical
  rw [HyperPoly.hasInheritance_iff]
  intro p hp
  rw [HyperPoly.hasInheritanceAt_iff]
  intro l hcount _
  let k := ordZero p
  have hc0 : l.count 0 ≤ k :=
    (hcount 0).trans_eq ((rootMult_krasnerHyper_zero hp).trans (ordZero_eq_min' _).symm)
  have hc1 : l.count 1 ≤ p.natDegree - k :=
    (hcount 1).trans_eq ((rootMult_krasnerHyper_one hp).trans
      (congrArg (p.natDegree - ·) (ordZero_eq_min' _).symm))
  obtain ⟨hsh, hp₁_ne, hp₁_ord, hp₁_deg⟩ := unshiftOne_iterate_properties k p hp le_rfl
  let p₁ := unshiftOne^[k] p
  have hp₁_c0 : p₁.coeff 0 = 1 := by
    have hmem : 0 ∈ p₁.support := by
      have h0 : ordZero p₁ = 0 := by dsimp [p₁]; omega
      exact h0 ▸ ordZero_mem_support hp₁_ne
    exact (KrasnerHyper.eq_zero_or_eq_one _).resolve_left (HyperPoly.mem_support_iff.mp hmem)
  obtain ⟨u₁, hu₁⟩ := exists_mem_hmulLinearFactors_replicate_one_krasner (l.count 1) p₁ hp₁_c0
    (hc1.trans (le_of_eq hp₁_deg.symm))
  have hsub := shiftOne_iterate_mem_hmulLinearFactors (k - l.count 0) hu₁
  have hall := hmulLinearFactors_replicate_zero_mem (l.count 0) (List.replicate (l.count 1) 1)
    (shiftOne^[k - l.count 0] u₁) (shiftOne^[k - l.count 0] p₁) hsub
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hc0, hsh] at hall
  exact ⟨shiftOne^[k - l.count 0] u₁, (hmulLinearFactors_krasner_sort l _).symm ▸ hall⟩

end Papers.arxiv_2108_01524
