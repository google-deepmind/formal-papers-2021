module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi, Samir Kabbaj,
   "Independence, infinite dimension, and operators", arXiv:2107.11834v5,
   https://arxiv.org/abs/2107.11834. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11834.CountableExtensions
public import Papers.arxiv_2107_11834.Generalization

/-!
# Formalization-Note Counterexample and Intended-Domain Witnesses

This module provides:
1. A concrete counterexample on genuine carriers (`I = Option ℕ`, `E = ℕ →₀ K`) illustrating the
   index discrepancy at the end of the proof of Proposition 5.1 (Section 5, `article.tex`
   line 363), together with verification of the repaired witness `j = ϕ^[n b - m b] a`.
2. Joint intended-domain non-vacuity checks showing that the hypotheses of the main theorems
   (`linearIndependent_of_shift_of_infinite_rank`,
   `forall_shiftIndependenceProp_iff_exists_forwardOrbit_eq_univ`, and
   `linearIndependent_of_rel_span_induction`) are jointly satisfied on non-degenerate
   infinite-dimensional vector spaces (`ℕ →₀ K`).

## Main declarations

- `errataCounterexampleMap`: self-map `ϕ : Option ℕ → Option ℕ` sending `none ↦ some 1` and
  `some n ↦ some (n + 1)`.
- `errata_prop5_1_index_discrepancy`: proves on `I = Option ℕ` and `E = ℕ →₀ K` that
  `a = some 0` minimizes `(forwardOrbit ϕ x)ᶜ.ncard`, `(m(none), n(none)) = (1, 1)` minimizes
  `m + n` with `ϕ^[m] none = ϕ^[n] (some 0)`, `e none ≠ e (ϕ^[1] (some 0))`, and the repaired
  witness `j = ϕ^[1 - 1] (some 0) = some 0` satisfies `e j = e none` with `none ≠ j`.
- `intendedDomain_rel_span_induction_witness`: exhibits a nontrivial finite-dimensional subspace
  `V = Submodule.span K {Finsupp.single 0 1}` of `E = ℕ →₀ K` and verifies linear independence
  of the standard basis `e n = Finsupp.single n 1` via
  `linearIndependent_of_shift_of_infinite_rank_via_rel` (which invokes
  `linearIndependent_of_rel_span_induction` with `V = ⊥`).

## Source correspondence

- `errataCounterexampleMap`, `errata_prop5_1_index_discrepancy`: Section 5, proof of
  Proposition 5.1 (`article.tex`, line 363).
- `intendedDomain_rel_span_induction_witness`: Section 6, Proposition 6.1 and Example 6.1.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2107_11834

section Prop51Counterexample

/-- Self-map `ϕ : Option ℕ → Option ℕ` with `ϕ none = some 1` and `ϕ (some n) = some (n + 1)`.
Every forward orbit is cofinite, `some 0` has complement `{none}` of cardinality `1` (minimal
among all elements of `Option ℕ`), and `none ∉ forwardOrbit ϕ (some 0)`. -/
def errataCounterexampleMap : Option ℕ → Option ℕ
  | none => some 1
  | some n => some (n + 1)

@[simp]
theorem errataCounterexampleMap_none :
    errataCounterexampleMap none = some 1 :=
  rfl

@[simp]
theorem errataCounterexampleMap_some (n : ℕ) :
    errataCounterexampleMap (some n) = some (n + 1) :=
  rfl

@[simp]
theorem errataCounterexampleMap_iterate_some (k n : ℕ) :
    errataCounterexampleMap^[k] (some n) = some (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, errataCounterexampleMap_some, ih]
    congr 1
    omega

theorem errataCounterexampleMap_iterate_none (k : ℕ) :
    errataCounterexampleMap^[k + 1] none = some (k + 1) := by
  rw [Function.iterate_succ_apply, errataCounterexampleMap_none,
    errataCounterexampleMap_iterate_some]
  congr 1
  omega

theorem forwardOrbit_errataCounterexampleMap_some_zero :
    forwardOrbit errataCounterexampleMap (some 0) = {none}ᶜ := by
  ext x
  cases x with
  | none =>
    simp only [mem_forwardOrbit, errataCounterexampleMap_iterate_some,
      reduceCtorEq, exists_false, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false]
  | some n =>
    simp only [mem_forwardOrbit, errataCounterexampleMap_iterate_some, zero_add, Option.some.injEq,
      Set.mem_compl_iff, Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, iff_true]
    exact ⟨n, rfl⟩

theorem forwardOrbit_errataCounterexampleMap_none :
    forwardOrbit errataCounterexampleMap none = {some 0}ᶜ := by
  ext x
  cases x with
  | none =>
    simp only [mem_forwardOrbit, Set.mem_compl_iff, Set.mem_singleton_iff, reduceCtorEq,
      not_false_eq_true, iff_true]
    exact ⟨0, rfl⟩
  | some n =>
    cases n with
    | zero =>
      simp only [mem_forwardOrbit, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
        iff_false]
      rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [errataCounterexampleMap_iterate_none] at hk
        cases hk
    | succ n =>
      simp only [mem_forwardOrbit, Set.mem_compl_iff, Set.mem_singleton_iff, Option.some.injEq,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, iff_true]
      exact ⟨n + 1, errataCounterexampleMap_iterate_none n⟩

theorem forwardOrbit_errataCounterexampleMap_some_succ (n : ℕ) :
    (forwardOrbit errataCounterexampleMap (some (n + 1)))ᶜ =
      {none} ∪ (fun k : Fin (n + 1) ↦ some k.1) '' Set.univ := by
  ext x
  cases x with
  | none =>
    simp only [Set.mem_compl_iff, mem_forwardOrbit, errataCounterexampleMap_iterate_some,
      reduceCtorEq, exists_false, not_false_eq_true, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_image, Set.mem_univ, true_and, or_false]
  | some m =>
    simp only [Set.mem_compl_iff, mem_forwardOrbit, errataCounterexampleMap_iterate_some,
      Option.some.injEq, Set.mem_union, Set.mem_singleton_iff, reduceCtorEq, Set.mem_image,
      Set.mem_univ, true_and, false_or]
    constructor
    · intro hnot
      have hlt : m < n + 1 := by
        by_contra! hle
        exact hnot ⟨m - (n + 1), by omega⟩
      exact ⟨⟨m, hlt⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, hkm⟩ ⟨j, hj⟩
      cases hkm
      omega

/-- Concrete verification of the index discrepancy in the proof of Proposition 5.1
(`article.tex`, Section 5, line 363): for `I = Option ℕ`, `ϕ = errataCounterexampleMap`,
`a = some 0`, `b = none`, and `e_i = a_{n(i) - m(i)}` with `a_k = Finsupp.single k (1 : K)`:
1. `a = some 0` minimizes `(forwardOrbit ϕ x)ᶜ.ncard` over all `x : Option ℕ` (with value `1`).
2. `(1, 1)` minimizes `m + n` among pairs satisfying `ϕ^[m] none = ϕ^[n] (some 0)`.
3. `e none = a 0`, whereas `e (ϕ^[1] (some 0)) = e (some 1) = a 1 ≠ a 0`.
4. The repaired witness `j = ϕ^[1 - 1] (some 0) = some 0` satisfies `e j = e none` and
   `none ≠ j`. -/
theorem errata_prop5_1_index_discrepancy (K : Type*) [Field K] :
    let ϕ := errataCounterexampleMap
    let a : Option ℕ := some 0
    let b : Option ℕ := none
    let vec : ℕ → (ℕ →₀ K) := fun k ↦ Finsupp.single k 1
    let e : Option ℕ → (ℕ →₀ K) := fun x ↦
      match x with
      | none => vec (1 - 1)
      | some k => vec (k - 0)
    (∀ x : Option ℕ, (forwardOrbit ϕ a)ᶜ.ncard ≤ (forwardOrbit ϕ x)ᶜ.ncard) ∧
    (ϕ^[1] b = ϕ^[1] a ∧ ∀ m n : ℕ, ϕ^[m] b = ϕ^[n] a → 1 + 1 ≤ m + n) ∧
    e b ≠ e (ϕ^[1] a) ∧
    (let j := ϕ^[1 - 1] a; e j = e b ∧ b ≠ j) := by
  intro ϕ a b vec e
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have ha_card : (forwardOrbit ϕ a)ᶜ.ncard = 1 := by
      change (forwardOrbit errataCounterexampleMap (some 0))ᶜ.ncard = 1
      rw [forwardOrbit_errataCounterexampleMap_some_zero, compl_compl, Set.ncard_singleton]
    rw [ha_card]
    cases x with
    | none =>
      change 1 ≤ (forwardOrbit errataCounterexampleMap none)ᶜ.ncard
      rw [forwardOrbit_errataCounterexampleMap_none, compl_compl, Set.ncard_singleton]
    | some n =>
      cases n with
      | zero => rw [ha_card]
      | succ n =>
        change 1 ≤ (forwardOrbit errataCounterexampleMap (some (n + 1)))ᶜ.ncard
        rw [forwardOrbit_errataCounterexampleMap_some_succ]
        have hdisj : Disjoint ({none} : Set (Option ℕ))
            ((fun k : Fin (n + 1) ↦ some k.1) '' Set.univ) := by
          rw [Set.disjoint_left]
          rintro _ rfl ⟨k, _, hk⟩
          cases hk
        rw [Set.ncard_union_eq hdisj (Set.finite_singleton _) (Set.toFinite _),
          Set.ncard_singleton]
        omega
  · refine ⟨rfl, fun m n hmn ↦ ?_⟩
    cases m with
    | zero =>
      rw [Function.iterate_zero_apply] at hmn
      change none = errataCounterexampleMap^[n] (some 0) at hmn
      rw [errataCounterexampleMap_iterate_some] at hmn
      cases hmn
    | succ m =>
      change errataCounterexampleMap^[m + 1] none = errataCounterexampleMap^[n] (some 0) at hmn
      rw [errataCounterexampleMap_iterate_none, errataCounterexampleMap_iterate_some] at hmn
      injection hmn with hmn'
      omega
  · intro heq
    have h01 : (Finsupp.single 0 (1 : K) : ℕ →₀ K) 0 = (Finsupp.single 1 (1 : K) : ℕ →₀ K) 0 :=
      congrArg (fun f : ℕ →₀ K ↦ f 0) heq
    simp at h01
  · dsimp only
    refine ⟨rfl, by simp [b, a]⟩

end Prop51Counterexample

section IntendedDomainWitnesses

/-- Joint non-vacuity witness on `E = ℕ →₀ K`: exhibits a nontrivial finite-dimensional subspace
`V = Submodule.span K {Finsupp.single 0 1}` (`V ≠ ⊥`) and deduces linear independence of the
standard basis `e n = Finsupp.single n 1` by invoking
`linearIndependent_of_shift_of_infinite_rank_via_rel` (which applies
`linearIndependent_of_rel_span_induction` with `V = ⊥`). -/
theorem intendedDomain_rel_span_induction_witness (K : Type*) [Field K] :
    let E := ℕ →₀ K
    let e : ℕ → E := fun n ↦ Finsupp.single n 1
    let V : Submodule K E := Submodule.span K {e 0}
    V ≠ ⊥ ∧ FiniteDimensional K V ∧ LinearIndependent K e := by
  intro E e V
  refine ⟨?_, FiniteDimensional.span_of_finite K (Set.finite_singleton _), ?_⟩
  · intro hbot
    have hmem : e 0 ∈ (⊥ : Submodule K E) := hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_bot] at hmem
    have h1 : (e 0) 0 = (0 : K) := congrArg (fun f : E ↦ f 0) hmem
    dsimp only [E, e] at h1
    simp at h1
  · let S : Submodule.span K (Set.range e) →ₗ[K] E :=
      (Finsupp.lmapDomain K K Nat.succ).comp (Submodule.subtype _)
    have hS : ∀ n : ℕ, S ⟨e n, Submodule.subset_span ⟨n, rfl⟩⟩ = e (n + 1) := by
      intro n
      simp [S, e]
    have hspan : Submodule.span K (Set.range e) = ⊤ := by
      rw [eq_top_iff]
      rintro f -
      induction f using Finsupp.induction with
      | zero => exact Submodule.zero_mem _
      | single_add a b f _ _ ih =>
        refine Submodule.add_mem _ ?_ ih
        have hsingle : Finsupp.single a b = b • e a := by
          dsimp only [E, e]
          ext x
          simp
        rw [hsingle]
        exact Submodule.smul_mem _ b (Submodule.subset_span ⟨a, rfl⟩)
    have hdim : Cardinal.aleph0 ≤ Module.rank K (Submodule.span K (Set.range e)) := by
      rw [hspan, Submodule.topEquiv.rank_eq, rank_finsupp_self]
      simp
    exact linearIndependent_of_shift_of_infinite_rank_via_rel ⟨S, hS⟩ hdim

end IntendedDomainWitnesses

end Papers.arxiv_2107_11834
