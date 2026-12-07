module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Morphic Words, Automatic Sequences, and Concrete Substitutions

This module develops the morphic-word and automatic-sequence bridges for Shuo Li,
*Zeckendorf expansion, Dirichlet series and infinite series involving the infinite Fibonacci word*
(`arXiv:2106.05672v2`), in Lean with standard axioms, building directly on the canonical
`PaperLib` theories:

* `FreeMonoid.IsInfiniteFixedPoint`, `FreeMonoid.IsProlongableAt`, `FreeMonoid.morphicFixedPoint`
  (`PaperLib.Combinatorics.Words.BlockSubstitution`);
* `List.fibonacciSubst`, `List.fibonacciWordIter`, `List.fibonacciWord`
  (`PaperLib.Combinatorics.Words.FibonacciWord`);
* `TauCeti.UniformMorphism`, `TauCeti.IsAutomatic`
  (`PaperLib.Computability.AutomaticSequence.UniformMorphism`);
* `TauCeti.thueMorse`, `TauCeti.isAutomatic_thueMorse`
  (`PaperLib.Computability.AutomaticSequence.ThueMorse`).

## Main declarations

* **Free-monoid fixed-point bridges**: `isInfiniteFixedPoint_of_blocks`,
  `isInfiniteFixedPoint_comp_of_map_eq`, `isInfiniteFixedPoint_uniformMorphism`.
* **Non-vacuous finite-alphabet predicates and Thue–Morse**: `IsMorphicSeq`,
  `IsMorphicSeq.finite_range`, `not_isMorphicSeq_id`, `IsUniformMorphicSeq`,
  `isUniformMorphicSeq_iff_exists_uniformMorphism`, `IsUniformMorphicSeq.isMorphicSeq`,
  `not_isUniformMorphicSeq_id`, `isUniformMorphicSeq_thueMorse`, `isMorphicSeq_thueMorse`.
* **Infinite Fibonacci word and swapped-morphism discrepancy**: `fibMorphism`,
  `isProlongableAt_fibMorphism`, `isInfiniteFixedPoint_fibonacciWord`,
  `morphicFixedPoint_fibMorphism_eq`, `eq_fibonacciWord_of_isInfiniteFixedPoint`,
  `existsUnique_infiniteFixedPoint_fibMorphism`, `isMorphicSeq_fibonacciWord`, `fibWord`,
  `fibWord_le_one`, `swappedFibMorphism`, `isInfiniteFixedPoint_swappedFibMorphism_iff`.
* **OEIS A270788 and integer ternary substitution**: `oeisA270788Morphism`,
  `isProlongableAt_oeisA270788Morphism`, `oeisA270788ZeroIdx`, `oeisA270788`, `oeisA270788_mem`,
  `isMorphicSeq_oeisA270788ZeroIdx`, `fibonacciWord_eq_coding_oeisA270788ZeroIdx`, `seqRMorphism`,
  `isProlongableAt_seqRMorphism`, `seqRZeroIdx`, `seqRZeroIdx_eq_coding_oeisA270788ZeroIdx`,
  `isMorphicSeq_seqRZeroIdx`.

## Source correspondence

* `arXiv:2106.05672v2`, Section 1 (line 74): finite-alphabet morphic sequences (`IsMorphicSeq`),
  uniformly morphic / automatic sequences (`IsUniformMorphicSeq`), the Thue–Morse sequence
  (`TauCeti.thueMorse`, `isUniformMorphicSeq_thueMorse`), and the infinite Fibonacci word
  (`fibMorphism`, `List.fibonacciWord`, `fibWord`).
* `arXiv:2106.05672v2`, Section 3 (line 177 and Remark 1, line 247): fixed-point characterization
  of `List.fibonacciWord`, the morphic sequence OEIS A270788 (`oeisA270788Morphism`, `oeisA270788`),
  and its coding onto `List.fibonacciWord` (`fibonacciWord_eq_coding_oeisA270788ZeroIdx`).
* `arXiv:2106.05672v2`, Section 5.1 (line 411): fixed-point characterization of `(r(n))_{n ∈ ℕ⁺}`
  under `0 ↦ 0, 1`, `1 ↦ -1`, `-1 ↦ 0, 1` (`seqRMorphism`, `seqRZeroIdx`) and its finite-alphabet
  coding from OEIS A270788 (`seqRZeroIdx_eq_coding_oeisA270788ZeroIdx`, `isMorphicSeq_seqRZeroIdx`).

## Formalization Notes

In `arXiv:2106.05672v2`, Section 1 (line 74) and Section 3 (line 177) write the generating morphism
of the infinite Fibonacci word with swapped rules `0 ↦ 0` and `1 ↦ 0, 1`. Under that literal
substitution (`swappedFibMorphism`), the unique infinite fixed point is the constant `false` (`0`)
sequence (`isInfiniteFixedPoint_swappedFibMorphism_iff`). All subsequent automata, OEIS
references, and propositions in the paper use the standard Fibonacci morphism `0 ↦ 0, 1` and
`1 ↦ 0` (`fibMorphism`), whose unique infinite fixed point is `List.fibonacciWord`.
-/

public section

namespace Papers.arxiv_2106_05672

/-! ### 1. Free-Monoid Fixed-Point Bridges -/

section FreeMonoidBridges

private lemma toList_lift_of {α : Type*} (f : α → List α) (a : α) :
    ((FreeMonoid.lift fun x ↦ FreeMonoid.ofList (f x) : Monoid.End (FreeMonoid α))
      (.of a)).toList = f a := by
  rfl

private lemma flatMap_congr_local {α β : Type*} {f g : α → List β} :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr_local l fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

private lemma length_flatMap_range_sum {α : Type*} (u : ℕ → List α) (m : ℕ) :
    ((List.range m).flatMap u).length = ∑ j ∈ Finset.range m, (u j).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, Finset.sum_range_succ]

/-- Block-introduction criterion for `FreeMonoid.IsInfiniteFixedPoint`: for a non-erasing free
monoid endomorphism `σ`, blockwise agreement at the cumulative block lengths suffices to establish
`FreeMonoid.IsInfiniteFixedPoint σ e`. -/
theorem isInfiniteFixedPoint_of_blocks {α : Type*} {σ : Monoid.End (FreeMonoid α)} {e : ℕ → α}
    (hne : ∀ a : α, (σ (.of a)).toList ≠ [])
    (hblocks : ∀ (m : ℕ) (i : Fin (σ (.of (e m))).toList.length),
      e ((∑ j ∈ Finset.range m, (σ (.of (e j))).toList.length) + i.1) =
        (σ (.of (e m))).toList[i.1]) :
    FreeMonoid.IsInfiniteFixedPoint σ e := by
  rw [FreeMonoid.isInfiniteFixedPoint_iff,
    InfiniteWord.concatStreamsTo_iff_of_ne_nil (fun m ↦ hne (e m))]
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    let u : ℕ → List α := fun j ↦ (σ (.of (e j))).toList
    have hcat : (List.range (M + 1)).flatMap u = (List.range M).flatMap u ++ u M := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hlen : ((List.range M).flatMap u).length = ∑ j ∈ Finset.range M, (u j).length :=
      length_flatMap_range_sum u M
    have hslice : List.infSlice e ((List.range M).flatMap u).length (u M).length = u M := by
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      rw [List.length_infSlice] at hi₁
      rw [List.getElem_infSlice, hlen]
      exact hblocks M ⟨i, hi₁⟩
    rw [hcat, List.length_append, List.infPrefix_add, ih, hslice]

/-- Morphism-coding semi-conjugacy for `FreeMonoid.IsInfiniteFixedPoint`: if `π : α → β`
intertwines `σ : Monoid.End (FreeMonoid α)` and `τ : Monoid.End (FreeMonoid β)` via
`(σ (.of a)).toList.map π = (τ (.of (π a))).toList`, then `fun n ↦ π (e n)` is an infinite fixed
point of `τ` whenever `e` is an infinite fixed point of `σ`. -/
theorem isInfiniteFixedPoint_comp_of_map_eq {α β : Type*}
    {σ : Monoid.End (FreeMonoid α)} {τ : Monoid.End (FreeMonoid β)} {π : α → β}
    (hπ : ∀ a : α, (σ (.of a)).toList.map π = (τ (.of (π a))).toList)
    {e : ℕ → α} (he : FreeMonoid.IsInfiniteFixedPoint σ e) :
    FreeMonoid.IsInfiniteFixedPoint τ (fun n ↦ π (e n)) := by
  have hflat : ∀ M : ℕ,
      (List.range M).flatMap (fun m ↦ (τ (.of (π (e m)))).toList) =
        ((List.range M).flatMap (fun m ↦ (σ (.of (e m))).toList)).map π := fun M ↦ by
    rw [List.map_flatMap]
    exact flatMap_congr_local (List.range M) fun m _ ↦ (hπ (e m)).symm
  rw [FreeMonoid.isInfiniteFixedPoint_iff] at he ⊢
  refine ⟨fun M ↦ ?_, fun N ↦ ?_⟩
  · have hlen : ((List.range M).flatMap (fun m ↦ (τ (.of (π (e m)))).toList)).length =
        ((List.range M).flatMap (fun m ↦ (σ (.of (e m))).toList)).length := by
      rw [hflat M, List.length_map]
    have hcomp : List.infPrefix (fun n ↦ π (e n))
        ((List.range M).flatMap (fun m ↦ (σ (.of (e m))).toList)).length =
        (List.infPrefix e
          ((List.range M).flatMap (fun m ↦ (σ (.of (e m))).toList)).length).map π :=
      List.infPrefix_comp π e _
    rw [hlen, hcomp, he.1 M, ← hflat M]
  · obtain ⟨M, hM⟩ := he.2 N
    refine ⟨M, ?_⟩
    rwa [hflat M, List.length_map]

/-- Every prolongable `k`-uniform morphism `φ : TauCeti.UniformMorphism k α` (`2 ≤ k`) induces a
free-monoid infinite fixed point for its lifted endomorphism. -/
theorem isInfiniteFixedPoint_uniformMorphism {α : Type*} {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (φ : TauCeti.UniformMorphism k α) {a₀ : α} (hφ : φ.IsProlongable a₀) :
    FreeMonoid.IsInfiniteFixedPoint
      (FreeMonoid.lift fun a ↦ FreeMonoid.ofList (φ.wordBlock a)) (φ.fixedPoint a₀) := by
  let σ : Monoid.End (FreeMonoid α) := FreeMonoid.lift fun a ↦ FreeMonoid.ofList (φ.wordBlock a)
  change FreeMonoid.IsInfiniteFixedPoint σ (φ.fixedPoint a₀)
  have hkpos : 0 < k := by omega
  have hlen : ∀ m : ℕ, (σ (.of (φ.fixedPoint a₀ m))).toList.length = k := fun m ↦ by
    change ((FreeMonoid.lift (fun a ↦ FreeMonoid.ofList (φ.wordBlock a))
      (.of (φ.fixedPoint a₀ m))).toList).length = k
    rw [toList_lift_of, φ.length_wordBlock]
  rw [FreeMonoid.isInfiniteFixedPoint_iff,
    InfiniteWord.concatStreamsTo_iff_of_length_eq hkpos hlen]
  intro m
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · rw [List.length_infSlice, hlen m]
  · rw [List.length_infSlice] at hi₁
    rw [List.getElem_infSlice]
    have hrhs : (σ (.of (φ.fixedPoint a₀ m))).toList[i] =
        (φ.wordBlock (φ.fixedPoint a₀ m))[i]'(by simpa [φ.length_wordBlock] using hi₁) := by
      rfl
    rw [hrhs, φ.getElem_wordBlock]
    exact hφ.fixedPoint_mul_add hk ⟨i, hi₁⟩ m

end FreeMonoidBridges

/-! ### 2. Finite-Alphabet Morphic and Automatic Sequences and Thue–Morse -/

section MorphicSequences

/-- A sequence `a : ℕ → Δ` is morphic if it is the letter-by-letter coding image `ρ ∘ e` of an
infinite fixed point `e : ℕ → Fin m` of a free-monoid endomorphism over a finite alphabet
`Fin m`. -/
def IsMorphicSeq {Δ : Type*} (a : ℕ → Δ) : Prop :=
  ∃ (m : ℕ) (σ : Monoid.End (FreeMonoid (Fin m))) (ρ : Fin m → Δ) (e : ℕ → Fin m),
    FreeMonoid.IsInfiniteFixedPoint σ e ∧ ∀ n : ℕ, a n = ρ (e n)

theorem isMorphicSeq_def {Δ : Type*} (a : ℕ → Δ) :
    IsMorphicSeq a ↔
      ∃ (m : ℕ) (σ : Monoid.End (FreeMonoid (Fin m))) (ρ : Fin m → Δ) (e : ℕ → Fin m),
        FreeMonoid.IsInfiniteFixedPoint σ e ∧ ∀ n : ℕ, a n = ρ (e n) :=
  Iff.rfl

/-- Any coding image of an infinite fixed point over an arbitrary finite alphabet `α : Type*` is a
morphic sequence. -/
theorem isMorphicSeq_of_finite {α Δ : Type*} [Finite α] (σ : Monoid.End (FreeMonoid α))
    (ρ : α → Δ) (e : ℕ → α) (he : FreeMonoid.IsInfiniteFixedPoint σ e) :
    IsMorphicSeq fun n ↦ ρ (e n) := by
  obtain ⟨m, ⟨eqv⟩⟩ := Finite.exists_equiv_fin α
  let σ' : Monoid.End (FreeMonoid (Fin m)) :=
    FreeMonoid.lift fun i ↦ FreeMonoid.map eqv (σ (.of (eqv.symm i)))
  have hπ : ∀ x : α, (σ (.of x)).toList.map eqv = (σ' (.of (eqv x))).toList := fun x ↦ by
    change (σ (.of x)).toList.map eqv =
      ((FreeMonoid.lift fun i ↦ FreeMonoid.map eqv (σ (.of (eqv.symm i))))
        (.of (eqv x))).toList
    rw [FreeMonoid.lift_eval_of, Equiv.symm_apply_apply, FreeMonoid.toList_map]
  exact ⟨m, σ', ρ ∘ eqv.symm, fun n ↦ eqv (e n),
    isInfiniteFixedPoint_comp_of_map_eq hπ he, fun n ↦ by simp⟩

/-- Every morphic sequence has finite range. -/
theorem IsMorphicSeq.finite_range {Δ : Type*} {a : ℕ → Δ} (ha : IsMorphicSeq a) :
    (Set.range a).Finite := by
  rcases ha with ⟨m, σ, ρ, e, _, hae⟩
  refine (Set.finite_range ρ).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨e n, (hae n).symm⟩

/-- Non-vacuity witness: the identity sequence `fun n : ℕ ↦ n` is not morphic. -/
theorem not_isMorphicSeq_id : ¬ IsMorphicSeq (fun n : ℕ ↦ n) := fun h ↦
  Set.infinite_range_of_injective Function.injective_id h.finite_range

/-- A sequence `a : ℕ → Δ` is automatic (uniformly morphic) if it is `k`-automatic in the canonical
sense `TauCeti.IsAutomatic k a` for some base `k ≥ 2`. -/
def IsUniformMorphicSeq {Δ : Type*} (a : ℕ → Δ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k), 2 ≤ k ∧ TauCeti.IsAutomatic k a

theorem isUniformMorphicSeq_def {Δ : Type*} (a : ℕ → Δ) :
    IsUniformMorphicSeq a ↔ ∃ (k : ℕ) (_ : NeZero k), 2 ≤ k ∧ TauCeti.IsAutomatic k a :=
  Iff.rfl

/-- Any coding image of the fixed point of a `k`-uniform morphism (`2 ≤ k`) over a finite alphabet
`α : Type*` is an automatic (uniformly morphic) sequence. -/
theorem isUniformMorphicSeq_of_finite {α Δ : Type*} [Finite α] {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (φ : TauCeti.UniformMorphism k α) (a₀ : α) (τ : α → Δ) :
    IsUniformMorphicSeq fun n ↦ τ (φ.fixedPoint a₀ n) :=
  ⟨k, inferInstance, hk, φ.isAutomatic_map_fixedPoint a₀ τ⟩

/-- Cobham uniform-morphism characterization of `IsUniformMorphicSeq` over finite alphabets
`Fin m`. -/
theorem isUniformMorphicSeq_iff_exists_uniformMorphism {Δ : Type*} {a : ℕ → Δ} :
    IsUniformMorphicSeq a ↔
      ∃ (k m : ℕ) (_ : NeZero k) (φ : TauCeti.UniformMorphism k (Fin m))
        (a₀ : Fin m) (τ : Fin m → Δ),
        2 ≤ k ∧ φ.IsProlongable a₀ ∧ ∀ n : ℕ, a n = τ (φ.fixedPoint a₀ n) := by
  constructor
  · rintro ⟨k, hk_ne, hk, ha⟩
    obtain ⟨α, hfin, φ, a₀, τ, hprol, heq⟩ := ha.exists_uniformMorphism hk
    let eqv := Fintype.equivFin α
    let ψ : TauCeti.UniformMorphism k (Fin (Fintype.card α)) :=
      ⟨fun i d ↦ eqv (φ.block (eqv.symm i) d)⟩
    have hprol' : ψ.IsProlongable (eqv a₀) := by
      rw [TauCeti.UniformMorphism.isProlongable_iff]
      dsimp [ψ]
      rw [Equiv.symm_apply_apply, hprol.block_zero]
    have hfp : ∀ n : ℕ, ψ.fixedPoint (eqv a₀) n = eqv (φ.fixedPoint a₀ n) := fun n ↦ by
      have hcomm : (fun m ↦ eqv (φ.fixedPoint a₀ m)) = ψ.fixedPoint (eqv a₀) := by
        refine (hprol'.eq_fixedPoint_iff hk).mpr ⟨by simp [φ.fixedPoint_zero], fun m d ↦ ?_⟩
        dsimp [ψ]
        rw [Equiv.symm_apply_apply, hprol.fixedPoint_mul_add hk d m]
      exact (congrFun hcomm n).symm
    exact ⟨k, Fintype.card α, hk_ne, ψ, eqv a₀, τ ∘ eqv.symm, hk, hprol', fun n ↦ by
      rw [heq n, hfp n]; simp⟩
  · rintro ⟨k, m, hk_ne, φ, a₀, τ, hk, _, heq⟩
    have hfun : a = fun n ↦ τ (φ.fixedPoint a₀ n) := funext heq
    refine ⟨k, hk_ne, hk, ?_⟩
    rw [hfun]
    exact φ.isAutomatic_map_fixedPoint a₀ τ

/-- Every automatic (uniformly morphic) sequence is morphic. -/
theorem IsUniformMorphicSeq.isMorphicSeq {Δ : Type*} {a : ℕ → Δ} (h : IsUniformMorphicSeq a) :
    IsMorphicSeq a := by
  rcases isUniformMorphicSeq_iff_exists_uniformMorphism.mp h with
    ⟨k, m, hk_ne, φ, a₀, τ, hk, hprol, heq⟩
  have hcongr : a = fun n ↦ τ (φ.fixedPoint a₀ n) := funext heq
  rw [hcongr]
  exact isMorphicSeq_of_finite
    (FreeMonoid.lift fun x ↦ FreeMonoid.ofList (φ.wordBlock x)) τ (φ.fixedPoint a₀)
    (isInfiniteFixedPoint_uniformMorphism hk φ hprol)

/-- Every automatic (uniformly morphic) sequence has finite range. -/
theorem IsUniformMorphicSeq.finite_range {Δ : Type*} {a : ℕ → Δ} (ha : IsUniformMorphicSeq a) :
    (Set.range a).Finite :=
  ha.isMorphicSeq.finite_range

/-- Non-vacuity witness: the identity sequence `fun n : ℕ ↦ n` is not uniformly morphic. -/
theorem not_isUniformMorphicSeq_id : ¬ IsUniformMorphicSeq (fun n : ℕ ↦ n) := fun h ↦
  not_isMorphicSeq_id h.isMorphicSeq

/-- The canonical Thue–Morse sequence `TauCeti.thueMorse` is automatic (uniformly morphic). -/
theorem isUniformMorphicSeq_thueMorse : IsUniformMorphicSeq TauCeti.thueMorse :=
  ⟨2, inferInstance, le_rfl, TauCeti.isAutomatic_thueMorse⟩

/-- The canonical Thue–Morse sequence `TauCeti.thueMorse` is morphic. -/
theorem isMorphicSeq_thueMorse : IsMorphicSeq TauCeti.thueMorse :=
  isUniformMorphicSeq_thueMorse.isMorphicSeq

end MorphicSequences

/-! ### 3. The Infinite Fibonacci Word and the Swapped-Morphism Counterexample -/

section FibonacciWord

/-- The standard binary Fibonacci morphism on `FreeMonoid Bool`, lifting `List.fibonacciSubst`
(`false ↦ [false, true]`, `true ↦ [false]`). -/
def fibMorphism : Monoid.End (FreeMonoid Bool) :=
  FreeMonoid.lift fun b ↦ FreeMonoid.ofList (List.fibonacciSubst [b])

@[simp] theorem fibMorphism_of_false : (fibMorphism (.of false)).toList = [false, true] := by rfl

@[simp] theorem fibMorphism_of_true : (fibMorphism (.of true)).toList = [false] := by rfl

/-- `fibMorphism` is prolongable at `false`. -/
theorem isProlongableAt_fibMorphism : FreeMonoid.IsProlongableAt fibMorphism false :=
  FreeMonoid.IsProlongableAt.of_nonErasing (fun b ↦ by cases b <;> decide)
    (by decide) (by decide)

/-- `fibMorphism` is not uniform: `false` maps to length `2` while `true` maps to length `1`. -/
theorem not_uniform_fibMorphism :
    (fibMorphism (.of false)).toList.length ≠ (fibMorphism (.of true)).toList.length := by
  decide

private lemma le_length_fibonacciSubst (w : List Bool) :
    w.length ≤ (List.fibonacciSubst w).length := by
  rw [List.length_fibonacciSubst]
  omega

private lemma flatMap_fibMorphism_eq_fibonacciSubst (w : List Bool) :
    w.flatMap (fun b ↦ (fibMorphism (.of b)).toList) = List.fibonacciSubst w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons, ih, List.fibonacciSubst_cons]
    cases b <;> rfl

private lemma infPrefix_eq_of_prefix_infPrefix_local {α : Type*} {x : ℕ → α} {u : List α} {K : ℕ}
    (h : u <+: List.infPrefix x K) : List.infPrefix x u.length = u := by
  have hle : u.length ≤ K := by have := h.length_le; rwa [List.length_infPrefix] at this
  rcases h with ⟨t, ht⟩
  simpa only [List.infPrefix_take, Nat.min_eq_left hle, List.take_left] using
    congrArg (List.take u.length) ht.symm

private lemma lt_fib_add_two_local : ∀ k : ℕ, k < Nat.fib (k + 2)
  | 0 => by decide
  | k + 1 => by
    have ih := lt_fib_add_two_local k
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    change k + 1 < Nat.fib ((k + 1) + 2)
    rw [Nat.fib_add_two, show (k + 1) + 1 = k + 2 from rfl]
    omega

/-- The canonical infinite Fibonacci word `List.fibonacciWord` is an infinite fixed point of
`fibMorphism`. -/
theorem isInfiniteFixedPoint_fibonacciWord :
    FreeMonoid.IsInfiniteFixedPoint fibMorphism List.fibonacciWord := by
  have hne : ∀ m : ℕ, (fibMorphism (.of (List.fibonacciWord m))).toList ≠ [] := fun m ↦ by
    cases List.fibonacciWord m <;> decide
  rw [FreeMonoid.isInfiniteFixedPoint_iff, InfiniteWord.concatStreamsTo_iff_of_ne_nil hne]
  intro M
  have hflat : (List.range M).flatMap (fun m ↦ (fibMorphism (.of (List.fibonacciWord m))).toList) =
      List.fibonacciSubst (List.infPrefix List.fibonacciWord M) := by
    simpa [List.infPrefix_def, List.flatMap_map] using
      flatMap_fibMorphism_eq_fibonacciSubst (List.infPrefix List.fibonacciWord M)
  have hiter : ∀ n : ℕ,
      List.infPrefix List.fibonacciWord (Nat.fib (n + 2)) = List.fibonacciWordIter n := fun n ↦ by
    rw [List.infPrefix_eq_ofFn]; exact List.ofFn_fibonacciWord_eq_iter n
  have hprefM : List.infPrefix List.fibonacciWord M <+: List.fibonacciWordIter M := by
    rw [← hiter M]
    exact List.infPrefix_prefix_of_le (lt_fib_add_two_local M).le
  have hsubst_pref : List.fibonacciSubst (List.infPrefix List.fibonacciWord M) <+:
      List.fibonacciWordIter (M + 1) := by
    rw [List.fibonacciWordIter_succ]
    exact List.fibonacciSubst_prefix_of_prefix hprefM
  rw [← hiter (M + 1)] at hsubst_pref
  rw [hflat]
  exact infPrefix_eq_of_prefix_infPrefix_local hsubst_pref

/-- The `morphicFixedPoint` of `fibMorphism` starting at `false` coincides with
`List.fibonacciWord`. -/
theorem morphicFixedPoint_fibMorphism_eq :
    FreeMonoid.morphicFixedPoint fibMorphism false isProlongableAt_fibMorphism =
      List.fibonacciWord :=
  (FreeMonoid.eq_morphicFixedPoint_of_isInfiniteFixedPoint isProlongableAt_fibMorphism
    isInfiniteFixedPoint_fibonacciWord List.fibonacciWord_zero).symm

/-- Every infinite fixed point of `fibMorphism` necessarily begins with `false`. -/
theorem apply_zero_of_isInfiniteFixedPoint_fibMorphism {e : ℕ → Bool}
    (he : FreeMonoid.IsInfiniteFixedPoint fibMorphism e) : e 0 = false := by
  have h1 := he.1 1
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
  have hlen : 0 < (fibMorphism (.of (e 0))).toList.length := by
    cases e 0 <;> decide
  have hget := congrArg (fun l ↦ l[0]?) h1
  rw [List.getElem?_infPrefix] at hget
  simp only [hlen, ↓reduceIte, List.getElem?_eq_getElem hlen, Option.some.injEq] at hget
  cases h0 : e 0 <;> simp [h0] at hget ⊢

/-- Unconditional uniqueness: every infinite fixed point of `fibMorphism` coincides with
`List.fibonacciWord`. -/
theorem eq_fibonacciWord_of_isInfiniteFixedPoint {e : ℕ → Bool}
    (he : FreeMonoid.IsInfiniteFixedPoint fibMorphism e) : e = List.fibonacciWord := by
  rw [← morphicFixedPoint_fibMorphism_eq]
  exact FreeMonoid.eq_morphicFixedPoint_of_isInfiniteFixedPoint isProlongableAt_fibMorphism he
    (apply_zero_of_isInfiniteFixedPoint_fibMorphism he)

/-- Unconditional existence and uniqueness of the infinite fixed point of `fibMorphism`. -/
theorem existsUnique_infiniteFixedPoint_fibMorphism :
    ∃! e : ℕ → Bool, FreeMonoid.IsInfiniteFixedPoint fibMorphism e :=
  ⟨List.fibonacciWord, isInfiniteFixedPoint_fibonacciWord,
    fun _ he ↦ eq_fibonacciWord_of_isInfiniteFixedPoint he⟩

/-- The canonical infinite Fibonacci word `List.fibonacciWord` is a morphic sequence. -/
theorem isMorphicSeq_fibonacciWord : IsMorphicSeq List.fibonacciWord :=
  isMorphicSeq_of_finite fibMorphism id List.fibonacciWord isInfiniteFixedPoint_fibonacciWord

/-- The `1`-indexed infinite Fibonacci sequence `f : ℕ → ℕ`, defined via `List.fibonacciWord`
with `fibWord 0 = 0`. -/
abbrev fibWord (n : ℕ) : ℕ := if n = 0 then 0 else (List.fibonacciWord (n - 1)).toNat

/-- `fibWord 0 = 0`. -/
theorem fibWord_zero : fibWord 0 = 0 := by rfl

/-- Evaluation of `fibWord` on positive indices `n + 1` via `List.fibonacciWord`. -/
theorem fibWord_succ (n : ℕ) : fibWord (n + 1) = (List.fibonacciWord n).toNat := by rfl

/-- Every term of `fibWord` is at most `1`. -/
theorem fibWord_le_one (n : ℕ) : fibWord n ≤ 1 := by
  cases n with
  | zero => decide
  | succ k => cases hk : List.fibonacciWord k <;> simp [fibWord, hk]

theorem fibWord_one : fibWord 1 = 0 := by decide
theorem fibWord_two : fibWord 2 = 1 := by decide
theorem fibWord_three : fibWord 3 = 0 := by decide
theorem fibWord_four : fibWord 4 = 0 := by decide
theorem fibWord_five : fibWord 5 = 1 := by decide
theorem fibWord_six : fibWord 6 = 0 := by decide
theorem fibWord_seven : fibWord 7 = 1 := by decide
theorem fibWord_eight : fibWord 8 = 0 := by decide

/-- The swapped binary morphism `0 ↦ [0]`, `1 ↦ [0, 1]` appearing literally in the preprint. -/
def swappedFibMorphism : Monoid.End (FreeMonoid Bool) :=
  FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [false, true] else [false])

@[simp] theorem swappedFibMorphism_of_false :
    (swappedFibMorphism (.of false)).toList = [false] := by rfl

@[simp] theorem swappedFibMorphism_of_true :
    (swappedFibMorphism (.of true)).toList = [false, true] := by rfl

/-- A binary sequence `e : ℕ → Bool` is an infinite fixed point of `swappedFibMorphism` if and
only if `e` is identically `false` (`0`). -/
theorem isInfiniteFixedPoint_swappedFibMorphism_iff (e : ℕ → Bool) :
    FreeMonoid.IsInfiniteFixedPoint swappedFibMorphism e ↔ e = fun _ ↦ false := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hflat : (List.range n).flatMap (fun j ↦ (swappedFibMorphism (.of (e j))).toList) =
          List.replicate n false := by
        clear he
        induction n with
        | zero => simp
        | succ m ihn =>
          have ih' : ∀ j < m, e j = false := fun j hj ↦ ih j (Nat.lt_succ_of_lt hj)
          have hlast : e m = false := ih m (Nat.lt_succ_self m)
          rw [List.range_succ, List.flatMap_append, ihn ih', List.flatMap_cons, List.flatMap_nil,
            List.append_nil, hlast, swappedFibMorphism_of_false, List.replicate_succ']
      have hcat : (List.range (n + 1)).flatMap
          (fun j ↦ (swappedFibMorphism (.of (e j))).toList) =
          List.replicate n false ++ (swappedFibMorphism (.of (e n))).toList := by
        rw [List.range_succ, List.flatMap_append, hflat, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      have hpref := he.1 (n + 1)
      rw [hcat] at hpref
      have hlen_pos : 0 < (swappedFibMorphism (.of (e n))).toList.length := by
        cases e n <;> decide
      have hlt_len :
          n < (List.replicate n false ++ (swappedFibMorphism (.of (e n))).toList).length := by
        simp only [List.length_append, List.length_replicate, lt_add_iff_pos_right]
        exact hlen_pos
      have hget := congrArg (fun l ↦ l[n]?) hpref
      rw [List.getElem?_infPrefix] at hget
      simp only [hlt_len, ↓reduceIte] at hget
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
        List.getElem?_eq_getElem hlen_pos, Option.some.injEq] at hget
      cases hne : e n <;> simp [hne] at hget ⊢
  · subst he
    refine isInfiniteFixedPoint_of_blocks (fun b ↦ by cases b <;> decide) fun m i ↦ ?_
    have hi : i.1 = 0 := by have hlt := i.2; simp at hlt; omega
    simp [hi]

end FibonacciWord

/-! ### 4. OEIS A270788 and the Ternary Integer Morphism `seqRMorphism` -/

section TernaryMorphisms

/-- The ternary substitution generating OEIS A270788 on `Fin 3` (`0 ↔ 1`, `1 ↔ 2`, `2 ↔ 3`):
`0 ↦ [0, 1]`, `1 ↦ [2]`, `2 ↦ [0, 1]`. -/
def oeisA270788Morphism : Monoid.End (FreeMonoid (Fin 3)) :=
  FreeMonoid.lift fun a ↦ FreeMonoid.ofList (match a with
    | 0 => [0, 1]
    | 1 => [2]
    | 2 => [0, 1])

@[simp] theorem oeisA270788Morphism_zero :
    (oeisA270788Morphism (.of 0)).toList = [0, 1] := by rfl

@[simp] theorem oeisA270788Morphism_one :
    (oeisA270788Morphism (.of 1)).toList = [2] := by rfl

@[simp] theorem oeisA270788Morphism_two :
    (oeisA270788Morphism (.of 2)).toList = [0, 1] := by rfl

/-- `oeisA270788Morphism` is non-erasing. -/
theorem isNonErasing_oeisA270788Morphism :
    ∀ a : Fin 3, (oeisA270788Morphism (.of a)).toList ≠ [] := fun a ↦ by
  fin_cases a <;> decide

/-- `oeisA270788Morphism` is prolongable at `0`. -/
theorem isProlongableAt_oeisA270788Morphism :
    FreeMonoid.IsProlongableAt oeisA270788Morphism 0 :=
  FreeMonoid.IsProlongableAt.of_nonErasing isNonErasing_oeisA270788Morphism
    (by decide) (by decide)

/-- The `0`-indexed fixed point of `oeisA270788Morphism` starting at `0`. -/
noncomputable def oeisA270788ZeroIdx : ℕ → Fin 3 :=
  FreeMonoid.morphicFixedPoint oeisA270788Morphism 0 isProlongableAt_oeisA270788Morphism

/-- `oeisA270788ZeroIdx` is an infinite fixed point of `oeisA270788Morphism`. -/
theorem isInfiniteFixedPoint_oeisA270788ZeroIdx :
    FreeMonoid.IsInfiniteFixedPoint oeisA270788Morphism oeisA270788ZeroIdx :=
  FreeMonoid.isInfiniteFixedPoint_morphicFixedPoint oeisA270788Morphism 0
    isProlongableAt_oeisA270788Morphism

/-- Any infinite fixed point of `oeisA270788Morphism` starting at `0` equals
`oeisA270788ZeroIdx`. -/
theorem eq_oeisA270788ZeroIdx_of_isInfiniteFixedPoint {e : ℕ → Fin 3}
    (he : FreeMonoid.IsInfiniteFixedPoint oeisA270788Morphism e) (he₀ : e 0 = 0) :
    e = oeisA270788ZeroIdx :=
  FreeMonoid.eq_morphicFixedPoint_of_isInfiniteFixedPoint isProlongableAt_oeisA270788Morphism
    he he₀

/-- Uniqueness of the infinite fixed point of `oeisA270788Morphism` starting at `0`. -/
theorem existsUnique_infiniteFixedPoint_oeisA270788Morphism :
    ∃! e : ℕ → Fin 3, e 0 = 0 ∧ FreeMonoid.IsInfiniteFixedPoint oeisA270788Morphism e :=
  ⟨oeisA270788ZeroIdx,
    ⟨FreeMonoid.morphicFixedPoint_zero _ _ _, isInfiniteFixedPoint_oeisA270788ZeroIdx⟩,
    fun _ ⟨he₀, he⟩ ↦ eq_oeisA270788ZeroIdx_of_isInfiniteFixedPoint he he₀⟩

/-- `oeisA270788ZeroIdx` is a morphic sequence over `Fin 3`. -/
theorem isMorphicSeq_oeisA270788ZeroIdx : IsMorphicSeq oeisA270788ZeroIdx :=
  ⟨3, oeisA270788Morphism, id, oeisA270788ZeroIdx,
    isInfiniteFixedPoint_oeisA270788ZeroIdx, fun _ ↦ rfl⟩

/-- The `1`-indexed OEIS A270788 sequence taking values in `{1, 2, 3}` for `1 ≤ n`, extended by
`oeisA270788 0 = 0`. -/
noncomputable def oeisA270788 (n : ℕ) : ℕ :=
  if n = 0 then 0 else (oeisA270788ZeroIdx (n - 1)).1 + 1

@[simp] theorem oeisA270788_zero : oeisA270788 0 = 0 := by rfl

/-- Evaluation of `oeisA270788` on positive indices `n + 1` via `oeisA270788ZeroIdx`. -/
theorem oeisA270788_succ (n : ℕ) :
    oeisA270788 (n + 1) = (oeisA270788ZeroIdx n).1 + 1 := by rfl

/-- For every `n ≥ 1`, `oeisA270788 n` belongs to `{1, 2, 3}`. -/
theorem oeisA270788_mem {n : ℕ} (hn : 1 ≤ n) : oeisA270788 n ∈ ({1, 2, 3} : Set ℕ) := by
  have hne : n ≠ 0 := by omega
  have hlt : (oeisA270788ZeroIdx (n - 1)).1 < 3 := (oeisA270788ZeroIdx (n - 1)).2
  have hval : oeisA270788 n = (oeisA270788ZeroIdx (n - 1)).1 + 1 := by
    simp [oeisA270788, hne]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hval]; omega

private lemma oeisA270788Morphism_pow_three_toList :
    ((oeisA270788Morphism ^ 3) (.of 0)).toList = [0, 1, 2, 0, 1] := by
  decide

private lemma oeisA270788ZeroIdx_lt_five {j : ℕ} (hj : j < 5) :
    oeisA270788ZeroIdx j = ([0, 1, 2, 0, 1] : List (Fin 3))[j]'(by simpa using hj) := by
  have hpref : List.infPrefix oeisA270788ZeroIdx 5 = [0, 1, 2, 0, 1] := by
    have h := FreeMonoid.infPrefix_morphicFixedPoint oeisA270788Morphism 0
      isProlongableAt_oeisA270788Morphism 3
    rw [oeisA270788Morphism_pow_three_toList] at h
    exact h
  have hlen : j < (List.infPrefix oeisA270788ZeroIdx 5).length := by
    rw [List.length_infPrefix]; exact hj
  have hget := congrArg (fun l ↦ l[j]?) hpref
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem (by simpa using hj),
    Option.some.injEq, List.getElem_infPrefix] at hget
  exact hget

theorem oeisA270788_one : oeisA270788 1 = 1 := by
  rw [oeisA270788_succ, oeisA270788ZeroIdx_lt_five (by decide)]; rfl

theorem oeisA270788_two : oeisA270788 2 = 2 := by
  rw [oeisA270788_succ, oeisA270788ZeroIdx_lt_five (by decide)]; rfl

theorem oeisA270788_three : oeisA270788 3 = 3 := by
  rw [oeisA270788_succ, oeisA270788ZeroIdx_lt_five (by decide)]; rfl

theorem oeisA270788_four : oeisA270788 4 = 1 := by
  rw [oeisA270788_succ, oeisA270788ZeroIdx_lt_five (by decide)]; rfl

theorem oeisA270788_five : oeisA270788 5 = 2 := by
  rw [oeisA270788_succ, oeisA270788ZeroIdx_lt_five (by decide)]; rfl

/-- Letter coding `Fin 3 → Bool` sending `0 ↦ false`, `1 ↦ true`, `2 ↦ false` that projects
OEIS A270788 onto `List.fibonacciWord`. -/
def oeisToFibCoding : Fin 3 → Bool | 0 => false | 1 => true | 2 => false

/-- The canonical infinite Fibonacci word `List.fibonacciWord` is the coding image of
`oeisA270788ZeroIdx` under `oeisToFibCoding`. -/
theorem fibonacciWord_eq_coding_oeisA270788ZeroIdx (n : ℕ) :
    List.fibonacciWord n = oeisToFibCoding (oeisA270788ZeroIdx n) := by
  have hint : ∀ a : Fin 3,
      (oeisA270788Morphism (.of a)).toList.map oeisToFibCoding =
        (fibMorphism (.of (oeisToFibCoding a))).toList :=
    fun a ↦ by fin_cases a <;> rfl
  exact congrFun (eq_fibonacciWord_of_isInfiniteFixedPoint
    (isInfiniteFixedPoint_comp_of_map_eq hint isInfiniteFixedPoint_oeisA270788ZeroIdx)).symm n

/-- The integer substitution `0 ↦ [0, 1]`, `1 ↦ [-1]`, and `x ↦ [0, 1]` otherwise (in particular
`-1 ↦ [0, 1]`). -/
def seqRMorphism : Monoid.End (FreeMonoid ℤ) :=
  FreeMonoid.lift fun x ↦ FreeMonoid.ofList
    (if x = 0 then [0, 1] else if x = 1 then [-1] else [0, 1])

@[simp] theorem seqRMorphism_zero : (seqRMorphism (.of 0)).toList = [0, 1] := by rfl

@[simp] theorem seqRMorphism_one : (seqRMorphism (.of 1)).toList = [-1] := by rfl

@[simp] theorem seqRMorphism_neg_one : (seqRMorphism (.of (-1))).toList = [0, 1] := by rfl

/-- `seqRMorphism` is non-erasing on `ℤ`. -/
theorem isNonErasing_seqRMorphism : ∀ x : ℤ, (seqRMorphism (.of x)).toList ≠ [] := by
  intro x
  change (if x = 0 then [0, 1] else if x = 1 then [-1] else [0, 1]) ≠ []
  split_ifs <;> decide

/-- `seqRMorphism` is prolongable at `0 : ℤ`. -/
theorem isProlongableAt_seqRMorphism : FreeMonoid.IsProlongableAt seqRMorphism 0 :=
  FreeMonoid.IsProlongableAt.of_nonErasing isNonErasing_seqRMorphism (by decide) (by decide)

/-- The `0`-indexed infinite fixed point of `seqRMorphism` starting at `0`. -/
noncomputable def seqRZeroIdx : ℕ → ℤ :=
  FreeMonoid.morphicFixedPoint seqRMorphism 0 isProlongableAt_seqRMorphism

/-- `seqRZeroIdx` is an infinite fixed point of `seqRMorphism`. -/
theorem isInfiniteFixedPoint_seqRZeroIdx :
    FreeMonoid.IsInfiniteFixedPoint seqRMorphism seqRZeroIdx :=
  FreeMonoid.isInfiniteFixedPoint_morphicFixedPoint seqRMorphism 0 isProlongableAt_seqRMorphism

/-- Uniqueness of the infinite fixed point of `seqRMorphism` starting at `0`. -/
theorem existsUnique_infiniteFixedPoint_seqRMorphism :
    ∃! e : ℕ → ℤ, e 0 = 0 ∧ FreeMonoid.IsInfiniteFixedPoint seqRMorphism e :=
  ⟨seqRZeroIdx,
    ⟨FreeMonoid.morphicFixedPoint_zero _ _ _, isInfiniteFixedPoint_seqRZeroIdx⟩,
    fun _ ⟨he₀, he⟩ ↦ FreeMonoid.eq_morphicFixedPoint_of_isInfiniteFixedPoint
      isProlongableAt_seqRMorphism he he₀⟩

/-- Any infinite fixed point of `seqRMorphism` starting at `0` coincides with `seqRZeroIdx`. -/
theorem eq_seqRZeroIdx_of_isInfiniteFixedPoint {e : ℕ → ℤ}
    (he : FreeMonoid.IsInfiniteFixedPoint seqRMorphism e) (he₀ : e 0 = 0) :
    e = seqRZeroIdx :=
  FreeMonoid.eq_morphicFixedPoint_of_isInfiniteFixedPoint isProlongableAt_seqRMorphism he he₀

/-- Letter coding `Fin 3 → ℤ` sending `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def oeisToSeqRCoding : Fin 3 → ℤ | 0 => 0 | 1 => 1 | 2 => -1

/-- The fixed point `seqRZeroIdx` of `seqRMorphism` equals the coding image of `oeisA270788ZeroIdx`
under `oeisToSeqRCoding`. -/
theorem seqRZeroIdx_eq_coding_oeisA270788ZeroIdx (n : ℕ) :
    seqRZeroIdx n = oeisToSeqRCoding (oeisA270788ZeroIdx n) := by
  have hint : ∀ a : Fin 3,
      (oeisA270788Morphism (.of a)).toList.map oeisToSeqRCoding =
        (seqRMorphism (.of (oeisToSeqRCoding a))).toList :=
    fun a ↦ by fin_cases a <;> rfl
  have h0 : oeisToSeqRCoding (oeisA270788ZeroIdx 0) = 0 := by
    rw [oeisA270788ZeroIdx_lt_five (by decide)]; rfl
  exact congrFun (eq_seqRZeroIdx_of_isInfiniteFixedPoint
    (isInfiniteFixedPoint_comp_of_map_eq hint isInfiniteFixedPoint_oeisA270788ZeroIdx) h0).symm n

/-- `seqRZeroIdx` is a morphic sequence witnessed over the finite alphabet `Fin 3`. -/
theorem isMorphicSeq_seqRZeroIdx : IsMorphicSeq seqRZeroIdx :=
  ⟨3, oeisA270788Morphism, oeisToSeqRCoding, oeisA270788ZeroIdx,
    isInfiniteFixedPoint_oeisA270788ZeroIdx, seqRZeroIdx_eq_coding_oeisA270788ZeroIdx⟩

end TernaryMorphisms

end Papers.arxiv_2106_05672
