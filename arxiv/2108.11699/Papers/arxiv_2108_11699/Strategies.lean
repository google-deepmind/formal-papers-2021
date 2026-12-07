module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua,
   "PρLog: a system for rule-based programming", arXiv:2108.11699 (v2),
   https://arxiv.org/abs/2108.11699 (DOI: https://doi.org/10.35011/risc.21-16).
   Original paper copyright (c) 2021 Besik Dundua, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, statements, and examples formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2108_11699.Proximity
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Strategic Programming Combinators and Bubble Sort in PρLog

This module formalizes the predefined sequence-transformation strategy combinators with
depth-first backtracking semantics and the bubble-sort case study (`swap` and `bubble_sort`) of
Besik Dundua, *"PρLog: a system for rule-based programming"* (`arXiv:2108.11699v2`):

1. **Backtracking sequence strategies and predefined combinators** (`SeqStrategy`,
   `SeqStrategy.Rel`, `SeqStrategy.Fails`, `stratId`, `stratProxRel`, `stratSeq`, `stratCompose`,
   `stratChoice`, `stratFirstAll`, `stratFirstOne`, `stratNfDet`, `stratNfOfStep`, `stratMap`):
   nondeterministic sequence transformations `List α → List (List α)` returning ordered
   backtracking streams (`[]` for failure), identity `id` as an abbreviation for degree-`1`
   sequence proximity `prox(1)`, binary and variadic sequential composition `compose`,
   nondeterministic `choice`, committed first-non-failing `first_all` and `first_one`,
   normal-form iteration `nf`, and coordinatewise sequence mapping `map`.
2. **Sorting via `swap` and `bubble_sort`** (`SwapStep`, `inversionCount`, `swapStepLeftmost`,
   `nfSwapLeftmost`, `bubbleSortStrat`): one-step adjacent out-of-order transposition `swap`,
   permutation invariance, normal-form characterization via `List.IsChain` and `List.Pairwise`,
   inversion-count decrease by `1` per step under a total relation, strong normalization
   (`Relation.IsTerminating`), uniqueness of normal forms (`List.mergeSort (· ≤ ·)`) and global
   confluence (`Relation.IsConfluent`) over a linear order, deterministic leftmost `swap` and
   `bubble_sort` execution, and the concrete evaluation on `[1, 3, 4, 3, 2]`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_11699.RhoLog`:

- `SeqStrategy`, `SeqStrategy.Rel`, `SeqStrategy.Fails`, `stratId`, `stratProxRel`,
  `IsProximityRel.stratProxRel_one_iff`.
- `stratSeq`, `stratCompose`, `stratChoice`, `stratFirstAll`, `stratFirstOne`, `stratNfDet`,
  `stratNfOfStep`, `stratMap`.
- `SwapStep`, `isNormalForm_swapStep_iff_isChain`, `isNormalForm_swapStep_iff_pairwise`,
  `inversionCount`, `SwapStep.inversionCount_eq`, `isTerminating_swapStep`.
- `hasNormalForm_swapStep_mergeSort`, `hasNormalForm_swapStep_iff`, `isConfluent_swapStep`.
- `swapStepLeftmost`, `nfSwapLeftmost`, `bubbleSortStrat`, `nfSwapLeftmost_eq_mergeSort`,
  `bubbleSortStrat_eq_mergeSort`, `bubbleSortStrat_example`.

## Source correspondence

- `main.tex` (`arXiv:2108.11699v2`, `\section{Inference and
  strategies}`, pp. 3–4, ll. 119–141): `SeqStrategy`, `SeqStrategy.Rel`, `SeqStrategy.Fails`,
  `stratId`, `stratProxRel`, `IsProximityRel.stratProxRel_one_iff`, `stratSeq`, `stratCompose`,
  `stratChoice`, `stratFirstAll`, `stratFirstOne`, `stratNfDet`, `stratNfOfStep`, `stratMap`.
- `main.tex` (`arXiv:2108.11699v2`, `\section{Examples}`, Example 1
  *"Sorting"*, p. 4, ll. 148–173): `SwapStep`, `isNormalForm_swapStep_iff_isChain`,
  `isNormalForm_swapStep_iff_pairwise`, `inversionCount`, `SwapStep.inversionCount_eq`,
  `isTerminating_swapStep`, `hasNormalForm_swapStep_mergeSort`, `hasNormalForm_swapStep_iff`,
  `isConfluent_swapStep`, `swapStepLeftmost`, `nfSwapLeftmost`, `bubbleSortStrat`,
  `nfSwapLeftmost_eq_mergeSort`, `bubbleSortStrat_eq_mergeSort`, `bubbleSortStrat_example`.
-/

@[expose] public section

namespace Papers.arxiv_2108_11699.RhoLog

open scoped List

section StrategyCombinators

variable {α : Type*}

/-- A nondeterministic backtracking sequence transformation strategy on `List α`, mapping an input
sequence `s : List α` to the ordered list of output sequences `st s : List (List α)` produced via
backtracking (`[]` denotes strategy failure). -/
abbrev SeqStrategy (α : Type*) := List α → List (List α)

/-- Relational semantics of a backtracking sequence strategy `st`: `st.Rel s₁ s₂` holds when `s₂`
is one of the backtracking results of applying `st` to `s₁` (`s₂ ∈ st s₁`). -/
def SeqStrategy.Rel (st : SeqStrategy α) (s₁ s₂ : List α) : Prop := s₂ ∈ st s₁

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.SeqStrategy.Rel`. -/
theorem SeqStrategy.rel_def (st : SeqStrategy α) (s₁ s₂ : List α) :
    st.Rel s₁ s₂ = (s₂ ∈ st s₁) := rfl

/-- Characterization of `Papers.arxiv_2108_11699.RhoLog.SeqStrategy.Rel` as membership in the
result stream. -/
@[simp, grind =]
theorem SeqStrategy.rel_iff {st : SeqStrategy α} {s₁ s₂ : List α} :
    st.Rel s₁ s₂ ↔ s₂ ∈ st s₁ := Iff.rfl

/-- Failure predicate for a backtracking sequence strategy `st` on input `s`: `st.Fails s` holds
when `st` produces the empty output stream `st s = []`. -/
def SeqStrategy.Fails (st : SeqStrategy α) (s : List α) : Prop := st s = []

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.SeqStrategy.Fails`. -/
theorem SeqStrategy.fails_def (st : SeqStrategy α) (s : List α) :
    st.Fails s = (st s = []) := rfl

/-- Characterization of `Papers.arxiv_2108_11699.RhoLog.SeqStrategy.Fails` as `st s = []`. -/
@[simp, grind =]
theorem SeqStrategy.fails_iff {st : SeqStrategy α} {s : List α} :
    st.Fails s ↔ st s = [] := Iff.rfl

/-- A strategy `st` does not fail on `s` if and only if `st s ≠ []`. -/
theorem SeqStrategy.not_fails_iff {st : SeqStrategy α} {s : List α} :
    ¬ st.Fails s ↔ st s ≠ [] := Iff.rfl

/-- A strategy `st` fails on `s` if and only if no sequence `s'` satisfies `st.Rel s s'`. -/
theorem SeqStrategy.fails_iff_forall_not_rel {st : SeqStrategy α} {s : List α} :
    st.Fails s ↔ ∀ s', ¬ st.Rel s s' := by
  simp only [fails_iff, rel_iff, List.eq_nil_iff_forall_not_mem]

/-- Built-in identity strategy `id`, returning the singleton stream `[s]` for every input sequence
`s`. -/
def stratId {α : Type*} : SeqStrategy α := fun s ↦ [s]

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.stratId`. -/
theorem stratId_def : (stratId : SeqStrategy α) = fun s ↦ [s] := rfl

/-- Applying `stratId` to `s` yields `[s]`. -/
@[simp, grind =]
theorem stratId_apply (s : List α) : stratId s = [s] := rfl

/-- Membership in `stratId s₁` holds if and only if `s₂ = s₁`. -/
theorem mem_stratId_iff {s₁ s₂ : List α} : s₂ ∈ stratId s₁ ↔ s₂ = s₁ := List.mem_singleton

/-- Relational characterization of `stratId`: `stratId.Rel s₁ s₂` holds if and only if `s₁ = s₂`. -/
theorem stratId_rel_iff {s₁ s₂ : List α} : stratId.Rel s₁ s₂ ↔ s₁ = s₂ := by
  rw [SeqStrategy.rel_iff, mem_stratId_iff, eq_comm]

/-- The built-in identity strategy `stratId` never fails. -/
theorem not_stratId_fails (s : List α) : ¬ stratId.Fails s := by simp [SeqStrategy.fails_iff]

/-- Built-in proximity relation strategy `prox(λ)` at threshold `lam : unitInterval` with respect
to a proximity relation `R : α → α → unitInterval`: holds between sequences `s₁` and `s₂` when
`proxCut (listProx R) lam s₁ s₂`. -/
def stratProxRel (R : α → α → unitInterval) (lam : unitInterval) (s₁ s₂ : List α) : Prop :=
  proxCut (listProx R) lam s₁ s₂

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.stratProxRel`. -/
theorem stratProxRel_def (R : α → α → unitInterval) (lam : unitInterval) (s₁ s₂ : List α) :
    stratProxRel R lam s₁ s₂ = proxCut (listProx R) lam s₁ s₂ := rfl

/-- Characterization of `Papers.arxiv_2108_11699.RhoLog.stratProxRel` via
`proxCut (listProx R) lam`. -/
@[simp, grind =]
theorem stratProxRel_iff {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α} :
    stratProxRel R lam s₁ s₂ ↔ lam ≤ listProx R s₁ s₂ := Iff.rfl

/-- Reflexivity of `stratProxRel R lam` when `R` is a fuzzy proximity relation. -/
theorem IsProximityRel.stratProxRel_refl {R : α → α → unitInterval} (hR : IsProximityRel R)
    (lam : unitInterval) (s : List α) : stratProxRel R lam s s :=
  hR.listProx.proxCut_refl lam s

/-- Symmetry of `stratProxRel R lam` when `R` is a fuzzy proximity relation. -/
theorem IsProximityRel.stratProxRel_symm {R : α → α → unitInterval} (hR : IsProximityRel R)
    {lam : unitInterval} {s₁ s₂ : List α} (h : stratProxRel R lam s₁ s₂) :
    stratProxRel R lam s₂ s₁ :=
  hR.listProx.proxCut_symm h

/-- Antitonicity of `stratProxRel` in the threshold parameter `lam`. -/
theorem stratProxRel_anti {R : α → α → unitInterval} {lam₁ lam₂ : unitInterval}
    (hlam : lam₁ ≤ lam₂) {s₁ s₂ : List α} (h : stratProxRel R lam₂ s₁ s₂) :
    stratProxRel R lam₁ s₁ s₂ :=
  proxCut_anti hlam h

/-- At threshold `1`, `stratProxRel R 1 s₁ s₂` coincides with equality `s₁ = s₂` whenever `R` is a
fuzzy proximity relation. -/
theorem IsProximityRel.stratProxRel_one_iff_eq {R : α → α → unitInterval} (hR : IsProximityRel R)
    {s₁ s₂ : List α} : stratProxRel R 1 s₁ s₂ ↔ s₁ = s₂ :=
  hR.listProx.proxCut_one_iff

/-- Equivalence of `prox(1)` and `id`: for any fuzzy proximity relation `R`,
`stratProxRel R 1 s₁ s₂` holds if and only if `stratId.Rel s₁ s₂`. -/
theorem IsProximityRel.stratProxRel_one_iff {R : α → α → unitInterval} (hR : IsProximityRel R)
    {s₁ s₂ : List α} : stratProxRel R 1 s₁ s₂ ↔ stratId.Rel s₁ s₂ := by
  rw [hR.stratProxRel_one_iff_eq, stratId_rel_iff]

/-- Coordinatewise decomposition of `stratProxRel` on nonempty sequences. -/
theorem stratProxRel_cons_cons_iff {R : α → α → unitInterval} {lam : unitInterval} {x y : α}
    {xs ys : List α} :
    stratProxRel R lam (x :: xs) (y :: ys) ↔
      proxCut R lam x y ∧ stratProxRel R lam xs ys :=
  proxCut_listProx_cons_cons_iff

/-- Binary sequential composition of backtracking strategies: first applies `st₁` to `s` and then
applies `st₂` across all backtracking outputs via `List.flatMap`. -/
def stratSeq (st₁ st₂ : SeqStrategy α) : SeqStrategy α := fun s ↦ (st₁ s).flatMap st₂

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.stratSeq`. -/
theorem stratSeq_def (st₁ st₂ : SeqStrategy α) :
    stratSeq st₁ st₂ = fun s ↦ (st₁ s).flatMap st₂ := rfl

/-- Applying `stratSeq st₁ st₂` to `s` evaluates `(st₁ s).flatMap st₂`. -/
@[simp, grind =]
theorem stratSeq_apply (st₁ st₂ : SeqStrategy α) (s : List α) :
    stratSeq st₁ st₂ s = (st₁ s).flatMap st₂ := rfl

/-- Membership in `stratSeq st₁ st₂ s₁` holds if and only if some intermediate sequence `u ∈ st₁ s₁`
produces `s₂ ∈ st₂ u`. -/
theorem mem_stratSeq_iff {st₁ st₂ : SeqStrategy α} {s₁ s₂ : List α} :
    s₂ ∈ stratSeq st₁ st₂ s₁ ↔ ∃ u ∈ st₁ s₁, s₂ ∈ st₂ u := List.mem_flatMap

/-- Relational composition law for `stratSeq`. -/
theorem stratSeq_rel_iff {st₁ st₂ : SeqStrategy α} {s₁ s₂ : List α} :
    (stratSeq st₁ st₂).Rel s₁ s₂ ↔ ∃ u, st₁.Rel s₁ u ∧ st₂.Rel u s₂ := by
  simp only [SeqStrategy.rel_iff, mem_stratSeq_iff]

private lemma list_flatMap_assoc {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x ↦ (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

private lemma list_flatMap_pure {α : Type*} (l : List α) : l.flatMap (fun x ↦ [x]) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.singleton_append, ih]

/-- Sequential composition `stratSeq` is associative. -/
theorem stratSeq_assoc (st₁ st₂ st₃ : SeqStrategy α) :
    stratSeq (stratSeq st₁ st₂) st₃ = stratSeq st₁ (stratSeq st₂ st₃) := by
  funext s; exact list_flatMap_assoc (st₁ s) st₂ st₃

/-- Left identity law for `stratSeq`: `stratSeq stratId st = st`. -/
@[simp, grind =]
theorem stratSeq_stratId_left (st : SeqStrategy α) : stratSeq stratId st = st := by
  funext s
  simp only [stratSeq_apply, stratId_apply, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Right identity law for `stratSeq`: `stratSeq st stratId = st`. -/
@[simp, grind =]
theorem stratSeq_stratId_right (st : SeqStrategy α) : stratSeq st stratId = st := by
  funext s; exact list_flatMap_pure (st s)

/-- Failure characterization for `stratSeq`: `stratSeq st₁ st₂` fails on `s` if and only if either
`st₁` fails on `s` or `st₂` fails on every output `u ∈ st₁ s`. -/
theorem stratSeq_fails_iff {st₁ st₂ : SeqStrategy α} {s : List α} :
    (stratSeq st₁ st₂).Fails s ↔ st₁.Fails s ∨ ∀ u ∈ st₁ s, st₂.Fails u := by
  simp only [SeqStrategy.fails_iff, stratSeq_apply, List.flatMap_eq_nil_iff]
  cases h : st₁ s <;> simp

/-- Variadic sequential composition `compose(st₁, ..., stₙ)` of a list of strategies, folding
`stratSeq` with identity `stratId`. -/
def stratCompose : List (SeqStrategy α) → SeqStrategy α
  | [] => stratId
  | st :: sts => stratSeq st (stratCompose sts)

/-- `stratCompose` on the empty strategy list is `stratId`. -/
@[simp, grind =]
theorem stratCompose_nil : stratCompose ([] : List (SeqStrategy α)) = stratId := rfl

/-- `stratCompose` on `st :: sts` sequentially composes `st` with `stratCompose sts`. -/
@[simp, grind =]
theorem stratCompose_cons (st : SeqStrategy α) (sts : List (SeqStrategy α)) :
    stratCompose (st :: sts) = stratSeq st (stratCompose sts) := rfl

/-- `stratCompose` on a singleton `[st]` equals `st`. -/
theorem stratCompose_singleton (st : SeqStrategy α) : stratCompose [st] = st := by
  simp only [stratCompose_cons, stratCompose_nil, stratSeq_stratId_right]

/-- `stratCompose` on a two-element list `[st₁, st₂]` equals `stratSeq st₁ st₂`. -/
theorem stratCompose_pair (st₁ st₂ : SeqStrategy α) :
    stratCompose [st₁, st₂] = stratSeq st₁ st₂ := by
  simp only [stratCompose_cons, stratCompose_nil, stratSeq_stratId_right]

/-- `stratCompose` homomorphically maps list concatenation to `stratSeq`. -/
theorem stratCompose_append (sts₁ sts₂ : List (SeqStrategy α)) :
    stratCompose (sts₁ ++ sts₂) = stratSeq (stratCompose sts₁) (stratCompose sts₂) := by
  induction sts₁ with
  | nil => simp only [List.nil_append, stratCompose_nil, stratSeq_stratId_left]
  | cons st sts₁ ih => simp only [List.cons_append, stratCompose_cons, ih, stratSeq_assoc]

/-- Failure characterization for `stratCompose (st :: sts)`: fails on `s` if and only if either
`st` fails on `s` or `stratCompose sts` fails on every intermediate output `u ∈ st s`. -/
theorem stratCompose_cons_fails_iff {st : SeqStrategy α} {sts : List (SeqStrategy α)} {s : List α} :
    (stratCompose (st :: sts)).Fails s ↔
      st.Fails s ∨ ∀ u ∈ st s, (stratCompose sts).Fails u :=
  stratSeq_fails_iff

/-- Nondeterministic choice strategy `choice(st₁, ..., stₙ)`, concatenating the backtracking output
streams of all component strategies `st ∈ sts` on the input sequence. -/
def stratChoice (sts : List (SeqStrategy α)) : SeqStrategy α :=
  fun s ↦ sts.flatMap (fun st ↦ st s)

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.stratChoice`. -/
theorem stratChoice_def (sts : List (SeqStrategy α)) :
    stratChoice sts = fun s ↦ sts.flatMap (fun st ↦ st s) := rfl

/-- Applying `stratChoice sts` to `s` evaluates `sts.flatMap (fun st ↦ st s)`. -/
@[simp, grind =]
theorem stratChoice_apply (sts : List (SeqStrategy α)) (s : List α) :
    stratChoice sts s = sts.flatMap (fun st ↦ st s) := rfl

/-- `stratChoice` on the empty list always fails (`[]`). -/
theorem stratChoice_nil (s : List α) : stratChoice ([] : List (SeqStrategy α)) s = [] := rfl

/-- `stratChoice` on `st :: sts` appends `st s` and `stratChoice sts s`. -/
theorem stratChoice_cons (st : SeqStrategy α) (sts : List (SeqStrategy α)) (s : List α) :
    stratChoice (st :: sts) s = st s ++ stratChoice sts s := rfl

/-- `stratChoice` on a singleton `[st]` equals `st`. -/
@[simp, grind =]
theorem stratChoice_singleton (st : SeqStrategy α) : stratChoice [st] = st := by
  funext s; simp only [stratChoice_cons, stratChoice_nil, List.append_nil]

/-- Membership in `stratChoice sts s₁` holds if and only if some strategy `st ∈ sts` produces `s₂`
on `s₁`. -/
theorem mem_stratChoice_iff {sts : List (SeqStrategy α)} {s₁ s₂ : List α} :
    s₂ ∈ stratChoice sts s₁ ↔ ∃ st ∈ sts, s₂ ∈ st s₁ := List.mem_flatMap

/-- Relational characterization of `stratChoice`. -/
theorem stratChoice_rel_iff {sts : List (SeqStrategy α)} {s₁ s₂ : List α} :
    (stratChoice sts).Rel s₁ s₂ ↔ ∃ st ∈ sts, st.Rel s₁ s₂ := List.mem_flatMap

/-- Failure characterization for `stratChoice`: `stratChoice sts` fails on `s` if and only if all
component strategies `st ∈ sts` fail on `s`. -/
theorem stratChoice_fails_iff {sts : List (SeqStrategy α)} {s : List α} :
    (stratChoice sts).Fails s ↔ ∀ st ∈ sts, st.Fails s := by
  simp only [SeqStrategy.fails_iff, stratChoice_apply, List.flatMap_eq_nil_iff]

/-- `stratChoice` distributes over strategy-list concatenation by appending result streams. -/
theorem stratChoice_append (sts₁ sts₂ : List (SeqStrategy α)) (s : List α) :
    stratChoice (sts₁ ++ sts₂) s = stratChoice sts₁ s ++ stratChoice sts₂ s :=
  List.flatMap_append

/-- Committed first-non-failing strategy `first_all(st₁, ..., stₙ)`: selects the first strategy
`stᵢ` in `sts` that does not fail on `s` and returns all of its backtracking outputs `stᵢ s`. -/
def stratFirstAll : List (SeqStrategy α) → SeqStrategy α
  | [] => fun _ ↦ []
  | st :: sts => fun s ↦ if st s = [] then stratFirstAll sts s else st s

/-- `stratFirstAll` on the empty list always returns `[]`. -/
@[simp, grind =]
theorem stratFirstAll_nil (s : List α) : stratFirstAll ([] : List (SeqStrategy α)) s = [] := rfl

/-- Recursive unfolding of `stratFirstAll` on `st :: sts`. -/
theorem stratFirstAll_cons (st : SeqStrategy α) (sts : List (SeqStrategy α)) (s : List α) :
    stratFirstAll (st :: sts) s = if st s = [] then stratFirstAll sts s else st s := rfl

/-- When `st` succeeds on `s` (`st s ≠ []`), `stratFirstAll (st :: sts) s` commits to `st s`. -/
theorem stratFirstAll_cons_of_ne_nil {st : SeqStrategy α} (sts : List (SeqStrategy α)) {s : List α}
    (h : st s ≠ []) : stratFirstAll (st :: sts) s = st s := ite_eq_right h

/-- When `st` fails on `s` (`st s = []`), `stratFirstAll (st :: sts) s` falls through to
`stratFirstAll sts s`. -/
theorem stratFirstAll_cons_of_eq_nil {st : SeqStrategy α} (sts : List (SeqStrategy α)) {s : List α}
    (h : st s = []) : stratFirstAll (st :: sts) s = stratFirstAll sts s := ite_eq_left h

/-- `stratFirstAll` on a singleton `[st]` equals `st`. -/
@[simp, grind =]
theorem stratFirstAll_singleton (st : SeqStrategy α) : stratFirstAll [st] = st := by
  funext s
  by_cases h : st s = []
  · rw [stratFirstAll_cons_of_eq_nil [] h, stratFirstAll_nil, h]
  · exact stratFirstAll_cons_of_ne_nil [] h

/-- Failure characterization for `stratFirstAll`: `stratFirstAll sts` fails on `s` if and only if
every strategy `st ∈ sts` fails on `s`. -/
theorem stratFirstAll_fails_iff {sts : List (SeqStrategy α)} {s : List α} :
    (stratFirstAll sts).Fails s ↔ ∀ st ∈ sts, st.Fails s := by
  induction sts with
  | nil => simp [SeqStrategy.fails_iff]
  | cons st sts ih =>
    by_cases h : st s = []
    · rw [SeqStrategy.fails_iff, stratFirstAll_cons_of_eq_nil sts h, ← SeqStrategy.fails_iff, ih,
        List.forall_mem_cons, SeqStrategy.fails_iff]
      exact ⟨fun hsts ↦ ⟨h, hsts⟩, fun hsts ↦ hsts.2⟩
    · rw [SeqStrategy.fails_iff, stratFirstAll_cons_of_ne_nil sts h, List.forall_mem_cons,
        SeqStrategy.fails_iff]
      exact ⟨fun hnil ↦ False.elim (h hnil), fun ⟨hnil, _⟩ ↦ False.elim (h hnil)⟩

/-- Every output of `stratFirstAll sts s` is also an output of `stratChoice sts s`. -/
theorem mem_stratChoice_of_mem_stratFirstAll {sts : List (SeqStrategy α)} {s s' : List α}
    (h : s' ∈ stratFirstAll sts s) : s' ∈ stratChoice sts s := by
  induction sts with
  | nil => simp at h
  | cons st sts ih =>
    rw [stratChoice_cons]; by_cases hst : st s = []
    · rw [stratFirstAll_cons_of_eq_nil sts hst] at h; exact List.mem_append_right _ (ih h)
    · rw [stratFirstAll_cons_of_ne_nil sts hst] at h; exact List.mem_append_left _ h

/-- Committed single-answer first-non-failing strategy `first_one(st₁, ..., stₙ)`: selects the
first strategy `stᵢ` in `sts` that does not fail on `s` and returns only its first output
`(stᵢ s).take 1`. -/
def stratFirstOne (sts : List (SeqStrategy α)) : SeqStrategy α :=
  fun s ↦ (stratFirstAll sts s).take 1

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.stratFirstOne`. -/
theorem stratFirstOne_def (sts : List (SeqStrategy α)) :
    stratFirstOne sts = fun s ↦ (stratFirstAll sts s).take 1 := rfl

/-- Applying `stratFirstOne sts` to `s` takes at most the first element of `stratFirstAll sts s`. -/
@[simp, grind =]
theorem stratFirstOne_apply (sts : List (SeqStrategy α)) (s : List α) :
    stratFirstOne sts s = (stratFirstAll sts s).take 1 := rfl

/-- `stratFirstOne` on the empty list always returns `[]`. -/
theorem stratFirstOne_nil (s : List α) : stratFirstOne ([] : List (SeqStrategy α)) s = [] := rfl

/-- When `st` succeeds on `s` (`st s ≠ []`), `stratFirstOne (st :: sts) s` returns
`(st s).take 1`. -/
theorem stratFirstOne_cons_of_ne_nil {st : SeqStrategy α} (sts : List (SeqStrategy α)) {s : List α}
    (h : st s ≠ []) : stratFirstOne (st :: sts) s = (st s).take 1 := by
  rw [stratFirstOne_apply, stratFirstAll_cons_of_ne_nil sts h]

/-- When `st` fails on `s` (`st s = []`), `stratFirstOne (st :: sts) s` falls through to
`stratFirstOne sts s`. -/
theorem stratFirstOne_cons_of_eq_nil {st : SeqStrategy α} (sts : List (SeqStrategy α)) {s : List α}
    (h : st s = []) : stratFirstOne (st :: sts) s = stratFirstOne sts s := by
  rw [stratFirstOne_apply, stratFirstAll_cons_of_eq_nil sts h, ← stratFirstOne_apply]

/-- Failure characterization for `stratFirstOne`: `stratFirstOne sts` fails on `s` if and only if
every strategy `st ∈ sts` fails on `s`. -/
theorem stratFirstOne_fails_iff {sts : List (SeqStrategy α)} {s : List α} :
    (stratFirstOne sts).Fails s ↔ ∀ st ∈ sts, st.Fails s := by
  rw [← stratFirstAll_fails_iff, SeqStrategy.fails_iff, SeqStrategy.fails_iff, stratFirstOne_apply]
  cases stratFirstAll sts s <;> simp

/-- `stratFirstOne` returns at most one output sequence on every input. -/
theorem stratFirstOne_length_le_one (sts : List (SeqStrategy α)) (s : List α) :
    (stratFirstOne sts s).length ≤ 1 := by
  rw [stratFirstOne_apply, List.length_take]; exact Nat.min_le_left 1 _

/-- `stratFirstOne sts s` has length `1` if and only if some strategy `st ∈ sts` does not fail on
`s`. -/
theorem stratFirstOne_length_eq_one_iff {sts : List (SeqStrategy α)} {s : List α} :
    (stratFirstOne sts s).length = 1 ↔ ∃ st ∈ sts, ¬ st.Fails s := by
  have hnot : (∃ st ∈ sts, ¬ st.Fails s) ↔ ¬ (stratFirstAll sts).Fails s := by
    rw [stratFirstAll_fails_iff]; push Not; rfl
  rw [hnot, SeqStrategy.fails_iff, stratFirstOne_apply]
  cases stratFirstAll sts s <;> simp

/-- Every output of `stratFirstOne sts s` belongs to `stratFirstAll sts s`. -/
theorem mem_stratFirstAll_of_mem_stratFirstOne {sts : List (SeqStrategy α)} {s s' : List α}
    (h : s' ∈ stratFirstOne sts s) : s' ∈ stratFirstAll sts s :=
  List.mem_of_mem_take h

/-- Every output of `stratFirstOne sts s` belongs to `stratChoice sts s`. -/
theorem mem_stratChoice_of_mem_stratFirstOne {sts : List (SeqStrategy α)} {s s' : List α}
    (h : s' ∈ stratFirstOne sts s) : s' ∈ stratChoice sts s :=
  mem_stratChoice_of_mem_stratFirstAll (mem_stratFirstAll_of_mem_stratFirstOne h)

/-- Deterministic bounded-fuel normal-form iteration of a partial single-step sequence
transformation `step : List α → Option (List α)`. -/
def stratNfDet (step : List α → Option (List α)) : ℕ → List α → List α
  | 0, s => s
  | n + 1, s => match step s with | none => s | some s' => stratNfDet step n s'

/-- Zero-fuel base case of `stratNfDet`. -/
@[simp, grind =]
theorem stratNfDet_zero (step : List α → Option (List α)) (s : List α) :
    stratNfDet step 0 s = s := rfl

/-- When `step s = none`, `stratNfDet step n s` immediately returns `s`. -/
theorem stratNfDet_of_eq_none {step : List α → Option (List α)} (n : ℕ) {s : List α}
    (h : step s = none) : stratNfDet step n s = s := by
  cases n with | zero => rfl | succ n => simp [stratNfDet, h]

/-- When `step s = some s'`, `stratNfDet step (n + 1) s` steps to `stratNfDet step n s'`. -/
theorem stratNfDet_succ_of_eq_some {step : List α → Option (List α)} (n : ℕ) {s s' : List α}
    (h : step s = some s') : stratNfDet step (n + 1) s = stratNfDet step n s' := by
  simp [stratNfDet, h]

/-- Every execution of `stratNfDet step n s` for a sound step function `step` produces a multi-step
reduct under `Relation.ReflTransGen r`. -/
theorem reflTransGen_stratNfDet {r : List α → List α → Prop} {step : List α → Option (List α)}
    (hsound : ∀ {s s'}, step s = some s' → r s s') (n : ℕ) (s : List α) :
    Relation.ReflTransGen r s (stratNfDet step n s) := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih =>
    cases h : step s with
    | none => rw [stratNfDet_of_eq_none (n + 1) h]
    | some s' => rw [stratNfDet_succ_of_eq_some n h]; exact .head (hsound h) (ih s')

/-- When `step` strictly decreases a measure `meas` bounded by `n`, `stratNfDet step n s` reaches
a normal form of `r`. -/
theorem isNormalForm_stratNfDet {r : List α → List α → Prop} {step : List α → Option (List α)}
    {meas : List α → ℕ} (hnone : ∀ {s}, step s = none → Relation.IsNormalForm r s)
    (hdec : ∀ {s s'}, step s = some s' → meas s' < meas s)
    (n : ℕ) {s : List α} (hmeas : meas s ≤ n) :
    Relation.IsNormalForm r (stratNfDet step n s) := by
  induction n generalizing s with
  | zero =>
    cases h : step s with | none => exact hnone h | some s' => have hlt := hdec h; omega
  | succ n ih =>
    cases h : step s with
    | none => rw [stratNfDet_of_eq_none (n + 1) h]; exact hnone h
    | some s' => rw [stratNfDet_succ_of_eq_some n h]; have hlt := hdec h; exact ih (by omega)

/-- When `step` is sound for `r`, complete on normal forms, and strictly decreases `meas`,
`stratNfDet step (meas s) s` computes a normal form of `s` under `r` (`Relation.HasNormalForm`). -/
theorem hasNormalForm_stratNfDet {r : List α → List α → Prop} {step : List α → Option (List α)}
    {meas : List α → ℕ} (hsound : ∀ {s s'}, step s = some s' → r s s')
    (hnone : ∀ {s}, step s = none → Relation.IsNormalForm r s)
    (hdec : ∀ {s s'}, step s = some s' → meas s' < meas s) (s : List α) :
    Relation.HasNormalForm r s (stratNfDet step (meas s) s) :=
  ⟨reflTransGen_stratNfDet hsound (meas s) s,
    isNormalForm_stratNfDet hnone hdec (meas s) le_rfl⟩

/-- Normal-form strategy `nf(st)` induced by a deterministic single-step evaluator `step` and fuel
measure `fuel`, returning the singleton stream `[stratNfDet step (fuel s) s]`. -/
def stratNfOfStep (step : List α → Option (List α)) (fuel : List α → ℕ) : SeqStrategy α :=
  fun s ↦ [stratNfDet step (fuel s) s]

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.stratNfOfStep`. -/
theorem stratNfOfStep_def (step : List α → Option (List α)) (fuel : List α → ℕ) :
    stratNfOfStep step fuel = fun s ↦ [stratNfDet step (fuel s) s] := rfl

/-- Applying `stratNfOfStep step fuel` to `s` yields `[stratNfDet step (fuel s) s]`. -/
@[simp, grind =]
theorem stratNfOfStep_apply (step : List α → Option (List α)) (fuel : List α → ℕ) (s : List α) :
    stratNfOfStep step fuel s = [stratNfDet step (fuel s) s] := rfl

/-- The normal-form strategy `stratNfOfStep` never fails (`nf(st)` always succeeds, returning the
input sequence itself if `st` fails on the first step). -/
theorem not_stratNfOfStep_fails (step : List α → Option (List α)) (fuel : List α → ℕ)
    (s : List α) : ¬ (stratNfOfStep step fuel).Fails s := by
  simp [SeqStrategy.fails_iff]

/-- When `step s = none`, `stratNfOfStep step fuel s` returns `[s]`. -/
theorem stratNfOfStep_of_eq_none {step : List α → Option (List α)} (fuel : List α → ℕ)
    {s : List α} (h : step s = none) : stratNfOfStep step fuel s = [s] := by
  rw [stratNfOfStep_apply, stratNfDet_of_eq_none (fuel s) h]

/-- Coordinatewise sequence mapping strategy `map(st)`: applies a single-term strategy
`st : α → List α` independently to each term in the input sequence and collects all output
sequences via backtracking. -/
def stratMap (st : α → List α) : SeqStrategy α
  | [] => [[]]
  | x :: xs => (st x).flatMap (fun y ↦ (stratMap st xs).map (fun ys ↦ y :: ys))

/-- `stratMap st` on the empty sequence returns `[[]]`. -/
@[simp, grind =]
theorem stratMap_nil (st : α → List α) : stratMap st [] = [[]] := rfl

/-- `stratMap st` on `x :: xs` pairs every `y ∈ st x` with every `ys ∈ stratMap st xs`. -/
@[simp, grind =]
theorem stratMap_cons (st : α → List α) (x : α) (xs : List α) :
    stratMap st (x :: xs) =
      (st x).flatMap (fun y ↦ (stratMap st xs).map (fun ys ↦ y :: ys)) := rfl

/-- Coordinatewise membership characterization of `stratMap`: `ys ∈ stratMap st xs` holds if and
only if `List.Forall₂ (fun x y ↦ y ∈ st x) xs ys`. -/
@[simp, grind =]
theorem mem_stratMap_iff {st : α → List α} {xs ys : List α} :
    ys ∈ stratMap st xs ↔ List.Forall₂ (fun x y ↦ y ∈ st x) xs ys := by
  induction xs generalizing ys with
  | nil => simp only [stratMap_nil, List.mem_singleton, List.forall₂_nil_left_iff]
  | cons x xs ih =>
    simp only [stratMap_cons, List.mem_flatMap, List.mem_map]
    refine ⟨fun ⟨y, hy, ys', hys', h⟩ ↦ h ▸ List.Forall₂.cons hy (ih.mp hys'), fun h ↦ ?_⟩
    cases h with | cons hy hrest => exact ⟨_, hy, _, ih.mpr hrest, rfl⟩

/-- Every output sequence of `stratMap st xs` has the same length as `xs`. -/
theorem length_eq_of_mem_stratMap {st : α → List α} {xs ys : List α}
    (h : ys ∈ stratMap st xs) : ys.length = xs.length :=
  (mem_stratMap_iff.mp h).length_eq.symm

/-- Failure characterization for `stratMap`: `stratMap st` fails on `xs` if and only if `st` fails
(`st x = []`) on at least one term `x ∈ xs`. -/
theorem stratMap_fails_iff {st : α → List α} {xs : List α} :
    (stratMap st).Fails xs ↔ ∃ x ∈ xs, st x = [] := by
  induction xs with
  | nil => simp [SeqStrategy.fails_iff]
  | cons x xs ih =>
    simp only [SeqStrategy.fails_iff, stratMap_cons, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
      List.mem_cons, exists_eq_or_imp]
    by_cases hx : st x = []
    · simp [hx]
    · simp only [hx, false_or]
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (st x) hx
      rw [← ih, SeqStrategy.fails_iff]; exact ⟨fun h ↦ h y hy, fun h _ _ ↦ h⟩

/-- Mapping a deterministic single-term transformation `fun x ↦ [f x]` yields the singleton stream
`[xs.map f]`. -/
@[simp]
theorem stratMap_singleton (f : α → α) (xs : List α) :
    stratMap (fun x ↦ [f x]) xs = [xs.map f] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [stratMap_cons, ih, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil]

/-- Mapping the pure single-term identity `fun x ↦ [x]` yields the sequence identity strategy
`stratId`. -/
@[simp, grind =]
theorem stratMap_pure : stratMap (fun x : α ↦ [x]) = stratId := by
  funext xs; simp only [stratMap_singleton, List.map_id', stratId_apply]

/-- Deterministic pre-composition law for `stratMap`: mapping `fun x ↦ st (f x)` equals the
sequential strategy composition `stratSeq (stratMap (fun x ↦ [f x])) (stratMap st)`. -/
theorem stratMap_comp (f : α → α) (st : α → List α) :
    stratMap (fun x : α ↦ st (f x)) = stratSeq (stratMap (fun x ↦ [f x])) (stratMap st) := by
  funext xs; induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [stratSeq_apply, stratMap_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at ih ⊢
    rw [stratMap_cons, List.map_cons, stratMap_cons, ih]

/-- Relational functorial composition law for `stratMap`: `ys` is an output of
`stratMap (fun x ↦ (st₁ x).flatMap st₂) xs` if and only if `ys` is an output of
`stratSeq (stratMap st₁) (stratMap st₂) xs`. -/
theorem mem_stratMap_flatMap_iff {st₁ st₂ : α → List α} {xs ys : List α} :
    ys ∈ stratMap (fun x : α ↦ (st₁ x).flatMap st₂) xs ↔
      ys ∈ stratSeq (stratMap st₁) (stratMap st₂) xs := by
  simp only [mem_stratMap_iff, mem_stratSeq_iff, List.mem_flatMap]
  induction xs generalizing ys with
  | nil => simp only [List.forall₂_nil_left_iff, exists_eq_left]
  | cons x xs ih =>
    refine ⟨fun h ↦ ?_, fun ⟨u, hu, hy⟩ ↦ ?_⟩
    · cases h with
      | cons hx hxs =>
        rcases hx with ⟨z, hz, hy⟩; rcases (ih (ys := _)).mp hxs with ⟨zs, hzs, hys⟩
        exact ⟨z :: zs, List.Forall₂.cons hz hzs, List.Forall₂.cons hy hys⟩
    · cases hu with
      | cons hz hzs =>
        cases hy with | cons hy hys =>
          exact List.Forall₂.cons ⟨_, hz, hy⟩ ((ih (ys := _)).mpr ⟨_, hzs, hys⟩)

/-- Relational equality of `stratMap (fun x ↦ (st₁ x).flatMap st₂)` and
`stratSeq (stratMap st₁) (stratMap st₂)`. -/
theorem stratMap_flatMap_rel (st₁ st₂ : α → List α) :
    (stratMap (fun x : α ↦ (st₁ x).flatMap st₂)).Rel =
      (stratSeq (stratMap st₁) (stratMap st₂)).Rel := by
  funext xs ys; exact propext mem_stratMap_flatMap_iff

end StrategyCombinators

section SortingExample

variable {α : Type*}

/-- One-step adjacent violation swap (`swap(f_Ordering)`): swaps two neighboring elements `x, y`
in `pre ++ [x, y] ++ suf` when they violate the ordering relation `r` (`¬ r x y`), producing
`pre ++ [y, x] ++ suf`. -/
def SwapStep (r : α → α → Prop) (s₁ s₂ : List α) : Prop :=
  ∃ pre x y suf, s₁ = pre ++ [x, y] ++ suf ∧ s₂ = pre ++ [y, x] ++ suf ∧ ¬ r x y

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.SwapStep`. -/
theorem swapStep_def (r : α → α → Prop) (s₁ s₂ : List α) :
    SwapStep r s₁ s₂ =
      ∃ pre x y suf, s₁ = pre ++ [x, y] ++ suf ∧ s₂ = pre ++ [y, x] ++ suf ∧ ¬ r x y := rfl

/-- Existential characterization of `Papers.arxiv_2108_11699.RhoLog.SwapStep`. -/
@[simp, grind =]
theorem swapStep_iff {r : α → α → Prop} {s₁ s₂ : List α} :
    SwapStep r s₁ s₂ ↔
      ∃ pre x y suf, s₁ = pre ++ [x, y] ++ suf ∧ s₂ = pre ++ [y, x] ++ suf ∧ ¬ r x y := Iff.rfl

/-- Prepending a common prefix preserves `SwapStep`. -/
theorem SwapStep.append_left {r : α → α → Prop} {s₁ s₂ : List α} (pfx : List α)
    (h : SwapStep r s₁ s₂) : SwapStep r (pfx ++ s₁) (pfx ++ s₂) := by
  rcases h with ⟨pre, x, y, suf, rfl, rfl, hnot⟩
  exact ⟨pfx ++ pre, x, y, suf, by simp [List.append_assoc], by simp [List.append_assoc], hnot⟩

/-- Prepending a single head element preserves `SwapStep`. -/
theorem SwapStep.cons {r : α → α → Prop} {s₁ s₂ : List α} (a : α) (h : SwapStep r s₁ s₂) :
    SwapStep r (a :: s₁) (a :: s₂) := h.append_left [a]

/-- Appending a common suffix preserves `SwapStep`. -/
theorem SwapStep.append_right {r : α → α → Prop} {s₁ s₂ : List α} (sfx : List α)
    (h : SwapStep r s₁ s₂) : SwapStep r (s₁ ++ sfx) (s₂ ++ sfx) := by
  rcases h with ⟨pre, x, y, suf, rfl, rfl, hnot⟩
  exact ⟨pre, x, y, suf ++ sfx, by simp [List.append_assoc], by simp [List.append_assoc], hnot⟩

/-- Every `SwapStep` is a permutation (`List.Perm`). -/
theorem SwapStep.perm {r : α → α → Prop} {s₁ s₂ : List α} (h : SwapStep r s₁ s₂) : s₁ ~ s₂ := by
  rcases h with ⟨pre, x, y, suf, rfl, rfl, _⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact (List.Perm.swap y x suf).append_left pre

/-- Every `SwapStep` preserves sequence length. -/
theorem SwapStep.length_eq {r : α → α → Prop} {s₁ s₂ : List α} (h : SwapStep r s₁ s₂) :
    s₂.length = s₁.length := h.perm.length_eq.symm

/-- Multi-step reduction under `SwapStep` preserves permutation equivalence (`List.Perm`). -/
theorem reflTransGen_swapStep_perm {r : α → α → Prop} {s₁ s₂ : List α}
    (h : Relation.ReflTransGen (SwapStep r) s₁ s₂) : s₁ ~ s₂ := by
  induction h with | refl => exact List.Perm.refl s₁ | tail _ hstep ih => exact ih.trans hstep.perm

/-- Normal-form characterization for `SwapStep`: a sequence `s` is in normal form with respect to
`SwapStep r` if and only if every adjacent pair satisfies `r` (`s.IsChain r`). -/
theorem isNormalForm_swapStep_iff_isChain {r : α → α → Prop} {s : List α} :
    Relation.IsNormalForm (SwapStep r) s ↔ s.IsChain r := by
  refine ⟨fun hnf ↦ ?_, fun hchain s₂ ⟨pre, x, y, suf, hs₁, _, hnot⟩ ↦ ?_⟩
  · induction s with
    | nil => exact List.IsChain.nil
    | cons x xs ih =>
      cases xs with
      | nil => exact List.IsChain.singleton x
      | cons y ys =>
        have hxy : r x y := by
          by_contra hnot; exact hnf (y :: x :: ys) ⟨[], x, y, ys, rfl, rfl, hnot⟩
        exact List.IsChain.cons_cons hxy (ih fun s' hs' ↦ hnf (x :: s') (hs'.cons x))
  · have happ : (pre ++ (x :: y :: suf)).IsChain r := by simpa [hs₁, List.append_assoc] using hchain
    cases happ.right_of_append with | cons_cons hxy _ => exact hnot hxy

/-- When `r` is transitive (`[IsTrans α r]`), a sequence `s` is in normal form with respect to
`SwapStep r` if and only if `s` is pairwise sorted (`s.Pairwise r`). -/
theorem isNormalForm_swapStep_iff_pairwise {r : α → α → Prop} [IsTrans α r] {s : List α} :
    Relation.IsNormalForm (SwapStep r) s ↔ s.Pairwise r := by
  rw [isNormalForm_swapStep_iff_isChain, List.isChain_iff_pairwise]

/-- Number of out-of-order pairs `(x, y)` in a sequence where `x` appears before `y` and
`¬ r x y`. -/
def inversionCount (r : α → α → Prop) [DecidableRel r] : List α → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y ↦ decide (¬ r x y)) + inversionCount r xs

/-- The empty sequence has `0` inversions. -/
@[simp, grind =]
theorem inversionCount_nil (r : α → α → Prop) [DecidableRel r] : inversionCount r [] = 0 := rfl

/-- Recursive unfolding of `inversionCount` on `x :: xs`. -/
@[simp, grind =]
theorem inversionCount_cons (r : α → α → Prop) [DecidableRel r] (x : α) (xs : List α) :
    inversionCount r (x :: xs) =
      xs.countP (fun y ↦ decide (¬ r x y)) + inversionCount r xs := rfl

/-- Any singleton sequence `[x]` has `0` inversions. -/
@[simp, grind =]
theorem inversionCount_singleton (r : α → α → Prop) [DecidableRel r] (x : α) :
    inversionCount r [x] = 0 := rfl

/-- A sequence has `0` inversions with respect to `r` if and only if it is pairwise `r`-ordered. -/
theorem inversionCount_eq_zero_iff_pairwise {r : α → α → Prop} [DecidableRel r] {s : List α} :
    inversionCount r s = 0 ↔ s.Pairwise r := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [inversionCount_cons, Nat.add_eq_zero_iff, List.countP_eq_zero,
      decide_eq_true_iff, not_not, ih, List.pairwise_cons]

private lemma inversionCount_append_of_perm {r : α → α → Prop} [DecidableRel r] (pre : List α)
    {u v : List α} (hperm : u ~ v) (hinv : inversionCount r v + 1 = inversionCount r u) :
    inversionCount r (pre ++ v) + 1 = inversionCount r (pre ++ u) := by
  induction pre with
  | nil => exact hinv
  | cons a pre ih =>
    simp only [List.cons_append, inversionCount_cons]
    have hcnt := ((hperm.append_left pre).countP_eq (fun y ↦ decide (¬ r a y))).symm
    omega

/-- Under a total relation `r` (`[Std.Total r]`), every `SwapStep r s₁ s₂` strictly decreases
`inversionCount r` by exactly `1`. -/
theorem SwapStep.inversionCount_eq {r : α → α → Prop} [DecidableRel r] [Std.Total r]
    {s₁ s₂ : List α} (h : SwapStep r s₁ s₂) :
    inversionCount r s₂ + 1 = inversionCount r s₁ := by
  rcases h with ⟨pre, x, y, suf, rfl, rfl, hnot⟩
  have h₁ : pre ++ [x, y] ++ suf = pre ++ (x :: y :: suf) := by simp [List.append_assoc]
  have h₂ : pre ++ [y, x] ++ suf = pre ++ (y :: x :: suf) := by simp [List.append_assoc]
  rw [h₁, h₂]
  refine inversionCount_append_of_perm pre (List.Perm.swap y x suf) ?_
  have hryx : r y x := (Std.Total.total x y).resolve_left hnot
  simp only [inversionCount_cons, List.countP_cons, hnot, not_false_eq_true, decide_true, ite_true,
    hryx, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
  omega

/-- Under a total relation `r`, every `SwapStep r s₁ s₂` strictly decreases `inversionCount r`. -/
theorem SwapStep.inversionCount_lt {r : α → α → Prop} [DecidableRel r] [Std.Total r]
    {s₁ s₂ : List α} (h : SwapStep r s₁ s₂) :
    inversionCount r s₂ < inversionCount r s₁ := by
  have heq := h.inversionCount_eq; omega

/-- Strong normalization of `SwapStep`: when `r` is total (`[Std.Total r]`), `SwapStep r` is
terminating (`Relation.IsTerminating`). -/
theorem isTerminating_swapStep (r : α → α → Prop) [Std.Total r] :
    Relation.IsTerminating (SwapStep r) := by
  classical
  rw [Relation.isTerminating_iff]
  exact Subrelation.wf (fun h ↦ h.inversionCount_lt) (measure (inversionCount r)).wf

private lemma pairwise_mergeSort_le [LinearOrder α] (s : List α) :
    (s.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  have htr : ∀ a b c : α, decide (a ≤ b) = true → decide (b ≤ c) = true → decide (a ≤ c) = true :=
    fun _ _ _ hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have htot : ∀ a b : α, (decide (a ≤ b) || decide (b ≤ a)) = true :=
    fun a b ↦ Bool.or_eq_true_iff.mpr ((le_total a b).imp decide_eq_true decide_eq_true)
  exact (s.pairwise_mergeSort htr htot).imp of_decide_eq_true

private lemma eq_mergeSort_of_perm_of_pairwise [LinearOrder α] {s t : List α}
    (hperm : t ~ s) (hpw : t.Pairwise (· ≤ ·)) : t = s.mergeSort (· ≤ ·) :=
  (hperm.trans (List.mergeSort_perm s (· ≤ ·)).symm).eq_of_pairwise
    (fun _ _ _ _ ↦ le_antisymm) hpw (pairwise_mergeSort_le s)

/-- Over a linear order, every list `s` reduces under `SwapStep (· ≤ ·)` to its sorted normal form
`s.mergeSort (· ≤ ·)`. -/
theorem hasNormalForm_swapStep_mergeSort [LinearOrder α] (s : List α) :
    Relation.HasNormalForm (SwapStep (· ≤ ·)) s (s.mergeSort (· ≤ ·)) := by
  obtain ⟨nf, hred, hnf⟩ :=
    Relation.exists_hasNormalForm_of_isTerminating (isTerminating_swapStep (α := α) (· ≤ ·)) s
  exact eq_mergeSort_of_perm_of_pairwise (reflTransGen_swapStep_perm hred).symm
    (isNormalForm_swapStep_iff_pairwise.mp hnf) ▸ ⟨hred, hnf⟩

/-- Uniqueness of normal forms for `SwapStep (· ≤ ·)` over a linear order: `s'` is a normal form
of `s` under `SwapStep (· ≤ ·)` if and only if `s' = s.mergeSort (· ≤ ·)`. -/
theorem hasNormalForm_swapStep_iff [LinearOrder α] {s s' : List α} :
    Relation.HasNormalForm (SwapStep (· ≤ ·)) s s' ↔ s' = s.mergeSort (· ≤ ·) :=
  ⟨fun ⟨hred, hnf⟩ ↦ eq_mergeSort_of_perm_of_pairwise (reflTransGen_swapStep_perm hred).symm
    (isNormalForm_swapStep_iff_pairwise.mp hnf), fun h ↦ h ▸ hasNormalForm_swapStep_mergeSort s⟩

/-- Global confluence (`Relation.IsConfluent`) of `SwapStep (· ≤ ·)` over any linear order. -/
theorem isConfluent_swapStep [LinearOrder α] :
    Relation.IsConfluent (SwapStep (α := α) (· ≤ ·)) := by
  intro a b c hab hac
  have hb := eq_mergeSort_of_perm_of_pairwise ((List.mergeSort_perm b (· ≤ ·)).trans
    (reflTransGen_swapStep_perm hab).symm) (pairwise_mergeSort_le b)
  have hc := eq_mergeSort_of_perm_of_pairwise ((List.mergeSort_perm c (· ≤ ·)).trans
    (reflTransGen_swapStep_perm hac).symm) (pairwise_mergeSort_le c)
  exact ⟨a.mergeSort (· ≤ ·), hb ▸ (hasNormalForm_swapStep_mergeSort b).1,
    hc ▸ (hasNormalForm_swapStep_mergeSort c).1⟩

/-- Deterministic one-step leftmost violation swap: scans `s` from left to right and swaps the
first adjacent pair `(x, y)` satisfying `¬ r x y`, or returns `none` if `s` is already sorted. -/
def swapStepLeftmost (r : α → α → Prop) [DecidableRel r] : List α → Option (List α)
  | [] => none
  | [_] => none
  | x :: y :: ys =>
    if ¬ r x y then some (y :: x :: ys) else (swapStepLeftmost r (y :: ys)).map (x :: ·)

/-- `swapStepLeftmost` on `[]` returns `none`. -/
@[simp, grind =]
theorem swapStepLeftmost_nil (r : α → α → Prop) [DecidableRel r] :
    swapStepLeftmost r [] = none := rfl

/-- `swapStepLeftmost` on `[x]` returns `none`. -/
@[simp, grind =]
theorem swapStepLeftmost_singleton (r : α → α → Prop) [DecidableRel r] (x : α) :
    swapStepLeftmost r [x] = none := rfl

/-- When `¬ r x y`, `swapStepLeftmost r (x :: y :: ys)` immediately swaps `x` and `y`. -/
theorem swapStepLeftmost_cons_cons_of_not {r : α → α → Prop} [DecidableRel r] {x y : α}
    (ys : List α) (h : ¬ r x y) :
    swapStepLeftmost r (x :: y :: ys) = some (y :: x :: ys) :=
  ite_eq_left h

/-- When `r x y`, `swapStepLeftmost r (x :: y :: ys)` recurses into `y :: ys`. -/
theorem swapStepLeftmost_cons_cons_of_rel {r : α → α → Prop} [DecidableRel r] {x y : α}
    (ys : List α) (h : r x y) :
    swapStepLeftmost r (x :: y :: ys) = (swapStepLeftmost r (y :: ys)).map (x :: ·) :=
  ite_eq_right (not_not.mpr h)

/-- `swapStepLeftmost r s = none` holds if and only if `s` is in normal form with respect to
`SwapStep r`. -/
theorem swapStepLeftmost_eq_none_iff {r : α → α → Prop} [DecidableRel r] {s : List α} :
    swapStepLeftmost r s = none ↔ Relation.IsNormalForm (SwapStep r) s := by
  rw [isNormalForm_swapStep_iff_isChain]
  match s with
  | [] | [x] => simp
  | x :: y :: ys =>
    by_cases hxy : r x y
    · rw [swapStepLeftmost_cons_cons_of_rel ys hxy, Option.map_eq_none_iff,
        swapStepLeftmost_eq_none_iff, isNormalForm_swapStep_iff_isChain, List.isChain_cons_cons]
      exact ⟨fun h ↦ ⟨hxy, h⟩, fun h ↦ h.2⟩
    · rw [swapStepLeftmost_cons_cons_of_not ys hxy, List.isChain_cons_cons]
      exact ⟨fun h ↦ by simp at h, fun ⟨h, _⟩ ↦ False.elim (hxy h)⟩

/-- Soundness of `swapStepLeftmost`: whenever `swapStepLeftmost r s = some s'`, `SwapStep r s s'`
holds. -/
theorem swapStep_of_swapStepLeftmost {r : α → α → Prop} [DecidableRel r] {s s' : List α}
    (h : swapStepLeftmost r s = some s') : SwapStep r s s' := by
  match s with
  | [] | [x] => simp at h
  | x :: y :: ys =>
    by_cases hxy : r x y
    · rw [swapStepLeftmost_cons_cons_of_rel ys hxy, Option.map_eq_some_iff] at h
      rcases h with ⟨s₁, hs₁, rfl⟩; exact (swapStep_of_swapStepLeftmost hs₁).cons x
    · rw [swapStepLeftmost_cons_cons_of_not ys hxy, Option.some.injEq] at h
      exact h ▸ ⟨[], x, y, ys, rfl, rfl, hxy⟩

/-- Under a total relation `r`, iterating `swapStepLeftmost r` for `inversionCount r s` fuel reaches
a normal form of `s` under `SwapStep r`. -/
theorem hasNormalForm_stratNfDet_swapStepLeftmost {r : α → α → Prop} [DecidableRel r] [Std.Total r]
    (s : List α) :
    Relation.HasNormalForm (SwapStep r) s
      (stratNfDet (swapStepLeftmost r) (inversionCount r s) s) :=
  hasNormalForm_stratNfDet swapStep_of_swapStepLeftmost swapStepLeftmost_eq_none_iff.mp
    (fun h ↦ (swapStep_of_swapStepLeftmost h).inversionCount_lt) s

/-- Exhaustive leftmost swap strategy `nf(swap(f_Ordering))`, iterating `swapStepLeftmost r` to
normal form with fuel `inversionCount r`. -/
def nfSwapLeftmost (r : α → α → Prop) [DecidableRel r] : SeqStrategy α :=
  stratNfOfStep (swapStepLeftmost r) (inversionCount r)

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.nfSwapLeftmost`. -/
theorem nfSwapLeftmost_def (r : α → α → Prop) [DecidableRel r] :
    nfSwapLeftmost r = stratNfOfStep (swapStepLeftmost r) (inversionCount r) := rfl

/-- Applying `nfSwapLeftmost r` to `s` returns the singleton stream containing
`stratNfDet (swapStepLeftmost r) (inversionCount r s) s`. -/
@[simp, grind =]
theorem nfSwapLeftmost_apply (r : α → α → Prop) [DecidableRel r] (s : List α) :
    nfSwapLeftmost r s = [stratNfDet (swapStepLeftmost r) (inversionCount r s) s] := rfl

/-- The `PρLog` sorting strategy `bubble_sort(f_Ordering) := first_one(nf(swap(f_Ordering)))`. -/
def bubbleSortStrat (r : α → α → Prop) [DecidableRel r] : SeqStrategy α :=
  stratFirstOne [nfSwapLeftmost r]

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.bubbleSortStrat`. -/
theorem bubbleSortStrat_def (r : α → α → Prop) [DecidableRel r] :
    bubbleSortStrat r = stratFirstOne [nfSwapLeftmost r] := rfl

/-- Applying `bubbleSortStrat r` to `s` coincides with `nfSwapLeftmost r s`. -/
@[simp, grind =]
theorem bubbleSortStrat_apply (r : α → α → Prop) [DecidableRel r] (s : List α) :
    bubbleSortStrat r s = [stratNfDet (swapStepLeftmost r) (inversionCount r s) s] := rfl

/-- Over a linear order, `nfSwapLeftmost (· ≤ ·) s` computes `[s.mergeSort (· ≤ ·)]`. -/
theorem nfSwapLeftmost_eq_mergeSort [LinearOrder α] (s : List α) :
    nfSwapLeftmost (· ≤ ·) s = [s.mergeSort (· ≤ ·)] := by
  rw [nfSwapLeftmost_apply,
    hasNormalForm_swapStep_iff.mp (hasNormalForm_stratNfDet_swapStepLeftmost s)]

/-- Over a linear order, `bubbleSortStrat (· ≤ ·) s` computes the unique sorted sequence
`[s.mergeSort (· ≤ ·)]`. -/
theorem bubbleSortStrat_eq_mergeSort [LinearOrder α] (s : List α) :
    bubbleSortStrat (· ≤ ·) s = [s.mergeSort (· ≤ ·)] := by
  rw [bubbleSortStrat_apply,
    hasNormalForm_swapStep_iff.mp (hasNormalForm_stratNfDet_swapStepLeftmost s)]

/-- Concrete execution of `bubble_sort(=<)` on `[1, 3, 4, 3, 2]` yielding `[[1, 2, 3, 3, 4]]`. -/
theorem bubbleSortStrat_example :
    bubbleSortStrat (· ≤ ·) [1, 3, 4, 3, 2] = [[1, 2, 3, 3, 4]] := by
  decide

end SortingExample

end Papers.arxiv_2108_11699.RhoLog
