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

public import PaperLib.Logic.ManyValued.FuzzySet
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Fuzzy Proximity Relations and Approximate Duplicate Merging

This module formalizes unit-interval fuzzy proximity relations, threshold $\lambda$-cut relations,
Gödel (minimum) sequence proximity lifting, approximate duplicate merging (`merge_proximals` and
`merge_all_proximals`), and the concrete Example 3 evaluations of Besik Dundua,
*"PρLog: a system for rule-based programming"* (`arXiv:2108.11699v2`):

1. **Fuzzy proximity relations and threshold cuts** (`IsProximityRel`, `crispProx`, `proxCut`,
   `listProx`, `IsMinTransitive`): reflexive, symmetric, degree-`1`-separating `[0, 1]`-valued
   relations, crisp equality proximity, threshold $\lambda$-cuts bridged to
   `FuzzySet.LFuzzySet.weakCut`, reduction of the degree-`1` cut `proxCut R 1` to crisp equality
   (`id` as `prox(1)`), and minimum lifting `listProx` to equal-length lists.
2. **Approximate duplicate merging and deterministic strategies** (`MergeProxStep`, `dedupRight`,
   `MergeProxPath`, `mergeStepLeftmost`, `mergeAllLeftmost`, `mergeStepBorder`, `mergeAllBorder`):
   single-step approximate duplicate deletion, strong normalization, pairwise normal-form
   characterization, right-retaining crisp deduplication and global confluence at threshold `1`,
   minimum-graded multi-step paths, and both leftmost-pair and border-pair deterministic normal-form
   evaluators.
3. **Example 3 analysis and strategy comparison** (`ProxSym`, `exampleProxSym`): verification that
   `exampleProxSym` is a non-min-transitive proximity relation, non-confluence of `MergeProxStep`
   at threshold `1/2` on `[a, b, d, b, c]`, exact evaluations under `mergeAllLeftmost` and
   `mergeAllBorder` across all four queries, and classification of all nondeterministic normal forms
   and path degrees on `[b, d, b, c, a]` at threshold `1/2`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_11699.RhoLog`:

- `IsProximityRel`, `crispProx`, `proxCut`, `listProx`, `IsMinTransitive`,
  `IsProximityRel.proxCut_one_iff`, `IsProximityRel.listProx`.
- `MergeProxStep`, `isTerminating_mergeProxStep`, `isNormalForm_mergeProxStep_iff`,
  `IsProximityRel.isNormalForm_mergeProxStep_iff`,
  `IsProximityRel.isNormalForm_mergeProxStep_one_iff`, `dedupRight`,
  `IsProximityRel.isConfluent_mergeProxStep_one`.
- `MergeProxPath`, `mergeStepLeftmost`, `mergeAllLeftmost`, `mergeStepBorder`, `mergeAllBorder`.
- `ProxSym`, `exampleProxSym`, `isProximityRel_exampleProxSym`,
  `not_isMinTransitive_exampleProxSym`,
  `not_isConfluent_mergeProxStep_exampleProxSym_degHalf`, `mergeAllLeftmost_bdbca_degHalf`,
  `mergeAllBorder_bdbca_degHalf`, `hasNormalForm_bdbca_degHalf_iff`,
  `mergeProxPath_bdbca_degHalf_iff`.

## Source correspondence

- `main.tex` (`arXiv:2108.11699v2`, `\section{Inference and
  strategies}`, p. 4, l. 121): `IsProximityRel`, `crispProx`, `proxCut`,
  `mem_weakCut_uncurry_iff`, `IsProximityRel.proxCut_one_iff`, `listProx`,
  `IsProximityRel.listProx`, `IsMinTransitive`.
- `main.tex` (`arXiv:2108.11699v2`, `\section{Examples}`, Example 3
  *"Using proximity"*, p. 5, ll. 215–221): `MergeProxStep`, `isTerminating_mergeProxStep`,
  `isNormalForm_mergeProxStep_iff`, `dedupRight`, `IsProximityRel.isConfluent_mergeProxStep_one`,
  `MergeProxPath`, `mergeStepLeftmost`, `mergeAllLeftmost`, `mergeStepBorder`, `mergeAllBorder`.
- `main.tex` (`arXiv:2108.11699v2`, `\section{Examples}`, Example 3
  *"Using proximity"*, pp. 5–6, ll. 222–248): `ProxSym`, `exampleProxSym`,
  `isProximityRel_exampleProxSym`, `not_isMinTransitive_exampleProxSym`,
  `not_isConfluent_mergeProxStep_exampleProxSym_degHalf`,
  `mergeAllLeftmost_abdbc_degHalf`, `mergeAllLeftmost_abdbc_degSevenTenths`,
  `mergeAllLeftmost_bdbca_degHalf`, `mergeAllLeftmost_bdbca_degHalf_snd_ne`,
  `mergeAllLeftmost_bdbca_degSevenTenths`, `mergeAllBorder_abdbc_degHalf`,
  `mergeAllBorder_abdbc_degSevenTenths`, `mergeAllBorder_bdbca_degHalf`,
  `mergeAllBorder_bdbca_degSevenTenths`, `hasNormalForm_bdbca_degHalf_iff`,
  `mergeProxPath_bdbca_degHalf_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2108_11699.RhoLog

open scoped List

section ProximityRelations

variable {α : Type*}

/-- A fuzzy proximity relation on `α` valued in `unitInterval` (`[0, 1]`): reflexive (`R x x = 1`),
symmetric (`R x y = R y x`), and separating at degree `1` (`R x y = 1 → x = y`). -/
def IsProximityRel (R : α → α → unitInterval) : Prop :=
  (∀ x, R x x = 1) ∧ (∀ x y, R x y = R y x) ∧ ∀ x y, R x y = 1 → x = y

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.IsProximityRel`. -/
theorem isProximityRel_def (R : α → α → unitInterval) :
    IsProximityRel R = ((∀ x, R x x = 1) ∧ (∀ x y, R x y = R y x) ∧ ∀ x y, R x y = 1 → x = y) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2108_11699.RhoLog.IsProximityRel`. -/
@[simp, grind =]
theorem isProximityRel_iff {R : α → α → unitInterval} :
    IsProximityRel R ↔ (∀ x, R x x = 1) ∧ (∀ x y, R x y = R y x) ∧ ∀ x y, R x y = 1 → x = y :=
  Iff.rfl

/-- Reflexivity (`R x x = 1`) of a fuzzy proximity relation. -/
theorem IsProximityRel.refl {R : α → α → unitInterval} (hR : IsProximityRel R) (x : α) :
    R x x = 1 := hR.1 x

/-- Symmetry (`R x y = R y x`) of a fuzzy proximity relation. -/
theorem IsProximityRel.symm {R : α → α → unitInterval} (hR : IsProximityRel R) (x y : α) :
    R x y = R y x := hR.2.1 x y

/-- Degree-`1` separation (`R x y = 1 → x = y`) of a fuzzy proximity relation. -/
theorem IsProximityRel.eq_of_eq_one {R : α → α → unitInterval} (hR : IsProximityRel R) {x y : α}
    (h : R x y = 1) : x = y := hR.2.2 x y h

/-- Under `IsProximityRel R`, proximity degree `1` coincides with equality (`R x y = 1 ↔ x = y`). -/
theorem IsProximityRel.eq_one_iff {R : α → α → unitInterval} (hR : IsProximityRel R) {x y : α} :
    R x y = 1 ↔ x = y :=
  ⟨hR.eq_of_eq_one, fun h ↦ h ▸ hR.refl x⟩

/-- Under `IsProximityRel R`, proximity degree `0` implies distinctness (`x ≠ y`). -/
theorem IsProximityRel.ne_of_eq_zero {R : α → α → unitInterval} (hR : IsProximityRel R) {x y : α}
    (h : R x y = 0) : x ≠ y := by
  rintro rfl; rw [hR.refl] at h; exact one_ne_zero h

/-- The crisp equality proximity relation on `α`, taking value `1` on equal elements and `0` on
distinct elements. -/
noncomputable def crispProx (α : Type*) (x y : α) : unitInterval :=
  @ite _ (x = y) (Classical.propDecidable (x = y)) 1 0

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.crispProx`. -/
theorem crispProx_def (α : Type*) (x y : α) :
    crispProx α x y = @ite _ (x = y) (Classical.propDecidable (x = y)) 1 0 := rfl

/-- Evaluating `crispProx` at identical elements yields `1`. -/
@[simp, grind =]
theorem crispProx_self (x : α) : crispProx α x x = 1 := by
  rw [crispProx_def, ite_eq_left rfl]

/-- Evaluating `crispProx` at distinct elements yields `0`. -/
theorem crispProx_of_ne {x y : α} (h : x ≠ y) : crispProx α x y = 0 := by
  rw [crispProx_def, ite_eq_right h]

/-- `crispProx α x y = 1` holds if and only if `x = y`. -/
@[simp, grind =]
theorem crispProx_eq_one_iff {x y : α} : crispProx α x y = 1 ↔ x = y := by
  by_cases h : x = y
  · subst h; simp only [crispProx_self]
  · rw [crispProx_of_ne h]
    exact ⟨fun h01 ↦ False.elim (zero_ne_one h01), fun hxy ↦ False.elim (h hxy)⟩

/-- `crispProx α` is a fuzzy proximity relation for every type `α`. -/
theorem isProximityRel_crispProx (α : Type*) : IsProximityRel (crispProx α) := by
  refine ⟨crispProx_self, fun x y ↦ ?_, fun _ _ ↦ crispProx_eq_one_iff.mp⟩
  by_cases h : x = y
  · subst h; rfl
  · rw [crispProx_of_ne h, crispProx_of_ne (Ne.symm h)]

/-- The threshold `lam`-cut relation of a binary unit-interval map `R`, holding when
`lam ≤ R x y`. -/
def proxCut (R : α → α → unitInterval) (lam : unitInterval) (x y : α) : Prop :=
  lam ≤ R x y

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.proxCut`. -/
theorem proxCut_def (R : α → α → unitInterval) (lam : unitInterval) (x y : α) :
    proxCut R lam x y = (lam ≤ R x y) := rfl

/-- Characterization of `Papers.arxiv_2108_11699.RhoLog.proxCut` as `lam ≤ R x y`. -/
@[simp, grind =]
theorem proxCut_iff {R : α → α → unitInterval} {lam : unitInterval} {x y : α} :
    proxCut R lam x y ↔ lam ≤ R x y := Iff.rfl

/-- Bridge identifying `proxCut R lam x y` with membership of `(x, y)` in the weak `lam`-cut
`FuzzySet.LFuzzySet.weakCut` of the uncurried `[0, 1]`-fuzzy relation `Function.uncurry R`. -/
theorem mem_weakCut_uncurry_iff {R : α → α → unitInterval} {lam : unitInterval} {x y : α} :
    (x, y) ∈ (FuzzySet.LFuzzySet.mk (Function.uncurry R)).weakCut lam ↔ proxCut R lam x y :=
  Iff.rfl

/-- Every threshold cut `proxCut R lam` of a fuzzy proximity relation `R` is reflexive. -/
theorem IsProximityRel.proxCut_refl {R : α → α → unitInterval} (hR : IsProximityRel R)
    (lam : unitInterval) (x : α) : proxCut R lam x x := by
  rw [proxCut_iff, hR.refl]; exact unitInterval.le_one'

/-- Every threshold cut `proxCut R lam` of a fuzzy proximity relation `R` is symmetric. -/
theorem IsProximityRel.proxCut_symm {R : α → α → unitInterval} (hR : IsProximityRel R)
    {lam : unitInterval} {x y : α} (h : proxCut R lam x y) : proxCut R lam y x := by
  rwa [proxCut_iff, hR.symm y x]

/-- Antitonicity of `proxCut` in the threshold parameter `lam`. -/
theorem proxCut_anti {R : α → α → unitInterval} {lam₁ lam₂ : unitInterval} (hlam : lam₁ ≤ lam₂)
    {x y : α} (h : proxCut R lam₂ x y) : proxCut R lam₁ x y :=
  hlam.trans h

/-- At threshold `0`, `proxCut R 0 x y` holds universally. -/
theorem proxCut_zero (R : α → α → unitInterval) (x y : α) : proxCut R 0 x y :=
  unitInterval.nonneg'

/-- Crisp degree-`1` reduction (`id` as an abbreviation for `prox(1)`): for any fuzzy proximity
relation `R`, `proxCut R 1 x y` holds if and only if `x = y`. -/
theorem IsProximityRel.proxCut_one_iff {R : α → α → unitInterval} (hR : IsProximityRel R)
    {x y : α} : proxCut R 1 x y ↔ x = y := by
  rw [proxCut_iff, ← hR.eq_one_iff]
  exact ⟨fun h ↦ le_antisymm unitInterval.le_one' h, fun h ↦ h ▸ le_rfl⟩

/-- Minimum (Gödel) lifting of `R : α → α → unitInterval` to finite sequences, taking value `1` on
two empty lists, coordinatewise infimum on equal-length lists, and `0` on lists of unequal
length. -/
def listProx (R : α → α → unitInterval) : List α → List α → unitInterval
  | [], [] => 1
  | x :: xs, y :: ys => R x y ⊓ listProx R xs ys
  | [], _ :: _ => 0
  | _ :: _, [] => 0

@[simp, grind =] theorem listProx_nil_nil (R : α → α → unitInterval) : listProx R [] [] = 1 := rfl
@[simp, grind =] theorem listProx_nil_cons (R : α → α → unitInterval) (y : α) (ys : List α) :
    listProx R [] (y :: ys) = 0 := rfl
@[simp, grind =] theorem listProx_cons_nil (R : α → α → unitInterval) (x : α) (xs : List α) :
    listProx R (x :: xs) [] = 0 := rfl
@[simp, grind =] theorem listProx_cons_cons (R : α → α → unitInterval) (x y : α) (xs ys : List α) :
    listProx R (x :: xs) (y :: ys) = R x y ⊓ listProx R xs ys := rfl

/-- Sequences of unequal length have `listProx` degree `0`. -/
theorem listProx_eq_zero_of_length_ne (R : α → α → unitInterval) {xs ys : List α}
    (hlen : xs.length ≠ ys.length) : listProx R xs ys = 0 := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact False.elim (hlen rfl) | cons _ _ => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.length_cons, ne_eq, Nat.add_right_cancel_iff] at hlen
      rw [listProx_cons_cons, ih hlen]
      exact le_antisymm inf_le_right unitInterval.nonneg'

/-- `listProx` distributes as a meet over concatenation when the left prefixes have equal
length. -/
theorem listProx_append (R : α → α → unitInterval) {xs₁ ys₁ : List α}
    (hlen : xs₁.length = ys₁.length) (xs₂ ys₂ : List α) :
    listProx R (xs₁ ++ xs₂) (ys₁ ++ ys₂) = listProx R xs₁ ys₁ ⊓ listProx R xs₂ ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
    cases ys₁ with
    | nil =>
      simp only [List.nil_append, listProx_nil_nil]
      exact (inf_of_le_right unitInterval.le_one').symm
    | cons _ _ => simp at hlen
  | cons x xs₁ ih =>
    cases ys₁ with
    | nil => simp at hlen
    | cons y ys₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, listProx_cons_cons, ih hlen, inf_assoc]

/-- Coordinatewise decomposition of `proxCut (listProx R) lam` on nonempty lists. -/
@[grind =]
theorem proxCut_listProx_cons_cons_iff {R : α → α → unitInterval} {lam : unitInterval} {x y : α}
    {xs ys : List α} :
    proxCut (listProx R) lam (x :: xs) (y :: ys) ↔
      proxCut R lam x y ∧ proxCut (listProx R) lam xs ys := by
  simp only [proxCut_iff, listProx_cons_cons, le_inf_iff]

/-- Lifting a fuzzy proximity relation `R` via `listProx` yields a fuzzy proximity relation on
`List α`. -/
theorem IsProximityRel.listProx {R : α → α → unitInterval} (hR : IsProximityRel R) :
    IsProximityRel (RhoLog.listProx R) := by
  rw [isProximityRel_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [listProx_cons_cons, hR.refl, ih, inf_idem]
  · intro xs ys
    induction xs generalizing ys with
    | nil => cases ys <;> rfl
    | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp only [listProx_cons_cons, hR.symm x y, ih ys]
  · intro xs ys h
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => exact False.elim (zero_ne_one h)
    | cons x xs ih =>
      cases ys with
      | nil => exact False.elim (zero_ne_one h)
      | cons y ys =>
        rw [listProx_cons_cons] at h
        have hx : R x y = 1 := le_antisymm unitInterval.le_one' (h.symm.le.trans inf_le_left)
        have hxs : RhoLog.listProx R xs ys = 1 :=
          le_antisymm unitInterval.le_one' (h.symm.le.trans inf_le_right)
        rw [hR.eq_of_eq_one hx, ih ys hxs]

/-- Minimum (Gödel) transitivity of `R : α → α → unitInterval`:
`R x y ⊓ R y z ≤ R x z` for all `x, y, z`. -/
def IsMinTransitive (R : α → α → unitInterval) : Prop :=
  ∀ x y z, R x y ⊓ R y z ≤ R x z

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.IsMinTransitive`. -/
theorem isMinTransitive_def (R : α → α → unitInterval) :
    IsMinTransitive R = ∀ x y z, R x y ⊓ R y z ≤ R x z := rfl

/-- Characterization of `Papers.arxiv_2108_11699.RhoLog.IsMinTransitive`. -/
@[simp, grind =]
theorem isMinTransitive_iff {R : α → α → unitInterval} :
    IsMinTransitive R ↔ ∀ x y z, R x y ⊓ R y z ≤ R x z := Iff.rfl

end ProximityRelations

section MergeProximals

variable {α : Type*}

/-- One-step approximate duplicate merging (`merge_proximals`) at threshold `lam`: removes an
earlier occurrence `x` in `pre ++ [x] ++ mid ++ [y] ++ suf` when a later element `y` satisfies
`proxCut R lam x y`, yielding `pre ++ mid ++ [y] ++ suf`. -/
def MergeProxStep (R : α → α → unitInterval) (lam : unitInterval) (s₁ s₂ : List α) : Prop :=
  ∃ pre x mid y suf,
    s₁ = pre ++ [x] ++ mid ++ [y] ++ suf ∧
    s₂ = pre ++ mid ++ [y] ++ suf ∧
    proxCut R lam x y

/-- Definitional expansion of `Papers.arxiv_2108_11699.RhoLog.MergeProxStep`. -/
theorem mergeProxStep_def (R : α → α → unitInterval) (lam : unitInterval) (s₁ s₂ : List α) :
    MergeProxStep R lam s₁ s₂ =
      ∃ pre x mid y suf,
        s₁ = pre ++ [x] ++ mid ++ [y] ++ suf ∧
        s₂ = pre ++ mid ++ [y] ++ suf ∧
        proxCut R lam x y := rfl

/-- Existential characterization of `Papers.arxiv_2108_11699.RhoLog.MergeProxStep`. -/
@[simp, grind =]
theorem mergeProxStep_iff {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α} :
    MergeProxStep R lam s₁ s₂ ↔
      ∃ pre x mid y suf,
        s₁ = pre ++ [x] ++ mid ++ [y] ++ suf ∧
        s₂ = pre ++ mid ++ [y] ++ suf ∧
        proxCut R lam x y := Iff.rfl

/-- Prepending a common prefix preserves `MergeProxStep`. -/
theorem MergeProxStep.append_left {R : α → α → unitInterval} {lam : unitInterval}
    {s₁ s₂ : List α} (pfx : List α) (h : MergeProxStep R lam s₁ s₂) :
    MergeProxStep R lam (pfx ++ s₁) (pfx ++ s₂) := by
  rcases h with ⟨pre, x, mid, y, suf, rfl, rfl, hcut⟩
  exact ⟨pfx ++ pre, x, mid, y, suf, by simp [List.append_assoc], by simp [List.append_assoc], hcut⟩

/-- Prepending a single head element preserves `MergeProxStep`. -/
theorem MergeProxStep.cons {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α}
    (a : α) (h : MergeProxStep R lam s₁ s₂) : MergeProxStep R lam (a :: s₁) (a :: s₂) :=
  h.append_left [a]

/-- Every `MergeProxStep` decreases list length by `1`. -/
theorem MergeProxStep.length_eq {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α}
    (h : MergeProxStep R lam s₁ s₂) : s₂.length + 1 = s₁.length := by
  rcases h with ⟨pre, x, mid, y, suf, rfl, rfl, _⟩
  simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- Every `MergeProxStep` strictly decreases list length. -/
theorem MergeProxStep.length_lt {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α}
    (h : MergeProxStep R lam s₁ s₂) : s₂.length < s₁.length := by
  have hlen := h.length_eq; omega

/-- Every `MergeProxStep` produces a sublist of the input sequence. -/
theorem MergeProxStep.sublist {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α}
    (h : MergeProxStep R lam s₁ s₂) : s₂ <+ s₁ := by
  rcases h with ⟨pre, x, mid, y, suf, rfl, rfl, _⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact (List.sublist_cons_self x (mid ++ y :: suf)).append_left pre

/-- `MergeProxStep` preserves the last element (`List.getLast?`) of the sequence. -/
theorem MergeProxStep.getLast?_eq {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α}
    (h : MergeProxStep R lam s₁ s₂) : s₂.getLast? = s₁.getLast? := by
  rcases h with ⟨pre, x, mid, y, suf, rfl, rfl, _⟩
  have h₁ : pre ++ [x] ++ mid ++ [y] ++ suf = (pre ++ [x] ++ mid) ++ (y :: suf) := by
    simp [List.append_assoc]
  have h₂ : pre ++ mid ++ [y] ++ suf = (pre ++ mid) ++ (y :: suf) := by
    simp [List.append_assoc]
  rw [h₁, h₂, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y suf),
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y suf)]

/-- Membership in the reduct of a `MergeProxStep` implies membership in the source sequence. -/
theorem MergeProxStep.mem {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α}
    (h : MergeProxStep R lam s₁ s₂) {z : α} (hz : z ∈ s₂) : z ∈ s₁ :=
  h.sublist.mem hz

/-- `MergeProxStep R lam` is strongly normalizing (`Relation.IsTerminating`) for every `R` and
`lam`. -/
theorem isTerminating_mergeProxStep (R : α → α → unitInterval) (lam : unitInterval) :
    Relation.IsTerminating (MergeProxStep R lam) := by
  rw [Relation.isTerminating_iff]
  exact Subrelation.wf (fun h ↦ h.length_lt) (measure List.length).wf

/-- Pairwise normal-form characterization for `MergeProxStep`: a sequence `s` is irreducible under
`MergeProxStep R lam` if and only if no earlier element is `lam`-proximal to a later element. -/
theorem isNormalForm_mergeProxStep_iff {R : α → α → unitInterval} {lam : unitInterval}
    {s : List α} :
    Relation.IsNormalForm (MergeProxStep R lam) s ↔
      s.Pairwise (fun x y ↦ ¬ proxCut R lam x y) := by
  constructor
  · intro hnf
    induction s with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      refine List.Pairwise.cons (fun y hy hcut ↦ ?_) (ih fun s' hs' ↦ hnf (x :: s') (hs'.cons x))
      rcases List.append_of_mem hy with ⟨mid, suf, rfl⟩
      exact hnf (mid ++ y :: suf) ⟨[], x, mid, y, suf, by simp, by simp, hcut⟩
  · intro hpw s₂ hs
    rcases hs with ⟨pre, x, mid, y, suf, rfl, _, hcut⟩
    have htail : (x :: (mid ++ y :: suf)).Pairwise (fun a b ↦ ¬ proxCut R lam a b) := by
      have happ : (pre ++ x :: (mid ++ y :: suf)).Pairwise (fun a b ↦ ¬ proxCut R lam a b) := by
        simpa [List.append_assoc] using hpw
      exact (List.pairwise_append.mp happ).2.1
    exact (List.pairwise_cons.mp htail).1 y (by simp) hcut

/-- Symmetric pairwise normal-form characterization for `MergeProxStep` under `IsProximityRel R`:
because `proxCut R lam` is symmetric, irreducibility is equivalent to `s.Pairwise` with the
reversed argument order `¬ proxCut R lam y x` (as well as `¬ proxCut R lam x y`). -/
theorem IsProximityRel.isNormalForm_mergeProxStep_symm_iff {R : α → α → unitInterval}
    (hR : IsProximityRel R) {lam : unitInterval} {s : List α} :
    Relation.IsNormalForm (MergeProxStep R lam) s ↔
      s.Pairwise (fun x y ↦ ¬ proxCut R lam y x) := by
  rw [RhoLog.isNormalForm_mergeProxStep_iff]
  exact ⟨fun h ↦ h.imp fun hnot hyx ↦ hnot (hR.proxCut_symm hyx),
    fun h ↦ h.imp fun hnot hxy ↦ hnot (hR.proxCut_symm hxy)⟩

/-- Pairwise normal-form and duplicate-freeness characterization for `MergeProxStep` under
`IsProximityRel R`. -/
theorem IsProximityRel.isNormalForm_mergeProxStep_iff {R : α → α → unitInterval}
    (hR : IsProximityRel R) {lam : unitInterval} {s : List α} :
    Relation.IsNormalForm (MergeProxStep R lam) s ↔
      s.Pairwise (fun x y ↦ ¬ proxCut R lam x y) ∧ s.Nodup := by
  rw [RhoLog.isNormalForm_mergeProxStep_iff]
  refine ⟨fun h ↦ ⟨h, h.imp fun {x y} hnot hxy ↦ ?_⟩, fun h ↦ h.1⟩
  subst hxy; exact hnot (hR.proxCut_refl lam x)

/-- Every normal form of `MergeProxStep R lam` for a fuzzy proximity relation `R` is duplicate-free
(`List.Nodup`). -/
theorem IsProximityRel.nodup_of_isNormalForm_mergeProxStep {R : α → α → unitInterval}
    (hR : IsProximityRel R) {lam : unitInterval} {s : List α}
    (hnf : Relation.IsNormalForm (MergeProxStep R lam) s) : s.Nodup :=
  (hR.isNormalForm_mergeProxStep_iff.mp hnf).2

/-- At crisp threshold `1`, normal forms of `MergeProxStep R 1` for a proximity relation `R` are
precisely duplicate-free lists (`List.Nodup`). -/
theorem IsProximityRel.isNormalForm_mergeProxStep_one_iff {R : α → α → unitInterval}
    (hR : IsProximityRel R) {s : List α} :
    Relation.IsNormalForm (MergeProxStep R 1) s ↔ s.Nodup := by
  simp only [RhoLog.isNormalForm_mergeProxStep_iff, hR.proxCut_one_iff, List.Nodup]

/-- Right-retaining list deduplication: drops every element that reappears later in the list and
retains the rightmost occurrence of each element. -/
noncomputable def dedupRight : List α → List α
  | [] => []
  | x :: xs =>
    @ite _ (x ∈ xs) (Classical.propDecidable (x ∈ xs)) (dedupRight xs) (x :: dedupRight xs)

@[simp, grind =]
theorem dedupRight_nil : dedupRight ([] : List α) = [] := rfl

/-- When `x ∈ xs`, `dedupRight (x :: xs)` drops the leading `x`. -/
theorem dedupRight_cons_of_mem {x : α} {xs : List α} (hx : x ∈ xs) :
    dedupRight (x :: xs) = dedupRight xs := ite_eq_left hx

/-- When `x ∉ xs`, `dedupRight (x :: xs)` retains the leading `x`. -/
theorem dedupRight_cons_of_not_mem {x : α} {xs : List α} (hx : x ∉ xs) :
    dedupRight (x :: xs) = x :: dedupRight xs := ite_eq_right hx

/-- `dedupRight s` preserves exact element membership. -/
@[simp, grind =]
theorem mem_dedupRight {x : α} {s : List α} : x ∈ dedupRight s ↔ x ∈ s := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · rw [dedupRight_cons_of_mem ha, ih, List.mem_cons]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hxa ↦ hxa ▸ ha) id⟩
    · rw [dedupRight_cons_of_not_mem ha, List.mem_cons, List.mem_cons, ih]

/-- `dedupRight s` is always duplicate-free (`List.Nodup`). -/
theorem nodup_dedupRight (s : List α) : (dedupRight s).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · rw [dedupRight_cons_of_mem ha]; exact ih
    · rw [dedupRight_cons_of_not_mem ha, List.nodup_cons, mem_dedupRight]; exact ⟨ha, ih⟩

/-- Duplicate-free lists are fixed points of `dedupRight`. -/
theorem dedupRight_eq_self_of_nodup {s : List α} (hs : s.Nodup) : dedupRight s = s := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    rcases List.nodup_cons.mp hs with ⟨ha, hxs⟩
    rw [dedupRight_cons_of_not_mem ha, ih hxs]

private lemma dedupRight_append_congr (pre : List α) {u v : List α}
    (hdedup : dedupRight u = dedupRight v) (hmem : ∀ z, z ∈ u ↔ z ∈ v) :
    dedupRight (pre ++ u) = dedupRight (pre ++ v) := by
  induction pre with
  | nil => exact hdedup
  | cons a pre ih =>
    simp only [List.cons_append]
    have ha_iff : a ∈ pre ++ u ↔ a ∈ pre ++ v := by simp only [List.mem_append, hmem]
    by_cases ha : a ∈ pre ++ u
    · rw [dedupRight_cons_of_mem ha, dedupRight_cons_of_mem (ha_iff.mp ha), ih]
    · rw [dedupRight_cons_of_not_mem ha, dedupRight_cons_of_not_mem (mt ha_iff.mpr ha), ih]

/-- `dedupRight` is invariant under every single crisp merging step `MergeProxStep R 1`. -/
theorem IsProximityRel.dedupRight_eq_of_mergeProxStep_one {R : α → α → unitInterval}
    (hR : IsProximityRel R) {s₁ s₂ : List α} (h : MergeProxStep R 1 s₁ s₂) :
    dedupRight s₁ = dedupRight s₂ := by
  rcases h with ⟨pre, x, mid, y, suf, rfl, rfl, hcut⟩
  have hxy : x = y := hR.proxCut_one_iff.mp hcut
  rw [hxy]
  have h₁ : pre ++ [y] ++ mid ++ [y] ++ suf = pre ++ (y :: (mid ++ y :: suf)) := by
    simp [List.append_assoc]
  have h₂ : pre ++ mid ++ [y] ++ suf = pre ++ (mid ++ y :: suf) := by
    simp [List.append_assoc]
  rw [h₁, h₂]
  refine dedupRight_append_congr pre (dedupRight_cons_of_mem (by simp)) fun z ↦ ?_
  simp only [List.mem_cons, List.mem_append]
  exact ⟨fun hz ↦ hz.elim (fun hzy ↦ Or.inr (Or.inl hzy)) id, Or.inr⟩

/-- `dedupRight` is invariant under multi-step crisp merging `ReflTransGen (MergeProxStep R 1)`. -/
theorem IsProximityRel.dedupRight_eq_of_reflTransGen_one {R : α → α → unitInterval}
    (hR : IsProximityRel R) {s₁ s₂ : List α}
    (h : Relation.ReflTransGen (MergeProxStep R 1) s₁ s₂) :
    dedupRight s₁ = dedupRight s₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hR.dedupRight_eq_of_mergeProxStep_one hstep)

private lemma reflTransGen_cons_mergeProxStep {R : α → α → unitInterval} {lam : unitInterval}
    (a : α) {s₁ s₂ : List α} (h : Relation.ReflTransGen (MergeProxStep R lam) s₁ s₂) :
    Relation.ReflTransGen (MergeProxStep R lam) (a :: s₁) (a :: s₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.cons a)

/-- Every list `s` reduces to `dedupRight s` as a normal form of `MergeProxStep R 1` when `R` is a
fuzzy proximity relation. -/
theorem IsProximityRel.hasNormalForm_mergeProxStep_one_dedupRight {R : α → α → unitInterval}
    (hR : IsProximityRel R) (s : List α) :
    Relation.HasNormalForm (MergeProxStep R 1) s (dedupRight s) := by
  refine ⟨?_, hR.isNormalForm_mergeProxStep_one_iff.mpr (nodup_dedupRight s)⟩
  induction s with
  | nil => exact .refl
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · rw [dedupRight_cons_of_mem hx]
      rcases List.append_of_mem hx with ⟨mid, suf, rfl⟩
      exact .head ⟨[], x, mid, x, suf, by simp, by simp, hR.proxCut_refl 1 x⟩ ih
    · rw [dedupRight_cons_of_not_mem hx]
      exact reflTransGen_cons_mergeProxStep x ih

/-- `dedupRight s` is the unique normal form of `s` under `MergeProxStep R 1` when `R` is a fuzzy
proximity relation. -/
theorem IsProximityRel.eq_dedupRight_of_hasNormalForm_mergeProxStep_one {R : α → α → unitInterval}
    (hR : IsProximityRel R) {s s' : List α}
    (h : Relation.HasNormalForm (MergeProxStep R 1) s s') : s' = dedupRight s := by
  rw [hR.dedupRight_eq_of_reflTransGen_one h.1,
    dedupRight_eq_self_of_nodup (hR.isNormalForm_mergeProxStep_one_iff.mp h.2)]

/-- At crisp threshold `1`, `MergeProxStep R 1` is globally confluent (`Relation.IsConfluent`) for
every fuzzy proximity relation `R`. -/
theorem IsProximityRel.isConfluent_mergeProxStep_one {R : α → α → unitInterval}
    (hR : IsProximityRel R) : Relation.IsConfluent (MergeProxStep R 1) := by
  intro a b c hab hac
  have heq : dedupRight b = dedupRight c :=
    (hR.dedupRight_eq_of_reflTransGen_one hab).symm.trans
      (hR.dedupRight_eq_of_reflTransGen_one hac)
  exact ⟨dedupRight b, (hR.hasNormalForm_mergeProxStep_one_dedupRight b).1,
    heq ▸ (hR.hasNormalForm_mergeProxStep_one_dedupRight c).1⟩

/-- Graded multi-step approximate duplicate merging derivation from `s₁` to `s₃` accumulating step
proximity degrees via minimum (`⊓`) starting from `1`. -/
inductive MergeProxPath (R : α → α → unitInterval) (lam : unitInterval) :
    List α → List α → unitInterval → Prop where
  /-- Zero-step derivation retaining `s` with identity degree `1`. -/
  | refl (s : List α) : MergeProxPath R lam s s 1
  /-- Prepend one `MergeProxStep` removing `x` in favor of `y` and accumulating `R x y ⊓ d`. -/
  | step {s₁ s₂ s₃ : List α} {pre : List α} {x : α} {mid : List α} {y : α} {suf : List α}
      {d : unitInterval} :
      s₁ = pre ++ [x] ++ mid ++ [y] ++ suf →
      s₂ = pre ++ mid ++ [y] ++ suf →
      proxCut R lam x y →
      MergeProxPath R lam s₂ s₃ d →
      MergeProxPath R lam s₁ s₃ (R x y ⊓ d)

/-- Forgetful projection from `MergeProxPath R lam s₁ s₂ d` to ungraded multi-step reduction
`Relation.ReflTransGen (MergeProxStep R lam) s₁ s₂`. -/
theorem MergeProxPath.reflTransGen {R : α → α → unitInterval} {lam : unitInterval}
    {s₁ s₂ : List α} {d : unitInterval} (h : MergeProxPath R lam s₁ s₂ d) :
    Relation.ReflTransGen (MergeProxStep R lam) s₁ s₂ := by
  induction h with
  | refl => exact .refl
  | step hs₁ hs₂ hcut _ ih => exact .head ⟨_, _, _, _, _, hs₁, hs₂, hcut⟩ ih

/-- `Relation.ReflTransGen (MergeProxStep R lam) s₁ s₂` holds if and only if there exists a graded
derivation `MergeProxPath R lam s₁ s₂ d` for some `d : unitInterval`. -/
theorem reflTransGen_iff_exists_mergeProxPath {R : α → α → unitInterval} {lam : unitInterval}
    {s₁ s₂ : List α} :
    Relation.ReflTransGen (MergeProxStep R lam) s₁ s₂ ↔
      ∃ d : unitInterval, MergeProxPath R lam s₁ s₂ d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hp⟩ ↦ hp.reflTransGen⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, .refl s₂⟩
  | head hstep _ ih =>
    rcases hstep with ⟨pre, x, mid, y, suf, hs₁, hs₂, hcut⟩
    rcases ih with ⟨d, hp⟩
    exact ⟨R x y ⊓ d, .step hs₁ hs₂ hcut hp⟩

/-- Every graded derivation `MergeProxPath R lam s₁ s₂ d` achieves approximation degree at least
`lam` (`lam ≤ d`). -/
theorem MergeProxPath.le_degree {R : α → α → unitInterval} {lam : unitInterval} {s₁ s₂ : List α}
    {d : unitInterval} (h : MergeProxPath R lam s₁ s₂ d) : lam ≤ d := by
  induction h with
  | refl => exact unitInterval.le_one'
  | step _ _ hcut _ ih => exact le_inf hcut ih

end MergeProximals

section DeterministicStrategies

variable {α : Type*}

/-- Leftmost proximal target degree in `rest`: returns `some (R x y)` for the first element `y` of
`rest` satisfying `proxCut R lam x y`, or `none` if none exists. -/
noncomputable def firstProxDegree (R : α → α → unitInterval) (lam : unitInterval) (x : α) :
    List α → Option unitInterval
  | [] => none
  | y :: ys =>
    @ite _ (proxCut R lam x y) (Classical.propDecidable (proxCut R lam x y))
      (some (R x y))
      (firstProxDegree R lam x ys)

@[simp]
theorem firstProxDegree_nil (R : α → α → unitInterval) (lam : unitInterval) (x : α) :
    firstProxDegree R lam x [] = none := rfl

theorem firstProxDegree_cons_of_pos {R : α → α → unitInterval} {lam : unitInterval} {x y : α}
    (ys : List α) (h : proxCut R lam x y) :
    firstProxDegree R lam x (y :: ys) = some (R x y) := ite_eq_left h

theorem firstProxDegree_cons_of_neg {R : α → α → unitInterval} {lam : unitInterval} {x y : α}
    (ys : List α) (h : ¬ proxCut R lam x y) :
    firstProxDegree R lam x (y :: ys) = firstProxDegree R lam x ys := ite_eq_right h

theorem firstProxDegree_eq_none_iff {R : α → α → unitInterval} {lam : unitInterval} {x : α}
    {rest : List α} :
    firstProxDegree R lam x rest = none ↔ ∀ z ∈ rest, ¬ proxCut R lam x z := by
  induction rest with
  | nil => simp
  | cons y ys ih =>
    by_cases h : proxCut R lam x y
    · rw [firstProxDegree_cons_of_pos ys h]
      exact iff_of_false (by simp) (fun hall ↦ hall y List.mem_cons_self h)
    · rw [firstProxDegree_cons_of_neg ys h, ih, List.forall_mem_cons]
      exact ⟨fun hyz ↦ ⟨h, hyz⟩, fun hyz ↦ hyz.2⟩

theorem firstProxDegree_eq_some_iff {R : α → α → unitInterval} {lam : unitInterval} {x : α}
    {rest : List α} {d : unitInterval} :
    firstProxDegree R lam x rest = some d ↔
      ∃ mid y suf,
        rest = mid ++ y :: suf ∧
        proxCut R lam x y ∧
        (∀ z ∈ mid, ¬ proxCut R lam x z) ∧
        d = R x y := by
  induction rest with
  | nil => simp
  | cons a ys ih =>
    by_cases ha : proxCut R lam x a
    · rw [firstProxDegree_cons_of_pos ys ha, Option.some.injEq]
      refine ⟨fun hd ↦ ⟨[], a, ys, rfl, ha, by simp, hd.symm⟩, ?_⟩
      rintro ⟨mid, y, suf, heq, _, hmid, rfl⟩
      cases mid with
      | nil => simp only [List.nil_append, List.cons.injEq] at heq; rw [heq.1]
      | cons m ms =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact False.elim (hmid a (heq.1 ▸ List.mem_cons_self) ha)
    · rw [firstProxDegree_cons_of_neg ys ha, ih]
      refine ⟨?_, ?_⟩
      · rintro ⟨mid, y, suf, rfl, hy, hmid, rfl⟩
        refine ⟨a :: mid, y, suf, rfl, hy, fun z hz ↦ ?_, rfl⟩
        rcases List.mem_cons.mp hz with rfl | hzm
        · exact ha
        · exact hmid z hzm
      · rintro ⟨mid, y, suf, heq, hy, hmid, rfl⟩
        cases mid with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          exact False.elim (ha (heq.1 ▸ hy))
        | cons m ms =>
          rcases List.cons.inj heq with ⟨rfl, rfl⟩
          exact ⟨ms, y, suf, rfl, hy, fun z hz ↦ hmid z (List.mem_cons_of_mem a hz), rfl⟩

/-- Rightmost proximal target degree in `rest`: returns `some (R x y)` for the last element `y` of
`rest` satisfying `proxCut R lam x y`, or `none` if none exists. -/
noncomputable def lastProxDegree (R : α → α → unitInterval) (lam : unitInterval) (x : α) :
    List α → Option unitInterval
  | [] => none
  | y :: ys =>
    match lastProxDegree R lam x ys with
    | some d => some d
    | none =>
      @ite _ (proxCut R lam x y) (Classical.propDecidable (proxCut R lam x y))
        (some (R x y)) none

@[simp]
theorem lastProxDegree_nil (R : α → α → unitInterval) (lam : unitInterval) (x : α) :
    lastProxDegree R lam x [] = none := rfl

theorem lastProxDegree_cons_of_some {R : α → α → unitInterval} {lam : unitInterval} {x y : α}
    {ys : List α} {d : unitInterval} (h : lastProxDegree R lam x ys = some d) :
    lastProxDegree R lam x (y :: ys) = some d := by simp [lastProxDegree, h]

theorem lastProxDegree_cons_of_none_pos {R : α → α → unitInterval} {lam : unitInterval} {x y : α}
    {ys : List α} (hnone : lastProxDegree R lam x ys = none) (hy : proxCut R lam x y) :
    lastProxDegree R lam x (y :: ys) = some (R x y) := by
  rw [lastProxDegree, hnone]; exact ite_eq_left hy

theorem lastProxDegree_cons_of_none_neg {R : α → α → unitInterval} {lam : unitInterval} {x y : α}
    {ys : List α} (hnone : lastProxDegree R lam x ys = none) (hy : ¬ proxCut R lam x y) :
    lastProxDegree R lam x (y :: ys) = none := by
  rw [lastProxDegree, hnone]; exact ite_eq_right hy

theorem lastProxDegree_eq_none_iff {R : α → α → unitInterval} {lam : unitInterval} {x : α}
    {rest : List α} :
    lastProxDegree R lam x rest = none ↔ ∀ z ∈ rest, ¬ proxCut R lam x z := by
  induction rest with
  | nil => simp
  | cons y ys ih =>
    cases hys : lastProxDegree R lam x ys with
    | some d =>
      rw [lastProxDegree_cons_of_some hys]
      have hex : ¬ ∀ z ∈ ys, ¬ proxCut R lam x z := by rw [← ih, hys]; simp
      push Not at hex; rcases hex with ⟨z, hz, hcut⟩
      exact iff_of_false (by simp) (fun hall ↦ hall z (List.mem_cons_of_mem y hz) hcut)
    | none =>
      have hnone := ih.mp hys
      by_cases hy : proxCut R lam x y
      · rw [lastProxDegree_cons_of_none_pos hys hy]
        exact iff_of_false (by simp) (fun hall ↦ hall y List.mem_cons_self hy)
      · rw [lastProxDegree_cons_of_none_neg hys hy, List.forall_mem_cons]
        exact ⟨fun _ ↦ ⟨hy, hnone⟩, fun _ ↦ rfl⟩

theorem lastProxDegree_eq_some_iff {R : α → α → unitInterval} {lam : unitInterval} {x : α}
    {rest : List α} {d : unitInterval} :
    lastProxDegree R lam x rest = some d ↔
      ∃ mid y suf, rest = mid ++ y :: suf ∧ proxCut R lam x y ∧
        (∀ z ∈ suf, ¬ proxCut R lam x z) ∧ d = R x y := by
  induction rest generalizing d with
  | nil => simp
  | cons a ys ih =>
    cases hys : lastProxDegree R lam x ys with
    | some d₀ =>
      rw [lastProxDegree_cons_of_some hys, Option.some.injEq]
      rcases ih.mp hys with ⟨mid, y, suf, rfl, hy, hsuf, rfl⟩
      refine ⟨fun hd ↦ ⟨a :: mid, y, suf, rfl, hy, hsuf, hd.symm⟩, ?_⟩
      rintro ⟨mid', y', suf', heq, hy', hsuf', rfl⟩
      cases mid' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        exact False.elim (hsuf' y (heq.2 ▸ by simp) hy)
      | cons m ms =>
        have hsome := ih.mpr ⟨ms, y', suf', (List.cons.inj heq).2, hy', hsuf', rfl⟩
        exact Option.some.inj (hys.symm.trans hsome)
    | none =>
      have hnone := lastProxDegree_eq_none_iff.mp hys
      by_cases ha : proxCut R lam x a
      · rw [lastProxDegree_cons_of_none_pos hys ha, Option.some.injEq]
        refine ⟨fun hd ↦ ⟨[], a, ys, rfl, ha, hnone, hd.symm⟩, ?_⟩
        rintro ⟨mid, y, suf, heq, hy, _, rfl⟩
        cases mid with
        | nil => rw [(List.cons.inj heq).1]
        | cons m ms => exact False.elim (hnone y ((List.cons.inj heq).2 ▸ by simp) hy)
      · rw [lastProxDegree_cons_of_none_neg hys ha]
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro mid y suf heq hy _ _
        cases mid with
        | nil => exact ha ((List.cons.inj heq).1 ▸ hy)
        | cons m ms => exact hnone y ((List.cons.inj heq).2 ▸ by simp) hy

/-- One-step deterministic merging driven by a target-degree selector `sel x rest`. -/
noncomputable def mergeStepBySelector (sel : α → List α → Option unitInterval) :
    List α → Option (List α × unitInterval)
  | [] => none
  | x :: rest =>
    match sel x rest with
    | some d => some (rest, d)
    | none => (mergeStepBySelector sel rest).map (fun p ↦ (x :: p.1, p.2))

private lemma mergeStepBySelector_eq_none_iff {R : α → α → unitInterval} {lam : unitInterval}
    {sel : α → List α → Option unitInterval}
    (hnone : ∀ x rest, sel x rest = none ↔ ∀ z ∈ rest, ¬ proxCut R lam x z) {s : List α} :
    mergeStepBySelector sel s = none ↔ Relation.IsNormalForm (MergeProxStep R lam) s := by
  rw [isNormalForm_mergeProxStep_iff]
  induction s with
  | nil => simp [mergeStepBySelector]
  | cons x rest ih =>
    cases hs : sel x rest with
    | some d =>
      have hex : ¬ ∀ z ∈ rest, ¬ proxCut R lam x z := by rw [← hnone, hs]; simp
      push Not at hex; rcases hex with ⟨y, hyr, hy⟩
      simp only [mergeStepBySelector, hs]
      exact iff_of_false (by simp) (fun hpw ↦ (List.pairwise_cons.mp hpw).1 y hyr hy)
    | none =>
      simp only [mergeStepBySelector, hs, Option.map_eq_none_iff, ih, List.pairwise_cons]
      exact ⟨fun hp ↦ ⟨(hnone x rest).mp hs, hp⟩, fun hp ↦ hp.2⟩

private lemma mergeStepBySelector_spec {R : α → α → unitInterval} {lam : unitInterval}
    {sel : α → List α → Option unitInterval} {P : α → List α → List α → Prop}
    (hsome : ∀ x rest d, sel x rest = some d →
      ∃ mid y suf, rest = mid ++ y :: suf ∧ proxCut R lam x y ∧ P x mid suf ∧ d = R x y)
    {s s' : List α} {d : unitInterval} (h : mergeStepBySelector sel s = some (s', d)) :
    ∃ pre x mid y suf, s = pre ++ [x] ++ mid ++ [y] ++ suf ∧
      s' = pre ++ mid ++ [y] ++ suf ∧ proxCut R lam x y ∧ P x mid suf ∧ d = R x y := by
  induction s generalizing s' with
  | nil => simp [mergeStepBySelector] at h
  | cons a rest ih =>
    cases hsel : sel a rest with
    | some d₀ =>
      simp only [mergeStepBySelector, hsel, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases hsome a rest d₀ hsel with ⟨mid, y, suf, rfl, hy, hp, rfl⟩
      exact ⟨[], a, mid, y, suf, by simp, by simp, hy, hp, rfl⟩
    | none =>
      simp only [mergeStepBySelector, hsel, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨s₁, d₁⟩, hs₁, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases ih hs₁ with ⟨pre, x, mid, y, suf, hrest, hs₁', hy, hp, rfl⟩
      exact ⟨a :: pre, x, mid, y, suf, by simp [hrest], by simp [hs₁'], hy, hp, rfl⟩

/-- Deterministic one-step leftmost approximate duplicate merging: finds the smallest index `i`
(`s = pre ++ x :: rest`) for which some `y ∈ rest` satisfies `proxCut R lam x y`, selects the
first (leftmost) such `y` (`rest = mid ++ y :: suf` with `∀ z ∈ mid, ¬ proxCut R lam x z`), and
returns `some (pre ++ mid ++ y :: suf, R x y)`, or `none` if `s` is in normal form. -/
noncomputable def mergeStepLeftmost (R : α → α → unitInterval) (lam : unitInterval) :
    List α → Option (List α × unitInterval) :=
  mergeStepBySelector (firstProxDegree R lam)

@[simp]
theorem mergeStepLeftmost_nil (R : α → α → unitInterval) (lam : unitInterval) :
    mergeStepLeftmost R lam [] = none := rfl

/-- `mergeStepLeftmost R lam s = none` holds if and only if `s` is in normal form with respect to
`MergeProxStep R lam`. -/
theorem mergeStepLeftmost_eq_none_iff {R : α → α → unitInterval} {lam : unitInterval}
    {s : List α} :
    mergeStepLeftmost R lam s = none ↔ Relation.IsNormalForm (MergeProxStep R lam) s :=
  mergeStepBySelector_eq_none_iff fun _ _ ↦ firstProxDegree_eq_none_iff

/-- Soundness and leftmost-pair specification of `mergeStepLeftmost`: any returned `(s', d)` comes
from the unique split with shortest prefix `pre` and shortest middle segment `mid`. -/
theorem mergeStepLeftmost_spec {R : α → α → unitInterval} {lam : unitInterval} {s s' : List α}
    {d : unitInterval} (h : mergeStepLeftmost R lam s = some (s', d)) :
    ∃ pre x mid y suf, s = pre ++ [x] ++ mid ++ [y] ++ suf ∧ s' = pre ++ mid ++ [y] ++ suf ∧
      proxCut R lam x y ∧ (∀ z ∈ mid, ¬ proxCut R lam x z) ∧ d = R x y :=
  mergeStepBySelector_spec (fun _ _ _ hs ↦ firstProxDegree_eq_some_iff.mp hs) h

/-- Every step returned by `mergeStepLeftmost` is a valid `MergeProxStep`. -/
theorem mergeProxStep_of_mergeStepLeftmost {R : α → α → unitInterval} {lam : unitInterval}
    {s s' : List α} {d : unitInterval} (h : mergeStepLeftmost R lam s = some (s', d)) :
    MergeProxStep R lam s s' :=
  let ⟨pre, x, mid, y, suf, hs, hs', hcut, _, _⟩ := mergeStepLeftmost_spec h
  ⟨pre, x, mid, y, suf, hs, hs', hcut⟩

/-- Deterministic one-step border approximate duplicate merging: finds the smallest index `i`
(`s = pre ++ x :: rest`) for which some `y ∈ rest` satisfies `proxCut R lam x y`, selects the
last (rightmost, i.e. shortest trailing `suf`) such `y` (`rest = mid ++ y :: suf` with
`∀ z ∈ suf, ¬ proxCut R lam x z`), and returns `some (pre ++ mid ++ y :: suf, R x y)`, or `none`
if `s` is in normal form. -/
noncomputable def mergeStepBorder (R : α → α → unitInterval) (lam : unitInterval) :
    List α → Option (List α × unitInterval) :=
  mergeStepBySelector (lastProxDegree R lam)

@[simp]
theorem mergeStepBorder_nil (R : α → α → unitInterval) (lam : unitInterval) :
    mergeStepBorder R lam [] = none := rfl

/-- `mergeStepBorder R lam s = none` holds if and only if `s` is in normal form with respect to
`MergeProxStep R lam`. -/
theorem mergeStepBorder_eq_none_iff {R : α → α → unitInterval} {lam : unitInterval}
    {s : List α} :
    mergeStepBorder R lam s = none ↔ Relation.IsNormalForm (MergeProxStep R lam) s :=
  mergeStepBySelector_eq_none_iff fun _ _ ↦ lastProxDegree_eq_none_iff

/-- Soundness and border-pair specification of `mergeStepBorder`: any returned `(s', d)` comes from
the unique split with shortest prefix `pre` and shortest trailing suffix `suf`. -/
theorem mergeStepBorder_spec {R : α → α → unitInterval} {lam : unitInterval} {s s' : List α}
    {d : unitInterval} (h : mergeStepBorder R lam s = some (s', d)) :
    ∃ pre x mid y suf, s = pre ++ [x] ++ mid ++ [y] ++ suf ∧ s' = pre ++ mid ++ [y] ++ suf ∧
      proxCut R lam x y ∧ (∀ z ∈ suf, ¬ proxCut R lam x z) ∧ d = R x y :=
  mergeStepBySelector_spec (fun _ _ _ hs ↦ lastProxDegree_eq_some_iff.mp hs) h

/-- Every step returned by `mergeStepBorder` is a valid `MergeProxStep`. -/
theorem mergeProxStep_of_mergeStepBorder {R : α → α → unitInterval} {lam : unitInterval}
    {s s' : List α} {d : unitInterval} (h : mergeStepBorder R lam s = some (s', d)) :
    MergeProxStep R lam s s' :=
  let ⟨pre, x, mid, y, suf, hs, hs', hcut, _, _⟩ := mergeStepBorder_spec h
  ⟨pre, x, mid, y, suf, hs, hs', hcut⟩

/-- Bounded-fuel iteration of a deterministic graded merging step `stepFn`, accumulating step
degrees with `⊓` starting from `1`. -/
noncomputable def mergeAllSteps (stepFn : List α → Option (List α × unitInterval)) :
    ℕ → List α → List α × unitInterval
  | 0, s => (s, 1)
  | n + 1, s =>
    match stepFn s with
    | none => (s, 1)
    | some (s', d) =>
      let res := mergeAllSteps stepFn n s'
      (res.1, d ⊓ res.2)

private lemma mergeAllSteps_of_eq_none {stepFn : List α → Option (List α × unitInterval)}
    (n : ℕ) {s : List α} (h : stepFn s = none) :
    mergeAllSteps stepFn n s = (s, 1) := by
  cases n with
  | zero => rfl
  | succ n => simp [mergeAllSteps, h]

private lemma mergeAllSteps_succ_of_eq_some {stepFn : List α → Option (List α × unitInterval)}
    (n : ℕ) {s s' : List α} {d : unitInterval} (h : stepFn s = some (s', d)) :
    mergeAllSteps stepFn (n + 1) s =
      ((mergeAllSteps stepFn n s').1, d ⊓ (mergeAllSteps stepFn n s').2) := by
  simp [mergeAllSteps, h]

private lemma mergeProxPath_of_stepFn {R : α → α → unitInterval} {lam : unitInterval}
    {stepFn : List α → Option (List α × unitInterval)}
    (hspec : ∀ {s s' d}, stepFn s = some (s', d) →
      ∃ pre x mid y suf, s = pre ++ [x] ++ mid ++ [y] ++ suf ∧
        s' = pre ++ mid ++ [y] ++ suf ∧ proxCut R lam x y ∧ d = R x y)
    (n : ℕ) (s : List α) :
    MergeProxPath R lam s (mergeAllSteps stepFn n s).1 (mergeAllSteps stepFn n s).2 := by
  induction n generalizing s with
  | zero => exact .refl s
  | succ n ih =>
    cases h : stepFn s with
    | none => rw [mergeAllSteps_of_eq_none (n + 1) h]; exact .refl s
    | some pair =>
      rcases pair with ⟨s', d⟩
      rcases hspec h with ⟨pre, x, mid, y, suf, hs, hs', hcut, rfl⟩
      rw [mergeAllSteps_succ_of_eq_some n h]
      exact .step hs hs' hcut (ih s')

private lemma isNormalForm_of_stepFn {R : α → α → unitInterval} {lam : unitInterval}
    {stepFn : List α → Option (List α × unitInterval)}
    (hnone : ∀ {s}, stepFn s = none → Relation.IsNormalForm (MergeProxStep R lam) s)
    (hstep : ∀ {s s' d}, stepFn s = some (s', d) → MergeProxStep R lam s s')
    (n : ℕ) {s : List α} (hlen : s.length = n) :
    Relation.IsNormalForm (MergeProxStep R lam) (mergeAllSteps stepFn n s).1 := by
  induction n generalizing s with
  | zero =>
    cases h : stepFn s with
    | none => exact hnone h
    | some pair =>
      have hlt := (hstep h).length_lt
      omega
  | succ n ih =>
    cases h : stepFn s with
    | none => rw [mergeAllSteps_of_eq_none (n + 1) h]; exact hnone h
    | some pair =>
      rcases pair with ⟨s', d⟩
      have hs := hstep h
      rw [mergeAllSteps_succ_of_eq_some n h]
      exact ih (by have heq := hs.length_eq; omega)

/-- Exhaustive deterministic leftmost approximate duplicate merging (`merge_all_proximals` under
strict leftmost-pair matching), accumulating step degrees with `⊓` starting from `1`. -/
noncomputable def mergeAllLeftmost (R : α → α → unitInterval) (lam : unitInterval)
    (s : List α) : List α × unitInterval :=
  mergeAllSteps (mergeStepLeftmost R lam) s.length s

/-- Base-case unfolding of `mergeAllLeftmost` when `mergeStepLeftmost R lam s = none`. -/
theorem mergeAllLeftmost_of_eq_none {R : α → α → unitInterval} {lam : unitInterval} {s : List α}
    (h : mergeStepLeftmost R lam s = none) : mergeAllLeftmost R lam s = (s, 1) :=
  mergeAllSteps_of_eq_none s.length h

/-- Step-case unfolding of `mergeAllLeftmost` when `mergeStepLeftmost R lam s = some (s', d)`. -/
theorem mergeAllLeftmost_of_eq_some {R : α → α → unitInterval} {lam : unitInterval}
    {s s' : List α} {d : unitInterval} (h : mergeStepLeftmost R lam s = some (s', d)) :
    mergeAllLeftmost R lam s =
      ((mergeAllLeftmost R lam s').1, d ⊓ (mergeAllLeftmost R lam s').2) := by
  rw [mergeAllLeftmost, ← (mergeProxStep_of_mergeStepLeftmost h).length_eq,
    mergeAllSteps_succ_of_eq_some s'.length h]; rfl

/-- `mergeAllLeftmost R lam s` produces a valid graded derivation `MergeProxPath` from `s`. -/
theorem mergeProxPath_mergeAllLeftmost (R : α → α → unitInterval) (lam : unitInterval)
    (s : List α) :
    MergeProxPath R lam s (mergeAllLeftmost R lam s).1 (mergeAllLeftmost R lam s).2 :=
  mergeProxPath_of_stepFn
    (fun h ↦ let ⟨pre, x, mid, y, suf, hs, hs', hcut, _, hd⟩ := mergeStepLeftmost_spec h
      ⟨pre, x, mid, y, suf, hs, hs', hcut, hd⟩) s.length s

/-- The output sequence `(mergeAllLeftmost R lam s).1` is in normal form with respect to
`MergeProxStep R lam`. -/
theorem isNormalForm_mergeAllLeftmost (R : α → α → unitInterval) (lam : unitInterval)
    (s : List α) :
    Relation.IsNormalForm (MergeProxStep R lam) (mergeAllLeftmost R lam s).1 :=
  isNormalForm_of_stepFn mergeStepLeftmost_eq_none_iff.mp mergeProxStep_of_mergeStepLeftmost
    s.length rfl

/-- `(mergeAllLeftmost R lam s).1` is a normal form of `s` (`Relation.HasNormalForm`). -/
theorem hasNormalForm_mergeAllLeftmost (R : α → α → unitInterval) (lam : unitInterval)
    (s : List α) :
    Relation.HasNormalForm (MergeProxStep R lam) s (mergeAllLeftmost R lam s).1 :=
  ⟨(mergeProxPath_mergeAllLeftmost R lam s).reflTransGen, isNormalForm_mergeAllLeftmost R lam s⟩

/-- The accumulated degree `(mergeAllLeftmost R lam s).2` is at least `lam`. -/
theorem le_mergeAllLeftmost_snd (R : α → α → unitInterval) (lam : unitInterval) (s : List α) :
    lam ≤ (mergeAllLeftmost R lam s).2 :=
  (mergeProxPath_mergeAllLeftmost R lam s).le_degree

/-- Exhaustive deterministic border approximate duplicate merging (`merge_all_proximals` under
shortest-`s_X`, shortest-`s_Z` sequence matching), accumulating step degrees with `⊓` starting
from `1`. -/
noncomputable def mergeAllBorder (R : α → α → unitInterval) (lam : unitInterval)
    (s : List α) : List α × unitInterval :=
  mergeAllSteps (mergeStepBorder R lam) s.length s

/-- Base-case unfolding of `mergeAllBorder` when `mergeStepBorder R lam s = none`. -/
theorem mergeAllBorder_of_eq_none {R : α → α → unitInterval} {lam : unitInterval} {s : List α}
    (h : mergeStepBorder R lam s = none) : mergeAllBorder R lam s = (s, 1) :=
  mergeAllSteps_of_eq_none s.length h

/-- Step-case unfolding of `mergeAllBorder` when `mergeStepBorder R lam s = some (s', d)`. -/
theorem mergeAllBorder_of_eq_some {R : α → α → unitInterval} {lam : unitInterval}
    {s s' : List α} {d : unitInterval} (h : mergeStepBorder R lam s = some (s', d)) :
    mergeAllBorder R lam s =
      ((mergeAllBorder R lam s').1, d ⊓ (mergeAllBorder R lam s').2) := by
  rw [mergeAllBorder, ← (mergeProxStep_of_mergeStepBorder h).length_eq,
    mergeAllSteps_succ_of_eq_some s'.length h]; rfl

/-- `mergeAllBorder R lam s` produces a valid graded derivation `MergeProxPath` from `s`. -/
theorem mergeProxPath_mergeAllBorder (R : α → α → unitInterval) (lam : unitInterval)
    (s : List α) :
    MergeProxPath R lam s (mergeAllBorder R lam s).1 (mergeAllBorder R lam s).2 :=
  mergeProxPath_of_stepFn
    (fun h ↦ let ⟨pre, x, mid, y, suf, hs, hs', hcut, _, hd⟩ := mergeStepBorder_spec h
      ⟨pre, x, mid, y, suf, hs, hs', hcut, hd⟩) s.length s

/-- The output sequence `(mergeAllBorder R lam s).1` is in normal form with respect to
`MergeProxStep R lam`. -/
theorem isNormalForm_mergeAllBorder (R : α → α → unitInterval) (lam : unitInterval)
    (s : List α) :
    Relation.IsNormalForm (MergeProxStep R lam) (mergeAllBorder R lam s).1 :=
  isNormalForm_of_stepFn mergeStepBorder_eq_none_iff.mp mergeProxStep_of_mergeStepBorder
    s.length rfl

/-- `(mergeAllBorder R lam s).1` is a normal form of `s` (`Relation.HasNormalForm`). -/
theorem hasNormalForm_mergeAllBorder (R : α → α → unitInterval) (lam : unitInterval)
    (s : List α) :
    Relation.HasNormalForm (MergeProxStep R lam) s (mergeAllBorder R lam s).1 :=
  ⟨(mergeProxPath_mergeAllBorder R lam s).reflTransGen, isNormalForm_mergeAllBorder R lam s⟩

/-- The accumulated degree `(mergeAllBorder R lam s).2` is at least `lam`. -/
theorem le_mergeAllBorder_snd (R : α → α → unitInterval) (lam : unitInterval) (s : List α) :
    lam ≤ (mergeAllBorder R lam s).2 :=
  (mergeProxPath_mergeAllBorder R lam s).le_degree

end DeterministicStrategies

section Example3

/-- Function-symbol alphabet `{a, b, c, d}` for Example 3 of `PρLog`. -/
inductive ProxSym : Type where
  /-- Symbol `a`, proximal to `b` at degree `3/5`. -/
  | a
  /-- Symbol `b`, proximal to `a` at degree `3/5` and to `c` at degree `4/5`. -/
  | b
  /-- Symbol `c`, proximal to `b` at degree `4/5`. -/
  | c
  /-- Symbol `d`, with `0` proximity to `a`, `b`, and `c`. -/
  | d
  deriving DecidableEq, Repr

/-- Unit-interval degree `1 / 2` (`0.5`). -/
noncomputable def degHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Unit-interval degree `3 / 5` (`0.6`). -/
noncomputable def degThreeFifths : unitInterval := ⟨3 / 5, by constructor <;> norm_num⟩

/-- Unit-interval degree `7 / 10` (`0.7`). -/
noncomputable def degSevenTenths : unitInterval := ⟨7 / 10, by constructor <;> norm_num⟩

/-- Unit-interval degree `4 / 5` (`0.8`). -/
noncomputable def degFourFifths : unitInterval := ⟨4 / 5, by constructor <;> norm_num⟩

@[simp, grind =] theorem coe_degHalf : (degHalf : ℝ) = 1 / 2 := rfl
@[simp, grind =] theorem coe_degThreeFifths : (degThreeFifths : ℝ) = 3 / 5 := rfl
@[simp, grind =] theorem coe_degSevenTenths : (degSevenTenths : ℝ) = 7 / 10 := rfl
@[simp, grind =] theorem coe_degFourFifths : (degFourFifths : ℝ) = 4 / 5 := rfl

private lemma degHalf_le_threeFifths : degHalf ≤ degThreeFifths :=
  Subtype.coe_le_coe.mp (by norm_num)
private lemma degHalf_le_fourFifths : degHalf ≤ degFourFifths :=
  Subtype.coe_le_coe.mp (by norm_num)
private lemma degSevenTenths_le_fourFifths : degSevenTenths ≤ degFourFifths :=
  Subtype.coe_le_coe.mp (by norm_num)
private lemma not_degSevenTenths_le_threeFifths : ¬ degSevenTenths ≤ degThreeFifths := by
  rw [← Subtype.coe_le_coe]; norm_num
private lemma degHalf_ne_zero : degHalf ≠ 0 := by
  intro h; have hc : (degHalf : ℝ) = 0 := congrArg Subtype.val h; norm_num at hc
private lemma degSevenTenths_ne_zero : degSevenTenths ≠ 0 := by
  intro h; have hc : (degSevenTenths : ℝ) = 0 := congrArg Subtype.val h; norm_num at hc
private lemma degThreeFifths_ne_zero : degThreeFifths ≠ 0 := by
  intro h; have hc : (degThreeFifths : ℝ) = 0 := congrArg Subtype.val h; norm_num at hc
private lemma degThreeFifths_ne_one : degThreeFifths ≠ (1 : unitInterval) := by
  intro h; have hc : (degThreeFifths : ℝ) = 1 := congrArg Subtype.val h; norm_num at hc
private lemma degFourFifths_ne_one : degFourFifths ≠ (1 : unitInterval) := by
  intro h; have hc : (degFourFifths : ℝ) = 1 := congrArg Subtype.val h; norm_num at hc

/-- `degFourFifths` (`4/5`) and `degThreeFifths` (`3/5`) are distinct elements of `unitInterval`. -/
theorem degFourFifths_ne_degThreeFifths : degFourFifths ≠ degThreeFifths := by
  intro h; have hc : (degFourFifths : ℝ) = (degThreeFifths : ℝ) := congrArg Subtype.val h
  norm_num at hc

private lemma inf_one_right_unit (u : unitInterval) : u ⊓ 1 = u :=
  inf_of_le_left unitInterval.le_one'
private lemma inf_one_left_unit (u : unitInterval) : 1 ⊓ u = u :=
  inf_of_le_right unitInterval.le_one'
private lemma degThreeFifths_inf_fourFifths : degThreeFifths ⊓ degFourFifths = degThreeFifths :=
  inf_of_le_left (Subtype.coe_le_coe.mp (by norm_num))
private lemma degFourFifths_inf_threeFifths : degFourFifths ⊓ degThreeFifths = degThreeFifths :=
  inf_of_le_right (Subtype.coe_le_coe.mp (by norm_num))

/-- Concrete proximity relation on `ProxSym` from Example 3 (`a ~ b` at `3/5`, `b ~ c` at `4/5`,
`1` on the diagonal, and `0` elsewhere). -/
noncomputable def exampleProxSym : ProxSym → ProxSym → unitInterval
  | .a, .a | .b, .b | .c, .c | .d, .d => 1
  | .a, .b | .b, .a => degThreeFifths
  | .b, .c | .c, .b => degFourFifths
  | .a, .c | .c, .a | .a, .d | .d, .a | .b, .d | .d, .b | .c, .d | .d, .c => 0

@[simp, grind =] theorem exampleProxSym_self (x : ProxSym) : exampleProxSym x x = 1 := by
  cases x <;> rfl
@[simp, grind =] theorem exampleProxSym_a_b : exampleProxSym .a .b = degThreeFifths := rfl
@[simp, grind =] theorem exampleProxSym_b_a : exampleProxSym .b .a = degThreeFifths := rfl
@[simp, grind =] theorem exampleProxSym_b_c : exampleProxSym .b .c = degFourFifths := rfl
@[simp, grind =] theorem exampleProxSym_c_b : exampleProxSym .c .b = degFourFifths := rfl
@[simp, grind =] theorem exampleProxSym_a_c : exampleProxSym .a .c = 0 := rfl
@[simp, grind =] theorem exampleProxSym_c_a : exampleProxSym .c .a = 0 := rfl
@[simp, grind =] theorem exampleProxSym_a_d : exampleProxSym .a .d = 0 := rfl
@[simp, grind =] theorem exampleProxSym_d_a : exampleProxSym .d .a = 0 := rfl
@[simp, grind =] theorem exampleProxSym_b_d : exampleProxSym .b .d = 0 := rfl
@[simp, grind =] theorem exampleProxSym_d_b : exampleProxSym .d .b = 0 := rfl
@[simp, grind =] theorem exampleProxSym_c_d : exampleProxSym .c .d = 0 := rfl
@[simp, grind =] theorem exampleProxSym_d_c : exampleProxSym .d .c = 0 := rfl

/-- `exampleProxSym` is a fuzzy proximity relation on `ProxSym`. -/
theorem isProximityRel_exampleProxSym : IsProximityRel exampleProxSym := by
  rw [isProximityRel_iff]
  refine ⟨exampleProxSym_self, fun x y ↦ by cases x <;> cases y <;> rfl, fun x y h ↦ ?_⟩
  cases x <;> cases y <;>
    simp [degThreeFifths_ne_one, degFourFifths_ne_one] at h ⊢

/-- `exampleProxSym` is not min-transitive (`a ~ b` at `3/5` and `b ~ c` at `4/5`, whereas
`a ~ c` has degree `0`). -/
theorem not_isMinTransitive_exampleProxSym : ¬ IsMinTransitive exampleProxSym := by
  rw [isMinTransitive_iff]
  intro h
  have hac := h .a .b .c
  rw [exampleProxSym_a_b, exampleProxSym_b_c, exampleProxSym_a_c,
    degThreeFifths_inf_fourFifths] at hac
  exact degThreeFifths_ne_zero (le_antisymm hac unitInterval.nonneg')

/-- Existence witness confirming that fuzzy proximity relations need not satisfy minimum
transitivity. -/
theorem exists_isProximityRel_not_isMinTransitive :
    ∃ (α : Type) (R : α → α → unitInterval), IsProximityRel R ∧ ¬ IsMinTransitive R :=
  ⟨ProxSym, exampleProxSym, isProximityRel_exampleProxSym, not_isMinTransitive_exampleProxSym⟩

private def cutHalfBool (x y : ProxSym) : Bool :=
  decide (x = y ∨ (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) ∨ (x = .b ∧ y = .c) ∨ (x = .c ∧ y = .b))

private def cutSevenTenthsBool (x y : ProxSym) : Bool :=
  decide (x = y ∨ (x = .b ∧ y = .c) ∨ (x = .c ∧ y = .b))

private lemma proxCut_degHalf_iff_bool (x y : ProxSym) :
    proxCut exampleProxSym degHalf x y ↔ cutHalfBool x y = true := by
  cases x <;> cases y <;>
    simp [cutHalfBool, proxCut_iff, unitInterval.le_one', degHalf_le_threeFifths,
      degHalf_le_fourFifths, degHalf_ne_zero]

private lemma proxCut_degSevenTenths_iff_bool (x y : ProxSym) :
    proxCut exampleProxSym degSevenTenths x y ↔ cutSevenTenthsBool x y = true := by
  cases x <;> cases y <;>
    simp [cutSevenTenthsBool, proxCut_iff, unitInterval.le_one', degSevenTenths_le_fourFifths,
      not_degSevenTenths_le_threeFifths, degSevenTenths_ne_zero]

private lemma eval_firstProx_of_bool {lam : unitInterval} {p : ProxSym → ProxSym → Bool}
    (hp : ∀ x y, proxCut exampleProxSym lam x y ↔ p x y = true) (x : ProxSym) (ys : List ProxSym) :
    firstProxDegree exampleProxSym lam x ys = (ys.find? (p x)).map (exampleProxSym x) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases hpy : p x y
    · rw [firstProxDegree_cons_of_neg ys (by rw [hp]; simp [hpy]), ih]; simp [hpy]
    · rw [firstProxDegree_cons_of_pos ys ((hp x y).mpr hpy)]; simp [hpy]

private lemma eval_lastProx_of_bool {lam : unitInterval} {p : ProxSym → ProxSym → Bool}
    (hp : ∀ x y, proxCut exampleProxSym lam x y ↔ p x y = true) (x : ProxSym) (ys : List ProxSym) :
    lastProxDegree exampleProxSym lam x ys = (ys.reverse.find? (p x)).map (exampleProxSym x) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.reverse_cons, List.find?_append]
    cases hrev : ys.reverse.find? (p x) with
    | some z => rw [hrev] at ih; simp [lastProxDegree_cons_of_some ih]
    | none =>
      rw [hrev] at ih
      cases hpy : p x y
      · rw [lastProxDegree_cons_of_none_neg ih (by rw [hp]; simp [hpy])]; simp [hpy]
      · rw [lastProxDegree_cons_of_none_pos ih ((hp x y).mpr hpy)]; simp [hpy]

private noncomputable def computableStepLeftmost (p : ProxSym → ProxSym → Bool) :
    List ProxSym → Option (List ProxSym × unitInterval) :=
  mergeStepBySelector fun x rest ↦ (rest.find? (p x)).map (exampleProxSym x)

private noncomputable def computableStepBorder (p : ProxSym → ProxSym → Bool) :
    List ProxSym → Option (List ProxSym × unitInterval) :=
  mergeStepBySelector fun x rest ↦ (rest.reverse.find? (p x)).map (exampleProxSym x)

private lemma mergeStepLeftmost_eq_computable {lam : unitInterval} {p : ProxSym → ProxSym → Bool}
    (hp : ∀ x y, proxCut exampleProxSym lam x y ↔ p x y = true) :
    mergeStepLeftmost exampleProxSym lam = computableStepLeftmost p :=
  congrArg mergeStepBySelector (funext fun x ↦ funext fun ys ↦ eval_firstProx_of_bool hp x ys)

private lemma mergeStepBorder_eq_computable {lam : unitInterval} {p : ProxSym → ProxSym → Bool}
    (hp : ∀ x y, proxCut exampleProxSym lam x y ↔ p x y = true) :
    mergeStepBorder exampleProxSym lam = computableStepBorder p :=
  congrArg mergeStepBySelector (funext fun x ↦ funext fun ys ↦ eval_lastProx_of_bool hp x ys)

/-- Exact evaluation of `mergeAllLeftmost` on `[a, b, d, b, c]` at threshold `1/2`: yields
`([d, c], 3/5)`. -/
theorem mergeAllLeftmost_abdbc_degHalf :
    mergeAllLeftmost exampleProxSym degHalf [.a, .b, .d, .b, .c] = ([.d, .c], degThreeFifths) := by
  rw [mergeAllLeftmost, mergeStepLeftmost_eq_computable proxCut_degHalf_iff_bool]
  simp [mergeAllSteps, computableStepLeftmost, mergeStepBySelector, cutHalfBool,
    inf_one_right_unit, inf_one_left_unit, degThreeFifths_inf_fourFifths]

/-- Exact evaluation of `mergeAllLeftmost` on `[a, b, d, b, c]` at threshold `7/10`: yields
`([a, d, c], 4/5)`. -/
theorem mergeAllLeftmost_abdbc_degSevenTenths :
    mergeAllLeftmost exampleProxSym degSevenTenths [.a, .b, .d, .b, .c] =
      ([.a, .d, .c], degFourFifths) := by
  rw [mergeAllLeftmost, mergeStepLeftmost_eq_computable proxCut_degSevenTenths_iff_bool]
  simp [mergeAllSteps, computableStepLeftmost, mergeStepBySelector, cutSevenTenthsBool,
    inf_one_right_unit, inf_one_left_unit]

/-- Exact evaluation of `mergeAllLeftmost` on `[b, d, b, c, a]` at threshold `1/2`: yields
`([d, c, a], 4/5)`. -/
theorem mergeAllLeftmost_bdbca_degHalf :
    mergeAllLeftmost exampleProxSym degHalf [.b, .d, .b, .c, .a] =
      ([.d, .c, .a], degFourFifths) := by
  rw [mergeAllLeftmost, mergeStepLeftmost_eq_computable proxCut_degHalf_iff_bool]
  simp [mergeAllSteps, computableStepLeftmost, mergeStepBySelector, cutHalfBool,
    inf_one_right_unit, inf_one_left_unit]

/-- Discrepancy witness for Example 3 on `[b, d, b, c, a]` at threshold `1/2`: strict leftmost-pair
selection (`mergeAllLeftmost`) computes degree `4/5` rather than `3/5`. -/
theorem mergeAllLeftmost_bdbca_degHalf_snd_ne :
    (mergeAllLeftmost exampleProxSym degHalf [.b, .d, .b, .c, .a]).2 ≠ degThreeFifths := by
  rw [mergeAllLeftmost_bdbca_degHalf]
  exact degFourFifths_ne_degThreeFifths

/-- Exact evaluation of `mergeAllLeftmost` on `[b, d, b, c, a]` at threshold `7/10`: yields
`([d, c, a], 4/5)`. -/
theorem mergeAllLeftmost_bdbca_degSevenTenths :
    mergeAllLeftmost exampleProxSym degSevenTenths [.b, .d, .b, .c, .a] =
      ([.d, .c, .a], degFourFifths) := by
  rw [mergeAllLeftmost, mergeStepLeftmost_eq_computable proxCut_degSevenTenths_iff_bool]
  simp [mergeAllSteps, computableStepLeftmost, mergeStepBySelector, cutSevenTenthsBool,
    inf_one_right_unit, inf_one_left_unit]

/-- Exact evaluation of `mergeAllBorder` on `[a, b, d, b, c]` at threshold `1/2`: yields
`([d, c], 3/5)`. -/
theorem mergeAllBorder_abdbc_degHalf :
    mergeAllBorder exampleProxSym degHalf [.a, .b, .d, .b, .c] = ([.d, .c], degThreeFifths) := by
  rw [mergeAllBorder, mergeStepBorder_eq_computable proxCut_degHalf_iff_bool]
  simp [mergeAllSteps, computableStepBorder, mergeStepBySelector, cutHalfBool, inf_one_right_unit,
    degThreeFifths_inf_fourFifths]

/-- Exact evaluation of `mergeAllBorder` on `[a, b, d, b, c]` at threshold `7/10`: yields
`([a, d, c], 4/5)`. -/
theorem mergeAllBorder_abdbc_degSevenTenths :
    mergeAllBorder exampleProxSym degSevenTenths [.a, .b, .d, .b, .c] =
      ([.a, .d, .c], degFourFifths) := by
  rw [mergeAllBorder, mergeStepBorder_eq_computable proxCut_degSevenTenths_iff_bool]
  simp [mergeAllSteps, computableStepBorder, mergeStepBySelector, cutSevenTenthsBool,
    inf_one_right_unit]

/-- Exact evaluation of `mergeAllBorder` on `[b, d, b, c, a]` at threshold `1/2`: yields
`([d, c, a], 3/5)`, matching the transcript of Example 3. -/
theorem mergeAllBorder_bdbca_degHalf :
    mergeAllBorder exampleProxSym degHalf [.b, .d, .b, .c, .a] =
      ([.d, .c, .a], degThreeFifths) := by
  rw [mergeAllBorder, mergeStepBorder_eq_computable proxCut_degHalf_iff_bool]
  simp [mergeAllSteps, computableStepBorder, mergeStepBySelector, cutHalfBool, inf_one_right_unit]

/-- Exact evaluation of `mergeAllBorder` on `[b, d, b, c, a]` at threshold `7/10`: yields
`([d, c, a], 4/5)`. -/
theorem mergeAllBorder_bdbca_degSevenTenths :
    mergeAllBorder exampleProxSym degSevenTenths [.b, .d, .b, .c, .a] =
      ([.d, .c, .a], degFourFifths) := by
  rw [mergeAllBorder, mergeStepBorder_eq_computable proxCut_degSevenTenths_iff_bool]
  simp [mergeAllSteps, computableStepBorder, mergeStepBySelector, cutSevenTenthsBool,
    inf_one_right_unit]

/-- `[d, c]` is a normal form of `[a, b, d, b, c]` under `MergeProxStep exampleProxSym degHalf`. -/
theorem hasNormalForm_example_abdbc_dc :
    Relation.HasNormalForm (MergeProxStep exampleProxSym degHalf)
      [.a, .b, .d, .b, .c] [.d, .c] := by
  have h := hasNormalForm_mergeAllLeftmost exampleProxSym degHalf [.a, .b, .d, .b, .c]
  rwa [mergeAllLeftmost_abdbc_degHalf] at h

/-- `[a, d, c]` is also a normal form of `[a, b, d, b, c]` under
`MergeProxStep exampleProxSym degHalf`. -/
theorem hasNormalForm_example_abdbc_adc :
    Relation.HasNormalForm (MergeProxStep exampleProxSym degHalf)
      [.a, .b, .d, .b, .c] [.a, .d, .c] := by
  have hstep₁ : MergeProxStep exampleProxSym degHalf [.a, .b, .d, .b, .c] [.a, .d, .b, .c] :=
    ⟨[.a], .b, [.d, .b], .c, [], rfl, rfl, degHalf_le_fourFifths⟩
  have hstep₂ : MergeProxStep exampleProxSym degHalf [.a, .d, .b, .c] [.a, .d, .c] :=
    ⟨[.a, .d], .b, [], .c, [], rfl, rfl, degHalf_le_fourFifths⟩
  have hnf : Relation.IsNormalForm (MergeProxStep exampleProxSym degHalf) [.a, .d, .c] := by
    rw [← mergeStepLeftmost_eq_none_iff, mergeStepLeftmost_eq_computable proxCut_degHalf_iff_bool]
    simp [computableStepLeftmost, mergeStepBySelector, cutHalfBool]
  exact ⟨.head hstep₁ (.single hstep₂), hnf⟩

/-- `MergeProxStep exampleProxSym degHalf` is not confluent: `[a, b, d, b, c]` reduces to two
distinct normal forms `[d, c]` and `[a, d, c]`. -/
theorem not_isConfluent_mergeProxStep_exampleProxSym_degHalf :
    ¬ Relation.IsConfluent (MergeProxStep exampleProxSym degHalf) := by
  intro hconf
  have heq := Relation.normalForm_unique_of_isConfluent hconf
    hasNormalForm_example_abdbc_dc hasNormalForm_example_abdbc_adc
  simp at heq

private def allMergeOutPairs {α : Type*} (p : α → α → Bool) : List α → List (List α × α × α)
  | [] => []
  | a :: rest =>
    (rest.filter (p a)).map (fun y ↦ (rest, a, y)) ++
      (allMergeOutPairs p rest).map (fun t ↦ (a :: t.1, t.2.1, t.2.2))

private lemma mem_allMergeOutPairs {α : Type*} {p : α → α → Bool} {s₁ s₂ : List α} {x y : α}
    {pre mid suf : List α}
    (hs₁ : s₁ = pre ++ [x] ++ mid ++ [y] ++ suf)
    (hs₂ : s₂ = pre ++ mid ++ [y] ++ suf)
    (hp : p x y = true) :
    (s₂, x, y) ∈ allMergeOutPairs p s₁ := by
  induction pre generalizing s₁ s₂ with
  | nil =>
    simp only [List.nil_append, List.cons_append] at hs₁ hs₂
    subst hs₁; subst hs₂
    exact List.mem_append_left _ (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨by simp, hp⟩, rfl⟩)
  | cons a pre ih =>
    simp only [List.cons_append] at hs₁ hs₂
    subst hs₁; subst hs₂
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(_, x, y), ih rfl rfl, rfl⟩)

private lemma step_decomp_bdbca {s₂ pre : List ProxSym} {x : ProxSym} {mid : List ProxSym}
    {y : ProxSym} {suf : List ProxSym}
    (hs₁ : [.b, .d, .b, .c, .a] = pre ++ [x] ++ mid ++ [y] ++ suf)
    (hs₂ : s₂ = pre ++ mid ++ [y] ++ suf) (hcut : proxCut exampleProxSym degHalf x y) :
    (s₂ = [.d, .b, .c, .a] ∧ (exampleProxSym x y = 1 ∨ exampleProxSym x y = degFourFifths ∨
      exampleProxSym x y = degThreeFifths)) ∨
    (s₂ = [.b, .d, .c, .a] ∧
      (exampleProxSym x y = degFourFifths ∨ exampleProxSym x y = degThreeFifths)) := by
  have hmem := mem_allMergeOutPairs hs₁ hs₂ ((proxCut_degHalf_iff_bool x y).mp hcut)
  have hlist : allMergeOutPairs cutHalfBool [.b, .d, .b, .c, .a] =
      [([.d, .b, .c, .a], .b, .b), ([.d, .b, .c, .a], .b, .c), ([.d, .b, .c, .a], .b, .a),
        ([.b, .d, .c, .a], .b, .c), ([.b, .d, .c, .a], .b, .a)] := rfl
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

private lemma step_decomp_dbca {s₂ pre : List ProxSym} {x : ProxSym} {mid : List ProxSym}
    {y : ProxSym} {suf : List ProxSym}
    (hs₁ : [.d, .b, .c, .a] = pre ++ [x] ++ mid ++ [y] ++ suf)
    (hs₂ : s₂ = pre ++ mid ++ [y] ++ suf) (hcut : proxCut exampleProxSym degHalf x y) :
    s₂ = [.d, .c, .a] ∧
      (exampleProxSym x y = degFourFifths ∨ exampleProxSym x y = degThreeFifths) := by
  have hmem := mem_allMergeOutPairs hs₁ hs₂ ((proxCut_degHalf_iff_bool x y).mp hcut)
  have hlist : allMergeOutPairs cutHalfBool [.d, .b, .c, .a] =
      [([.d, .c, .a], .b, .c), ([.d, .c, .a], .b, .a)] := rfl
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

private lemma step_decomp_bdca {s₂ pre : List ProxSym} {x : ProxSym} {mid : List ProxSym}
    {y : ProxSym} {suf : List ProxSym}
    (hs₁ : [.b, .d, .c, .a] = pre ++ [x] ++ mid ++ [y] ++ suf)
    (hs₂ : s₂ = pre ++ mid ++ [y] ++ suf) (hcut : proxCut exampleProxSym degHalf x y) :
    s₂ = [.d, .c, .a] ∧
      (exampleProxSym x y = degFourFifths ∨ exampleProxSym x y = degThreeFifths) := by
  have hmem := mem_allMergeOutPairs hs₁ hs₂ ((proxCut_degHalf_iff_bool x y).mp hcut)
  have hlist : allMergeOutPairs cutHalfBool [.b, .d, .c, .a] =
      [([.d, .c, .a], .b, .c), ([.d, .c, .a], .b, .a)] := rfl
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

private lemma isNormalForm_dca_degHalf :
    Relation.IsNormalForm (MergeProxStep exampleProxSym degHalf) [.d, .c, .a] := by
  rw [← mergeStepLeftmost_eq_none_iff, mergeStepLeftmost_eq_computable proxCut_degHalf_iff_bool]
  simp [computableStepLeftmost, mergeStepBySelector, cutHalfBool]

/-- Every nondeterministic normal form of `[b, d, b, c, a]` under
`MergeProxStep exampleProxSym degHalf` equals `[d, c, a]`. -/
theorem hasNormalForm_bdbca_degHalf_iff {s' : List ProxSym} :
    Relation.HasNormalForm (MergeProxStep exampleProxSym degHalf) [.b, .d, .b, .c, .a] s' ↔
      s' = [.d, .c, .a] := by
  refine ⟨fun ⟨hred, hnf⟩ ↦ ?_, fun hs' ↦ ?_⟩
  · rcases hred.cases_head with rfl | ⟨s₁, hs₁, hred₁⟩
    · exfalso
      exact hnf [.d, .b, .c, .a] ⟨[], .b, [.d], .b, [.c, .a], rfl, rfl, unitInterval.le_one'⟩
    · rcases hs₁ with ⟨pre₁, x₁, mid₁, y₁, suf₁, heq₁, heq₁', hcut₁⟩
      rcases step_decomp_bdbca heq₁ heq₁' hcut₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases hred₁.cases_head with rfl | ⟨s₂, hs₂, hred₂⟩
        · exfalso
          exact hnf [.d, .c, .a] ⟨[.d], .b, [], .c, [.a], rfl, rfl, degHalf_le_fourFifths⟩
        · rcases hs₂ with ⟨pre₂, x₂, mid₂, y₂, suf₂, heq₂, heq₂', hcut₂⟩
          rcases step_decomp_dbca heq₂ heq₂' hcut₂ with ⟨rfl, _⟩
          exact (Relation.eq_of_isNormalForm_of_reflTransGen isNormalForm_dca_degHalf hred₂).symm
      · rcases hred₁.cases_head with rfl | ⟨s₂, hs₂, hred₂⟩
        · exfalso
          exact hnf [.d, .c, .a] ⟨[], .b, [.d], .c, [.a], rfl, rfl, degHalf_le_fourFifths⟩
        · rcases hs₂ with ⟨pre₂, x₂, mid₂, y₂, suf₂, heq₂, heq₂', hcut₂⟩
          rcases step_decomp_bdca heq₂ heq₂' hcut₂ with ⟨rfl, _⟩
          exact (Relation.eq_of_isNormalForm_of_reflTransGen isNormalForm_dca_degHalf hred₂).symm
  · subst hs'
    have h := hasNormalForm_mergeAllLeftmost exampleProxSym degHalf [.b, .d, .b, .c, .a]
    rwa [mergeAllLeftmost_bdbca_degHalf] at h

/-- Classification of all achievable path degrees for `MergeProxPath exampleProxSym degHalf` from
`[b, d, b, c, a]` to its unique normal form `[d, c, a]`: a path achieves degree `d` if and only if
`d = degThreeFifths` (`3/5`) or `d = degFourFifths` (`4/5`). -/
theorem mergeProxPath_bdbca_degHalf_iff {d : unitInterval} :
    MergeProxPath exampleProxSym degHalf [.b, .d, .b, .c, .a] [.d, .c, .a] d ↔
      d = degThreeFifths ∨ d = degFourFifths := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · cases hp with
    | step hs₁ hs₂ hcut₁ hp₁ =>
      rcases step_decomp_bdbca hs₁ hs₂ hcut₁ with ⟨rfl, hd₁⟩ | ⟨rfl, hd₁⟩
      · cases hp₁ with
        | step hs₂' hs₃ hcut₂ hp₂ =>
          rcases step_decomp_dbca hs₂' hs₃ hcut₂ with ⟨rfl, hd₂⟩
          cases hp₂ with
          | refl =>
            rcases hd₁ with h₁ | h₁ | h₁ <;> rcases hd₂ with h₂ | h₂ <;>
              simp [h₁, h₂, inf_one_right_unit, inf_one_left_unit,
                degThreeFifths_inf_fourFifths, degFourFifths_inf_threeFifths]
          | step hs₃' hs₄ hcut₃ _ =>
            exact False.elim
              (isNormalForm_dca_degHalf _ ⟨_, _, _, _, _, hs₃', hs₄, hcut₃⟩)
      · cases hp₁ with
        | step hs₂' hs₃ hcut₂ hp₂ =>
          rcases step_decomp_bdca hs₂' hs₃ hcut₂ with ⟨rfl, hd₂⟩
          cases hp₂ with
          | refl =>
            rcases hd₁ with h₁ | h₁ <;> rcases hd₂ with h₂ | h₂ <;>
              simp [h₁, h₂, inf_one_right_unit, degThreeFifths_inf_fourFifths,
                degFourFifths_inf_threeFifths]
          | step hs₃' hs₄ hcut₃ _ =>
            exact False.elim
              (isNormalForm_dca_degHalf _ ⟨_, _, _, _, _, hs₃', hs₄, hcut₃⟩)
  · rintro (rfl | rfl)
    · have hb := mergeProxPath_mergeAllBorder exampleProxSym degHalf [.b, .d, .b, .c, .a]
      rwa [mergeAllBorder_bdbca_degHalf] at hb
    · have hl := mergeProxPath_mergeAllLeftmost exampleProxSym degHalf [.b, .d, .b, .c, .a]
      rwa [mergeAllLeftmost_bdbca_degHalf] at hl

end Example3

end Papers.arxiv_2108_11699.RhoLog
