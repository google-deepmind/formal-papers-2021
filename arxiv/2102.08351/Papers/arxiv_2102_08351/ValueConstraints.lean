module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongeun Kim, Sven Leyffer, Prasanna
   Balaprakash, "Learning Symbolic Expressions: Mixed-Integer Formulations, Cuts, and
   Heuristics", arXiv:2102.08351 (v2), https://arxiv.org/abs/2102.08351. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.MultiChoiceMerge
public import Papers.arxiv_2102_08351.ImplicationAndSymmetryCuts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable Bounds, Objectives, Operator Value Constraints, and Lemma 2.2

Formalizes Section 2.3, Appendix A.2 (`(19e)--(19x)`), and Lemma 2.2 (`lem:multichoice`,
Appendix B) of `arXiv:2102.08351v2`:

- **Variable bounds and objectives**: continuous constant/value boxes `(5b)--(5c)`
  (`SatisfiesBoxBounds`), empirical MSE objective `(6)` (`mseObjective`), and regularized
  objective `regObjective` over `(n, o) ∈ N.validPairs P` (Section 2.3).
- **Operator/operand value constraints `(19e)--(19x)`**: literal compiled system
  `SatisfiesLiteralOperatorValueConstrs`, principal square-root branch guard
  `SatisfiesPrincipalSqrtBound`, combined `SatisfiesOperatorValueConstrs`, and the `(19v)`
  parenthesization dominance lemma `log_ub_typo_dominates`.
- **Lemma 2.2 (`lem:multichoice`)**: paper-level statements over `f : ℝ → ℝ` and `Fin m`
  (`lemma_multichoice_binary_eq`, `lemma_multichoice_relax_subset`,
  `lemma_multichoice_relax_ssubset`), plus sharpness counterexamples for `k = 1` and constant `f`.

## Main declarations

- `Papers.«arxiv-2102.08351».SatisfiesBoxBounds`, `Papers.«arxiv-2102.08351».mseObjective`,
  `Papers.«arxiv-2102.08351».regObjective`, `Papers.«arxiv-2102.08351».regObjective_eq_card_active`.
- `Papers.«arxiv-2102.08351».SatisfiesLiteralOperatorValueConstrs`,
  `Papers.«arxiv-2102.08351».SatisfiesPrincipalSqrtBound`,
  `Papers.«arxiv-2102.08351».SatisfiesOperatorValueConstrs`,
  `Papers.«arxiv-2102.08351».log_ub_typo_dominates`.
- `Papers.«arxiv-2102.08351».firstKChoices`,
  `Papers.«arxiv-2102.08351».lemma_multichoice_binary_eq`,
  `Papers.«arxiv-2102.08351».lemma_multichoice_relax_subset`,
  `Papers.«arxiv-2102.08351».lemma_multichoice_relax_ssubset`,
  `Papers.«arxiv-2102.08351».lemma_multichoice_k_one_counterexample`,
  `Papers.«arxiv-2102.08351».lemma_multichoice_const_f_counterexample`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.3 (`(5b)--(5c)`, `(6)`), Section 2.4.2 (`\label{lem:multichoice}`),
  Appendix A.2 (`(19e)--(19x)`), and Appendix B (`\label{lem:multichoice:proof}`).

## Formalization notes

- **Lemma 2.2 (`lem:multichoice`)**: strict relaxation inclusion `(9b)` fails when `k = 1`
  (`lemma_multichoice_k_one_counterexample`) or when `f` does not attain values above `min_i w_i`
  (`lemma_multichoice_const_f_counterexample`); holds whenever `2 ≤ k ≤ m`, `w_i < M`, and `f`
  is surjective (e.g. `f = id`).
- **Appendix A.2 `(19q)--(19s)` and `(19v)`**: `(19q)--(19s)` omits principal-branch nonnegativity
  `v_lo * (1 - y_n^{sqrt}) ≤ v_{i,n}` when `v_lo < 0`; `(19v)` prints `\exp(v_up - v_lo)` instead
  of `\exp(v_up) - v_lo` (`log_ub_typo_dominates`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

/-! ### Variable boxes and objective functions (Section 2.3) -/

section BoundsAndObjective

variable {nData d : ℕ}

/-- Continuous box bounds `(5b)--(5c)` together with the Section 2.3 ordering convention
`vLo ≤ cLo ≤ 0 ≤ cUp ≤ vUp`. -/
def SatisfiesBoxBounds (N : FullHeapTree) (cLo cUp vLo vUp : ℝ)
    (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  (vLo ≤ cLo ∧ cLo ≤ 0 ∧ 0 ≤ cUp ∧ cUp ≤ vUp) ∧
  (∀ n ∈ N.nodes, cLo ≤ c n ∧ c n ≤ cUp) ∧
  (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ v i n ∧ v i n ≤ vUp)

lemma satisfiesBoxBounds_iff {N : FullHeapTree} {cLo cUp vLo vUp : ℝ}
    {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ} :
    SatisfiesBoxBounds N cLo cUp vLo vUp c v ↔
      (vLo ≤ cLo ∧ cLo ≤ 0 ∧ 0 ≤ cUp ∧ cUp ≤ vUp) ∧
      (∀ n ∈ N.nodes, cLo ≤ c n ∧ c n ≤ cUp) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ v i n ∧ v i n ≤ vUp) := Iff.rfl

/-- Mean squared error objective `(6)` (`obj:main`):
`(1 / nData) * ∑ i, (z i - v i 1)^2` (requires `0 < nData` to represent the empirical average). -/
noncomputable def mseObjective (nData : ℕ) (z : Fin nData → ℝ) (v : Fin nData → ℕ → ℝ) : ℝ :=
  (1 / (nData : ℝ)) * ∑ i : Fin nData, (z i - v i 1) ^ 2

lemma mseObjective_def (nData : ℕ) (z : Fin nData → ℝ) (v : Fin nData → ℕ → ℝ) :
    mseObjective nData z v = (1 / (nData : ℝ)) * ∑ i : Fin nData, (z i - v i 1) ^ 2 := rfl

lemma mseObjective_nonneg (nData : ℕ) (z : Fin nData → ℝ) (v : Fin nData → ℕ → ℝ) :
    0 ≤ mseObjective nData z v :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg nData)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Regularized objective from Section 2.3 (line 569):
`mseObjective + lam * ∑_{(n, o) ∈ Y} y_n^o`. -/
noncomputable def regObjective (N : FullHeapTree) (P : Finset (ExprOp d)) (nData : ℕ)
    (lam : ℝ) (z : Fin nData → ℝ) (y : AssignMap d) (v : Fin nData → ℕ → ℝ) : ℝ :=
  mseObjective nData z v + lam * ∑ p ∈ N.validPairs P, y p.1 p.2

lemma regObjective_def (N : FullHeapTree) (P : Finset (ExprOp d)) (nData : ℕ)
    (lam : ℝ) (z : Fin nData → ℝ) (y : AssignMap d) (v : Fin nData → ℕ → ℝ) :
    regObjective N P nData lam z y v =
      mseObjective nData z v + lam * ∑ p ∈ N.validPairs P, y p.1 p.2 := rfl

/-- On any binary assignment satisfying `(18a)`, the regularization penalty in `regObjective`
counts active tree nodes: `regObjective = mseObjective + lam * |N_active(y)|`. -/
theorem regObjective_eq_card_active {N : FullHeapTree} {P : Finset (ExprOp d)} {nData : ℕ}
    (lam : ℝ) (z : Fin nData → ℝ) {y : AssignMap d} (v : Fin nData → ℕ → ℝ)
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y) :
    regObjective N P nData lam z y v =
      mseObjective nData z v + lam * ((activeNodeSet N P y).card : ℝ) := by
  rw [regObjective_def, sum_validPairs_eq_card_activeNodeSet hy h1]

end BoundsAndObjective

/-! ### Operator value-defining constraints `(19e)--(19x)` -/

section OperatorValueConstraints

variable {nData d : ℕ}

/-- Literal compiled constant and operator value-defining constraints `(19e)--(19x)` from
Appendix A.2 (`eqn:cstub` through `eqn:logdomain`), plus the compatible square constraint for
`.sq` (which holds automatically on box-bounded points whenever `.sq ∉ P`). -/
def SatisfiesLiteralOperatorValueConstrs (N : FullHeapTree) (cLo cUp vLo vUp ε : ℝ)
    (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  -- `(19e)--(19f)` Constant
  (∀ i : Fin nData, ∀ n ∈ N.nodes,
    v i n - c n ≤ (vUp - cLo) * (1 - y n .cst) ∧
    (vLo - cUp) * (1 - y n .cst) ≤ v i n - c n) ∧
  -- `(19g)--(19h)` Addition
  (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
    v i n - (v i (2 * n) + v i (2 * n + 1)) ≤ (vUp - 2 * vLo) * (1 - y n .add) ∧
    (vLo - 2 * vUp) * (1 - y n .add) ≤ v i n - (v i (2 * n) + v i (2 * n + 1))) ∧
  -- `(19i)--(19j)` Subtraction
  (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
    v i n - (v i (2 * n) - v i (2 * n + 1)) ≤ (2 * vUp - vLo) * (1 - y n .sub) ∧
    (2 * vLo - vUp) * (1 - y n .sub) ≤ v i n - (v i (2 * n) - v i (2 * n + 1))) ∧
  -- `(19k)--(19l)` Multiplication
  (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
    v i n - v i (2 * n) * v i (2 * n + 1) ≤
      (vUp - min (vLo ^ 2) (min (vLo * vUp) (vUp ^ 2))) * (1 - y n .mul) ∧
    (vLo - max (vLo ^ 2) (vUp ^ 2)) * (1 - y n .mul) ≤
      v i n - v i (2 * n) * v i (2 * n + 1)) ∧
  -- `(19m)--(19p)` Division + domain bounds
  (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
    v i n * v i (2 * n + 1) - v i (2 * n) ≤
      (max (vLo ^ 2) (vUp ^ 2) - vLo) * (1 - y n .div) ∧
    (min (vLo ^ 2) (min (vLo * vUp) (vUp ^ 2)) - vUp) * (1 - y n .div) ≤
      v i n * v i (2 * n + 1) - v i (2 * n) ∧
    ε * y n .div ≤ (v i (2 * n)) ^ 2 ∧
    ε * y n .div ≤ (v i (2 * n + 1)) ^ 2) ∧
  -- `(19q)--(19s)` Square root + domain bound (literal Appendix A.2 equations)
  (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
    (v i n) ^ 2 - v i (2 * n + 1) ≤ (max (vLo ^ 2) (vUp ^ 2) - vLo) * (1 - y n .sqrt) ∧
    (-vUp) * (1 - y n .sqrt) ≤ (v i n) ^ 2 - v i (2 * n + 1) ∧
    ε - v i (2 * n + 1) ≤ (ε - vLo) * (1 - y n .sqrt)) ∧
  -- `(19t)--(19u)` Exponential
  (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
    v i n - Real.exp (v i (2 * n + 1)) ≤ vUp * (1 - y n .exp) ∧
    (vLo - Real.exp vUp) * (1 - y n .exp) ≤ v i n - Real.exp (v i (2 * n + 1))) ∧
  -- `(19v)--(19x)` Logarithm + domain bound (`exp(vUp) - vLo`)
  (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
    Real.exp (v i n) - v i (2 * n + 1) ≤ (Real.exp vUp - vLo) * (1 - y n .log) ∧
    (-vUp) * (1 - y n .log) ≤ Real.exp (v i n) - v i (2 * n + 1) ∧
    ε - v i (2 * n + 1) ≤ (ε - vLo) * (1 - y n .log)) ∧
  -- Square `(·)^2` operator (`O_pair` in Appendix A.3)
  (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
    v i n - (v i (2 * n + 1)) ^ 2 ≤ vUp * (1 - y n .sq) ∧
    (vLo - max (vLo ^ 2) (vUp ^ 2)) * (1 - y n .sq) ≤ v i n - (v i (2 * n + 1)) ^ 2)

lemma satisfiesLiteralOperatorValueConstrs_def (N : FullHeapTree) (cLo cUp vLo vUp ε : ℝ)
    (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) :
    SatisfiesLiteralOperatorValueConstrs N cLo cUp vLo vUp ε y c v = (
      (∀ i : Fin nData, ∀ n ∈ N.nodes,
        v i n - c n ≤ (vUp - cLo) * (1 - y n .cst) ∧
        (vLo - cUp) * (1 - y n .cst) ≤ v i n - c n) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
        v i n - (v i (2 * n) + v i (2 * n + 1)) ≤ (vUp - 2 * vLo) * (1 - y n .add) ∧
        (vLo - 2 * vUp) * (1 - y n .add) ≤ v i n - (v i (2 * n) + v i (2 * n + 1))) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
        v i n - (v i (2 * n) - v i (2 * n + 1)) ≤ (2 * vUp - vLo) * (1 - y n .sub) ∧
        (2 * vLo - vUp) * (1 - y n .sub) ≤ v i n - (v i (2 * n) - v i (2 * n + 1))) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
        v i n - v i (2 * n) * v i (2 * n + 1) ≤
          (vUp - min (vLo ^ 2) (min (vLo * vUp) (vUp ^ 2))) * (1 - y n .mul) ∧
        (vLo - max (vLo ^ 2) (vUp ^ 2)) * (1 - y n .mul) ≤
          v i n - v i (2 * n) * v i (2 * n + 1)) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
        v i n * v i (2 * n + 1) - v i (2 * n) ≤
          (max (vLo ^ 2) (vUp ^ 2) - vLo) * (1 - y n .div) ∧
        (min (vLo ^ 2) (min (vLo * vUp) (vUp ^ 2)) - vUp) * (1 - y n .div) ≤
          v i n * v i (2 * n + 1) - v i (2 * n) ∧
        ε * y n .div ≤ (v i (2 * n)) ^ 2 ∧
        ε * y n .div ≤ (v i (2 * n + 1)) ^ 2) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
        (v i n) ^ 2 - v i (2 * n + 1) ≤ (max (vLo ^ 2) (vUp ^ 2) - vLo) * (1 - y n .sqrt) ∧
        (-vUp) * (1 - y n .sqrt) ≤ (v i n) ^ 2 - v i (2 * n + 1) ∧
        ε - v i (2 * n + 1) ≤ (ε - vLo) * (1 - y n .sqrt)) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
        v i n - Real.exp (v i (2 * n + 1)) ≤ vUp * (1 - y n .exp) ∧
        (vLo - Real.exp vUp) * (1 - y n .exp) ≤ v i n - Real.exp (v i (2 * n + 1))) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
        Real.exp (v i n) - v i (2 * n + 1) ≤ (Real.exp vUp - vLo) * (1 - y n .log) ∧
        (-vUp) * (1 - y n .log) ≤ Real.exp (v i n) - v i (2 * n + 1) ∧
        ε - v i (2 * n + 1) ≤ (ε - vLo) * (1 - y n .log)) ∧
      (∀ i : Fin nData, ∀ n ∈ N.nonterminals,
        v i n - (v i (2 * n + 1)) ^ 2 ≤ vUp * (1 - y n .sq) ∧
        (vLo - max (vLo ^ 2) (vUp ^ 2)) * (1 - y n .sq) ≤ v i n - (v i (2 * n + 1)) ^ 2)) := rfl

/-- Principal-branch lower bound for `.sqrt` nodes (`0 ≤ v i n` when `y n .sqrt = 1`, relaxing to
`vLo ≤ v i n` when `y n .sqrt = 0`), repairing the negative-root ambiguity of `(19q)--(19s)` when
`vLo < 0`. -/
def SatisfiesPrincipalSqrtBound (N : FullHeapTree) (vLo : ℝ)
    (y : AssignMap d) (v : Fin nData → ℕ → ℝ) : Prop :=
  ∀ i : Fin nData, ∀ n ∈ N.nonterminals, vLo * (1 - y n .sqrt) ≤ v i n

lemma satisfiesPrincipalSqrtBound_iff {N : FullHeapTree} {vLo : ℝ}
    {y : AssignMap d} {v : Fin nData → ℕ → ℝ} :
    SatisfiesPrincipalSqrtBound N vLo y v ↔
      ∀ i : Fin nData, ∀ n ∈ N.nonterminals, vLo * (1 - y n .sqrt) ≤ v i n := Iff.rfl

/-- Repaired operator value-defining constraint system combining `(19e)--(19x)` with the principal
square-root nonnegativity guard `SatisfiesPrincipalSqrtBound`. -/
def SatisfiesOperatorValueConstrs (N : FullHeapTree) (cLo cUp vLo vUp ε : ℝ)
    (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  SatisfiesLiteralOperatorValueConstrs N cLo cUp vLo vUp ε y c v ∧
  SatisfiesPrincipalSqrtBound N vLo y v

lemma satisfiesOperatorValueConstrs_iff {N : FullHeapTree} {cLo cUp vLo vUp ε : ℝ}
    {y : AssignMap d} {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ} :
    SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v ↔
      SatisfiesLiteralOperatorValueConstrs N cLo cUp vLo vUp ε y c v ∧
      SatisfiesPrincipalSqrtBound N vLo y v := Iff.rfl

/-- Source note for `(19v)` (`eqn:logub`): under the paper's assumption `vLo ≤ 0 ≤ vUp`,
the printed bound `Real.exp (vUp - vLo)` dominates `Real.exp vUp - vLo`, so the printed inequality
is a valid (slightly looser) Big-$M$ upper bound. -/
theorem log_ub_typo_dominates {vLo vUp : ℝ} (hlo : vLo ≤ 0) (hup : 0 ≤ vUp) :
    Real.exp vUp - vLo ≤ Real.exp (vUp - vLo) := by
  have h1 : 1 - vLo ≤ Real.exp (-vLo) := by
    have := Real.add_one_le_exp (-vLo)
    linarith
  have h2 : Real.exp vUp * (1 - vLo) ≤ Real.exp vUp * Real.exp (-vLo) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg vUp)
  rw [← Real.exp_add, ← sub_eq_add_neg] at h2
  have h3 : 1 ≤ Real.exp vUp := Real.one_le_exp hup
  have h4 : Real.exp vUp * (-vLo) ≥ 1 * (-vLo) :=
    mul_le_mul_of_nonneg_right h3 (neg_nonneg.mpr hlo)
  nlinarith

end OperatorValueConstraints

/-! ### Paper-level Lemma 2.2 (`lem:multichoice`) over `f : ℝ → ℝ` -/

section Lemma22MultiChoice

/-- Canonical active prefix `{0, ..., k - 1} ⊆ Fin m` corresponding to `[k] ⊆ [m]` in Lemma 2.2. -/
def firstKChoices (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m ↦ i.1 < k)

@[simp] lemma mem_firstKChoices {m k : ℕ} {i : Fin m} :
    i ∈ firstKChoices m k ↔ i.1 < k := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

lemma card_firstKChoices {m k : ℕ} (hkm : k ≤ m) :
    (firstKChoices m k).card = k := by
  have hmap : firstKChoices m k = Finset.univ.map ⟨Fin.castLE hkm, Fin.castLE_injective hkm⟩ := by
    ext ⟨i, hi⟩
    simp only [mem_firstKChoices, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hik ↦ ⟨⟨i, hik⟩, rfl⟩, fun ⟨⟨j, hj⟩, heq⟩ ↦ by cases heq; exact hj⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Lemma 2.2(a) (`lem:multichoice1`)**: for any `1 ≤ k ≤ m`, `w : Fin m → ℝ`, `M : ℝ` with
`∀ i ∈ firstKChoices m k, w i ≤ M`, and any function `f : ℝ → ℝ`, the merged Big-$M$ set `S` and
disjoint Big-$M$ set `T` coincide identically over binary SOS1 vectors `F_B`. -/
theorem lemma_multichoice_binary_eq {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (w : Fin m → ℝ) {M : ℝ} (hM : ∀ i ∈ firstKChoices m k, w i ≤ M) (f : ℝ → ℝ) :
    {p : ℝ × (Fin m → ℝ) | Optimization.IsSos1 p.2 ∧
        Optimization.SatisfiesMultiChoiceBigM (firstKChoices m k) w M (f p.1) p.2} =
      {p : ℝ × (Fin m → ℝ) | Optimization.IsSos1 p.2 ∧
        Optimization.SatisfiesDisjointBigM (firstKChoices m k) w M (f p.1) p.2} := by
  have hKne : (firstKChoices m k).Nonempty := by
    rw [← Finset.card_pos, card_firstKChoices hkm]; omega
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hy
  exact Optimization.satisfiesMultiChoiceBigM_iff_disjoint_of_isSos1 hKne hy hM

/-- **Lemma 2.2(b) inclusion (`⊆` of `lem:multichoice2`)**: holds for all `k ≤ m`, `w_i ≤ M`, and
arbitrary `f : ℝ → ℝ`. -/
theorem lemma_multichoice_relax_subset {m k : ℕ} (w : Fin m → ℝ) {M : ℝ}
    (hM : ∀ i ∈ firstKChoices m k, w i ≤ M) (f : ℝ → ℝ) :
    {p : ℝ × (Fin m → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        Optimization.SatisfiesMultiChoiceBigM (firstKChoices m k) w M (f p.1) p.2} ⊆
      {p : ℝ × (Fin m → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        Optimization.SatisfiesDisjointBigM (firstKChoices m k) w M (f p.1) p.2} :=
  fun _ ⟨hy0, hysum, hm⟩ ↦ ⟨hy0, hysum,
    Optimization.satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg hM (fun i _ ↦ hy0 i) hm⟩

/-- **Lemma 2.2(b) strict tightening (`lem:multichoice2`, repaired)**: whenever `2 ≤ k ≤ m`,
`w_i < M` on `firstKChoices m k`, and `f : ℝ → ℝ` is surjective (e.g., `f = id`), the continuous
relaxation of `S` is a strict subset of the continuous relaxation of `T`. -/
theorem lemma_multichoice_relax_ssubset {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {w : Fin m → ℝ} {M : ℝ} (hM : ∀ i ∈ firstKChoices m k, w i < M)
    {f : ℝ → ℝ} (hf : Function.Surjective f) :
    {p : ℝ × (Fin m → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        Optimization.SatisfiesMultiChoiceBigM (firstKChoices m k) w M (f p.1) p.2} ⊂
      {p : ℝ × (Fin m → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        Optimization.SatisfiesDisjointBigM (firstKChoices m k) w M (f p.1) p.2} := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨lemma_multichoice_relax_subset w (fun i hi ↦ (hM i hi).le) f, fun heq ↦ ?_⟩
  have hKcard : 2 ≤ (firstKChoices m k).card := by rw [card_firstKChoices hkm]; exact hk
  obtain ⟨v, y, hy0, hysum, hdisj, hnot⟩ :=
    Optimization.exists_satisfiesDisjointBigM_not_multiChoiceBigM hKcard hM
  obtain ⟨x, rfl⟩ := hf v
  have hmem : (x, y) ∈ {p : ℝ × (Fin m → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
      Optimization.SatisfiesMultiChoiceBigM (firstKChoices m k) w M (f p.1) p.2} := by
    rw [heq]; exact ⟨hy0, hysum, hdisj⟩
  exact hnot hmem.2.2

/-- **Source erratum counterexample 1 for Lemma 2.2 (`k = 1`)**: for `m = 2, k = 1, w = ![0, 0],
M = 1`, and `f = id`, all hypotheses of `lem:multichoice` hold, yet `S_C = T_C`. -/
theorem lemma_multichoice_k_one_counterexample :
    let w : Fin 2 → ℝ := ![0, 0]
    (∀ i ∈ firstKChoices 2 1, w i < 1) ∧
    {p : ℝ × (Fin 2 → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        Optimization.SatisfiesMultiChoiceBigM (firstKChoices 2 1) w 1 p.1 p.2} =
      {p : ℝ × (Fin 2 → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        Optimization.SatisfiesDisjointBigM (firstKChoices 2 1) w 1 p.1 p.2} := by
  intro w
  have hK : firstKChoices 2 1 = {0} := by
    ext i; fin_cases i <;> simp [firstKChoices]
  refine ⟨fun i hi ↦ by rw [hK, Finset.mem_singleton] at hi; subst hi; norm_num [w], ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, hK,
    Optimization.multiChoiceBigM_singleton_eq_witness 0 w 1 x y]

/-- **Source erratum counterexample 2 for Lemma 2.2 (constant `f`)**: for `m = 2, k = 2,
w = ![1, 2], M = 3`, and `f = fun _ ↦ 0`, `2 ≤ k ≤ m` and `w_i < M` hold, yet `S_C = T_C` because
`f x = 0 ≤ w_i` holds everywhere on the unit simplex. -/
theorem lemma_multichoice_const_f_counterexample :
    let w : Fin 2 → ℝ := ![1, 2]
    let f : ℝ → ℝ := fun _ ↦ 0
    (∀ i ∈ firstKChoices 2 2, w i < 3) ∧
    {p : ℝ × (Fin 2 → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        Optimization.SatisfiesMultiChoiceBigM (firstKChoices 2 2) w 3 (f p.1) p.2} =
      {p : ℝ × (Fin 2 → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
        Optimization.SatisfiesDisjointBigM (firstKChoices 2 2) w 3 (f p.1) p.2} := by
  intro w f
  have hK : firstKChoices 2 2 = {0, 1} := by ext i; fin_cases i <;> simp [firstKChoices]
  refine ⟨fun i _ ↦ by fin_cases i <;> norm_num [w], ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, hK, Optimization.satisfiesMultiChoiceBigM_iff,
    Optimization.satisfiesDisjointBigM_iff, f]
  constructor
  · rintro ⟨hy0, hysum, _⟩
    refine ⟨hy0, hysum, fun i _ ↦ ?_⟩
    have hsum2 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hysum
    have h0 := hy0 0; have h1 := hy0 1
    fin_cases i
    · change 0 ≤ (![1, 2] : Fin 2 → ℝ) 0 * y 0 + 3 * (1 - y 0)
      norm_num; linarith
    · change 0 ≤ (![1, 2] : Fin 2 → ℝ) 1 * y 1 + 3 * (1 - y 1)
      norm_num; linarith
  · rintro ⟨hy0, hysum, _⟩
    refine ⟨hy0, hysum, ?_⟩
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    have hsum2 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hysum
    have h0 := hy0 0; have h1 := hy0 1
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

end Lemma22MultiChoice

end Papers.arxiv_2102_08351
