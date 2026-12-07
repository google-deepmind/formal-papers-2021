module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Luca Ferrarini, Stefano
   Gualandi, Greta Lanzarotto, Ludovico Pernazza, "A SAT Encoding to Compute Aperiodic Tiling
   Rhythmic Canons", arXiv:2112.05249 (v1), https://arxiv.org/abs/2112.05249. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05249.Defs

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT / CNF Encoding of the Aperiodic Tiling Complements Problem

This module formalizes Section 3 of Auricchio, Ferrarini, Gualandi, Lanzarotto, and Pernazza
(`arXiv:2112.05249v1`): the Conjunctive Normal Form (CNF) SAT encoding of the Aperiodic Tiling
Complements Problem for a period `n` and inner voice `A ⊆ ℤ_n`, together with the equivalence and
explicit bijection between satisfying Boolean assignments and aperiodic tiling complements
`B ∈ aperiodicComplements n A`.

## Main declarations

- `Papers.arxiv_2112_05249.SATLit`, `SATClause`, `SATFormula`, `SATAssignment`, `evalLit`,
  `evalClause`, `evalFormula`: propositional CNF syntax and Boolean evaluation semantics.
- `Papers.arxiv_2112_05249.SATVar`: SAT variables `x_i` (`i ∈ ℤ_n`) for rhythm occupancy and
  auxiliary variables `u_{d,i}` (`d ∈ 𝒟_n`, `i ∈ Fin d`) for residue-class constancy modulo `d`.
- `Papers.arxiv_2112_05249.tilingCNF`, `evalFormula_tilingCNF_iff`: the `Exactly-one` CNF
  encoding (Equation (3), ) characterizing tiling rhythmic canons `(A, B)`.
- `Papers.arxiv_2112_05249.aperiodicityCNF`, `c2_upper_limit_idempotent`,
  `evalFormula_aperiodicityCNF_iff`: the Tseitin-style CNF encoding (Equation (9),
  ) characterizing aperiodic rhythms `B ⊆ ℤ_n` and uniquely determining
  the auxiliary variables `u_{d,i}`.
- `Papers.arxiv_2112_05249.aperiodicTilingCNF`, `evalFormula_aperiodicTilingCNF_iff`,
  `satModelEquiv`: the complete SAT formula and equivalence between its satisfying assignments
  and `aperiodicComplements n A`.

## Source correspondence

- Section 3, Equations (2)–(9) (, , , ) of
  `paper_v2.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2112_05249

/-! ### Propositional CNF Syntax and Semantics -/

/-- A propositional literal over a variable type `α`, either positive (`x`) or negative (`¬x`). -/
inductive SATLit.{u} (α : Type u) : Type u
  | pos (v : α)
  | neg (v : α)
  deriving DecidableEq

/-- A disjunctive propositional clause represented as a list of literals. -/
abbrev SATClause (α : Type*) := List (SATLit α)

/-- A Conjunctive Normal Form (CNF) propositional formula represented as a list of clauses. -/
abbrev SATFormula (α : Type*) := List (SATClause α)

/-- A Boolean truth assignment on propositional variables `α`. -/
abbrev SATAssignment (α : Type*) := α → Bool

/-- Evaluate a propositional literal under a Boolean truth assignment. -/
def evalLit {α : Type*} (asn : SATAssignment α) : SATLit α → Bool
  | .pos v => asn v
  | .neg v => !(asn v)

@[simp]
theorem evalLit_pos {α : Type*} (asn : SATAssignment α) (v : α) :
    evalLit asn (.pos v) = asn v := rfl

@[simp]
theorem evalLit_neg {α : Type*} (asn : SATAssignment α) (v : α) :
    evalLit asn (.neg v) = !(asn v) := rfl

/-- Evaluate a disjunctive clause under a Boolean truth assignment (`true` iff some literal in the
clause evaluates to `true`). -/
def evalClause {α : Type*} (asn : SATAssignment α) (c : SATClause α) : Bool :=
  c.any (evalLit asn)

theorem evalClause_def {α : Type*} (asn : SATAssignment α) (c : SATClause α) :
    evalClause asn c = c.any (evalLit asn) := rfl

@[simp]
theorem evalClause_iff {α : Type*} {asn : SATAssignment α} {c : SATClause α} :
    evalClause asn c = true ↔ ∃ l ∈ c, evalLit asn l = true :=
  List.any_eq_true

@[simp]
theorem evalClause_nil {α : Type*} (asn : SATAssignment α) :
    evalClause asn [] = false := rfl

@[simp]
theorem evalClause_cons {α : Type*} (asn : SATAssignment α) (l : SATLit α) (c : SATClause α) :
    evalClause asn (l :: c) = (evalLit asn l || evalClause asn c) := rfl

/-- Evaluate a CNF formula under a Boolean truth assignment (`true` iff every clause evaluates to
`true`). -/
def evalFormula {α : Type*} (asn : SATAssignment α) (φ : SATFormula α) : Bool :=
  φ.all (evalClause asn)

theorem evalFormula_def {α : Type*} (asn : SATAssignment α) (φ : SATFormula α) :
    evalFormula asn φ = φ.all (evalClause asn) := rfl

@[simp]
theorem evalFormula_iff {α : Type*} {asn : SATAssignment α} {φ : SATFormula α} :
    evalFormula asn φ = true ↔ ∀ c ∈ φ, evalClause asn c = true :=
  List.all_eq_true

@[simp]
theorem evalFormula_append {α : Type*} (asn : SATAssignment α) (φ₁ φ₂ : SATFormula α) :
    evalFormula asn (φ₁ ++ φ₂) = (evalFormula asn φ₁ && evalFormula asn φ₂) :=
  List.all_append

/-! ### SAT Variables, Rhythm Support, and Canonical Assignment -/

/-- The Boolean variables of the SAT encoding in Section 3 of `arXiv:2112.05249v1`:
- `x i` (`i ∈ ℤ_n`) indicates whether `i ∈ B`;
- `u d hd i` (`d ∈ 𝒟_n`, `i ∈ Fin d`) is the auxiliary variable `u_{d,i}` indicating whether `B`
  is constant on the residue class `{i + k * d | 0 ≤ k < n / d}` modulo `d`. -/
inductive SATVar (n : ℕ) : Type
  | x (i : ZMod n)
  | u (d : ℕ) (hd : d ∈ maximalDivisors n) (i : Fin d)
  deriving DecidableEq

/-- The rhythm `B ⊆ ℤ_n` encoded by the `x`-variables of a truth assignment. -/
def satSupport {n : ℕ} [NeZero n] (asn : SATAssignment (SATVar n)) : Rhythm n :=
  Finset.univ.filter fun i ↦ asn (.x i) = true

theorem satSupport_def {n : ℕ} [NeZero n] (asn : SATAssignment (SATVar n)) :
    satSupport asn = Finset.univ.filter fun i ↦ asn (.x i) = true := rfl

@[simp]
theorem mem_satSupport {n : ℕ} [NeZero n] {asn : SATAssignment (SATVar n)} {i : ZMod n} :
    i ∈ satSupport asn ↔ asn (.x i) = true := by
  simp [satSupport]

theorem not_mem_satSupport {n : ℕ} [NeZero n] {asn : SATAssignment (SATVar n)} {i : ZMod n} :
    i ∉ satSupport asn ↔ asn (.x i) = false := by
  simp [satSupport]

/-- The canonical Boolean truth assignment associated to a rhythm `B ⊆ ℤ_n`, setting `x_i` to
`i ∈ B` and `u_{d,i}` to the truth value of constancy of `B` on the residue class `i + k * d`. -/
def canonicalSATAssignment (n : ℕ) (B : Rhythm n) : SATAssignment (SATVar n)
  | .x i => decide (i ∈ B)
  | .u d _ i =>
      decide ((∀ k < n / d, ((i.1 + k * d : ℕ) : ZMod n) ∈ B) ∨
        (∀ k < n / d, ((i.1 + k * d : ℕ) : ZMod n) ∉ B))

@[simp]
theorem canonicalSATAssignment_x (n : ℕ) (B : Rhythm n) (i : ZMod n) :
    canonicalSATAssignment n B (.x i) = decide (i ∈ B) := rfl

@[simp]
theorem canonicalSATAssignment_u (n : ℕ) (B : Rhythm n) (d : ℕ) (hd : d ∈ maximalDivisors n)
    (i : Fin d) :
    canonicalSATAssignment n B (.u d hd i) =
      decide ((∀ k < n / d, ((i.1 + k * d : ℕ) : ZMod n) ∈ B) ∨
        (∀ k < n / d, ((i.1 + k * d : ℕ) : ZMod n) ∉ B)) := rfl

@[simp]
theorem satSupport_canonicalSATAssignment (n : ℕ) [NeZero n] (B : Rhythm n) :
    satSupport (canonicalSATAssignment n B) = B := by
  ext i
  simp

/-! ### Tiling CNF Encoding (Section 3, Equation (3)) -/

/-- The `At-least-one` clause `⋁_{j ∈ A} x_{i - j}` for index `i ∈ ℤ_n` in Equation (3),
corresponding to `n - (j - i) ≡ i - j (mod n)`. -/
noncomputable def tilingAtLeastOneClause (n : ℕ) (A : Rhythm n) (i : ZMod n) :
    SATClause (SATVar n) :=
  A.toList.map fun j ↦ SATLit.pos (.x (i - j))

theorem tilingAtLeastOneClause_def (n : ℕ) (A : Rhythm n) (i : ZMod n) :
    tilingAtLeastOneClause n A i = A.toList.map fun j ↦ SATLit.pos (.x (i - j)) := rfl

/-- The pairwise `At-most-one` clauses `¬x_{i - k} ∨ ¬x_{i - l}` for `k, l ∈ A`, `k ≠ l`, and
`i ∈ ℤ_n` in Equation (3). -/
noncomputable def tilingAtMostOneClauses (n : ℕ) (A : Rhythm n) (i : ZMod n) :
    SATFormula (SATVar n) :=
  A.toList.flatMap fun k ↦
    A.toList.flatMap fun l ↦
      if k ≠ l then [[SATLit.neg (.x (i - k)), SATLit.neg (.x (i - l))]] else []

theorem tilingAtMostOneClauses_def (n : ℕ) (A : Rhythm n) (i : ZMod n) :
    tilingAtMostOneClauses n A i =
      A.toList.flatMap fun k ↦
        A.toList.flatMap fun l ↦
          if k ≠ l then [[SATLit.neg (.x (i - k)), SATLit.neg (.x (i - l))]] else [] := rfl

/-- The complete tiling CNF formula of Equation (3), imposing the
`Exactly-one` condition on `{x_{i - j} | j ∈ A}` for every `i ∈ ℤ_n`. -/
noncomputable def tilingCNF (n : ℕ) [NeZero n] (A : Rhythm n) : SATFormula (SATVar n) :=
  (Finset.univ : Finset (ZMod n)).toList.flatMap fun i ↦
    tilingAtLeastOneClause n A i :: tilingAtMostOneClauses n A i

theorem tilingCNF_def (n : ℕ) [NeZero n] (A : Rhythm n) :
    tilingCNF n A =
      (Finset.univ : Finset (ZMod n)).toList.flatMap fun i ↦
        tilingAtLeastOneClause n A i :: tilingAtMostOneClauses n A i := rfl

private lemma evalClause_tilingAtLeastOne_iff {n : ℕ} [NeZero n]
    {asn : SATAssignment (SATVar n)} {A : Rhythm n} {i : ZMod n} :
    evalClause asn (tilingAtLeastOneClause n A i) = true ↔
      ∃ a ∈ A, ∃ b ∈ satSupport asn, a + b = i := by
  simp only [tilingAtLeastOneClause, evalClause_iff, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hl⟩
    refine ⟨j, hj, i - j, mem_satSupport.mpr hl, add_sub_cancel j i⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨SATLit.pos (.x (a + b - a)), ⟨a, ha, rfl⟩, ?_⟩
    simpa [add_sub_cancel_left] using mem_satSupport.mp hb

private lemma evalFormula_tilingAtMostOne_iff {n : ℕ} [NeZero n]
    {asn : SATAssignment (SATVar n)} {A : Rhythm n} {i : ZMod n} :
    evalFormula asn (tilingAtMostOneClauses n A i) = true ↔
      ∀ a₁ ∈ A, ∀ b₁ ∈ satSupport asn, ∀ a₂ ∈ A, ∀ b₂ ∈ satSupport asn,
        a₁ + b₁ = i → a₂ + b₂ = i → a₁ = a₂ ∧ b₁ = b₂ := by
  simp only [tilingAtMostOneClauses, evalFormula_iff, List.mem_flatMap, Finset.mem_toList]
  constructor
  · intro h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h1 h2
    have hb1_eq : b₁ = i - a₁ := eq_sub_of_add_eq' h1
    have hb2_eq : b₂ = i - a₂ := eq_sub_of_add_eq' h2
    have ha_eq : a₁ = a₂ := by
      by_contra hne
      have hc := h [SATLit.neg (.x (i - a₁)), SATLit.neg (.x (i - a₂))]
        ⟨a₁, ha₁, a₂, ha₂, by simp [hne]⟩
      simp only [evalClause_cons, evalLit_neg, evalClause_nil, Bool.or_false,
        Bool.or_eq_true, Bool.not_eq_true'] at hc
      have hx1 : asn (.x (i - a₁)) = true := mem_satSupport.mp (hb1_eq ▸ hb₁)
      have hx2 : asn (.x (i - a₂)) = true := mem_satSupport.mp (hb2_eq ▸ hb₂)
      rcases hc with hfalse | hfalse <;> simp_all
    exact ⟨ha_eq, by rw [hb1_eq, hb2_eq, ha_eq]⟩
  · intro h c ⟨k, hk, l, hl, hc⟩
    split_ifs at hc with hne
    · simp only [List.mem_singleton] at hc
      subst hc
      simp only [evalClause_cons, evalLit_neg, evalClause_nil, Bool.or_false,
        Bool.or_eq_true, Bool.not_eq_true']
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1, h2⟩
      have hx1 : asn (.x (i - k)) = true := Bool.eq_true_of_not_eq_false h1
      have hx2 : asn (.x (i - l)) = true := Bool.eq_true_of_not_eq_false h2
      have heq := h k hk (i - k) (mem_satSupport.mpr hx1) l hl (i - l) (mem_satSupport.mpr hx2)
        (add_sub_cancel k i) (add_sub_cancel l i)
      exact hne heq.1
    · simp at hc

/-- Equivalence between satisfying the tiling CNF `tilingCNF n A` (Equation (3)) and forming a
tiling rhythmic canon `(A, satSupport asn)` of period `n`. -/
theorem evalFormula_tilingCNF_iff (n : ℕ) [NeZero n] (A : Rhythm n)
    (asn : SATAssignment (SATVar n)) :
    evalFormula asn (tilingCNF n A) = true ↔ IsTilingRhythmicCanon n A (satSupport asn) := by
  rw [isTilingRhythmicCanon_iff, Function.bijective_iff_existsUnique]
  simp only [tilingCNF, evalFormula_iff, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_cons]
  constructor
  · intro h i
    have hlo : evalClause asn (tilingAtLeastOneClause n A i) = true :=
      h _ ⟨i, Or.inl rfl⟩
    have hmo : evalFormula asn (tilingAtMostOneClauses n A i) = true :=
      evalFormula_iff.mpr fun c hc ↦ h c ⟨i, Or.inr hc⟩
    rcases evalClause_tilingAtLeastOne_iff.mp hlo with ⟨a, ha, b, hb, hab⟩
    have hun := evalFormula_tilingAtMostOne_iff.mp hmo
    refine ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab'
    obtain ⟨ha_eq, hb_eq⟩ := hun a' ha' b' hb' a ha b hb hab' hab
    exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hb_eq)
  · intro hbij c ⟨i, hc⟩
    rcases hc with rfl | hc
    · rcases hbij i with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩
      exact evalClause_tilingAtLeastOne_iff.mpr ⟨a, ha, b, hb, hab⟩
    · refine evalFormula_iff.mp (evalFormula_tilingAtMostOne_iff.mpr ?_) c hc
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h1 h2
      rcases hbij i with ⟨_, _, huniq⟩
      have hp1 := huniq ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ h1
      have hp2 := huniq ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h2
      have hp := hp1.trans hp2.symm
      exact ⟨congrArg Subtype.val (Prod.mk.inj hp).1, congrArg Subtype.val (Prod.mk.inj hp).2⟩

/-! ### Aperiodicity CNF Encoding (Section 3, Equation (9)) -/

/-- Idempotency of the upper index `n / d` in the paper's formula `C_2` (Section 3, line 455):
since `i + (n / d) * d ≡ i (mod n)` whenever `d ∣ n` and `n ≠ 0`, extending the conjunction range
from `k < n / d` to `k ≤ n / d` preserves truth values identically. -/
theorem c2_upper_limit_idempotent {n d : ℕ} [NeZero n] (hdvd : d ∣ n)
    (asn : SATAssignment (SATVar n)) (i : ℕ) :
    ((∀ k < n / d, asn (.x ((i + k * d : ℕ) : ZMod n)) = true) ∨
      (∀ k < n / d, asn (.x ((i + k * d : ℕ) : ZMod n)) = false)) ↔
    ((∀ k ≤ n / d, asn (.x ((i + k * d : ℕ) : ZMod n)) = true) ∨
      (∀ k ≤ n / d, asn (.x ((i + k * d : ℕ) : ZMod n)) = false)) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (NeZero.pos n)
  have hnd0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdvd) hd0
  have hwrap : ((i + n / d * d : ℕ) : ZMod n) = ((i + 0 * d : ℕ) : ZMod n) := by
    have hmul : n / d * d = n := Nat.div_mul_cancel hdvd
    simp [hmul]
  constructor
  · rintro (hall | hnone)
    · left
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact hall k hlt
      · rw [hwrap]
        exact hall 0 hnd0
    · right
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact hnone k hlt
      · rw [hwrap]
        exact hnone 0 hnd0
  · rintro (hall | hnone)
    · left
      exact fun k hk ↦ hall k (Nat.le_of_lt hk)
    · right
      exact fun k hk ↦ hnone k (Nat.le_of_lt hk)

/-- The CNF clause `(⋁_{k=0}^{n/d - 1} ¬x_{i + kd}) ∨ u_{d,i}`, encoding
`(⋀_{k=0}^{n/d - 1} x_{i + kd}) → u_{d,i}` in `(¬C_2 ∨ u_{d,i})`. -/
def aperiodicAllTrueImpUClause (n : ℕ) (d : ℕ) (hd : d ∈ maximalDivisors n) (i : Fin d) :
    SATClause (SATVar n) :=
  [SATLit.pos (.u d hd i)] ++
    (List.range (n / d)).map fun k ↦ SATLit.neg (.x ((i.1 + k * d : ℕ) : ZMod n))

/-- The CNF clause `(⋁_{k=0}^{n/d - 1} x_{i + kd}) ∨ u_{d,i}`, encoding
`(⋀_{k=0}^{n/d - 1} ¬x_{i + kd}) → u_{d,i}` in `(¬C_2 ∨ u_{d,i})`. -/
def aperiodicAllFalseImpUClause (n : ℕ) (d : ℕ) (hd : d ∈ maximalDivisors n) (i : Fin d) :
    SATClause (SATVar n) :=
  [SATLit.pos (.u d hd i)] ++
    (List.range (n / d)).map fun k ↦ SATLit.pos (.x ((i.1 + k * d : ℕ) : ZMod n))

/-- The pairwise CNF clauses `¬u_{d,i} ∨ x_{i + k₁ d} ∨ ¬x_{i + k₂ d}` for `k₁, k₂ < n / d`,
encoding `u_{d,i} → C_2` in `(C_2 ∨ ¬u_{d,i})`. -/
def aperiodicUImpConstClauses (n : ℕ) (d : ℕ) (hd : d ∈ maximalDivisors n) (i : Fin d) :
    SATFormula (SATVar n) :=
  (List.range (n / d)).flatMap fun k₁ ↦
    (List.range (n / d)).map fun k₂ ↦
      [SATLit.neg (.u d hd i),
        SATLit.pos (.x ((i.1 + k₁ * d : ℕ) : ZMod n)),
        SATLit.neg (.x ((i.1 + k₂ * d : ℕ) : ZMod n))]

/-- The CNF clause `⋁_{l=0}^{d-1} ¬u_{d,l}`, forbidding `B` from being periodic modulo `d`. -/
def aperiodicNotAllUClause (n : ℕ) (d : ℕ) (hd : d ∈ maximalDivisors n) : SATClause (SATVar n) :=
  (List.finRange d).map fun l ↦ SATLit.neg (.u d hd l)

/-- The CNF clauses enforcing the equivalence `u_{d,i} ↔ C_2` for a fixed `d ∈ 𝒟_n` and
`i ∈ Fin d` in Equation (9). -/
def aperiodicResClassClauses (n : ℕ) (d : ℕ) (hd : d ∈ maximalDivisors n) (i : Fin d) :
    SATFormula (SATVar n) :=
  [aperiodicAllTrueImpUClause n d hd i, aperiodicAllFalseImpUClause n d hd i] ++
    aperiodicUImpConstClauses n d hd i

/-- The complete aperiodicity CNF formula of Equation (9) across all
maximal proper divisors `d ∈ 𝒟_n`. -/
noncomputable def aperiodicityCNF (n : ℕ) : SATFormula (SATVar n) :=
  (maximalDivisors n).attach.toList.flatMap fun d ↦
    aperiodicNotAllUClause n d.1 d.2 ::
      (List.finRange d.1).flatMap fun i ↦ aperiodicResClassClauses n d.1 d.2 i

theorem aperiodicityCNF_def (n : ℕ) :
    aperiodicityCNF n =
      (maximalDivisors n).attach.toList.flatMap fun d ↦
        aperiodicNotAllUClause n d.1 d.2 ::
          (List.finRange d.1).flatMap fun i ↦ aperiodicResClassClauses n d.1 d.2 i := rfl

private lemma evalClause_aperiodicAllTrueImpU_iff {n d : ℕ} {hd : d ∈ maximalDivisors n}
    {i : Fin d} {asn : SATAssignment (SATVar n)} :
    evalClause asn (aperiodicAllTrueImpUClause n d hd i) = true ↔
      ((∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = true) → asn (.u d hd i) = true) := by
  simp only [aperiodicAllTrueImpUClause, List.singleton_append, evalClause_cons, evalLit_pos,
    evalClause_iff, List.mem_map, List.mem_range, Bool.or_eq_true]
  constructor
  · intro h hall
    rcases h with hu | ⟨_, ⟨k, hk, rfl⟩, hneg⟩
    · exact hu
    · simp only [evalLit_neg, Bool.not_eq_true'] at hneg
      have htrue := hall k hk
      rw [htrue] at hneg
      cases hneg
  · intro himp
    by_cases hall : ∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = true
    · exact Or.inl (himp hall)
    · push Not at hall
      rcases hall with ⟨k, hk, hne⟩
      right
      refine ⟨SATLit.neg (.x ((i.1 + k * d : ℕ) : ZMod n)), ⟨k, hk, rfl⟩, ?_⟩
      simp only [evalLit_neg, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr hne

private lemma evalClause_aperiodicAllFalseImpU_iff {n d : ℕ} {hd : d ∈ maximalDivisors n}
    {i : Fin d} {asn : SATAssignment (SATVar n)} :
    evalClause asn (aperiodicAllFalseImpUClause n d hd i) = true ↔
      ((∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = false) → asn (.u d hd i) = true) := by
  simp only [aperiodicAllFalseImpUClause, List.singleton_append, evalClause_cons, evalLit_pos,
    evalClause_iff, List.mem_map, List.mem_range, Bool.or_eq_true]
  constructor
  · intro h hnone
    rcases h with hu | ⟨_, ⟨k, hk, rfl⟩, hpos⟩
    · exact hu
    · simp only [evalLit_pos] at hpos
      have hfalse := hnone k hk
      rw [hfalse] at hpos
      cases hpos
  · intro himp
    by_cases hnone : ∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = false
    · exact Or.inl (himp hnone)
    · push Not at hnone
      rcases hnone with ⟨k, hk, hne⟩
      right
      refine ⟨SATLit.pos (.x ((i.1 + k * d : ℕ) : ZMod n)), ⟨k, hk, rfl⟩, ?_⟩
      simp only [evalLit_pos]
      exact Bool.eq_true_of_not_eq_false hne

private lemma evalFormula_aperiodicUImpConst_iff {n d : ℕ} {hd : d ∈ maximalDivisors n}
    {i : Fin d} {asn : SATAssignment (SATVar n)} :
    evalFormula asn (aperiodicUImpConstClauses n d hd i) = true ↔
      (asn (.u d hd i) = true →
        (∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = true) ∨
          (∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = false)) := by
  simp only [aperiodicUImpConstClauses, evalFormula_iff, List.mem_flatMap, List.mem_map,
    List.mem_range]
  constructor
  · intro h hu
    by_cases hall : ∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = true
    · exact Or.inl hall
    · right
      push Not at hall
      rcases hall with ⟨k₁, hk₁, hne1⟩
      intro k₂ hk₂
      have hc := h _ ⟨k₁, hk₁, k₂, hk₂, rfl⟩
      simp only [evalClause_cons, evalLit_neg, evalLit_pos, evalClause_nil, Bool.or_false,
        Bool.or_eq_true, Bool.not_eq_true'] at hc
      rcases hc with hu_false | hpos1 | hneg2
      · rw [hu] at hu_false
        cases hu_false
      · exact False.elim (hne1 hpos1)
      · exact hneg2
  · intro himp c ⟨k₁, hk₁, k₂, hk₂, hc⟩
    subst hc
    simp only [evalClause_cons, evalLit_neg, evalLit_pos, evalClause_nil, Bool.or_false,
      Bool.or_eq_true, Bool.not_eq_true']
    cases hu : asn (.u d hd i)
    · exact Or.inl rfl
    · rcases himp hu with hall | hnone
      · exact Or.inr (Or.inl (hall k₁ hk₁))
      · exact Or.inr (Or.inr (hnone k₂ hk₂))

private lemma evalFormula_aperiodicResClass_iff {n d : ℕ} {hd : d ∈ maximalDivisors n}
    {i : Fin d} {asn : SATAssignment (SATVar n)} :
    evalFormula asn (aperiodicResClassClauses n d hd i) = true ↔
      asn (.u d hd i) =
        decide ((∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = true) ∨
          (∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = false)) := by
  simp only [aperiodicResClassClauses, evalFormula_append, Bool.and_eq_true]
  simp only [evalFormula_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  rw [evalClause_aperiodicAllTrueImpU_iff, evalClause_aperiodicAllFalseImpU_iff,
    ← evalFormula_iff, evalFormula_aperiodicUImpConst_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hc2 : (∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = true) ∨
        (∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = false)
    · simp only [hc2, decide_true]
      rcases hc2 with hall | hnone
      · exact h1 hall
      · exact h2 hnone
    · simp only [hc2, decide_false]
      cases hu : asn (.u d hd i)
      · rfl
      · exact False.elim (hc2 (h3 hu))
  · intro heq
    refine ⟨⟨fun hall ↦ ?_, fun hnone ↦ ?_⟩, fun hu ↦ ?_⟩
    · rw [heq, decide_eq_true_iff]
      exact Or.inl hall
    · rw [heq, decide_eq_true_iff]
      exact Or.inr hnone
    · rw [heq, decide_eq_true_iff] at hu
      exact hu

private lemma evalClause_aperiodicNotAllU_iff {n d : ℕ} {hd : d ∈ maximalDivisors n}
    {asn : SATAssignment (SATVar n)} :
    evalClause asn (aperiodicNotAllUClause n d hd) = true ↔
      ∃ i : Fin d, asn (.u d hd i) = false := by
  simp [aperiodicNotAllUClause]

/-- Equivalence between satisfying the aperiodicity CNF `aperiodicityCNF n` (Equation (9)) and
having an aperiodic support rhythm `satSupport asn` together with exact values for all
auxiliary variables `u_{d,i}`. -/
theorem evalFormula_aperiodicityCNF_iff (n : ℕ) [NeZero n]
    (asn : SATAssignment (SATVar n)) :
    evalFormula asn (aperiodicityCNF n) = true ↔
      IsAperiodicRhythm n (satSupport asn) ∧
        ∀ d (hd : d ∈ maximalDivisors n) (i : Fin d),
          asn (.u d hd i) =
            decide ((∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = true) ∨
              (∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = false)) := by
  rw [isAperiodicRhythm_def, Finset.isAperiodicSet_zmod_iff_forall_maximalDivisors]
  simp only [aperiodicityCNF, evalFormula_iff, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_attach, true_and, Subtype.exists, List.mem_cons, List.mem_finRange]
  constructor
  · intro h
    have hu_all : ∀ d (hd : d ∈ maximalDivisors n) (i : Fin d),
        asn (.u d hd i) =
          decide ((∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = true) ∨
            (∀ k < n / d, asn (.x ((i.1 + k * d : ℕ) : ZMod n)) = false)) := by
      intro d hd i
      refine evalFormula_aperiodicResClass_iff.mp (evalFormula_iff.mpr fun c hc ↦ ?_)
      exact h c ⟨d, hd, Or.inr ⟨i, hc⟩⟩
    refine ⟨fun d hd ↦ ?_, hu_all⟩
    have hd0 : 0 < d := Nat.pos_of_mem_maximalDivisors hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_maximalDivisors hd
    rw [ne_eq, Finset.isPeriodicAt_natCast_iff_coset_const hd0 hdvd]
    push Not
    have hnotall : evalClause asn (aperiodicNotAllUClause n d hd) = true :=
      h _ ⟨d, hd, Or.inl rfl⟩
    rcases evalClause_aperiodicNotAllU_iff.mp hnotall with ⟨i, hi_false⟩
    rw [hu_all d hd i, decide_eq_false_iff_not] at hi_false
    push Not at hi_false
    rcases hi_false with ⟨⟨k₁, hk₁, hne1⟩, ⟨k₂, hk₂, hne2⟩⟩
    refine ⟨i.1, i.2, ⟨k₁, hk₁, ?_⟩, ⟨k₂, hk₂, ?_⟩⟩
    · rw [mem_satSupport]
      exact hne1
    · rw [mem_satSupport]
      exact Bool.eq_true_of_not_eq_false hne2
  · rintro ⟨haper, hu_all⟩ c ⟨d, hd, hc⟩
    rcases hc with rfl | ⟨i, hc⟩
    · refine evalClause_aperiodicNotAllU_iff.mpr ?_
      have hd0 : 0 < d := Nat.pos_of_mem_maximalDivisors hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_maximalDivisors hd
      have hnotper := haper d hd
      rw [ne_eq, Finset.isPeriodicAt_natCast_iff_coset_const hd0 hdvd] at hnotper
      push Not at hnotper
      rcases hnotper with ⟨i, hi, ⟨k₁, hk₁, hnot1⟩, ⟨k₂, hk₂, hmem2⟩⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [hu_all d hd ⟨i, hi⟩, decide_eq_false_iff_not]
      push Not
      refine ⟨⟨k₁, hk₁, ?_⟩, ⟨k₂, hk₂, ?_⟩⟩
      · simpa [mem_satSupport] using hnot1
      · simpa [mem_satSupport] using hmem2
    · exact evalFormula_iff.mp (evalFormula_aperiodicResClass_iff.mpr (hu_all d hd i)) c hc

/-! ### Complete SAT Encoding and Bijection with Aperiodic Complements -/

/-- The complete SAT / CNF encoding of the Aperiodic Tiling Complements Problem for `(n, A)`
(Section 3, joining Equations (3) and (9)). -/
noncomputable def aperiodicTilingCNF (n : ℕ) [NeZero n] (A : Rhythm n) : SATFormula (SATVar n) :=
  tilingCNF n A ++ aperiodicityCNF n

theorem aperiodicTilingCNF_def (n : ℕ) [NeZero n] (A : Rhythm n) :
    aperiodicTilingCNF n A = tilingCNF n A ++ aperiodicityCNF n := rfl

/-- Fundamental soundness and completeness theorem for the SAT encoding: a Boolean truth
assignment satisfies `aperiodicTilingCNF n A` if and only if its `x`-support belongs to
`aperiodicComplements n A` and the assignment coincides with `canonicalSATAssignment`. -/
theorem evalFormula_aperiodicTilingCNF_iff (n : ℕ) [NeZero n] (A : Rhythm n)
    (asn : SATAssignment (SATVar n)) :
    evalFormula asn (aperiodicTilingCNF n A) = true ↔
      satSupport asn ∈ aperiodicComplements n A ∧
        asn = canonicalSATAssignment n (satSupport asn) := by
  rw [aperiodicTilingCNF_def, evalFormula_append, Bool.and_eq_true,
    evalFormula_tilingCNF_iff, evalFormula_aperiodicityCNF_iff, mem_aperiodicComplements]
  constructor
  · rintro ⟨htil, haper, hu_all⟩
    refine ⟨⟨htil, haper⟩, ?_⟩
    funext v
    cases v with
    | x i =>
      simp
    | u d hd i =>
      rw [hu_all d hd i, canonicalSATAssignment_u]
      simp [mem_satSupport]
  · rintro ⟨⟨htil, haper⟩, hasgn⟩
    refine ⟨htil, haper, fun d hd i ↦ ?_⟩
    conv_lhs => rw [hasgn]
    rw [canonicalSATAssignment_u]
    simp [mem_satSupport]

/-- Explicit bijection between satisfying Boolean assignments of `aperiodicTilingCNF n A` and
solutions `B ∈ aperiodicComplements n A` of the Aperiodic Tiling Complements Problem. -/
def satModelEquiv (n : ℕ) [NeZero n] (A : Rhythm n) :
    {asn : SATAssignment (SATVar n) // evalFormula asn (aperiodicTilingCNF n A) = true} ≃
      aperiodicComplements n A where
  toFun p :=
    ⟨satSupport p.1, ((evalFormula_aperiodicTilingCNF_iff n A p.1).mp p.2).1⟩
  invFun B :=
    ⟨canonicalSATAssignment n B.1,
      (evalFormula_aperiodicTilingCNF_iff n A (canonicalSATAssignment n B.1)).mpr
        ⟨by simp, by simp⟩⟩
  left_inv p :=
    Subtype.ext ((evalFormula_aperiodicTilingCNF_iff n A p.1).mp p.2).2.symm
  right_inv B :=
    Subtype.ext (satSupport_canonicalSATAssignment n B.1)

@[simp]
theorem satModelEquiv_apply (n : ℕ) [NeZero n] (A : Rhythm n)
    (p : {asn : SATAssignment (SATVar n) // evalFormula asn (aperiodicTilingCNF n A) = true}) :
    (satModelEquiv n A p : Rhythm n) = satSupport p.1 := rfl

@[simp]
theorem satModelEquiv_symm_apply (n : ℕ) [NeZero n] (A : Rhythm n)
    (B : aperiodicComplements n A) :
    ((satModelEquiv n A).symm B : SATAssignment (SATVar n)) =
      canonicalSATAssignment n B.1 := rfl

end Papers.arxiv_2112_05249
