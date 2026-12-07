module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See Papers/arxiv_2105_14537/README.md for full attribution. -/

public import Papers.arxiv_2105_14537.FareyTree

import Mathlib.Tactic

/-!
# Alternating Run-Length Words and Shifted Continued Fractions

Formalization of the alternating run-length word representation in $\mathrm{SL}_2(\mathbb{N})$
((3.6)) and the shifted continued fraction correspondence on $\underline{\mathbb{Q}}^+$
((3.8)--(3.9)) of Shai Haran, *Meditations on the Farey Fractal*
(`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.RunLengthWord`, `Papers.arxiv_2105_14537.RunLengthWord.length`,
  `Papers.arxiv_2105_14537.RunLengthWord.signBool`,
  `Papers.arxiv_2105_14537.RunLengthWord.signInt`,
  `Papers.arxiv_2105_14537.RunLengthWord.toSL2Nat`,
  `Papers.arxiv_2105_14537.runLengthWordEquivSL2Nat`,
  `Papers.arxiv_2105_14537.runLengthWordEquivPosRatPair`: alternating run-length words $(a_0,
  [a_1, \dots, a_\ell])$ with $a_0 \ge 0$ and $a_i \ge 1$, parity sign $\delta = (-1)^\ell$, matrix
  evaluation $g_\delta^{a_\ell} \cdots g_-^{a_1} g_+^{a_0}$, and bijections with
  $\mathrm{SL}_2(\mathbb{N})$ and $\underline{\mathbb{Q}}^+$.
- `Papers.arxiv_2105_14537.evalShiftedCF`, `Papers.arxiv_2105_14537.evalShiftedCF_pos`,
  `Papers.arxiv_2105_14537.toRat_runLengthWordEquivPosRatPair`,
  `Papers.arxiv_2105_14537.evalShiftedCF_injective_on_runLengthWord`: shifted continued fraction
  $\ldbrack a_0, \dots, a_\ell \rdbrack$ ending in $a_\ell + 1$, positivity, rational evaluation
  identity $y / x = \ldbrack a_0, \dots, a_\ell \rdbrack$, and injectivity on `RunLengthWord`.
- `Papers.arxiv_2105_14537.PosRatPair.cfWord`, `Papers.arxiv_2105_14537.PosRatPair.cfSignBool`,
  `Papers.arxiv_2105_14537.PosRatPair.cfSign`: continued-fraction word and parity sign $\delta(v)
  = (-1)^\ell$ of $v \in \underline{\mathbb{Q}}^+$.

## Source correspondence

- Equation (3.6): `Papers.arxiv_2105_14537.RunLengthWord`,
  `Papers.arxiv_2105_14537.RunLengthWord.length`,
  `Papers.arxiv_2105_14537.RunLengthWord.signBool`,
  `Papers.arxiv_2105_14537.RunLengthWord.signInt`,
  `Papers.arxiv_2105_14537.RunLengthWord.toSL2Nat`,
  `Papers.arxiv_2105_14537.runLengthWordEquivSL2Nat`.
- Equation (3.8): `Papers.arxiv_2105_14537.runLengthWordEquivPosRatPair`,
  `Papers.arxiv_2105_14537.toRat_runLengthWordEquivPosRatPair`.
- Equation (3.9): `Papers.arxiv_2105_14537.evalShiftedCF`,
  `Papers.arxiv_2105_14537.evalShiftedCF_pos`,
  `Papers.arxiv_2105_14537.evalShiftedCF_injective_on_runLengthWord`,
  `Papers.arxiv_2105_14537.PosRatPair.cfWord`, `Papers.arxiv_2105_14537.PosRatPair.cfSignBool`,
  `Papers.arxiv_2105_14537.PosRatPair.cfSign`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: Alternating Run-Length Words in $\mathrm{SL}_2(\mathbb{N})$ -/

/-- Generator selector sending `false` ($\delta = +$) to `gPlus` and `true` ($\delta = -$) to
`gMinus`. -/
def genOfBool (b : Bool) : SL2Nat := if b then gMinus else gPlus

lemma genOfBool_def (b : Bool) : genOfBool b = if b then gMinus else gPlus := by rfl
@[simp, grind =] lemma genOfBool_false : genOfBool false = gPlus := by rfl
@[simp, grind =] lemma genOfBool_true : genOfBool true = gMinus := by rfl

@[simp, grind =] lemma starInv_genOfBool (b : Bool) :
    SL2Nat.starInv (genOfBool b) = genOfBool (!b) := by cases b <;> simp

/-- Recursive evaluation $g_\delta^{a_\ell} \cdots g_+^{a_2} g_-^{a_1} g_+^{a_0} \in
\mathrm{SL}_2(\mathbb{N})$ of an initial exponent $a_0 \in \mathbb{N}$ and alternating tail
$[a_1, \dots, a_\ell]$. -/
def evalRunLengthSL2 : ℕ → List ℕ → SL2Nat
  | a₀, [] => gPlus ^ a₀
  | a₀, a₁ :: rest => SL2Nat.starInv (evalRunLengthSL2 a₁ rest) * gPlus ^ a₀

@[simp, grind =] lemma evalRunLengthSL2_nil (a₀ : ℕ) :
    evalRunLengthSL2 a₀ [] = gPlus ^ a₀ := by rfl

@[simp, grind =] lemma evalRunLengthSL2_cons (a₀ a₁ : ℕ) (rest : List ℕ) :
    evalRunLengthSL2 a₀ (a₁ :: rest) =
      SL2Nat.starInv (evalRunLengthSL2 a₁ rest) * gPlus ^ a₀ := by rfl

lemma evalRunLengthSL2_succ_right (a₀ : ℕ) (tail : List ℕ) :
    evalRunLengthSL2 (a₀ + 1) tail = evalRunLengthSL2 a₀ tail * gPlus := by
  cases tail with
  | nil => simp [pow_succ]
  | cons a₁ rest => simp [pow_succ, mul_assoc]

/-- Appending a final run length $a$ multiplies on the left by $g_\delta^a$ where
$\delta = (-1)^{\mathrm{length}(\mathrm{init}) + 1}$. -/
theorem evalRunLengthSL2_append_singleton (a₀ : ℕ) (init : List ℕ) (a : ℕ) :
    evalRunLengthSL2 a₀ (init ++ [a]) =
      genOfBool ((init.length + 1) % 2 == 1) ^ a * evalRunLengthSL2 a₀ init := by
  induction init generalizing a₀ with
  | nil => simp
  | cons a₁ rest ih =>
    simp only [List.cons_append, evalRunLengthSL2_cons, ih a₁, map_mul, map_pow,
      starInv_genOfBool, List.length_cons, mul_assoc]
    congr 3
    have hmod : (rest.length + 1 + 1) % 2 = rest.length % 2 := Nat.add_mod_right rest.length 2
    have hmod1 : (rest.length + 1) % 2 = (rest.length % 2 + 1) % 2 := by omega
    rw [hmod, hmod1]
    rcases Nat.mod_two_eq_zero_or_one rest.length with h | h <;> simp [h]

/-- An alternating run-length word $(a_0, [a_1, \dots, a_\ell])$ with $a_0 \ge 0$ and
$a_i \ge 1$ for $1 \le i \le \ell$, parameterizing elements of $\mathrm{SL}_2(\mathbb{N})$ and
shifted continued fractions on $\underline{\mathbb{Q}}^+$. -/
@[ext]
structure RunLengthWord where
  /-- Rightmost exponent $a_0 \ge 0$ on $g_+^{a_0}$. -/
  a₀ : ℕ
  /-- Alternating positive exponents $[a_1, \dots, a_\ell]$ with $a_i \ge 1$. -/
  tail : List ℕ
  /-- Positivity $1 \le a$ for every exponent in `tail`. -/
  tail_pos : ∀ a ∈ tail, 1 ≤ a
  deriving DecidableEq

namespace RunLengthWord

/-- The empty run-length word $(0, [])$ representing the identity matrix $1 \in
\mathrm{SL}_2(\mathbb{N})$ and root $\underline{1} = (1, 1) \in \underline{\mathbb{Q}}^+$. -/
def zero : RunLengthWord := ⟨0, [], by simp⟩

lemma zero_def : zero = ⟨0, [], by simp⟩ := by rfl
@[simp, grind =] lemma zero_a₀ : zero.a₀ = 0 := by rfl
@[simp, grind =] lemma zero_tail : zero.tail = [] := by rfl

/-- Default `Inhabited` instance on `RunLengthWord` given by `RunLengthWord.zero`. -/
instance instInhabited : Inhabited RunLengthWord := ⟨zero⟩

/-- Tail length $\ell$ of a run-length word $(a_0, [a_1, \dots, a_\ell])$. -/
def length (w : RunLengthWord) : ℕ := w.tail.length

lemma length_def (w : RunLengthWord) : w.length = w.tail.length := by rfl
@[simp, grind =] lemma length_mk (a₀ : ℕ) (tail : List ℕ) (h : ∀ a ∈ tail, 1 ≤ a) :
    (⟨a₀, tail, h⟩ : RunLengthWord).length = tail.length := by rfl
@[simp, grind =] lemma length_zero : zero.length = 0 := by rfl

lemma length_eq_zero_iff {w : RunLengthWord} : w.length = 0 ↔ w.tail = [] := by
  rw [length_def, List.length_eq_zero_iff]

/-- Boolean parity sign of a run-length word: `false` when $\ell$ is even ($\delta = +$) and
`true` when $\ell$ is odd ($\delta = -$). -/
def signBool (w : RunLengthWord) : Bool := w.length % 2 == 1

lemma signBool_def (w : RunLengthWord) : w.signBool = (w.length % 2 == 1) := by rfl
@[simp, grind =] lemma signBool_zero : zero.signBool = false := by rfl
@[simp, grind =] lemma signBool_of_tail_nil (a₀ : ℕ) :
    (⟨a₀, [], by simp⟩ : RunLengthWord).signBool = false := by rfl

/-- Multiplicative parity sign $\delta(w) = (-1)^\ell \in \{-1, 1\} \subseteq \mathbb{Z}$. -/
def signInt (w : RunLengthWord) : ℤ := (-1) ^ w.length

lemma signInt_def (w : RunLengthWord) : w.signInt = (-1) ^ w.length := by rfl
@[simp, grind =] lemma signInt_zero : zero.signInt = 1 := by rfl

lemma signInt_eq_ite_signBool (w : RunLengthWord) :
    w.signInt = if w.signBool then -1 else 1 := by
  rw [signInt_def, signBool_def]
  rcases Nat.even_or_odd' w.length with ⟨k, hk | hk⟩
  · simp [hk]
  · simp [hk, pow_add, pow_mul]

/-- Matrix evaluation $g_\delta^{a_\ell} \cdots g_+^{a_2} g_-^{a_1} g_+^{a_0} \in
\mathrm{SL}_2(\mathbb{N})$ of a run-length word. -/
def toSL2Nat (w : RunLengthWord) : SL2Nat := evalRunLengthSL2 w.a₀ w.tail

lemma toSL2Nat_def (w : RunLengthWord) : w.toSL2Nat = evalRunLengthSL2 w.a₀ w.tail := by rfl
@[simp, grind =] lemma toSL2Nat_zero : zero.toSL2Nat = 1 := by rfl
@[simp, grind =] lemma toSL2Nat_mk_nil (a₀ : ℕ) :
    (⟨a₀, [], by simp⟩ : RunLengthWord).toSL2Nat = gPlus ^ a₀ := by rfl

/-- Prepending a single generator `genOfBool b` on the left of a run-length word. -/
def prependGen (b : Bool) (w : RunLengthWord) : RunLengthWord :=
  if h : w.tail = [] then
    if b then
      ⟨w.a₀, [1], by simp⟩
    else
      ⟨w.a₀ + 1, [], by simp⟩
  else
    if b == w.signBool then
      ⟨w.a₀, w.tail.dropLast ++ [w.tail.getLast h + 1], by
        intro a ha
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact w.tail_pos a (List.dropLast_subset _ ha)
        · omega⟩
    else
      ⟨w.a₀, w.tail ++ [1], by
        intro a ha
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact w.tail_pos a ha
        · exact le_rfl⟩

@[simp, grind =] lemma prependGen_a₀ (b : Bool) (w : RunLengthWord) :
    (w.prependGen b).a₀ = if w.tail = [] ∧ b = false then w.a₀ + 1 else w.a₀ := by
  unfold prependGen
  split_ifs with hnil hb hbs <;> cases b <;> simp_all

lemma prependGen_tail (b : Bool) (w : RunLengthWord) :
    (w.prependGen b).tail =
      if h : w.tail = [] then
        if b then [1] else []
      else if b == w.signBool then
        w.tail.dropLast ++ [w.tail.getLast h + 1]
      else
        w.tail ++ [1] := by
  unfold prependGen
  split_ifs <;> rfl

@[simp, grind =] lemma toSL2Nat_prependGen (b : Bool) (w : RunLengthWord) :
    (w.prependGen b).toSL2Nat = genOfBool b * w.toSL2Nat := by
  rw [toSL2Nat_def, toSL2Nat_def, prependGen_a₀, prependGen_tail]
  by_cases hnil : w.tail = []
  · cases b
    · simp [hnil, pow_succ']
    · simp [hnil]
  · simp only [hnil, false_and, ↓reduceIte, ↓reduceDIte]
    by_cases hbs : (b == w.signBool) = true
    · simp only [hbs, ↓reduceIte]
      have hbs' : b = w.signBool := by simpa using hbs
      subst hbs'
      have hlen : w.tail.dropLast.length + 1 = w.tail.length := by
        rw [List.length_dropLast]
        exact Nat.sub_add_cancel (List.length_pos_iff.mpr hnil)
      have hsplit : w.tail.dropLast ++ [w.tail.getLast hnil] = w.tail :=
        List.dropLast_append_getLast hnil
      rw [evalRunLengthSL2_append_singleton]
      conv_rhs => rw [← hsplit, evalRunLengthSL2_append_singleton]
      rw [hlen, ← length_def, ← signBool_def, pow_succ', mul_assoc]
    · simp only [hbs, Bool.false_eq_true, ↓reduceIte, evalRunLengthSL2_append_singleton]
      have hbs' : (!w.signBool) = b := by cases b <;> cases hsb : w.signBool <;> simp_all
      have hpar : ((w.tail.length + 1) % 2 == 1) = b := by
        rw [← hbs', signBool_def, length_def]
        have hmod : (w.tail.length + 1) % 2 = (w.tail.length % 2 + 1) % 2 := by omega
        rw [hmod]
        rcases Nat.mod_two_eq_zero_or_one w.tail.length with h | h <;> simp [h]
      rw [hpar, pow_one]

@[simp, grind =] lemma signBool_prependGen (b : Bool) (w : RunLengthWord) :
    (w.prependGen b).signBool = b := by
  rw [signBool_def, length_def, prependGen_tail]
  by_cases hnil : w.tail = []
  · cases b <;> simp [hnil]
  · simp only [hnil, ↓reduceDIte]
    by_cases hbs : (b == w.signBool) = true
    · have hbs' : b = w.signBool := by simpa using hbs
      subst hbs'
      have hlen : w.tail.length - 1 + 1 = w.tail.length :=
        Nat.sub_add_cancel (List.length_pos_iff.mpr hnil)
      simp [signBool_def, length_def, hlen]
    · simp only [hbs, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
      have hbs' : (!w.signBool) = b := by cases b <;> cases hsb : w.signBool <;> simp_all
      rw [← hbs', signBool_def, length_def]
      have hmod : (w.tail.length + 1) % 2 = (w.tail.length % 2 + 1) % 2 := by omega
      rw [hmod]
      rcases Nat.mod_two_eq_zero_or_one w.tail.length with h | h <;> simp [h]

lemma prependGen_ne_zero (b : Bool) (w : RunLengthWord) : w.prependGen b ≠ zero := by
  intro h
  have h1 := congrArg a₀ h
  have h2 := congrArg tail h
  rw [prependGen_a₀, zero_a₀] at h1
  rw [prependGen_tail, zero_tail] at h2
  by_cases hnil : w.tail = []
  · cases b <;> simp [hnil] at h1 h2
  · simp only [hnil, ↓reduceDIte] at h2
    split_ifs at h2 <;> simp at h2

/-- Stripping one leftmost generator from a run-length word (fixing `RunLengthWord.zero`). -/
def dropLeft (w : RunLengthWord) : RunLengthWord :=
  if h : w.tail = [] then
    ⟨w.a₀ - 1, [], by simp⟩
  else
    let last := w.tail.getLast h
    if hlast : 1 < last then
      ⟨w.a₀, w.tail.dropLast ++ [last - 1], by
        intro a ha
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact w.tail_pos a (List.dropLast_subset _ ha)
        · omega⟩
    else
      ⟨w.a₀, w.tail.dropLast, fun a ha ↦ w.tail_pos a (List.dropLast_subset _ ha)⟩

@[simp, grind =] lemma dropLeft_a₀ (w : RunLengthWord) :
    w.dropLeft.a₀ = if w.tail = [] then w.a₀ - 1 else w.a₀ := by
  unfold dropLeft; dsimp; split_ifs <;> rfl

lemma dropLeft_tail (w : RunLengthWord) :
    w.dropLeft.tail =
      if h : w.tail = [] then
        []
      else if 1 < w.tail.getLast h then
        w.tail.dropLast ++ [w.tail.getLast h - 1]
      else
        w.tail.dropLast := by
  unfold dropLeft; dsimp; split_ifs <;> rfl

@[simp, grind =] lemma dropLeft_zero : zero.dropLeft = zero := by rfl

@[simp, grind =] lemma dropLeft_prependGen (b : Bool) (w : RunLengthWord) :
    (w.prependGen b).dropLeft = w := by
  refine RunLengthWord.ext ?_ ?_
  · rw [dropLeft_a₀, prependGen_a₀, prependGen_tail]
    by_cases hnil : w.tail = []
    · cases b <;> simp [hnil]
    · simp only [hnil, false_and, ↓reduceIte, ↓reduceDIte]
      by_cases hbs : (b == w.signBool) = true <;> simp [hbs]
  · rw [dropLeft_tail]
    have hp := prependGen_tail b w
    by_cases hnil : w.tail = []
    · cases b
      · have ht : (w.prependGen false).tail = [] := by simp [hp, hnil]
        simp [ht, hnil]
      · have ht : (w.prependGen true).tail = [1] := by simp [hp, hnil]
        simp [ht, hnil]
    · by_cases hbs : (b == w.signBool) = true
      · have ht : (w.prependGen b).tail = w.tail.dropLast ++ [w.tail.getLast hnil + 1] := by
          simp [hp, hnil, hbs]
        have hne : (w.prependGen b).tail ≠ [] := by simp [ht]
        have hgt : 1 < (w.prependGen b).tail.getLast hne := by
          simp only [ht, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast_singleton]
          exact Nat.lt_add_of_pos_left (w.tail_pos _ (List.getLast_mem hnil))
        simp only [hne, ↓reduceDIte, hgt, ↓reduceIte]
        simp only [ht, List.dropLast_concat,
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          Nat.add_sub_cancel]
        exact List.dropLast_append_getLast hnil
      · have ht : (w.prependGen b).tail = w.tail ++ [1] := by simp [hp, hnil, hbs]
        simp [ht]

lemma prependGen_signBool_dropLeft {w : RunLengthWord} (hw : w ≠ zero) :
    w.dropLeft.prependGen w.signBool = w := by
  refine RunLengthWord.ext ?_ ?_
  · rw [prependGen_a₀, dropLeft_a₀, dropLeft_tail]
    by_cases hnil : w.tail = []
    · have ha₀ : 1 ≤ w.a₀ := by
        by_contra h0
        apply hw
        refine RunLengthWord.ext ?_ ?_ <;> simp [hnil, show w.a₀ = 0 by omega]
      have hsb : w.signBool = false := by simp [signBool_def, length_def, hnil]
      simp [hnil, hsb, Nat.sub_add_cancel ha₀]
    · simp only [hnil, ↓reduceDIte, ↓reduceIte]
      by_cases hgt : 1 < w.tail.getLast hnil
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        by_cases hdnil : w.tail.dropLast = []
        · have heq1 : w.tail.getLast hnil = 1 := by
            have := w.tail_pos _ (List.getLast_mem hnil); omega
          have hsplit := List.dropLast_append_getLast hnil
          rw [hdnil, List.nil_append, heq1] at hsplit
          have hsb1 : w.signBool = true := by simp [signBool_def, length_def, ← hsplit]
          simp [hdnil, hsb1]
        · simp [hdnil]
  · rw [prependGen_tail]
    by_cases hnil : w.tail = []
    · have hsb : w.signBool = false := by simp [signBool_def, length_def, hnil]
      have hdt : w.dropLeft.tail = [] := by simp [dropLeft_tail, hnil]
      simp [hdt, hnil, hsb]
    · have hpos : 1 ≤ w.tail.getLast hnil := w.tail_pos _ (List.getLast_mem hnil)
      have hlen : w.tail.length - 1 + 1 = w.tail.length :=
        Nat.sub_add_cancel (List.length_pos_iff.mpr hnil)
      by_cases hgt : 1 < w.tail.getLast hnil
      · have hdt : w.dropLeft.tail = w.tail.dropLast ++ [w.tail.getLast hnil - 1] := by
          simp [dropLeft_tail, hnil, hgt]
        have hdne : w.dropLeft.tail ≠ [] := by simp [hdt]
        have hsb_eq : (w.signBool == w.dropLeft.signBool) = true := by
          simp [signBool_def, length_def, hdt, hlen]
        simp only [hdne, ↓reduceDIte, hsb_eq, ↓reduceIte]
        simp only [hdt, List.dropLast_concat,
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          Nat.sub_add_cancel hpos]
        exact List.dropLast_append_getLast hnil
      · have heq1 : w.tail.getLast hnil = 1 := by omega
        have hdt : w.dropLeft.tail = w.tail.dropLast := by simp [dropLeft_tail, hnil, hgt]
        by_cases hdnil : w.dropLeft.tail = []
        · have hdl0 : w.tail.dropLast = [] := by rwa [← hdt]
          have hsplit := List.dropLast_append_getLast hnil
          rw [hdl0, List.nil_append, heq1] at hsplit
          have hsb1 : w.signBool = true := by simp [signBool_def, length_def, ← hsplit]
          simp only [hdnil, ↓reduceDIte, hsb1, ↓reduceIte]
          exact hsplit
        · have hsb_ne : (w.signBool == w.dropLeft.signBool) = false := by
            simp only [signBool_def, length_def, hdt, List.length_dropLast]
            rw [← hlen]
            have hmod : (w.tail.length - 1 + 1) % 2 = ((w.tail.length - 1) % 2 + 1) % 2 := by omega
            rw [hmod]
            rcases Nat.mod_two_eq_zero_or_one (w.tail.length - 1) with h | h <;> simp [h]
          simp only [hdnil, ↓reduceDIte, hsb_ne, Bool.false_eq_true, ↓reduceIte]
          rw [hdt]
          have hsplit := List.dropLast_append_getLast hnil
          rwa [heq1] at hsplit

theorem toSL2Nat_eq_genOfBool_mul_dropLeft {w : RunLengthWord} (hw : w ≠ zero) :
    w.toSL2Nat = genOfBool w.signBool * w.dropLeft.toSL2Nat := by
  conv_lhs => rw [← prependGen_signBool_dropLeft hw, toSL2Nat_prependGen]

end RunLengthWord

/-! ### Part 2: Shifted Continued Fractions and Bijections -/

/-- Shifted continued fraction evaluation
$\ldbrack a_0, \dots, a_\ell \rdbrack = a_0 + \cfrac{1}{a_1 + \cdots + \cfrac{1}{a_\ell + 1}}
\in \mathbb{Q}$. -/
def evalShiftedCF : ℕ → List ℕ → ℚ
  | a₀, [] => (a₀ : ℚ) + 1
  | a₀, a₁ :: rest => (a₀ : ℚ) + (evalShiftedCF a₁ rest)⁻¹

@[simp, grind =] lemma evalShiftedCF_nil (a₀ : ℕ) :
    evalShiftedCF a₀ [] = (a₀ : ℚ) + 1 := by rfl

@[simp, grind =] lemma evalShiftedCF_cons (a₀ a₁ : ℕ) (rest : List ℕ) :
    evalShiftedCF a₀ (a₁ :: rest) = (a₀ : ℚ) + (evalShiftedCF a₁ rest)⁻¹ := by rfl

/-- Strict positivity $0 < \ldbrack a_0, \dots, a_\ell \rdbrack$ for all natural entries. -/
theorem evalShiftedCF_pos (a₀ : ℕ) (tail : List ℕ) : 0 < evalShiftedCF a₀ tail := by
  induction tail generalizing a₀ with
  | nil => exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg a₀) one_pos
  | cons a₁ rest ih =>
    rw [evalShiftedCF_cons]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg a₀) (inv_pos.mpr (ih a₁))

/-- When $1 \le a_0$, $\ldbrack a_0, \dots, a_\ell \rdbrack > 1$. -/
theorem one_lt_evalShiftedCF {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (tail : List ℕ) :
    1 < evalShiftedCF a₀ tail := by
  have ha₀' : (1 : ℚ) ≤ (a₀ : ℚ) := by exact_mod_cast ha₀
  cases tail with
  | nil => rw [evalShiftedCF_nil]; linarith
  | cons a₁ rest =>
    rw [evalShiftedCF_cons]
    have hinv : 0 < (evalShiftedCF a₁ rest)⁻¹ := inv_pos.mpr (evalShiftedCF_pos a₁ rest)
    linarith

private lemma toRat_act_gPlus_pow (u : PosRatPair) (a : ℕ) :
    (u.act (gPlus ^ a)).toRat = (a : ℚ) + u.toRat := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, PosRatPair.act_mul]
    set z := u.act (gPlus ^ a)
    have hzx : (z.act gPlus).x = z.x := by
      apply Int.ofNat_inj.mp; simp
    have hzy : (z.act gPlus).y = z.x + z.y := by
      apply Int.ofNat_inj.mp; simp
    have hzx_ne : (z.x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.x_pos.ne'
    rw [PosRatPair.toRat_def, hzx, hzy]
    push_cast
    rw [add_div, div_self hzx_ne, ← PosRatPair.toRat_def, ih]
    ring

private lemma toRat_one_act_evalRunLengthSL2 (a₀ : ℕ) (tail : List ℕ) :
    (PosRatPair.one.act (evalRunLengthSL2 a₀ tail)).toRat = evalShiftedCF a₀ tail := by
  induction tail generalizing a₀ with
  | nil => simp [toRat_act_gPlus_pow]
  | cons a₁ rest ih =>
    rw [evalRunLengthSL2_cons, PosRatPair.act_mul, toRat_act_gPlus_pow]
    set u := PosRatPair.one.act (evalRunLengthSL2 a₁ rest)
    have hu_sl : evalRunLengthSL2 a₁ rest = u.toSL2Nat := (PosRatPair.toSL2Nat_one_act _).symm
    have hstar : PosRatPair.one.act (SL2Nat.starInv (evalRunLengthSL2 a₁ rest)) = u.starInv := by
      rw [hu_sl, PosRatPair.starInv_def, sl2NatEquivPosRatPair_apply]
    rw [hstar, PosRatPair.toRat_starInv, ih a₁, evalShiftedCF_cons]

/-- Injectivity of shifted continued fraction evaluation on valid run-length words. -/
theorem evalShiftedCF_injective_on_runLengthWord {w₁ w₂ : RunLengthWord}
    (h : evalShiftedCF w₁.a₀ w₁.tail = evalShiftedCF w₂.a₀ w₂.tail) : w₁ = w₂ := by
  have aux : ∀ (l₁ : List ℕ) (a₀ : ℕ) (l₂ : List ℕ) (b₀ : ℕ),
      (∀ a ∈ l₁, 1 ≤ a) → (∀ b ∈ l₂, 1 ≤ b) →
      evalShiftedCF a₀ l₁ = evalShiftedCF b₀ l₂ → a₀ = b₀ ∧ l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro a₀ l₂ b₀ _ hl₂ heq
      cases l₂ with
      | nil =>
        simp only [evalShiftedCF_nil, add_left_inj, Nat.cast_inj] at heq
        exact ⟨heq, rfl⟩
      | cons b₁ rest₂ =>
        exfalso
        rw [evalShiftedCF_nil, evalShiftedCF_cons] at heq
        have hb₁ : 1 < evalShiftedCF b₁ rest₂ :=
          one_lt_evalShiftedCF (hl₂ b₁ List.mem_cons_self) rest₂
        have hpos : 0 < (evalShiftedCF b₁ rest₂)⁻¹ := inv_pos.mpr (by linarith)
        have hlt1 : (evalShiftedCF b₁ rest₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb₁
        have hlo : (b₀ : ℚ) < ((a₀ + 1 : ℕ) : ℚ) := by push_cast; linarith
        have hhi : ((a₀ + 1 : ℕ) : ℚ) < ((b₀ + 1 : ℕ) : ℚ) := by push_cast; linarith
        have hloN : b₀ < a₀ + 1 := Nat.cast_lt.mp hlo
        have hhiN : a₀ + 1 < b₀ + 1 := Nat.cast_lt.mp hhi
        omega
    | cons a₁ rest₁ ih =>
      intro a₀ l₂ b₀ hl₁ hl₂ heq
      cases l₂ with
      | nil =>
        exfalso
        rw [evalShiftedCF_cons, evalShiftedCF_nil] at heq
        have ha₁ : 1 < evalShiftedCF a₁ rest₁ :=
          one_lt_evalShiftedCF (hl₁ a₁ List.mem_cons_self) rest₁
        have hpos : 0 < (evalShiftedCF a₁ rest₁)⁻¹ := inv_pos.mpr (by linarith)
        have hlt1 : (evalShiftedCF a₁ rest₁)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha₁
        have hlo : (a₀ : ℚ) < ((b₀ + 1 : ℕ) : ℚ) := by push_cast; linarith
        have hhi : ((b₀ + 1 : ℕ) : ℚ) < ((a₀ + 1 : ℕ) : ℚ) := by push_cast; linarith
        have hloN : a₀ < b₀ + 1 := Nat.cast_lt.mp hlo
        have hhiN : b₀ + 1 < a₀ + 1 := Nat.cast_lt.mp hhi
        omega
      | cons b₁ rest₂ =>
        rw [evalShiftedCF_cons, evalShiftedCF_cons] at heq
        have ha₁ : 1 < evalShiftedCF a₁ rest₁ :=
          one_lt_evalShiftedCF (hl₁ a₁ List.mem_cons_self) rest₁
        have hb₁ : 1 < evalShiftedCF b₁ rest₂ :=
          one_lt_evalShiftedCF (hl₂ b₁ List.mem_cons_self) rest₂
        have hapos : 0 < (evalShiftedCF a₁ rest₁)⁻¹ := inv_pos.mpr (by linarith)
        have halt1 : (evalShiftedCF a₁ rest₁)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha₁
        have hbpos : 0 < (evalShiftedCF b₁ rest₂)⁻¹ := inv_pos.mpr (by linarith)
        have hblt1 : (evalShiftedCF b₁ rest₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb₁
        have hab1 : (a₀ : ℚ) < ((b₀ + 1 : ℕ) : ℚ) := by push_cast; linarith
        have hba1 : (b₀ : ℚ) < ((a₀ + 1 : ℕ) : ℚ) := by push_cast; linarith
        have ha₀b₀ : a₀ = b₀ := by
          have := Nat.cast_lt.mp hab1; have := Nat.cast_lt.mp hba1; omega
        subst ha₀b₀
        have hinv : evalShiftedCF a₁ rest₁ = evalShiftedCF b₁ rest₂ :=
          inv_inj.mp (add_left_cancel heq)
        obtain ⟨rfl, rfl⟩ := ih a₁ rest₂ b₁
          (fun a ha ↦ hl₁ a (List.mem_cons_of_mem _ ha))
          (fun b hb ↦ hl₂ b (List.mem_cons_of_mem _ hb)) hinv
        exact ⟨rfl, rfl⟩
  obtain ⟨ha, ht⟩ := aux w₁.tail w₁.a₀ w₂.tail w₂.a₀ w₁.tail_pos w₂.tail_pos h
  exact RunLengthWord.ext ha ht

lemma RunLengthWord.toSL2Nat_injective : Function.Injective RunLengthWord.toSL2Nat := by
  intro w₁ w₂ h
  apply evalShiftedCF_injective_on_runLengthWord
  rw [← toRat_one_act_evalRunLengthSL2, ← toRat_one_act_evalRunLengthSL2,
    ← RunLengthWord.toSL2Nat_def, ← RunLengthWord.toSL2Nat_def, h]

private def sl2EntrySum (g : SL2Nat) : ℕ :=
  (g.1.1 0 0 + g.1.1 0 1 + g.1.1 1 0 + g.1.1 1 1).toNat

private def divRightGPlus (g : SL2Nat) (hab : g.1.1 0 0 ≤ g.1.1 0 1)
    (hcd : g.1.1 1 0 ≤ g.1.1 1 1) : SL2Nat :=
  SL2Nat.mkOfEntries (g.1.1 0 0) (g.1.1 0 1 - g.1.1 0 0) (g.1.1 1 0) (g.1.1 1 1 - g.1.1 1 0)
    (g.nonneg 0 0) (sub_nonneg.mpr hab) (g.nonneg 1 0) (sub_nonneg.mpr hcd)
    (by linear_combination g.det_eq_one)

private def divRightGMinus (g : SL2Nat) (hba : g.1.1 0 1 ≤ g.1.1 0 0)
    (hdc : g.1.1 1 1 ≤ g.1.1 1 0) : SL2Nat :=
  SL2Nat.mkOfEntries (g.1.1 0 0 - g.1.1 0 1) (g.1.1 0 1) (g.1.1 1 0 - g.1.1 1 1) (g.1.1 1 1)
    (sub_nonneg.mpr hba) (g.nonneg 0 1) (sub_nonneg.mpr hdc) (g.nonneg 1 1)
    (by linear_combination g.det_eq_one)

/-- Computable inverse `SL2Nat → RunLengthWord` extracting the alternating run-length word of a
matrix in $\mathrm{SL}_2(\mathbb{N})$. -/
def RunLengthWord.ofSL2Nat (g : SL2Nat) : RunLengthWord :=
  if hg : g = 1 then
    RunLengthWord.zero
  else if hab : g.1.1 0 0 ≤ g.1.1 0 1 then
    have hcd : g.1.1 1 0 ≤ g.1.1 1 1 := by
      have := g.nonneg 0 1; have := g.nonneg 1 1; have hdet := g.det_eq_one
      by_contra hdc
      have := mul_le_mul hab (by omega : g.1.1 1 1 ≤ g.1.1 1 0) (g.nonneg 1 1) (g.nonneg 0 1)
      linarith
    have hdec : sl2EntrySum (divRightGPlus g hab hcd) < sl2EntrySum g := by
      have := g.nonneg 0 0; have := g.nonneg 0 1; have := g.nonneg 1 0; have := g.nonneg 1 1
      have hdet := g.det_eq_one
      have hac : 0 < g.1.1 0 0 + g.1.1 1 0 := by
        by_contra h0
        rw [show g.1.1 0 0 = 0 by omega, show g.1.1 1 0 = 0 by omega] at hdet
        norm_num at hdet
      simp only [sl2EntrySum, divRightGPlus, SL2Nat.mkOfEntries_00, SL2Nat.mkOfEntries_01,
        SL2Nat.mkOfEntries_10, SL2Nat.mkOfEntries_11]
      omega
    let w := RunLengthWord.ofSL2Nat (divRightGPlus g hab hcd)
    ⟨w.a₀ + 1, w.tail, w.tail_pos⟩
  else
    have hba : g.1.1 0 1 < g.1.1 0 0 := not_le.mp hab
    have hdc : g.1.1 1 1 ≤ g.1.1 1 0 := by
      have hb := g.nonneg 0 1; have hc := g.nonneg 1 0; have hd := g.nonneg 1 1
      have hdet := g.det_eq_one
      by_contra hcd
      rcases eq_or_lt_of_le hb with hb0 | hbpos
      · rcases eq_or_lt_of_le hc with hc0 | hcpos
        · rw [← hb0, ← hc0, zero_mul, sub_zero] at hdet
          have ha1 : g.1.1 0 0 = 1 := by
            have := g.nonneg 0 0
            rcases lt_trichotomy (g.1.1 0 0) 1 with h0 | h1 | h2
            · rw [show g.1.1 0 0 = 0 by omega, zero_mul] at hdet; norm_num at hdet
            · exact h1
            · nlinarith
          have hd1 : g.1.1 1 1 = 1 := by rw [ha1, one_mul] at hdet; exact hdet
          exact hg (by ext i j; fin_cases i <;> fin_cases j <;> simp [← hb0, ← hc0, ha1, hd1])
        · have : g.1.1 0 1 * g.1.1 1 0 = 0 := by rw [← hb0, zero_mul]
          nlinarith
      · have : 1 ≤ g.1.1 0 1 * (g.1.1 1 1 - g.1.1 1 0) := by nlinarith
        have : 1 ≤ (g.1.1 0 0 - g.1.1 0 1) * g.1.1 1 1 := by nlinarith
        linarith
    have hdec : sl2EntrySum (SL2Nat.starInv (divRightGMinus g hba.le hdc)) < sl2EntrySum g := by
      have := g.nonneg 0 0; have := g.nonneg 0 1; have := g.nonneg 1 0; have := g.nonneg 1 1
      have hdet := g.det_eq_one
      have hbd : 0 < g.1.1 0 1 + g.1.1 1 1 := by
        by_contra h0
        rw [show g.1.1 0 1 = 0 by omega, show g.1.1 1 1 = 0 by omega] at hdet
        norm_num at hdet
      change ((g.1.1 1 1 + (g.1.1 1 0 - g.1.1 1 1) + g.1.1 0 1 +
        (g.1.1 0 0 - g.1.1 0 1)).toNat) < sl2EntrySum g
      simp only [sl2EntrySum]
      omega
    let w := RunLengthWord.ofSL2Nat (SL2Nat.starInv (divRightGMinus g hba.le hdc))
    ⟨0, (w.a₀ + 1) :: w.tail, by
      intro a ha
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha
      · omega
      · exact w.tail_pos a ha⟩
termination_by sl2EntrySum g

lemma RunLengthWord.toSL2Nat_ofSL2Nat (g : SL2Nat) :
    (RunLengthWord.ofSL2Nat g).toSL2Nat = g := by
  have aux : ∀ n : ℕ, ∀ g : SL2Nat, sl2EntrySum g ≤ n →
      (RunLengthWord.ofSL2Nat g).toSL2Nat = g := by
    intro n
    induction n with
    | zero =>
      intro g hn
      exfalso
      have := g.nonneg 0 0; have := g.nonneg 0 1; have := g.nonneg 1 0; have := g.nonneg 1 1
      have hdet := g.det_eq_one
      have ha0 : g.1.1 0 0 = 0 := by simp only [sl2EntrySum] at hn; omega
      rw [ha0, zero_mul, zero_sub] at hdet
      nlinarith
    | succ n ih =>
      intro g hn
      unfold RunLengthWord.ofSL2Nat
      split_ifs with hg hab
      · simp [hg]
      · have hcd : g.1.1 1 0 ≤ g.1.1 1 1 := by
          by_contra hdc
          have := mul_le_mul hab (by omega : g.1.1 1 1 ≤ g.1.1 1 0) (g.nonneg 1 1) (g.nonneg 0 1)
          linarith [g.det_eq_one]
        have hlt : sl2EntrySum (divRightGPlus g hab hcd) ≤ n := by
          have := g.nonneg 0 0; have := g.nonneg 0 1; have := g.nonneg 1 0; have := g.nonneg 1 1
          have hdet := g.det_eq_one
          have hac : 0 < g.1.1 0 0 + g.1.1 1 0 := by
            by_contra h0
            rw [show g.1.1 0 0 = 0 by omega, show g.1.1 1 0 = 0 by omega] at hdet
            norm_num at hdet
          simp only [sl2EntrySum, divRightGPlus, SL2Nat.mkOfEntries_00, SL2Nat.mkOfEntries_01,
            SL2Nat.mkOfEntries_10, SL2Nat.mkOfEntries_11] at hn ⊢
          omega
        dsimp only
        rw [RunLengthWord.toSL2Nat_def, evalRunLengthSL2_succ_right, ← RunLengthWord.toSL2Nat_def,
          ih _ hlt]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [divRightGPlus, Matrix.mul_apply, Fin.sum_univ_two]
      · have hba : g.1.1 0 1 < g.1.1 0 0 := not_le.mp hab
        have hdc : g.1.1 1 1 ≤ g.1.1 1 0 := by
          have hb := g.nonneg 0 1; have hc := g.nonneg 1 0; have hd := g.nonneg 1 1
          have hdet := g.det_eq_one
          by_contra hcd
          rcases eq_or_lt_of_le hb with hb0 | hbpos
          · rcases eq_or_lt_of_le hc with hc0 | hcpos
            · rw [← hb0, ← hc0, zero_mul, sub_zero] at hdet
              have ha1 : g.1.1 0 0 = 1 := by
                have := g.nonneg 0 0
                rcases lt_trichotomy (g.1.1 0 0) 1 with h0 | h1 | h2
                · rw [show g.1.1 0 0 = 0 by omega, zero_mul] at hdet; norm_num at hdet
                · exact h1
                · nlinarith
              have hd1 : g.1.1 1 1 = 1 := by rw [ha1, one_mul] at hdet; exact hdet
              exact hg (by ext i j; fin_cases i <;> fin_cases j <;> simp [← hb0, ← hc0, ha1, hd1])
            · have : g.1.1 0 1 * g.1.1 1 0 = 0 := by rw [← hb0, zero_mul]
              nlinarith
          · have : 1 ≤ g.1.1 0 1 * (g.1.1 1 1 - g.1.1 1 0) := by nlinarith
            have : 1 ≤ (g.1.1 0 0 - g.1.1 0 1) * g.1.1 1 1 := by nlinarith
            linarith
        have hlt : sl2EntrySum (SL2Nat.starInv (divRightGMinus g hba.le hdc)) ≤ n := by
          have := g.nonneg 0 0; have := g.nonneg 0 1; have := g.nonneg 1 0; have := g.nonneg 1 1
          have hdet := g.det_eq_one
          have hbd : 0 < g.1.1 0 1 + g.1.1 1 1 := by
            by_contra h0
            rw [show g.1.1 0 1 = 0 by omega, show g.1.1 1 1 = 0 by omega] at hdet
            norm_num at hdet
          change ((g.1.1 1 1 + (g.1.1 1 0 - g.1.1 1 1) + g.1.1 0 1 +
            (g.1.1 0 0 - g.1.1 0 1)).toNat) ≤ n
          simp only [sl2EntrySum] at hn
          omega
        dsimp only
        rw [RunLengthWord.toSL2Nat_def, evalRunLengthSL2_cons, pow_zero, mul_one,
          evalRunLengthSL2_succ_right, ← RunLengthWord.toSL2Nat_def, ih _ hlt,
          map_mul, SL2Nat.starInv_starInv, SL2Nat.starInv_gPlus]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [divRightGMinus, Matrix.mul_apply, Fin.sum_univ_two]
  exact aux (sl2EntrySum g) g le_rfl

lemma RunLengthWord.ofSL2Nat_toSL2Nat (w : RunLengthWord) :
    RunLengthWord.ofSL2Nat w.toSL2Nat = w :=
  RunLengthWord.toSL2Nat_injective (RunLengthWord.toSL2Nat_ofSL2Nat w.toSL2Nat)

/-- Bijection between alternating run-length words and $\mathrm{SL}_2(\mathbb{N})$. -/
def runLengthWordEquivSL2Nat : RunLengthWord ≃ SL2Nat where
  toFun := RunLengthWord.toSL2Nat
  invFun := RunLengthWord.ofSL2Nat
  left_inv := RunLengthWord.ofSL2Nat_toSL2Nat
  right_inv := RunLengthWord.toSL2Nat_ofSL2Nat

@[simp, grind =] lemma runLengthWordEquivSL2Nat_apply (w : RunLengthWord) :
    runLengthWordEquivSL2Nat w = w.toSL2Nat := by rfl

@[simp, grind =] lemma runLengthWordEquivSL2Nat_symm_apply (g : SL2Nat) :
    runLengthWordEquivSL2Nat.symm g = RunLengthWord.ofSL2Nat g := by rfl

/-- Bijection between alternating run-length words and $\underline{\mathbb{Q}}^+$ via
$\mathrm{SL}_2(\mathbb{N})$. -/
noncomputable def runLengthWordEquivPosRatPair : RunLengthWord ≃ PosRatPair :=
  runLengthWordEquivSL2Nat.trans sl2NatEquivPosRatPair

lemma runLengthWordEquivPosRatPair_def (w : RunLengthWord) :
    runLengthWordEquivPosRatPair w = sl2NatEquivPosRatPair w.toSL2Nat := by rfl

@[simp, grind =] lemma toSL2Nat_runLengthWordEquivPosRatPair (w : RunLengthWord) :
    (runLengthWordEquivPosRatPair w).toSL2Nat = w.toSL2Nat :=
  PosRatPair.toSL2Nat_one_act w.toSL2Nat

@[simp, grind =] lemma runLengthWordEquivPosRatPair_zero :
    runLengthWordEquivPosRatPair RunLengthWord.zero = PosRatPair.one := by
  simp [runLengthWordEquivPosRatPair_def]

/-- Continued fraction evaluation theorem ((3.8)--(3.9)): the reduced
positive rational pair associated to $(a_0, [a_1, \dots, a_\ell])$ has rational slope
$\ldbrack a_0, \dots, a_\ell \rdbrack$. -/
theorem toRat_runLengthWordEquivPosRatPair (w : RunLengthWord) :
    (runLengthWordEquivPosRatPair w).toRat = evalShiftedCF w.a₀ w.tail := by
  rw [runLengthWordEquivPosRatPair_def, sl2NatEquivPosRatPair_apply, RunLengthWord.toSL2Nat_def]
  exact toRat_one_act_evalRunLengthSL2 w.a₀ w.tail

@[simp, grind =] lemma evalShiftedCF_eq_iff {w₁ w₂ : RunLengthWord} :
    evalShiftedCF w₁.a₀ w₁.tail = evalShiftedCF w₂.a₀ w₂.tail ↔ w₁ = w₂ :=
  ⟨evalShiftedCF_injective_on_runLengthWord, fun h ↦ by rw [h]⟩

namespace PosRatPair

/-- The unique alternating run-length word $(a_0, [a_1, \dots, a_\ell])$ of
$v \in \underline{\mathbb{Q}}^+$. -/
noncomputable def cfWord (v : PosRatPair) : RunLengthWord :=
  runLengthWordEquivPosRatPair.symm v

lemma cfWord_def (v : PosRatPair) : v.cfWord = runLengthWordEquivPosRatPair.symm v := by rfl

@[simp, grind =] lemma cfWord_runLengthWordEquivPosRatPair (w : RunLengthWord) :
    (runLengthWordEquivPosRatPair w).cfWord = w :=
  runLengthWordEquivPosRatPair.symm_apply_apply w

@[simp, grind =] lemma runLengthWordEquivPosRatPair_cfWord (v : PosRatPair) :
    runLengthWordEquivPosRatPair v.cfWord = v :=
  runLengthWordEquivPosRatPair.apply_symm_apply v

@[simp, grind =] lemma toSL2Nat_cfWord (v : PosRatPair) :
    v.cfWord.toSL2Nat = v.toSL2Nat :=
  RunLengthWord.toSL2Nat_ofSL2Nat v.toSL2Nat

@[simp, grind =] lemma cfWord_one : PosRatPair.one.cfWord = RunLengthWord.zero := by
  rw [← runLengthWordEquivPosRatPair_zero, cfWord_runLengthWordEquivPosRatPair]

lemma cfWord_eq_zero_iff {v : PosRatPair} :
    v.cfWord = RunLengthWord.zero ↔ v = PosRatPair.one := by
  constructor
  · intro h
    rw [← runLengthWordEquivPosRatPair_cfWord v, h, runLengthWordEquivPosRatPair_zero]
  · rintro rfl; exact cfWord_one

/-- Every $v \in \underline{\mathbb{Q}}^+$ evaluates on $\mathbb{Q}$ to the shifted continued
fraction of `v.cfWord`. -/
theorem toRat_eq_evalShiftedCF_cfWord (v : PosRatPair) :
    v.toRat = evalShiftedCF v.cfWord.a₀ v.cfWord.tail := by
  conv_lhs => rw [← runLengthWordEquivPosRatPair_cfWord v]
  exact toRat_runLengthWordEquivPosRatPair v.cfWord

/-- Boolean parity sign of $v \in \underline{\mathbb{Q}}^+$: `false` for convex ($\delta(v) = +$,
$\ell$ even) and `true` for concave ($\delta(v) = -$, $\ell$ odd). -/
noncomputable def cfSignBool (v : PosRatPair) : Bool := v.cfWord.signBool

lemma cfSignBool_def (v : PosRatPair) : v.cfSignBool = v.cfWord.signBool := by rfl
@[simp, grind =] lemma cfSignBool_one : PosRatPair.one.cfSignBool = false := by
  simp [cfSignBool_def]

/-- Integer parity sign $\delta(v) = (-1)^\ell \in \{-1, 1\}$ of
$v \in \underline{\mathbb{Q}}^+$. -/
noncomputable def cfSign (v : PosRatPair) : ℤ := v.cfWord.signInt

lemma cfSign_def (v : PosRatPair) : v.cfSign = v.cfWord.signInt := by rfl
@[simp, grind =] lemma cfSign_one : PosRatPair.one.cfSign = 1 := by simp [cfSign_def]

lemma cfSign_eq_ite_cfSignBool (v : PosRatPair) :
    v.cfSign = if v.cfSignBool then -1 else 1 := by
  rw [cfSign_def, cfSignBool_def, RunLengthWord.signInt_eq_ite_signBool]

end PosRatPair

end Papers.arxiv_2105_14537
