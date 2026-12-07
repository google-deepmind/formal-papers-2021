module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q Le, Edward Smith, "Observations on cycles
   in a variant of the Collatz Graph", arXiv:2109.01180 (v4), https://arxiv.org/abs/2109.01180.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01180.LoosenedCollatz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Rotations and Unique Tuple Representation (`arXiv:2109.01180v4`)

This module formalizes Section 2.2 and Section 2.3 of Q Le and Edward Smith,
*Observations on cycles in a variant of the Collatz Graph* (`arXiv:2109.01180v4`):

1. **Left cyclic rotation `rotateLeft` and orbit evaluation**:
   - Left cyclic shift $R(a_1, a_2, \dots, a_n) = (a_2, \dots, a_n, a_1)$ (`rotateLeft`),
     preserving length and entry sum, with $R^n(Y) = Y$ (`iterate_rotateLeft_length`).
   - Exact relation $F_L(R(y :: Y')) = \mathrm{lcfBlockStep}\,(F_L(y :: Y'))\,y$
     (`loosenedCollatzFunction_rotateLeft_cons`) and iterated rotation evaluation
     $F_L(R^k(Y)) = \mathrm{lcfOrbit}\,(F_L(Y))\,(Y.\mathrm{take}\,(k \bmod |Y|))$
     (`loosenedCollatzFunction_iterate_rotateLeft`).
2. **Theorem 2 (`Satisfied Tuples`) — Bitwise/cyclic rotation invariance**:
   - Dyadic non-integer invariant `IsDyadicNonInt` ($a / 2^b$ with $b \ge 1$ and $2^b \nmid a$),
     closed under $g(x) = 3x + 1$ (`IsDyadicNonInt.forwardG`) and $f(x) = x / 2$
     (`IsDyadicNonInt.forwardF`).
   - **Theorem 2** (`thm2_satisfiesLCF_iff_forall_rotateLeft`): $X$ satisfies the LCF if and
     only if $R^k(X)$ satisfies the LCF for all $k \in \mathbb{N}$.
3. **Conjecture 2 (`Conjecture1`) and classical Collatz cycles**:
   - **Conjecture 2** (`ZeroEntryConjecture`): every tuple $Y \ne (2, \dots, 2)$ satisfying the
     LCF contains at least one $0$ entry (`0 ∈ Y`), together with the proof that
     `ZeroEntryConjecture` forces every positive-entry satisfying tuple to equal $(2, \dots, 2)$
     with $F_L(Y) = 1$ (`zeroEntryConjecture_implies_all_pos_eq_replicate_two`).
4. **Theorem 3 (`Unique Cycles`) — Unique tuple representation**:
   - **Theorem 3** (`thm3_unique_cycle_representation`): if two $n$-tuples $A, B$ satisfy the
     LCF and $F_L(R^k(A)) = F_L(R^k(B))$ for all $k \ge 1$, then $A = B$.

## Main declarations

- `rotateLeft`, `rotateLeft_nil`, `rotateLeft_cons`, `rotateLeft_length`, `rotateLeft_sum`,
  `iterate_rotateLeft_append`, `iterate_rotateLeft_length`.
- `loosenedCollatzFunction_rotateLeft_cons`, `loosenedCollatzFunction_rotateLeft`,
  `loosenedCollatzFunction_iterate_rotateLeft`.
- `IsDyadicNonInt`, `IsDyadicNonInt.not_int`, `IsDyadicNonInt.forwardG`,
  `IsDyadicNonInt.forwardF`, `IsDyadicNonInt.lcfBlockStep`,
  `thm2_satisfiesLCF_rotateLeft`, `thm2_satisfiesLCF_iff_forall_rotateLeft` (Theorem 2).
- `ZeroEntryConjecture` (Conjecture 2), `loosenedCollatzFunction_replicate_two`,
  `zeroEntryConjecture_implies_all_pos_eq_replicate_two`.
- `thm3_unique_cycle_representation` (Theorem 3).

## Source correspondence

- Section 2.2, Theorem 2: `thm2_satisfiesLCF_rotateLeft`,
  `thm2_satisfiesLCF_iff_forall_rotateLeft`.
- Section 2.2, Conjecture 2: `ZeroEntryConjecture`,
  `zeroEntryConjecture_implies_all_pos_eq_replicate_two`.
- Section 2.3, Theorem 3: `thm3_unique_cycle_representation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01180

/-! ### 1. Left Cyclic Rotation $R$ and Orbit Evaluation -/

/-- Left cyclic rotation $R(a_1, a_2, \dots, a_n) = (a_2, \dots, a_n, a_1)$ on `List ℕ`. -/
def rotateLeft : List ℕ → List ℕ
  | [] => []
  | y :: Y => Y ++ [y]

@[simp]
theorem rotateLeft_nil : rotateLeft [] = [] :=
  rfl

@[simp]
theorem rotateLeft_cons (y : ℕ) (Y : List ℕ) : rotateLeft (y :: Y) = Y ++ [y] :=
  rfl

@[simp]
theorem rotateLeft_length (Y : List ℕ) : (rotateLeft Y).length = Y.length := by
  cases Y <;> simp

@[simp]
theorem rotateLeft_sum (Y : List ℕ) : (rotateLeft Y).sum = Y.sum := by
  cases Y with
  | nil => simp
  | cons y Y' => simp [Nat.add_comm]

@[simp]
theorem rotateLeft_ne_nil_iff (Y : List ℕ) : rotateLeft Y ≠ [] ↔ Y ≠ [] := by
  cases Y <;> simp

@[simp]
theorem iterate_rotateLeft_length (k : ℕ) (Y : List ℕ) :
    (rotateLeft^[k] Y).length = Y.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', rotateLeft_length, ih]

@[simp]
theorem iterate_rotateLeft_ne_nil_iff (k : ℕ) (Y : List ℕ) :
    rotateLeft^[k] Y ≠ [] ↔ Y ≠ [] := by
  rw [← List.length_pos_iff, iterate_rotateLeft_length, List.length_pos_iff]

/-- Iterating `rotateLeft` `A.length` times on `A ++ B` produces `B ++ A`. -/
theorem iterate_rotateLeft_append (A B : List ℕ) :
    rotateLeft^[A.length] (A ++ B) = B ++ A := by
  induction A generalizing B with
  | nil => simp
  | cons a A' ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, rotateLeft_cons,
      List.append_assoc, ih (B ++ [a]), List.append_assoc, List.singleton_append]

/-- Full-period periodicity of left cyclic rotation: $R^{|Y|}(Y) = Y$. -/
theorem iterate_rotateLeft_self_length (Y : List ℕ) :
    rotateLeft^[Y.length] Y = Y := by
  have h := iterate_rotateLeft_append Y []
  simpa using h

/-- Periodicity modulo `Y.length`: $R^k(Y) = R^{k \bmod |Y|}(Y)$ for nonempty $Y$. -/
theorem iterate_rotateLeft_mod (k : ℕ) {Y : List ℕ} (hY : Y ≠ []) :
    rotateLeft^[k] Y = rotateLeft^[k % Y.length] Y := by
  have hlen : 0 < Y.length := List.length_pos_iff.mpr hY
  have hper : ∀ m : ℕ, rotateLeft^[m * Y.length] Y = Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, iterate_rotateLeft_self_length, ih]
  calc
    rotateLeft^[k] Y = rotateLeft^[k % Y.length + (k / Y.length) * Y.length] Y := by
      rw [Nat.mod_add_div']
    _ = rotateLeft^[k % Y.length] (rotateLeft^[(k / Y.length) * Y.length] Y) := by
      rw [Function.iterate_add_apply]
    _ = rotateLeft^[k % Y.length] Y := by
      rw [hper]

/-- Splitting a nonempty list `Y` at index `k < Y.length` relates `rotateLeft^[k] Y` to
`Y.drop k ++ Y.take k`. -/
theorem iterate_rotateLeft_eq_drop_append_take (Y : List ℕ) {k : ℕ} (hk : k ≤ Y.length) :
    rotateLeft^[k] Y = Y.drop k ++ Y.take k := by
  have hsplit : Y = Y.take k ++ Y.drop k := (List.take_append_drop k Y).symm
  have hlen : (Y.take k).length = k := List.length_take_of_le hk
  calc
    rotateLeft^[k] Y = rotateLeft^[(Y.take k).length] (Y.take k ++ Y.drop k) := by
      rw [hlen]
      congr 1
    _ = Y.drop k ++ Y.take k := iterate_rotateLeft_append (Y.take k) (Y.drop k)

/-- Head-element formula for `rotateLeft^[k] Y` when `k < Y.length`:
`rotateLeft^[k] Y = Y[k] :: (Y.drop (k + 1) ++ Y.take k)`. -/
theorem iterate_rotateLeft_eq_cons (Y : List ℕ) {k : ℕ} (hk : k < Y.length) :
    rotateLeft^[k] Y = Y[k] :: (Y.drop (k + 1) ++ Y.take k) := by
  rw [iterate_rotateLeft_eq_drop_append_take Y (Nat.le_of_lt hk),
    List.drop_eq_getElem_cons hk, List.cons_append]

/-- Single-rotation algebraic identity for $F_L$:
$F_L(\mathrm{rotateLeft}\,(y :: Y')) = \mathrm{lcfBlockStep}\,(F_L(y :: Y'))\,y$. -/
theorem loosenedCollatzFunction_rotateLeft_cons (y : ℕ) (Y' : List ℕ) :
    loosenedCollatzFunction (rotateLeft (y :: Y')) =
      lcfBlockStep (loosenedCollatzFunction (y :: Y')) y := by
  have hne1 : y :: Y' ≠ [] := List.cons_ne_nil y Y'
  have hne2 : Y' ++ [y] ≠ [] := by simp
  have horb1 : lcfOrbit (loosenedCollatzFunction (y :: Y')) (y :: Y') =
      loosenedCollatzFunction (y :: Y') :=
    (lcfOrbit_eq_self_iff hne1).mpr rfl
  rw [lcfOrbit_cons] at horb1
  have horb2 : lcfOrbit (lcfBlockStep (loosenedCollatzFunction (y :: Y')) y) (Y' ++ [y]) =
      lcfBlockStep (loosenedCollatzFunction (y :: Y')) y := by
    rw [lcfOrbit_append, horb1, lcfOrbit_cons, lcfOrbit_nil]
  rw [rotateLeft_cons]
  exact ((lcfOrbit_eq_self_iff hne2).mp horb2).symm

/-- Single-rotation algebraic identity for any nonempty tuple $Y = y :: Y'$:
$F_L(\mathrm{rotateLeft}\,Y) = \mathrm{lcfBlockStep}\,(F_L(Y))\,(Y.\mathrm{head}\,hY)$. -/
theorem loosenedCollatzFunction_rotateLeft {Y : List ℕ} (hY : Y ≠ []) :
    loosenedCollatzFunction (rotateLeft Y) =
      lcfBlockStep (loosenedCollatzFunction Y) (Y.head hY) := by
  cases Y with
  | nil => exact absurd rfl hY
  | cons y Y' => exact loosenedCollatzFunction_rotateLeft_cons y Y'

/-- Iterated rotation formula for `k ≤ Y.length`:
$F_L(R^k(Y)) = \mathrm{lcfOrbit}\,(F_L(Y))\,(Y.\mathrm{take}\,k)$. -/
theorem loosenedCollatzFunction_iterate_rotateLeft_of_le {Y : List ℕ} (hY : Y ≠ [])
    {k : ℕ} (hk : k ≤ Y.length) :
    loosenedCollatzFunction (rotateLeft^[k] Y) =
      lcfOrbit (loosenedCollatzFunction Y) (Y.take k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < Y.length := Nat.lt_of_succ_le hk
    have hrot_ne : rotateLeft^[k] Y ≠ [] := (iterate_rotateLeft_ne_nil_iff k Y).mpr hY
    have hhead : (rotateLeft^[k] Y).head hrot_ne = Y[k] := by
      have hcons := iterate_rotateLeft_eq_cons Y hk_lt
      simp [hcons]
    rw [Function.iterate_succ_apply', loosenedCollatzFunction_rotateLeft hrot_ne,
      ih (Nat.le_of_lt hk_lt), hhead, List.take_add_one, List.getElem?_eq_getElem hk_lt,
      Option.toList_some, lcfOrbit_append, lcfOrbit_cons, lcfOrbit_nil]

/-- General iterated rotation formula for all $k \in \mathbb{N}$:
$F_L(R^k(Y)) = \mathrm{lcfOrbit}\,(F_L(Y))\,(Y.\mathrm{take}\,(k \bmod |Y|))$. -/
theorem loosenedCollatzFunction_iterate_rotateLeft {Y : List ℕ} (hY : Y ≠ []) (k : ℕ) :
    loosenedCollatzFunction (rotateLeft^[k] Y) =
      lcfOrbit (loosenedCollatzFunction Y) (Y.take (k % Y.length)) := by
  have hlen : 0 < Y.length := List.length_pos_iff.mpr hY
  rw [iterate_rotateLeft_mod k hY]
  exact loosenedCollatzFunction_iterate_rotateLeft_of_le hY (Nat.le_of_lt (Nat.mod_lt k hlen))

/-! ### 2. Theorem 2: Dyadic Non-Integer Invariance and Bitwise Rotation Satisfaction -/

/-- A rational number $q$ is a dyadic non-integer if $q = a / 2^b$ for some $a \in \mathbb{Z}$
and $b \ge 1$ with $2^b \nmid a$. -/
def IsDyadicNonInt (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), 1 ≤ b ∧ ¬ ((2 : ℤ) ^ b ∣ a) ∧ q = (a : ℚ) / (2 : ℚ) ^ b

/-- No dyadic non-integer equals an integer. -/
theorem IsDyadicNonInt.not_int {q : ℚ} (hq : IsDyadicNonInt q) (z : ℤ) :
    q ≠ (z : ℚ) := by
  rcases hq with ⟨a, b, -, hndvd, rfl⟩
  intro heq
  have h2b : ((2 : ℚ) ^ b) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul : (a : ℚ) = (z : ℚ) * (2 : ℚ) ^ b := (div_eq_iff h2b).mp heq
  have hzdvd : a = z * (2 : ℤ) ^ b := by exact_mod_cast hmul
  exact hndvd ⟨z, by linarith⟩

/-- Applying $g(x) = 3x + 1$ to a dyadic non-integer $a / 2^b$ yields $(3a + 2^b) / 2^b$, which
is again a dyadic non-integer since $\gcd(2^b, 3) = 1$ and $2^b \nmid a$. -/
theorem IsDyadicNonInt.forwardG {q : ℚ} (hq : IsDyadicNonInt q) :
    IsDyadicNonInt (collatzForwardG q) := by
  rcases hq with ⟨a, b, hb, hndvd, rfl⟩
  refine ⟨3 * a + (2 : ℤ) ^ b, b, hb, ?_, ?_⟩
  · intro hdvd
    have hdvd3a : (2 : ℤ) ^ b ∣ 3 * a := by
      rcases hdvd with ⟨c, hc⟩
      exact ⟨c - 1, by linarith⟩
    have hcop : IsCoprime ((2 : ℤ) ^ b) (3 : ℤ) :=
      IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
    exact hndvd (hcop.dvd_of_dvd_mul_left hdvd3a)
  · rw [collatzForwardG_apply]
    have h2b : ((2 : ℚ) ^ b) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp [h2b]

/-- Applying $f(x) = x / 2$ to a dyadic non-integer $a / 2^b$ yields $a / 2^{b+1}$, which
is again a dyadic non-integer. -/
theorem IsDyadicNonInt.forwardF {q : ℚ} (hq : IsDyadicNonInt q) :
    IsDyadicNonInt (collatzForwardF q) := by
  rcases hq with ⟨a, b, hb, hndvd, rfl⟩
  refine ⟨a, b + 1, by omega, ?_, ?_⟩
  · intro hdvd
    rcases hdvd with ⟨c, hc⟩
    rw [pow_succ] at hc
    exact hndvd ⟨c * 2, by linarith⟩
  · rw [collatzForwardF_apply, div_div, pow_succ]

/-- Applying `lcfBlockStep` ($f^y \circ g$) preserves `IsDyadicNonInt`. -/
theorem IsDyadicNonInt.lcfBlockStep {q : ℚ} (hq : IsDyadicNonInt q) (y : ℕ) :
    IsDyadicNonInt (lcfBlockStep q y) := by
  rw [lcfBlockStep_eq]
  induction y with
  | zero => simpa using hq.forwardG
  | succ y ih =>
    have hdiv : (3 * q + 1) / (2 : ℚ) ^ (y + 1) =
        collatzForwardF ((3 * q + 1) / (2 : ℚ) ^ y) := by
      rw [collatzForwardF_apply, div_div, pow_succ]
    rw [hdiv]
    exact ih.forwardF

/-- Folding `lcfBlockStep` along any list preserves `IsDyadicNonInt`. -/
theorem IsDyadicNonInt.lcfOrbit {q : ℚ} (hq : IsDyadicNonInt q) (Z : List ℕ) :
    IsDyadicNonInt (lcfOrbit q Z) := by
  induction Z generalizing q with
  | nil => simpa using hq
  | cons y Z' ih =>
    rw [lcfOrbit_cons]
    exact ih (hq.lcfBlockStep y)

/-- Starting from an integer $z \in \mathbb{Z}$, a single block step $f^y(g(z))$ is either an
integer or a dyadic non-integer. -/
theorem int_or_isDyadicNonInt_lcfBlockStep (z : ℤ) (y : ℕ) :
    (∃ w : ℤ, lcfBlockStep (z : ℚ) y = (w : ℚ)) ∨ IsDyadicNonInt (lcfBlockStep (z : ℚ) y) := by
  by_cases hdvd : (2 : ℤ) ^ y ∣ 3 * z + 1
  · left
    rcases hdvd with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [lcfBlockStep_eq]
    have h2y : ((2 : ℚ) ^ y) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_eq_iff h2y]
    have hw' : 3 * z + 1 = w * (2 : ℤ) ^ y := by linarith
    exact_mod_cast hw'
  · right
    have hy1 : 1 ≤ y := by
      by_contra! hy0
      have hyz : y = 0 := by omega
      subst hyz
      exact hdvd (one_dvd _)
    refine ⟨3 * z + 1, y, hy1, hdvd, ?_⟩
    rw [lcfBlockStep_eq]
    push_cast
    rfl

/-- **Theorem 2 (`Satisfied Tuples`, single-step invariance)**: If $X$ satisfies the LCF, then
its left cyclic rotation $\mathrm{rotateLeft}\,X$ also satisfies the LCF. -/
theorem thm2_satisfiesLCF_rotateLeft {X : List ℕ} (hX : SatisfiesLCF X) :
    SatisfiesLCF (rotateLeft X) := by
  cases X with
  | nil => exact absurd rfl hX.1
  | cons y Y' =>
    rcases hX with ⟨-, k, hk1, hfl⟩
    have hrot_ne : rotateLeft (y :: Y') ≠ [] := by simp
    have hstep_cases := int_or_isDyadicNonInt_lcfBlockStep (k : ℤ) y
    rcases hstep_cases with ⟨w, hw⟩ | hdyad
    · have hw_pos : 1 ≤ w := by
        have hstep_pos : (0 : ℚ) < lcfBlockStep ((k : ℤ) : ℚ) y := by
          rw [lcfBlockStep_eq]
          have hk_pos : (0 : ℚ) < ((k : ℤ) : ℚ) := by exact_mod_cast hk1
          have h2y_pos : (0 : ℚ) < (2 : ℚ) ^ y := by positivity
          positivity
        rw [hw] at hstep_pos
        have hw_gt : (0 : ℤ) < w := by exact_mod_cast hstep_pos
        omega
      rw [Int.cast_natCast] at hw
      refine ⟨hrot_ne, w.toNat, by omega, ?_⟩
      rw [loosenedCollatzFunction_rotateLeft_cons, hfl, hw]
      norm_cast
      omega
    · exfalso
      have horb : lcfOrbit (loosenedCollatzFunction (y :: Y')) (y :: Y') =
          loosenedCollatzFunction (y :: Y') :=
        (lcfOrbit_eq_self_iff (List.cons_ne_nil y Y')).mpr rfl
      rw [hfl, lcfOrbit_cons] at horb
      have hdyad' : IsDyadicNonInt (lcfOrbit (lcfBlockStep (k : ℚ) y) Y') :=
        hdyad.lcfOrbit Y'
      rw [horb] at hdyad'
      exact hdyad'.not_int (k : ℤ) (by simp)

/-- Iterated rotation preservation: if $X$ satisfies the LCF, then $R^k(X)$ satisfies the LCF
for every $k \in \mathbb{N}$. -/
theorem thm2_satisfiesLCF_iterate_rotateLeft {X : List ℕ} (hX : SatisfiesLCF X) (k : ℕ) :
    SatisfiesLCF (rotateLeft^[k] X) := by
  induction k with
  | zero => simpa using hX
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact thm2_satisfiesLCF_rotateLeft ih

/-- **Theorem 2 (`Satisfied Tuples`)**: An $n$-tuple $X$ satisfies the LCF if and only if
all left cyclic rotations $R^k(X)$ ($k \in \mathbb{N}$) also satisfy the LCF. -/
theorem thm2_satisfiesLCF_iff_forall_rotateLeft (X : List ℕ) :
    SatisfiesLCF X ↔ ∀ k : ℕ, SatisfiesLCF (rotateLeft^[k] X) := by
  constructor
  · exact thm2_satisfiesLCF_iterate_rotateLeft
  · intro hall
    simpa using hall 0

/-! ### 3. Conjecture 2 and Classical Collatz Cycles -/

/-- Evaluation of $F_L$ on the all-twos tuple $(2, 2, \dots, 2)$ of length $n \ge 1$:
$F_L(\mathrm{replicate}\,n\,2) = 1$. -/
theorem loosenedCollatzFunction_replicate_two {n : ℕ} (hn : 1 ≤ n) :
    loosenedCollatzFunction (List.replicate n 2) = 1 := by
  have hne_of_pos : ∀ m : ℕ, 1 ≤ m → List.replicate m 2 ≠ [] := by
    intro m hm h
    have := congrArg List.length h
    simp at this
    omega
  have hne := hne_of_pos n hn
  symm
  rw [← lcfOrbit_eq_self_iff hne]
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [List.replicate_one, lcfOrbit_cons, lcfOrbit_nil, lcfBlockStep_eq]
    norm_num
  | succ m hm ih =>
    rw [List.replicate_succ, lcfOrbit_cons]
    have hstep : lcfBlockStep 1 2 = 1 := by
      rw [lcfBlockStep_eq]
      norm_num
    rw [hstep, ih (hne_of_pos m hm)]

/-- **Conjecture 2 (`Conjecture1`)**: Excluding the all-twos tuple $(2, 2, \dots, 2)$, every
tuple satisfying the Loosened Collatz Function contains at least one $0$ entry. -/
def ZeroEntryConjecture : Prop :=
  ∀ Y : List ℕ, SatisfiesLCF Y → Y ≠ List.replicate Y.length 2 → 0 ∈ Y

/-- Definitional unfolding of `ZeroEntryConjecture`. -/
lemma zeroEntryConjecture_def :
    ZeroEntryConjecture =
      (∀ Y : List ℕ, SatisfiesLCF Y → Y ≠ List.replicate Y.length 2 → 0 ∈ Y) :=
  rfl

/-- Conditional consequence stated in Section 2.2: assuming `ZeroEntryConjecture`, every
LCF-satisfying tuple whose entries are all positive ($y_i \ge 1$, the condition for classical
Collatz cycles) must equal $(2, 2, \dots, 2)$ and have $F_L(Y) = 1$. -/
theorem zeroEntryConjecture_implies_all_pos_eq_replicate_two
    (hconj : ZeroEntryConjecture) {Y : List ℕ} (hY : SatisfiesLCF Y)
    (hpos : ∀ y ∈ Y, 1 ≤ y) :
    Y = List.replicate Y.length 2 ∧ loosenedCollatzFunction Y = 1 := by
  have heq : Y = List.replicate Y.length 2 := by
    by_contra hne
    have h0 : 0 ∈ Y := hconj Y hY hne
    have h0_pos := hpos 0 h0
    omega
  have hlen : 1 ≤ Y.length := List.length_pos_iff.mpr hY.1
  refine ⟨heq, ?_⟩
  conv_lhs => rw [heq]
  exact loosenedCollatzFunction_replicate_two hlen

/-! ### 4. Theorem 3: Unique Cycle Representation -/

/-- Helper: if two positive integers $x_1, x_2 \ge 1$ satisfy $\mathrm{lcfBlockStep}\,x_1\,a =
\mathrm{lcfBlockStep}\,x_1\,b$, then $a = b$. -/
theorem eq_of_lcfBlockStep_eq {x : ℕ} (hx : 1 ≤ x) {a b : ℕ}
    (heq : lcfBlockStep (x : ℚ) a = lcfBlockStep (x : ℚ) b) :
    a = b := by
  rw [lcfBlockStep_eq, lcfBlockStep_eq] at heq
  have h2a : ((2 : ℚ) ^ a) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2b : ((2 : ℚ) ^ b) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hnum_ne : (3 * (x : ℚ) + 1) ≠ 0 := by
    have : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
    linarith
  have hmul : (3 * (x : ℚ) + 1) * (2 : ℚ) ^ b = (3 * (x : ℚ) + 1) * (2 : ℚ) ^ a := by
    rw [div_eq_div_iff h2a h2b] at heq
    linarith
  have hpow_q : (2 : ℚ) ^ b = (2 : ℚ) ^ a := mul_left_cancel₀ hnum_ne hmul
  have hpow_nat : (2 : ℕ) ^ b = (2 : ℕ) ^ a := by exact_mod_cast hpow_q
  exact (Nat.pow_right_injective (by omega) hpow_nat).symm

/-- **Theorem 3 (`Unique Cycles`)**: If $A = (a_1, \dots, a_n)$ and $B = (b_1, \dots, b_n)$ are
$n$-tuples that satisfy the LCF such that $F_L(R^k(A)) = F_L(R^k(B))$ for all $k \ge 1$,
then $A = B$. -/
theorem thm3_unique_cycle_representation {A B : List ℕ}
    (hlen : A.length = B.length)
    (hA : SatisfiesLCF A) (hB : SatisfiesLCF B)
    (hrot : ∀ k : ℕ, 1 ≤ k →
      loosenedCollatzFunction (rotateLeft^[k] A) =
        loosenedCollatzFunction (rotateLeft^[k] B)) :
    A = B := by
  have hB_len_pos : 1 ≤ B.length := List.length_pos_iff.mpr hB.1
  have hrot0 : ∀ k : ℕ,
      loosenedCollatzFunction (rotateLeft^[k] A) =
        loosenedCollatzFunction (rotateLeft^[k] B) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hA_per : rotateLeft^[A.length] A = A := iterate_rotateLeft_self_length A
      have hB_per : rotateLeft^[B.length] B = B := iterate_rotateLeft_self_length B
      have hstepB := hrot B.length hB_len_pos
      have hstepA : loosenedCollatzFunction (rotateLeft^[A.length] A) =
          loosenedCollatzFunction (rotateLeft^[B.length] B) := by
        simpa only [hlen] using hstepB
      simpa only [Function.iterate_zero_apply, hA_per, hB_per] using hstepA
    · exact hrot k hk
  refine List.ext_getElem hlen fun i hiA hiB ↦ ?_
  have hsatA_i : SatisfiesLCF (rotateLeft^[i] A) := thm2_satisfiesLCF_iterate_rotateLeft hA i
  obtain ⟨hx_pos, hx_fl⟩ := lcfValue_spec hsatA_i
  set x := lcfValue (rotateLeft^[i] A)
  have hfl_B_i : loosenedCollatzFunction (rotateLeft^[i] B) = (x : ℚ) := by
    rw [← hrot0 i, hx_fl]
  have hconsA : rotateLeft^[i] A = A[i] :: (A.drop (i + 1) ++ A.take i) :=
    iterate_rotateLeft_eq_cons A hiA
  have hconsB : rotateLeft^[i] B = B[i] :: (B.drop (i + 1) ++ B.take i) :=
    iterate_rotateLeft_eq_cons B hiB
  have hnextA : loosenedCollatzFunction (rotateLeft^[i + 1] A) =
      lcfBlockStep (x : ℚ) A[i] := by
    rw [Function.iterate_succ_apply', hconsA, loosenedCollatzFunction_rotateLeft_cons,
      ← hconsA, hx_fl]
  have hnextB : loosenedCollatzFunction (rotateLeft^[i + 1] B) =
      lcfBlockStep (x : ℚ) B[i] := by
    rw [Function.iterate_succ_apply', hconsB, loosenedCollatzFunction_rotateLeft_cons,
      ← hconsB, hfl_B_i]
  have hstep_eq : lcfBlockStep (x : ℚ) A[i] = lcfBlockStep (x : ℚ) B[i] := by
    rw [← hnextA, ← hnextB, hrot0 (i + 1)]
  exact eq_of_lcfBlockStep_eq hx_pos hstep_eq

end Papers.arxiv_2109_01180
