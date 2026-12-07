module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293v1,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07293.TwoDescentCongruences

import Mathlib.Tactic.NormNum.Prime

/-!
# Bitmask 2-Descent Upper Rank Certificate Engine

This module packages `TwoDescent` and `TwoDescentCongruences` into fast kernel-decidable
upper-bound rank certificates `diag_finrank_le_of_upper_cert` (including the optional `ZMod 8`
row for `rank3_2`) using witness-checked Legendre rows (`checkSqWit`) and `ℕ` bitmask row
eliminations (`xorNats`).

## Source correspondence

* `arXiv:2105.07293v1`, Sections 2–4 (2-descent upper bounds on `diagQ A B`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

section BitmaskLinearAlgebra

/-- Bitwise XOR fold over a list of `ℕ` row bitmasks for fast kernel `ZMod 2` elimination. -/
@[expose] def xorNats : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ^^^ xorNats xs

/-- `ZMod 2` dot product of bitmask `mask : ℕ` with boolean vector `b : Fin n → Bool`. -/
def dotMask {n : ℕ} (mask : ℕ) (b : Fin n → Bool) : ZMod 2 :=
  ∑ j : Fin n, b2z (mask.testBit j.1) * b2z (b j)

theorem dotMask_zero {n : ℕ} (b : Fin n → Bool) : dotMask 0 b = 0 := by
  simp [dotMask]

theorem dotMask_xor {n : ℕ} (m₁ m₂ : ℕ) (b : Fin n → Bool) :
    dotMask (m₁ ^^^ m₂) b = dotMask m₁ b + dotMask m₂ b := by
  simp only [dotMask, Nat.testBit_xor, b2z_xor, add_mul, Finset.sum_add_distrib]

theorem dotMask_xorNats {n : ℕ} (xs : List ℕ) (b : Fin n → Bool)
    (h : ∀ x ∈ xs, dotMask x b = 0) : dotMask (xorNats xs) b = 0 := by
  induction xs with
  | nil => exact dotMask_zero b
  | cons x xs ih =>
      rw [xorNats, dotMask_xor, h x List.mem_cons_self,
        ih fun y hy ↦ h y (List.mem_cons_of_mem x hy), add_zero]

theorem dotMask_two_pow {n : ℕ} (i : ℕ) (hi : i < n) (b : Fin n → Bool) :
    dotMask (2 ^ i) b = b2z (b ⟨i, hi⟩) := by
  simp only [dotMask, Nat.testBit_two_pow]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hji
    have hne : i ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem eq_false_of_dotMask_inv {n M : ℕ} (b : Fin n → Bool) (masks : Fin M → ℕ)
    (L : Fin n → List (Fin M)) (hm : ∀ m : Fin M, dotMask (masks m) b = 0)
    (hL : ∀ c : Fin n, xorNats ((L c).map masks) = 2 ^ c.1) :
    ∀ c : Fin n, b c = false := by
  intro c
  have hz : dotMask (2 ^ c.1) b = 0 := by
    rw [← hL c]
    refine dotMask_xorNats _ b fun x hx ↦ ?_
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    exact hm m
  rw [dotMask_two_pow c.1 c.2 b] at hz
  cases hbc : b c
  · rfl
  · simp [hbc] at hz

private lemma dotMask_fin_addCases {k : ℕ} (m : ℕ) (b₁ b₂ : Fin k → Bool) :
    dotMask m (Fin.addCases b₁ b₂) =
      (∑ i : Fin k, b2z (m.testBit i.1) * b2z (b₁ i)) +
        (∑ i : Fin k, b2z (m.testBit (k + i.1)) * b2z (b₂ i)) := by
  simp only [dotMask, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd,
    Fin.addCases_left, Fin.addCases_right]

private lemma dotMask_low_of_lt {k : ℕ} {bm : ℕ} (hlt : bm < 2 ^ k) (b₁ b₂ : Fin k → Bool) :
    dotMask bm (Fin.addCases b₁ b₂) = ∑ i : Fin k, b2z (bm.testBit i.1) * b2z (b₁ i) := by
  rw [dotMask_fin_addCases]
  have h0 : ∑ i : Fin k, b2z (bm.testBit (k + i.1)) * b2z (b₂ i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : bm < 2 ^ (k + i.1) :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k i.1))
      simp [Nat.testBit_lt_two_pow hi]
  rw [h0, add_zero]

private lemma dotMask_shiftLeft {k : ℕ} (bm : ℕ) (b₁ b₂ : Fin k → Bool) :
    dotMask (bm <<< k) (Fin.addCases b₁ b₂) = ∑ i : Fin k, b2z (bm.testBit i.1) * b2z (b₂ i) := by
  rw [dotMask_fin_addCases]
  have h0 : ∑ i : Fin k, b2z ((bm <<< k).testBit i.1) * b2z (b₁ i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ i.1 ≥ k), Bool.false_and,
        b2z_false, zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : k + i.1 ≥ k), Bool.true_and,
    show k + i.1 - k = i.1 by omega]

end BitmaskLinearAlgebra

section WitnessRules

/-- Kernel-decidable witness check for `lbit q a = b2z bit` using square root `w mod q` of
`a` (`bit = false`) or `g * a` (`bit = true`), avoiding repeated modular exponentiation. -/
@[expose] def checkSqWit (q g : ℕ) (a : ℤ) (bit : Bool) (w : ℕ) : Bool :=
  decide (((w * w : ℕ) : ℤ) % (q : ℤ) = (if bit then (g : ℤ) * a else a) % (q : ℤ))

theorem lbit_of_checkSqWit {q g : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21)
    (hg_nr : isLegendreSqInt q (g : ℤ) = false) (hg_ne : (g : ZMod q) ≠ 0)
    {a : ℤ} (ha : (a : ZMod q) ≠ 0) {bit : Bool} {w : ℕ}
    (hchk : checkSqWit q g a bit w = true) :
    lbit q a = b2z bit := by
  have : Fact q.Prime := ⟨hq⟩
  simp only [checkSqWit, decide_eq_true_eq] at hchk
  have hmod := congrArg (Int.cast : ℤ → ZMod q) hchk
  simp only [ZMod.intCast_mod] at hmod
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmod
    have hsq : IsSquare (a : ZMod q) := ⟨(w : ZMod q), by
      push_cast at hmod ⊢; rw [← hmod]⟩
    rw [(lbit_eq_zero_iff hq hq21 ha).mpr hsq, b2z_false]
  · simp only [↓reduceIte] at hmod
    have hsq : IsSquare (((g : ℤ) * a : ℤ) : ZMod q) := ⟨(w : ZMod q), by
      push_cast at hmod ⊢; rw [← hmod]⟩
    have hga_ne : (((g : ℤ) * a : ℤ) : ZMod q) ≠ 0 := by
      push_cast; exact mul_ne_zero hg_ne ha
    have hl0 := (lbit_eq_zero_iff hq hq21 hga_ne).mpr hsq
    rw [lbit_mul hq hq21 (by simpa using hg_ne) ha] at hl0
    have hlg : lbit q (g : ℤ) = 1 := by rw [lbit_def, hg_nr]; simp
    rw [hlg] at hl0
    have h1 : lbit q a = 1 := by
      have := congrArg (1 + ·) hl0
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rwa [← add_assoc, h11, zero_add, add_zero] at this
    rw [h1, b2z_true]

/-- Bitmask for a zero-exponent congruence (`b₁ i₀ = 0`, `b₂ i₀ = 0`, or `b₁ i₀ + b₂ i₀ = 0`). -/
@[expose] def zeroMask (k : ℕ) (tag : Fin 3) (i₀ : Fin k) : ℕ :=
  match tag.1 with
  | 0 => 2 ^ i₀.1
  | 1 => 2 ^ (k + i₀.1)
  | _ => (2 ^ i₀.1) ^^^ (2 ^ (k + i₀.1))

/-- Decidable divisibility guard for `zeroMask`. -/
@[expose] def checkZeroRule (A B : ℕ) {k : ℕ} (ps : Fin k → ℕ) (tag : Fin 3) (i₀ : Fin k) :
    Bool :=
  let q := ps i₀
  match tag.1 with
  | 0 => decide (A % q ≠ 0 ∧ B % q ≠ 0)
  | 1 => decide (A % q ≠ 0 ∧ (B - A) % q ≠ 0)
  | _ => decide (B % q ≠ 0 ∧ (B - A) % q ≠ 0)

/-- Bitmask for an odd-prime Legendre congruence (`odd_B`, `sqA_B`, `odd_A`, `sqB_A`,
`odd_C`, `sqNegA_C`). -/
@[expose] def lbitMask (k : ℕ) (tag : Fin 6) (i₀ : Fin k) (cBit : Bool) (bitMask : ℕ) : ℕ :=
  match tag.1 with
  | 0 => (if cBit then 2 ^ i₀.1 else 0) ^^^ (bitMask <<< k)
  | 1 => bitMask <<< k
  | 2 => (if cBit then 2 ^ i₀.1 else 0) ^^^ bitMask ^^^ (bitMask <<< k)
  | 3 => bitMask ^^^ (bitMask <<< k)
  | 4 => (if cBit then 2 ^ (k + i₀.1) else 0) ^^^ bitMask
  | _ => bitMask

/-- Decidable checker for an odd-prime Legendre congruence rule
`(tag, i₀, g, cBit, cWit, bitMask, wits)`. -/
@[expose] def checkLbitRule (A B : ℕ) {k : ℕ} (ps : Fin k → ℕ)
    (r : Fin 6 × Fin k × ℕ × Bool × ℕ × ℕ × List ℕ) : Bool :=
  let (tag, i₀, g, cBit, cWit, bitMask, wits) := r
  let q := ps i₀
  let cVal : ℤ := match tag.1 with
    | 0 | 1 => (A : ℤ)
    | 2 | 3 => (B : ℤ)
    | _ => -((A : ℕ) : ℤ)
  let divOk : Bool := match tag.1 with
    | 0 => decide (A % q ≠ 0 ∧ B % q = 0 ∧
        (peelP q 256 B).2 % q ≠ 0 ∧ (peelP q 256 B).1 % 2 = 1)
    | 1 => decide (A % q ≠ 0 ∧ B % q = 0 ∧ cBit = false)
    | 2 => decide (B % q ≠ 0 ∧ A % q = 0 ∧
        (peelP q 256 A).2 % q ≠ 0 ∧ (peelP q 256 A).1 % 2 = 1)
    | 3 => decide (B % q ≠ 0 ∧ A % q = 0 ∧ cBit = false)
    | 4 => decide (A % q ≠ 0 ∧ (B - A) % q = 0 ∧
        (peelP q 256 (B - A)).2 % q ≠ 0 ∧ (peelP q 256 (B - A)).1 % 2 = 1)
    | _ => decide (A % q ≠ 0 ∧ (B - A) % q = 0 ∧ cBit = false)
  divOk && decide (g % q ≠ 0) && !isLegendreSqInt q (g : ℤ) &&
    decide (bitMask < 2 ^ k) && !(bitMask.testBit i₀.1) &&
    checkSqWit q g cVal cBit cWit &&
    decide (wits.length = k) &&
    decide (∀ j : Fin k, j ≠ i₀ →
      checkSqWit q g (ps j : ℤ) (bitMask.testBit j.1) (wits.getD j.1 0) = true)

/-- Bitmask for the 2-adic `ZMod 8` congruence (`zmod8bit57` on `b₂`). -/
@[expose] def mod8Mask (k : ℕ) (ps : Fin k → ℕ) (i₂ : Fin k) : ℕ :=
  xorNats (List.ofFn fun j : Fin k ↦
    if j ≠ i₂ ∧ (ps j % 8 = 5 ∨ ps j % 8 = 7) then 2 ^ (k + j.1) else 0)

/-- Bitmask selecting coordinate `(isA, idx)` (`b₁[idx]` if `false`, `b₂[idx]` if `true`). -/
@[expose] def projMask (k : ℕ) (s : Bool × Fin k) : ℕ :=
  2 ^ (if s.1 then k + s.2.1 else s.2.1)

/-- Fast `O(1)` lookup function from an `Array α` with default `d` on `Fin n`. -/
@[expose] def arrGetFin {α : Type*} (a : Array α) (d : α) (n : ℕ) (i : Fin n) : α :=
  a.getD i.1 d

/-- Fast `O(1)` 2D lookup function from an `Array (Array α)` with default `d` on `Fin m → Fin n`. -/
@[expose] def arrGetFin2 {α : Type*} (a : Array (Array α)) (d : α) (m n : ℕ)
    (i : Fin m) (j : Fin n) : α :=
  (a.getD i.1 #[]).getD j.1 d

/-- Strict monotonicity check on a prime list via adjacent comparison. -/
@[expose] def isStrictMonoNatList : List ℕ → Bool
  | [] | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictMonoNatList (y :: rest)

theorem strictMono_arrGetFin_of_isStrictMono {d : ℕ} {l : List ℕ}
    (hl : isStrictMonoNatList l = true) :
    StrictMono (arrGetFin l.toArray d l.length) := by
  have hstep : ∀ (xs : List ℕ), isStrictMonoNatList xs = true →
      ∀ idx : ℕ, idx + 1 < xs.length →
        xs.toArray.getD idx d < xs.toArray.getD (idx + 1) d := by
    intro xs hxs
    induction xs with
    | nil => intro idx h; simp at h
    | cons a t ih =>
      intro idx h
      cases t with
      | nil => simp at h
      | cons b u =>
        simp only [isStrictMonoNatList, Bool.and_eq_true, decide_eq_true_eq] at hxs
        cases idx with
        | zero => simpa [Array.getD] using hxs.1
        | succ m =>
          have hm : m + 1 < (b :: u).length := by simpa using h
          simpa [Array.getD] using ih hxs.2 m hm
  have hlt : ∀ d' : ℕ, ∀ i : ℕ, i + d' + 1 < l.length →
      l.toArray.getD i d < l.toArray.getD (i + d' + 1) d := by
    intro d'
    induction d' with
    | zero => intro i hi; simpa using hstep l hl i hi
    | succ d' ih =>
      intro i hi
      have h1 : l.toArray.getD i d < l.toArray.getD (i + d' + 1) d := ih i (by omega)
      have h2 : l.toArray.getD (i + d' + 1) d < l.toArray.getD ((i + d' + 1) + 1) d :=
        hstep l hl (i + d' + 1) (by omega)
      rw [show i + (d' + 1) + 1 = (i + d' + 1) + 1 by omega]
      exact lt_trans h1 h2
  intro i j hij
  have heq : j.1 = i.1 + (j.1 - i.1 - 1) + 1 := by omega
  change l.toArray.getD i.1 d < l.toArray.getD j.1 d
  rw [heq]
  exact hlt (j.1 - i.1 - 1) i.1 (by omega)

theorem all_nat_prop_arrGetFin {P : ℕ → Prop} [DecidablePred P] {l : List ℕ}
    (hl : l.all (fun x ↦ decide (P x)) = true) (d : ℕ) (hd : P d) (k : ℕ) :
    ∀ i : Fin k, P (arrGetFin l.toArray d k i) := by
  intro i
  simp only [arrGetFin, Array.getD]
  split_ifs with h
  · have hm : l.toArray[i.1]'h ∈ l := List.mem_toArray.mp (Array.getElem_mem h)
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hl _ hm)
  · exact hd

theorem all_nat_prop_arrGetFin_mem {P : ℕ → Prop} {l : List ℕ}
    (hl : ∀ x ∈ l, P x) (d : ℕ) (hd : P d) (k : ℕ) :
    ∀ i : Fin k, P (arrGetFin l.toArray d k i) := by
  intro i
  simp only [arrGetFin, Array.getD]
  split_ifs with h
  · exact hl _ (List.mem_toArray.mp (Array.getElem_mem h))
  · exact hd

/-- Decidable check verifying prime factorizations of `A`, `B`, and `B - A` over `ps`. -/
@[expose] def checkFactors (A B : ℕ) {k : ℕ} (ps : Fin k → ℕ)
    (facA facB facC : List (ℕ × ℕ)) : Bool :=
  decide (A = (facA.map fun x ↦ x.1 ^ x.2).prod) &&
  decide (B = (facB.map fun x ↦ x.1 ^ x.2).prod) &&
  decide (A + (facC.map fun x ↦ x.1 ^ x.2).prod = B) &&
  decide (∀ x ∈ facA, ∃ i : Fin k, ps i = x.1) &&
  decide (∀ x ∈ facB, ∃ i : Fin k, ps i = x.1) &&
  decide (∀ x ∈ facC, ∃ i : Fin k, ps i = x.1)

/-- Decidable check for the optional `ZMod 8` condition (`rank3_2`) and its `b₁ i₂ = 0` witness. -/
@[expose] def checkMod8Opt (A B : ℕ) {k : ℕ} (ps : Fin k → ℕ)
    (nCong : ℕ) (expectedAll : List ℕ) (mod8Opt : Option (Fin k × List ℕ)) : Bool :=
  match mod8Opt with
  | none => true
  | some (i₂, v₀) =>
      decide (ps i₂ = 2 ∧ A % 8 = 1 ∧ 32 ∣ B ∧
        (∀ idx ∈ v₀, idx < nCong) ∧
        xorNats (v₀.map fun idx ↦ expectedAll.getD idx 0) = 2 ^ i₂.1)

/-- Decidable left-inverse bitmask check for `L_idxs * expectedAll = I_{2k}`. -/
@[expose] def checkMaskInv (k : ℕ) (expectedAll : List ℕ) (L_idxs : Fin (k + k) → List ℕ) :
    Bool :=
  decide (∀ c : Fin (k + k),
    (∀ idx ∈ L_idxs c, idx < expectedAll.length) ∧
    xorNats ((L_idxs c).map fun idx ↦ expectedAll.getD idx 0) = 2 ^ c.1)

/-- Decidable integer point check verifying curve equation, `diagHomCheck`, and `Pcol` bits. -/
@[expose] def checkPtData (A B : ℕ) {s : ℕ} (spec : Fin s → Bool × ℕ)
    (Pcol : Fin (s + 1) → Bool) (d : ℤ × ℤ × ℕ × ℕ) : Bool :=
  let (xN, yN, xD, yD) := d
  decide (xN ≠ 0 ∧ yN ≠ 0 ∧ xD ≠ 0 ∧ yD ≠ 0 ∧
    yN ^ 2 * (xD : ℤ) ^ 3 =
      xN * (xN + (A : ℤ) * xD) * (xN + (B : ℤ) * xD) * (yD : ℤ) ^ 2) &&
  diagHomCheck A spec xN xD &&
  decide (∀ m : Fin (s + 1), diagHomBit A spec xN xD m = Pcol m)

private lemma even_outside_of_checkFactors {A B k : ℕ} (_hAB : A < B)
    (ps : Fin k → ℕ) (hpr : ∀ i : Fin k, (ps i).Prime) (facA facB facC : List (ℕ × ℕ))
    (hfac : checkFactors A B ps facA facB facC = true)
    {t f₁ f₂ f₃ y : ℕ} (hcop : Nat.Coprime f₁ t) (hf1 : 0 < f₁) (_ht : 0 < t)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2) :
    (∀ p : ℕ, p.Prime → (∀ i : Fin k, ps i ≠ p) → Even (f₁.factorization p)) ∧
    (∀ p : ℕ, p.Prime → (∀ i : Fin k, ps i ≠ p) → Even (f₂.factorization p)) ∧
    (∀ p : ℕ, p.Prime → (∀ i : Fin k, ps i ≠ p) → Even (f₃.factorization p)) := by
  simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at hfac
  rcases hfac with ⟨⟨⟨⟨⟨hA_eq, hB_eq⟩, hC_eq⟩, hmA⟩, hmB⟩, hmC⟩
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hAB_prod : 0 + (facA.map fun x ↦ x.1 ^ x.2).prod = A := by rw [zero_add, ← hA_eq]
  have hB_prod : 0 + (facB.map fun x ↦ x.1 ^ x.2).prod = B := by rw [zero_add, ← hB_eq]
  have hC_prod : A + (facC.map fun x ↦ x.1 ^ x.2).prod = B := hC_eq
  have hprA : ∀ x ∈ facA, x.1.Prime := fun x hx ↦ let ⟨i, hi⟩ := hmA x hx; hi ▸ hpr i
  have hprB : ∀ x ∈ facB, x.1.Prime := fun x hx ↦ let ⟨i, hi⟩ := hmB x hx; hi ▸ hpr i
  have hprC : ∀ x ∈ facC, x.1.Prime := fun x hx ↦ let ⟨i, hi⟩ := hmC x hx; hi ▸ hpr i
  have hmemA : ∀ p ∈ facA.map Prod.fst, ∃ i : Fin k, ps i = p := fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact hmA x hx
  have hmemB : ∀ p ∈ facB.map Prod.fst, ∃ i : Fin k, ps i = p := fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact hmB x hx
  have hmemC : ∀ p ∈ facC.map Prod.fst, ∃ i : Fin k, ps i = p := fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact hmC x hx
  let l := List.ofFn ps
  have hl_iff : ∀ p : ℕ, p ∉ l ↔ ∀ i : Fin k, ps i ≠ p := fun p ↦ by
    simp [l, List.mem_ofFn]
  have hsA : ∀ p ∈ facA.map Prod.fst, p ∈ l := fun p hp ↦
    let ⟨i, hi⟩ := hmemA p hp; List.mem_ofFn.mpr ⟨i, hi⟩
  have hsB : ∀ p ∈ facB.map Prod.fst, p ∈ l := fun p hp ↦
    let ⟨i, hi⟩ := hmemB p hp; List.mem_ofFn.mpr ⟨i, hi⟩
  have hsC : ∀ p ∈ facC.map Prod.fst, p ∈ l := fun p hp ↦
    let ⟨i, hi⟩ := hmemC p hp; List.mem_ofFn.mpr ⟨i, hi⟩
  refine ⟨fun p hp hpn ↦ ?_, fun p hp hpn ↦ ?_, fun p hp hpn ↦ ?_⟩
  · exact even_fac_of_not_mem hf1.ne' hf2_ne hf3_ne hprod hsA hsB
      (fun {q} hq h1 h2 ↦ dvd_prod_of_add hcop hprA (by simp : f₁ = f₁ + 0 * t ^ 2) hf2 hAB_prod
        hq h1 h2)
      (fun {q} hq h1 h3 ↦ dvd_prod_of_add hcop hprB (by simp : f₁ = f₁ + 0 * t ^ 2) hf3 hB_prod
        hq h1 h3)
      hp ((hl_iff p).mpr hpn)
  · exact even_fac_of_not_mem hf2_ne hf1.ne' hf3_ne (by rw [← hprod]; ring) hsA hsC
      (fun {q} hq h2 h1 ↦ dvd_prod_of_add hcop hprA (by simp : f₁ = f₁ + 0 * t ^ 2) hf2 hAB_prod
        hq h1 h2)
      (fun {q} hq h2 h3 ↦ dvd_prod_of_add hcop hprC hf2 hf3 hC_prod hq h2 h3)
      hp ((hl_iff p).mpr hpn)
  · exact even_fac_of_not_mem hf3_ne hf1.ne' hf2_ne (by rw [← hprod]; ring) hsB hsC
      (fun {q} hq h3 h1 ↦ dvd_prod_of_add hcop hprB (by simp : f₁ = f₁ + 0 * t ^ 2) hf3 hB_prod
        hq h1 h3)
      (fun {q} hq h3 h2 ↦ dvd_prod_of_add hcop hprC hf2 hf3 hC_prod hq h2 h3)
      hp ((hl_iff p).mpr hpn)

private lemma odd_fac_of_peelP {q n : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hm : (peelP q 256 n).2 % q ≠ 0) (he : (peelP q 256 n).1 % 2 = 1) :
    Odd (n.factorization q) := by
  have heq := peelP_eq q 256 n
  set e := (peelP q 256 n).1; set m := (peelP q 256 n).2
  have hm0 : m ≠ 0 := fun h0 ↦ hn.ne' (by rw [heq, h0, mul_zero])
  have hqm : ¬ q ∣ m := fun hd ↦ hm (Nat.mod_eq_zero_of_dvd hd)
  have hfac := congrArg (fun x : ℕ ↦ x.factorization q) heq
  rw [Nat.factorization_mul (pow_ne_zero e hq.ne_zero) hm0, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hq.factorization, Finsupp.single_eq_same,
    mul_one, Nat.factorization_eq_zero_of_not_dvd hqm, add_zero] at hfac
  rw [hfac]; exact Nat.odd_iff.mpr he

private lemma xor_decide_odd_of_sum_even {u v w : ℕ} (h : Even (u + v + w)) :
    decide (Odd w) = xor (decide (Odd u)) (decide (Odd v)) := by
  have h2 : (u + v + w) % 2 = 0 := Nat.even_iff.mp h
  simp only [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
    rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;>
    simp [hu, hv, hw] at h2 ⊢ <;> omega

private lemma dotMask_zeroRule {A B k : ℕ} (hAB : A < B) (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (tag : Fin 3) (i₀ : Fin k)
    (hchk : checkZeroRule A B ps tag i₀ = true)
    {t f₁ f₂ f₃ y : ℕ} (hcop : Nat.Coprime f₁ t) (hf1 : 0 < f₁)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i)))) :
    dotMask (zeroMask k tag i₀) (Fin.addCases b₁ b₂) = 0 := by
  set q := ps i₀
  have hq : q.Prime := hpr i₀
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hf32 : f₃ = f₂ + (B - A) * t ^ 2 := by rw [hf2, hf3]; zify [hAB.le]; ring
  have hcop2 : Nat.Coprime f₂ t := Nat.coprime_of_dvd fun p hp hp2 hpt ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp (hf2 ▸ hp2)) hpt)
  have hcop3 : Nat.Coprime f₃ t := Nat.coprime_of_dvd fun p hp hp3 hpt ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp (hf3 ▸ hp3)) hpt)
  rcases (by omega : tag.1 = 0 ∨ tag.1 = 1 ∨ tag.1 = 2) with ht0 | ht1 | ht2
  · have hchk0 : decide (A % q ≠ 0 ∧ B % q ≠ 0) = true := by
      simpa [checkZeroRule, ht0] using hchk
    simp only [decide_eq_true_eq] at hchk0
    have hqA : ¬ q ∣ A := fun hd ↦ hchk0.1 (Nat.mod_eq_zero_of_dvd hd)
    have hqB : ¬ q ∣ B := fun hd ↦ hchk0.2 (Nat.mod_eq_zero_of_dvd hd)
    have hev1 : Even (f₁.factorization q) := by
      by_cases hqf1 : q ∣ f₁
      · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqf1 h)
        have hqf2 : ¬ q ∣ f₂ := fun h ↦
          (hq.dvd_mul.mp ((Nat.dvd_add_right hqf1).mp (hf2 ▸ h))).elim hqA
            (fun h2 ↦ hqt (hq.dvd_of_dvd_pow h2))
        have hqf3 : ¬ q ∣ f₃ := fun h ↦
          (hq.dvd_mul.mp ((Nat.dvd_add_right hqf1).mp (hf3 ▸ h))).elim hqB
            (fun h2 ↦ hqt (hq.dvd_of_dvd_pow h2))
        have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q
        rwa [Nat.factorization_eq_zero_of_not_dvd hqf2,
          Nat.factorization_eq_zero_of_not_dvd hqf3] at hs
      · rw [Nat.factorization_eq_zero_of_not_dvd hqf1]; exact Even.zero
    have hb10 : b₁ i₀ = false := by simp [hb1 i₀, hev1, q]
    have hzm : zeroMask k tag i₀ = 2 ^ i₀.1 := by simp [zeroMask, ht0]
    rw [hzm, dotMask_two_pow i₀.1 (by omega)]
    change b2z (Fin.addCases b₁ b₂ (Fin.castAdd k i₀)) = 0
    rw [Fin.addCases_left, hb10, b2z_false]
  · have hchk1 : decide (A % q ≠ 0 ∧ (B - A) % q ≠ 0) = true := by
      simpa [checkZeroRule, ht1] using hchk
    simp only [decide_eq_true_eq] at hchk1
    have hqA : ¬ q ∣ A := fun hd ↦ hchk1.1 (Nat.mod_eq_zero_of_dvd hd)
    have hqC : ¬ q ∣ B - A := fun hd ↦ hchk1.2 (Nat.mod_eq_zero_of_dvd hd)
    have hev2 : Even (f₂.factorization q) := by
      by_cases hqf2 : q ∣ f₂
      · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop2 ▸ Nat.dvd_gcd hqf2 h)
        have hqf1 : ¬ q ∣ f₁ := fun h ↦
          (hq.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf2 ▸ hqf2))).elim hqA
            (fun h2 ↦ hqt (hq.dvd_of_dvd_pow h2))
        have hqf3 : ¬ q ∣ f₃ := fun h ↦
          (hq.dvd_mul.mp ((Nat.dvd_add_right hqf2).mp (hf32 ▸ h))).elim hqC
            (fun h2 ↦ hqt (hq.dvd_of_dvd_pow h2))
        have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q
        rw [Nat.factorization_eq_zero_of_not_dvd hqf1,
          Nat.factorization_eq_zero_of_not_dvd hqf3, zero_add, add_zero] at hs
        exact hs
      · rw [Nat.factorization_eq_zero_of_not_dvd hqf2]; exact Even.zero
    have hb20 : b₂ i₀ = false := by simp [hb2 i₀, hev2, q]
    have hzm : zeroMask k tag i₀ = 2 ^ (k + i₀.1) := by simp [zeroMask, ht1]
    rw [hzm, dotMask_two_pow (k + i₀.1) (by omega)]
    change b2z (Fin.addCases b₁ b₂ (Fin.natAdd k i₀)) = 0
    rw [Fin.addCases_right, hb20, b2z_false]
  · have hchk2 : decide (B % q ≠ 0 ∧ (B - A) % q ≠ 0) = true := by
      simpa [checkZeroRule, ht2] using hchk
    simp only [decide_eq_true_eq] at hchk2
    have hqB : ¬ q ∣ B := fun hd ↦ hchk2.1 (Nat.mod_eq_zero_of_dvd hd)
    have hqC : ¬ q ∣ B - A := fun hd ↦ hchk2.2 (Nat.mod_eq_zero_of_dvd hd)
    have hev3 : Even (f₃.factorization q) := by
      by_cases hqf3 : q ∣ f₃
      · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop3 ▸ Nat.dvd_gcd hqf3 h)
        have hqf1 : ¬ q ∣ f₁ := fun h ↦
          (hq.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf3 ▸ hqf3))).elim hqB
            (fun h2 ↦ hqt (hq.dvd_of_dvd_pow h2))
        have hqf2 : ¬ q ∣ f₂ := fun h ↦
          (hq.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf32 ▸ hqf3))).elim hqC
            (fun h2 ↦ hqt (hq.dvd_of_dvd_pow h2))
        have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q
        rw [Nat.factorization_eq_zero_of_not_dvd hqf1,
          Nat.factorization_eq_zero_of_not_dvd hqf2, zero_add, zero_add] at hs
        exact hs
      · rw [Nat.factorization_eq_zero_of_not_dvd hqf3]; exact Even.zero
    have hxor : xor (b₁ i₀) (b₂ i₀) = false := by
      rw [hb1 i₀, hb2 i₀]
      have h1 := xor_decide_odd_of_sum_even (sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q)
      have h3 : decide (Odd (f₃.factorization q)) = false := by simp [hev3]
      exact h1.symm.trans h3
    have hzm : zeroMask k tag i₀ = (2 ^ i₀.1) ^^^ (2 ^ (k + i₀.1)) := by simp [zeroMask, ht2]
    rw [hzm, dotMask_xor, dotMask_two_pow i₀.1 (by omega), dotMask_two_pow (k + i₀.1) (by omega)]
    change b2z (Fin.addCases b₁ b₂ (Fin.castAdd k i₀)) +
      b2z (Fin.addCases b₁ b₂ (Fin.natAdd k i₀)) = 0
    rw [Fin.addCases_left, Fin.addCases_right, ← b2z_xor, hxor, b2z_false]

private lemma dotMask_lbitRule {A B k : ℕ} (hA : 0 < A) (hAB : A < B) (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hq21 : ∀ i : Fin k, ps i < 2 ^ 21)
    (hinj : Function.Injective ps) (r : Fin 6 × Fin k × ℕ × Bool × ℕ × ℕ × List ℕ)
    (hchk : checkLbitRule A B ps r = true)
    {t f₁ f₂ f₃ y z₁ z₂ z₃ : ℕ} (hcop : Nat.Coprime f₁ t) (hf1 : 0 < f₁) (ht : 0 < t)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i))))
    (hf1' : f₁ = (∏ i : Fin k, powIf (ps i) (b₁ i)) * z₁ ^ 2)
    (hf2' : f₂ = (∏ i : Fin k, powIf (ps i) (b₂ i)) * z₂ ^ 2)
    (hf3' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2) :
    dotMask (lbitMask k r.1 r.2.1 r.2.2.2.1 r.2.2.2.2.2.1) (Fin.addCases b₁ b₂) = 0 := by
  rcases r with ⟨tag, i₀, g, cBit, cWit, bitMask, wits⟩
  set q := ps i₀
  have hq : q.Prime := hpr i₀
  have hq_21 : q < 2 ^ 21 := hq21 i₀
  have : Fact q.Prime := ⟨hq⟩
  simp only [checkLbitRule, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hdiv, hg_mod⟩, hg_nr⟩, hbm_lt⟩, hbm_i0⟩, hcWit⟩, _⟩, hwits⟩
  have hg_ne : (g : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd ↦ hg_mod (Nat.mod_eq_zero_of_dvd hd)
  have hps_lbit : ∀ i : Fin k, i ≠ i₀ → lbit q (ps i : ℤ) = b2z (bitMask.testBit i.1) :=
    fun i hi ↦ by
      have hpi_ne : ((ps i : ℤ) : ZMod q) ≠ 0 := by
        push_cast; rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        exact hi (hinj (Eq.trans (rfl : q = ps i₀)
          (((Nat.dvd_prime (hpr i)).mp hd).resolve_left hq.ne_one)).symm)
      exact lbit_of_checkSqWit hq hq_21 hg_nr hg_ne hpi_ne (hwits i hi)
  have hsum_b2 : ∑ i ∈ Finset.univ.erase i₀, b2z (b₂ i) * lbit q (ps i : ℤ) =
      dotMask (bitMask <<< k) (Fin.addCases b₁ b₂) := by
    rw [dotMask_shiftLeft]
    have h0 : b2z (bitMask.testBit i₀.1) * b2z (b₂ i₀) = 0 := by simp [hbm_i0]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ b2z (bitMask.testBit i.1) * b2z (b₂ i))
      (Finset.mem_univ i₀), h0, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hps_lbit i (Finset.mem_erase.mp hi).1, mul_comm]
  have hsum_b1 : ∑ i ∈ Finset.univ.erase i₀, b2z (b₁ i) * lbit q (ps i : ℤ) =
      dotMask bitMask (Fin.addCases b₁ b₂) := by
    rw [dotMask_low_of_lt hbm_lt]
    have h0 : b2z (bitMask.testBit i₀.1) * b2z (b₁ i₀) = 0 := by simp [hbm_i0]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ b2z (bitMask.testBit i.1) * b2z (b₁ i))
      (Finset.mem_univ i₀), h0, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hps_lbit i (Finset.mem_erase.mp hi).1, mul_comm]
  have hsum_b3 : ∑ i ∈ Finset.univ.erase i₀, b2z (xor (b₁ i) (b₂ i)) * lbit q (ps i : ℤ) =
      dotMask (bitMask ^^^ (bitMask <<< k)) (Fin.addCases b₁ b₂) := by
    rw [dotMask_xor, ← hsum_b1, ← hsum_b2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b2z_xor, add_mul]
  rcases (by omega : tag.1 = 0 ∨ tag.1 = 1 ∨ tag.1 = 2 ∨ tag.1 = 3 ∨ tag.1 = 4 ∨ tag.1 = 5) with
    ht0 | ht1 | ht2 | ht3 | ht4 | ht5
  · have hdiv0 : decide (A % q ≠ 0 ∧ B % q = 0 ∧
        (peelP q 256 B).2 % q ≠ 0 ∧ (peelP q 256 B).1 % 2 = 1) = true := by
      simpa [ht0, q] using hdiv
    simp only [decide_eq_true_eq] at hdiv0
    rcases hdiv0 with ⟨hAq, hBq, hpm, hpe⟩
    have hcWit0 : checkSqWit q g (A : ℤ) cBit cWit = true := by simpa [ht0, q] using hcWit
    have hqA : ¬ q ∣ A := fun hd ↦ hAq (Nat.mod_eq_zero_of_dvd hd)
    have hqB : q ∣ B := Nat.dvd_of_mod_eq_zero hBq
    have hoddB : Odd (B.factorization q) := odd_fac_of_peelP hq (hA.trans hAB) hpm hpe
    have hAz : ((A : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hqA
    have hlA := lbit_of_checkSqWit hq hq_21 hg_nr hg_ne hAz hcWit0
    have heq := lbit_odd_B hq hq_21 ps hpr hinj i₀ rfl hcop hqA hqB hoddB hf1 ht hf2 hf3
      hprod hb1 hb2 hf1' hf2' hf3'
    rw [hlA, hsum_b2] at heq
    have hlm : lbitMask k tag i₀ cBit bitMask =
        (if cBit then 2 ^ i₀.1 else 0) ^^^ (bitMask <<< k) := by
      simp [lbitMask, ht0]
    rw [hlm, dotMask_xor]
    cases cBit
    · simp only [Bool.false_eq_true, ↓reduceIte, b2z_false, mul_zero, zero_add] at heq ⊢
      rw [dotMask_zero, zero_add, heq]
    · simp only [↓reduceIte, b2z_true, mul_one] at heq ⊢
      rw [dotMask_two_pow i₀.1 (by omega)]
      change b2z (Fin.addCases b₁ b₂ (Fin.castAdd k i₀)) + _ = 0
      rw [Fin.addCases_left, heq]
  · have hdiv1 : decide (A % q ≠ 0 ∧ B % q = 0 ∧ cBit = false) = true := by
      simpa [ht1, q] using hdiv
    simp only [decide_eq_true_eq] at hdiv1
    rcases hdiv1 with ⟨hAq, hBq, hcF⟩
    have hcWit1 : checkSqWit q g (A : ℤ) false cWit = true := by
      simpa [ht1, q, hcF] using hcWit
    have hqA : ¬ q ∣ A := fun hd ↦ hAq (Nat.mod_eq_zero_of_dvd hd)
    have hqB : q ∣ B := Nat.dvd_of_mod_eq_zero hBq
    have hAz : ((A : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hqA
    have hlA : lbit q (A : ℤ) = 0 :=
      (lbit_of_checkSqWit hq hq_21 hg_nr hg_ne hAz hcWit1).trans b2z_false
    have heq := lbit_sqA_of_dvd_B hq hq_21 ps hpr hinj i₀ rfl hcop hqA hqB hlA hf1 hf2 hf3
      hprod hb1 hb2 hf1' hf2' hf3'
    have hlm : lbitMask k tag i₀ cBit bitMask = bitMask <<< k := by
      simp [lbitMask, ht1]
    rwa [hlm, ← hsum_b2]
  · have hdiv2 : decide (B % q ≠ 0 ∧ A % q = 0 ∧
        (peelP q 256 A).2 % q ≠ 0 ∧ (peelP q 256 A).1 % 2 = 1) = true := by
      simpa [ht2, q] using hdiv
    simp only [decide_eq_true_eq] at hdiv2
    rcases hdiv2 with ⟨hBq, hAq, hpm, hpe⟩
    have hcWit2 : checkSqWit q g (B : ℤ) cBit cWit = true := by simpa [ht2, q] using hcWit
    have hqB : ¬ q ∣ B := fun hd ↦ hBq (Nat.mod_eq_zero_of_dvd hd)
    have hqA : q ∣ A := Nat.dvd_of_mod_eq_zero hAq
    have hoddA : Odd (A.factorization q) := odd_fac_of_peelP hq hA hpm hpe
    have hBz : ((B : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hqB
    have hlB := lbit_of_checkSqWit hq hq_21 hg_nr hg_ne hBz hcWit2
    have heq := lbit_odd_A hq hq_21 ps hpr hinj i₀ rfl hcop hqB hqA hoddA hf1 ht hf2 hf3
      hprod hb1 hb2 hf1' hf2' hf3'
    rw [hlB, hsum_b3] at heq
    have hlm : lbitMask k tag i₀ cBit bitMask =
        (if cBit then 2 ^ i₀.1 else 0) ^^^ bitMask ^^^ (bitMask <<< k) := by
      simp [lbitMask, ht2]
    rw [hlm, Nat.xor_assoc, dotMask_xor]
    cases cBit
    · simp only [Bool.false_eq_true, ↓reduceIte, b2z_false, mul_zero, zero_add] at heq ⊢
      rw [dotMask_zero, zero_add, heq]
    · simp only [↓reduceIte, b2z_true, mul_one] at heq ⊢
      rw [dotMask_two_pow i₀.1 (by omega)]
      change b2z (Fin.addCases b₁ b₂ (Fin.castAdd k i₀)) + _ = 0
      rw [Fin.addCases_left, heq]
  · have hdiv3 : decide (B % q ≠ 0 ∧ A % q = 0 ∧ cBit = false) = true := by
      simpa [ht3, q] using hdiv
    simp only [decide_eq_true_eq] at hdiv3
    rcases hdiv3 with ⟨hBq, hAq, hcF⟩
    have hcWit3 : checkSqWit q g (B : ℤ) false cWit = true := by
      simpa [ht3, q, hcF] using hcWit
    have hqB : ¬ q ∣ B := fun hd ↦ hBq (Nat.mod_eq_zero_of_dvd hd)
    have hqA : q ∣ A := Nat.dvd_of_mod_eq_zero hAq
    have hBz : ((B : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hqB
    have hlB : lbit q (B : ℤ) = 0 :=
      (lbit_of_checkSqWit hq hq_21 hg_nr hg_ne hBz hcWit3).trans b2z_false
    have heq := lbit_sqB_of_dvd_A hq hq_21 ps hpr hinj i₀ rfl hcop hqB hqA hlB hf1 hf2 hf3
      hprod hb1 hb2 hf1' hf2' hf3'
    have hlm : lbitMask k tag i₀ cBit bitMask = bitMask ^^^ (bitMask <<< k) := by
      simp [lbitMask, ht3]
    rwa [hlm, ← hsum_b3]
  · have hdiv4 : decide (A % q ≠ 0 ∧ (B - A) % q = 0 ∧
        (peelP q 256 (B - A)).2 % q ≠ 0 ∧ (peelP q 256 (B - A)).1 % 2 = 1) = true := by
      simpa [ht4, q] using hdiv
    simp only [decide_eq_true_eq] at hdiv4
    rcases hdiv4 with ⟨hAq, hCq, hpm, hpe⟩
    have hcWit4 : checkSqWit q g (-((A : ℕ) : ℤ)) cBit cWit = true := by
      simpa [ht4, q] using hcWit
    have hqA : ¬ q ∣ A := fun hd ↦ hAq (Nat.mod_eq_zero_of_dvd hd)
    have hqC : q ∣ B - A := Nat.dvd_of_mod_eq_zero hCq
    have hoddC : Odd ((B - A).factorization q) :=
      odd_fac_of_peelP hq (Nat.sub_pos_of_lt hAB) hpm hpe
    have hNegAz : ((-((A : ℕ) : ℤ) : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; exact hqA
    have hlNegA := lbit_of_checkSqWit hq hq_21 hg_nr hg_ne hNegAz hcWit4
    have heq := lbit_odd_B_diff hq hq_21 ps hpr hinj i₀ rfl hcop hqA hqC hoddC hAB hf1 ht hf2 hf3
      hprod hb1 hb2 hf1' hf2' hf3'
    rw [hlNegA, hsum_b1] at heq
    have hlm : lbitMask k tag i₀ cBit bitMask =
        (if cBit then 2 ^ (k + i₀.1) else 0) ^^^ bitMask := by
      simp [lbitMask, ht4]
    rw [hlm, dotMask_xor]
    cases cBit
    · simp only [Bool.false_eq_true, ↓reduceIte, b2z_false, mul_zero, zero_add] at heq ⊢
      rw [dotMask_zero, zero_add, heq]
    · simp only [↓reduceIte, b2z_true, mul_one] at heq ⊢
      rw [dotMask_two_pow (k + i₀.1) (by omega)]
      change b2z (Fin.addCases b₁ b₂ (Fin.natAdd k i₀)) + _ = 0
      rw [Fin.addCases_right, heq]
  · have hdiv5 : decide (A % q ≠ 0 ∧ (B - A) % q = 0 ∧ cBit = false) = true := by
      simpa [ht5, q] using hdiv
    simp only [decide_eq_true_eq] at hdiv5
    rcases hdiv5 with ⟨hAq, hCq, hcF⟩
    have hcWit5 : checkSqWit q g (-((A : ℕ) : ℤ)) false cWit = true := by
      simpa [ht5, q, hcF] using hcWit
    have hqA : ¬ q ∣ A := fun hd ↦ hAq (Nat.mod_eq_zero_of_dvd hd)
    have hqC : q ∣ B - A := Nat.dvd_of_mod_eq_zero hCq
    have hNegAz : ((-((A : ℕ) : ℤ) : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; exact hqA
    have hlNegA : lbit q (-((A : ℕ) : ℤ)) = 0 :=
      (lbit_of_checkSqWit hq hq_21 hg_nr hg_ne hNegAz hcWit5).trans b2z_false
    have heq := lbit_sqNegA_of_dvd_diff hq hq_21 ps hpr hinj i₀ rfl hcop hqA hqC hlNegA hAB hf1
      hf2 hf3 hprod hb1 hb2 hf1' hf2' hf3'
    have hlm : lbitMask k tag i₀ cBit bitMask = bitMask := by
      simp [lbitMask, ht5]
    rwa [hlm, ← hsum_b1]

end WitnessRules

section RankCertTheorems

private lemma diag_padic_parity_nat {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    (p : ℕ) (hp : p.Prime) {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y)
    (hy : y ≠ 0) {t f : ℕ} (hf0 : 0 < f) (ht0 : 0 < t) (hxf : x = (f : ℚ) / (t : ℚ) ^ 2) :
    diagV0 A B hA hAB p hp (.some x y hns) = (f.factorization p : ZMod 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have htq : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht0.ne'
  rw [diagV0_some_eq hA hAB p hp hns hy, hxf,
    padicValRat.div (Nat.cast_ne_zero.mpr hf0.ne') (pow_ne_zero 2 htq), sq,
    padicValRat.mul htq htq, padicValRat.of_nat, padicValRat.of_nat,
    Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul, sub_zero]

private lemma diagVA_padic_parity_nat {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    (p : ℕ) (hp : p.Prime) {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y)
    (hy : y ≠ 0) {t f : ℕ} (hf0 : 0 < f) (ht0 : 0 < t) (hxf : x + A = (f : ℚ) / (t : ℚ) ^ 2) :
    diagVA A B hA hAB p hp (.some x y hns) = (f.factorization p : ZMod 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have htq : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht0.ne'
  rw [diagVA_some_eq hA hAB p hp hns hy, hxf,
    padicValRat.div (Nat.cast_ne_zero.mpr hf0.ne') (pow_ne_zero 2 htq), sq,
    padicValRat.mul htq htq, padicValRat.of_nat, padicValRat.of_nat,
    Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul, sub_zero]

private lemma natCast_zmod2_eq_decide_odd (n : ℕ) : (n : ZMod 2) = b2z (decide (Odd n)) := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [Nat.odd_iff, h]
  · simp only [Nat.odd_iff, h, decide_true, b2z_true]; decide

private lemma dotMask_xorNats_ofFn {n : ℕ} :
    ∀ {k : ℕ} (f : Fin k → ℕ) (b : Fin n → Bool),
      dotMask (xorNats (List.ofFn f)) b = ∑ j : Fin k, dotMask (f j) b
  | 0, _, _ => by simp [xorNats, dotMask_zero]
  | _ + 1, f, b => by
      rw [List.ofFn_succ, xorNats, dotMask_xor, dotMask_xorNats_ofFn, Fin.sum_univ_succ]

private lemma dotMask_mod8Mask {A B k : ℕ} (hAB : A < B)
    (ps : Fin k → ℕ) (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₂ : Fin k) (hps2 : ps i₂ = 2) (hA1 : A % 8 = 1) (hB32 : 32 ∣ B)
    {t f₁ f₂ f₃ y z₁ z₂ z₃ : ℕ} (hcop : Nat.Coprime f₁ t) (hf1 : 0 < f₁) (_ht : 0 < t)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2)
    (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i))))
    (hf1' : f₁ = (∏ i : Fin k, powIf (ps i) (b₁ i)) * z₁ ^ 2)
    (hf2' : f₂ = (∏ i : Fin k, powIf (ps i) (b₂ i)) * z₂ ^ 2)
    (hf3' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2)
    (hb1_0 : b₁ i₂ = false) :
    dotMask (mod8Mask k ps i₂) (Fin.addCases b₁ b₂) = 0 := by
  have h2p : Nat.Prime 2 := by decide
  have hA8 : (A : ZMod 8) = 1 := by
    rw [← ZMod.natCast_mod A 8, hA1]; rfl
  have hA_odd : ¬ 2 ∣ A := fun ⟨q, hq⟩ ↦ by omega
  have hC_odd : ¬ 2 ∣ B - A := fun ⟨q, hq⟩ ↦ by obtain ⟨qB, hqB⟩ := hB32; omega
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hf32 : f₃ = f₂ + (B - A) * t ^ 2 := by rw [hf2, hf3]; zify [hAB.le]; ring
  have hcop2 : Nat.Coprime f₂ t := Nat.coprime_of_dvd fun p hp hp2 hpt ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp (hf2 ▸ hp2)) hpt)
  have hev1 : Even (f₁.factorization 2) := by
    by_contra hodd
    have hb1_t : b₁ i₂ = true := by simp [hb1 i₂, hps2, Nat.not_even_iff_odd.mp hodd]
    rw [hb1_0] at hb1_t; exact absurd hb1_t (by decide)
  have hev2 : Even (f₂.factorization 2) := by
    by_cases h2f2 : 2 ∣ f₂
    · have h2t : ¬ 2 ∣ t := fun h ↦ h2p.not_dvd_one (hcop2 ▸ Nat.dvd_gcd h2f2 h)
      have h2f1 : ¬ 2 ∣ f₁ := fun h ↦
        (h2p.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf2 ▸ h2f2))).elim hA_odd
          (fun h2 ↦ h2t (h2p.dvd_of_dvd_pow h2))
      have h2f3 : ¬ 2 ∣ f₃ := fun h ↦
        (h2p.dvd_mul.mp ((Nat.dvd_add_right h2f2).mp (hf32 ▸ h))).elim hC_odd
          (fun h2 ↦ h2t (h2p.dvd_of_dvd_pow h2))
      have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod 2
      rwa [Nat.factorization_eq_zero_of_not_dvd h2f1,
        Nat.factorization_eq_zero_of_not_dvd h2f3, zero_add, add_zero] at hs
    · rw [Nat.factorization_eq_zero_of_not_dvd h2f2]; exact Even.zero
  have hb2_0 : b₂ i₂ = false := by simp [hb2 i₂, hps2, hev2]
  have hb3_0 : xor (b₁ i₂) (b₂ i₂) = false := by simp [hb1_0, hb2_0]
  set b₃ := fun i ↦ xor (b₁ i) (b₂ i)
  have h2_nd1 := not_dvd_prod_powIf h2p ps hpr hinj i₂ hps2 b₁ hb1_0
  have h2_nd3 := not_dvd_prod_powIf h2p ps hpr hinj i₂ hps2 b₃ hb3_0
  have hmul_eq : (∏ i, powIf (ps i) (b₁ i)) * (∏ i, powIf (ps i) (b₃ i)) =
      (∏ i, powIf (ps i) (b₂ i)) * (∏ i, powIf (ps i) (b₁ i && b₃ i)) ^ 2 := by
    have h := prod_powIf_mul_eq_xor ps b₁ b₃
    have hxor : ∀ i, xor (b₁ i) (b₃ i) = b₂ i := fun i ↦ by
      dsimp only [b₃]; cases b₁ i <;> cases b₂ i <;> rfl
    simpa [hxor] using h
  have h2k := not_dvd_prod_powIf h2p ps hpr hinj i₂ hps2 (fun i ↦ b₁ i && b₃ i) (by simp [hb1_0])
  have hu2_one := even_zmod8_one_of_32_dvd_B hcop hA8 hB32 hf1 hf2 hf3 hf1' hf2' hf3' hev1
    h2_nd1 h2_nd3 hmul_eq h2k
  have hodd_ps : ∀ i : Fin k, i ≠ i₂ → ¬ 2 ∣ ps i := fun i hi hd ↦
    hi (hinj (hps2.trans (((Nat.dvd_prime (hpr i)).mp hd).resolve_left h2p.ne_one)).symm)
  have hsum := zmod8bit57_prod_powIf_erase ps b₂ i₂ hb2_0 hodd_ps hu2_one
  rw [mod8Mask, dotMask_xorNats_ofFn]
  have hterm : ∀ j : Fin k,
      dotMask (if j ≠ i₂ ∧ (ps j % 8 = 5 ∨ ps j % 8 = 7) then 2 ^ (k + j.1) else 0)
        (Fin.addCases b₁ b₂) =
      if j = i₂ then 0 else b2z (b₂ j) * zmod8bit57 (ps j) := fun j ↦ by
    by_cases hji : j = i₂
    · subst hji; simp [dotMask_zero]
    · by_cases h57 : ps j % 8 = 5 ∨ ps j % 8 = 7
      · have hlt : k + j.1 < k + k := Nat.add_lt_add_left j.2 k
        simp only [hji, ne_eq, not_false_eq_true, h57, and_self, ↓reduceIte,
          dotMask_two_pow (k + j.1) hlt]
        change b2z (Fin.addCases b₁ b₂ (Fin.natAdd k j)) = b2z (b₂ j) * zmod8bit57 (ps j)
        rw [Fin.addCases_right]
        have hz1 : zmod8bit57 (ps j) = 1 := by simp only [zmod8bit57_def, h57, ↓reduceIte]
        rw [hz1, mul_one]
      · simp only [hji, ne_eq, not_false_eq_true, h57, and_false, ↓reduceIte, dotMask_zero]
        have hz0 : zmod8bit57 (ps j) = 0 := by simp only [zmod8bit57_def, h57, ↓reduceIte]
        rw [hz0, mul_zero]
  calc ∑ j : Fin k, dotMask _ (Fin.addCases b₁ b₂)
      = ∑ j : Fin k, (if j = i₂ then 0 else b2z (b₂ j) * zmod8bit57 (ps j)) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ∑ j ∈ Finset.univ.erase i₂, b2z (b₂ j) * zmod8bit57 (ps j) := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun j ↦ if j = i₂ then 0 else b2z (b₂ j) * zmod8bit57 (ps j)) (Finset.mem_univ i₂)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i₂ := (Finset.mem_erase.mp hj).1
          simp only [hne, ↓reduceIte]
    _ = 0 := hsum

/-- Master kernel-decidable upper rank bound certificate for `diagQ A B`. -/
theorem diag_finrank_le_of_upper_cert {A B k r : ℕ} (hA : 0 < A) (hAB : A < B)
    (ps : Fin k → ℕ) (hmono : StrictMono ps) (hpr : ∀ i : Fin k, (ps i).Prime)
    (hq21 : ∀ i : Fin k, ps i < 2 ^ 21)
    (spec : Fin (r + 1) → Bool × Fin k)
    (facA facB facC : List (ℕ × ℕ))
    (hfac : checkFactors A B ps facA facB facC = true)
    (zeroRules : List (Fin 3 × Fin k))
    (hzero : ∀ zr ∈ zeroRules, checkZeroRule A B ps zr.1 zr.2 = true)
    (lbitRules : List (Fin 6 × Fin k × ℕ × Bool × ℕ × ℕ × List ℕ))
    (hlbit : ∀ lr ∈ lbitRules, checkLbitRule A B ps lr = true)
    (mod8Opt : Option (Fin k × List ℕ)) (expectedAll : List ℕ)
    (hmasks :
      zeroRules.map (fun zr ↦ zeroMask k zr.1 zr.2) ++
      lbitRules.map (fun lr ↦ lbitMask k lr.1 lr.2.1 lr.2.2.2.1 lr.2.2.2.2.2.1) ++
      (match mod8Opt with | none => [] | some (i₂, _) => [mod8Mask k ps i₂]) ++
      List.ofFn (fun j : Fin (r + 1) ↦ projMask k (spec j)) = expectedAll)
    (hmod8 : checkMod8Opt A B ps (zeroRules.length + lbitRules.length) expectedAll mod8Opt = true)
    (L_idxs : Fin (k + k) → List ℕ)
    (hL : checkMaskInv k expectedAll L_idxs = true)
    (hptA : (∃ R : (diagQ A B).toAffine.Point, 2 • R = diagPtA A B hA hAB) ∨
      diagHom A B hA hAB (fun j ↦ ((spec j).1, ps (spec j).2))
        (fun j ↦ hpr (spec j).2) (diagPtA A B hA hAB) ≠ 0) :
    Module.finrank ℤ (diagQ A B).toAffine.Point ≤ r := by
  let spec' : Fin (r + 1) → Bool × ℕ := fun j ↦ ((spec j).1, ps (spec j).2)
  let hpr' : ∀ j : Fin (r + 1), (spec' j).2.Prime := fun j ↦ hpr (spec j).2
  let Φ := diagHom A B hA hAB spec' hpr'
  refine diag_finrank_le_of_ker hA hAB Φ (by omega) fun Q hQ ↦ ?_
  rw [AddMonoidHom.mem_ker] at hQ
  change ∃ R : (diagQ A B).toAffine.Point, 2 • R = Q
  cases Q with
  | zero => exact ⟨0, nsmul_zero 0⟩
  | @some x y hns =>
    by_cases hy : y = 0
    · subst hy
      have h2Q : 2 • (Point.some x 0 hns : (diagQ A B).toAffine.Point) = 0 := by
        rw [two_nsmul, Point.add_self_of_Y_eq (by simp [negY])]
      rcases eq_zero_or_diagPt_of_two_nsmul_eq_zero hA hAB h2Q with h0 | hA' | hB' | hC'
      · exact absurd h0 (Point.some_ne_zero _)
      · rw [hA'] at hQ ⊢
        rcases hptA with ⟨R, hR⟩ | hne
        · exact ⟨R, hR⟩
        · exact absurd hQ hne
      · have hs0 := congrFun hQ 0
        rw [hB', diagHom_zero, diagS0_ptB] at hs0
        exact absurd hs0 (by decide : (1 : ZMod 2) ≠ 0)
      · have hs0 := congrFun hQ 0
        rw [hC', diagHom_zero, diagS0_ptC] at hs0
        exact absurd hs0 (by decide : (1 : ZMod 2) ≠ 0)
    · have hx_pos : 0 < x := by
        rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
        · have hs0 := congrFun hQ 0
          rw [diagHom_zero, diagS0_some_neg hA hAB hns hy hxlt] at hs0
          exact absurd hs0 (by decide : (1 : ZMod 2) ≠ 0)
        · have h0 := (diagQ_equation_iff A B 0 y).mp hns.left
          rw [zero_mul, zero_mul] at h0
          exact absurd (sq_eq_zero_iff.mp h0) hy
        · exact hxgt
      obtain ⟨f₁, f₂, f₃, t, hf1, ht, hcop, hf2, hf3, hprod, hxf, hxAf, hxBf⟩ :=
        diag_rat_cross hA hAB hns hx_pos
      have hf2_pos : 0 < f₂ := by omega
      have hf3_pos : 0 < f₃ := by omega
      obtain ⟨hev1, hev2, hev3⟩ := even_outside_of_checkFactors hAB ps hpr facA facB facC
        hfac hcop hf1 ht hf2 hf3 hprod
      obtain ⟨z₁, hz₁⟩ := peel_fin_primes ps hf1 hmono.injective hpr hev1
      obtain ⟨z₂, hz₂⟩ := peel_fin_primes ps hf2_pos hmono.injective hpr hev2
      obtain ⟨z₃, hz₃⟩ := peel_fin_primes ps hf3_pos hmono.injective hpr hev3
      set b₁ : Fin k → Bool := fun i ↦ decide (Odd (f₁.factorization (ps i)))
      set b₂ : Fin k → Bool := fun i ↦ decide (Odd (f₂.factorization (ps i)))
      have hf2_ne : f₂ ≠ 0 := hf2_pos.ne'
      have hf3_ne : f₃ ≠ 0 := hf3_pos.ne'
      have hz₃' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2 := by
        have hxor : ∀ i : Fin k,
            decide (Odd (f₃.factorization (ps i))) = xor (b₁ i) (b₂ i) := fun i ↦
          xor_decide_odd_of_sum_even
            (sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod (ps i))
        simpa only [hxor] using hz₃
      let b : Fin (k + k) → Bool := Fin.addCases b₁ b₂
      have hcong_zero : ∀ m ∈ zeroRules.map (fun zr ↦ zeroMask k zr.1 zr.2) ++
          lbitRules.map (fun lr ↦ lbitMask k lr.1 lr.2.1 lr.2.2.2.1 lr.2.2.2.2.2.1),
          dotMask m b = 0 := by
        intro m hm
        rw [List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨zr, hzr, rfl⟩ := List.mem_map.mp hm
          exact dotMask_zeroRule hAB ps hpr zr.1 zr.2 (hzero zr hzr) hcop hf1 hf2 hf3 hprod
            (fun _ ↦ rfl) (fun _ ↦ rfl)
        · obtain ⟨lr, hlr, rfl⟩ := List.mem_map.mp hm
          exact dotMask_lbitRule hA hAB ps hpr hq21 hmono.injective lr (hlbit lr hlr) hcop hf1 ht
            hf2 hf3 hprod (fun _ ↦ rfl) (fun _ ↦ rfl) hz₁ hz₂ hz₃'
      have hmod8_zero : ∀ m ∈ (match mod8Opt with
          | none => []
          | some (i₂, _) => [mod8Mask k ps i₂]), dotMask m b = 0 := by
        rcases mod8Opt with _ | ⟨i₂, v₀⟩
        · intro m hm; simp at hm
        · simp only [checkMod8Opt, decide_eq_true_eq] at hmod8
          rcases hmod8 with ⟨hps2, hA1, hB32, hv₀_lt, hv₀_eq⟩
          have hb1_0 : b₁ i₂ = false := by
            have hd0 : dotMask (2 ^ i₂.1) b = 0 := by
              rw [← hv₀_eq]
              refine dotMask_xorNats _ b fun m hm ↦ ?_
              obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hm
              have hlt := hv₀_lt idx hidx
              have hm_eq : expectedAll.getD idx 0 =
                  (zeroRules.map (fun zr ↦ zeroMask k zr.1 zr.2) ++
                    lbitRules.map (fun lr ↦
                      lbitMask k lr.1 lr.2.1 lr.2.2.2.1 lr.2.2.2.2.2.1))[idx]'
                    (by simpa using hlt) := by
                have hlt2 : idx < (zeroRules.map (fun zr ↦ zeroMask k zr.1 zr.2) ++
                    lbitRules.map (fun lr ↦
                      lbitMask k lr.1 lr.2.1 lr.2.2.2.1 lr.2.2.2.2.2.1)).length := by
                  simpa using hlt
                have hex : expectedAll =
                    (zeroRules.map (fun zr ↦ zeroMask k zr.1 zr.2) ++
                      lbitRules.map (fun lr ↦
                        lbitMask k lr.1 lr.2.1 lr.2.2.2.1 lr.2.2.2.2.2.1)) ++
                    ([mod8Mask k ps i₂] ++
                      List.ofFn (fun j : Fin (r + 1) ↦ projMask k (spec j))) :=
                  hmasks.symm.trans (List.append_assoc _ _ _)
                have hlt3 : idx < expectedAll.length := by
                  rw [hex, List.length_append]
                  exact Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)
                rw [List.getD_eq_getElem _ _ hlt3]
                have hget : expectedAll[idx] =
                    ((zeroRules.map (fun zr ↦ zeroMask k zr.1 zr.2) ++
                      lbitRules.map (fun lr ↦
                        lbitMask k lr.1 lr.2.1 lr.2.2.2.1 lr.2.2.2.2.2.1)) ++
                    ([mod8Mask k ps i₂] ++
                      List.ofFn (fun j : Fin (r + 1) ↦ projMask k (spec j))))[idx]'
                      (by
                        rw [List.length_append]
                        exact Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)) := by
                  congr 1
                exact hget.trans (List.getElem_append_left hlt2)
              rw [hm_eq]
              exact hcong_zero _ (List.getElem_mem _)
            rw [dotMask_two_pow i₂.1 (by omega)] at hd0
            have hd0' : b2z (Fin.addCases b₁ b₂ (Fin.castAdd k i₂)) = 0 := hd0
            rw [Fin.addCases_left] at hd0'
            cases hb : b₁ i₂ <;> simp [hb] at hd0' ⊢
          intro m hm
          simp only [List.mem_singleton] at hm
          subst hm
          exact dotMask_mod8Mask hAB ps hpr hmono.injective i₂ hps2 hA1 hB32 hcop hf1 ht
            hf2 hf3 hprod (fun _ ↦ rfl) (fun _ ↦ rfl) hz₁ hz₂ hz₃' hb1_0
      have hproj_zero : ∀ m ∈ List.ofFn (fun j : Fin (r + 1) ↦ projMask k (spec j)),
          dotMask m b = 0 := by
        intro m hm
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
        have hj := congrFun hQ j.succ
        rw [diagHom_succ] at hj
        change (if (spec j).1 then diagVA A B hA hAB (ps (spec j).2) (hpr (spec j).2)
          (.some x y hns)
          else diagV0 A B hA hAB (ps (spec j).2) (hpr (spec j).2) (.some x y hns)) = 0 at hj
        cases hs : (spec j).1
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hj
          rw [diag_padic_parity_nat hA hAB _ (hpr _) hns hy hf1 ht hxf,
            natCast_zmod2_eq_decide_odd] at hj
          rw [projMask, hs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hltj : (spec j).2.1 < k + k := Nat.lt_of_lt_of_le (spec j).2.2 (Nat.le_add_right k k)
          rw [dotMask_two_pow (spec j).2.1 hltj]
          change b2z (Fin.addCases b₁ b₂ (Fin.castAdd k (spec j).2)) = 0
          rw [Fin.addCases_left]
          exact hj
        · simp only [hs, ↓reduceIte] at hj
          rw [diagVA_padic_parity_nat hA hAB _ (hpr _) hns hy hf2_pos ht hxAf,
            natCast_zmod2_eq_decide_odd] at hj
          rw [projMask, hs]
          simp only [↓reduceIte]
          have hltj : k + (spec j).2.1 < k + k := Nat.add_lt_add_left (spec j).2.2 k
          rw [dotMask_two_pow (k + (spec j).2.1) hltj]
          change b2z (Fin.addCases b₁ b₂ (Fin.natAdd k (spec j).2)) = 0
          rw [Fin.addCases_right]
          exact hj
      have hall_zero : ∀ idx : Fin expectedAll.length,
          dotMask (expectedAll.getD idx.1 0) b = 0 := by
        intro idx
        rw [List.getD_eq_getElem _ _ idx.2]
        have hmem : expectedAll[idx.1] ∈ expectedAll := List.getElem_mem idx.2
        have hmem' : expectedAll[idx.1] ∈
            zeroRules.map (fun zr ↦ zeroMask k zr.1 zr.2) ++
            lbitRules.map (fun lr ↦ lbitMask k lr.1 lr.2.1 lr.2.2.2.1 lr.2.2.2.2.2.1) ++
            (match mod8Opt with | none => [] | some (i₂, _) => [mod8Mask k ps i₂]) ++
            List.ofFn (fun j : Fin (r + 1) ↦ projMask k (spec j)) :=
          hmasks ▸ hmem
        simp only [List.mem_append] at hmem'
        rcases hmem' with ((hmem' | hmem') | hmem') | hmem'
        · exact hcong_zero _ (List.mem_append_left _ hmem')
        · exact hcong_zero _ (List.mem_append_right _ hmem')
        · exact hmod8_zero _ hmem'
        · exact hproj_zero _ hmem'
      simp only [checkMaskInv, decide_eq_true_eq] at hL
      have hbf : ∀ c : Fin (k + k), b c = false := by
        refine eq_false_of_dotMask_inv b
          (fun idx : Fin expectedAll.length ↦ expectedAll.getD idx.1 0)
          (fun c ↦ (L_idxs c).pmap (fun i hi ↦ ⟨i, hi⟩) (fun i hi ↦ (hL c).1 i hi))
          hall_zero fun c ↦ ?_
        have hmap : List.map (fun idx : Fin expectedAll.length ↦ expectedAll.getD idx.1 0)
            (List.pmap (fun i hi ↦ ⟨i, hi⟩) (L_idxs c) (fun i hi ↦ (hL c).1 i hi)) =
            (L_idxs c).map (fun idx ↦ expectedAll.getD idx 0) := by
          have hgen : ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < expectedAll.length),
              List.map (fun idx : Fin expectedAll.length ↦ expectedAll.getD idx.1 0)
                (List.pmap (fun i hi ↦ ⟨i, hi⟩) l hl) =
              l.map (fun idx ↦ expectedAll.getD idx 0) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a t ih =>
              rw [List.pmap_cons, List.map_cons, List.map_cons,
                ih (fun i hi ↦ hl i (List.mem_cons_of_mem a hi))]
          exact hgen (L_idxs c) (fun i hi ↦ (hL c).1 i hi)
        rw [hmap]
        exact (hL c).2
      have hb1_all : ∀ i : Fin k, b₁ i = false := fun i ↦ by
        simpa [b, Fin.addCases_left] using hbf (Fin.castAdd k i)
      have hb2_all : ∀ i : Fin k, b₂ i = false := fun i ↦ by
        have h1 := hbf (Fin.natAdd k i)
        change Fin.addCases b₁ b₂ (Fin.natAdd k i) = false at h1
        rwa [Fin.addCases_right] at h1
      have hf1_sq : f₁ = z₁ ^ 2 := by
        have h1 : ∏ i : Fin k, powIf (ps i) (b₁ i) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by rw [hb1_all i, powIf_false]
        rw [hz₁, h1, one_mul]
      have hf2_sq : f₂ = z₂ ^ 2 := by
        have h2 : ∏ i : Fin k, powIf (ps i) (b₂ i) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by rw [hb2_all i, powIf_false]
        rw [hz₂, h2, one_mul]
      have hf3_sq : f₃ = z₃ ^ 2 := by
        have h3 : ∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i)) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by rw [hb1_all i, hb2_all i]; rfl
        rw [hz₃', h3, one_mul]
      refine diag_exists_two_nsmul_of_squares hA hAB hns ?_ ?_ ?_
      · exact ⟨(z₁ : ℚ) / t, by rw [hxf, hf1_sq]; push_cast; ring⟩
      · exact ⟨(z₂ : ℚ) / t, by rw [hxAf, hf2_sq]; push_cast; ring⟩
      · exact ⟨(z₃ : ℚ) / t, by rw [hxBf, hf3_sq]; push_cast; ring⟩

/-- Master kernel-decidable lower rank bound certificate for `diagQ A B`. -/
theorem diag_finrank_ge_of_ptData {A B k r : ℕ} (hA : 0 < A) (hAB : A < B)
    (ps : Fin k → ℕ) (hpr : ∀ i : Fin k, (ps i).Prime)
    (spec : Fin (r + 1) → Bool × Fin k)
    (T₀ T₁ : (diagQ A B).toAffine.Point)
    (Tmat : Fin (r + 2) → Fin 2 → Bool)
    (hvanish : ∀ φ : (diagQ A B).toAffine.Point →+ ZMod 2,
      φ T₀ = 0 → φ T₁ = 0 → ∀ Q : (diagQ A B).toAffine.Point, IsOfFinAddOrder Q → φ Q = 0)
    (hT0 : ∀ m : Fin (r + 2),
      diagHom A B hA hAB (fun j ↦ ((spec j).1, ps (spec j).2)) (fun j ↦ hpr (spec j).2) T₀ m =
        b2z (Tmat m 0))
    (hT1 : ∀ m : Fin (r + 2),
      diagHom A B hA hAB (fun j ↦ ((spec j).1, ps (spec j).2)) (fun j ↦ hpr (spec j).2) T₁ m =
        b2z (Tmat m 1))
    (ptData : Fin r → ℤ × ℤ × ℕ × ℕ) (Pmat : Fin (r + 2) → Fin r → Bool)
    (hchkPts : ∀ j : Fin r,
      checkPtData A B (fun i ↦ ((spec i).1, ps (spec i).2)) (fun m ↦ Pmat m j) (ptData j) = true)
    (L : Fin r → Fin (r + 2) → Bool)
    (hLT : ∀ i : Fin r, ∀ c : Fin 2, foldXor (fun m : Fin (r + 2) ↦ L i m && Tmat m c) = false)
    (hLP : ∀ i j : Fin r, foldXor (fun m : Fin (r + 2) ↦ L i m && Pmat m j) = decide (i = j)) :
    r ≤ Module.finrank ℤ (diagQ A B).toAffine.Point := by
  let spec' : Fin (r + 1) → Bool × ℕ := fun j ↦ ((spec j).1, ps (spec j).2)
  let hpr' : ∀ j : Fin (r + 1), (spec' j).2.Prime := fun j ↦ hpr (spec j).2
  have hpt : ∀ j : Fin r, (ptData j).1 ≠ 0 ∧ (ptData j).2.1 ≠ 0 ∧
      (ptData j).2.2.1 ≠ 0 ∧ (ptData j).2.2.2 ≠ 0 ∧
      (ptData j).2.1 ^ 2 * ((ptData j).2.2.1 : ℤ) ^ 3 =
        (ptData j).1 * ((ptData j).1 + (A : ℤ) * (ptData j).2.2.1) *
          ((ptData j).1 + (B : ℤ) * (ptData j).2.2.1) * ((ptData j).2.2.2 : ℤ) ^ 2 ∧
      diagHomCheck A spec' (ptData j).1 (ptData j).2.2.1 = true ∧
      (∀ m : Fin (r + 2), diagHomBit A spec' (ptData j).1 (ptData j).2.2.1 m = Pmat m j) := by
    intro j
    have h := hchkPts j
    simp only [checkPtData, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2, h.1.2, h.2⟩
  let P : Fin r → (diagQ A B).toAffine.Point := fun j ↦
    ptOfInts A B hA hAB (ptData j).1 (ptData j).2.1 (ptData j).2.2.1 (ptData j).2.2.2
      (hpt j).2.2.1 (hpt j).2.2.2.1 (hpt j).2.2.2.2.1
  refine diag_finrank_ge_of_block_inv hA hAB (diagHom A B hA hAB spec' hpr') T₀ T₁ P
    Tmat Pmat L hvanish hT0 hT1 (fun m j ↦ ?_) hLT hLP
  rw [diagHom_ptOfInts hA hAB spec' hpr' (hpt j).1 (hpt j).2.1 (hpt j).2.2.1 (hpt j).2.2.2.1
      (hpt j).2.2.2.2.1 (hpt j).2.2.2.2.2.1 m, (hpt j).2.2.2.2.2.2 m]

/-- Transport `R0 : (diagQ A B).toAffine.Point` with `2 • R0 = diagPtA` across equalities
`A = A'`, `B = B'` preserving `2 • R = diagPtA` and `diagHom`. -/
theorem diag_halfPtA_cast {A B A' B' : ℕ} (hA : 0 < A) (hAB : A < B)
    (hA' : 0 < A') (hAB' : A' < B') (eA : A = A') (eB : B = B')
    (R0 : (diagQ A B).toAffine.Point) (h2R0 : 2 • R0 = diagPtA A B hA hAB) :
    ∃ R : (diagQ A' B').toAffine.Point,
      2 • R = diagPtA A' B' hA' hAB' ∧
      (∀ {k : ℕ} (spec' : Fin k → Bool × ℕ) (hpr' : ∀ j, (spec' j).2.Prime) (m : Fin (k + 1)),
        diagHom A' B' hA' hAB' spec' hpr' R m = diagHom A B hA hAB spec' hpr' R0 m) := by
  subst eA eB
  exact ⟨R0, h2R0, fun _ _ _ ↦ rfl⟩

end RankCertTheorems

end Papers.arxiv_2105_07293

end
