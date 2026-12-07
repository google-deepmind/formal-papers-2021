module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Adi Shraibman, "Larger
   Corner-Free Sets from Better NOF Exactly-$N$ Protocols", arXiv:2102.00421,
   https://arxiv.org/abs/2102.00421. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.NumberOnForehead
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector-Addition NOF Protocol and Base-$q$ Carry Calculus

This module formalizes the algebraic vector-addition protocol and base-$q$ digit/carry calculus
from Section 2 of Linial and Shraibman ("Larger Corner-Free Sets from Better NOF Exactly-$N$
Protocols", `arXiv:2102.00421v2`) under standard Lean axioms:

1. **Binary encoding of bounded integers**: `encodeNatBits` and `decodeNatBits` provide an explicit
   $b$-bit blackboard encoding and decoding for natural numbers below $2^b$.
2. **Squared Euclidean norm and parallelogram identity**: `intSqNorm` computes the integer squared
   $\ell_2$-norm on `Fin d → ℤ` (bridged to `EuclideanSpace ℝ (Fin d)` via
   `norm_sq_toLp_int_eq_intSqNorm`). We prove the exact identity
   $\|2\alpha - \gamma\|_2^2 + \|2\beta - \gamma\|_2^2 = 2\|\alpha - \beta\|_2^2 +
   2\|\alpha + \beta - \gamma\|_2^2$ (`intSqNorm_add_identity`, `euclidean_norm_sq_add_identity`)
   and the resulting protocol test equivalence (`intSqNorm_protocol_test_iff`).
3. **Protocol 1 for high-dimensional vector addition**: `sqNormVecAddNOFProtocol` constructs a
   reusable $(b + 2)$-bit 3-player NOF protocol deciding $\alpha + \beta = \gamma$ whenever
   $\|\alpha - \beta\|_2^2 < 2^b$, specializing to `baseNOFProtocol` for $g_{q, d}$ on
   $[q]^d \times [q]^d \times [2q]^d$ with cost $\lceil \log_2(d q^2) \rceil + 2$.
4. **Base-$q$ digit and carry calculus**: `baseQDigit`, `baseQVec`, `carryBool`, `carryBit`,
   `carryBoolVec`, `carryVec`, `zetaVec`, `etaVec`, and `etaFromCarry`. We prove the base-$q$
   reconstruction identity (`sum_baseQDigit_mul_pow`), the exact digit-carry recurrence
   (`baseQDigit_add_carry_eq`), the unconditional identity $\eta = (x + y)_q - x_q$
   (`etaVec_eq_baseQVec_add_sub`), exact addition equivalences when $x + y, z < q^d$, the norm
   bound $\|\eta - x_q\|_2^2 < 4 d q^2$ (`intSqNorm_etaVec_sub_baseQVec_lt`), necessary and
   sufficient digit-sum criteria for carries, digit-bucket partitions (`bucketDigits`,
   `upperCarryDigits`, `lowerCarryDigits`, `digitBucket`, `finPowEquivPi`), and two boundary
   counterexamples (`exists_wraparound_at_q_pow_d_eq_two_mul_N` and
   `exists_carry_strict_digit_bound_counterexample`).
-/

public section

namespace Papers.arxiv_2102_00421

open CommunicationComplexity

/-! ### Binary Encoding of Bounded Natural Numbers -/

section BinaryEncoding

/-- Encodes a natural number `n` into its `b` least significant bits (`Fin b → Bool`). -/
def encodeNatBits (b n : ℕ) : Fin b → Bool :=
  fun i ↦ n.testBit i.1

/-- Definitional equality for `encodeNatBits`. -/
lemma encodeNatBits_def (b n : ℕ) :
    encodeNatBits b n = fun i : Fin b ↦ n.testBit i.1 := by rfl

/-- Evaluation of `encodeNatBits` at a bit position `i`. -/
@[simp, grind =] lemma encodeNatBits_apply (b n : ℕ) (i : Fin b) :
    encodeNatBits b n i = n.testBit i.1 := by rfl

/-- Decodes a `b`-bit boolean vector into a natural number in `[0, 2^b)`. -/
def decodeNatBits (b : ℕ) (τ : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if τ i then 2 ^ i.1 else 0

/-- Definitional equality for `decodeNatBits`. -/
lemma decodeNatBits_def (b : ℕ) (τ : Fin b → Bool) :
    decodeNatBits b τ = ∑ i : Fin b, if τ i then 2 ^ i.1 else 0 := by rfl

/-- `decodeNatBits` always returns a value strictly less than `2 ^ b`. -/
theorem decodeNatBits_lt (b : ℕ) (τ : Fin b → Bool) : decodeNatBits b τ < 2 ^ b := by
  induction b with
  | zero =>
    simp [decodeNatBits_def]
  | succ b ih =>
    rw [decodeNatBits_def, Fin.sum_univ_succ]
    have htail :
        (∑ i : Fin b, if τ i.succ then 2 ^ i.succ.1 else 0) =
          2 * decodeNatBits b (fun i ↦ τ i.succ) := by
      rw [decodeNatBits_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases τ i.succ <;> simp [pow_succ, mul_comm]
    rw [htail]
    have hlt := ih (fun i ↦ τ i.succ)
    cases τ 0 <;> simp [pow_succ] <;> omega

/-- `decodeNatBits` is a left inverse to `encodeNatBits` on numbers below `2 ^ b`. -/
@[simp, grind =] theorem decodeNatBits_encodeNatBits {b n : ℕ} (hn : n < 2 ^ b) :
    decodeNatBits b (encodeNatBits b n) = n := by
  induction b generalizing n with
  | zero =>
    simp [decodeNatBits_def] at hn ⊢
    omega
  | succ b ih =>
    rw [decodeNatBits_def, Fin.sum_univ_succ]
    have htail :
        (∑ i : Fin b, if encodeNatBits (b + 1) n i.succ then 2 ^ i.succ.1 else 0) =
          2 * decodeNatBits b (encodeNatBits b (n / 2)) := by
      rw [decodeNatBits_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [encodeNatBits_apply, Fin.val_succ, Nat.testBit_succ, pow_succ]
      cases (n / 2).testBit i.1 <;> simp [mul_comm]
    rw [htail, ih (by rw [pow_succ'] at hn; omega)]
    simp only [encodeNatBits_apply, Fin.val_zero, Nat.testBit_zero, pow_zero]
    have hmod := Nat.div_add_mod n 2
    by_cases hodd : n % 2 = 1
    · simp [hodd]; omega
    · have heven : n % 2 = 0 := by omega
      simp [heven]; omega

end BinaryEncoding

/-! ### Squared Euclidean Norm and Parallelogram Identity -/

section SquaredNorm

/-- Squared $\ell_2$-norm of an integer vector `v : Fin d → ℤ`, valued in `ℕ`. -/
def intSqNorm {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (v i).natAbs ^ 2

/-- Definitional equality for `intSqNorm`. -/
lemma intSqNorm_def {d : ℕ} (v : Fin d → ℤ) :
    intSqNorm v = ∑ i : Fin d, (v i).natAbs ^ 2 := by rfl

/-- Integer cast of `intSqNorm v` equals the sum of squared coordinates in `ℤ`. -/
theorem intSqNorm_cast_int {d : ℕ} (v : Fin d → ℤ) :
    (intSqNorm v : ℤ) = ∑ i : Fin d, (v i) ^ 2 := by
  rw [intSqNorm_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_pow, Int.natAbs_sq]

/-- Real cast of `intSqNorm v` equals the sum of squared coordinates in `ℝ`. -/
theorem intSqNorm_cast_real {d : ℕ} (v : Fin d → ℤ) :
    (intSqNorm v : ℝ) = ∑ i : Fin d, (v i : ℝ) ^ 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (intSqNorm_cast_int v)
  simpa using h

/-- Bridge relating `intSqNorm` to the squared Euclidean norm in `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_sq_toLp_int_eq_intSqNorm {d : ℕ} (v : Fin d → ℤ) :
    ‖(WithLp.toLp 2 (fun i : Fin d ↦ (v i : ℝ)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      (intSqNorm v : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, intSqNorm_cast_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The squared norm of the zero vector is `0`. -/
@[simp, grind =] lemma intSqNorm_zero {d : ℕ} : intSqNorm (0 : Fin d → ℤ) = 0 := by
  simp [intSqNorm_def]

/-- Negating an integer vector preserves its squared norm. -/
@[simp] lemma intSqNorm_neg {d : ℕ} (v : Fin d → ℤ) : intSqNorm (-v) = intSqNorm v := by
  simp [intSqNorm_def]

/-- `intSqNorm (u - v)` is symmetric in `u` and `v`. -/
lemma intSqNorm_sub_comm {d : ℕ} (u v : Fin d → ℤ) :
    intSqNorm (u - v) = intSqNorm (v - u) := by
  rw [← intSqNorm_neg (u - v), neg_sub]

/-- `intSqNorm v = 0` iff `v = 0`. -/
@[simp, grind =] theorem intSqNorm_eq_zero_iff {d : ℕ} {v : Fin d → ℤ} :
    intSqNorm v = 0 ↔ v = 0 := by
  rw [intSqNorm_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    have habs : (v i).natAbs = 0 := by nlinarith
    exact Int.natAbs_eq_zero.mp habs
  · rintro rfl i _
    simp

/-- Exact algebraic identity underlying Protocol 1:
$\|2\alpha - \gamma\|_2^2 + \|2\beta - \gamma\|_2^2 =
2\|\alpha - \beta\|_2^2 + 2\|\alpha + \beta - \gamma\|_2^2$. -/
theorem intSqNorm_add_identity {d : ℕ} (α β γ : Fin d → ℤ) :
    intSqNorm (2 • α - γ) + intSqNorm (2 • β - γ) =
      2 * intSqNorm (α - β) + 2 * intSqNorm (α + β - γ) := by
  zify
  simp only [intSqNorm_cast_int, two_smul, Pi.sub_apply, Pi.add_apply,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The inequality $2\|\alpha - \beta\|_2^2 \le \|2\alpha - \gamma\|_2^2 + \|2\beta - \gamma\|_2^2$
always holds for integer vectors. -/
theorem two_mul_intSqNorm_sub_le {d : ℕ} (α β γ : Fin d → ℤ) :
    2 * intSqNorm (α - β) ≤ intSqNorm (2 • α - γ) + intSqNorm (2 • β - γ) := by
  rw [intSqNorm_add_identity]
  omega

/-- Equality holds in `two_mul_intSqNorm_sub_le` iff $\alpha + \beta = \gamma$. -/
theorem intSqNorm_add_eq_iff {d : ℕ} (α β γ : Fin d → ℤ) :
    intSqNorm (2 • α - γ) + intSqNorm (2 • β - γ) = 2 * intSqNorm (α - β) ↔ α + β = γ := by
  rw [intSqNorm_add_identity]
  constructor
  · intro h
    have hz : intSqNorm (α + β - γ) = 0 := by omega
    exact sub_eq_zero.mp (intSqNorm_eq_zero_iff.mp hz)
  · intro h
    rw [← sub_eq_zero] at h
    rw [h, intSqNorm_zero]
    omega

/-- Exact decision criterion of Protocol 1: both $\|2\alpha - \gamma\|_2^2$ and
$\|2\beta - \gamma\|_2^2$ equal $\|\alpha - \beta\|_2^2$ iff $\alpha + \beta = \gamma$. -/
theorem intSqNorm_protocol_test_iff {d : ℕ} (α β γ : Fin d → ℤ) :
    (intSqNorm (α - β) = intSqNorm (2 • α - γ) ∧
        intSqNorm (α - β) = intSqNorm (2 • β - γ)) ↔ α + β = γ := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact (intSqNorm_add_eq_iff α β γ).mp (by omega)
  · intro h
    have h₁ : 2 • α - γ = α - β := by
      funext i
      have hi : α i + β i = γ i := congrFun h i
      simp only [two_smul, Pi.sub_apply, Pi.add_apply]
      linarith
    have h₂ : 2 • β - γ = β - α := by
      funext i
      have hi : α i + β i = γ i := congrFun h i
      simp only [two_smul, Pi.sub_apply, Pi.add_apply]
      linarith
    rw [h₁, h₂, intSqNorm_sub_comm]
    exact ⟨rfl, rfl⟩

/-- Exact parallelogram identity in `EuclideanSpace ℝ (Fin d)` matching Section 2. -/
theorem euclidean_norm_sq_add_identity {d : ℕ} (α β γ : EuclideanSpace ℝ (Fin d)) :
    ‖(2 : ℝ) • α - γ‖ ^ 2 + ‖(2 : ℝ) • β - γ‖ ^ 2 =
      2 * ‖α - β‖ ^ 2 + 2 * ‖α + β - γ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Inequality $2\|\alpha - \beta\|_2^2 \le \|2\alpha - \gamma\|_2^2 + \|2\beta - \gamma\|_2^2$
in `EuclideanSpace ℝ (Fin d)`. -/
theorem two_mul_euclidean_norm_sq_le {d : ℕ} (α β γ : EuclideanSpace ℝ (Fin d)) :
    2 * ‖α - β‖ ^ 2 ≤ ‖(2 : ℝ) • α - γ‖ ^ 2 + ‖(2 : ℝ) • β - γ‖ ^ 2 := by
  rw [euclidean_norm_sq_add_identity]
  linarith [sq_nonneg ‖α + β - γ‖]

/-- Equality in `two_mul_euclidean_norm_sq_le` holds iff $\alpha + \beta = \gamma$. -/
theorem euclidean_norm_sq_eq_iff {d : ℕ} (α β γ : EuclideanSpace ℝ (Fin d)) :
    ‖(2 : ℝ) • α - γ‖ ^ 2 + ‖(2 : ℝ) • β - γ‖ ^ 2 = 2 * ‖α - β‖ ^ 2 ↔ α + β = γ := by
  rw [euclidean_norm_sq_add_identity]
  constructor
  · intro h
    have hsq : ‖α + β - γ‖ ^ 2 = 0 := by linarith
    have hnorm : ‖α + β - γ‖ = 0 := by nlinarith [norm_nonneg (α + β - γ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro h
    rw [← sub_eq_zero] at h
    rw [h, norm_zero]
    ring

end SquaredNorm

/-! ### Protocol 1 for Vector Addition (`g_{q, d}`) -/

section ProtocolOne

private lemma partialTranscript_prefix_eq {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) :
    ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ c) (i : Fin m₁),
      P.partialTranscript x m₂ hm₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm₁⟩ =
        P.partialTranscript x m₁ (Nat.le_trans hm₁ hm₂) i := by
  intro m₁ m₂ hm₁
  induction m₂ with
  | zero =>
    intro hm₂ i
    have hm10 : m₁ = 0 := Nat.eq_zero_of_le_zero hm₁
    subst hm10
    exact Fin.elim0 i
  | succ m₂ ih =>
    intro hm₂ i
    by_cases hEq : m₁ = m₂ + 1
    · subst hEq
      rfl
    · have hle : m₁ ≤ m₂ := by omega
      have hlt : i.1 < m₂ := Nat.lt_of_lt_of_le i.2 hle
      rw [NOFProtocol.partialTranscript_succ_lt P x m₂ hm₂ hlt]
      exact ih hle (Nat.le_of_succ_le hm₂) i

private lemma transcript_eq_stepBit {k c : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) (t : Fin c) :
    P.transcript x t = P.stepBit x t (P.partialTranscript x t.1 (Nat.le_of_lt t.2)) := by
  rw [NOFProtocol.transcript_eq]
  have h1 := partialTranscript_prefix_eq P x
    (Nat.succ_le_of_lt t.2) le_rfl ⟨t.1, Nat.lt_succ_self t.1⟩
  have h2 := NOFProtocol.partialTranscript_succ_self P x t.1 (Nat.succ_le_of_lt t.2)
  exact h1.trans h2

/-- General $(b + 2)$-bit 3-player NOF protocol deciding vector addition
`toVec 0 (x 0) + toVec 1 (x 1) = toVec 2 (x 2)` whenever
`intSqNorm (toVec 0 (x 0) - toVec 1 (x 1)) < 2 ^ b`.

Player `2` ($P_z$, seeing inputs `0` and `1`) posts the $b$-bit binary encoding of
$\|\alpha - \beta\|_2^2$; player `1` ($P_y$, seeing `0` and `2`) posts whether it equals
$\|2\alpha - \gamma\|_2^2$; player `0` ($P_x$, seeing `1` and `2`) posts whether it equals
$\|2\beta - \gamma\|_2^2$. -/
def sqNormVecAddNOFProtocol {X : Fin 3 → Type*} {d : ℕ}
    (toVec : ∀ i : Fin 3, X i → Fin d → ℤ) (b : ℕ) :
    NOFProtocol X Bool (b + 2) where
  speaker := fun t _ ↦
    if t.1 < b then (2 : Fin 3)
    else if t.1 = b then (1 : Fin 3)
    else (0 : Fin 3)
  sendBit := fun t i view hist ↦
    if ht : t.1 < b then
      if hi : i = 2 then
        let α := toVec 0 (view 0 (by omega))
        let β := toVec 1 (view 1 (by omega))
        encodeNatBits b (intSqNorm (α - β)) ⟨t.1, ht⟩
      else false
    else if htb : t.1 = b then
      if hi : i = 1 then
        let α := toVec 0 (view 0 (by omega))
        let γ := toVec 2 (view 2 (by omega))
        let s := decodeNatBits b (fun k ↦ hist ⟨k.1, by omega⟩)
        decide (s = intSqNorm (2 • α - γ))
      else false
    else
      if hi : i = 0 then
        let β := toVec 1 (view 1 (by omega))
        let γ := toVec 2 (view 2 (by omega))
        let s := decodeNatBits b (fun k ↦ hist ⟨k.1, by omega⟩)
        decide (s = intSqNorm (2 • β - γ))
      else false
  out := fun τ ↦ τ ⟨b, by omega⟩ && τ ⟨b + 1, by omega⟩

/-- Correctness of `sqNormVecAddNOFProtocol` on every input profile whose squared difference norm
fits strictly below `2 ^ b`. -/
theorem sqNormVecAddNOFProtocol_run {X : Fin 3 → Type*} {d : ℕ}
    (toVec : ∀ i : Fin 3, X i → Fin d → ℤ) (b : ℕ) (x : ∀ i : Fin 3, X i)
    (hb : intSqNorm (toVec 0 (x 0) - toVec 1 (x 1)) < 2 ^ b) :
    (sqNormVecAddNOFProtocol toVec b).run x =
      decide (toVec 0 (x 0) + toVec 1 (x 1) = toVec 2 (x 2)) := by
  let P := sqNormVecAddNOFProtocol toVec b
  let α := toVec 0 (x 0)
  let β := toVec 1 (x 1)
  let γ := toVec 2 (x 2)
  have hbit_lt : ∀ k : Fin b,
      P.transcript x ⟨k.1, by omega⟩ = encodeNatBits b (intSqNorm (α - β)) k := by
    intro k
    rw [transcript_eq_stepBit, NOFProtocol.stepBit_eq]
    simp [P, sqNormVecAddNOFProtocol, k.2, α, β]
  have hhist_b : ∀ (m : ℕ) (hm : m ≤ b + 2) (hbm : b ≤ m),
      (fun k : Fin b ↦ P.partialTranscript x m hm ⟨k.1, by omega⟩) =
        encodeNatBits b (intSqNorm (α - β)) := by
    intro m hm hbm
    funext k
    have hpre := partialTranscript_prefix_eq P x hm le_rfl ⟨k.1, by omega⟩
    rw [← NOFProtocol.transcript_eq] at hpre
    rw [← hpre, hbit_lt k]
  have hbit_b :
      P.transcript x ⟨b, by omega⟩ = decide (intSqNorm (α - β) = intSqNorm (2 • α - γ)) := by
    rw [transcript_eq_stepBit, NOFProtocol.stepBit_eq]
    have hdec :
        decodeNatBits b (fun k : Fin b ↦
          P.partialTranscript x b (by omega) ⟨k.1, k.2⟩) = intSqNorm (α - β) := by
      have hfn := hhist_b b (by omega) le_rfl
      rw [hfn, decodeNatBits_encodeNatBits hb]
    have hstep :
        P.sendBit ⟨b, by omega⟩ (P.speaker ⟨b, by omega⟩ (P.partialTranscript x b (by omega)))
          (fun j _ ↦ x j) (P.partialTranscript x b (by omega)) =
        decide (decodeNatBits b (fun k : Fin b ↦
          P.partialTranscript x b (by omega) ⟨k.1, k.2⟩) = intSqNorm (2 • α - γ)) := by
      dsimp only [P, sqNormVecAddNOFProtocol, α, γ]
      simp only [lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
      rfl
    rw [hstep, hdec]
  have hbit_b1 :
      P.transcript x ⟨b + 1, by omega⟩ = decide (intSqNorm (α - β) = intSqNorm (2 • β - γ)) := by
    rw [transcript_eq_stepBit, NOFProtocol.stepBit_eq]
    have hdec :
        decodeNatBits b (fun k : Fin b ↦
          P.partialTranscript x (b + 1) (by omega) ⟨k.1, by omega⟩) = intSqNorm (α - β) := by
      have hfn := hhist_b (b + 1) (by omega) (by omega)
      rw [hfn, decodeNatBits_encodeNatBits hb]
    have hstep :
        P.sendBit ⟨b + 1, by omega⟩
          (P.speaker ⟨b + 1, by omega⟩ (P.partialTranscript x (b + 1) (by omega)))
          (fun j _ ↦ x j) (P.partialTranscript x (b + 1) (by omega)) =
        decide (decodeNatBits b (fun k : Fin b ↦
          P.partialTranscript x (b + 1) (by omega) ⟨k.1, by omega⟩) = intSqNorm (2 • β - γ)) := by
      dsimp only [P, sqNormVecAddNOFProtocol, β, γ]
      have hlt1 : ¬ (b + 1 < b) := by omega
      have hne1 : ¬ (b + 1 = b) := by omega
      simp only [hlt1, hne1, ↓reduceIte, ↓reduceDIte]
      rfl
    rw [hstep, hdec]
  change P.run x = decide (α + β = γ)
  rw [NOFProtocol.run_eq]
  change (P.transcript x ⟨b, by omega⟩ && P.transcript x ⟨b + 1, by omega⟩) = decide (α + β = γ)
  rw [hbit_b, hbit_b1]
  rw [← Bool.decide_and]
  exact decide_eq_decide.mpr (intSqNorm_protocol_test_iff α β γ)

/-- Input domain family for the high-dimensional vector addition problem $g_{q, d}$:
$\alpha, \beta \in [q]^d$ and $\gamma \in [2q]^d$. -/
@[expose] def vecAddDom (q d : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => Fin d → ↥(Finset.Icc 1 q)
  | ⟨1, _⟩ => Fin d → ↥(Finset.Icc 1 q)
  | ⟨2, _⟩ => Fin d → ↥(Finset.Icc 1 (2 * q))

/-- Coordinate coercion from `vecAddDom q d` into integer vectors `Fin d → ℤ`. -/
def vecAddToInt (q d : ℕ) : ∀ i : Fin 3, vecAddDom q d i → Fin d → ℤ
  | ⟨0, _⟩, α, j => ((α j).1 : ℤ)
  | ⟨1, _⟩, β, j => ((β j).1 : ℤ)
  | ⟨2, _⟩, γ, j => ((γ j).1 : ℤ)

/-- Evaluation of `vecAddToInt` on player `0`. -/
@[simp, grind =] lemma vecAddToInt_zero (q d : ℕ) (α : vecAddDom q d 0) (j : Fin d) :
    vecAddToInt q d 0 α j = ((α j).1 : ℤ) := by rfl

/-- Evaluation of `vecAddToInt` on player `1`. -/
@[simp, grind =] lemma vecAddToInt_one (q d : ℕ) (β : vecAddDom q d 1) (j : Fin d) :
    vecAddToInt q d 1 β j = ((β j).1 : ℤ) := by rfl

/-- Evaluation of `vecAddToInt` on player `2`. -/
@[simp, grind =] lemma vecAddToInt_two (q d : ℕ) (γ : vecAddDom q d 2) (j : Fin d) :
    vecAddToInt q d 2 γ j = ((γ j).1 : ℤ) := by rfl

/-- The vector-addition predicate $g_{q, d}(\alpha, \beta, \gamma)$ returning `true` iff
$\alpha + \beta = \gamma$ coordinatewise. -/
def vecAddFun (q d : ℕ) (x : ∀ i : Fin 3, vecAddDom q d i) : Bool :=
  decide (∀ j : Fin d, (x 0 j).1 + (x 1 j).1 = (x 2 j).1)

/-- Definitional equality for `vecAddFun`. -/
lemma vecAddFun_def (q d : ℕ) (x : ∀ i : Fin 3, vecAddDom q d i) :
    vecAddFun q d x = decide (∀ j : Fin d, (x 0 j).1 + (x 1 j).1 = (x 2 j).1) := by rfl

/-- `vecAddFun` agrees with integer vector addition under `vecAddToInt`. -/
theorem vecAddFun_eq_decide_int (q d : ℕ) (x : ∀ i : Fin 3, vecAddDom q d i) :
    vecAddFun q d x =
      decide (vecAddToInt q d 0 (x 0) + vecAddToInt q d 1 (x 1) = vecAddToInt q d 2 (x 2)) := by
  rw [vecAddFun_def, decide_eq_decide]
  constructor
  · intro h
    funext j
    rw [Pi.add_apply, vecAddToInt_zero, vecAddToInt_one, vecAddToInt_two]
    exact_mod_cast h j
  · intro h j
    have hj := congrFun h j
    rw [Pi.add_apply, vecAddToInt_zero, vecAddToInt_one, vecAddToInt_two] at hj
    exact_mod_cast hj

/-- Upper bound $\|\alpha - \beta\|_2^2 \le d (q - 1)^2 < d q^2$ for $\alpha, \beta \in [q]^d$
when $q > 1$ and $d \ge 1$. -/
theorem intSqNorm_vecAddDom_lt {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (α : vecAddDom q d 0) (β : vecAddDom q d 1) :
    intSqNorm (vecAddToInt q d 0 α - vecAddToInt q d 1 β) < d * q ^ 2 := by
  have hle : intSqNorm (vecAddToInt q d 0 α - vecAddToInt q d 1 β) ≤ d * (q - 1) ^ 2 := by
    rw [intSqNorm_def]
    calc
      ∑ j : Fin d, ((vecAddToInt q d 0 α - vecAddToInt q d 1 β) j).natAbs ^ 2
        ≤ ∑ _j : Fin d, (q - 1) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hα := Finset.mem_Icc.mp (α j).2
          have hβ := Finset.mem_Icc.mp (β j).2
          have habs : ((vecAddToInt q d 0 α - vecAddToInt q d 1 β) j).natAbs ≤ q - 1 := by
            rw [Pi.sub_apply, vecAddToInt_zero, vecAddToInt_one]
            omega
          exact Nat.pow_le_pow_left habs 2
      _ = d * (q - 1) ^ 2 := by simp
  have hsq : (q - 1) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
  exact Nat.lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hsq hd)

/-- Protocol 1 for $g_{q, d}$ with communication cost $\lceil \log_2(d q^2) \rceil + 2$. -/
def baseNOFProtocol (q d : ℕ) :
    NOFProtocol (vecAddDom q d) Bool (Nat.clog 2 (d * q ^ 2) + 2) :=
  sqNormVecAddNOFProtocol (vecAddToInt q d) (Nat.clog 2 (d * q ^ 2))

/-- Definitional equality for `baseNOFProtocol`. -/
lemma baseNOFProtocol_def (q d : ℕ) :
    baseNOFProtocol q d =
      sqNormVecAddNOFProtocol (vecAddToInt q d) (Nat.clog 2 (d * q ^ 2)) := by rfl

/-- Protocol 1 computes $g_{q, d}$ for all integers $q, d > 1$. -/
theorem baseNOFProtocol_computes {q d : ℕ} (hq : 1 < q) (hd : 1 < d) :
    (baseNOFProtocol q d).Computes (vecAddFun q d) := by
  intro x
  rw [baseNOFProtocol_def, vecAddFun_eq_decide_int]
  refine sqNormVecAddNOFProtocol_run (vecAddToInt q d) (Nat.clog 2 (d * q ^ 2)) x ?_
  have hlt := intSqNorm_vecAddDom_lt hq (by omega) (x 0) (x 1)
  have hpow : d * q ^ 2 ≤ 2 ^ Nat.clog 2 (d * q ^ 2) := Nat.le_pow_clog (by decide) (d * q ^ 2)
  exact Nat.lt_of_lt_of_le hlt hpow

/-- The deterministic 3-player NOF complexity of $g_{q, d}$ is at most
$\lceil \log_2(d q^2) \rceil + 2$ for $q, d > 1$. -/
theorem nofComplexity_vecAddFun_le {q d : ℕ} (hq : 1 < q) (hd : 1 < d) :
    nofComplexity (vecAddFun q d) ≤ Nat.clog 2 (d * q ^ 2) + 2 :=
  Nat.sInf_le ⟨baseNOFProtocol q d, baseNOFProtocol_computes hq hd⟩

end ProtocolOne

/-! ### Base-$q$ Digit Vectors, Carry Calculus, $\zeta$, and $\eta$ -/

section BaseQCarry

/-- The `i`-th base-`q` digit of `w` (`0`-indexed from least significant digit). -/
def baseQDigit (q w i : ℕ) : ℕ :=
  (w / q ^ i) % q

/-- Definitional equality for `baseQDigit`. -/
lemma baseQDigit_def (q w i : ℕ) : baseQDigit q w i = (w / q ^ i) % q := by rfl

/-- Every base-`q` digit is strictly less than `q` when `0 < q`. -/
lemma baseQDigit_lt {q : ℕ} (hq : 0 < q) (w i : ℕ) : baseQDigit q w i < q :=
  Nat.mod_lt _ hq

/-- Taking `w` modulo `q ^ k` preserves all base-`q` digits at positions `i < k`. -/
theorem baseQDigit_mod_pow {q w i k : ℕ} (hik : i < k) :
    baseQDigit q (w % q ^ k) i = baseQDigit q w i := by
  rw [baseQDigit_def, baseQDigit_def]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hk : k ≠ 0 := by omega
    simp [zero_pow hk]
  · have hdecomp : k = i + 1 + (k - i - 1) := by omega
    have hdvd : q ^ i * q ∣ q ^ k := by
      rw [hdecomp, pow_add, pow_add, pow_one]
      exact dvd_mul_right _ _
    rcases hdvd with ⟨m, hm⟩
    have hdiv_mod := Nat.div_add_mod w (q ^ k)
    have hqpow_pos : 0 < q ^ i := pow_pos hq i
    have hdiv : w / q ^ i = (w % q ^ k) / q ^ i + (w / q ^ k) * m * q := by
      have hmul : q ^ k = q ^ i * (m * q) := by
        calc
          q ^ k = q ^ i * q * m := hm
          _ = q ^ i * (m * q) := by ring
      have h1 : w = (w % q ^ k) + q ^ i * ((w / q ^ k) * m * q) := by
        calc
          w = q ^ k * (w / q ^ k) + w % q ^ k := hdiv_mod.symm
          _ = (w % q ^ k) + q ^ i * ((w / q ^ k) * m * q) := by rw [hmul]; ring
      conv_lhs => rw [h1]
      rw [Nat.add_mul_div_left _ _ hqpow_pos]
    rw [hdiv, Nat.add_mul_mod_self_right]

/-- Base-`q` reconstruction identity: the `d`-digit expansion sums to `w % q ^ d`. -/
theorem sum_baseQDigit_mul_pow (q d w : ℕ) :
    ∑ i : Fin d, baseQDigit q w i.1 * q ^ i.1 = w % q ^ d := by
  induction d with
  | zero =>
    simp [Nat.mod_one]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, baseQDigit_def, pow_succ, Nat.mod_mul]
    ring

/-- The $d$-dimensional base-`q` digit vector $w_q \in \mathbb{Z}^d$ of `w : ℕ`. -/
def baseQVec (q d w : ℕ) : Fin d → ℤ :=
  fun i ↦ (baseQDigit q w i.1 : ℤ)

/-- Definitional equality for `baseQVec`. -/
lemma baseQVec_def (q d w : ℕ) :
    baseQVec q d w = fun i : Fin d ↦ (baseQDigit q w i.1 : ℤ) := by rfl

/-- Coordinate evaluation of `baseQVec`. -/
@[simp, grind =] lemma baseQVec_apply (q d w : ℕ) (i : Fin d) :
    baseQVec q d w i = (baseQDigit q w i.1 : ℤ) := by rfl

/-- Every coordinate of `baseQVec` is nonnegative. -/
lemma baseQVec_nonneg (q d w : ℕ) (i : Fin d) : 0 ≤ baseQVec q d w i := by
  rw [baseQVec_apply]
  exact Nat.cast_nonneg _

/-- Every coordinate of `baseQVec` is strictly less than `q` when `0 < q`. -/
lemma baseQVec_lt {q : ℕ} (hq : 0 < q) (d w : ℕ) (i : Fin d) :
    baseQVec q d w i < (q : ℤ) := by
  rw [baseQVec_apply]
  exact Nat.cast_lt.mpr (baseQDigit_lt hq w i.1)

/-- `baseQVec q d` depends only on `w % q ^ d`. -/
theorem baseQVec_mod_pow (q d w : ℕ) : baseQVec q d (w % q ^ d) = baseQVec q d w := by
  funext i
  rw [baseQVec_apply, baseQVec_apply, baseQDigit_mod_pow i.2]

/-- Integer-valued base-`q` reconstruction identity for `baseQVec`. -/
theorem sum_baseQVec_mul_pow (q d w : ℕ) :
    ∑ i : Fin d, baseQVec q d w i * (q : ℤ) ^ i.1 = (w % q ^ d : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (sum_baseQDigit_mul_pow q d w)
  simpa [baseQVec_apply] using h

/-- Two natural numbers have the same `d`-digit base-`q` vector iff they are congruent mod
`q ^ d`. -/
theorem baseQVec_eq_iff (q d w₁ w₂ : ℕ) :
    baseQVec q d w₁ = baseQVec q d w₂ ↔ w₁ % q ^ d = w₂ % q ^ d := by
  constructor
  · intro h
    have hsum :
        ∑ i : Fin d, baseQVec q d w₁ i * (q : ℤ) ^ i.1 =
          ∑ i : Fin d, baseQVec q d w₂ i * (q : ℤ) ^ i.1 := by
      rw [h]
    rw [sum_baseQVec_mul_pow, sum_baseQVec_mul_pow] at hsum
    exact Nat.cast_inj.mp hsum
  · intro h
    rw [← baseQVec_mod_pow q d w₁, ← baseQVec_mod_pow q d w₂, h]

/-- Injectivity of `baseQVec q d` on natural numbers strictly below `q ^ d`. -/
theorem baseQVec_eq_iff_of_lt {q d w₁ w₂ : ℕ} (h₁ : w₁ < q ^ d) (h₂ : w₂ < q ^ d) :
    baseQVec q d w₁ = baseQVec q d w₂ ↔ w₁ = w₂ := by
  rw [baseQVec_eq_iff, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]

/-- Boolean carry bit after adding the `k` least significant base-`q` digits of `x` and `y`.
At `k = 0`, `carryBool q x y 0 = false` (corresponding to $C(x, y)_0 = 0$). -/
def carryBool (q x y k : ℕ) : Bool :=
  decide (q ^ k ≤ x % q ^ k + y % q ^ k)

/-- Definitional equality for `carryBool`. -/
lemma carryBool_def (q x y k : ℕ) :
    carryBool q x y k = decide (q ^ k ≤ x % q ^ k + y % q ^ k) := by rfl

/-- Characterization of `carryBool q x y k = true`. -/
@[simp, grind =] lemma carryBool_eq_true_iff (q x y k : ℕ) :
    carryBool q x y k = true ↔ q ^ k ≤ x % q ^ k + y % q ^ k := by
  simp [carryBool_def]

/-- Characterization of `carryBool q x y k = false`. -/
@[simp, grind =] lemma carryBool_eq_false_iff (q x y k : ℕ) :
    carryBool q x y k = false ↔ x % q ^ k + y % q ^ k < q ^ k := by
  simp [carryBool_def]

/-- Initial carry bit at position `0` is `false`. -/
@[simp, grind =] lemma carryBool_zero (q x y : ℕ) : carryBool q x y 0 = false := by
  simp [carryBool_def, Nat.mod_one]

/-- `carryBool` at level `k ≤ m` depends only on `x % q ^ m` and `y % q ^ m`. -/
theorem carryBool_mod_pow {q x y k m : ℕ} (hkm : k ≤ m) :
    carryBool q (x % q ^ m) (y % q ^ m) k = carryBool q x y k := by
  rw [carryBool_def, carryBool_def]
  have hdvd : q ^ k ∣ q ^ m := pow_dvd_pow q hkm
  rw [Nat.mod_mod_of_dvd x hdvd, Nat.mod_mod_of_dvd y hdvd]

/-- Integer-valued (`0` or `1`) carry bit at level `k`. -/
def carryBit (q x y k : ℕ) : ℤ :=
  if carryBool q x y k then 1 else 0

/-- Definitional equality for `carryBit`. -/
lemma carryBit_def (q x y k : ℕ) :
    carryBit q x y k = if carryBool q x y k then 1 else 0 := by rfl

/-- Characterization of `carryBit q x y k = 1`. -/
@[simp, grind =] lemma carryBit_eq_one_iff (q x y k : ℕ) :
    carryBit q x y k = 1 ↔ q ^ k ≤ x % q ^ k + y % q ^ k := by
  rw [carryBit_def]
  cases hc : carryBool q x y k
  · simp [(carryBool_eq_false_iff q x y k).mp hc]
  · simp [(carryBool_eq_true_iff q x y k).mp hc]

/-- Characterization of `carryBit q x y k = 0`. -/
@[simp, grind =] lemma carryBit_eq_zero_iff (q x y k : ℕ) :
    carryBit q x y k = 0 ↔ x % q ^ k + y % q ^ k < q ^ k := by
  rw [carryBit_def]
  cases hc : carryBool q x y k
  · simp [(carryBool_eq_false_iff q x y k).mp hc]
  · simp [(carryBool_eq_true_iff q x y k).mp hc]

/-- Initial carry bit `carryBit q x y 0 = 0`. -/
@[simp, grind =] lemma carryBit_zero (q x y : ℕ) : carryBit q x y 0 = 0 := by
  simp [carryBit_def]

/-- Boolean carry vector $C(x, y) \in \{0, 1\}^d$ (entry `i` is the carry out of digit `i`). -/
def carryBoolVec (q d x y : ℕ) : Fin d → Bool :=
  fun i ↦ carryBool q x y (i.1 + 1)

/-- Definitional equality for `carryBoolVec`. -/
lemma carryBoolVec_def (q d x y : ℕ) :
    carryBoolVec q d x y = fun i : Fin d ↦ carryBool q x y (i.1 + 1) := by rfl

/-- Coordinate evaluation of `carryBoolVec`. -/
@[simp, grind =] lemma carryBoolVec_apply (q d x y : ℕ) (i : Fin d) :
    carryBoolVec q d x y i = carryBool q x y (i.1 + 1) := by rfl

/-- Integer-valued carry vector $C(x, y) \in \{0, 1\}^d \subset \mathbb{Z}^d$. -/
def carryVec (q d x y : ℕ) : Fin d → ℤ :=
  fun i ↦ carryBit q x y (i.1 + 1)

/-- Definitional equality for `carryVec`. -/
lemma carryVec_def (q d x y : ℕ) :
    carryVec q d x y = fun i : Fin d ↦ carryBit q x y (i.1 + 1) := by rfl

/-- Coordinate evaluation of `carryVec`. -/
@[simp, grind =] lemma carryVec_apply (q d x y : ℕ) (i : Fin d) :
    carryVec q d x y i = carryBit q x y (i.1 + 1) := by rfl

/-- Bridge between `carryVec` and `carryBoolVec`. -/
lemma carryVec_eq_ite_carryBoolVec (q d x y : ℕ) (i : Fin d) :
    carryVec q d x y i = if carryBoolVec q d x y i then 1 else 0 := by rfl

private lemma mod_pow_add_eq_mod_add_carry {q : ℕ} (hq : 0 < q) (x y k : ℕ) :
    x % q ^ k + y % q ^ k =
      (x + y) % q ^ k + (if carryBool q x y k then 1 else 0) * q ^ k := by
  have hpos : 0 < q ^ k := pow_pos hq k
  have hx : x % q ^ k < q ^ k := Nat.mod_lt x hpos
  have hy : y % q ^ k < q ^ k := Nat.mod_lt y hpos
  have hmod : (x + y) % q ^ k = (x % q ^ k + y % q ^ k) % q ^ k := Nat.add_mod x y (q ^ k)
  rw [hmod]
  by_cases hc : q ^ k ≤ x % q ^ k + y % q ^ k
  · have hct : carryBool q x y k = true := (carryBool_eq_true_iff q x y k).mpr hc
    rw [hct]
    simp only [↓reduceIte, one_mul]
    have hsub : (x % q ^ k + y % q ^ k) % q ^ k = x % q ^ k + y % q ^ k - q ^ k := by
      have h1 : x % q ^ k + y % q ^ k = (x % q ^ k + y % q ^ k - q ^ k) + q ^ k := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega
  · have hcf : carryBool q x y k = false := (carryBool_eq_false_iff q x y k).mpr (by omega)
    rw [hcf]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Exact base-`q` digit-carry recurrence in `ℕ`:
$x_i + y_i + C_{i-1} = (x + y)_i + q \cdot C_i$. -/
theorem baseQDigit_add_carry_nat {q : ℕ} (hq : 0 < q) (x y i : ℕ) :
    baseQDigit q x i + baseQDigit q y i + (if carryBool q x y i then 1 else 0) =
      baseQDigit q (x + y) i + q * (if carryBool q x y (i + 1) then 1 else 0) := by
  have hx1 : x % q ^ (i + 1) = x % q ^ i + baseQDigit q x i * q ^ i := by
    rw [pow_succ, Nat.mod_mul, baseQDigit_def]; ring
  have hy1 : y % q ^ (i + 1) = y % q ^ i + baseQDigit q y i * q ^ i := by
    rw [pow_succ, Nat.mod_mul, baseQDigit_def]; ring
  have hxy1 : (x + y) % q ^ (i + 1) = (x + y) % q ^ i + baseQDigit q (x + y) i * q ^ i := by
    rw [pow_succ, Nat.mod_mul, baseQDigit_def]; ring
  have hlo := mod_pow_add_eq_mod_add_carry hq x y i
  have hhi := mod_pow_add_eq_mod_add_carry hq x y (i + 1)
  have heq :
      (x + y) % q ^ i +
          (baseQDigit q x i + baseQDigit q y i + (if carryBool q x y i then 1 else 0)) * q ^ i =
        (x + y) % q ^ i +
          (baseQDigit q (x + y) i + q * (if carryBool q x y (i + 1) then 1 else 0)) * q ^ i := by
    calc
      (x + y) % q ^ i +
          (baseQDigit q x i + baseQDigit q y i + (if carryBool q x y i then 1 else 0)) * q ^ i
        = (x % q ^ i + y % q ^ i) + (baseQDigit q x i + baseQDigit q y i) * q ^ i := by
            rw [hlo]; ring
      _ = x % q ^ (i + 1) + y % q ^ (i + 1) := by rw [hx1, hy1]; ring
      _ = (x + y) % q ^ (i + 1) + (if carryBool q x y (i + 1) then 1 else 0) * q ^ (i + 1) := hhi
      _ = (x + y) % q ^ i +
            (baseQDigit q (x + y) i + q * (if carryBool q x y (i + 1) then 1 else 0)) * q ^ i := by
            rw [hxy1, pow_succ]; ring
  have hmul := Nat.add_left_cancel heq
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hq i) hmul

/-- Exact base-`q` digit-carry recurrence in `ℤ`. -/
theorem baseQDigit_add_carry_eq {q : ℕ} (hq : 0 < q) (x y i : ℕ) :
    (baseQDigit q x i : ℤ) + (baseQDigit q y i : ℤ) + carryBit q x y i =
      (baseQDigit q (x + y) i : ℤ) + (q : ℤ) * carryBit q x y (i + 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (baseQDigit_add_carry_nat hq x y i)
  have hcast : ∀ b : Bool, ((if b then (1 : ℕ) else 0 : ℕ) : ℤ) = if b then (1 : ℤ) else 0 := by
    intro b; cases b <;> simp
  simp only [Nat.cast_add, Nat.cast_mul, hcast] at h
  simpa [carryBit_def] using h

/-- The Alon–Shraibman shifted target vector $\zeta$ with coordinates
$\zeta_i = z_i + q C(x, y)_i - C(x, y)_{i-1}$. -/
def zetaVec (q d x y z : ℕ) : Fin d → ℤ :=
  fun i ↦ baseQVec q d z i + (q : ℤ) * carryBit q x y (i.1 + 1) - carryBit q x y i.1

/-- Definitional equality for `zetaVec`. -/
lemma zetaVec_def (q d x y z : ℕ) :
    zetaVec q d x y z =
      fun i ↦ baseQVec q d z i + (q : ℤ) * carryBit q x y (i.1 + 1) - carryBit q x y i.1 := by
  rfl

/-- Coordinate evaluation of `zetaVec`. -/
@[simp, grind =] lemma zetaVec_apply (q d x y z : ℕ) (i : Fin d) :
    zetaVec q d x y z i =
      baseQVec q d z i + (q : ℤ) * carryBit q x y (i.1 + 1) - carryBit q x y i.1 := by rfl

/-- The Linial–Shraibman vector $\eta$ with coordinates
$\eta_i = y_i - q C(x, y)_i + C(x, y)_{i-1}$. -/
def etaVec (q d x y : ℕ) : Fin d → ℤ :=
  fun i ↦ baseQVec q d y i - (q : ℤ) * carryBit q x y (i.1 + 1) + carryBit q x y i.1

/-- Definitional equality for `etaVec`. -/
lemma etaVec_def (q d x y : ℕ) :
    etaVec q d x y =
      fun i ↦ baseQVec q d y i - (q : ℤ) * carryBit q x y (i.1 + 1) + carryBit q x y i.1 := by
  rfl

/-- Coordinate evaluation of `etaVec`. -/
@[simp, grind =] lemma etaVec_apply (q d x y : ℕ) (i : Fin d) :
    etaVec q d x y i =
      baseQVec q d y i - (q : ℤ) * carryBit q x y (i.1 + 1) + carryBit q x y i.1 := by rfl

/-- Reconstructs $\eta$ from `y` and a boolean carry vector `c : Fin d → Bool`, enabling player
$P_x$ (who knows `y` and receives `c`) to recover `etaVec q d x y`. -/
def etaFromCarry (q d y : ℕ) (c : Fin d → Bool) : Fin d → ℤ :=
  fun i ↦
    baseQVec q d y i - (q : ℤ) * (if c i then 1 else 0) +
      if h : 0 < i.1 then (if c ⟨i.1 - 1, by omega⟩ then 1 else 0) else 0

/-- Definitional equality for `etaFromCarry`. -/
lemma etaFromCarry_def (q d y : ℕ) (c : Fin d → Bool) :
    etaFromCarry q d y c =
      fun i ↦
        baseQVec q d y i - (q : ℤ) * (if c i then 1 else 0) +
          if h : 0 < i.1 then (if c ⟨i.1 - 1, by omega⟩ then 1 else 0) else 0 := by rfl

/-- Coordinate evaluation of `etaFromCarry`. -/
@[simp, grind =] lemma etaFromCarry_apply (q d y : ℕ) (c : Fin d → Bool) (i : Fin d) :
    etaFromCarry q d y c i =
      baseQVec q d y i - (q : ℤ) * (if c i then 1 else 0) +
        if h : 0 < i.1 then (if c ⟨i.1 - 1, by omega⟩ then 1 else 0) else 0 := by rfl

/-- Feeding the true carry vector `carryBoolVec q d x y` into `etaFromCarry` recovers `etaVec`. -/
@[simp, grind =] theorem etaFromCarry_carryBoolVec (q d x y : ℕ) :
    etaFromCarry q d y (carryBoolVec q d x y) = etaVec q d x y := by
  funext i
  rw [etaFromCarry_apply, etaVec_apply, carryBoolVec_apply, carryBit_def]
  by_cases hi : 0 < i.1
  · have hsub : i.1 - 1 + 1 = i.1 := by omega
    simp [hi, carryBoolVec_apply, carryBit_def, hsub]
  · have hi0 : i.1 = 0 := by omega
    simp [hi0]

/-- Unconditional identity $\eta = (x + y)_q - x_q$ for all $q > 0$ and $x, y \in \mathbb{N}$. -/
theorem etaVec_eq_baseQVec_add_sub {q : ℕ} (hq : 0 < q) (d x y : ℕ) :
    etaVec q d x y = baseQVec q d (x + y) - baseQVec q d x := by
  funext i
  rw [etaVec_apply, Pi.sub_apply, baseQVec_apply, baseQVec_apply, baseQVec_apply]
  have hrec := baseQDigit_add_carry_eq hq x y i.1
  linarith

/-- Vector identity $x_q + \eta = (x + y)_q$. -/
theorem baseQVec_add_etaVec {q : ℕ} (hq : 0 < q) (d x y : ℕ) :
    baseQVec q d x + etaVec q d x y = baseQVec q d (x + y) := by
  rw [etaVec_eq_baseQVec_add_sub hq, add_sub_cancel]

/-- Modular addition characterization: $x_q + \eta = z_q \iff x + y \equiv z \pmod{q^d}$. -/
theorem baseQVec_add_etaVec_eq_baseQVec_iff {q : ℕ} (hq : 0 < q) (d x y z : ℕ) :
    baseQVec q d x + etaVec q d x y = baseQVec q d z ↔ (x + y) % q ^ d = z % q ^ d := by
  rw [baseQVec_add_etaVec hq, baseQVec_eq_iff]

/-- Exact integer addition characterization via $\eta$ when $x + y < q^d$ and $z < q^d$. -/
theorem baseQVec_add_etaVec_eq_iff_of_lt {q : ℕ} (hq : 0 < q) {d x y z : ℕ}
    (hxy : x + y < q ^ d) (hz : z < q ^ d) :
    baseQVec q d x + etaVec q d x y = baseQVec q d z ↔ x + y = z := by
  rw [baseQVec_add_etaVec_eq_baseQVec_iff hq, Nat.mod_eq_of_lt hxy, Nat.mod_eq_of_lt hz]

/-- Modular addition characterization via $\zeta$: $x_q + y_q = \zeta \iff x + y \equiv z
\pmod{q^d}$. -/
theorem baseQVec_add_eq_zetaVec_iff {q : ℕ} (hq : 0 < q) (d x y z : ℕ) :
    baseQVec q d x + baseQVec q d y = zetaVec q d x y z ↔ (x + y) % q ^ d = z % q ^ d := by
  rw [← baseQVec_eq_iff q d (x + y) z]
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [Pi.add_apply, zetaVec_apply, baseQVec_apply] at hi ⊢
    have hrec := baseQDigit_add_carry_eq hq x y i.1
    linarith
  · intro h
    funext i
    have hi := congrFun h i
    simp only [Pi.add_apply, zetaVec_apply, baseQVec_apply] at hi ⊢
    have hrec := baseQDigit_add_carry_eq hq x y i.1
    linarith

/-- Exact integer addition characterization via $\zeta$ when $x + y < q^d$ and $z < q^d$. -/
theorem baseQVec_add_eq_zetaVec_iff_of_lt {q : ℕ} (hq : 0 < q) {d x y z : ℕ}
    (hxy : x + y < q ^ d) (hz : z < q ^ d) :
    baseQVec q d x + baseQVec q d y = zetaVec q d x y z ↔ x + y = z := by
  rw [baseQVec_add_eq_zetaVec_iff hq, Nat.mod_eq_of_lt hxy, Nat.mod_eq_of_lt hz]

/-- Coordinatewise bound $|\eta_i - x_i| \le 2(q - 1)$ for every digit position `i`. -/
theorem abs_etaVec_sub_baseQVec_le {q : ℕ} (hq : 0 < q) (d x y : ℕ) (i : Fin d) :
    (etaVec q d x y i - baseQVec q d x i).natAbs ≤ 2 * (q - 1) := by
  have h1 : etaVec q d x y i - baseQVec q d x i =
      baseQVec q d (x + y) i - 2 * baseQVec q d x i := by
    rw [etaVec_eq_baseQVec_add_sub hq, Pi.sub_apply]
    ring
  rw [h1]
  have hx0 := baseQVec_nonneg q d x i
  have hxq := baseQVec_lt hq d x i
  have hxy0 := baseQVec_nonneg q d (x + y) i
  have hxyq := baseQVec_lt hq d (x + y) i
  omega

/-- Squared norm bound $\|\eta - x_q\|_2^2 \le 4 d (q - 1)^2$. -/
theorem intSqNorm_etaVec_sub_baseQVec_le {q : ℕ} (hq : 0 < q) (d x y : ℕ) :
    intSqNorm (etaVec q d x y - baseQVec q d x) ≤ 4 * d * (q - 1) ^ 2 := by
  rw [intSqNorm_def]
  calc
    ∑ i : Fin d, ((etaVec q d x y - baseQVec q d x) i).natAbs ^ 2
      ≤ ∑ _i : Fin d, (2 * (q - 1)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Nat.pow_le_pow_left (abs_etaVec_sub_baseQVec_le hq d x y i) 2
    _ = 4 * d * (q - 1) ^ 2 := by simp; ring

/-- Strict squared norm bound $\|\eta - x_q\|_2^2 < 4 d q^2$ for all `0 < q`, `0 < d`, ensuring
that $\|\eta - x_q\|_2^2$ fits in `Nat.clog 2 (4 * d * q ^ 2)` bits in Protocol 2. -/
theorem intSqNorm_etaVec_sub_baseQVec_lt {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (x y : ℕ) :
    intSqNorm (etaVec q d x y - baseQVec q d x) < 4 * d * q ^ 2 := by
  have hle := intSqNorm_etaVec_sub_baseQVec_le hq d x y
  have hsq : (q - 1) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hpos : 0 < 4 * d := by omega
  exact Nat.lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hsq hpos)

/-- Necessary digit-sum condition for a carry out of position `i`: $x_i + y_i + 1 \ge q$. -/
theorem carryBool_succ_eq_true_imp_digit_sum_ge {q : ℕ} (hq : 0 < q) (x y i : ℕ)
    (hc : carryBool q x y (i + 1) = true) :
    q ≤ baseQDigit q x i + baseQDigit q y i + 1 := by
  have hrec := baseQDigit_add_carry_nat hq x y i
  rw [hc] at hrec
  simp only [↓reduceIte, mul_one] at hrec
  have hle1 : (if carryBool q x y i then 1 else 0) ≤ 1 := by
    cases carryBool q x y i <;> decide
  omega

/-- Sufficient digit-sum condition for a carry out of position `i`: $x_i + y_i \ge q$ forces
`carryBool q x y (i + 1) = true`. -/
theorem digit_sum_ge_imp_carryBool_succ_eq_true {q : ℕ} (hq : 0 < q) (x y i : ℕ)
    (hsum : q ≤ baseQDigit q x i + baseQDigit q y i) :
    carryBool q x y (i + 1) = true := by
  by_contra hne
  have hfalse : carryBool q x y (i + 1) = false := Bool.eq_false_iff.mpr hne
  have hrec := baseQDigit_add_carry_nat hq x y i
  rw [hfalse] at hrec
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hrec
  have hlt := baseQDigit_lt hq (x + y) i
  omega

/-- Sharp bucket necessary condition for a carry at digit `i`: if $y_i < q j / r$ and a carry
occurs at digit `i`, then $x_i + 1 > q(r - j)/r$. -/
theorem carryVec_eq_one_imp_add_one_gt {q d r j : ℕ} (hq : 0 < q) (hr : 0 < r) (x y : ℕ)
    (i : Fin d) (hc : carryVec q d x y i = 1)
    (hy : (baseQVec q d y i : ℝ) < (q : ℝ) * (j : ℝ) / (r : ℝ)) :
    (q : ℝ) * ((r : ℝ) - (j : ℝ)) / (r : ℝ) < (baseQVec q d x i : ℝ) + 1 := by
  have hcb : carryBool q x y (i.1 + 1) = true := by
    rw [carryVec_apply, carryBit_eq_one_iff] at hc
    exact (carryBool_eq_true_iff q x y (i.1 + 1)).mpr hc
  have hsum : q ≤ baseQDigit q x i.1 + baseQDigit q y i.1 + 1 :=
    carryBool_succ_eq_true_imp_digit_sum_ge hq x y i.1 hcb
  have hsumR : (q : ℝ) ≤ (baseQVec q d x i : ℝ) + (baseQVec q d y i : ℝ) + 1 := by
    rw [baseQVec_apply, baseQVec_apply]
    exact_mod_cast hsum
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : (q : ℝ) * ((r : ℝ) - (j : ℝ)) / (r : ℝ) =
      (q : ℝ) - (q : ℝ) * (j : ℝ) / (r : ℝ) := by
    field_simp [hr_ne]
  linarith

/-- Bucket sufficient condition for a carry at digit `i`: if $y_i \ge q j / r$ and
$x_i \ge q(r - j)/r$, then a carry necessarily occurs at digit `i`. -/
theorem digit_ge_imp_carryVec_eq_one {q d r j : ℕ} (hq : 0 < q) (hr : 0 < r) (x y : ℕ)
    (i : Fin d) (hy : (q : ℝ) * (j : ℝ) / (r : ℝ) ≤ (baseQVec q d y i : ℝ))
    (hx : (q : ℝ) * ((r : ℝ) - (j : ℝ)) / (r : ℝ) ≤ (baseQVec q d x i : ℝ)) :
    carryVec q d x y i = 1 := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsumR : (q : ℝ) ≤ (baseQVec q d x i : ℝ) + (baseQVec q d y i : ℝ) := by
    have hsplit : (q : ℝ) * ((r : ℝ) - (j : ℝ)) / (r : ℝ) + (q : ℝ) * (j : ℝ) / (r : ℝ) =
        (q : ℝ) := by
      field_simp [hr_ne]; ring
    linarith
  have hsum : q ≤ baseQDigit q x i.1 + baseQDigit q y i.1 := by
    rw [baseQVec_apply, baseQVec_apply] at hsumR
    exact_mod_cast hsumR
  have hcb := digit_sum_ge_imp_carryBool_succ_eq_true hq x y i.1 hsum
  rw [carryVec_apply, carryBit_eq_one_iff]
  exact (carryBool_eq_true_iff q x y (i.1 + 1)).mp hcb

/-! ### Boundary Counterexamples -/

/-- Boundary counterexample at the equality case $q^d = 2N$ of the non-strict inequality
$2qN > q^d \ge 2N$: at $(N, q, d) = (2, 2, 2)$ and $(X, Y, Z) = (2, 2, 2) \in [N]^3$, setting
$(x, y, z) = (X, Y, N - Z) = (2, 2, 0)$ yields $x + y = 4 \ne 0 = z$, yet $x_q + \eta = z_q$
holds falsely by wraparound modulo $q^d = 4$. -/
theorem exists_wraparound_at_q_pow_d_eq_two_mul_N :
    ∃ (N q d X Y Z : ℕ),
      1 < q ∧ 1 < d ∧ 2 * N ≤ q ^ d ∧ q ^ d < 2 * q * N ∧
      X ∈ Finset.Icc 1 N ∧ Y ∈ Finset.Icc 1 N ∧ Z ∈ Finset.Icc 1 N ∧
      X + Y ≠ N - Z ∧
      baseQVec q d X + etaVec q d X Y = baseQVec q d (N - Z) := by
  refine ⟨2, 2, 2, 2, 2, 2, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  rw [baseQVec_add_etaVec_eq_baseQVec_iff (by decide)]
  decide

/-- Counterexample showing that an incoming carry can produce a carry at digit `i` when
$y_i < q j / r$ and $x_i = q(r - j)/r$ (so the strict inequality $x_i > q(r - j)/r$ fails by $1$,
whereas $x_i + 1 > q(r - j)/r$ holds). -/
theorem exists_carry_strict_digit_bound_counterexample :
    ∃ (q d r j x y : ℕ) (i : Fin d),
      1 < q ∧ 0 < r ∧ 1 ≤ j ∧ j ≤ r ∧
      (q : ℝ) * ((j - 1 : ℕ) : ℝ) / (r : ℝ) ≤ (baseQVec q d y i : ℝ) ∧
      (baseQVec q d y i : ℝ) < (q : ℝ) * (j : ℝ) / (r : ℝ) ∧
      carryVec q d x y i = 1 ∧
      ¬ ((q : ℝ) * ((r - j : ℕ) : ℝ) / (r : ℝ) < (baseQVec q d x i : ℝ)) := by
  refine ⟨4, 2, 2, 1, 11, 7, ⟨1, by decide⟩, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  · simp [baseQVec_apply, baseQDigit_def]
  · simp [baseQVec_apply, baseQDigit_def]; norm_num
  · simp [carryVec_apply]
  · simp [baseQVec_apply, baseQDigit_def]; norm_num

end BaseQCarry

/-! ### Base-$q$ Digit Buckets and Digits Bijection -/

section BaseQDigitBuckets

/-- Digits `a ∈ Fin q` falling into the `j`-th bucket $q j / r \le a < q (j + 1) / r$. -/
def bucketDigits (q r : ℕ) (j : Fin r) : Finset (Fin q) :=
  Finset.univ.filter fun a ↦ j.1 * q ≤ r * a.1 ∧ r * a.1 < (j.1 + 1) * q

/-- Definitional equality for `bucketDigits`. -/
lemma bucketDigits_def (q r : ℕ) (j : Fin r) :
    bucketDigits q r j =
      Finset.univ.filter fun a : Fin q ↦ j.1 * q ≤ r * a.1 ∧ r * a.1 < (j.1 + 1) * q := by rfl

/-- Digits `a ∈ Fin q` satisfying the carry necessary condition $q(r - (j+1)) < r(a + 1)$. -/
def upperCarryDigits (q r : ℕ) (j : Fin r) : Finset (Fin q) :=
  Finset.univ.filter fun a ↦ q * (r - (j.1 + 1)) < r * (a.1 + 1)

/-- Definitional equality for `upperCarryDigits`. -/
lemma upperCarryDigits_def (q r : ℕ) (j : Fin r) :
    upperCarryDigits q r j =
      Finset.univ.filter fun a : Fin q ↦ q * (r - (j.1 + 1)) < r * (a.1 + 1) := by rfl

/-- Digits `a ∈ Fin q` satisfying the carry sufficient condition $q(r - j) \le r a$. -/
def lowerCarryDigits (q r : ℕ) (j : Fin r) : Finset (Fin q) :=
  Finset.univ.filter fun a ↦ q * (r - j.1) ≤ r * a.1

/-- Definitional equality for `lowerCarryDigits`. -/
lemma lowerCarryDigits_def (q r : ℕ) (j : Fin r) :
    lowerCarryDigits q r j =
      Finset.univ.filter fun a : Fin q ↦ q * (r - j.1) ≤ r * a.1 := by rfl

/-- The `j`-th digit bucket $S_{j+1}(y)$ among the $d - 2$ low-order base-$q$ digits of `y`. -/
def digitBucket (q d r y : ℕ) (j : Fin r) : Finset (Fin (d - 2)) :=
  Finset.univ.filter fun i ↦
    j.1 * q ≤ r * baseQDigit q y i.1 ∧ r * baseQDigit q y i.1 < (j.1 + 1) * q

/-- Definitional equality for `digitBucket`. -/
lemma digitBucket_def (q d r y : ℕ) (j : Fin r) :
    digitBucket q d r y j =
      Finset.univ.filter fun i : Fin (d - 2) ↦
        j.1 * q ≤ r * baseQDigit q y i.1 ∧ r * baseQDigit q y i.1 < (j.1 + 1) * q := by rfl

/-- Bijection between `Fin (q ^ m)` and its `m`-tuple of base-$q$ digits `Fin m → Fin q`. -/
noncomputable def finPowEquivPi {q : ℕ} (hq : 0 < q) (m : ℕ) :
    Fin (q ^ m) ≃ (Fin m → Fin q) :=
  Equiv.ofBijective
    (fun x i ↦ ⟨baseQDigit q x.1 i.1, baseQDigit_lt hq x.1 i.1⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h ↦ by
      have hvec : baseQVec q m x.1 = baseQVec q m y.1 := by
        funext i; rw [baseQVec_apply, baseQVec_apply]
        exact congrArg (fun a : Fin q ↦ (a.1 : ℤ)) (congrFun h i)
      exact Fin.ext ((baseQVec_eq_iff_of_lt x.2 y.2).mp hvec), by simp⟩)

/-- Coordinate value of `finPowEquivPi`. -/
@[simp, grind =] lemma finPowEquivPi_apply_val {q : ℕ} (hq : 0 < q) (m : ℕ)
    (x : Fin (q ^ m)) (i : Fin m) : (finPowEquivPi hq m x i).1 = baseQDigit q x.1 i.1 := by rfl

private lemma card_fin_linear_Ico_le {q r A B : ℕ} (hr : 0 < r) :
    ((Finset.univ.filter fun a : Fin q ↦ A ≤ r * a.1 ∧ r * a.1 < B).card : ℝ) ≤
      ((B - A : ℕ) : ℝ) / (r : ℝ) + 1 := by
  let S := Finset.univ.filter fun a : Fin q ↦ A ≤ r * a.1 ∧ r * a.1 < B
  change (S.card : ℝ) ≤ _
  by_cases hne : S.Nonempty
  · let a₀ := S.min' hne
    let a₁ := S.max' hne
    have h0 : A ≤ r * a₀.1 ∧ r * a₀.1 < B := (Finset.mem_filter.mp (S.min'_mem hne)).2
    have h1 : A ≤ r * a₁.1 ∧ r * a₁.1 < B := (Finset.mem_filter.mp (S.max'_mem hne)).2
    have hle : a₀.1 ≤ a₁.1 := S.min'_le a₁ (S.max'_mem hne)
    have hsub : S.card ≤ a₁.1 - a₀.1 + 1 := by
      have hinj : S.card ≤ (Finset.Icc a₀.1 a₁.1).card :=
        Finset.card_le_card_of_injOn Fin.val (fun a ha ↦ Finset.mem_Icc.mpr
          ⟨S.min'_le a ha, S.le_max' a ha⟩) (fun _ _ _ _ h ↦ Fin.ext h)
      rw [Nat.card_Icc] at hinj; omega
    have hdiff : r * (a₁.1 - a₀.1) < B - A := by rw [Nat.mul_sub_left_distrib]; omega
    have hdiffR : ((a₁.1 - a₀.1 : ℕ) : ℝ) * (r : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
      rw [mul_comm]; exact_mod_cast le_of_lt hdiff
    have hleR : (S.card : ℝ) ≤ ((a₁.1 - a₀.1 : ℕ) : ℝ) + 1 := by exact_mod_cast hsub
    linarith [(le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr hdiffR]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- Upper bound on the fraction of digits in `bucketDigits q r j`. -/
theorem card_bucketDigits_le_real {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (j : Fin r) :
    ((bucketDigits q r j).card : ℝ) / (q : ℝ) ≤ 1 / (r : ℝ) + 1 / (q : ℝ) := by
  have h := card_fin_linear_Ico_le (q := q) (A := j.1 * q) (B := (j.1 + 1) * q) hr
  rw [show (j.1 + 1) * q - j.1 * q = q by rw [add_mul, one_mul, Nat.add_sub_cancel_left]] at h
  rw [bucketDigits_def, div_le_iff₀ (Nat.cast_pos.mpr hq)]
  have heq : (1 / (r : ℝ) + 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) / (r : ℝ) + 1 := by
    field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]
  linarith

/-- Upper bound on the fraction of digits in `upperCarryDigits q r j`. -/
theorem card_upperCarryDigits_le_real {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (j : Fin r) :
    ((upperCarryDigits q r j).card : ℝ) / (q : ℝ) ≤
      (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) + 1 / (q : ℝ) := by
  have hq1 : q * (r - (j.1 + 1)) + (j.1 + 1) * q = r * q := by
    rw [Nat.mul_sub_left_distrib, mul_comm (j.1 + 1) q,
      Nat.sub_add_cancel (Nat.mul_le_mul_left q j.2), mul_comm]
  have hbij : (upperCarryDigits q r j).card =
      (Finset.univ.filter fun u : Fin q ↦ 0 ≤ r * u.1 ∧ r * u.1 < (j.1 + 1) * q).card := by
    rw [upperCarryDigits_def]
    refine Finset.card_bij (fun a _ ↦ (⟨q - 1 - a.1, by omega⟩ : Fin q)) ?_
      (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) ?_
    · intro a ha
      have hc := (Finset.mem_filter.mp ha).2
      have h2 : r * (q - 1 - a.1) + r * (a.1 + 1) = r * q := by
        rw [← mul_add, show q - 1 - a.1 + (a.1 + 1) = q by omega]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]; omega
    · intro u hu
      have hc := (Finset.mem_filter.mp hu).2.2
      have h2 : r * (q - 1 - u.1 + 1) + r * u.1 = r * q := by
        rw [← mul_add, show q - 1 - u.1 + 1 + u.1 = q by omega]
      refine ⟨⟨q - 1 - u.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h := card_fin_linear_Ico_le (q := q) (A := 0) (B := (j.1 + 1) * q) hr
  rw [← hbij, Nat.sub_zero, Nat.cast_mul] at h
  rw [div_le_iff₀ (Nat.cast_pos.mpr hq)]
  have heq : (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ) + 1 / (q : ℝ)) * (q : ℝ) =
      ((j.1 + 1 : ℕ) : ℝ) * (q : ℝ) / (r : ℝ) + 1 := by
    field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]
  linarith

/-- Lower bound on the fraction of digits in `lowerCarryDigits q r j`. -/
theorem card_lowerCarryDigits_ge_real {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (j : Fin r) :
    (j.1 : ℝ) / (r : ℝ) - 1 / (q : ℝ) ≤ ((lowerCarryDigits q r j).card : ℝ) / (q : ℝ) := by
  let comp := Finset.univ.filter fun a : Fin q ↦ 0 ≤ r * a.1 ∧ r * a.1 < q * (r - j.1)
  have hsum : (lowerCarryDigits q r j).card + comp.card = q := by
    have hc : comp = Finset.univ.filter fun a : Fin q ↦ ¬ (q * (r - j.1) ≤ r * a.1) := by
      ext a; simp [comp]
    rw [lowerCarryDigits_def, hc, Finset.card_filter_add_card_filter_not,
      Finset.card_univ, Fintype.card_fin]
  have hbd := card_fin_linear_Ico_le (q := q) (A := 0) (B := q * (r - j.1)) hr
  change (comp.card : ℝ) ≤ _ at hbd
  rw [Nat.sub_zero, Nat.cast_mul, Nat.cast_sub (le_of_lt j.2)] at hbd
  have hsumR : ((lowerCarryDigits q r j).card : ℝ) + (comp.card : ℝ) = (q : ℝ) := by
    exact_mod_cast hsum
  rw [le_div_iff₀ (Nat.cast_pos.mpr hq)]
  have heq : ((j.1 : ℝ) / (r : ℝ) - 1 / (q : ℝ)) * (q : ℝ) =
      (q : ℝ) - ((q : ℝ) * ((r : ℝ) - (j.1 : ℝ)) / (r : ℝ) + 1) := by
    field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]
    ring
  linarith

/-- The buckets `digitBucket q d r y j` partition `Fin (d - 2)`. -/
theorem sum_card_digitBucket {q d r : ℕ} (hq : 0 < q) (hr : 0 < r) (y : ℕ) :
    ∑ j : Fin r, (digitBucket q d r y j).card = d - 2 := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) (digitBucket q d r y) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [digitBucket_def, Finset.mem_filter] at hi1 hi2
    apply hne; ext; by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h1 : j₁.1 + 1 ≤ j₂.1 := hlt
      have := Nat.mul_le_mul_right q h1; omega
    · have h1 : j₂.1 + 1 ≤ j₁.1 := hgt
      have := Nat.mul_le_mul_right q h1; omega
  have hunion : (Finset.univ : Finset (Fin r)).biUnion (digitBucket q d r y) = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, digitBucket_def,
      Finset.mem_filter]
    let j : Fin r := ⟨r * baseQDigit q y i.1 / q, Nat.div_lt_of_lt_mul
      (by rw [mul_comm q r]; exact Nat.mul_lt_mul_of_pos_left (baseQDigit_lt hq y i.1) hr)⟩
    refine ⟨j, Nat.div_mul_le_self _ _, ?_⟩
    dsimp only [j]; rw [mul_comm (_ + 1) q]; exact Nat.lt_mul_div_succ _ hq
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- On bucket `j`, a carry at position `i` forces the `i`-th base-$q$ digit of `x` into
`upperCarryDigits q r j`. -/
theorem carryBool_eq_true_imp_mem_upperCarryDigits {q d r x y : ℕ} (hq : 0 < q) (j : Fin r)
    {i : Fin (d - 2)} (hiB : i ∈ digitBucket q d r y j) (hc : carryBool q x y (i.1 + 1) = true) :
    (⟨baseQDigit q x i.1, baseQDigit_lt hq x i.1⟩ : Fin q) ∈ upperCarryDigits q r j := by
  have hyB := (Finset.mem_filter.mp hiB).2
  have hxy := carryBool_succ_eq_true_imp_digit_sum_ge hq x y i.1 hc
  have hqsum : q * (r - (j.1 + 1)) + (j.1 + 1) * q = r * q := by
    rw [Nat.mul_sub_left_distrib, mul_comm (j.1 + 1) q,
      Nat.sub_add_cancel (Nat.mul_le_mul_left q j.2), mul_comm]
  have hrx : r * q ≤ r * (baseQDigit q x i.1 + 1) + r * baseQDigit q y i.1 := by
    have := Nat.mul_le_mul_left r hxy; linarith
  simp only [upperCarryDigits_def, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- On bucket `j`, having the `i`-th base-$q$ digit of `x` in `lowerCarryDigits q r j` forces
a carry at position `i`. -/
theorem mem_lowerCarryDigits_imp_carryBool_eq_true {q d r x y : ℕ} (hq : 0 < q) (hr : 0 < r)
    (j : Fin r) {i : Fin (d - 2)} (hiB : i ∈ digitBucket q d r y j)
    (hxL : (⟨baseQDigit q x i.1, baseQDigit_lt hq x i.1⟩ : Fin q) ∈ lowerCarryDigits q r j) :
    carryBool q x y (i.1 + 1) = true := by
  have hyB := (Finset.mem_filter.mp hiB).2
  have hx' : q * (r - j.1) ≤ r * baseQDigit q x i.1 := by
    simpa [lowerCarryDigits_def] using hxL
  have hqsum : q * (r - j.1) + j.1 * q = r * q := by
    rw [Nat.mul_sub_left_distrib, mul_comm j.1 q,
      Nat.sub_add_cancel (Nat.mul_le_mul_left q (le_of_lt j.2)), mul_comm]
  have hxy : q ≤ baseQDigit q x i.1 + baseQDigit q y i.1 :=
    Nat.le_of_mul_le_mul_left (by rw [mul_add]; omega : r * q ≤ _) hr
  exact digit_sum_ge_imp_carryBool_succ_eq_true hq x y i.1 hxy

private lemma sum_sq_centered_pi_fin {m q : ℕ} (B : Finset (Fin m)) (A : Finset (Fin q)) :
    ∑ u : Fin m → Fin q,
        ((q : ℤ) * ((B.filter fun i ↦ u i ∈ A).card : ℤ) - (B.card : ℤ) * (A.card : ℤ)) ^ 2 ≤
      (B.card : ℤ) * (q : ℤ) ^ 2 * (q : ℤ) ^ m := by
  let g : Fin q → ℤ := fun a ↦ (if a ∈ A then (q : ℤ) else 0) - (A.card : ℤ)
  have hg_sum : ∑ a : Fin q, g a = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hg_sq : ∑ a : Fin q, (g a) ^ 2 ≤ (q : ℤ) ^ 3 := by
    have hle : ∀ a : Fin q, (g a) ^ 2 ≤ (q : ℤ) ^ 2 := fun a ↦ by
      have hA : (A.card : ℤ) ≤ (q : ℤ) := by
        exact_mod_cast (by simpa using A.card_le_univ : A.card ≤ q)
      have hA0 : (0 : ℤ) ≤ (A.card : ℤ) := Nat.cast_nonneg _
      dsimp only [g]; split_ifs <;> nlinarith
    calc ∑ a : Fin q, (g a) ^ 2 ≤ ∑ _a : Fin q, (q : ℤ) ^ 2 := Finset.sum_le_sum fun a _ ↦ hle a
      _ = (q : ℤ) ^ 3 := by simp [pow_succ, mul_comm]
  have hrew : ∀ u : Fin m → Fin q,
      (q : ℤ) * ((B.filter fun i ↦ u i ∈ A).card : ℤ) - (B.card : ℤ) * (A.card : ℤ) =
        ∑ i ∈ B, g (u i) := fun u ↦ by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
      mul_zero, add_zero, mul_comm (q : ℤ)]
  have hexp : ∑ u : Fin m → Fin q, (∑ i ∈ B, g (u i)) ^ 2 =
      ∑ i ∈ B, ∑ j ∈ B, ∑ u : Fin m → Fin q, g (u i) * g (u j) := by
    simp_rw [sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hoff : ∀ i j : Fin m, i ≠ j → ∑ u : Fin m → Fin q, g (u i) * g (u j) = 0 := by
    intro i j hij
    let e := (Equiv.funSplitAt i (Fin q)).symm
    rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hji : j ≠ i := hij.symm
    have hsimp : ∀ a : Fin q, g (e (a, v) i) * g (e (a, v) j) = g a * g (v ⟨j, hji⟩) := fun a ↦ by
      have h1 : e (a, v) i = a :=
        congrArg Prod.fst ((Equiv.funSplitAt i (Fin q)).apply_symm_apply (a, v))
      have h2 : e (a, v) j = v ⟨j, hji⟩ :=
        congrFun (congrArg Prod.snd ((Equiv.funSplitAt i (Fin q)).apply_symm_apply (a, v)))
          ⟨j, hji⟩
      rw [h1, h2]
    simp_rw [hsimp, ← Finset.sum_mul, hg_sum, zero_mul]
  have hdiag : ∀ i : Fin m, ∑ u : Fin m → Fin q, g (u i) * g (u i) ≤ (q : ℤ) ^ 2 * (q : ℤ) ^ m := by
    intro i
    let e := (Equiv.funSplitAt i (Fin q)).symm
    rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type]
    have hsimp : ∀ a v, g (e (a, v) i) * g (e (a, v) i) = (g a) ^ 2 := fun a v ↦ by
      have h1 : e (a, v) i = a :=
        congrArg Prod.fst ((Equiv.funSplitAt i (Fin q)).apply_symm_apply (a, v))
      rw [h1, sq]
    simp_rw [hsimp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : (Fintype.card ({k : Fin m // k ≠ i} → Fin q) : ℤ) * (q : ℤ) = (q : ℤ) ^ m := by
      have h1 : Fintype.card (Fin q × ({k : Fin m // k ≠ i} → Fin q)) = q ^ m := by
        rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at h1; exact_mod_cast h1
    have hle := mul_le_mul_of_nonneg_left hg_sq
      (Nat.cast_nonneg (Fintype.card ({k : Fin m // k ≠ i} → Fin q)))
    calc (Fintype.card ({k : Fin m // k ≠ i} → Fin q) : ℤ) * ∑ a : Fin q, (g a) ^ 2
        ≤ (Fintype.card ({k : Fin m // k ≠ i} → Fin q) : ℤ) * (q : ℤ) ^ 3 := hle
      _ = (q : ℤ) ^ 2 * ((Fintype.card ({k : Fin m // k ≠ i} → Fin q) : ℤ) * (q : ℤ)) := by ring
      _ = (q : ℤ) ^ 2 * (q : ℤ) ^ m := by rw [hcard]
  simp_rw [hrew]; rw [hexp]
  calc ∑ i ∈ B, ∑ j ∈ B, ∑ u : Fin m → Fin q, g (u i) * g (u j)
      = ∑ i ∈ B, ∑ u : Fin m → Fin q, g (u i) * g (u i) :=
          Finset.sum_congr rfl fun i hi ↦
            Finset.sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm) (fun h ↦ absurd hi h)
    _ ≤ ∑ _i ∈ B, (q : ℤ) ^ 2 * (q : ℤ) ^ m := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (B.card : ℤ) * (q : ℤ) ^ 2 * (q : ℤ) ^ m := by simp [mul_assoc]

/-- Finite Chebyshev concentration bound on `Fin (q ^ m)` for the count of base-$q$ digits in `B`
falling into `A`. -/
theorem chebyshev_fin_pow {m q : ℕ} (hq : 0 < q) (B : Finset (Fin m))
    (A : Finset (Fin q)) (t : ℕ) (S : Finset (Fin (q ^ m)))
    (hS : ∀ x ∈ S, (q : ℤ) * (t : ℤ) ≤
      |(q : ℤ) * ((B.filter fun i ↦ finPowEquivPi hq m x i ∈ A).card : ℤ) -
        (B.card : ℤ) * (A.card : ℤ)|) :
    S.card * t ^ 2 ≤ B.card * q ^ m := by
  let e := finPowEquivPi hq m
  let S' := S.map e.toEmbedding
  have h1 : (S'.card : ℤ) * ((q : ℤ) * (t : ℤ)) ^ 2 ≤
      ∑ u ∈ S', ((q : ℤ) * ((B.filter fun i ↦ u i ∈ A).card : ℤ) -
        (B.card : ℤ) * (A.card : ℤ)) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    simpa [sq, sq_abs, e] using mul_self_le_mul_self (by positivity) (hS x hx)
  have h2 := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := S') fun _ ↦ sq_nonneg _)
    (sum_sq_centered_pi_fin B A)
  have h3 : (q : ℤ) ^ 2 * ((S.card : ℤ) * (t : ℤ) ^ 2) ≤
      (q : ℤ) ^ 2 * ((B.card : ℤ) * (q : ℤ) ^ m) := by
    have hcard : S'.card = S.card := Finset.card_map _
    rw [hcard] at h1; linarith [le_trans h1 h2]
  exact_mod_cast le_of_mul_le_mul_left h3 (pow_pos (Nat.cast_pos.mpr hq) 2)

end BaseQDigitBuckets

end Papers.arxiv_2102_00421


