module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Mohit Pal, Pantelimon
   Stanica, "Boomerang uniformity of a class of power maps", arXiv:2105.04284 (v3),
   https://arxiv.org/abs/2105.04284, DOI: https://doi.org/10.1007/s10623-021-00944-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04284.DifferentialUniformity
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Boomerang System Reduction and Even-Parameter Uniformity of $x \mapsto x^{2^m - 1}$

This module develops the boundary-and-interior decomposition of the Boomerang Connectivity Table
(BCT) system for $f(x) = x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$ (`Section 3`) and proves that
for $m > 1$ even, the boomerang uniformity of $f$ is $2$ (`Theorem 3.3`).

## Main declarations

- `Papers.arxiv_2105_04284.BctPowSubOneSys`: the boomerang equation system at $a = 1$ for
  $x \mapsto x^{2^m - 1}$.
- `Papers.arxiv_2105_04284.boomerangUniformity_pow_two_pow_sub_one_even`: $\mathcal{B}_f = 2$ for
  $f(x) = x^{2^m - 1}$ on $\mathbb{F}_{2^{2m}}$ with $m > 1$ even (`Theorem 3.3`).

## Source correspondence

- `main.tex` Section 3, lines 187–324 (shared algebraic reduction
  for `\eqref{pbs}`) and lines 332–367.

## Formalization notes

- None in this module; see `## Formalization Notes` in `Papers/arxiv_2105_04284/README.md` for the
  $n = 1$ boundary case of Theorem 3.8.
-/

namespace Papers.arxiv_2105_04284

private lemma charTwo_zero_of_eq {F : Type*} [Ring F] [CharP F 2] {a : F} (k : F)
    (h : a = 2 * k) : a = 0 := by
  rw [h, CharTwo.two_eq_zero, zero_mul]

public section

section BoomerangSystem

variable {F : Type*} [Field F]

/-- The BCT solution system at $a = 1$ for $f(x) = x^{2^m - 1}$:
$x^{2^m - 1} + y^{2^m - 1} = b$ and $(x + 1)^{2^m - 1} + (y + 1)^{2^m - 1} = b$. -/
@[expose] def BctPowSubOneSys (m : ℕ) (b x y : F) : Prop :=
  x ^ (2 ^ m - 1) + y ^ (2 ^ m - 1) = b ∧
    (x + 1) ^ (2 ^ m - 1) + (y + 1) ^ (2 ^ m - 1) = b

theorem bctPowSubOneSys_def (m : ℕ) (b x y : F) :
    BctPowSubOneSys m b x y ↔
      x ^ (2 ^ m - 1) + y ^ (2 ^ m - 1) = b ∧
        (x + 1) ^ (2 ^ m - 1) + (y + 1) ^ (2 ^ m - 1) = b := Iff.rfl

theorem bctPowSubOneSys_comm {m : ℕ} {b x y : F} (h : BctPowSubOneSys m b x y) :
    BctPowSubOneSys m b y x :=
  ⟨by rw [add_comm]; exact h.1, by rw [add_comm]; exact h.2⟩

theorem bctPowSubOneSys_zero_left_iff {m : ℕ} (hm : 1 ≤ m) {b y : F} [CharP F 2] :
    BctPowSubOneSys m b 0 y ↔
      y ^ (2 ^ m - 1) = b ∧ derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 y = 1 := by
  have hexp : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  simp only [BctPowSubOneSys, derivative_apply_charTwo, zero_pow hexp, zero_add, one_pow]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, CharTwo.add_eq_zero.1 (charTwo_zero_of_eq b ?_)⟩
    calc
      (y + 1) ^ (2 ^ m - 1) + y ^ (2 ^ m - 1) + 1 =
          (1 + (y + 1) ^ (2 ^ m - 1) - b) + (y ^ (2 ^ m - 1) - b) + 2 * b := by ring
      _ = 2 * b := by rw [sub_eq_zero.2 h2, sub_eq_zero.2 h1]; ring
  · rintro ⟨h1, h2⟩
    refine ⟨h1, CharTwo.add_eq_zero.1 (charTwo_zero_of_eq (1 + b - y ^ (2 ^ m - 1)) ?_)⟩
    calc
      1 + (y + 1) ^ (2 ^ m - 1) + b =
          ((y + 1) ^ (2 ^ m - 1) + y ^ (2 ^ m - 1) - 1) + (y ^ (2 ^ m - 1) - b) +
            2 * (1 + b - y ^ (2 ^ m - 1)) := by ring
      _ = 2 * (1 + b - y ^ (2 ^ m - 1)) := by rw [sub_eq_zero.2 h2, sub_eq_zero.2 h1]; ring

theorem bctPowSubOneSys_one_left_iff {m : ℕ} (hm : 1 ≤ m) {b y : F} [CharP F 2] :
    BctPowSubOneSys m b 1 y ↔
      y ^ (2 ^ m - 1) = b + 1 ∧ derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 y = 1 := by
  have hexp : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  simp only [BctPowSubOneSys, derivative_apply_charTwo, one_pow, CharTwo.add_self_eq_zero,
    zero_pow hexp, zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    have hy1 : y ^ (2 ^ m - 1) = b + 1 :=
      CharTwo.add_eq_zero.1 (charTwo_zero_of_eq b (by
        calc
          y ^ (2 ^ m - 1) + (b + 1) = (1 + y ^ (2 ^ m - 1) - b) + 2 * b := by ring
          _ = 2 * b := by rw [sub_eq_zero.2 h1, zero_add]))
    refine ⟨hy1, CharTwo.add_eq_zero.1 (charTwo_zero_of_eq (1 + b) ?_)⟩
    calc
      (y + 1) ^ (2 ^ m - 1) + y ^ (2 ^ m - 1) + 1 =
          ((y + 1) ^ (2 ^ m - 1) - b) + (y ^ (2 ^ m - 1) - (b + 1)) + 2 * (1 + b) := by ring
      _ = 2 * (1 + b) := by rw [sub_eq_zero.2 h2, sub_eq_zero.2 hy1]; ring
  · rintro ⟨h1, h2⟩
    refine ⟨CharTwo.add_eq_zero.1 (charTwo_zero_of_eq (1 + b) ?_),
      CharTwo.add_eq_zero.1 (charTwo_zero_of_eq (1 + b - y ^ (2 ^ m - 1)) ?_)⟩
    · calc
        1 + y ^ (2 ^ m - 1) + b = (y ^ (2 ^ m - 1) - (b + 1)) + 2 * (1 + b) := by ring
        _ = 2 * (1 + b) := by rw [sub_eq_zero.2 h1, zero_add]
    · calc
        (y + 1) ^ (2 ^ m - 1) + b =
            ((y + 1) ^ (2 ^ m - 1) + y ^ (2 ^ m - 1) - 1) + (y ^ (2 ^ m - 1) - (b + 1)) +
              2 * (1 + b - y ^ (2 ^ m - 1)) := by ring
        _ = 2 * (1 + b - y ^ (2 ^ m - 1)) := by rw [sub_eq_zero.2 h2, sub_eq_zero.2 h1]; ring

theorem bctPowSubOneSys_interior_equations [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) {b x y : F} (h : BctPowSubOneSys m b x y) :
    x ^ (2 ^ m) * y + x * y ^ (2 ^ m) = b * x * y ∧
      ((b + 1) ^ (2 ^ m + 1) + 1) * ((x + y) + 1) = 0 := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hx_pow : x ^ (2 ^ m - 1) * x = x ^ (2 ^ m) := by
    rw [← pow_succ, Nat.sub_add_cancel h1]
  have hy_pow : y ^ (2 ^ m - 1) * y = y ^ (2 ^ m) := by
    rw [← pow_succ, Nat.sub_add_cancel h1]
  have hx1_pow : (x + 1) ^ (2 ^ m - 1) * (x + 1) = x ^ (2 ^ m) + 1 := by
    rw [← pow_succ, Nat.sub_add_cancel h1, add_pow_two_pow, one_pow]
  have hy1_pow : (y + 1) ^ (2 ^ m - 1) * (y + 1) = y ^ (2 ^ m) + 1 := by
    rw [← pow_succ, Nat.sub_add_cancel h1, add_pow_two_pow, one_pow]
  have heq1 : x ^ (2 ^ m) * y + x * y ^ (2 ^ m) = b * x * y := by
    have hm1 := congr_arg (fun z ↦ z * (x * y)) h.1
    have hlhs : (x ^ (2 ^ m - 1) + y ^ (2 ^ m - 1)) * (x * y) =
        (x ^ (2 ^ m - 1) * x) * y + x * (y ^ (2 ^ m - 1) * y) := by ring
    rw [hlhs, hx_pow, hy_pow] at hm1
    exact hm1.trans (by ring)
  have heq2 : (x + y) ^ (2 ^ m) + (b + 1) * (x + y) + b = 0 := by
    have hm2 := congr_arg (fun z ↦ z * ((x + 1) * (y + 1))) h.2
    have hlhs : ((x + 1) ^ (2 ^ m - 1) + (y + 1) ^ (2 ^ m - 1)) * ((x + 1) * (y + 1)) =
        ((x + 1) ^ (2 ^ m - 1) * (x + 1)) * (y + 1) +
          ((y + 1) ^ (2 ^ m - 1) * (y + 1)) * (x + 1) := by ring
    rw [hlhs, hx1_pow, hy1_pow] at hm2
    rw [add_pow_two_pow]
    refine charTwo_zero_of_eq (b * x + b * y + b - 1) ?_
    calc
      x ^ (2 ^ m) + y ^ (2 ^ m) + (b + 1) * (x + y) + b =
          ((x ^ (2 ^ m) + 1) * (y + 1) + (y ^ (2 ^ m) + 1) * (x + 1) - b * ((x + 1) * (y + 1))) -
            (x ^ (2 ^ m) * y + x * y ^ (2 ^ m) - b * x * y) +
            2 * (b * x + b * y + b - 1) := by ring
      _ = 2 * (b * x + b * y + b - 1) := by
          rw [sub_eq_zero.2 hm2, sub_eq_zero.2 heq1]; ring
  set z := x + y
  have heq2_pow : (b ^ (2 ^ m) + 1) * z ^ (2 ^ m) + z + b ^ (2 ^ m) = 0 := by
    have hp := congr_arg (fun u : F ↦ u ^ (2 ^ m)) heq2
    have hz_iter : (z ^ (2 ^ m)) ^ (2 ^ m) = z := by
      rw [← pow_mul, ← pow_add, ← two_mul]
      exact pow_two_pow_two_mul_eq_self hcard z
    rw [add_pow_two_pow, add_pow_two_pow, hz_iter, mul_pow, add_pow_two_pow, one_pow,
      zero_pow (pow_ne_zero m (by norm_num))] at hp
    calc
      (b ^ (2 ^ m) + 1) * z ^ (2 ^ m) + z + b ^ (2 ^ m) =
          z + (b ^ (2 ^ m) + 1) * z ^ (2 ^ m) + b ^ (2 ^ m) := by ring
      _ = 0 := hp
  have hb_exp : (b + 1) ^ (2 ^ m + 1) + 1 = b ^ (2 ^ m) * b + b ^ (2 ^ m) + b := by
    rw [pow_succ, add_pow_two_pow, one_pow]
    refine CharTwo.add_eq_zero.1 (charTwo_zero_of_eq (b ^ (2 ^ m) * b + b ^ (2 ^ m) + b + 1) ?_)
    ring
  refine ⟨heq1, ?_⟩
  rw [hb_exp]
  refine charTwo_zero_of_eq (b ^ (2 ^ m) * z ^ (2 ^ m) + z ^ (2 ^ m) + z) ?_
  calc
    (b ^ (2 ^ m) * b + b ^ (2 ^ m) + b) * (z + 1) =
        (b ^ (2 ^ m) + 1) * (z ^ (2 ^ m) + (b + 1) * z + b) +
          ((b ^ (2 ^ m) + 1) * z ^ (2 ^ m) + z + b ^ (2 ^ m)) -
          2 * (b ^ (2 ^ m) * z ^ (2 ^ m) + z ^ (2 ^ m) + z) := by ring
    _ = -(2 * (b ^ (2 ^ m) * z ^ (2 ^ m) + z ^ (2 ^ m) + z)) := by
        rw [heq2, heq2_pow]; ring
    _ = 2 * (b ^ (2 ^ m) * z ^ (2 ^ m) + z ^ (2 ^ m) + z) := CharTwo.neg_eq _

theorem bctPowSubOneSys_interior_no_sol_of_special [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) {b x y : F} (hb0 : b ≠ 0)
    (hspec : (b + 1) ^ (2 ^ m + 1) = 1) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (h : BctPowSubOneSys m b x y) :
    False := by
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨heq1, _⟩ := bctPowSubOneSys_interior_equations hm hcard h
  have heq2 : (x + y) ^ (2 ^ m) + (b + 1) * (x + y) + b = 0 := by
    have hm2 := congr_arg (fun z ↦ z * ((x + 1) * (y + 1))) h.2
    have hx1_pow : (x + 1) ^ (2 ^ m - 1) * (x + 1) = x ^ (2 ^ m) + 1 := by
      rw [← pow_succ, Nat.sub_add_cancel h1, add_pow_two_pow, one_pow]
    have hy1_pow : (y + 1) ^ (2 ^ m - 1) * (y + 1) = y ^ (2 ^ m) + 1 := by
      rw [← pow_succ, Nat.sub_add_cancel h1, add_pow_two_pow, one_pow]
    have hlhs : ((x + 1) ^ (2 ^ m - 1) + (y + 1) ^ (2 ^ m - 1)) * ((x + 1) * (y + 1)) =
        ((x + 1) ^ (2 ^ m - 1) * (x + 1)) * (y + 1) +
          ((y + 1) ^ (2 ^ m - 1) * (y + 1)) * (x + 1) := by ring
    rw [hlhs, hx1_pow, hy1_pow] at hm2
    rw [add_pow_two_pow]
    refine charTwo_zero_of_eq (b * x + b * y + b - 1) ?_
    calc
      x ^ (2 ^ m) + y ^ (2 ^ m) + (b + 1) * (x + y) + b =
          ((x ^ (2 ^ m) + 1) * (y + 1) + (y ^ (2 ^ m) + 1) * (x + 1) - b * ((x + 1) * (y + 1))) -
            (x ^ (2 ^ m) * y + x * y ^ (2 ^ m) - b * x * y) +
            2 * (b * x + b * y + b - 1) := by ring
      _ = 2 * (b * x + b * y + b - 1) := by
          rw [sub_eq_zero.2 hm2, sub_eq_zero.2 heq1]; ring
  set α := b * x * y
  have hα0 : α ≠ 0 := mul_ne_zero (mul_ne_zero hb0 hx0) hy0
  have hα_frob : α ^ (2 ^ m) = α := by
    have hp := congr_arg (fun u : F ↦ u ^ (2 ^ m)) heq1
    have hx_iter : (x ^ (2 ^ m)) ^ (2 ^ m) = x := by
      rw [← pow_mul, ← pow_add, ← two_mul]
      exact pow_two_pow_two_mul_eq_self hcard x
    have hy_iter : (y ^ (2 ^ m)) ^ (2 ^ m) = y := by
      rw [← pow_mul, ← pow_add, ← two_mul]
      exact pow_two_pow_two_mul_eq_self hcard y
    rw [add_pow_two_pow, mul_pow, mul_pow, hx_iter, hy_iter] at hp
    have hcomm : x * y ^ (2 ^ m) + x ^ (2 ^ m) * y = x ^ (2 ^ m) * y + x * y ^ (2 ^ m) :=
      add_comm _ _
    rw [hcomm, heq1] at hp
    exact hp.symm
  have hb_rel : b ^ (2 ^ m + 1) = b ^ (2 ^ m) + b := by
    have hsp : (b + 1) ^ (2 ^ m + 1) = b ^ (2 ^ m + 1) + b ^ (2 ^ m) + b + 1 := by
      rw [pow_succ, add_pow_two_pow, one_pow]
      refine CharTwo.add_eq_zero.1 (charTwo_zero_of_eq (b ^ (2 ^ m) * b + b ^ (2 ^ m) + b + 1) ?_)
      ring
    rw [hspec] at hsp
    refine CharTwo.add_eq_zero.1 (charTwo_zero_of_eq 0 ?_)
    calc
      b ^ (2 ^ m + 1) + (b ^ (2 ^ m) + b) =
          (b ^ (2 ^ m + 1) + b ^ (2 ^ m) + b + 1 - 1) + 2 * 0 := by ring
      _ = 2 * 0 := by rw [sub_eq_zero.2 hsp.symm, zero_add]
  set T := x ^ (2 ^ m - 1)
  have hTx : T * x = x ^ (2 ^ m) := by
    dsimp [T]
    rw [← pow_succ, Nat.sub_add_cancel h1]
  have hy_eq : y = α / (b * x) := by
    dsimp [α]
    field_simp [hb0, hx0]
  have hy_frob : y ^ (2 ^ m) = α / (b ^ (2 ^ m) * x ^ (2 ^ m)) := by
    rw [hy_eq, div_pow, hα_frob, mul_pow]
  have hquad_T : (T * b ^ (2 ^ m) + b) * (T + 1) = 0 := by
    have hsub : x ^ (2 ^ m) * (α / (b * x)) + x * (α / (b ^ (2 ^ m) * x ^ (2 ^ m))) = α := by
      calc
        x ^ (2 ^ m) * (α / (b * x)) + x * (α / (b ^ (2 ^ m) * x ^ (2 ^ m))) =
            x ^ (2 ^ m) * y + x * y ^ (2 ^ m) := by rw [← hy_eq, ← hy_frob]
        _ = α := heq1
    have hb2m0 : b ^ (2 ^ m) ≠ 0 := pow_ne_zero _ hb0
    have hx2m0 : x ^ (2 ^ m) ≠ 0 := pow_ne_zero _ hx0
    have hclear := congr_arg (fun u : F ↦ u * (b ^ (2 ^ m + 1) * T)) hsub
    have hpowb : b ^ (2 ^ m + 1) = b ^ (2 ^ m) * b := pow_succ _ _
    have hlhs :
        (x ^ (2 ^ m) * (α / (b * x)) + x * (α / (b ^ (2 ^ m) * x ^ (2 ^ m)))) *
          (b ^ (2 ^ m + 1) * T) =
        α * (T ^ 2 * b ^ (2 ^ m) + b) := by
      calc
        (x ^ (2 ^ m) * (α / (b * x)) + x * (α / (b ^ (2 ^ m) * x ^ (2 ^ m)))) *
            (b ^ (2 ^ m + 1) * T) =
          α * ((x ^ (2 ^ m) * (b ^ (2 ^ m + 1) * T)) / (b * x) +
            (x * (b ^ (2 ^ m + 1) * T)) / (b ^ (2 ^ m) * x ^ (2 ^ m))) := by ring
        _ = α * (T ^ 2 * b ^ (2 ^ m) + b) := by
          congr 1
          have ht1 : (x ^ (2 ^ m) * (b ^ (2 ^ m + 1) * T)) / (b * x) =
              T ^ 2 * b ^ (2 ^ m) := by
            rw [← hTx, hpowb]
            field_simp [hb0, hx0]
          have ht2 : (x * (b ^ (2 ^ m + 1) * T)) / (b ^ (2 ^ m) * x ^ (2 ^ m)) = b := by
            rw [← hTx, hpowb]
            field_simp [hb2m0, hx0, pow_ne_zero _ hx0]
            exact div_self (pow_ne_zero _ hx0)
          rw [ht1, ht2]
    rw [hlhs] at hclear
    have hpoly : T ^ 2 * b ^ (2 ^ m) + b = T * b ^ (2 ^ m + 1) :=
      mul_left_cancel₀ hα0 (hclear.trans (by ring))
    rw [hb_rel] at hpoly
    refine charTwo_zero_of_eq (T * b ^ (2 ^ m) + T * b) ?_
    calc
      (T * b ^ (2 ^ m) + b) * (T + 1) =
          (T ^ 2 * b ^ (2 ^ m) + b - T * (b ^ (2 ^ m) + b)) +
            2 * (T * b ^ (2 ^ m) + T * b) := by ring
      _ = 2 * (T * b ^ (2 ^ m) + T * b) := by rw [sub_eq_zero.2 hpoly, zero_add]
  have hcontra_fixed : ∀ u v : F, u ≠ 0 → u ≠ 1 → u ^ (2 ^ m) = u →
      u ^ (2 ^ m) * v + u * v ^ (2 ^ m) = b * u * v →
      (u + v) ^ (2 ^ m) + (b + 1) * (u + v) + b = 0 → False := by
    intro u v hu0 hu1 hu_frob h1_uv h2_uv
    rw [hu_frob] at h1_uv
    rw [add_pow_two_pow, hu_frob] at h2_uv
    have hv_eq : v ^ (2 ^ m) + (b + 1) * v = 0 := by
      apply mul_left_cancel₀ hu0
      rw [mul_zero]
      refine charTwo_zero_of_eq (b * u * v) ?_
      calc
        u * (v ^ (2 ^ m) + (b + 1) * v) =
            (u * v + u * v ^ (2 ^ m) - b * u * v) + 2 * (b * u * v) := by ring
        _ = 2 * (b * u * v) := by rw [sub_eq_zero.2 h1_uv, zero_add]
    have hu1_ne : u + 1 ≠ 0 := fun h0 ↦ hu1 (CharTwo.add_eq_zero.1 h0)
    have hzero : b * (u + 1) = 0 := by
      refine charTwo_zero_of_eq u ?_
      calc
        b * (u + 1) =
            (u + v ^ (2 ^ m) + (b + 1) * (u + v) + b) - (v ^ (2 ^ m) + (b + 1) * v) - 2 * u := by
          ring
        _ = 0 - 0 - 2 * u := by rw [h2_uv, hv_eq]
        _ = -(2 * u) := by ring
        _ = 2 * u := CharTwo.neg_eq _
    exact mul_ne_zero hb0 hu1_ne hzero
  rcases mul_eq_zero.1 hquad_T with hTb | hT1
  · have hbx_frob : (b * x) ^ (2 ^ m) = b * x := by
      rw [mul_pow, ← hTx]
      refine CharTwo.add_eq_zero.1 ?_
      calc
        b ^ (2 ^ m) * (T * x) + b * x = (T * b ^ (2 ^ m) + b) * x := by ring
        _ = 0 := by rw [hTb, zero_mul]
    have hy_frob_eq : y ^ (2 ^ m) = y := by
      rw [hy_eq, div_pow, hα_frob, hbx_frob]
    have heq1' : y ^ (2 ^ m) * x + y * x ^ (2 ^ m) = b * y * x := by
      calc
        y ^ (2 ^ m) * x + y * x ^ (2 ^ m) = x ^ (2 ^ m) * y + x * y ^ (2 ^ m) := by ring
        _ = b * x * y := heq1
        _ = b * y * x := by ring
    have heq2' : (y + x) ^ (2 ^ m) + (b + 1) * (y + x) + b = 0 := by
      rwa [add_comm y x]
    exact hcontra_fixed y x hy0 hy1 hy_frob_eq heq1' heq2'
  · have hx_frob : x ^ (2 ^ m) = x := by
      rw [← hTx]
      refine CharTwo.add_eq_zero.1 ?_
      calc
        T * x + x = (T + 1) * x := by ring
        _ = 0 := by rw [hT1, zero_mul]
    exact hcontra_fixed x y hx0 hx1 hx_frob heq1 heq2

theorem bctPowSubOneSys_interior_bound_of_ne_one [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card F = 2 ^ (2 * m)) {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    Nat.card {p : F × F // BctPowSubOneSys m b p.1 p.2 ∧
      p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} ≤ 2 := by
  let _ := Fintype.ofFinite F
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  by_cases hspec : (b + 1) ^ (2 ^ m + 1) = 1
  · have hempty : IsEmpty {p : F × F // BctPowSubOneSys m b p.1 p.2 ∧
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} :=
      ⟨fun ⟨⟨x, y⟩, hsys, hx0, hx1, hy0, hy1⟩ ↦
        bctPowSubOneSys_interior_no_sol_of_special hm hcard hb0 hspec hx0 hx1 hy0 hy1 hsys⟩
    rw [Nat.card_eq_zero.2 (Or.inl hempty)]
    exact Nat.zero_le 2
  · have hsub1 : (b + 1) ^ (2 ^ m + 1) + 1 ≠ 0 := fun h0 ↦ hspec (CharTwo.add_eq_zero.1 h0)
    have hinj : Function.Injective
        (fun q : {p : F × F // BctPowSubOneSys m b p.1 p.2 ∧
            p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} ↦
          (⟨q.1.1, by
            obtain ⟨⟨x, y⟩, hsys, _, _, _, _⟩ := q
            obtain ⟨_, hlin⟩ := bctPowSubOneSys_interior_equations hm hcard hsys
            have hz1 : x + y + 1 = 0 := (mul_eq_zero.1 hlin).resolve_left hsub1
            have hy_eq : y = x + 1 :=
              CharTwo.add_eq_zero.1 (by
                calc
                  y + (x + 1) = x + y + 1 := by ring
                  _ = 0 := hz1)
            rw [derivative_apply_charTwo, add_comm]
            simpa [hy_eq] using hsys.1⟩ :
            {x : F // derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 x = b})) := by
      rintro ⟨⟨x₁, y₁⟩, hsys₁, _, _, _, _⟩ ⟨⟨x₂, y₂⟩, hsys₂, _, _, _, _⟩ h
      have hx_eq : x₁ = x₂ := Subtype.ext_iff.1 h
      obtain ⟨_, hlin₁⟩ := bctPowSubOneSys_interior_equations hm hcard hsys₁
      obtain ⟨_, hlin₂⟩ := bctPowSubOneSys_interior_equations hm hcard hsys₂
      have hz1 : x₁ + y₁ + 1 = 0 := (mul_eq_zero.1 hlin₁).resolve_left hsub1
      have hz2 : x₂ + y₂ + 1 = 0 := (mul_eq_zero.1 hlin₂).resolve_left hsub1
      apply Subtype.ext
      apply Prod.ext hx_eq
      subst hx_eq
      exact add_left_cancel (add_right_cancel (hz1.trans hz2.symm))
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [← ddtEntry_def] at hle
    exact le_trans hle (ddtEntry_pow_two_pow_sub_one_of_ne_zero_ne_one hm hcard hb0 hb1)

theorem bctEntry_split_boundary_interior [Finite F] [CharP F 2] (m : ℕ) (b : F) :
    bctEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 b =
      Nat.card {p : F × F // BctPowSubOneSys m b p.1 p.2 ∧
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} +
      Nat.card {p : F × F // BctPowSubOneSys m b p.1 p.2 ∧
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  let _ := Fintype.ofFinite F
  classical
  rw [bctEntry_eq_card_add_charTwo, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  have hiff : ∀ p : F × F,
      (p.1 ^ (2 ^ m - 1) + p.2 ^ (2 ^ m - 1) = b ∧
        (p.1 + 1) ^ (2 ^ m - 1) + (p.2 + 1) ^ (2 ^ m - 1) = b) ↔
        BctPowSubOneSys m b p.1 p.2 :=
    fun _ ↦ Iff.rfl
  simp_rw [hiff]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : F × F ↦ BctPowSubOneSys m b p.1 p.2))
    (p := fun p : F × F ↦ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)
  rw [Finset.filter_filter, Finset.filter_filter] at hpart
  have hneg : ∀ p : F × F,
      (BctPowSubOneSys m b p.1 p.2 ∧ ¬ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)) ↔
        (BctPowSubOneSys m b p.1 p.2 ∧ p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1) := by
    intro p
    tauto
  simp_rw [hneg] at hpart
  exact hpart.symm

end BoomerangSystem

section EvenTheorem

variable {F : Type*} [Field F] [Finite F]

/-- For $m > 1$ even, the boomerang uniformity of $f(x) = x^{2^m - 1}$ over $\mathbb{F}_{2^{2m}}$
is $2$. -/
theorem boomerangUniformity_pow_two_pow_sub_one_even {m : ℕ} (hm : 1 < m) (heven : Even m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    boomerangUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) = 2 := by
  let _ := Fintype.ofFinite F
  classical
  have : CharP F 2 := charP_two_of_natCard_eq_two_pow (by omega : 1 ≤ 2 * m) hcard
  have hexp : 2 ^ m - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  have hderiv_even : ∀ y : F,
      derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 y = 1 ↔ y = 0 ∨ y = 1 := by
    intro y
    constructor
    · intro hy
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      by_cases hy1 : y = 1
      · exact Or.inr hy1
      right
      have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hmul := congr_arg (fun z ↦ z * ((y + 1) * y)) hy
      rw [derivative_apply_charTwo, add_mul] at hmul
      have hm_a : (y + 1) ^ (2 ^ m - 1) * ((y + 1) * y) = (y ^ (2 ^ m) + 1) * y := by
        calc
          (y + 1) ^ (2 ^ m - 1) * ((y + 1) * y) =
              ((y + 1) ^ (2 ^ m - 1) * (y + 1)) * y := by ring
          _ = (y + 1) ^ (2 ^ m) * y := by rw [← pow_succ, Nat.sub_add_cancel hm1]
          _ = (y ^ (2 ^ m) + 1) * y := by rw [add_pow_two_pow, one_pow]
      have hm_b : y ^ (2 ^ m - 1) * ((y + 1) * y) = y ^ (2 ^ m) * (y + 1) := by
        calc
          y ^ (2 ^ m - 1) * ((y + 1) * y) = (y ^ (2 ^ m - 1) * y) * (y + 1) := by ring
          _ = y ^ (2 ^ m) * (y + 1) := by rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [hm_a, hm_b, one_mul] at hmul
      have hsq_eq : y ^ (2 ^ m) = y ^ 2 := by
        refine CharTwo.add_eq_zero.1 (charTwo_zero_of_eq (y ^ 2 - y * y ^ (2 ^ m)) ?_)
        calc
          y ^ (2 ^ m) + y ^ 2 =
              ((y ^ (2 ^ m) + 1) * y + y ^ (2 ^ m) * (y + 1) - (y + 1) * y) +
                2 * (y ^ 2 - y * y ^ (2 ^ m)) := by ring
          _ = 2 * (y ^ 2 - y * y ^ (2 ^ m)) := by rw [sub_eq_zero.2 hmul, zero_add]
      have hpow2 : y ^ (2 ^ m) = (y ^ 2) ^ (2 ^ (m - 1)) := by
        have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
        conv_lhs => rw [hm_eq, pow_succ, mul_comm, pow_mul]
      rw [hpow2] at hsq_eq
      have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
      have hy2_sub : (y ^ 2) ^ (2 ^ (m - 1) - 1) = 1 :=
        (pow_two_pow_sub_one_eq_one_iff hy2_ne).2 hsq_eq
      have hy2_one : y ^ 2 = 1 :=
        ((pow_two_pow_sub_one_eq_one_iff_cube_root (by omega) hcard hy2_ne).2 heven).1 hy2_sub
      have hy1_sq : (y + 1) ^ 2 = 0 := by
        have hadd : (y + 1) ^ 2 = y ^ 2 + 1 := by
          simpa using add_pow_two_pow y 1 1
        rw [hadd, hy2_one, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.1 ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).1 hy1_sq)
    · rintro (rfl | rfl)
      · rw [derivative_apply_charTwo]; simp [hexp]
      · rw [derivative_apply_charTwo]; simp [CharTwo.add_self_eq_zero, hexp]
  have hbdry_one :
      Nat.card {p : F × F // BctPowSubOneSys m 1 p.1 p.2 ∧
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} = 2 := by
    let S : Finset (F × F) := {(0, 1), (1, 0)}
    have hS_card : S.card = 2 :=
      Finset.card_pair (fun h ↦ zero_ne_one (Prod.ext_iff.1 h).1)
    have heq : {p : F × F // BctPowSubOneSys m 1 p.1 p.2 ∧
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} ≃ S :=
      { toFun := fun ⟨⟨x, y⟩, hsys, hbd⟩ ↦ by
          refine ⟨(x, y), ?_⟩
          rcases hbd with rfl | rfl | rfl | rfl
          · obtain ⟨hy1, hder⟩ := (bctPowSubOneSys_zero_left_iff (by omega)).1 hsys
            rcases (hderiv_even y).1 hder with rfl | rfl
            · simp [hexp] at hy1
            · simp [S]
          · obtain ⟨hy0, hder⟩ := (bctPowSubOneSys_one_left_iff (by omega)).1 hsys
            rcases (hderiv_even y).1 hder with rfl | rfl
            · simp [S]
            · rw [one_pow, CharTwo.add_self_eq_zero] at hy0
              exact absurd hy0 one_ne_zero
          · obtain ⟨hx1, hder⟩ :=
              (bctPowSubOneSys_zero_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
            rcases (hderiv_even x).1 hder with rfl | rfl
            · simp [hexp] at hx1
            · simp [S]
          · obtain ⟨hx0, hder⟩ :=
              (bctPowSubOneSys_one_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
            rcases (hderiv_even x).1 hder with rfl | rfl
            · simp [S]
            · rw [one_pow, CharTwo.add_self_eq_zero] at hx0
              exact absurd hx0 one_ne_zero
        invFun := fun ⟨p, hp⟩ ↦ by
          refine ⟨p, ?_⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ⟨(bctPowSubOneSys_zero_left_iff (by omega)).2
              ⟨one_pow _, (hderiv_even 1).2 (Or.inr rfl)⟩, Or.inl rfl⟩
          · exact ⟨(bctPowSubOneSys_one_left_iff (by omega)).2
              ⟨by simp [hexp, CharTwo.add_self_eq_zero], (hderiv_even 0).2 (Or.inl rfl)⟩,
              Or.inr (Or.inl rfl)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]
  have hint_one :
      Nat.card {p : F × F // BctPowSubOneSys m 1 p.1 p.2 ∧
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} = 0 := by
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨⟨x, y⟩, hsys, hx0, hx1, _, _⟩ ↦ ?_⟩
    obtain ⟨_, hlin⟩ := bctPowSubOneSys_interior_equations (by omega) hcard hsys
    have htwo_pow : ((1 : F) + 1) ^ (2 ^ m + 1) = 0 := by
      rw [CharTwo.add_self_eq_zero, zero_pow (Nat.succ_ne_zero _)]
    rw [htwo_pow, zero_add, one_mul] at hlin
    have hy_eq : y = x + 1 :=
      CharTwo.add_eq_zero.1 (by
        calc
          y + (x + 1) = x + y + 1 := by ring
          _ = 0 := hlin)
    have hder : derivative (fun z : F ↦ z ^ (2 ^ m - 1)) 1 x = 1 := by
      rw [derivative_apply_charTwo, add_comm]
      simpa [hy_eq] using hsys.1
    rcases (hderiv_even x).1 hder with rfl | rfl
    · exact hx0 rfl
    · exact hx1 rfl
  have hbct_one : bctEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 1 = 2 := by
    rw [bctEntry_split_boundary_interior, hbdry_one, hint_one]
  refine le_antisymm ?_ ?_
  · rw [boomerangUniformity_pow_le_iff]
    intro b hb0
    by_cases hb1 : b = 1
    · subst b
      exact le_of_eq hbct_one
    · have hbdry_zero :
          Nat.card {p : F × F // BctPowSubOneSys m b p.1 p.2 ∧
            (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)} = 0 := by
        rw [Nat.card_eq_zero]
        left
        refine ⟨fun ⟨⟨x, y⟩, hsys, hbd⟩ ↦ ?_⟩
        rcases hbd with rfl | rfl | rfl | rfl
        · obtain ⟨hyb, hder⟩ := (bctPowSubOneSys_zero_left_iff (by omega)).1 hsys
          rcases (hderiv_even y).1 hder with rfl | rfl
          · rw [zero_pow hexp] at hyb; exact hb0 hyb.symm
          · rw [one_pow] at hyb; exact hb1 hyb.symm
        · obtain ⟨hyb, hder⟩ := (bctPowSubOneSys_one_left_iff (by omega)).1 hsys
          rcases (hderiv_even y).1 hder with rfl | rfl
          · rw [zero_pow hexp] at hyb
            exact hb1 (CharTwo.add_eq_zero.1 hyb.symm)
          · rw [one_pow] at hyb
            exact hb0 (add_right_cancel (hyb.symm.trans (zero_add 1).symm))
        · obtain ⟨hxb, hder⟩ :=
            (bctPowSubOneSys_zero_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
          rcases (hderiv_even x).1 hder with rfl | rfl
          · rw [zero_pow hexp] at hxb; exact hb0 hxb.symm
          · rw [one_pow] at hxb; exact hb1 hxb.symm
        · obtain ⟨hxb, hder⟩ :=
            (bctPowSubOneSys_one_left_iff (by omega)).1 (bctPowSubOneSys_comm hsys)
          rcases (hderiv_even x).1 hder with rfl | rfl
          · rw [zero_pow hexp] at hxb
            exact hb1 (CharTwo.add_eq_zero.1 hxb.symm)
          · rw [one_pow] at hxb
            exact hb0 (add_right_cancel (hxb.symm.trans (zero_add 1).symm))
      rw [bctEntry_split_boundary_interior, hbdry_zero, zero_add]
      exact bctPowSubOneSys_interior_bound_of_ne_one (by omega) hcard hb0 hb1
  · calc
      2 = bctEntry (fun x : F ↦ x ^ (2 ^ m - 1)) 1 1 := hbct_one.symm
      _ ≤ boomerangUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) :=
          bctEntry_le_boomerangUniformity (fun x : F ↦ x ^ (2 ^ m - 1)) one_ne_zero one_ne_zero

end EvenTheorem

end

end Papers.arxiv_2105_04284
