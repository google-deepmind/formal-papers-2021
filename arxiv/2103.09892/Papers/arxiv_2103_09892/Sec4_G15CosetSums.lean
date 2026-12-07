module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen P. Humphries, Nathan L. Nicholson,
   "Difference sets disjoint from a subgroup II: groups of order $4p^2$", arXiv:2103.09892,
   https://arxiv.org/abs/2103.09892, DOI: https://doi.org/10.1007/s00373-021-02355-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09892.Sec4_G15SetupAndDual

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 4 of `arxiv-2103.09892`, Part 2: $G_{15}$ Coset Sums and Elimination

Formalizes the remainder of Section 4 (`main.tex:421-426, 577-873`) of Humphries–Nicholson
(`arXiv:2103.09892`) under standard Lean axioms, completing the elimination of `IiamsG15 p f`:

1. Prime congruence `p % 4 = 1` from `(f ^ 2 + 1) % p = 0` for odd primes `p`.
2. Orbit-sum evaluations of `g15Z4`, `g15Z5`, and `g15Z6` (Proposition 4.4, `main.tex:579-818`).
3. Cancellation `g15Z4 + g15Z5 + g15Z6 = 0` (Corollary 4.5, `main.tex:820-865`).
4. Total coset-sum identity `Z_x + Z_{xz^2} + Z_{x^{p_2}z^2} = 1` (Theorem 4.1,
   `main.tex:424-426, 867-871`).
5. Elimination of DRAD difference sets in `IiamsG15 p f` (`main.tex:421-422, 873`).

## Main declarations

- `Papers.arxiv_2103_09892.g15_prime_mod_four_eq_one`
- `Papers.arxiv_2103_09892.g15Z4_eq`
- `Papers.arxiv_2103_09892.g15Z5_eq`
- `Papers.arxiv_2103_09892.g15Z6_eq`
- `Papers.arxiv_2103_09892.g15Z4_add_Z5_add_Z6_eq_zero`
- `Papers.arxiv_2103_09892.g15Z_sum_eq_one`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_iiamsG15`
- `Papers.arxiv_2103_09892.not_isDradGroup_iiamsG15`

## Source correspondence

- `main.tex` (`arXiv:2103.09892`):
  - Proposition 4.4 (`main.tex:579-818`): `g15Z4_eq`, `g15Z5_eq`, `g15Z6_eq`.
  - Corollary 4.5 (`main.tex:820-865`): `g15Z4_add_Z5_add_Z6_eq_zero`.
  - Theorem 4.1 (`main.tex:424-426, 867-871`): `g15Z_sum_eq_one`.
  - `main.tex:421-422, 873`: `not_isDradDifferenceSet_iiamsG15`, `not_isDradGroup_iiamsG15`.

## Formalization notes

None. (In the intermediate prose derivation of Corollary 4.5 at `main.tex:825, 838, 861`,
minor display typos omit a $\Sigma_{\mathcal{Y}}(x^{p_2} z^2)$ term, write $\Sigma_{\mathcal{Y}}$
with `x^{p_2}` instead of `x^{p_2} z^2`, and write `x^{a+1+p_2} z^2` for `x^{a+p_2} z^2`; the
stated results Proposition 4.4, Corollary 4.5, and Theorem 4.1 hold cleanly as stated.)
-/

public section

namespace Papers.arxiv_2103_09892

open Finset PresentedGroup PaperLib.Combinatorics.MenonDifferenceSet PaperLib.GroupTheory

section ArithmeticAndHelpers

/-- Since `-1` is a square modulo `p`, an odd prime `p` with `(f ^ 2 + 1) % p = 0` satisfies
`p % 4 = 1`. -/
theorem g15_prime_mod_four_eq_one {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne3 : p % 4 ≠ 3 :=
    ZMod.exists_sq_eq_neg_one_iff.mp ⟨(f : ZMod p), by rw [← sq, zmod_sq_eq_neg_one hf]⟩
  have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  omega

private lemma g15_five_le_p {p f : ℕ} (hp : p.Prime) (hodd : Odd p) (hf : (f ^ 2 + 1) % p = 0) :
    5 ≤ p := by
  have hmod4 := g15_prime_mod_four_eq_one hp hodd hf
  have h2 := hp.two_le
  omega

private lemma g15_even_half {p f : ℕ} (hp : p.Prime) (hodd : Odd p) (hf : (f ^ 2 + 1) % p = 0) :
    Even ((p - 1) / 2) := by
  have hmod4 := g15_prime_mod_four_eq_one hp hodd hf
  exact ⟨p / 4, by omega⟩

private lemma g15_two_mul_half_add_one {p : ℕ} (hodd : Odd p) : 2 * ((p - 1) / 2) + 1 = p := by
  rcases hodd with ⟨m, rfl⟩
  omega

private lemma g15Elem_x_pow_mul_z_sq {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (n : ℕ) :
    (IiamsG15.x p f) ^ n * (IiamsG15.z p f) ^ 2 = g15Elem p f (n : ZMod p) 0 2 := by
  rw [g15Elem_x_pow hp hf, g15Elem_z_two hp hf, g15Elem_mul_zero hp hf, add_zero, zero_add]

private lemma g15SigmaY_elem_eq_sum {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    [NeZero p] (a : ZMod p) (w : ZMod 4) :
    (∑ b : ZMod p, g15EpsBar p f (g15Elem p f a b w)) = g15SigmaY p f (g15Elem p f a 0 w) := by
  rw [g15SigmaY_eq_sum_zmod hp hf]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg (g15EpsBar p f) ?_
  rw [g15Elem_mul_zero hp hf, zero_add, add_zero]

private lemma g15SigmaY_zero_elem {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (w : ZMod 4) (hw : w = 0 ∨ w = 2) : g15SigmaY p f (g15Elem p f 0 0 w) = 0 :=
  g15SigmaY_of_mem ((g15Elem_mem_H_iff hp hf 0 0 w).mpr ⟨rfl, hw⟩)

private lemma g15Elem_notMem_H_of_ne_zero {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) (w : ZMod 4) :
    g15Elem p f a b w ∉ g15SubgroupH p f := by
  rw [g15Elem_mem_H_iff hp hf]
  exact fun h ↦ ha h.1

private lemma g15SigmaY_neg_elem_zero {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) {a : ZMod p} (ha : a ≠ 0) :
    g15SigmaY p f (g15Elem p f (-a) 0 0) = 1 + g15SigmaY p f (g15Elem p f a 0 0) := by
  have hinv := g15SigmaY_inv_of_notMem hp hodd hf (g15Elem_notMem_H_of_ne_zero hp hf ha 0 0)
  rwa [g15Elem_inv_zero hp hf, neg_zero] at hinv

private lemma g15SigmaY_neg_elem_two {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) {a : ZMod p} (ha : a ≠ 0) :
    g15SigmaY p f (g15Elem p f (-a) 0 2) = 1 + g15SigmaY p f (g15Elem p f a 0 2) := by
  have hinv := g15SigmaY_inv_of_notMem hp hodd hf (g15Elem_notMem_H_of_ne_zero hp hf ha 0 2)
  rwa [g15Elem_inv_two hp hf] at hinv

private lemma g15SigmaY_mul_neg_elem_zero {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) (a : ZMod p) :
    g15SigmaY p f (g15Elem p f a 0 0) * g15SigmaY p f (g15Elem p f (-a) 0 0) = 0 := by
  have hmul := g15SigmaY_mul_inv hp hodd hf (g15Elem p f a 0 0)
  rwa [g15Elem_inv_zero hp hf, neg_zero] at hmul

private lemma g15SigmaY_mul_neg_elem_two {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) (a : ZMod p) :
    g15SigmaY p f (g15Elem p f a 0 2) * g15SigmaY p f (g15Elem p f (-a) 0 2) = 0 := by
  have hmul := g15SigmaY_mul_inv hp hodd hf (g15Elem p f a 0 2)
  rwa [g15Elem_inv_two hp hf] at hmul

end ArithmeticAndHelpers

section FinsetHelpers

private lemma zmod_natCast_ne_zero {p a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hap, ZMod.val_zero] at hval
  omega

private lemma zmod_natCast_ne_zero_of_lt_two_mul {p a : ℕ} (hpa : p < a)
    (ha2p : a < 2 * p) : (a : ZMod p) ≠ 0 := by
  have hcast : (a : ZMod p) = ((a - p : ℕ) : ZMod p) := by
    conv_lhs => rw [show a = p + (a - p) by omega]
    rw [Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [hcast]
  exact zmod_natCast_ne_zero (by omega) (by omega)

private lemma zmod_eq_neg_of_add_eq {p : ℕ} {a b : ℕ} (hab : a + b = p) :
    (a : ZMod p) = -(b : ZMod p) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, hab, ZMod.natCast_self]

private lemma quot_cross_cancel {p f : ℕ} (a b : g15QuotRing p f) :
    b * a + (1 + a) * (1 + b) = 1 + (a + b) := by
  calc b * a + (1 + a) * (1 + b) = 1 + (a + b) + 2 * (b * a) := by ring
    _ = 1 + (a + b) := by rw [g15QuotRing.two_eq_zero, zero_mul, add_zero]

private lemma sum_zmod_eq_sum_Icc_of_zero {p : ℕ} [NeZero p] (hp : 0 < p) {M : Type*}
    [AddCommMonoid M] (F : ZMod p → M) (h0 : F 0 = 0) :
    (∑ a : ZMod p, F a) = ∑ a ∈ Finset.Icc 1 (p - 1), F (a : ZMod p) := by
  rw [← g15_sum_range_eq_sum_zmod, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp,
    Nat.cast_zero, h0, zero_add]
  have hIco : Finset.Ico 1 p = Finset.Icc 1 (p - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]

private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] {a b c : ℕ} (hab : a ≤ b + 1)
    (hbc : b ≤ c) (F : ℕ → M) :
    (∑ k ∈ Finset.Icc a c, F k) =
      (∑ k ∈ Finset.Icc a b, F k) + ∑ k ∈ Finset.Icc (b + 1) c, F k := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Icc_top {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (F : ℕ → M) : (∑ k ∈ Finset.Icc a b, F k) = F b + ∑ k ∈ Finset.Icc a (b - 1), F k := by
  have hins : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : b ∉ Finset.Icc a (b - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hins, Finset.sum_insert hnot]

private lemma sum_Icc_bot {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b) (F : ℕ → M) :
    (∑ k ∈ Finset.Icc a b, F k) = F a + ∑ k ∈ Finset.Icc (a + 1) b, F k := by
  have hins : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : a ∉ Finset.Icc (a + 1) b := by simp only [Finset.mem_Icc]; omega
  rw [hins, Finset.sum_insert hnot]

private lemma sum_Icc_shift {M : Type*} [AddCommMonoid M] (a b d : ℕ) (F : ℕ → M) :
    (∑ k ∈ Finset.Icc a b, F (k + d)) = ∑ k ∈ Finset.Icc (a + d) (b + d), F k :=
  Finset.sum_bij (fun k _ ↦ k + d) (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ heq ↦ by omega)
    (fun y hy ↦ ⟨y - d, by simp only [Finset.mem_Icc] at hy ⊢; omega, by
      simp only [Finset.mem_Icc] at hy; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_one_const_quot {p f : ℕ} (n : ℕ) :
    (∑ _k ∈ Finset.Icc 1 n, (1 : g15QuotRing p f)) = (n : g15QuotRing p f) := by
  simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]

private lemma sum_Icc_telescope_quot {p f : ℕ} (w : ℕ → g15QuotRing p f) :
    ∀ k : ℕ, (∑ c ∈ Finset.Icc 1 (k + 1), (w c + w (c + 1))) = w 1 + w (k + 2)
  | 0 => by simp
  | k + 1 => by
    rw [sum_Icc_top (by omega : 1 ≤ k + 2) (by omega),
      show k + 2 - 1 = k + 1 by omega, sum_Icc_telescope_quot w k]
    calc (w (k + 2) + w (k + 3)) + (w 1 + w (k + 2))
      _ = w 1 + (w (k + 2) + w (k + 2)) + w (k + 3) := by ring
      _ = w 1 + w (k + 3) := by rw [g15QuotRing.add_self_eq_zero, add_zero]

end FinsetHelpers

section CosetSumReduction

private lemma g15CosetSumOn_N_sdiff_H_eq {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    [Fintype (IiamsG15 p f)] (c : ZMod p) (d : Bool) :
    g15CosetSumOn p f {h | h ∈ g15SubgroupN p f ∧ h ∉ g15SubgroupH p f}
      (g15Elem p f c 0 (if d then 2 else 0)) =
      ∑ a ∈ Finset.Icc 1 (p - 1),
        (g15SigmaY p f (g15Elem p f (c + a) 0 (if d then 2 else 0)) *
            g15SigmaY p f (g15Elem p f (a : ZMod p) 0 0) +
          g15SigmaY p f (g15Elem p f (c + a) 0 (if d then 0 else 2)) *
            g15SigmaY p f (g15Elem p f (a : ZMod p) 0 2)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let E := g15EpsBar p f
  let Y (i : ZMod p) := g15Elem p f 0 i 0
  let k := g15Elem p f c 0 (if d then 2 else 0)
  have hYshift (a b : ZMod p) (w : ZMod 4) :
      (∑ i : ZMod p, E (Y i * k * g15Elem p f a b w)) =
        g15SigmaY p f (g15Elem p f (c + a) 0 (if d then 2 + w else w)) := by
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmul (i : ZMod p) :
          Y i * k * g15Elem p f a b w = g15Elem p f (c + a) (1 * i + b) w := by
        simpa [Y, k] using g15Elem_yk0 hp hf i c a b w
      simp_rw [hmul, g15_sum_zmod_bij_affine 1 1 b (one_mul 1)
          fun i ↦ E (g15Elem p f (c + a) i w)]
      exact g15SigmaY_elem_eq_sum hp hf (c + a) w
    · simp only [↓reduceIte]
      have hmul (i : ZMod p) :
          Y i * k * g15Elem p f a b w = g15Elem p f (c + a) (1 * i + (-b)) (2 + w) := by
        simpa [Y, k, sub_eq_add_neg] using g15Elem_yk2 hp hf i c a b w
      simp_rw [hmul, g15_sum_zmod_bij_affine 1 1 (-b) (one_mul 1)
          fun i ↦ E (g15Elem p f (c + a) i (2 + w))]
      exact g15SigmaY_elem_eq_sum hp hf (c + a) (2 + w)
  have hterm (a : ZMod p) :
      (∑ b : ZMod p, ∑ i : ZMod p,
          (E (Y i * k * g15Elem p f a b 0) * E (g15Elem p f a b 0) +
            E (Y i * k * g15Elem p f a b 2) * E (g15Elem p f a b 2))) =
        g15SigmaY p f (g15Elem p f (c + a) 0 (if d then 2 else 0)) *
            g15SigmaY p f (g15Elem p f a 0 0) +
          g15SigmaY p f (g15Elem p f (c + a) 0 (if d then 0 else 2)) *
            g15SigmaY p f (g15Elem p f a 0 2) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hYshift]
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      g15SigmaY_elem_eq_sum hp hf a 0, g15SigmaY_elem_eq_sum hp hf a 2]
    cases d <;> simp [show (2 : ZMod 4) + 2 = 0 by decide]
  rw [g15CosetSumOn_eq_sum_zmod hp hf]
  trans ∑ i : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
      if a ≠ 0 then
        E (Y i * k * g15Elem p f a b 0) * E (g15Elem p f a b 0) +
          E (Y i * k * g15Elem p f a b 2) * E (g15Elem p f a b 2)
      else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [g15_sum_zmod4 hp hf]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases ha : a = 0 <;> simp [E, Y, k, ha, g15Elem_mem_N_iff hp hf,
      g15Elem_mem_H_iff hp hf, show (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧
        (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 2 by decide]
  rw [Finset.sum_comm]
  have hz0 := g15SigmaY_zero_elem hp hf 0 (Or.inl rfl)
  have hz2 := g15SigmaY_zero_elem hp hf 2 (Or.inr rfl)
  trans ∑ a : ZMod p,
      (g15SigmaY p f (g15Elem p f (c + a) 0 (if d then 2 else 0)) *
          g15SigmaY p f (g15Elem p f a 0 0) +
        g15SigmaY p f (g15Elem p f (c + a) 0 (if d then 0 else 2)) *
          g15SigmaY p f (g15Elem p f a 0 2))
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a = 0
    · subst ha
      rw [Finset.sum_congr rfl fun x _ ↦
          Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_const_zero, add_zero, hz0, hz2, mul_zero, mul_zero, add_zero]
    · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Finset.sum_comm, hterm]
  exact sum_zmod_eq_sum_Icc_of_zero hp.pos _
    (by rw [add_zero, hz0, hz2, mul_zero, mul_zero, add_zero])

private lemma g15_swap_cross_sum {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) {lo hi c : ℕ} (hzero : ((c + (lo + hi) : ℕ) : ZMod p) = 0)
    (hca : ∀ a ∈ Finset.Icc lo hi, ((c + a : ℕ) : ZMod p) ≠ 0)
    (ha : ∀ a ∈ Finset.Icc lo hi, (a : ZMod p) ≠ 0) :
    (∑ a ∈ Finset.Icc lo hi,
      (g15SigmaY p f (g15Elem p f ((c : ZMod p) + (a : ZMod p)) 0 2) *
          g15SigmaY p f (g15Elem p f (a : ZMod p) 0 0) +
        g15SigmaY p f (g15Elem p f ((c : ZMod p) + (a : ZMod p)) 0 0) *
          g15SigmaY p f (g15Elem p f (a : ZMod p) 0 2))) =
      ∑ b ∈ Finset.Icc lo hi,
        (1 + (g15SigmaY p f (g15Elem p f (b : ZMod p) 0 0) +
          g15SigmaY p f (g15Elem p f ((c : ZMod p) + (b : ZMod p)) 0 2))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Finset.sum_add_distrib]
  have hswap : (∑ a ∈ Finset.Icc lo hi,
      g15SigmaY p f (g15Elem p f ((c : ZMod p) + (a : ZMod p)) 0 0) *
        g15SigmaY p f (g15Elem p f (a : ZMod p) 0 2)) =
      ∑ b ∈ Finset.Icc lo hi,
        (1 + g15SigmaY p f (g15Elem p f (b : ZMod p) 0 0)) *
          (1 + g15SigmaY p f (g15Elem p f ((c : ZMod p) + (b : ZMod p)) 0 2)) := by
    refine Finset.sum_bij (fun a _ ↦ lo + hi - a)
      (fun a ha' ↦ by simp only [Finset.mem_Icc] at ha' ⊢; omega)
      (fun _ h1 _ h2 heq ↦ by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun b hb ↦ ⟨lo + hi - b, by simp only [Finset.mem_Icc] at hb ⊢; omega, by
        simp only [Finset.mem_Icc] at hb; omega⟩) fun a ha' ↦ ?_
    have hb_mem : lo + hi - a ∈ Finset.Icc lo hi := by
      simp only [Finset.mem_Icc] at ha' ⊢; omega
    have hb1 : ((lo + hi - a : ℕ) : ZMod p) ≠ 0 := ha _ hb_mem
    have hb2 : ((c + (lo + hi - a) : ℕ) : ZMod p) ≠ 0 := hca _ hb_mem
    have hca_neg : (c : ZMod p) + (a : ZMod p) = -((lo + hi - a : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, ← Nat.cast_add]
      simpa only [show c + a + (lo + hi - a) = c + (lo + hi) by
        simp only [Finset.mem_Icc] at ha'; omega] using hzero
    have ha_neg : (a : ZMod p) = -((c + (lo + hi - a) : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add]
      simpa only [show a + (c + (lo + hi - a)) = c + (lo + hi) by
        simp only [Finset.mem_Icc] at ha'; omega] using hzero
    rw [hca_neg, ha_neg, g15SigmaY_neg_elem_zero hp hodd hf hb1,
      g15SigmaY_neg_elem_two hp hodd hf hb2, Nat.cast_add]
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ quot_cross_cancel _ _

end CosetSumReduction

section PropositionAndCorollaries

private lemma g15_prop_z4_branch {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) (w : ZMod p → g15QuotRing p f) (hw0 : w 0 = 0)
    (hwinv : ∀ a : ZMod p, a ≠ 0 → w (-a) = 1 + w a)
    (hwmul : ∀ a : ZMod p, w a * w (-a) = 0) :
    (∑ a ∈ Finset.Icc 1 (p - 1), w (1 + (a : ZMod p)) * w (a : ZMod p)) =
      1 + w 1 + w (((p - 1) / 2 : ℕ) : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp5 := g15_five_le_p hp hodd hf
  have hev := g15_even_half hp hodd hf
  have hp_eq' := g15_two_mul_half_add_one hodd
  set p₂ := (p - 1) / 2
  have hp2_ge : 2 ≤ p₂ := by omega
  rw [sum_Icc_top (by omega : 1 ≤ p - 1) (by omega)]
  have htop : w (1 + ((p - 1 : ℕ) : ZMod p)) * w ((p - 1 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (p - 1) = p by omega, ZMod.natCast_self, hw0,
      zero_mul]
  rw [htop, zero_add, show p - 1 - 1 = p - 2 by omega,
    sum_Icc_split (by omega : 1 ≤ p₂ + 1) (by omega : p₂ ≤ p - 2),
    sum_Icc_top (by omega : 1 ≤ p₂) (by omega)]
  have hmid : w (1 + (p₂ : ZMod p)) * w (p₂ : ZMod p) = 0 := by
    have hcast : (1 : ZMod p) + (p₂ : ZMod p) = -(p₂ : ZMod p) := by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact zmod_eq_neg_of_add_eq (by omega)
    rw [hcast, mul_comm, hwmul]
  rw [hmid, zero_add]
  have htail : (∑ a ∈ Finset.Icc (p₂ + 1) (p - 2), w (1 + (a : ZMod p)) * w (a : ZMod p)) =
      ∑ c ∈ Finset.Icc 1 (p₂ - 1),
        (1 + w (c : ZMod p)) * (1 + w (((c + 1 : ℕ) : ZMod p))) := by
    refine Finset.sum_bij (fun a _ ↦ p - 1 - a)
      (fun a ha ↦ by simp only [Finset.mem_Icc] at ha ⊢; omega)
      (fun _ h1 _ h2 heq ↦ by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun c hc ↦ ⟨p - 1 - c, by simp only [Finset.mem_Icc] at hc ⊢; omega, by
        simp only [Finset.mem_Icc] at hc; omega⟩) fun a ha ↦ ?_
    simp only [Finset.mem_Icc] at ha
    have hc1 : ((p - 1 - a : ℕ) : ZMod p) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
    have hc2 : ((p - 1 - a + 1 : ℕ) : ZMod p) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
    have h1a : (1 : ZMod p) + (a : ZMod p) = -((p - 1 - a : ℕ) : ZMod p) := by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact zmod_eq_neg_of_add_eq (by omega)
    have ha' : (a : ZMod p) = -((p - 1 - a + 1 : ℕ) : ZMod p) := zmod_eq_neg_of_add_eq (by omega)
    rw [h1a, ha', hwinv _ hc1, hwinv _ hc2]
  rw [htail, ← Finset.sum_add_distrib]
  have hcomb : (∑ c ∈ Finset.Icc 1 (p₂ - 1),
      (w (1 + (c : ZMod p)) * w (c : ZMod p) +
        (1 + w (c : ZMod p)) * (1 + w ((c + 1 : ℕ) : ZMod p)))) =
      ∑ c ∈ Finset.Icc 1 (p₂ - 1), (1 + (w (c : ZMod p) + w ((c + 1 : ℕ) : ZMod p))) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show (1 : ZMod p) + (c : ZMod p) = ((c + 1 : ℕ) : ZMod p) by push_cast; ring]
    exact quot_cross_cancel (w (c : ZMod p)) (w ((c + 1 : ℕ) : ZMod p))
  rw [hcomb, Finset.sum_add_distrib, sum_Icc_one_const_quot]
  have hodd_p2 : Odd (p₂ - 1) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  rw [g15QuotRing.natCast_odd hodd_p2]
  have htel := sum_Icc_telescope_quot (fun k ↦ w (k : ZMod p)) (p₂ - 2)
  rw [show p₂ - 2 + 1 = p₂ - 1 by omega, show p₂ - 2 + 2 = p₂ by omega] at htel
  rw [htel, Nat.cast_one, add_assoc]

/-- Orbit-sum evaluation of $Z_4$ (Proposition 4.4(i), `main.tex:581`):
$Z_4 = \Sigma_{\mathcal{Y}}(x) + \Sigma_{\mathcal{Y}}(x^{p_2}) + \Sigma_{\mathcal{Y}}(xz^2) +
\Sigma_{\mathcal{Y}}(x^{p_2}z^2) \pmod{\mathcal{I}}$. -/
theorem g15Z4_eq {p f : ℕ} (hp : p.Prime) (hodd : Odd p) (hf : (f ^ 2 + 1) % p = 0)
    [Fintype (IiamsG15 p f)] :
    g15Z4 p f =
      g15SigmaY p f (IiamsG15.x p f) +
        g15SigmaY p f ((IiamsG15.x p f) ^ ((p - 1) / 2)) +
        g15SigmaY p f (IiamsG15.x p f * (IiamsG15.z p f) ^ 2) +
        g15SigmaY p f ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hred := g15CosetSumOn_N_sdiff_H_eq hp hf 1 false
  simp only [Bool.false_eq_true, ↓reduceIte] at hred
  have hz1 := g15_prop_z4_branch hp hodd hf (fun a ↦ g15SigmaY p f (g15Elem p f a 0 0))
    (g15SigmaY_zero_elem hp hf 0 (Or.inl rfl))
    (fun _ ha ↦ g15SigmaY_neg_elem_zero hp hodd hf ha)
    (fun a ↦ g15SigmaY_mul_neg_elem_zero hp hodd hf a)
  have hz2 := g15_prop_z4_branch hp hodd hf (fun a ↦ g15SigmaY p f (g15Elem p f a 0 2))
    (g15SigmaY_zero_elem hp hf 2 (Or.inr rfl))
    (fun _ ha ↦ g15SigmaY_neg_elem_two hp hodd hf ha)
    (fun a ↦ g15SigmaY_mul_neg_elem_two hp hodd hf a)
  have hv1 : g15SigmaY p f (g15Elem p f 1 0 2) =
      g15SigmaY p f (IiamsG15.x p f * (IiamsG15.z p f) ^ 2) := by
    rw [← pow_one (IiamsG15.x p f), g15Elem_x_pow_mul_z_sq hp hf 1, Nat.cast_one]
  have hlhs : g15Z4 p f =
      (1 + g15SigmaY p f (g15Elem p f 1 0 0) +
          g15SigmaY p f (g15Elem p f ((p - 1) / 2 : ℕ) 0 0)) +
        (1 + g15SigmaY p f (g15Elem p f 1 0 2) +
          g15SigmaY p f (g15Elem p f ((p - 1) / 2 : ℕ) 0 2)) := by
    rw [g15Z4_def, g15Elem_x_one hp hf, hred, Finset.sum_add_distrib, hz1, hz2]
  rw [hlhs, ← g15Elem_x_one hp hf, ← g15Elem_x_pow hp hf ((p - 1) / 2), hv1,
    ← g15Elem_x_pow_mul_z_sq hp hf ((p - 1) / 2)]
  calc (1 + g15SigmaY p f (IiamsG15.x p f) +
          g15SigmaY p f ((IiamsG15.x p f) ^ ((p - 1) / 2))) +
        (1 + g15SigmaY p f (IiamsG15.x p f * (IiamsG15.z p f) ^ 2) +
          g15SigmaY p f ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2))
    _ = (1 + 1) + (g15SigmaY p f (IiamsG15.x p f) +
          g15SigmaY p f ((IiamsG15.x p f) ^ ((p - 1) / 2)) +
          g15SigmaY p f (IiamsG15.x p f * (IiamsG15.z p f) ^ 2) +
          g15SigmaY p f ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2)) := by ring
    _ = _ := by rw [g15QuotRing.add_self_eq_zero, zero_add]

/-- Orbit-sum evaluation of $Z_5$ (Proposition 4.4(ii), `main.tex:583-585`):
$Z_5 = 1 + \sum_{a=1}^{p-2} (\Sigma_{\mathcal{Y}}(x^a) + \Sigma_{\mathcal{Y}}(x^{a+1} z^2))
\pmod{\mathcal{I}}$. -/
theorem g15Z5_eq {p f : ℕ} (hp : p.Prime) (hodd : Odd p) (hf : (f ^ 2 + 1) % p = 0)
    [Fintype (IiamsG15 p f)] :
    g15Z5 p f =
      1 + ∑ a ∈ Finset.Icc 1 (p - 2),
        (g15SigmaY p f ((IiamsG15.x p f) ^ a) +
          g15SigmaY p f ((IiamsG15.x p f) ^ (a + 1) * (IiamsG15.z p f) ^ 2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp5 := g15_five_le_p hp hodd hf
  have hred := g15CosetSumOn_N_sdiff_H_eq hp hf 1 true
  simp only [↓reduceIte] at hred
  have hlhs : g15Z5 p f = ∑ a ∈ Finset.Icc 1 (p - 1),
      (g15SigmaY p f (g15Elem p f ((1 : ZMod p) + (a : ZMod p)) 0 2) *
          g15SigmaY p f (g15Elem p f (a : ZMod p) 0 0) +
        g15SigmaY p f (g15Elem p f ((1 : ZMod p) + (a : ZMod p)) 0 0) *
          g15SigmaY p f (g15Elem p f (a : ZMod p) 0 2)) := by
    rw [g15Z5_def, ← pow_one (IiamsG15.x p f), g15Elem_x_pow_mul_z_sq hp hf 1, Nat.cast_one]
    exact hred
  rw [hlhs, sum_Icc_top (by omega : 1 ≤ p - 1) (by omega)]
  have htop : g15SigmaY p f (g15Elem p f ((1 : ZMod p) + ((p - 1 : ℕ) : ZMod p)) 0 2) *
        g15SigmaY p f (g15Elem p f ((p - 1 : ℕ) : ZMod p) 0 0) +
      g15SigmaY p f (g15Elem p f ((1 : ZMod p) + ((p - 1 : ℕ) : ZMod p)) 0 0) *
        g15SigmaY p f (g15Elem p f ((p - 1 : ℕ) : ZMod p) 0 2) = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (p - 1) = p by omega, ZMod.natCast_self,
      g15SigmaY_zero_elem hp hf 0 (Or.inl rfl), g15SigmaY_zero_elem hp hf 2 (Or.inr rfl),
      zero_mul, zero_mul, add_zero]
  rw [htop, zero_add, show p - 1 - 1 = p - 2 by omega]
  have hswap := g15_swap_cross_sum hp hodd hf (lo := 1) (hi := p - 2) (c := 1)
    (by rw [show 1 + (1 + (p - 2)) = p by omega, ZMod.natCast_self])
    (fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha; exact zmod_natCast_ne_zero (by omega) (by omega))
    (fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha; exact zmod_natCast_ne_zero (by omega) (by omega))
  rw [Nat.cast_one] at hswap
  rw [hswap, Finset.sum_add_distrib, sum_Icc_one_const_quot]
  have hodd_p2 : Odd (p - 2) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
  rw [g15QuotRing.natCast_odd hodd_p2]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [g15Elem_x_pow hp hf, g15Elem_x_pow_mul_z_sq hp hf (b + 1), Nat.cast_add, Nat.cast_one,
    add_comm (b : ZMod p)]

/-- Orbit-sum evaluation of $Z_6$ (Proposition 4.4(iii), `main.tex:587-594`):
$Z_6 = 1 + \Sigma_{\mathcal{Y}}(x^{p_2}z^2) +
\sum_{a=1}^{p_2} (\Sigma_{\mathcal{Y}}(x^a) + \Sigma_{\mathcal{Y}}(x^{a+p_2}z^2)) +
\sum_{a=1}^{p_2} (\Sigma_{\mathcal{Y}}(x^{a+1+p_2}) + \Sigma_{\mathcal{Y}}(x^a z^2))
\pmod{\mathcal{I}}$. -/
theorem g15Z6_eq {p f : ℕ} (hp : p.Prime) (hodd : Odd p) (hf : (f ^ 2 + 1) % p = 0)
    [Fintype (IiamsG15 p f)] :
    g15Z6 p f =
      1 + g15SigmaY p f ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2) +
        ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
          (g15SigmaY p f ((IiamsG15.x p f) ^ a) +
            g15SigmaY p f ((IiamsG15.x p f) ^ (a + (p - 1) / 2) * (IiamsG15.z p f) ^ 2)) +
        ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
          (g15SigmaY p f ((IiamsG15.x p f) ^ (a + 1 + (p - 1) / 2)) +
            g15SigmaY p f ((IiamsG15.x p f) ^ a * (IiamsG15.z p f) ^ 2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp5 := g15_five_le_p hp hodd hf
  have hev := g15_even_half hp hodd hf
  have hp_eq' := g15_two_mul_half_add_one hodd
  set p₂ := (p - 1) / 2
  have hp2_ge : 2 ≤ p₂ := by omega
  have hred := g15CosetSumOn_N_sdiff_H_eq hp hf (p₂ : ZMod p) true
  simp only [↓reduceIte] at hred
  have hlhs : g15Z6 p f = ∑ a ∈ Finset.Icc 1 (p - 1),
      (g15SigmaY p f (g15Elem p f ((p₂ : ZMod p) + (a : ZMod p)) 0 2) *
          g15SigmaY p f (g15Elem p f (a : ZMod p) 0 0) +
        g15SigmaY p f (g15Elem p f ((p₂ : ZMod p) + (a : ZMod p)) 0 0) *
          g15SigmaY p f (g15Elem p f (a : ZMod p) 0 2)) := by
    rw [g15Z6_def, g15Elem_x_pow_mul_z_sq hp hf p₂]
    exact hred
  rw [hlhs, sum_Icc_split (by omega : 1 ≤ p₂ + 1) (by omega : p₂ ≤ p - 1),
    sum_Icc_bot (by omega : p₂ + 1 ≤ p - 1)]
  have hvan : g15SigmaY p f (g15Elem p f ((p₂ : ZMod p) + ((p₂ + 1 : ℕ) : ZMod p)) 0 2) *
        g15SigmaY p f (g15Elem p f ((p₂ + 1 : ℕ) : ZMod p) 0 0) +
      g15SigmaY p f (g15Elem p f ((p₂ : ZMod p) + ((p₂ + 1 : ℕ) : ZMod p)) 0 0) *
        g15SigmaY p f (g15Elem p f ((p₂ + 1 : ℕ) : ZMod p) 0 2) = 0 := by
    rw [← Nat.cast_add, show p₂ + (p₂ + 1) = p by omega, ZMod.natCast_self,
      g15SigmaY_zero_elem hp hf 0 (Or.inl rfl), g15SigmaY_zero_elem hp hf 2 (Or.inr rfl),
      zero_mul, zero_mul, add_zero]
  rw [hvan, zero_add]
  have hswap1 := g15_swap_cross_sum hp hodd hf (lo := 1) (hi := p₂) (c := p₂)
    (by rw [show p₂ + (1 + p₂) = p by omega, ZMod.natCast_self])
    (fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha; exact zmod_natCast_ne_zero (by omega) (by omega))
    (fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha; exact zmod_natCast_ne_zero (by omega) (by omega))
  have hswap2 := g15_swap_cross_sum hp hodd hf (lo := p₂ + 2) (hi := p - 1) (c := p₂)
    (by rw [show p₂ + (p₂ + 2 + (p - 1)) = 2 * p by omega, Nat.cast_mul, ZMod.natCast_self,
      mul_zero])
    (fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha
      exact zmod_natCast_ne_zero_of_lt_two_mul (by omega) (by omega))
    (fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha; exact zmod_natCast_ne_zero (by omega) (by omega))
  rw [show p₂ + 1 + 1 = p₂ + 2 by omega, hswap1, hswap2]
  rw [Finset.sum_add_distrib, sum_Icc_one_const_quot, g15QuotRing.natCast_even hev, zero_add]
  have hodd_card : Odd (p - 1 + 1 - (p₂ + 2)) := by
    rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hsum2 : (∑ b ∈ Finset.Icc (p₂ + 2) (p - 1),
      (1 + (g15SigmaY p f (g15Elem p f (b : ZMod p) 0 0) +
        g15SigmaY p f (g15Elem p f ((p₂ : ZMod p) + (b : ZMod p)) 0 2)))) =
      1 + ∑ b ∈ Finset.Icc (p₂ + 2) (p - 1),
        (g15SigmaY p f (g15Elem p f (b : ZMod p) 0 0) +
          g15SigmaY p f (g15Elem p f ((p₂ : ZMod p) + (b : ZMod p)) 0 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      g15QuotRing.natCast_odd hodd_card]
  rw [hsum2]
  have hpart1 : (∑ b ∈ Finset.Icc 1 p₂,
      (g15SigmaY p f (g15Elem p f (b : ZMod p) 0 0) +
        g15SigmaY p f (g15Elem p f ((p₂ : ZMod p) + (b : ZMod p)) 0 2))) =
      ∑ a ∈ Finset.Icc 1 p₂,
        (g15SigmaY p f ((IiamsG15.x p f) ^ a) +
          g15SigmaY p f ((IiamsG15.x p f) ^ (a + p₂) * (IiamsG15.z p f) ^ 2)) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [g15Elem_x_pow hp hf, g15Elem_x_pow_mul_z_sq hp hf (b + p₂), Nat.cast_add,
      add_comm (b : ZMod p)]
  have hpart2 : (∑ a ∈ Finset.Icc 1 p₂,
      (g15SigmaY p f ((IiamsG15.x p f) ^ (a + 1 + p₂)) +
        g15SigmaY p f ((IiamsG15.x p f) ^ a * (IiamsG15.z p f) ^ 2))) =
      g15SigmaY p f ((IiamsG15.x p f) ^ p₂ * (IiamsG15.z p f) ^ 2) +
        ∑ b ∈ Finset.Icc (p₂ + 2) (p - 1),
          (g15SigmaY p f (g15Elem p f (b : ZMod p) 0 0) +
            g15SigmaY p f (g15Elem p f ((p₂ : ZMod p) + (b : ZMod p)) 0 2)) := by
    rw [sum_Icc_top (by omega : 1 ≤ p₂) (by omega)]
    have hu_top : g15SigmaY p f ((IiamsG15.x p f) ^ (p₂ + 1 + p₂)) = 0 := by
      rw [show p₂ + 1 + p₂ = p by omega, IiamsG15.x_pow]
      simpa [g15Elem_zero] using g15SigmaY_zero_elem hp hf 0 (Or.inl rfl)
    rw [hu_top, zero_add]
    congr 1
    refine Finset.sum_bij (fun a _ ↦ a + 1 + p₂)
      (fun a ha ↦ by simp only [Finset.mem_Icc] at ha ⊢; omega)
      (fun _ _ _ _ heq ↦ by omega)
      (fun b hb ↦ ⟨b - 1 - p₂, by simp only [Finset.mem_Icc] at hb ⊢; omega, by
        simp only [Finset.mem_Icc] at hb; omega⟩) fun a ha ↦ ?_
    simp only [Finset.mem_Icc] at ha
    rw [g15Elem_x_pow hp hf, g15Elem_x_pow_mul_z_sq hp hf]
    congr 2; congr 1
    rw [← Nat.cast_add, show p₂ + (a + 1 + p₂) = p + a by omega, Nat.cast_add, ZMod.natCast_self,
      zero_add]
  rw [hpart1, hpart2]
  calc (∑ a ∈ Finset.Icc 1 p₂, _) +
        (1 + (∑ b ∈ Finset.Icc (p₂ + 2) (p - 1), _))
    _ = (∑ a ∈ Finset.Icc 1 p₂, _) +
          (1 + ((g15SigmaY p f ((IiamsG15.x p f) ^ p₂ * (IiamsG15.z p f) ^ 2) +
              g15SigmaY p f ((IiamsG15.x p f) ^ p₂ * (IiamsG15.z p f) ^ 2)) +
            ∑ b ∈ Finset.Icc (p₂ + 2) (p - 1), _)) := by
        rw [g15QuotRing.add_self_eq_zero, zero_add]
    _ = _ := by ring

/-- Cancellation of the `N \ H` coset sums (Corollary 4.5, `main.tex:820-821`):
$Z_4 + Z_5 + Z_6 = 0 \pmod{\mathcal{I}}$. -/
theorem g15Z4_add_Z5_add_Z6_eq_zero {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG15 p f)] :
    g15Z4 p f + g15Z5 p f + g15Z6 p f = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp5 := g15_five_le_p hp hodd hf
  have hp_eq' := g15_two_mul_half_add_one hodd
  set p₂ := (p - 1) / 2
  have hp2_ge : 2 ≤ p₂ := by omega
  rw [g15Z4_eq hp hodd hf, g15Z5_eq hp hodd hf, g15Z6_eq hp hodd hf]
  let u (n : ℕ) := g15SigmaY p f ((IiamsG15.x p f) ^ n)
  let v (n : ℕ) := g15SigmaY p f ((IiamsG15.x p f) ^ n * (IiamsG15.z p f) ^ 2)
  change (u 1 + u p₂ + v 1 + v p₂) +
      (1 + ∑ a ∈ Finset.Icc 1 (p - 2), (u a + v (a + 1))) +
      (1 + v p₂ + ∑ a ∈ Finset.Icc 1 p₂, (u a + v (a + p₂)) +
        ∑ a ∈ Finset.Icc 1 p₂, (u (a + 1 + p₂) + v a)) = 0
  simp_rw [Finset.sum_add_distrib]
  have hshiftU : (∑ a ∈ Finset.Icc 1 p₂, u (a + 1 + p₂)) =
      u (p - 1) + ∑ a ∈ Finset.Icc (p₂ + 1 + 1) (p - 2), u a := by
    rw [sum_Icc_top (by omega : 1 ≤ p₂) (by omega)]
    have hu_p : u (p₂ + 1 + p₂) = 0 := by
      simp only [u, show p₂ + 1 + p₂ = p by omega, IiamsG15.x_pow]
      simpa [g15Elem_zero] using g15SigmaY_zero_elem hp hf 0 (Or.inl rfl)
    rw [hu_p, zero_add]
    have hbi : (∑ a ∈ Finset.Icc 1 (p₂ - 1), u (a + 1 + p₂)) =
        ∑ b ∈ Finset.Icc (p₂ + 1 + 1) (p - 1), u b := by
      simp_rw [show ∀ a, a + 1 + p₂ = a + (p₂ + 1) by intro a; omega]
      rw [sum_Icc_shift 1 (p₂ - 1) (p₂ + 1)]
      congr 1; ext x; simp only [Finset.mem_Icc]; omega
    rw [hbi, sum_Icc_top (by omega : p₂ + 1 + 1 ≤ p - 1) (by omega),
      show p - 1 - 1 = p - 2 by omega]
  have hu1 : u 1 + u (p - 1) = 1 := by
    have hneg : (IiamsG15.x p f) ^ (p - 1) = (IiamsG15.x p f)⁻¹ := by
      rw [g15Elem_x_pow hp hf, g15Elem_x_one hp hf, g15Elem_inv_zero hp hf, neg_zero]
      exact congrArg (fun t ↦ g15Elem p f t 0 0)
        (by simpa using zmod_eq_neg_of_add_eq (show (p - 1) + 1 = p by omega))
    rw [show u (p - 1) = g15SigmaY p f (IiamsG15.x p f)⁻¹ by simp only [u, hneg]]
    have hnot : IiamsG15.x p f ∉ g15SubgroupH p f := by
      rw [g15Elem_x_one hp hf]
      exact g15Elem_notMem_H_of_ne_zero hp hf
        (by simpa using zmod_natCast_ne_zero (by omega : 1 ≤ 1) (by omega : 1 < p)) 0 0
    rw [g15SigmaY_inv_of_notMem hp hodd hf hnot]
    calc u 1 + (1 + u 1) = 1 + (u 1 + u 1) := by ring
      _ = 1 := by rw [g15QuotRing.add_self_eq_zero, add_zero]
  have hup2 : u p₂ + u (p₂ + 1) = 1 := by
    have hneg : (IiamsG15.x p f) ^ (p₂ + 1) = ((IiamsG15.x p f) ^ p₂)⁻¹ := by
      rw [g15Elem_x_pow hp hf, g15Elem_x_pow hp hf, g15Elem_inv_zero hp hf, neg_zero]
      exact congrArg (fun t ↦ g15Elem p f t 0 0) (zmod_eq_neg_of_add_eq (by omega))
    rw [show u (p₂ + 1) = g15SigmaY p f ((IiamsG15.x p f) ^ p₂)⁻¹ by simp only [u, hneg]]
    have hnot : (IiamsG15.x p f) ^ p₂ ∉ g15SubgroupH p f := by
      rw [g15Elem_x_pow hp hf]
      exact g15Elem_notMem_H_of_ne_zero hp hf (zmod_natCast_ne_zero (by omega) (by omega)) 0 0
    rw [g15SigmaY_inv_of_notMem hp hodd hf hnot]
    calc u p₂ + (1 + u p₂) = 1 + (u p₂ + u p₂) := by ring
      _ = 1 := by rw [g15QuotRing.add_self_eq_zero, add_zero]
  have hU : u 1 + u p₂ + ∑ a ∈ Finset.Icc 1 (p - 2), u a + ∑ a ∈ Finset.Icc 1 p₂, u a +
      ∑ a ∈ Finset.Icc 1 p₂, u (a + 1 + p₂) = 0 := by
    rw [hshiftU, sum_Icc_split (by omega : 1 ≤ p₂ + 1) (by omega : p₂ ≤ p - 2),
      sum_Icc_bot (by omega : p₂ + 1 ≤ p - 2)]
    have ha1 := g15QuotRing.add_self_eq_zero (∑ a ∈ Finset.Icc 1 p₂, u a)
    have ha2 := g15QuotRing.add_self_eq_zero (∑ a ∈ Finset.Icc (p₂ + 1 + 1) (p - 2), u a)
    linear_combination hu1 + hup2 + ha1 + ha2 + g15QuotRing.two_eq_zero
  have hV : v 1 + v p₂ + v p₂ + ∑ a ∈ Finset.Icc 1 (p - 2), v (a + 1) +
      ∑ a ∈ Finset.Icc 1 p₂, v (a + p₂) + ∑ a ∈ Finset.Icc 1 p₂, v a = 0 := by
    rw [sum_Icc_shift 1 (p - 2) 1 v, sum_Icc_shift 1 p₂ p₂ v,
      show 1 + 1 = 2 by rfl, show p - 2 + 1 = p - 1 by omega, show 1 + p₂ = p₂ + 1 by omega,
      show p₂ + p₂ = p - 1 by omega, sum_Icc_bot (by omega : 1 ≤ p₂),
      sum_Icc_split (by omega : 2 ≤ p₂ + 1) (by omega : p₂ ≤ p - 1)]
    have hv1 := g15QuotRing.add_self_eq_zero (v 1)
    have hvp2 := g15QuotRing.add_self_eq_zero (v p₂)
    have hvA := g15QuotRing.add_self_eq_zero (∑ k ∈ Finset.Icc 2 p₂, v k)
    have hvB := g15QuotRing.add_self_eq_zero (∑ k ∈ Finset.Icc (p₂ + 1) (p - 1), v k)
    linear_combination hv1 + hvp2 + hvA + hvB
  have h11 : (1 : g15QuotRing p f) + 1 = 0 := g15QuotRing.add_self_eq_zero 1
  linear_combination h11 + hU + hV

/-- Total coset-sum identity in `g15QuotRing p f` (Theorem 4.1, `main.tex:424-426`):
$Z_x + Z_{xz^2} + Z_{x^{(p-1)/2}z^2} = 1 \pmod{\mathcal{I}}$. -/
theorem g15Z_sum_eq_one {p f : ℕ} (hp : p.Prime) (hodd : Odd p) (hf : (f ^ 2 + 1) % p = 0)
    [Fintype (IiamsG15 p f)] :
    g15Z p f (IiamsG15.x p f) + g15Z p f (IiamsG15.x p f * (IiamsG15.z p f) ^ 2) +
      g15Z p f ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2) = 1 := by
  rw [g15Z_x_eq, g15Z_xz2_eq, g15Z_xp2z2_eq]
  calc (g15Z1 p f + g15Z4 p f) + (g15Z2 p f + g15Z5 p f) + (g15Z3 p f + g15Z6 p f)
    _ = (g15Z1 p f + g15Z2 p f + g15Z3 p f) + (g15Z4 p f + g15Z5 p f + g15Z6 p f) := by ring
    _ = 1 + 0 + 0 + 0 := by
        rw [g15Z1_eq_one hp hodd hf, g15Z2_eq_zero hp hodd hf, g15Z3_eq_zero hp hodd hf,
          g15Z4_add_Z5_add_Z6_eq_zero hp hodd hf]
    _ = 1 := by simp

/-- Elimination of `IiamsG15 p f`: no DRAD difference set exists in `IiamsG15 p f` for any odd
prime `p` and `(f ^ 2 + 1) % p = 0` (`main.tex:421-422`). -/
theorem not_isDradDifferenceSet_iiamsG15 {p f v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG15 p f)] [DecidableEq (IiamsG15 p f)]
    {H : Subgroup (IiamsG15 p f)} {D : Finset (IiamsG15 p f)} :
    ¬ D.IsDradDifferenceSet v k l H := by
  intro hD
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp5 := g15_five_le_p hp hodd hf
  have hnt := g15_quot_idealE_nontrivial hp hodd hf hD
  let φ : g15QuotRing p f →+* (g15PolyRing p f ⧸ g15IdealE p f) :=
    Ideal.Quotient.lift (g15IdealI p f) (Ideal.Quotient.mk (g15IdealE p f)) fun _ ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (g15IdealI_le_idealE p f ha)
  have hφ_mk (r : g15PolyRing p f) : φ (g15Mk p f r) = Ideal.Quotient.mk (g15IdealE p f) r := by
    rw [g15Mk_def]; rfl
  have hZ_zero (a : ZMod p) (ha : a ≠ 0) (w : ZMod 4) :
      φ (g15Z p f (g15Elem p f a 0 w)) = 0 := by
    rw [g15Z_eq_sum_mk_polyE, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne1 : (IiamsG15.y p f) ^ i * g15Elem p f a 0 w ≠ 1 := by
      rw [g15Elem_y_pow hp hf, g15Elem_mul_zero hp hf, zero_add, add_zero]
      intro h1
      exact g15Elem_notMem_H_of_ne_zero hp hf ha (i : ZMod p) w
        (h1 ▸ (g15SubgroupH p f).one_mem)
    rw [hφ_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (g15PolyE_mem_idealE hne1)
  have hx : IiamsG15.x p f = g15Elem p f 1 0 0 := g15Elem_x_one hp hf
  have hxz2 : IiamsG15.x p f * (IiamsG15.z p f) ^ 2 = g15Elem p f 1 0 2 := by
    rw [← pow_one (IiamsG15.x p f), g15Elem_x_pow_mul_z_sq hp hf 1, Nat.cast_one]
  have hxp2z2 : (IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2 =
      g15Elem p f ((p - 1) / 2 : ℕ) 0 2 := g15Elem_x_pow_mul_z_sq hp hf ((p - 1) / 2)
  have h1ne : (1 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (by omega : 1 ≤ 1) (by omega : 1 < p)
  have hsum := congrArg φ (g15Z_sum_eq_one hp hodd hf)
  rw [hxp2z2, hxz2, hx, map_add, map_add, map_one, hZ_zero 1 h1ne 0, hZ_zero 1 h1ne 2,
    hZ_zero (((p - 1) / 2 : ℕ) : ZMod p) (zmod_natCast_ne_zero (by omega) (by omega)) 2,
    add_zero, add_zero] at hsum
  exact zero_ne_one hsum

/-- `IiamsG15 p f` is not a DRAD difference set group for any odd prime `p` and
`(f ^ 2 + 1) % p = 0` (`main.tex:421-422`). -/
theorem not_isDradGroup_iiamsG15 {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG15 p f)] [DecidableEq (IiamsG15 p f)]
    (v k l : ℕ) : ¬ Group.IsDradGroup v k l (IiamsG15 p f) := by
  rintro ⟨H, D, hD⟩
  exact not_isDradDifferenceSet_iiamsG15 hp hodd hf hD

end PropositionAndCorollaries

end Papers.arxiv_2103_09892
