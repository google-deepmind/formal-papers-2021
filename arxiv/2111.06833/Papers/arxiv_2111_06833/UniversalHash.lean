module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyao Luo, Yilei Wang, Ke Yi, "Frequency
   Estimation in the Shuffle Model with (Almost) a Single Message", arXiv:2111.06833v1,
   https://arxiv.org/abs/2111.06833v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Hash Family for Large-Domain Frequency Estimation

This module formalizes the Carter–Wegman linear-modular universal hash family
`h_{u,v}(x) = ((u x + v) mod q) mod b` used in Section 2.3 of Qiyao Luo, Yilei Wang, and Ke Yi,
*Frequency Estimation in the Shuffle Model with (Almost) a Single Message* (`arXiv:2111.06833v1`,
`main.tex:345-347`, `443-445`).

## Main definitions

* `Papers.arxiv_2111_06833.HashKey`: key space `(u, v) ∈ [q - 1] × [q]`.
* `Papers.arxiv_2111_06833.hashEval`: evaluation `h_{u,v}(x) = ((u x + v) mod q) mod b`.
* `Papers.arxiv_2111_06833.pCol`: exact pairwise collision probability
  `⌊q / b⌋ ((q mod b) + q - b) / (q (q - 1))`.
* `Papers.arxiv_2111_06833.preimageSet`: solution set `X(u, v, w) = {x ∈ [B] | h_{u,v}(x) = w}`.
* `Papers.arxiv_2111_06833.preimageFormula`: explicit inversion formula
  `{u⁻¹ (w + i b - v) mod q | 0 ≤ i ≤ ⌊(q - 1 - w) / b⌋} ∩ [B]`.

## Main results

* `Papers.arxiv_2111_06833.exists_prime_in_range`: Bertrand's postulate `q ∈ [B, 2B)`.
* `Papers.arxiv_2111_06833.hashEval_collision_prob`: exact collision probability equals `pCol`.
* `Papers.arxiv_2111_06833.pCol_lt_inv_b`, `Papers.arxiv_2111_06833.pCol_lt_half`: strict
  bounds `pCol < 1 / b ≤ 1 / 2` for prime `q` and `b ≥ 2`.
* `Papers.arxiv_2111_06833.preimageSet_eq_formula`: correctness of the inversion formula.
* `Papers.arxiv_2111_06833.expected_card_preimageSet_uniform`,
  `Papers.arxiv_2111_06833.expected_card_preimageSet_real`: exact expected preimage sizes.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2111_06833

/-- Key space `[q - 1] × [q]` for the universal hash family `h_{u,v}`, where `k.1.val + 1`
encodes `u ∈ {1, …, q - 1}` and `k.2.val` encodes `v ∈ {0, …, q - 1}`. -/
abbrev HashKey (q : ℕ) : Type := Fin (q - 1) × Fin q

/-- Nonemptiness of `HashKey q` for any prime `q`. -/
theorem nonempty_hashKey {q : ℕ} (hq : q.Prime) : Nonempty (HashKey q) :=
  ⟨(⟨0, Nat.sub_pos_of_lt hq.one_lt⟩, ⟨0, hq.pos⟩)⟩

/-- Classical universal hash function `h_{u,v}(x) = ((u x + v) mod q) mod b` (`main.tex:345`). -/
def hashEval {B : ℕ} (q b : ℕ) [NeZero b] (k : HashKey q) (x : Fin B) : Fin b :=
  ⟨(((k.1.val + 1) * x.val + k.2.val) % q) % b, Nat.mod_lt _ (NeZero.pos b)⟩

/-- Value formula for `hashEval`. -/
theorem hashEval_val {B : ℕ} (q b : ℕ) [NeZero b] (k : HashKey q) (x : Fin B) :
    (hashEval q b k x).val = (((k.1.val + 1) * x.val + k.2.val) % q) % b := by
  rfl

/-- Exact pairwise collision probability `p_col = ⌊q / b⌋ ((q mod b) + q - b) / (q (q - 1))`
of the universal hash family (`main.tex:346`). -/
noncomputable def pCol (q b : ℕ) : ℝ :=
  ((q / b : ℕ) : ℝ) * (((q % b : ℕ) : ℝ) + (q : ℝ) - (b : ℝ)) /
    ((q : ℝ) * ((q : ℝ) - 1))

/-- Set of domain elements hashing to `w` under key `k`: `X(u, v, w) = {x ∈ [B] | h_{u,v}(x) = w}`
(`main.tex:444`). -/
def preimageSet (B q b : ℕ) [NeZero b] (k : HashKey q) (w : Fin b) :
    Finset (Fin B) :=
  Finset.univ.filter fun x : Fin B ↦ hashEval q b k x = w

/-- Explicit inversion formula for `X(u, v, w)` (`main.tex:444`):
`{u⁻¹ (w + i b - v) mod q | i ∈ {0, …, ⌊(q - 1 - w) / b⌋}} ∩ [B]`. -/
noncomputable def preimageFormula (B q b : ℕ) [Fact q.Prime] (k : HashKey q) (w : Fin b) :
    Finset (Fin B) := by
  classical
  let uZ : ZMod q := ((k.1.val + 1 : ℕ) : ZMod q)
  let vZ : ZMod q := (k.2.val : ZMod q)
  exact Finset.univ.filter fun x : Fin B ↦
    ∃ i ∈ Finset.range ((q - 1 - w.val) / b + 1),
      (uZ⁻¹ * (((w.val + i * b : ℕ) : ZMod q) - vZ)).val = x.val

/-- Existence of a prime `q ∈ [B, 2B)` for every `B ≥ 2` via Bertrand's postulate
(`main.tex:345`). -/
theorem exists_prime_in_range {B : ℕ} (hB : 2 ≤ B) :
    ∃ q : ℕ, q.Prime ∧ B ≤ q ∧ q < 2 * B := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (B - 1) (by omega)
  exact ⟨q, hq, by omega, by omega⟩

/-- Cardinality of the hash key space `[q - 1] × [q]`. -/
theorem card_hashKey (q : ℕ) : Fintype.card (HashKey q) = (q - 1) * q := by
  simp [HashKey]

/-- Membership characterization for `preimageSet`. -/
theorem mem_preimageSet_iff {B q b : ℕ} [NeZero b]
    (k : HashKey q) (w : Fin b) (x : Fin B) :
    x ∈ preimageSet B q b k w ↔ hashEval q b k x = w := by
  simp [preimageSet]

/-! ### Exact collision probability of `hashEval` -/

/-- Auxiliary affine map `(u, v) ↦ (u x + v mod q, u y + v mod q)` into distinct pairs in `Fin q`.
-/
private def affinePair {B q : ℕ} (hq : q.Prime) (hBq : B ≤ q) {x y : Fin B} (hxy : x ≠ y)
    (k : HashKey q) : {p : Fin q × Fin q // p.1 ≠ p.2} := by
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨(⟨((k.1.val + 1) * x.val + k.2.val) % q, Nat.mod_lt _ hq.pos⟩,
    ⟨((k.1.val + 1) * y.val + k.2.val) % q, Nat.mod_lt _ hq.pos⟩), ?_⟩
  intro heq
  have hval : ((k.1.val + 1) * x.val + k.2.val) % q = ((k.1.val + 1) * y.val + k.2.val) % q :=
    congrArg Fin.val heq
  have hmod : (((k.1.val + 1) * x.val + k.2.val : ℕ) : ZMod q) =
      (((k.1.val + 1) * y.val + k.2.val : ℕ) : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact hval
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hmod
  have hmul : (((k.1.val : ZMod q) + 1) * ((x.val : ZMod q) - (y.val : ZMod q))) = 0 := by
    linear_combination hmod
  have hu0 : ((k.1.val : ZMod q) + 1) ≠ 0 := by
    intro h0
    have h0' : ((k.1.val + 1 : ℕ) : ZMod q) = 0 := by simpa using h0
    have hdvd : q ∣ k.1.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0'
    have hlt : k.1.val + 1 < q := by omega
    exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (not_le_of_gt hlt)
  have hxyZ : (x.val : ZMod q) - (y.val : ZMod q) ≠ 0 := by
    intro h0
    have heqZ : (x.val : ZMod q) = (y.val : ZMod q) := sub_eq_zero.mp h0
    have hmodxy : x.val % q = y.val % q := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heqZ
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt hBq),
      Nat.mod_eq_of_lt (lt_of_lt_of_le y.isLt hBq)] at hmodxy
    exact hxy (Fin.ext hmodxy)
  exact (mul_ne_zero hu0 hxyZ) hmul

/-- The affine evaluation map `(u, v) ↦ (u x + v mod q, u y + v mod q)` is a bijection onto
distinct pairs in `Fin q × Fin q`. -/
private theorem affinePair_bijective {B q : ℕ} (hq : q.Prime) (hBq : B ≤ q)
    {x y : Fin B} (hxy : x ≠ y) :
    Function.Bijective (affinePair hq hBq hxy) := by
  have : Fact q.Prime := ⟨hq⟩
  have hxyZ : (x.val : ZMod q) - (y.val : ZMod q) ≠ 0 := by
    intro h0
    have heqZ : (x.val : ZMod q) = (y.val : ZMod q) := sub_eq_zero.mp h0
    have hmodxy : x.val % q = y.val % q := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heqZ
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt hBq),
      Nat.mod_eq_of_lt (lt_of_lt_of_le y.isLt hBq)] at hmodxy
    exact hxy (Fin.ext hmodxy)
  constructor
  · intro k₁ k₂ heq
    have h1 : (((k₁.1.val + 1) * x.val + k₁.2.val : ℕ) : ZMod q) =
        (((k₂.1.val + 1) * x.val + k₂.2.val : ℕ) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact congrArg (fun p ↦ p.1.1.val) heq
    have h2 : (((k₁.1.val + 1) * y.val + k₁.2.val : ℕ) : ZMod q) =
        (((k₂.1.val + 1) * y.val + k₂.2.val : ℕ) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact congrArg (fun p ↦ p.1.2.val) heq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h1 h2
    have hu_eq : (k₁.1.val : ZMod q) = (k₂.1.val : ZMod q) := by
      have hmul : ((k₁.1.val : ZMod q) - (k₂.1.val : ZMod q)) *
          ((x.val : ZMod q) - (y.val : ZMod q)) = 0 := by
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hxyZ)
    have hv_eq : (k₁.2.val : ZMod q) = (k₂.2.val : ZMod q) := by
      linear_combination h1 - (x.val : ZMod q) * hu_eq
    have hu_mod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hu_eq
    have hv_mod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hv_eq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hu_mod
    rw [Nat.mod_eq_of_lt k₁.2.isLt, Nat.mod_eq_of_lt k₂.2.isLt] at hv_mod
    exact Prod.ext (Fin.ext hu_mod) (Fin.ext hv_mod)
  · rintro ⟨⟨a, a'⟩, ha⟩
    set uZ : ZMod q := ((a.val : ZMod q) - (a'.val : ZMod q)) *
      ((x.val : ZMod q) - (y.val : ZMod q))⁻¹
    set vZ : ZMod q := (a.val : ZMod q) - uZ * (x.val : ZMod q)
    have haZ : (a.val : ZMod q) - (a'.val : ZMod q) ≠ 0 := by
      intro h0
      have heqZ : (a.val : ZMod q) = (a'.val : ZMod q) := sub_eq_zero.mp h0
      have hmodaa := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heqZ
      rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a'.isLt] at hmodaa
      exact ha (Fin.ext hmodaa)
    have huZ0 : uZ ≠ 0 := mul_ne_zero haZ (inv_ne_zero hxyZ)
    have hu_pos : 0 < uZ.val := Nat.pos_of_ne_zero fun h0 ↦ huZ0 (by
      have := ZMod.natCast_zmod_val uZ
      rw [h0, Nat.cast_zero] at this
      exact this.symm)
    have hu_lt : uZ.val < q := ZMod.val_lt uZ
    have hv_lt : vZ.val < q := ZMod.val_lt vZ
    refine ⟨(⟨uZ.val - 1, by omega⟩, ⟨vZ.val, hv_lt⟩), Subtype.ext ?_⟩
    have hu_cast : (((uZ.val - 1 + 1 : ℕ) : ZMod q)) = uZ := by
      rw [Nat.sub_add_cancel hu_pos, ZMod.natCast_zmod_val]
    have hv_cast : (vZ.val : ZMod q) = vZ := ZMod.natCast_zmod_val vZ
    have hx_eq : (((uZ.val - 1 + 1) * x.val + vZ.val : ℕ) : ZMod q) = (a.val : ZMod q) := by
      push_cast
      rw [show ((uZ.val - 1 : ℕ) : ZMod q) + 1 = uZ by exact_mod_cast hu_cast, hv_cast]
      dsimp only [vZ]
      ring
    have hy_eq : (((uZ.val - 1 + 1) * y.val + vZ.val : ℕ) : ZMod q) = (a'.val : ZMod q) := by
      push_cast
      rw [show ((uZ.val - 1 : ℕ) : ZMod q) + 1 = uZ by exact_mod_cast hu_cast, hv_cast]
      dsimp only [vZ, uZ]
      field_simp [hxyZ]
      ring
    have hx_mod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hx_eq
    have hy_mod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hy_eq
    rw [Nat.mod_eq_of_lt a.isLt] at hx_mod
    rw [Nat.mod_eq_of_lt a'.isLt] at hy_mod
    exact Prod.ext (Fin.ext hx_mod) (Fin.ext hy_mod)

/-- Cardinality of the residue class `{a ∈ Fin q | a % b = r}`. -/
private theorem card_fin_mod_eq (q b : ℕ) (hb : 0 < b) (r : Fin b) :
    (Finset.univ.filter fun a : Fin q ↦ a.val % b = r.val).card =
      if r.val < q % b then q / b + 1 else q / b := by
  set m := if r.val < q % b then q / b + 1 else q / b
  have hdiv : q = b * (q / b) + q % b := (Nat.div_add_mod q b).symm
  have hmod_lt : q % b < b := Nat.mod_lt q hb
  rw [← Fintype.card_fin m, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (a : Fin q) ha ↦ (⟨a.val / b, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have ha_eq : a.val = b * (a.val / b) + r.val := by
        rw [← ha]
        exact (Nat.div_add_mod a.val b).symm
      dsimp only [m]
      split_ifs with hr
      · nlinarith [a.isLt, r.isLt, hmod_lt]
      · nlinarith [a.isLt, r.isLt, hmod_lt]⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    have hqeq : a₁.val / b = a₂.val / b := by simpa using congrArg Fin.val heq
    have h1 := Nat.div_add_mod a₁.val b
    have h2 := Nat.div_add_mod a₂.val b
    exact Fin.ext (by rw [← h1, ← h2, ha₁, ha₂, hqeq])
  · intro t _
    have hlt : b * t.val + r.val < q := by
      have ht_lt : t.val < m := t.isLt
      dsimp only [m] at ht_lt
      split_ifs at ht_lt with hr
      · nlinarith [r.isLt, hmod_lt]
      · have ht1 : t.val + 1 ≤ q / b := ht_lt
        have hmul : b * (t.val + 1) ≤ b * (q / b) := Nat.mul_le_mul_left b ht1
        have hmul' : b * t.val + b ≤ b * (q / b) := by linarith
        have hr_lt : r.val < b := r.isLt
        omega
    refine ⟨⟨b * t.val + r.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    · ext
      simp only
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, add_zero]

/-- Exact count of ordered distinct colliding pairs `(a, a') ∈ Fin q × Fin q` with
`a % b = a' % b`. -/
private theorem card_mod_collision_pairs (q b : ℕ) (hb : 0 < b) :
    ((Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 ≠ p.2 ∧ p.1.val % b = p.2.val % b).card : ℝ) =
      ((q / b : ℕ) : ℝ) * (((q % b : ℕ) : ℝ) + (q : ℝ) - (b : ℝ)) := by
  have hpart : (Finset.univ.filter fun p : Fin q × Fin q ↦
      p.1 ≠ p.2 ∧ p.1.val % b = p.2.val % b).card =
      ∑ r : Fin b,
        (Finset.univ.filter fun a : Fin q ↦ a.val % b = r.val).card *
        ((Finset.univ.filter fun a : Fin q ↦ a.val % b = r.val).card - 1) := by
    have hbi : (Finset.univ.filter fun p : Fin q × Fin q ↦
        p.1 ≠ p.2 ∧ p.1.val % b = p.2.val % b) =
        Finset.univ.biUnion fun r : Fin b ↦
          ((Finset.univ.filter fun a : Fin q ↦ a.val % b = r.val).offDiag) := by
      ext ⟨a, a'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_offDiag]
      constructor
      · rintro ⟨hne, hmod⟩
        exact ⟨⟨a.val % b, Nat.mod_lt _ hb⟩, rfl, hmod.symm, hne⟩
      · rintro ⟨r, h1, h2, hne⟩
        exact ⟨hne, h1.trans h2.symm⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.offDiag_card]
      set c := (Finset.univ.filter fun a : Fin q ↦ a.val % b = r.val).card
      cases c with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel, ← Nat.mul_sub_one, Nat.add_sub_cancel]
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact hne (Fin.ext (hp₁.1.symm.trans hp₂.1))
  rw [hpart]
  simp_rw [card_fin_mod_eq q b hb]
  have hcast : ∀ r : Fin b,
      (((if r.val < q % b then q / b + 1 else q / b) *
        ((if r.val < q % b then q / b + 1 else q / b) - 1) : ℕ) : ℝ) =
      if r.val < q % b then (((q / b : ℕ) : ℝ) + 1) * ((q / b : ℕ) : ℝ)
      else ((q / b : ℕ) : ℝ) * (((q / b : ℕ) : ℝ) - 1) := by
    intro r
    split_ifs
    · push_cast
      simp
    · rcases Nat.eq_zero_or_pos (q / b) with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  rw [Nat.cast_sum]
  simp_rw [hcast]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hlt_card : (Finset.univ.filter fun r : Fin b ↦ r.val < q % b).card = q % b := by
    have hmod_lt : q % b < b := Nat.mod_lt q hb
    conv_rhs => rw [← Fintype.card_fin (q % b), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (r : Fin b) hr ↦ (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin (q % b)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun t _ ↦ ⟨⟨t.val, lt_trans t.isLt hmod_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
  have hge_card : (Finset.univ.filter fun r : Fin b ↦ ¬r.val < q % b).card = b - q % b := by
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin b ↦ r.val < q % b)
        (Finset.univ.filter fun r : Fin b ↦ ¬r.val < q % b) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : (Finset.univ.filter fun r : Fin b ↦ r.val < q % b) ∪
        (Finset.univ.filter fun r : Fin b ↦ ¬r.val < q % b) = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (r.val < q % b)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hlt_card, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [hlt_card, hge_card]
  have hmod_le : q % b ≤ b := le_of_lt (Nat.mod_lt q hb)
  have hdiv_real : (q : ℝ) = (b : ℝ) * ((q / b : ℕ) : ℝ) + ((q % b : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod q b).symm
  rw [Nat.cast_sub hmod_le]
  linear_combination -((q / b : ℕ) : ℝ) * hdiv_real

/-- Exact collision probability of `hashEval` for any two distinct elements `x ≠ y` in `Fin B`
(`main.tex:346`). -/
theorem hashEval_collision_prob {B q b : ℕ} (hq : q.Prime) (hBq : B ≤ q) (hb : 0 < b)
    [NeZero b] [Nonempty (HashKey q)] {x y : Fin B} (hxy : x ≠ y) :
    ((Cslib.Probability.PMF.uniformOfFintype (HashKey q)).toOuterMeasure
      {k | hashEval q b k x = hashEval q b k y}).toReal = pCol q b := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_eq :
      (Finset.univ.filter fun k : HashKey q ↦ hashEval q b k x = hashEval q b k y).card =
      (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 ≠ p.2 ∧ p.1.val % b = p.2.val % b).card := by
    refine Finset.card_bij (fun k _ ↦ (affinePair hq hBq hxy k).1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨(affinePair hq hBq hxy k).2, ?_⟩
      simpa [affinePair, hashEval, Fin.ext_iff] using hk
    · intro k₁ _ k₂ _ heq
      exact (affinePair_bijective hq hBq hxy).1 (Subtype.ext heq)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨k, hk⟩ := (affinePair_bijective hq hBq hxy).2 ⟨p, hp.1⟩
      refine ⟨k, ?_, congrArg Subtype.val hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (affinePair hq hBq hxy k).1.1.val = p.1.val := congrArg (fun z ↦ z.1.1.val) hk
      have h2 : (affinePair hq hBq hxy k).1.2.val = p.2.val := congrArg (fun z ↦ z.1.2.val) hk
      dsimp only [affinePair] at h1 h2
      ext
      simp only [hashEval, h1, h2]
      exact hp.2
  simp only [Set.mem_ofPred_eq]
  rw [hcard_eq, card_mod_collision_pairs q b hb, card_hashKey]
  have hq1 : 1 ≤ q := hq.one_lt.le
  rw [pCol, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
  ring

/-! ### Bounds on `pCol` -/

/-- The collision probability `pCol q b` is nonnegative for any prime `q`. -/
theorem pCol_nonneg {q b : ℕ} (hq : q.Prime) : 0 ≤ pCol q b := by
  rw [pCol]
  have hden : 0 < (q : ℝ) * ((q : ℝ) - 1) := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    nlinarith
  rcases lt_or_ge q b with hlt | hle
  · rw [Nat.div_eq_of_lt hlt]
    simp
  · have hnum : 0 ≤ ((q % b : ℕ) : ℝ) + (q : ℝ) - (b : ℝ) := by
      have hbq : (b : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hle
      have hr0 : (0 : ℝ) ≤ ((q % b : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hnum) hden.le

/-- Strict universality bound `pCol q b < 1 / b` for any prime `q` and `b ≥ 2` (`main.tex:346`). -/
theorem pCol_lt_inv_b {q b : ℕ} (hq : q.Prime) (hb : 2 ≤ b) : pCol q b < 1 / (b : ℝ) := by
  have hb0 : (0 : ℝ) < b := by positivity
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hden : 0 < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
  rw [pCol, div_lt_div_iff₀ hden hb0, one_mul]
  rcases lt_or_ge q b with hlt | hle
  · rw [Nat.div_eq_of_lt hlt]
    simpa using hden
  · have hdiv_real : (b : ℝ) * ((q / b : ℕ) : ℝ) = (q : ℝ) - ((q % b : ℕ) : ℝ) := by
      have hnat : b * (q / b) + q % b = q := Nat.div_add_mod q b
      have hcast : (b : ℝ) * ((q / b : ℕ) : ℝ) + ((q % b : ℕ) : ℝ) = (q : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hmul : ((q / b : ℕ) : ℝ) * (((q % b : ℕ) : ℝ) + (q : ℝ) - (b : ℝ)) * (b : ℝ) =
        ((q : ℝ) - ((q % b : ℕ) : ℝ)) * (((q % b : ℕ) : ℝ) + (q : ℝ) - (b : ℝ)) := by
      linear_combination (((q % b : ℕ) : ℝ) + (q : ℝ) - (b : ℝ)) * hdiv_real
    rw [hmul]
    set r : ℝ := ((q % b : ℕ) : ℝ)
    have hmod_lt : q % b < b := Nat.mod_lt q (by omega)
    have hr_le : r ≤ (b : ℝ) - 1 := by
      have h1 : q % b + 1 ≤ b := hmod_lt
      have h2 : ((q % b + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hbq : (b : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hle
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb
    have hrb : r * ((b : ℝ) - r) < (q : ℝ) * ((b : ℝ) - 1) := by
      rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
      · rw [← hr_zero, zero_mul]
        nlinarith
      · have h1 : (b : ℝ) - r ≤ (b : ℝ) - 1 := by
          have hpos_nat : 1 ≤ q % b := by
            by_contra h
            have h0 : q % b = 0 := by omega
            have hr0' : r = 0 := by simp [r, h0]
            linarith
          have hr1 : (1 : ℝ) ≤ r := by simpa [r] using (Nat.cast_le (α := ℝ)).mpr hpos_nat
          linarith
        nlinarith
    nlinarith

/-- For prime `q` and `b ≥ 2`, `pCol q b < 1 / 2` (`main.tex:420`). -/
theorem pCol_lt_half {q b : ℕ} (hq : q.Prime) (hb : 2 ≤ b) : pCol q b < 1 / 2 := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb
  exact lt_of_lt_of_le (pCol_lt_inv_b hq hb) (one_div_le_one_div_of_le (by norm_num) hb2)

/-! ### Preimage formula and expected preimage sizes (Lemma 2.7) -/

/-- Correctness of the explicit inversion formula `X(u, v, w)` (`main.tex:444`):
for prime `q` with `B ≤ q` and `b ≤ q`, `preimageSet B q b k w = preimageFormula B q b k w`. -/
theorem preimageSet_eq_formula {B q b : ℕ} [Fact q.Prime] (hBq : B ≤ q) (hbq : b ≤ q)
    [NeZero b] (k : HashKey q) (w : Fin b) :
    preimageSet B q b k w = preimageFormula B q b k w := by
  classical
  have hq : q.Prime := Fact.out
  have hb : 0 < b := NeZero.pos b
  have hu0 : ((k.1.val + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ k.1.val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hlt : k.1.val + 1 < q := by omega
    exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (not_le_of_gt hlt)
  ext x
  simp only [preimageSet, preimageFormula, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    set y : ℕ := ((k.1.val + 1) * x.val + k.2.val) % q
    have hy_lt : y < q := Nat.mod_lt _ hq.pos
    have hy_mod : y % b = w.val := congrArg Fin.val hx
    have hdiv : y / b * b + w.val = y := by
      rw [Nat.mul_comm, ← hy_mod]
      exact Nat.div_add_mod y b
    refine ⟨y / b, Finset.mem_range.mpr ?_, ?_⟩
    · have hmul : y / b * b ≤ q - 1 - w.val := by omega
      have hle : y / b ≤ (q - 1 - w.val) / b := (Nat.le_div_iff_mul_le hb).mpr hmul
      omega
    · have hy_eq : w.val + y / b * b = y := by omega
      rw [hy_eq]
      have hyZ : (y : ZMod q) = ((k.1.val + 1 : ℕ) : ZMod q) * (x.val : ZMod q) +
          (k.2.val : ZMod q) := by
        have hcast : (y : ZMod q) = (((k.1.val + 1) * x.val + k.2.val : ℕ) : ZMod q) := by
          rw [ZMod.natCast_eq_natCast_iff']
          exact Nat.mod_mod _ _
        simpa [Nat.cast_add, Nat.cast_mul] using hcast
      have hsolve : ((k.1.val + 1 : ℕ) : ZMod q)⁻¹ * ((y : ZMod q) - (k.2.val : ZMod q)) =
          (x.val : ZMod q) := by
        rw [hyZ, add_sub_cancel_right, inv_mul_cancel_left₀ hu0]
      rw [hsolve, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt hBq)]
  · rintro ⟨i, hi, hxeq⟩
    have hw_lt : w.val < q := lt_of_lt_of_le w.isLt hbq
    have hib : w.val + i * b < q := by
      have hi_le : i ≤ (q - 1 - w.val) / b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmul : i * b ≤ q - 1 - w.val := (Nat.le_div_iff_mul_le hb).mp hi_le
      omega
    have hxZ : (x.val : ZMod q) =
        ((k.1.val + 1 : ℕ) : ZMod q)⁻¹ *
          (((w.val + i * b : ℕ) : ZMod q) - (k.2.val : ZMod q)) := by
      rw [← hxeq, ZMod.natCast_zmod_val]
    have hlin : (((k.1.val + 1) * x.val + k.2.val : ℕ) : ZMod q) =
        ((w.val + i * b : ℕ) : ZMod q) := by
      rw [Nat.cast_add, Nat.cast_mul, hxZ, mul_inv_cancel_left₀ hu0, sub_add_cancel]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hlin
    rw [Nat.mod_eq_of_lt hib] at hmod
    ext
    simp only [hashEval, hmod]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.isLt]

/-- Upper bound on the cardinality of `preimageSet`: at most `⌊(q - 1 - w) / b⌋ + 1`
(repaired bound for `main.tex:445`). -/
theorem card_preimageSet_le {B q b : ℕ} (hq : q.Prime) (hBq : B ≤ q) (hbq : b ≤ q)
    [NeZero b] (k : HashKey q) (w : Fin b) :
    (preimageSet B q b k w).card ≤ (q - 1 - w.val) / b + 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  rw [preimageSet_eq_formula hBq hbq]
  let uZ : ZMod q := ((k.1.val + 1 : ℕ) : ZMod q)
  let vZ : ZMod q := (k.2.val : ZMod q)
  let f : ℕ → ℕ := fun i ↦ (uZ⁻¹ * (((w.val + i * b : ℕ) : ZMod q) - vZ)).val
  have hsub : (preimageFormula B q b k w).image Fin.val ⊆
      (Finset.range ((q - 1 - w.val) / b + 1)).image f := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    simp only [preimageFormula, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hi, hval⟩
    exact Finset.mem_image.mpr ⟨i, hi, hval⟩
  calc (preimageFormula B q b k w).card
      = ((preimageFormula B q b k w).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ((Finset.range ((q - 1 - w.val) / b + 1)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.range ((q - 1 - w.val) / b + 1)).card := Finset.card_image_le
    _ = (q - 1 - w.val) / b + 1 := Finset.card_range _

/-- Universal ceiling bound `(q - 1 - w) / b + 1 ≤ (q + b - 1) / b` (equals `⌈q / b⌉`). -/
theorem preimageLoopLen_le_ceil {q b : ℕ} (hq : 1 ≤ q) (hb : 0 < b) (w : Fin b) :
    (q - 1 - w.val) / b + 1 ≤ (q + b - 1) / b := by
  have h1 : (q - 1 - w.val) / b ≤ (q - 1) / b := Nat.div_le_div_right (by omega)
  have h2 : (q - 1) / b + 1 = (q - 1 + b) / b := (Nat.add_div_right (q - 1) hb).symm
  have h3 : q - 1 + b = q + b - 1 := by omega
  calc (q - 1 - w.val) / b + 1 ≤ (q - 1) / b + 1 := Nat.add_le_add_right h1 1
    _ = (q - 1 + b) / b := h2
    _ = (q + b - 1) / b := by rw [h3]

/-- Ceiling bound on the cardinality of `preimageSet`: `|X(u, v, w)| ≤ ⌈q / b⌉`. -/
theorem card_preimageSet_le_ceil {B q b : ℕ} (hq : q.Prime) (hBq : B ≤ q) (hbq : b ≤ q)
    [NeZero b] (k : HashKey q) (w : Fin b) :
    (preimageSet B q b k w).card ≤ (q + b - 1) / b :=
  (card_preimageSet_le hq hBq hbq k w).trans (preimageLoopLen_le_ceil hq.one_lt.le (NeZero.pos b) w)

/-- Expected preimage size under a uniform blanket noise tuple `(k, w)` equals `B / b`. -/
theorem expected_card_preimageSet_uniform {B q b : ℕ} (hq : q.Prime) [NeZero b]
    [Nonempty (HashKey q × Fin b)] :
    ∑ p : HashKey q × Fin b,
        ((Cslib.Probability.PMF.uniformOfFintype (HashKey q × Fin b)) p).toReal *
          ((preimageSet B q b p.1 p.2).card : ℝ) =
      (B : ℝ) / (b : ℝ) := by
  have hcard : ∀ k : HashKey q,
      ∑ w : Fin b, ((preimageSet B q b k w).card : ℝ) = (B : ℝ) := by
    intro k
    have hsum : ∑ w : Fin b, (preimageSet B q b k w).card = B := by
      simp_rw [preimageSet, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    exact_mod_cast hsum
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum,
    Fintype.sum_prod_type, hcard]
  have hq1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hq.one_lt).ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  field_simp [hq1, hq0, hb0]

/-- Expected preimage size under a real message `(k, h_k(x))` equals `1 + (B - 1) * pCol q b`. -/
theorem expected_card_preimageSet_real {B q b : ℕ} (hq : q.Prime) (hBq : B ≤ q) (hb : 0 < b)
    [NeZero b] [Nonempty (HashKey q)] (x : Fin B) :
    ∑ k : HashKey q,
        ((Cslib.Probability.PMF.uniformOfFintype (HashKey q)) k).toReal *
          ((preimageSet B q b k (hashEval q b k x)).card : ℝ) =
      1 + ((B : ℝ) - 1) * pCol q b := by
  classical
  have hcard_eq : ∀ k : HashKey q,
      ((preimageSet B q b k (hashEval q b k x)).card : ℝ) =
        ∑ y : Fin B, if hashEval q b k y = hashEval q b k x then (1 : ℝ) else 0 := by
    intro k
    simp [preimageSet]
  simp_rw [hcard_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ y : Fin B,
      ∑ k : HashKey q, ((Cslib.Probability.PMF.uniformOfFintype (HashKey q)) k).toReal *
          (if hashEval q b k y = hashEval q b k x then (1 : ℝ) else 0) =
        if y = x then 1 else pCol q b := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true, mul_one]
      simpa using Cslib.Probability.PMF.sum_toReal
        (Cslib.Probability.PMF.uniformOfFintype (HashKey q))
    · simp only [hyx, ite_false]
      have hcol := hashEval_collision_prob hq hBq hb hyx
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at hcol
      simpa [Set.mem_ofPred_eq] using hcol
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left rfl]
  have herase : ∑ y ∈ Finset.univ.erase x, (if y = x then (1 : ℝ) else pCol q b) =
      ((B : ℝ) - 1) * pCol q b := by
    have hcongr : ∑ y ∈ Finset.univ.erase x, (if y = x then (1 : ℝ) else pCol q b) =
        ∑ _y ∈ Finset.univ.erase x, pCol q b :=
      Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.mem_erase.mp hy).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hB1 : 1 ≤ B := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ x)
    rw [Nat.cast_sub hB1, Nat.cast_one]
  rw [herase]

/-- Exact excess identity at `B = q`: `1 + (q - 1) * pCol q b = q / b + r (b - r) / (q b)`,
showing that `1 + (q - 1) * pCol q b > q / b` whenever `b ∤ q`. -/
theorem one_add_pred_mul_pCol {q b : ℕ} (hq : q.Prime) (hb : 0 < b) :
    1 + ((q : ℝ) - 1) * pCol q b =
      (q : ℝ) / (b : ℝ) + ((q % b : ℕ) : ℝ) * ((b : ℝ) - ((q % b : ℕ) : ℝ)) /
        ((q : ℝ) * (b : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdiv : (b : ℝ) * ((q / b : ℕ) : ℝ) + ((q % b : ℕ) : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.div_add_mod q b
  have hcancel : ((q : ℝ) - 1) * pCol q b =
      ((q / b : ℕ) : ℝ) * (((q % b : ℕ) : ℝ) + (q : ℝ) - (b : ℝ)) / (q : ℝ) := by
    rw [pCol]
    field_simp [hq0, hq1]
  rw [hcancel]
  field_simp [hq0, hb0]
  linear_combination (((q % b : ℕ) : ℝ) + (q : ℝ) - (b : ℝ)) * hdiv

end Papers.arxiv_2111_06833
