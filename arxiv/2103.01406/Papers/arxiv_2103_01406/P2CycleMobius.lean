module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Even
public import Papers.arxiv_2103_01406.P2CycleMobiusPre

/-!
# The Secure Domination Number of $P_2 \mathbin{\square} C_n$ and $M_{2n}$

Type-`1` block counts, length-`5` block parity, and exact determination of the secure domination
numbers of the prism graphs $P_2 \mathbin{\square} C_n$ and the Möbius ladder graphs $M_{2n}$,
re-exporting `P2CycleMobiusPre` and formalized in Lean with standard Lean axioms.

## Main declarations

- **Type-`1` block counts and parity of length-`5` blocks**:
  `typeOneBlockCount`, `typeOneBlockCount_def`, `typeOneBlock_four_adjacent_typeTwo`,
  `mobius_typeOneBlock_four_adjacent_typeTwo`, `typeOneBlockCount_four_le_two_mul_typeCount_two`,
  `mobius_typeOneBlockCount_four_le_two_mul_typeCount_two`, `typeOneBlockCount_lengths_and_four_eq`,
  `mobius_typeOneBlockCount_lengths_and_four_eq`, `even_typeOneBlockCount_five`,
  `odd_typeOneBlockCount_five_mobiusLadder`.
- **Main theorems and Winter's floor formula**:
  `secureDominationNumber_pathGraph_two_boxProd_cycleGraph`,
  `secureDominationNumber_pathGraph_two_boxProd_cycleGraph_of_three_le`,
  `winter_floor_formula_eq`, `winter_ceil_formula_ne_at_four`,
  `secureDominationNumber_mobiusLadder`, `secureDominationNumber_mobiusLadderCycle`.

## Source correspondence

- Section 5 ($P_2 \mathbin{\square} C_n$): `\label{lem-P2Cnblocks}`, `\label{cor-P2Cnb4}`,
  `\label{lem-P2Cnblocks2}`, `\label{lem-P2Cneven}`, `\label{thm-P2Cn}`, and Winter's equivalent
  four-term expression (line 389).
- Subsection 5.1 ($M_{2n}$): `\label{cor-M2nodd}`, `\label{thm-M2n}`.

## Formalization notes

- At $n = 3$ (`arXiv:2103.01406v2`, `\label{thm-P2Cn}`, line 381),
  $\gamma_s(P_2 \mathbin{\square} C_3) = 2$ rather than $\lceil (3 \cdot 3 + 1) / 4 \rceil = 3$
  (proved in `P2CycleMobiusPre.secureDominationNumber_pathGraph_two_boxProd_cycleGraph_three` and
  combined in `secureDominationNumber_pathGraph_two_boxProd_cycleGraph_of_three_le`).
- In the concluding remark of Section 5 (`arXiv:2103.01406v2`, line 389), Winter's four-term
  expression requires floor brackets rather than ceiling brackets (`winter_floor_formula_eq`;
  the ceiling form fails at $n = 4$, `winter_ceil_formula_ne_at_four`).
-/

@[expose] public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 4. Type-`1` Block Counts and Parity of Length-`5` Blocks -/

/-- The number $b_l$ of cyclic type-`1` blocks of length `l` (`0 1 ... 1 0` with `l - 2` copies of
type `1`) in `S`. -/
def typeOneBlockCount {k : ℕ} (S : Finset (Fin 2 × Fin k)) (l : ℕ) : ℕ :=
  if hk : 0 < k ∧ 3 ≤ l then
    (Finset.univ.filter fun i : Fin k ↦
      colType S i = 0 ∧
      (∀ j : Fin l, 1 ≤ j.val → j.val + 2 ≤ l →
        colType S ⟨(i.val + j.val) % k, Nat.mod_lt _ hk.1⟩ = 1) ∧
      colType S ⟨(i.val + (l - 1)) % k, Nat.mod_lt _ hk.1⟩ = 0).card
  else 0

lemma typeOneBlockCount_def {k : ℕ} (S : Finset (Fin 2 × Fin k)) (l : ℕ) :
    typeOneBlockCount S l =
      if hk : 0 < k ∧ 3 ≤ l then
        (Finset.univ.filter fun i : Fin k ↦
          colType S i = 0 ∧
          (∀ j : Fin l, 1 ≤ j.val → j.val + 2 ≤ l →
            colType S ⟨(i.val + j.val) % k, Nat.mod_lt _ hk.1⟩ = 1) ∧
          colType S ⟨(i.val + (l - 1)) % k, Nat.mod_lt _ hk.1⟩ = 0).card
      else 0 := rfl

private lemma shift_add_mod_eq {k : ℕ} (hk : 0 < k) (s a t : ℕ) :
    (⟨(s + ((a + t) % k)) % k, Nat.mod_lt _ hk⟩ : Fin k) =
      ⟨(((s + a) % k) + t) % k, Nat.mod_lt _ hk⟩ := by
  ext; dsimp only
  rw [Nat.add_mod s ((a + t) % k) k, Nat.mod_mod, ← Nat.add_mod, ← add_assoc,
    Nat.mod_add_mod (s + a) k t]

private lemma typeOneBlockCount_eq_of_colType_shift {k s : ℕ} (hk : 0 < k)
    {S S' : Finset (Fin 2 × Fin k)}
    (hcol : ∀ j : Fin k, colType S' j = colType S ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩) (l : ℕ) :
    typeOneBlockCount S' l = typeOneBlockCount S l := by
  rw [typeOneBlockCount_def, typeOneBlockCount_def]
  split_ifs with hkl
  · refine Finset.card_bij (fun j _ ↦ ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩)
      (fun j hj ↦ ?_)
      (fun a _ b _ h ↦ by
        have ha := shiftModEquiv_left_inv hk s a
        have hb := shiftModEquiv_left_inv hk s b
        have hval : (s + a.val) % k = (s + b.val) % k := congrArg Fin.val h
        rw [← ha, ← hb, Fin.ext_iff]; simp [hval])
      (fun i hi ↦ ?_)
    · obtain ⟨hj0, hjin, hjl⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol j).symm.trans hj0,
        fun t ht1 ht2 ↦ ?_, ?_⟩
      · rw [← shift_add_mod_eq hk s j.val t.val,
          ← hcol ⟨(j.val + t.val) % k, Nat.mod_lt _ hk⟩]
        exact hjin t ht1 ht2
      · rw [← shift_add_mod_eq hk s j.val (l - 1),
          ← hcol ⟨(j.val + (l - 1)) % k, Nat.mod_lt _ hk⟩]
        exact hjl
    · let j : Fin k := ⟨(i.val + (k - s % k)) % k, Nat.mod_lt _ hk⟩
      have hji := shiftModEquiv_right_inv hk s i
      have hjival : (s + j.val) % k = i.val := congrArg Fin.val hji
      obtain ⟨hi0, hiin, hil⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun t ht1 ht2 ↦ ?_, ?_⟩, hji⟩
      · rw [hcol j, hji]; exact hi0
      · rw [hcol, shift_add_mod_eq hk s j.val t.val]
        have heq : (⟨(((s + j.val) % k) + t.val) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(i.val + t.val) % k, Nat.mod_lt _ hk⟩ := by
          ext; dsimp only; rw [hjival]
        rw [heq]; exact hiin t ht1 ht2
      · rw [hcol, shift_add_mod_eq hk s j.val (l - 1)]
        have heq : (⟨(((s + j.val) % k) + (l - 1)) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(i.val + (l - 1)) % k, Nat.mod_lt _ hk⟩ := by
          ext; dsimp only; rw [hjival]
        rw [heq]; exact hil
  · rfl

private lemma cyclic_block_four_adj_two {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) (i : Fin k)
    (hi0 : colType S i = 0)
    (hi1 : colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (hi2 : colType S ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (hi3 : colType S ⟨(i.val + 3) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    8 ≤ k ∧
      ((colType S ⟨(i.val + (k - 2)) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
          colType S ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = 2) ∨
        (colType S ⟨(i.val + 4) % k, Nat.mod_lt _ (by omega)⟩ = 2 ∧
          colType S ⟨(i.val + 5) % k, Nat.mod_lt _ (by omega)⟩ = 0)) := by
  have hcard_c : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := by
    rw [ceil_three_mul_sub_three_div_four (by omega), hcard]
  have hk_mod4 := mod_four_eq_zero_cyclic hk hG hS hcard_c
  have hk8 : 8 ≤ k := by
    by_contra hlt8
    obtain rfl : k = 4 := by omega
    obtain ⟨S', _, hc', hcol'⟩ := exists_cyclic_shift (by omega) hG i.val hS
    have hsum := sum_colType_eq_card S'
    rw [Fin.sum_univ_four, hc', hcard] at hsum
    have h0' : colType S' 0 = 0 := by
      rw [hcol']; simpa [Nat.mod_eq_of_lt i.isLt] using hi0
    have h1' : colType S' 1 = 1 := by rw [hcol']; exact hi1
    have h2' : colType S' 2 = 1 := by rw [hcol']; exact hi2
    have h3' : colType S' 3 = 0 := by rw [hcol']; exact hi3
    omega
  refine ⟨hk8, ?_⟩
  obtain ⟨S', hS', hc', hcol'⟩ := exists_cyclic_shift (by omega) hG (i.val + (k - 1)) hS
  have hcard' : S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := hc'.trans hcard_c
  have ht1 : colType S' ⟨1, by omega⟩ = 0 := by
    rw [hcol']; convert hi0 using 2; ext; dsimp only
    rw [show i.val + (k - 1) + 1 = i.val + 1 * k by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have ht2 : colType S' ⟨2, by omega⟩ = 1 := by
    rw [hcol']; convert hi1 using 2; ext; dsimp only
    rw [show i.val + (k - 1) + 2 = (i.val + 1) + 1 * k by omega, Nat.add_mul_mod_self_right]
  have ht3 : colType S' ⟨3, by omega⟩ = 1 := by
    rw [hcol']; convert hi2 using 2; ext; dsimp only
    rw [show i.val + (k - 1) + 3 = (i.val + 2) + 1 * k by omega, Nat.add_mul_mod_self_right]
  have ht4 : colType S' ⟨4, by omega⟩ = 0 := by
    rw [hcol']; convert hi3 using 2; ext; dsimp only
    rw [show i.val + (k - 1) + 4 = (i.val + 3) + 1 * k by omega, Nat.add_mul_mod_self_right]
  have ht0_ne0 : colType S' ⟨0, by omega⟩ ≠ 0 := fun hz ↦
    not_adj_colType_zero_zero hk hG hS' hcard' 0
      ⟨by simpa using hz, by simpa [Nat.mod_eq_of_lt (by omega : 1 < k)] using ht1⟩
  have ht5_ne0 : colType S' ⟨5, by omega⟩ ≠ 0 := fun hz ↦
    not_adj_colType_zero_zero hk hG hS' hcard' 4
      ⟨by simpa [Nat.mod_eq_of_lt (by omega : 4 < k)] using ht4,
       by simpa [Nat.mod_eq_of_lt (by omega : 5 < k)] using hz⟩
  have hor2 : colType S' ⟨0, by omega⟩ = 2 ∨ colType S' ⟨5, by omega⟩ = 2 := by
    by_contra hnot
    push Not at hnot
    have ht0_1 : colType S' ⟨0, by omega⟩ = 1 := by
      have := colType_le_two S' ⟨0, by omega⟩; omega
    have ht5_1 : colType S' ⟨5, by omega⟩ = 1 := by
      have := colType_le_two S' ⟨5, by omega⟩; omega
    exact not_pattern_101101_cyclic (c := 0) (by omega) hG hS' ⟨ht0_1, ht1, ht2, ht3, ht4, ht5_1⟩
  rcases hor2 with h02 | h52
  · have hm1_2 : colType S ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = 2 := by
      have := (hcol' ⟨0, by omega⟩).symm.trans h02; simpa using this
    obtain ⟨hm2_0, _, _⟩ :=
      cyclic_020_of_colType_two hk hG hS hcard_c ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
        hm1_2
    refine Or.inl ⟨?_, hm1_2⟩
    convert hm2_0 using 2; ext; dsimp only
    rw [Nat.mod_add_mod, show i.val + (k - 1) + (k - 1) = (i.val + (k - 2)) + 1 * k by omega,
      Nat.add_mul_mod_self_right]
  · have hp4_2 : colType S ⟨(i.val + 4) % k, Nat.mod_lt _ (by omega)⟩ = 2 := by
      have h := (hcol' ⟨5, by omega⟩).symm.trans h52
      convert h using 2; ext; dsimp only
      rw [show i.val + (k - 1) + 5 = (i.val + 4) + 1 * k by omega, Nat.add_mul_mod_self_right]
    obtain ⟨_, hp5_0, _⟩ :=
      cyclic_020_of_colType_two hk hG hS hcard_c ⟨(i.val + 4) % k, Nat.mod_lt _ (by omega)⟩ hp4_2
    refine Or.inr ⟨hp4_2, ?_⟩
    convert hp5_0 using 2; ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]

/-- In $P_2 \mathbin{\square} C_k$ (`4 ≤ k`) with $|S| = 3k / 4$, every type-`1` block of length
`4` is adjacent on at least one side to a type-`2` block (`020`). -/
theorem typeOneBlock_four_adjacent_typeTwo {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) (i : Fin k)
    (hi0 : colType S i = 0)
    (hi1 : colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (hi2 : colType S ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (hi3 : colType S ⟨(i.val + 3) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    (colType S ⟨(i.val + (k - 2)) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = 2) ∨
      (colType S ⟨(i.val + 4) % k, Nat.mod_lt _ (by omega)⟩ = 2 ∧
        colType S ⟨(i.val + 5) % k, Nat.mod_lt _ (by omega)⟩ = 0) :=
  (cyclic_block_four_adj_two hk (Or.inl rfl) hS hcard i hi0 hi1 hi2 hi3).2

/-- In $M_{2k}$ (`4 ≤ k`) with $|S| = 3k / 4$, every type-`1` block of length `4` is adjacent on
at least one side to a type-`2` block (`020`). -/
theorem mobius_typeOneBlock_four_adjacent_typeTwo {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) (i : Fin k)
    (hi0 : colType S i = 0)
    (hi1 : colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (hi2 : colType S ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (hi3 : colType S ⟨(i.val + 3) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    (colType S ⟨(i.val + (k - 2)) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = 2) ∨
      (colType S ⟨(i.val + 4) % k, Nat.mod_lt _ (by omega)⟩ = 2 ∧
        colType S ⟨(i.val + 5) % k, Nat.mod_lt _ (by omega)⟩ = 0) :=
  (cyclic_block_four_adj_two hk (Or.inr rfl) hS hcard i hi0 hi1 hi2 hi3).2

private lemma mem_B4_iff {k : ℕ} (hk : 0 < k) (S : Finset (Fin 2 × Fin k)) (i : Fin k) :
    (colType S i = 0 ∧
      (∀ j : Fin 4, 1 ≤ j.val → j.val + 2 ≤ 4 →
        colType S ⟨(i.val + j.val) % k, Nat.mod_lt _ hk⟩ = 1) ∧
      colType S ⟨(i.val + (4 - 1)) % k, Nat.mod_lt _ hk⟩ = 0) ↔
    (colType S i = 0 ∧ colType S ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ = 1 ∧
      colType S ⟨(i.val + 2) % k, Nat.mod_lt _ hk⟩ = 1 ∧
      colType S ⟨(i.val + 3) % k, Nat.mod_lt _ hk⟩ = 0) := by
  refine ⟨fun ⟨h0, hin, h3⟩ ↦
      ⟨h0, hin 1 (by decide) (by decide), hin 2 (by decide) (by decide), h3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, fun j hj1 hj2 ↦ ?_, h3⟩⟩
  fin_cases j <;> dsimp at hj1 hj2 ⊢ <;> omega

private lemma cyclic_b4_le_two_m2 {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    typeOneBlockCount S 4 ≤ 2 * typeCount S 2 := by
  have hk0 : 0 < k := by omega
  rw [typeOneBlockCount_def, dite_eq_left ⟨hk0, by omega⟩, typeCount_def]
  set B4 := Finset.univ.filter fun i : Fin k ↦
    colType S i = 0 ∧
    (∀ j : Fin 4, 1 ≤ j.val → j.val + 2 ≤ 4 →
      colType S ⟨(i.val + j.val) % k, Nat.mod_lt _ hk0⟩ = 1) ∧
    colType S ⟨(i.val + (4 - 1)) % k, Nat.mod_lt _ hk0⟩ = 0
  set T2 := Finset.univ.filter fun j : Fin k ↦ colType S j = 2
  by_cases hB4 : B4.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hB4
    obtain ⟨h0, h1, h2, h3⟩ := (mem_B4_iff hk0 S i₀).mp (Finset.mem_filter.mp hi₀).2
    have hk8 := (cyclic_block_four_adj_two hk hG hS hcard i₀ h0 h1 h2 h3).1
    let f1 : Fin k → Fin k := fun j ↦ ⟨(j.val + 1) % k, Nat.mod_lt _ hk0⟩
    let f2 : Fin k → Fin k := fun j ↦ ⟨(j.val + (k - 4)) % k, Nat.mod_lt _ hk0⟩
    have hsub : B4 ⊆ T2.image f1 ∪ T2.image f2 := fun i hi ↦ by
      obtain ⟨hi0, hi1, hi2, hi3⟩ := (mem_B4_iff hk0 S i).mp (Finset.mem_filter.mp hi).2
      rcases (cyclic_block_four_adj_two hk hG hS hcard i hi0 hi1 hi2 hi3).2 with
        ⟨_, hm1⟩ | ⟨hp4, _⟩
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨⟨(i.val + (k - 1)) % k, Nat.mod_lt _ hk0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, ?_⟩))
        ext; dsimp [f1]
        rw [Nat.mod_add_mod, show i.val + (k - 1) + 1 = i.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨⟨(i.val + 4) % k, Nat.mod_lt _ hk0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4⟩, ?_⟩))
        ext; dsimp [f2]
        rw [Nat.mod_add_mod, show i.val + 4 + (k - 4) = i.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    calc B4.card ≤ (T2.image f1 ∪ T2.image f2).card := Finset.card_le_card hsub
      _ ≤ (T2.image f1).card + (T2.image f2).card := Finset.card_union_le _ _
      _ ≤ T2.card + T2.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T2.card := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB4]; simp

/-- In $P_2 \mathbin{\square} C_k$ (`4 ≤ k`) with $|S| = 3k / 4$, $b_4 \le 2 m_2$. -/
theorem typeOneBlockCount_four_le_two_mul_typeCount_two {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    typeOneBlockCount S 4 ≤ 2 * typeCount S 2 :=
  cyclic_b4_le_two_m2 hk (Or.inl rfl) hS hcard

/-- In $M_{2k}$ (`4 ≤ k`) with $|S| = 3k / 4$, $b_4 \le 2 m_2$. -/
theorem mobius_typeOneBlockCount_four_le_two_mul_typeCount_two {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    typeOneBlockCount S 4 ≤ 2 * typeCount S 2 :=
  cyclic_b4_le_two_m2 hk (Or.inr rfl) hS hcard

private lemma cyclic_blocks2 {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    typeOneBlockCount S 3 = 0 ∧ (∀ l, 6 ≤ l → typeOneBlockCount S l = 0) ∧
      typeOneBlockCount S 4 = 2 * typeCount S 2 ∧
      k = 8 * typeCount S 2 + 4 * typeOneBlockCount S 5 := by
  have hk0 : 0 < k := by omega
  have hcard_c : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := by
    rw [ceil_three_mul_sub_three_div_four (by omega), hcard]
  have hk_mod4 := mod_four_eq_zero_cyclic hk hG hS hcard_c
  have hm0_eq : typeCount S 0 = k / 4 + typeCount S 2 := by
    have h := typeCount_zero_eq_ceil_div_four_add_typeCount_two (by omega) hcard_c
    rw [ceil_div_four] at h; omega
  have hb3 : typeOneBlockCount S 3 = 0 := by
    rw [typeOneBlockCount_def, dite_eq_left ⟨hk0, le_rfl⟩,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨hi0, hin, hi2⟩
    exact not_pattern_010_cyclic hk hG hS hcard_c i.val
      ⟨by simpa [Nat.mod_eq_of_lt i.isLt] using hi0, hin ⟨1, by omega⟩ le_rfl le_rfl, hi2⟩
  have hb_gt : ∀ l, k + 2 ≤ l → typeOneBlockCount S l = 0 := fun l hl ↦ by
    rw [typeOneBlockCount_def, dite_eq_left ⟨hk0, by omega⟩,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨hi0, hin, _⟩
    have h1 := hin ⟨k, by omega⟩ hk0 hl
    have heq : (⟨(i.val + k) % k, Nat.mod_lt _ hk0⟩ : Fin k) = i :=
      Fin.ext (by dsimp; rw [show i.val + k = i.val + 1 * k by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt])
    rw [heq, hi0] at h1; omega
  let Z := Finset.univ.filter fun i : Fin k ↦ colType S i = 0
  have hZ_card : Z.card = k / 4 + typeCount S 2 := by rw [← typeCount_def]; exact hm0_eq
  have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
  let D : Fin k → Finset ℕ := fun i ↦
    (Finset.Icc 1 k).filter fun d ↦ colType S ⟨(i.val + d) % k, Nat.mod_lt _ hk0⟩ = 0
  have hD_ne : ∀ i ∈ Z, (D i).Nonempty := fun i hi ↦ ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hk0, le_rfl⟩, by
      have heq : (⟨(i.val + k) % k, Nat.mod_lt _ hk0⟩ : Fin k) = i :=
        Fin.ext (by dsimp; rw [show i.val + k = i.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt])
      rw [heq]; exact (Finset.mem_filter.mp hi).2⟩⟩
  let fwd : Fin k → ℕ := fun i ↦ if h : (D i).Nonempty then (D i).min' h else 0
  have hfwd_props : ∀ i ∈ Z, 2 ≤ fwd i ∧ fwd i ≤ k ∧
      colType S ⟨(i.val + fwd i) % k, Nat.mod_lt _ hk0⟩ = 0 ∧
      ∀ j, 1 ≤ j → j < fwd i → colType S ⟨(i.val + j) % k, Nat.mod_lt _ hk0⟩ ≠ 0 := by
    intro i hi
    have hne := hD_ne i hi
    have hmem : fwd i ∈ D i := by simp only [fwd, hne, dite_true]; exact (D i).min'_mem hne
    obtain ⟨⟨hd1, hdk⟩, hd0⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1,
      (Finset.mem_filter.mp hmem).2
    have hmin : ∀ j, 1 ≤ j → j < fwd i →
        colType S ⟨(i.val + j) % k, Nat.mod_lt _ hk0⟩ ≠ 0 := fun j hj1 hjl hj0 ↦ by
      have hle : (D i).min' hne ≤ j :=
        (D i).min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hj0⟩)
      have hfeq : fwd i = (D i).min' hne := dite_eq_left hne
      omega
    have hd_ne1 : fwd i ≠ 1 := fun h1 ↦ by
      rw [h1] at hd0
      exact not_adj_colType_zero_zero hk hG hS hcard_c i.val
        ⟨by simpa [Nat.mod_eq_of_lt i.isLt] using (Finset.mem_filter.mp hi).2, hd0⟩
    exact ⟨by omega, hdk, hd0, hmin⟩
  have hcard_d2 : (Z.filter fun i ↦ fwd i = 2).card = typeCount S 2 := by
    rw [typeCount_def]
    refine Finset.card_bij (fun i _ ↦ ⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩)
      (fun i hi ↦ ?_)
      (fun a _ b _ h ↦ ?_)
      (fun j hj ↦ ?_)
    · obtain ⟨hiZ, hfd2⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, _, hd0, hmin⟩ := hfwd_props i hiZ
      rw [hfd2] at hd0 hmin
      have hne0 := hmin 1 le_rfl (by omega)
      have hne1 : colType S ⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩ ≠ 1 := fun h1 ↦
        not_pattern_010_cyclic hk hG hS hcard_c i.val
          ⟨by simpa [Nat.mod_eq_of_lt i.isLt] using (Finset.mem_filter.mp hiZ).2, h1, hd0⟩
      have := colType_le_two S ⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · have ha := shiftModEquiv_left_inv hk0 1 a
      have hb := shiftModEquiv_left_inv hk0 1 b
      have hval : (1 + a.val) % k = (1 + b.val) % k := by
        simpa [add_comm] using congrArg Fin.val h
      rw [← ha, ← hb, Fin.ext_iff]; simp [hval]
    · have hj2 := (Finset.mem_filter.mp hj).2
      obtain ⟨hp_0, hn_0, _⟩ := cyclic_020_of_colType_two hk hG hS hcard_c j hj2
      let i : Fin k := ⟨(j.val + (k - 1)) % k, Nat.mod_lt _ hk0⟩
      have hij : (⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) = j := by
        ext; dsimp [i]
        rw [Nat.mod_add_mod, show j.val + (k - 1) + 1 = j.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp_0⟩
      obtain ⟨hge2, _, _, hmin⟩ := hfwd_props i hiZ
      have hi2_0 : colType S ⟨(i.val + 2) % k, Nat.mod_lt _ hk0⟩ = 0 := by
        convert hn_0 using 2; ext; dsimp [i]
        rw [Nat.mod_add_mod, show j.val + (k - 1) + 2 = (j.val + 1) + 1 * k by omega,
          Nat.add_mul_mod_self_right]
      have hle2 : fwd i ≤ 2 := by
        by_contra hgt; exact hmin 2 (by omega) (by omega) hi2_0
      exact ⟨i, Finset.mem_filter.mpr ⟨hiZ, by omega⟩, hij⟩
  have hcard_d_ge3 : ∀ d ∈ Finset.Icc 3 k,
      (Z.filter fun i ↦ fwd i = d).card = typeOneBlockCount S (d + 1) := by
    intro d hd
    obtain ⟨hd3, hdk⟩ := Finset.mem_Icc.mp hd
    rw [typeOneBlockCount_def, dite_eq_left ⟨hk0, by omega⟩]
    apply congrArg Finset.card
    ext i; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hi0, hfd⟩ ↦ ?_, fun ⟨hi0, hin, hlast⟩ ↦ ?_⟩
    · obtain ⟨_, _, hd0, hmin⟩ := hfwd_props i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩)
      rw [hfd] at hd0 hmin
      refine ⟨hi0, fun j hj1 hj2 ↦ ?_, by simpa using hd0⟩
      have hne0 := hmin j.val hj1 (by omega)
      have hne2 : colType S ⟨(i.val + j.val) % k, Nat.mod_lt _ hk0⟩ ≠ 2 := fun hj_two ↦ by
        obtain ⟨hp0, hn0, _⟩ := cyclic_020_of_colType_two hk hG hS hcard_c _ hj_two
        by_cases hj_eq1 : j.val = 1
        · have h20 : colType S ⟨(i.val + 2) % k, Nat.mod_lt _ hk0⟩ = 0 := by
            convert hn0 using 2; ext; dsimp only; rw [Nat.mod_add_mod, hj_eq1, add_assoc]
          exact hmin 2 (by omega) (by omega) h20
        · have hprev0 : colType S ⟨(i.val + (j.val - 1)) % k, Nat.mod_lt _ hk0⟩ = 0 := by
            convert hp0 using 2; ext; dsimp only
            rw [Nat.mod_add_mod,
              show i.val + j.val + (k - 1) = (i.val + (j.val - 1)) + 1 * k by omega,
              Nat.add_mul_mod_self_right]
          exact hmin (j.val - 1) (by omega) (by omega) hprev0
      have := colType_le_two S ⟨(i.val + j.val) % k, Nat.mod_lt _ hk0⟩; omega
    · refine ⟨hi0, ?_⟩
      have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
      obtain ⟨_, _, hd0, _⟩ := hfwd_props i hiZ
      have hne := hD_ne i hiZ
      have hd_in : d ∈ D i := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hdk⟩, by simpa using hlast⟩
      have hle_d : fwd i ≤ d := by simp only [fwd, hne, dite_true]; exact (D i).min'_le d hd_in
      by_contra hne_d
      have h1 := hin ⟨fwd i, by omega⟩ (by have := (hfwd_props i hiZ).1; dsimp; omega)
        (by dsimp; omega)
      rw [hd0] at h1; omega
  -- Partition `Z` by `fwd ∈ Finset.Icc 2 k` and `Finset.univ : Finset (Fin k)` by cyclic intervals.
  have hmaps_Z : ∀ i ∈ Z, fwd i ∈ Finset.Icc 2 k := fun i hi ↦
    Finset.mem_Icc.mpr ⟨(hfwd_props i hi).1, (hfwd_props i hi).2.1⟩
  have hsum_Z : Z.card = typeCount S 2 +
      ∑ d ∈ Finset.Icc 3 k, typeOneBlockCount S (d + 1) := by
    have hfib := (Finset.card_eq_sum_card_fiberwise hmaps_Z)
    have hIcc : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hcard_d2,
      Finset.sum_congr rfl fun d hd ↦ hcard_d_ge3 d hd] at hfib
    exact hfib
  -- Cyclic interval partition of `Fin k`: `∑ i ∈ Z, fwd i = k`.
  let piece : Fin k → Finset (Fin k) := fun i ↦
    (Finset.range (fwd i)).image fun t ↦ ⟨(i.val + t) % k, Nat.mod_lt _ hk0⟩
  have hpiece_card : ∀ i ∈ Z, (piece i).card = fwd i := fun i hi ↦ by
    have hdk := (hfwd_props i hi).2.1
    refine (Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq ↦ ?_).trans (Finset.card_range _)
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    simp only [Fin.ext_iff] at heq
    have := i.isLt
    by_cases h1 : i.val + t₁ < k <;> by_cases h2 : i.val + t₂ < k
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
    · rw [Nat.mod_eq_of_lt h1, show i.val + t₂ = (i.val + t₂ - k) + 1 * k by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [show i.val + t₁ = (i.val + t₁ - k) + 1 * k by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at heq; omega
    · rw [show i.val + t₁ = (i.val + t₁ - k) + 1 * k by omega,
        show i.val + t₂ = (i.val + t₂ - k) + 1 * k by omega,
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hdisj : (Z : Set (Fin k)).PairwiseDisjoint piece := by
    intro i₁ hi₁ i₂ hi₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hx₂
    rw [Finset.mem_range] at ht₁ ht₂
    simp only [Fin.ext_iff] at heq
    have hstep : ∀ {a b : Fin k} {u v : ℕ}, a ∈ Z → b ∈ Z → u < fwd a → v ≤ u →
        (b.val + v) % k = (a.val + u) % k → a = b := by
      intro a b u v ha hb hu hvu hmod
      have hsub_mod : (a.val + (u - v)) % k = b.val := by
        have hv_lt : v < k := lt_of_le_of_lt hvu (lt_of_lt_of_le hu (hfwd_props a ha).2.1)
        have hc : ((b.val + v) % k + (k - v)) % k = ((a.val + u) % k + (k - v)) % k := by
          rw [hmod]
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
          show b.val + v + (k - v) = b.val + 1 * k by omega,
          show a.val + u + (k - v) = (a.val + (u - v)) + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt b.isLt] at hc
        exact hc.symm
      by_cases huv : u = v
      · rw [huv, Nat.sub_self, add_zero, Nat.mod_eq_of_lt a.isLt] at hsub_mod
        exact Fin.ext hsub_mod
      · exfalso
        refine (hfwd_props a ha).2.2.2 (u - v) (by omega) (by omega) ?_
        have hbeq : (⟨(a.val + (u - v)) % k, Nat.mod_lt _ hk0⟩ : Fin k) = b := Fin.ext hsub_mod
        rw [hbeq]; exact (Finset.mem_filter.mp hb).2
    by_cases hle : t₂ ≤ t₁
    · exact hne (hstep hi₁ hi₂ ht₁ hle heq)
    · exact hne (hstep hi₂ hi₁ ht₂ (by omega) heq.symm).symm
  have hbiU_univ : Z.biUnion piece = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun x ↦ Finset.mem_biUnion.mpr ?_
    obtain ⟨z₀, hz₀⟩ := hZ_ne
    let B := (Finset.range k).filter fun r ↦
      (⟨(x.val + (k - r)) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ Z
    have hB_ne : B.Nonempty := by
      let r₀ := (x.val + k - z₀.val) % k
      refine ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk0), ?_⟩⟩
      have heq : (⟨(x.val + (k - r₀)) % k, Nat.mod_lt _ hk0⟩ : Fin k) = z₀ := by
        ext; dsimp [r₀]; have := x.isLt; have := z₀.isLt
        by_cases hxz : z₀.val ≤ x.val
        · have hr0 : (x.val + k - z₀.val) % k = x.val - z₀.val := by
            rw [show x.val + k - z₀.val = (x.val - z₀.val) + 1 * k by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hr0, show x.val + (k - (x.val - z₀.val)) = z₀.val + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z₀.isLt]
        · have hr0 : (x.val + k - z₀.val) % k = x.val + k - z₀.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hr0, show x.val + (k - (x.val + k - z₀.val)) = z₀.val by omega,
            Nat.mod_eq_of_lt z₀.isLt]
      rwa [heq]
    let t := B.min' hB_ne
    have ht_mem := B.min'_mem hB_ne
    have ht_lt : t < k := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
    have hiZ : (⟨(x.val + (k - t)) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ Z :=
      (Finset.mem_filter.mp ht_mem).2
    let i : Fin k := ⟨(x.val + (k - t)) % k, Nat.mod_lt _ hk0⟩
    refine ⟨i, hiZ, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ?_, ?_⟩⟩
    · by_contra hge
      have hpos : 1 ≤ fwd i := by have := (hfwd_props i hiZ).1; omega
      have hfd_in_Z : (⟨(x.val + (k - (t - fwd i))) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ Z := by
        have heq : (⟨(x.val + (k - (t - fwd i))) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
            ⟨(i.val + fwd i) % k, Nat.mod_lt _ hk0⟩ := by
          ext; dsimp [i]
          rw [Nat.mod_add_mod,
            show x.val + (k - t) + fwd i = x.val + (k - (t - fwd i)) by omega]
        rw [heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfwd_props i hiZ).2.2.1⟩
      have hle_t := B.min'_le (t - fwd i) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hfd_in_Z⟩)
      change t ≤ t - fwd i at hle_t; omega
    · ext; dsimp [i]
      rw [Nat.mod_add_mod, show x.val + (k - t) + t = x.val + 1 * k by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
  have hsum_k : k = 2 * typeCount S 2 +
      ∑ d ∈ Finset.Icc 3 k, d * typeOneBlockCount S (d + 1) := by
    have hcard_u : (Z.biUnion piece).card = k := by rw [hbiU_univ]; simp
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hpiece_card,
      ← Finset.sum_fiberwise_of_maps_to hmaps_Z] at hcard_u
    have hfib_sum : ∀ d ∈ Finset.Icc 2 k,
        (∑ x ∈ Z.filter (fun i ↦ fwd i = d), fwd x) =
          d * (Z.filter (fun i ↦ fwd i = d)).card := fun d _ ↦ by
      rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hfib_sum] at hcard_u
    have hIcc : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hcard_d2,
      Finset.sum_congr rfl fun d hd ↦ by rw [hcard_d_ge3 d hd]] at hcard_u
    exact hcard_u.symm
  -- Solve the linear system on `d ∈ Finset.Icc 3 k = insert 3 (insert 4 (Finset.Icc 5 k))`.
  have hIcc3 : Finset.Icc 3 k = insert 3 (insert 4 (Finset.Icc 5 k)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hZ_card, hIcc3, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_Z
  rw [hIcc3, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_k
  simp only [Nat.reduceAdd] at hsum_Z hsum_k
  have hsplit5 : (∑ d ∈ Finset.Icc 5 k, d * typeOneBlockCount S (d + 1)) =
      4 * (∑ d ∈ Finset.Icc 5 k, typeOneBlockCount S (d + 1)) +
      ∑ d ∈ Finset.Icc 5 k, (d - 4) * typeOneBlockCount S (d + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd5 := (Finset.mem_Icc.mp hd).1
    rw [← Nat.add_mul, show 4 + (d - 4) = d by omega]
  rw [hsplit5] at hsum_k
  have hk4 : 4 * (k / 4) = k := by omega
  have hb4_le := cyclic_b4_le_two_m2 hk hG hS hcard
  have hb4_eq : typeOneBlockCount S 4 = 2 * typeCount S 2 := by omega
  have hrem0 : ∑ d ∈ Finset.Icc 5 k, (d - 4) * typeOneBlockCount S (d + 1) = 0 := by omega
  have hrem_each : ∀ d ∈ Finset.Icc 5 k, typeOneBlockCount S (d + 1) = 0 := fun d hd ↦ by
    have h0 := (Finset.sum_eq_zero_iff.mp hrem0) d hd
    have hd5 := (Finset.mem_Icc.mp hd).1
    rcases Nat.mul_eq_zero.mp h0 with h | h <;> [omega; exact h]
  have hsum5_zero : ∑ d ∈ Finset.Icc 5 k, typeOneBlockCount S (d + 1) = 0 :=
    Finset.sum_eq_zero hrem_each
  refine ⟨hb3, fun l hl6 ↦ ?_, hb4_eq, by omega⟩
  by_cases hlk : l ≤ k + 1
  · simpa [Nat.sub_add_cancel (by omega : 1 ≤ l)] using
      hrem_each (l - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact hb_gt l (by omega)

/-- In $P_2 \mathbin{\square} C_k$ (`4 ≤ k`) with $|S| = 3k / 4$, no type-`1` block has length `3`
or `≥ 6`, $b_4 = 2 m_2$, and $k = 8 m_2 + 4 b_5$. -/
theorem typeOneBlockCount_lengths_and_four_eq {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    typeOneBlockCount S 3 = 0 ∧ (∀ l, 6 ≤ l → typeOneBlockCount S l = 0) ∧
      typeOneBlockCount S 4 = 2 * typeCount S 2 ∧
      k = 8 * typeCount S 2 + 4 * typeOneBlockCount S 5 :=
  cyclic_blocks2 hk (Or.inl rfl) hS hcard

/-- In $M_{2k}$ (`4 ≤ k`) with $|S| = 3k / 4$, no type-`1` block has length `3` or `≥ 6`,
$b_4 = 2 m_2$, and $k = 8 m_2 + 4 b_5$. -/
theorem mobius_typeOneBlockCount_lengths_and_four_eq {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    typeOneBlockCount S 3 = 0 ∧ (∀ l, 6 ≤ l → typeOneBlockCount S l = 0) ∧
      typeOneBlockCount S 4 = 2 * typeCount S 2 ∧
      k = 8 * typeCount S 2 + 4 * typeOneBlockCount S 5 :=
  cyclic_blocks2 hk (Or.inr rfl) hS hcard

private lemma colFinset_succ_eq_singleton_rev {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) {c : ℕ} (hc : c + 1 < k) {r : Fin 2}
    (hcr : colFinset S ⟨c, by omega⟩ = {r}) (hc1 : colType S ⟨c + 1, hc⟩ = 1) :
    colFinset S ⟨c + 1, hc⟩ = {r.rev} := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
  have hne : u ≠ r := fun h ↦
    cyclic_colFinset_ne_succ hk hG hS hcard ⟨c, by omega⟩ (by dsimp; omega)
      (hcr.trans (h ▸ hu).symm)
  have hur : u = r.rev := by
    have := u.isLt; have := r.isLt; simp only [ne_eq, Fin.ext_iff] at hne
    ext; simp only [Fin.val_rev]; omega
  exact hur ▸ hu

private def cyclicB4 {k : ℕ} (hk0 : 0 < k) (S' : Finset (Fin 2 × Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦
    colType S' i = 0 ∧
    (∀ j : Fin 4, 1 ≤ j.val → j.val + 2 ≤ 4 →
      colType S' ⟨(i.val + j.val) % k, Nat.mod_lt _ hk0⟩ = 1) ∧
    colType S' ⟨(i.val + (4 - 1)) % k, Nat.mod_lt _ hk0⟩ = 0

private abbrev cyclicIsB5 {k : ℕ} (hk0 : 0 < k) (S' : Finset (Fin 2 × Fin k)) (c : ℕ) : Prop :=
  colType S' ⟨c % k, Nat.mod_lt _ hk0⟩ = 0 ∧
  (∀ j : Fin 5, 1 ≤ j.val → j.val + 2 ≤ 5 →
    colType S' ⟨(c + j.val) % k, Nat.mod_lt _ hk0⟩ = 1) ∧
  colType S' ⟨(c + 4) % k, Nat.mod_lt _ hk0⟩ = 0

private def cyclicAligned {k : ℕ} (hk0 : 0 < k) (S' : Finset (Fin 2 × Fin k)) (c : ℕ) : Prop :=
  ∃ h : c < k, colType S' ⟨c, h⟩ = 0 ∧
  colType S' ⟨(c + 1) % k, Nat.mod_lt _ hk0⟩ = 1 ∧
  colType S' ⟨(c + (k - 1)) % k, Nat.mod_lt _ hk0⟩ = 1

private lemma cyclicAligned_succ_lt {k : ℕ} {hk0 : 0 < k} {S' : Finset (Fin 2 × Fin k)}
    (h0' : colType S' ⟨0, hk0⟩ = 0) {c : ℕ} (hal : cyclicAligned hk0 S' c) : c + 1 < k := by
  rcases hal with ⟨hc_lt, _, hc1, _⟩
  by_contra hge
  have hck : c + 1 = k := by omega
  have heq : (⟨(c + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨0, hk0⟩ := Fin.ext (by simp [hck])
  rw [heq, h0'] at hc1; omega

private lemma cyclic_b5_chunk {k : ℕ} (hk : 4 ≤ k) (hk0 : 0 < k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S' : Finset (Fin 2 × Fin k)} (hS' : IsSecureDominatingSet G (S' : Set (Fin 2 × Fin k)))
    (hcard' : S'.card = 3 * k / 4) (hcard'_c : S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (h0' : colType S' ⟨0, hk0⟩ = 0)
    (h1' : colType S' ⟨1, by omega⟩ = 1) (hlast' : colType S' ⟨k - 1, by omega⟩ = 1)
    (hb_ge6' : ∀ l, 6 ≤ l → typeOneBlockCount S' l = 0)
    (hT2_flank : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ colType S' j = 2),
      8 ≤ k ∧ (⟨(j.val + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ cyclicB4 hk0 S' ∧
        (⟨(j.val + (k - 4)) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ cyclicB4 hk0 S' ∧
        colType S' ⟨(j.val + 5) % k, Nat.mod_lt _ hk0⟩ ≠ 2)
    (m c : ℕ) (hmc : k - c = m) (hal : cyclicAligned hk0 S' c) (r : Fin 2)
    (hcr1 : colFinset S' ⟨c + 1, cyclicAligned_succ_lt h0' hal⟩ = {r}) :
    colFinset S' ⟨k - 1, by omega⟩ =
      {if Even (((Finset.Ico c k).filter (cyclicIsB5 hk0 S')).card) then r.rev else r} := by
  induction m using Nat.strongRecOn generalizing c r with
  | ind m ihm =>
    have hc1_lt : c + 1 < k := cyclicAligned_succ_lt h0' hal
    rcases hal with ⟨hc_lt, hc0, hc1_mod, hcm1⟩
    let R := (Finset.Icc (c + 1) k).filter fun b ↦
      colType S' ⟨b % k, Nat.mod_lt _ hk0⟩ = 0
    have hR_ne : R.Nonempty := ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa [Nat.mod_self] using h0'⟩⟩
    obtain ⟨b, hb_def⟩ : ∃ b, R.min' hR_ne = b := ⟨_, rfl⟩
    have hb_mem : b ∈ R := hb_def ▸ R.min'_mem hR_ne
    obtain ⟨⟨hb_lo, hb_hi⟩, hb0⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1,
      (Finset.mem_filter.mp hb_mem).2
    have hmin_b : ∀ t, c < t → (ht : t < b) →
        colType S' ⟨t, by omega⟩ = 1 := fun t htc htb ↦ by
      have hne0 : colType S' ⟨t, by omega⟩ ≠ 0 := fun ht0 ↦ by
        have ht_eq : (⟨t % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨t, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have ht_mod : colType S' ⟨t % k, Nat.mod_lt _ hk0⟩ = 0 := ht_eq ▸ ht0
        have hle := hb_def ▸ R.min'_le t
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht_mod⟩)
        omega
      have hne2 : colType S' ⟨t, by omega⟩ ≠ 2 := fun ht2 ↦ by
        obtain ⟨hp0, _, _⟩ := cyclic_020_of_colType_two hk hG hS' hcard'_c ⟨t, by omega⟩ ht2
        by_cases htc1 : t = c + 1
        · have heq : (⟨(c + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨t, by omega⟩ :=
            Fin.ext (by dsimp; rw [htc1, Nat.mod_eq_of_lt (by omega)])
          rw [heq] at hc1_mod; omega
        · have hp_lt : colType S' ⟨(t - 1) % k, Nat.mod_lt _ hk0⟩ = 0 := by
            convert hp0 using 2; ext; dsimp only
            rw [show t + (k - 1) = (t - 1) + 1 * k by omega, Nat.add_mul_mod_self_right]
          have hle := hb_def ▸ R.min'_le (t - 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp_lt⟩)
          omega
      have := colType_le_two S' ⟨t, by omega⟩; omega
    have hbc_ge3 : c + 3 ≤ b := by
      by_cases hb1 : b = c + 1
      · have heq : (⟨(c + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
            ⟨b % k, Nat.mod_lt _ hk0⟩ := Fin.ext (by dsimp; rw [hb1])
        rw [heq, hb0] at hc1_mod; omega
      · by_cases hb2 : b = c + 2
        · have hc0_mod : colType S' ⟨c % k, Nat.mod_lt _ hk0⟩ = 0 := by
            simpa [Nat.mod_eq_of_lt hc_lt] using hc0
          have hb0_mod : colType S' ⟨(c + 2) % k, Nat.mod_lt _ hk0⟩ = 0 := by
            simpa [hb2] using hb0
          exact absurd ⟨hc0_mod, hc1_mod, hb0_mod⟩ (not_pattern_010_cyclic hk hG hS' hcard'_c c)
        · omega
    have hbc_le4 : b ≤ c + 4 := by
      by_contra hgt
      let l := b - c + 1
      have hl6 : 6 ≤ l := by dsimp [l]; omega
      have hpos : 0 < typeOneBlockCount S' l := by
        rw [typeOneBlockCount_def, dite_eq_left ⟨hk0, by omega⟩]
        refine Finset.card_pos.mpr ⟨⟨c, hc_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hc0, fun j hj1 hj2 ↦ ?_, by simpa [show c + (l - 1) = b by dsimp [l]; omega] using hb0⟩⟩
        have hlt_k : c + j.val < k := by dsimp [l] at hj2; omega
        have heq : (⟨(c + j.val) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + j.val, hlt_k⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt_k)
        rw [heq]; exact hmin_b (c + j.val) (by omega) (by dsimp [l] at hj2; omega)
      have := hb_ge6' l hl6; omega
    rcases (show b = c + 4 ∨ b = c + 3 by omega) with hb4 | hb3
    · -- Length-`5` type-`1` block `[c, c + 4)`.
      subst hb4
      have hc2_1 := hmin_b (c + 2) (by omega) (by omega)
      have hc3_1 := hmin_b (c + 3) (by omega) (by omega)
      have hcr2 := colFinset_succ_eq_singleton_rev hk hG hS' hcard'_c (by omega) hcr1 hc2_1
      have hcr3 : colFinset S' ⟨c + 3, by omega⟩ = {r} := by
        simpa [Fin.rev_rev] using
          colFinset_succ_eq_singleton_rev hk hG hS' hcard'_c (by omega) hcr2 hc3_1
      have hc_in_B5 : cyclicIsB5 hk0 S' c := by
        refine ⟨?_, fun j hj1 hj2 ↦ ?_, hb0⟩
        · have heq : (⟨c % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c, hc_lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hc_lt)
          exact heq ▸ hc0
        · fin_cases j <;> dsimp at hj1 hj2 ⊢ <;> first | omega |
            (simpa [Nat.mod_eq_of_lt (by omega : c + 2 < k)] using hc2_1) |
            (simpa [Nat.mod_eq_of_lt (by omega : c + 3 < k)] using hc3_1)
      have hfilter_split : ((Finset.Ico c k).filter (cyclicIsB5 hk0 S')).card =
          1 + ((Finset.Ico (c + 4) k).filter (cyclicIsB5 hk0 S')).card := by
        have hIco : Finset.Ico c k = Finset.Ico c (c + 4) ∪ Finset.Ico (c + 4) k :=
          (Finset.Ico_union_Ico_eq_Ico (by omega) hb_hi).symm
        have hdisj_Ico : Disjoint ((Finset.Ico c (c + 4)).filter (cyclicIsB5 hk0 S'))
            ((Finset.Ico (c + 4) k).filter (cyclicIsB5 hk0 S')) :=
          Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive c (c + 4) k)
        rw [hIco, Finset.filter_union, Finset.card_union_of_disjoint hdisj_Ico]
        have hsingle : (Finset.Ico c (c + 4)).filter (cyclicIsB5 hk0 S') = {c} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
          refine ⟨fun ⟨⟨hxc, hxl⟩, hx5⟩ ↦ ?_, fun hxe ↦ ?_⟩
          · by_contra hne
            have hx1 := hmin_b x (by omega) hxl
            have hx_eq : (⟨x % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨x, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            have hx0 : colType S' ⟨x, by omega⟩ = 0 := hx_eq ▸ hx5.1
            omega
          · subst hxe; exact ⟨⟨le_rfl, by omega⟩, hc_in_B5⟩
        rw [hsingle, Finset.card_singleton]
      by_cases hlast : c + 4 = k
      · have hempty : (Finset.Ico (c + 4) k).filter (cyclicIsB5 hk0 S') = ∅ := by simp [hlast]
        rw [hfilter_split, hempty, Finset.card_empty, add_zero]
        have hnot_ev : ¬ Even 1 := by decide
        simp only [hnot_ev, ite_false]
        convert hcr3 using 2; ext; dsimp; omega
      · have hc4_lt : c + 4 < k := by omega
        have hc4_0 : colType S' ⟨c + 4, hc4_lt⟩ = 0 := by
          have heq : (⟨(c + 4) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 4, hc4_lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hc4_lt)
          exact heq ▸ hb0
        have hc5_1 : colType S' ⟨(c + 5) % k, Nat.mod_lt _ hk0⟩ = 1 := by
          have hne0 : colType S' ⟨(c + 5) % k, Nat.mod_lt _ hk0⟩ ≠ 0 := fun hz ↦
            not_adj_colType_zero_zero hk hG hS' hcard'_c (c + 4)
              ⟨hb0, by simpa [add_assoc] using hz⟩
          have hne2 : colType S' ⟨(c + 5) % k, Nat.mod_lt _ hk0⟩ ≠ 2 := fun hz2 ↦ by
            obtain ⟨_, _, hm4, _⟩ := hT2_flank ⟨(c + 5) % k, Nat.mod_lt _ hk0⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩)
            have hc1_B4 : ⟨c + 1, hc1_lt⟩ ∈ cyclicB4 hk0 S' := by
              convert hm4 using 1; ext; dsimp only
              rw [Nat.mod_add_mod, show c + 5 + (k - 4) = (c + 1) + 1 * k by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1_lt]
            have hc1_0 := (Finset.mem_filter.mp hc1_B4).2.1
            have hc1_1 := hmin_b (c + 1) (by omega) (by omega)
            omega
          have := colType_le_two S' ⟨(c + 5) % k, Nat.mod_lt _ hk0⟩; omega
        have hc5_lt : c + 5 < k := by
          by_contra hge
          have h5k : c + 5 = k := by omega
          have heq : (⟨(c + 5) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨0, hk0⟩ :=
            Fin.ext (by simp [h5k])
          rw [heq, h0'] at hc5_1; omega
        have h4_emp := (colType_eq_zero_iff S' ⟨c + 4, hc4_lt⟩).mp hc4_0
        have hr3_rev_not : (r.rev, ⟨c + 3, by omega⟩) ∉ S' :=
          notMem_rev_of_colType_eq_one hc3_1
            ((mem_colFinset S' ⟨c + 3, by omega⟩ r).mp (hcr3 ▸ Finset.mem_singleton_self r))
        obtain ⟨⟨ru, cu⟩, huS, hadj4⟩ :=
          hS'.isDominatingSet (r.rev, ⟨c + 4, hc4_lt⟩) (h4_emp r.rev)
        rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
          adj_p2_path_iff] at hadj4
        have hr_rev_5 : (r.rev, ⟨c + 5, hc5_lt⟩) ∈ S' := by
          rcases hadj4 with ⟨_, rfl⟩ | ⟨rfl, hcu | hcu⟩
          · exact absurd huS (h4_emp _)
          · rwa [← (Fin.ext (by dsimp at hcu ⊢; omega) : cu = ⟨c + 5, hc5_lt⟩)]
          · rw [(Fin.ext (by dsimp at hcu ⊢; omega) : cu = ⟨c + 3, by omega⟩)] at huS
            exact absurd huS hr3_rev_not
        have hc5_1' : colType S' ⟨c + 5, hc5_lt⟩ = 1 := by
          have heq : (⟨(c + 5) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 5, hc5_lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hc5_lt)
          exact heq ▸ hc5_1
        have hcr5 : colFinset S' ⟨c + 5, hc5_lt⟩ = {r.rev} := by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc5_1'
          have := hu ▸ (mem_colFinset S' ⟨c + 5, hc5_lt⟩ r.rev).mpr hr_rev_5
          rw [Finset.mem_singleton] at this; exact this ▸ hu
        have hal4 : cyclicAligned hk0 S' (c + 4) := ⟨hc4_lt, hc4_0,
          by simpa [add_assoc] using hc5_1,
          by convert hc3_1 using 2; ext; dsimp only
             rw [show c + 4 + (k - 1) = (c + 3) + 1 * k by omega,
               Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : c + 3 < k)]⟩
        have hih := ihm (k - (c + 4)) (by omega) (c + 4) rfl hal4 r.rev hcr5
        rw [hih, hfilter_split, Fin.rev_rev]; congr 1
        by_cases hev : Even (((Finset.Ico (c + 4) k).filter (cyclicIsB5 hk0 S')).card)
        · have hnev : ¬ Even (1 + ((Finset.Ico (c + 4) k).filter (cyclicIsB5 hk0 S')).card) := by
            rw [add_comm 1 _, Nat.even_add_one]; exact not_not.mpr hev
          simp [hev, hnev]
        · have hev1 : Even (1 + ((Finset.Ico (c + 4) k).filter (cyclicIsB5 hk0 S')).card) := by
            rw [add_comm 1 _, Nat.even_add_one]; exact hev
          simp [hev, hev1]
    · -- Length-`4` type-`1` block at `c`, followed by `2 0 1 1` (`8`-column chunk `[c, c + 8)`).
      subst hb3
      have hc2_1 := hmin_b (c + 2) (by omega) (by omega)
      obtain ⟨hk8, hside⟩ := cyclic_block_four_adj_two hk hG hS' hcard' ⟨c, hc_lt⟩ hc0
        hc1_mod (by simpa [Nat.mod_eq_of_lt (by omega : c + 2 < k)] using hc2_1) hb0
      have hc4_2 : colType S' ⟨(c + 4) % k, Nat.mod_lt _ hk0⟩ = 2 := by
        rcases hside with ⟨_, hm1_2⟩ | ⟨hp4_2, _⟩
        · dsimp only at hm1_2; rw [hcm1] at hm1_2; omega
        · exact hp4_2
      obtain ⟨_, hc5_B4, _, hc9_ne2⟩ := hT2_flank ⟨(c + 4) % k, Nat.mod_lt _ hk0⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc4_2⟩)
      have hc5_idx : (⟨(((c + 4) % k) + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
          ⟨(c + 5) % k, Nat.mod_lt _ hk0⟩ := by
        ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]
      rw [hc5_idx] at hc5_B4
      obtain ⟨hc5_0, hc6_1_raw, hc7_1_raw, hc8_0_raw⟩ :=
        (mem_B4_iff hk0 S' _).mp (Finset.mem_filter.mp hc5_B4).2
      have hc6_1 : colType S' ⟨(c + 6) % k, Nat.mod_lt _ hk0⟩ = 1 := by
        convert hc6_1_raw using 2; ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]
      have hc7_1 : colType S' ⟨(c + 7) % k, Nat.mod_lt _ hk0⟩ = 1 := by
        convert hc7_1_raw using 2; ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]
      have hc8_0 : colType S' ⟨(c + 8) % k, Nat.mod_lt _ hk0⟩ = 0 := by
        convert hc8_0_raw using 2; ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]
      have hc8_le : c + 8 ≤ k := by
        by_contra hgt
        rcases (show k = c + 3 ∨ k = c + 4 ∨ k = c + 5 ∨ k = c + 6 ∨ k = c + 7 by omega) with
          hk_eq' | hk_eq' | hk_eq' | hk_eq' | hk_eq'
        · have h12 : colType S' ⟨1, by omega⟩ = 2 := by
            convert hc4_2 using 2; ext; dsimp only
            rw [show c + 4 = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega : 1 < k)]
          omega
        · have heq : (⟨(c + 4) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨0, hk0⟩ :=
            Fin.ext (by simp [hk_eq'])
          rw [heq, h0'] at hc4_2; omega
        · have hlast2 : colType S' ⟨k - 1, by omega⟩ = 2 := by
            convert hc4_2 using 2; ext; dsimp only
            rw [show c + 4 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          omega
        · have heq : (⟨(c + 6) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨0, hk0⟩ :=
            Fin.ext (by simp [hk_eq'])
          rw [heq, h0'] at hc6_1; omega
        · have heq : (⟨(c + 7) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨0, hk0⟩ :=
            Fin.ext (by simp [hk_eq'])
          rw [heq, h0'] at hc7_1; omega
      have hc3_0' : colType S' ⟨c + 3, by omega⟩ = 0 := by
        have heq : (⟨(c + 3) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 3, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        exact heq ▸ hb0
      have hc4_2' : colType S' ⟨c + 4, by omega⟩ = 2 := by
        have heq : (⟨(c + 4) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 4, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        exact heq ▸ hc4_2
      have hc5_0' : colType S' ⟨c + 5, by omega⟩ = 0 := by
        have heq : (⟨(c + 5) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 5, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        exact heq ▸ hc5_0
      have hc6_1' : colType S' ⟨c + 6, by omega⟩ = 1 := by
        have heq : (⟨(c + 6) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 6, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        exact heq ▸ hc6_1
      have hc7_1' : colType S' ⟨c + 7, by omega⟩ = 1 := by
        have heq : (⟨(c + 7) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 7, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        exact heq ▸ hc7_1
      have hcr2 := colFinset_succ_eq_singleton_rev hk hG hS' hcard'_c (by omega) hcr1 hc2_1
      have hr2_not : (r, ⟨c + 2, by omega⟩) ∉ S' := by
        have := notMem_rev_of_colType_eq_one hc2_1
          ((mem_colFinset S' ⟨c + 2, by omega⟩ r.rev).mp (hcr2 ▸ Finset.mem_singleton_self _))
        rwa [Fin.rev_rev] at this
      have h3_emp := (colType_eq_zero_iff S' ⟨c + 3, by omega⟩).mp hc3_0'
      have h5_emp := (colType_eq_zero_iff S' ⟨c + 5, by omega⟩).mp hc5_0'
      obtain ⟨⟨rw3, cw3⟩, hw3S, hvw3, hdom3⟩ :=
        (isSecureDominatingSet_iff_forall_notMem _ _).mp hS' (r, ⟨c + 3, by omega⟩) (h3_emp r)
      rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
        adj_p2_path_iff] at hvw3
      have hw3_eq : rw3 = r ∧ cw3 = ⟨c + 4, by omega⟩ := by
        rcases hvw3 with ⟨_, rfl⟩ | ⟨rfl, hcw | hcw⟩
        · exact absurd hw3S (h3_emp _)
        · exact ⟨rfl, Fin.ext (by dsimp at hcw ⊢; omega)⟩
        · rw [(Fin.ext (by dsimp at hcw ⊢; omega) : cw3 = ⟨c + 2, by omega⟩)] at hw3S
          exact absurd hw3S hr2_not
      obtain ⟨hrw3, hcw3⟩ := hw3_eq; subst cw3; rw [hrw3] at hdom3
      obtain ⟨⟨rz5, cz5⟩, hz5S, hz5ne, hz5_adj⟩ := exists_guard_after_move hdom3 (h5_emp r)
        (by simp [Fin.ext_iff]) (by
          rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
            adj_p2_path_iff]; simp [Fin.ext_iff])
      rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
        adj_p2_path_iff] at hz5_adj
      have hr_6 : (r, ⟨c + 6, by omega⟩) ∈ S' := by
        rcases hz5_adj with ⟨_, rfl⟩ | ⟨hrz, hcz | hcz⟩
        · exact absurd hz5S (h5_emp _)
        · rwa [← hrz, ← (Fin.ext (by dsimp at hcz ⊢; omega) : cz5 = ⟨c + 6, by omega⟩)]
        · exact absurd (Prod.ext hrz (Fin.ext (by dsimp at hcz ⊢; omega))) hz5ne
      have hcr6 : colFinset S' ⟨c + 6, by omega⟩ = {r} := by
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc6_1'
        have := hu ▸ (mem_colFinset S' ⟨c + 6, by omega⟩ r).mpr hr_6
        rw [Finset.mem_singleton] at this; exact this ▸ hu
      have hcr7 := colFinset_succ_eq_singleton_rev hk hG hS' hcard'_c (by omega) hcr6 hc7_1'
      have hfilter_eq : ((Finset.Ico c k).filter (cyclicIsB5 hk0 S')).card =
          ((Finset.Ico (c + 8) k).filter (cyclicIsB5 hk0 S')).card := by
        have hIco : Finset.Ico c k = Finset.Ico c (c + 8) ∪ Finset.Ico (c + 8) k :=
          (Finset.Ico_union_Ico_eq_Ico (by omega) hc8_le).symm
        have hdisj_Ico : Disjoint ((Finset.Ico c (c + 8)).filter (cyclicIsB5 hk0 S'))
            ((Finset.Ico (c + 8) k).filter (cyclicIsB5 hk0 S')) :=
          Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive c (c + 8) k)
        have hemp8 : (Finset.Ico c (c + 8)).filter (cyclicIsB5 hk0 S') = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx ⟨hx0, hxin, _⟩
          rw [Finset.mem_Ico] at hx
          rcases (show x = c ∨ x = c + 1 ∨ x = c + 2 ∨ x = c + 3 ∨ x = c + 4 ∨
            x = c + 5 ∨ x = c + 6 ∨ x = c + 7 by omega) with
            hxc | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · subst x
            have h3 := hxin ⟨3, by decide⟩ (by decide) (by decide); dsimp at h3
            have heq : (⟨(c + 3) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 3, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [heq, hc3_0'] at h3; omega
          · have h1 := hmin_b (c + 1) (by omega) (by omega)
            have heq : (⟨(c + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [heq, h1] at hx0; omega
          · have heq : (⟨(c + 2) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 2, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [heq, hc2_1] at hx0; omega
          · have h1 := hxin ⟨1, by decide⟩ (by decide) (by decide); dsimp at h1
            have heq : (⟨(c + 3 + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 4, by omega⟩ :=
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
            rw [heq, hc4_2'] at h1; omega
          · have heq : (⟨(c + 4) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 4, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [heq, hc4_2'] at hx0; omega
          · have h3 := hxin ⟨3, by decide⟩ (by decide) (by decide); dsimp at h3
            have heq : (⟨(c + 5 + 3) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
                ⟨(c + 8) % k, Nat.mod_lt _ hk0⟩ :=
              Fin.ext (congrArg (· % k) (by omega))
            rw [heq, hc8_0] at h3; omega
          · have heq : (⟨(c + 6) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 6, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [heq, hc6_1'] at hx0; omega
          · have heq : (⟨(c + 7) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 7, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [heq, hc7_1'] at hx0; omega
        rw [hIco, Finset.filter_union, Finset.card_union_of_disjoint hdisj_Ico, hemp8,
          Finset.card_empty, zero_add]
      by_cases hlast8 : c + 8 = k
      · have hempty : (Finset.Ico (c + 8) k).filter (cyclicIsB5 hk0 S') = ∅ := by simp [hlast8]
        rw [hfilter_eq, hempty, Finset.card_empty]
        have hev0 : Even 0 := Even.zero
        simp only [hev0, ite_true]
        convert hcr7 using 2; ext; dsimp; omega
      · have hc8_lt : c + 8 < k := by omega
        have hc8_0' : colType S' ⟨c + 8, hc8_lt⟩ = 0 := by
          have heq : (⟨(c + 8) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 8, hc8_lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hc8_lt)
          exact heq ▸ hc8_0
        have hc9_1 : colType S' ⟨(c + 9) % k, Nat.mod_lt _ hk0⟩ = 1 := by
          have hne0 : colType S' ⟨(c + 9) % k, Nat.mod_lt _ hk0⟩ ≠ 0 := fun hz ↦
            not_adj_colType_zero_zero hk hG hS' hcard'_c (c + 8)
              ⟨hc8_0, by simpa [add_assoc] using hz⟩
          have hne2 : colType S' ⟨(c + 9) % k, Nat.mod_lt _ hk0⟩ ≠ 2 := by
            convert hc9_ne2 using 2; ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]
          have := colType_le_two S' ⟨(c + 9) % k, Nat.mod_lt _ hk0⟩; omega
        have hc9_lt : c + 9 < k := by
          by_contra hge
          have h9k : c + 9 = k := by omega
          have heq : (⟨(c + 9) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨0, hk0⟩ :=
            Fin.ext (by simp [h9k])
          rw [heq, h0'] at hc9_1; omega
        have h8_emp := (colType_eq_zero_iff S' ⟨c + 8, hc8_lt⟩).mp hc8_0'
        have hr7_not : (r, ⟨c + 7, by omega⟩) ∉ S' := by
          have := notMem_rev_of_colType_eq_one hc7_1'
            ((mem_colFinset S' ⟨c + 7, by omega⟩ r.rev).mp (hcr7 ▸ Finset.mem_singleton_self _))
          rwa [Fin.rev_rev] at this
        obtain ⟨⟨ru, cu⟩, huS, hadj8⟩ :=
          hS'.isDominatingSet (r, ⟨c + 8, hc8_lt⟩) (h8_emp r)
        rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
          adj_p2_path_iff] at hadj8
        have hr_9 : (r, ⟨c + 9, hc9_lt⟩) ∈ S' := by
          rcases hadj8 with ⟨_, rfl⟩ | ⟨rfl, hcu | hcu⟩
          · exact absurd huS (h8_emp _)
          · rwa [← (Fin.ext (by dsimp at hcu ⊢; omega) : cu = ⟨c + 9, hc9_lt⟩)]
          · rw [(Fin.ext (by dsimp at hcu ⊢; omega) : cu = ⟨c + 7, by omega⟩)] at huS
            exact absurd huS hr7_not
        have hc9_1' : colType S' ⟨c + 9, hc9_lt⟩ = 1 := by
          have heq : (⟨(c + 9) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c + 9, hc9_lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hc9_lt)
          exact heq ▸ hc9_1
        have hcr9 : colFinset S' ⟨c + 9, hc9_lt⟩ = {r} := by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc9_1'
          have := hu ▸ (mem_colFinset S' ⟨c + 9, hc9_lt⟩ r).mpr hr_9
          rw [Finset.mem_singleton] at this; exact this ▸ hu
        have hal8 : cyclicAligned hk0 S' (c + 8) := ⟨hc8_lt, hc8_0',
          by simpa [add_assoc] using hc9_1,
          by convert hc7_1' using 2; ext; dsimp only
             rw [show c + 8 + (k - 1) = (c + 7) + 1 * k by omega,
               Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : c + 7 < k)]⟩
        rw [hfilter_eq]
        exact ihm (k - (c + 8)) (by omega) (c + 8) rfl hal8 r hcr9

private lemma cyclic_b5_parity_aux {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    (G = pathGraph 2 □ cycleGraph k → Even (typeOneBlockCount S 5)) ∧
      (G = mobiusLadder k → Odd (typeOneBlockCount S 5)) := by
  have hk0 : 0 < k := by omega
  have hcard_c : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := by
    rw [ceil_three_mul_sub_three_div_four (by omega), hcard]
  obtain ⟨hb3, hb_ge6, hb4_eq, hk_eq⟩ := cyclic_blocks2 hk hG hS hcard
  let Z := Finset.univ.filter fun i : Fin k ↦ colType S i = 0
  let T2 := Finset.univ.filter fun j : Fin k ↦ colType S j = 2
  let bad1 : Fin k → Fin k := fun j ↦ ⟨(j.val + 1) % k, Nat.mod_lt _ hk0⟩
  let bad2 : Fin k → Fin k := fun j ↦ ⟨(j.val + (k - 1)) % k, Nat.mod_lt _ hk0⟩
  have hT2_eq : T2.card = typeCount S 2 := (typeCount_def S 2).symm
  have hZ_card : Z.card = 3 * T2.card + typeOneBlockCount S 5 := by
    have h := typeCount_zero_eq_ceil_div_four_add_typeCount_two (by omega) hcard_c
    rw [ceil_div_four] at h
    dsimp [Z, T2]; rw [← typeCount_def S 0, ← typeCount_def S 2]; omega
  have hbad_card : (T2.image bad1 ∪ T2.image bad2).card ≤ 2 * T2.card :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le |>.trans_eq (by omega))
  have hsdiff_pos : 0 < (Z \ (T2.image bad1 ∪ T2.image bad2)).card := by
    have := Finset.card_sdiff_add_card_inter Z (T2.image bad1 ∪ T2.image bad2)
    have : (Z ∩ (T2.image bad1 ∪ T2.image bad2)).card ≤ (T2.image bad1 ∪ T2.image bad2).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨i₀, hi₀_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨hi₀Z, hi₀_nbad⟩ := Finset.mem_sdiff.mp hi₀_sdiff
  obtain ⟨S', hS', hc', hcol'⟩ := exists_cyclic_shift (by omega) hG i₀.val hS
  have hcard' : S'.card = 3 * k / 4 := hc'.trans hcard
  have hcard'_c : S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := hc'.trans hcard_c
  rw [← typeOneBlockCount_eq_of_colType_shift hk0 hcol' 5]
  have hm2_eq := typeCount_eq_of_colType_shift hk0 hcol' 2
  have hb4_eq' : typeOneBlockCount S' 4 = 2 * typeCount S' 2 := by
    rw [typeOneBlockCount_eq_of_colType_shift hk0 hcol' 4, hm2_eq]; exact hb4_eq
  have hb_ge6' : ∀ l, 6 ≤ l → typeOneBlockCount S' l = 0 := fun l hl ↦ by
    rw [typeOneBlockCount_eq_of_colType_shift hk0 hcol' l]; exact hb_ge6 l hl
  have h0' : colType S' ⟨0, hk0⟩ = 0 := by
    rw [hcol', add_zero]; simpa [Nat.mod_eq_of_lt i₀.isLt] using (Finset.mem_filter.mp hi₀Z).2
  have h1'_eq1 : colType S' ⟨1, by omega⟩ = 1 := by
    have hne0 : colType S' ⟨1, by omega⟩ ≠ 0 := fun hz ↦
      not_adj_colType_zero_zero hk hG hS' hcard'_c 0
        ⟨by simpa using h0', by simpa [Nat.mod_eq_of_lt (by omega : 1 < k)] using hz⟩
    have hne2 : colType S' ⟨1, by omega⟩ ≠ 2 := fun hz2 ↦ hi₀_nbad (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨⟨(i₀.val + 1) % k, Nat.mod_lt _ hk0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol' ⟨1, by omega⟩).symm.trans hz2⟩,
        by ext; dsimp [bad2]; rw [Nat.mod_add_mod,
          show i₀.val + 1 + (k - 1) = i₀.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₀.isLt]⟩)))
    have := colType_le_two S' ⟨1, by omega⟩; omega
  have hlast'_eq1 : colType S' ⟨k - 1, by omega⟩ = 1 := by
    have hne0 : colType S' ⟨k - 1, by omega⟩ ≠ 0 := fun hz ↦
      not_adj_colType_zero_zero hk hG hS' hcard'_c (k - 1)
        ⟨by simpa [Nat.mod_eq_of_lt (by omega : k - 1 < k)] using hz,
         by simpa [show k - 1 + 1 = k by omega] using h0'⟩
    have hne2 : colType S' ⟨k - 1, by omega⟩ ≠ 2 := fun hz2 ↦ hi₀_nbad (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨⟨(i₀.val + (k - 1)) % k, Nat.mod_lt _ hk0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol' ⟨k - 1, by omega⟩).symm.trans hz2⟩,
        by ext; dsimp [bad1]; rw [Nat.mod_add_mod,
          show i₀.val + (k - 1) + 1 = i₀.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₀.isLt]⟩)))
    have := colType_le_two S' ⟨k - 1, by omega⟩; omega
  let T2' := Finset.univ.filter fun j : Fin k ↦ colType S' j = 2
  have hT2_flank : ∀ j ∈ T2',
      8 ≤ k ∧ (⟨(j.val + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ cyclicB4 hk0 S' ∧
        (⟨(j.val + (k - 4)) % k, Nat.mod_lt _ hk0⟩ : Fin k) ∈ cyclicB4 hk0 S' ∧
        colType S' ⟨(j.val + 5) % k, Nat.mod_lt _ hk0⟩ ≠ 2 := by
    intro j₀ hj₀
    have hk8 : 8 ≤ k := by
      have : 0 < typeCount S 2 := by
        rw [← hm2_eq, typeCount_def]; exact Finset.card_pos.mpr ⟨j₀, hj₀⟩
      omega
    let f1 : Fin k → Fin k := fun j ↦ ⟨(j.val + 1) % k, Nat.mod_lt _ hk0⟩
    let f2 : Fin k → Fin k := fun j ↦ ⟨(j.val + (k - 4)) % k, Nat.mod_lt _ hk0⟩
    have hsub : cyclicB4 hk0 S' ⊆ T2'.image f1 ∪ T2'.image f2 := fun i hi ↦ by
      obtain ⟨hi0, hi1, hi2, hi3⟩ :=
        (mem_B4_iff hk0 S' i).mp (Finset.mem_filter.mp hi).2
      rcases (cyclic_block_four_adj_two hk hG hS' hcard' i hi0 hi1 hi2 hi3).2 with
        ⟨_, hm1⟩ | ⟨hp4, _⟩
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨⟨(i.val + (k - 1)) % k, Nat.mod_lt _ hk0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, ?_⟩))
        ext; dsimp [f1]; rw [Nat.mod_add_mod, show i.val + (k - 1) + 1 = i.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨⟨(i.val + 4) % k, Nat.mod_lt _ hk0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4⟩, ?_⟩))
        ext; dsimp [f2]; rw [Nat.mod_add_mod, show i.val + 4 + (k - 4) = i.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hB4_card : (cyclicB4 hk0 S').card = 2 * T2'.card := by
      dsimp [cyclicB4, T2']
      rw [← typeCount_def S' 2, ← hb4_eq', typeOneBlockCount_def, dite_eq_left ⟨hk0, by omega⟩]
    have hc1_le : (T2'.image f1).card ≤ T2'.card := Finset.card_image_le
    have hc2_le : (T2'.image f2).card ≤ T2'.card := Finset.card_image_le
    have hunion_le := Finset.card_union_le (T2'.image f1) (T2'.image f2)
    have hsub_card := Finset.card_le_card hsub
    have heq_B4 : cyclicB4 hk0 S' = T2'.image f1 ∪ T2'.image f2 :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hinter_card := Finset.card_union_add_card_inter (T2'.image f1) (T2'.image f2)
    have hdisj : Disjoint (T2'.image f1) (T2'.image f2) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hm1 : f1 j₀ ∈ T2'.image f1 := Finset.mem_image_of_mem f1 hj₀
    have hm2 : f2 j₀ ∈ T2'.image f2 := Finset.mem_image_of_mem f2 hj₀
    refine ⟨hk8, heq_B4 ▸ Finset.mem_union_left _ hm1, heq_B4 ▸ Finset.mem_union_right _ hm2,
      fun hp5 ↦ ?_⟩
    let j₁ : Fin k := ⟨(j₀.val + 5) % k, Nat.mod_lt _ hk0⟩
    have hj₁ : j₁ ∈ T2' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp5⟩
    have heq_f : f2 j₁ = f1 j₀ := by
      ext; dsimp [f1, f2, j₁]
      rw [Nat.mod_add_mod, show j₀.val + 5 + (k - 4) = (j₀.val + 1) + 1 * k by omega,
        Nat.add_mul_mod_self_right]
    exact Finset.disjoint_left.mp hdisj hm1 (heq_f ▸ Finset.mem_image_of_mem f2 hj₁)
  have hb5_count : ((Finset.Ico 0 k).filter (cyclicIsB5 hk0 S')).card = typeOneBlockCount S' 5 := by
    rw [typeOneBlockCount_def, dite_eq_left ⟨hk0, by omega⟩]
    refine Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).2⟩)
      (fun c hc ↦ ?_)
      (fun a ha b hb h ↦ by simpa [Fin.ext_iff] using h)
      (fun i hi ↦ ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩, ?_⟩,
        rfl⟩)
    · have hc_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).2
      obtain ⟨h0, hin, h4⟩ := (Finset.mem_filter.mp hc).2
      have heq0 : (⟨c % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨c, hc_lt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hc_lt)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq0 ▸ h0, hin, h4⟩
    · obtain ⟨h0, hin, h4⟩ := (Finset.mem_filter.mp hi).2
      have heq0 : (⟨i.val % k, Nat.mod_lt _ hk0⟩ : Fin k) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      exact ⟨by rwa [heq0], hin, h4⟩
  obtain ⟨r, hcr1⟩ := Finset.card_eq_one.mp h1'_eq1
  have hal0 : cyclicAligned hk0 S' 0 := ⟨hk0, h0',
    by simpa [Nat.mod_eq_of_lt (by omega : 1 < k)] using h1'_eq1,
    by simpa [Nat.mod_eq_of_lt (by omega : k - 1 < k)] using hlast'_eq1⟩
  have hlast_finset := cyclic_b5_chunk hk hk0 hG hS' hcard' hcard'_c h0' h1'_eq1 hlast'_eq1
    hb_ge6' hT2_flank k 0 (by omega) hal0 r hcr1
  rw [hb5_count] at hlast_finset
  have h0_emp := (colType_eq_zero_iff S' ⟨0, hk0⟩).mp h0'
  have hr1_rev_not : (r.rev, ⟨1, by omega⟩) ∉ S' :=
    notMem_rev_of_colType_eq_one h1'_eq1
      ((mem_colFinset S' ⟨1, by omega⟩ r).mp (hcr1 ▸ Finset.mem_singleton_self r))
  obtain ⟨⟨ru, cu⟩, huS, hadj0⟩ := hS'.isDominatingSet (r.rev, ⟨0, hk0⟩) (h0_emp r.rev)
  refine ⟨fun hG_cyc ↦ ?_, fun hG_mob ↦ ?_⟩
  · subst hG_cyc
    rcases boxProd_adj.mp hadj0 with ⟨_, hcu_eq⟩ | ⟨hc_adj, hru_eq⟩
    · dsimp only at hcu_eq; rw [← hcu_eq] at huS; exact absurd huS (h0_emp _)
    · dsimp only at hc_adj hru_eq; subst hru_eq
      rw [cycleGraph_adj_val_iff (by omega)] at hc_adj; dsimp at hc_adj
      have := cu.isLt
      rcases (show cu.val = 1 ∨ cu.val = k - 1 by omega) with hcuv | hcuv
      · rw [(Fin.ext hcuv : cu = ⟨1, by omega⟩)] at huS; exact absurd huS hr1_rev_not
      · rw [(Fin.ext hcuv : cu = ⟨k - 1, by omega⟩)] at huS
        have hmem_last := hlast_finset ▸ (mem_colFinset S' ⟨k - 1, by omega⟩ r.rev).mpr huS
        rw [Finset.mem_singleton] at hmem_last
        by_contra hnot_ev
        simp only [hnot_ev, ite_false, Fin.ext_iff, Fin.val_rev] at hmem_last
        have := r.isLt; omega
  · subst hG_mob
    rw [mobiusLadder_adj, adj_p2_path_iff] at hadj0
    rcases hadj0 with (⟨_, hcu_eq⟩ | ⟨hru_eq, hc_step⟩) | ⟨_, hne, htw⟩
    · rw [hcu_eq] at huS; exact absurd huS (h0_emp _)
    · dsimp only at hru_eq hc_step
      rw [hru_eq, (Fin.ext (by dsimp; omega) : cu = ⟨1, by omega⟩)] at huS
      exact absurd huS hr1_rev_not
    · rcases htw with ⟨_, hcu_last⟩ | ⟨h0last, _⟩
      · have hru_r : ru = r := by
          have := r.isLt; have := ru.isLt
          dsimp only at hne; rw [ne_eq, Fin.ext_iff, Fin.val_rev] at hne; ext; omega
        rw [hru_r, (Fin.ext (by dsimp at hcu_last ⊢; omega) : cu = ⟨k - 1, by omega⟩)] at huS
        have hmem_last := hlast_finset ▸ (mem_colFinset S' ⟨k - 1, by omega⟩ r).mpr huS
        rw [Finset.mem_singleton] at hmem_last
        rw [← Nat.not_even_iff_odd]; intro hev
        simp only [hev, ite_true, Fin.ext_iff, Fin.val_rev] at hmem_last
        have := r.isLt; omega
      · dsimp at h0last; omega

/-- In $P_2 \mathbin{\square} C_k$ (`4 ≤ k`), if $|S| = 3k / 4$, then $b_5$ is even. -/
theorem even_typeOneBlockCount_five {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    Even (typeOneBlockCount S 5) :=
  (cyclic_b5_parity_aux hk (Or.inl rfl) hS hcard).1 rfl

/-- In $M_{2k}$ (`3 ≤ k`), if $|S| = 3k / 4$, then $b_5$ is odd. -/
theorem odd_typeOneBlockCount_five_mobiusLadder {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = 3 * k / 4) :
    Odd (typeOneBlockCount S 5) := by
  by_cases hk4 : 4 ≤ k
  · exact (cyclic_b5_parity_aux hk4 (Or.inr rfl) hS hcard).2 rfl
  · obtain rfl : k = 3 := by omega
    have hle := secureDominationNumber_le_of_isSecureDominatingSet hS
    rw [secureDominationNumber_mobiusLadder_three, hcard] at hle; omega

/-! ### 5. Main Theorems and Winter's Floor Formula -/

private lemma three_mul_div_four_le_card_cyclic {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (Fin 2 × Fin n)} (hG : IsP2CyclicGraph n G)
    {S : Finset (Fin 2 × Fin n)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin n))) :
    3 * n / 4 ≤ S.card := by
  by_contra hlt
  have hbal := balance_fin2 S
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < typeCount S 0 by rw [typeCount_def] at *; omega)
  have hi0 : colType S ⟨i.val % n, Nat.mod_lt _ (by omega)⟩ = 0 := by
    simpa [Nat.mod_eq_of_lt i.isLt] using (Finset.mem_filter.mp hi).2
  have htrim := cyclic_trim_block (l := 1) (by omega) le_rfl (by omega) hG i.val hS hi0
    (by simpa using hi0)
  rw [gamma_p2_path_eq (by omega : 1 ≤ n - 1), Fin.sum_univ_one] at htrim
  dsimp at htrim; rw [hi0, add_zero] at htrim; omega

/-- Exact secure domination number of $P_2 \mathbin{\square} C_n$ for `4 ≤ n`:
`3n / 4` when $n \equiv 0 \pmod{8}$, and $\lceil (3n + 1) / 4 \rceil$ otherwise. -/
theorem secureDominationNumber_pathGraph_two_boxProd_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    secureDominationNumber (pathGraph 2 □ cycleGraph n) =
      if n % 8 = 0 then 3 * n / 4 else ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  refine le_antisymm (secureDominationNumber_pathGraph_two_boxProd_cycleGraph_le n) ?_
  obtain ⟨S, hS, hcard_eq⟩ := exists_isSecureDominatingSet_card_eq (pathGraph 2 □ cycleGraph n)
  rw [← hcard_eq]
  have hge := three_mul_div_four_le_card_cyclic hn (Or.inl rfl) hS
  split_ifs with hmod8
  · exact hge
  · rw [ceil_three_mul_add_one_div_four]
    by_contra hlt
    have hcard : S.card = 3 * n / 4 := by omega
    obtain ⟨_, _, _, hn_eq⟩ := typeOneBlockCount_lengths_and_four_eq hn hS hcard
    obtain ⟨t, ht⟩ := even_typeOneBlockCount_five hn hS hcard
    omega

/-- Combined exact formula for $\gamma_s(P_2 \mathbin{\square} C_n)$ across all `3 ≤ n`. -/
theorem secureDominationNumber_pathGraph_two_boxProd_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    secureDominationNumber (pathGraph 2 □ cycleGraph n) =
      if n = 3 then 2 else if n % 8 = 0 then 3 * n / 4 else ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  by_cases hn3 : n = 3
  · subst hn3; simp [secureDominationNumber_pathGraph_two_boxProd_cycleGraph_three]
  · simp only [hn3, ite_false]
    exact secureDominationNumber_pathGraph_two_boxProd_cycleGraph (by omega)

/-- Winter's four-term floor expression coincides with the formula for
$\gamma_s(P_2 \mathbin{\square} C_n)$ (`n ≥ 4`, and algebraically for all `n : ℕ`). -/
theorem winter_floor_formula_eq (n : ℕ) :
    (n + 7) / 8 + (n + 4) / 8 + (n + 2) / 4 + (n + 1) / 4 =
      if n % 8 = 0 then 3 * n / 4 else ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  rw [ceil_three_mul_add_one_div_four]
  obtain ⟨q, r, hq, hr⟩ : ∃ q r, n = 8 * q + r ∧ r < 8 :=
    ⟨n / 8, n % 8, (Nat.div_add_mod n 8).symm, Nat.mod_lt _ (by omega)⟩
  subst hq
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega

/-- The ceiling-bracket form of Winter's four-term expression printed in `arXiv:2103.01406v2`
(Section 5, line 389) disagrees with $\gamma_s(P_2 \mathbin{\square} C_n)$ at $n = 4$
(`2 + 1 + 2 + 2 = 7 ≠ 4`). -/
theorem winter_ceil_formula_ne_at_four :
    ⌈((4 : ℚ) + 7) / 8⌉₊ + ⌈((4 : ℚ) + 4) / 8⌉₊ + ⌈((4 : ℚ) + 2) / 4⌉₊ +
      ⌈((4 : ℚ) + 1) / 4⌉₊ ≠ secureDominationNumber (pathGraph 2 □ cycleGraph 4) := by
  have h4 : secureDominationNumber (pathGraph 2 □ cycleGraph 4) = 4 := by
    rw [secureDominationNumber_pathGraph_two_boxProd_cycleGraph (by omega),
      ite_eq_right (by omega : 4 % 8 ≠ 0), ceil_three_mul_add_one_div_four]
  have h1 : ⌈((4 : ℚ) + 7) / 8⌉₊ = 2 := by
    refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) ?_
    have : 1 < ⌈((4 : ℚ) + 7) / 8⌉₊ := Nat.lt_ceil.mpr (by norm_num)
    omega
  have h2 : ⌈((4 : ℚ) + 4) / 8⌉₊ = 1 := by
    rw [show ((4 : ℚ) + 4) / 8 = (1 : ℕ) by norm_num, Nat.ceil_natCast]
  have h3 : ⌈((4 : ℚ) + 2) / 4⌉₊ = 2 := by
    refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) ?_
    have : 1 < ⌈((4 : ℚ) + 2) / 4⌉₊ := Nat.lt_ceil.mpr (by norm_num)
    omega
  have h5 : ⌈((4 : ℚ) + 1) / 4⌉₊ = 2 := by
    refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) ?_
    have : 1 < ⌈((4 : ℚ) + 1) / 4⌉₊ := Nat.lt_ceil.mpr (by norm_num)
    omega
  omega

/-- Exact secure domination number of the Möbius ladder $M_{2n}$ (`mobiusLadder n`) for `3 ≤ n`:
`3n / 4` when $n \equiv 4 \pmod{8}$, and $\lceil (3n + 1) / 4 \rceil$ otherwise. -/
theorem secureDominationNumber_mobiusLadder {n : ℕ} (hn : 3 ≤ n) :
    secureDominationNumber (mobiusLadder n) =
      if n % 8 = 4 then 3 * n / 4 else ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  by_cases hn3 : n = 3
  · subst hn3
    rw [secureDominationNumber_mobiusLadder_three, ite_eq_right_iff.mpr (by decide),
      ceil_three_mul_add_one_div_four]
  · have hn4 : 4 ≤ n := by omega
    refine le_antisymm (secureDominationNumber_mobiusLadder_le n) ?_
    obtain ⟨S, hS, hcard_eq⟩ := exists_isSecureDominatingSet_card_eq (mobiusLadder n)
    rw [← hcard_eq]
    have hge := three_mul_div_four_le_card_cyclic hn4 (Or.inr rfl) hS
    split_ifs with hmod8
    · exact hge
    · rw [ceil_three_mul_add_one_div_four]
      by_contra hlt
      have hcard : S.card = 3 * n / 4 := by omega
      obtain ⟨_, _, _, hn_eq⟩ := mobius_typeOneBlockCount_lengths_and_four_eq hn4 hS hcard
      obtain ⟨t, ht⟩ := odd_typeOneBlockCount_five_mobiusLadder hn hS hcard
      omega

/-- Exact secure domination number of $M_{2n}$ in the `Fin (2 * n)` single-cycle plus diametral
chords presentation (`mobiusLadderCycle n`) for `3 ≤ n`. -/
theorem secureDominationNumber_mobiusLadderCycle {n : ℕ} (hn : 3 ≤ n) :
    secureDominationNumber (mobiusLadderCycle n) =
      if n % 8 = 4 then 3 * n / 4 else ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  rw [← Iso.secureDominationNumber_eq (mobiusLadderCycleIso (by omega)),
    secureDominationNumber_mobiusLadder hn]

end Papers.arxiv_2103_01406
