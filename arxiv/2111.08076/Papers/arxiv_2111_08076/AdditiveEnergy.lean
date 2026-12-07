module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel A. Espinosa-García, Amanda
   Montejano, Edgardo Roldán-Pensado, J. David Suárez, "Sidon-Ramsey and $B_{h}$-Ramsey
   numbers", arXiv:2111.08076, https://arxiv.org/abs/2111.08076. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import PaperLib.Combinatorics.Additive.SumsetSizes
public import PaperLib.NumberTheory.ExponentialSum.KonyaginBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Finset.Sym

import Papers.arxiv_2111_08076.Defs
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Energy, Iterated Sumsets, and Zero-Box Energy Bounds

This module formalizes under standard Lean axioms the difference-representation additive-energy
identities, Cilleruelo's additive-energy lower bound, iterated and distinct-summand sumset
cardinalities for $B_h$-sets using the canonical `Finset.diffRepCount` and
`Finset.restrictedSumset` carriers, and generalizations of the Rackham–Šarka zero-box
additive-energy upper bounds over finite difference sets and over the ambient group (`∑'`), all in
`namespace Papers.arxiv_2111_08076`.

## Main declarations

* `diffRepCount_zero`, `diffRepCount_neg`, `diffRepCount_eq_zero_of_notMem_sub`,
  `diffRepCount_le_card`, `diffRepCount_le_of_subset`, `sum_diffRepCount_sub`,
  `sum_diffRepCount_of_subset`, `sum_diffRepCount_mul_eq_addEnergy`, `summable_diffRepCount_mul`,
  `tsum_diffRepCount_mul`, `tsum_diffRepCount_mul_eq_addEnergy`,
  `card_sq_mul_card_sq_le_card_add_mul_sum_diffRepCount`, `card_sq_le_div_mul_sum_diffRepCount`,
  `card_sq_le_div_mul_tsum_diffRepCount`:
  difference representation properties of `Finset.diffRepCount`, finite-sum and ambient-group `tsum`
  equivalence with `Finset.addEnergy`, and Cilleruelo's additive-energy lower bound.
* `nsmul_eq_image_sym`, `mem_nsmul_iff_exists_sym`, `restrictedSumset_subset_nsmul`,
  `card_nsmul_eq_choose_of_isAddSidonOfOrder`,
  `card_pow_le_factorial_mul_card_nsmul_of_isAddSidonOfOrder`,
  `card_restrictedSumset_of_isAddSidonOfOrder`,
  `card_pow_sub_le_factorial_mul_card_restrictedSumset`: iterated sumsets $tA$ and
  distinct-summand sumsets `Finset.restrictedSumset t A` ($t \ast A$) for $B_h$-sets together with
  exact cardinality formulas and lower bounds.
* `zeroBox`, `diffRepCount_zeroBox_le`, `sum_diffRepCount_nsmul_mul_le`,
  `sum_diffRepCount_restrictedSumset_mul_le`, `sum_diffRepCount_nsmul_zeroBox_le`,
  `sum_diffRepCount_restrictedSumset_zeroBox_le`, `tsum_diffRepCount_nsmul_zeroBox_le`,
  `tsum_diffRepCount_restrictedSumset_zeroBox_le`: zero-based integer boxes
  $[0, i_1 - 1] \times \cdots \times [0, i_d - 1]$ and generalizations of the Rackham–Šarka
  additive-energy bounds for $B_h$-sets in both finite-sum and ambient-group `∑' z : Fin d → ℤ`
  forms.

## Source correspondence

In `elbueno3107.tex` (`arXiv:2111.08076v2`, Section 3):
* Lines 269–285 (Lemma 3): `Finset.diffRepCount` lemmas,
  `sum_diffRepCount_mul_eq_addEnergy`, `summable_diffRepCount_mul`, `tsum_diffRepCount_mul`,
  `tsum_diffRepCount_mul_eq_addEnergy`, `card_sq_mul_card_sq_le_card_add_mul_sum_diffRepCount`,
  `card_sq_le_div_mul_sum_diffRepCount`, `card_sq_le_div_mul_tsum_diffRepCount`.
* Lines 287–297 (Lemma 4): `Finset.restrictedSumset` bounds, `zeroBox`,
  `sum_diffRepCount_nsmul_mul_le`, `sum_diffRepCount_restrictedSumset_mul_le`,
  `sum_diffRepCount_nsmul_zeroBox_le`, `sum_diffRepCount_restrictedSumset_zeroBox_le`,
  `tsum_diffRepCount_nsmul_zeroBox_le`, `tsum_diffRepCount_restrictedSumset_zeroBox_le`.

## Formalization notes

None.
-/

public section

open Finset Function
open scoped Combinatorics.Additive Pointwise

namespace Papers.arxiv_2111_08076

/-! ### 1. Difference Representation Counts and Additive Energy -/

section DiffEnergy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The difference representation count of `0` in `X` equals `#X`. -/
@[scoped simp]
theorem diffRepCount_zero (X : Finset G) : X.diffRepCount 0 = #X := by
  rw [Finset.diffRepCount_def]
  refine Finset.card_nbij' (fun p ↦ p.1) (fun x ↦ (x, x)) (fun p hp ↦ ?_) (fun x hx ↦ ?_)
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_coe, mem_filter, mem_product] at hp; exact mem_coe.mpr hp.1.1
  · simp only [mem_coe, mem_filter, mem_product, sub_self, and_true]; exact ⟨hx, hx⟩
  · simp only [mem_coe, mem_filter, mem_product, sub_eq_zero] at hp; exact Prod.ext rfl hp.2

/-- Negating the difference preserves `Finset.diffRepCount`. -/
theorem diffRepCount_neg (X : Finset G) (g : G) : X.diffRepCount (-g) = X.diffRepCount g := by
  rw [Finset.diffRepCount_def, Finset.diffRepCount_def]
  refine Finset.card_nbij' Prod.swap Prod.swap (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · simp only [mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [← neg_sub, hp.2, neg_neg]⟩
  · simp only [mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [← neg_sub, hp.2]⟩

/-- Elements outside `X - X` have `X.diffRepCount g = 0`. -/
theorem diffRepCount_eq_zero_of_notMem_sub {X : Finset G} {g : G} (hg : g ∉ X - X) :
    X.diffRepCount g = 0 := by
  rw [Finset.diffRepCount_def, card_eq_zero, filter_eq_empty_iff]
  exact fun p hp hsub ↦ hg (hsub ▸ Finset.sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2)

/-- Every difference representation count of `X` is bounded above by `#X`. -/
theorem diffRepCount_le_card (X : Finset G) (g : G) : X.diffRepCount g ≤ #X := by
  rw [Finset.diffRepCount_def]
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_product] at hp; exact mem_coe.mpr hp.1.1
  · simp only [mem_coe, mem_filter] at hp hq
    exact Prod.ext hpq (sub_right_injective (hp.2.trans (hpq ▸ hq.2.symm)))

/-- Difference representation counts are monotone under inclusion of finite sets. -/
theorem diffRepCount_le_of_subset {X Y : Finset G} (hXY : X ⊆ Y) (g : G) :
    X.diffRepCount g ≤ Y.diffRepCount g := by
  rw [Finset.diffRepCount_def, Finset.diffRepCount_def]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.product_subset_product hXY hXY))

/-- Summing `X.diffRepCount g` over `X - X` equals `#X ^ 2`. -/
theorem sum_diffRepCount_sub (X : Finset G) : ∑ g ∈ X - X, X.diffRepCount g = #X ^ 2 := by
  simp_rw [Finset.diffRepCount_def]
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, card_product, sq]
  exact fun p hp ↦ Finset.sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2

/-- Summing `X.diffRepCount g` over any superset of `X - X` equals `#X ^ 2`. -/
theorem sum_diffRepCount_of_subset {X S : Finset G} (hXS : X - X ⊆ S) :
    ∑ g ∈ S, X.diffRepCount g = #X ^ 2 := by
  rw [← sum_diffRepCount_sub X]
  exact (Finset.sum_subset hXS fun g _ hg ↦ diffRepCount_eq_zero_of_notMem_sub hg).symm

/-- Rewriting the difference-representation inner product as a sum over `A ×ˢ A`. -/
theorem sum_diffRepCount_mul_eq_sum_prod (A B : Finset G) :
    ∑ g ∈ A - A, A.diffRepCount g * B.diffRepCount g =
      ∑ p ∈ A ×ˢ A, B.diffRepCount (p.1 - p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := A ×ˢ A) (t := A - A)
    (g := fun p : G × G ↦ p.1 - p.2)
    (fun p hp ↦ Finset.sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2)
    (Finset.diffRepCount B)]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.diffRepCount_def]

/-- The difference-representation inner product over `(A - A) ∩ (B - B)` equals `E[A, B]`. -/
theorem sum_diffRepCount_mul_eq_addEnergy (A B : Finset G) :
    ∑ g ∈ (A - A) ∩ (B - B), A.diffRepCount g * B.diffRepCount g = E[A, B] := by
  let Q := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun x ↦ x.1.1 - x.1.2 = x.2.1 - x.2.2
  have hQ_fib : ∀ g ∈ (A - A) ∩ (B - B),
      #{x ∈ Q | x.1.1 - x.1.2 = g} = A.diffRepCount g * B.diffRepCount g := by
    intro g _; rw [Finset.diffRepCount_def, Finset.diffRepCount_def, ← card_product]
    refine Finset.card_nbij' (fun x ↦ (x.1, x.2)) (fun y ↦ (y.1, y.2)) (fun x hx ↦ ?_)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · simp only [Q, mem_coe, mem_filter, mem_product] at hx ⊢
      exact ⟨⟨hx.1.1.1, hx.2⟩, ⟨hx.1.1.2, hx.1.2.symm.trans hx.2⟩⟩
    · simp only [Q, mem_coe, mem_product, mem_filter] at hy ⊢
      exact ⟨⟨⟨hy.1.1, hy.2.1⟩, hy.1.2.trans hy.2.2.symm⟩, hy.1.2⟩
  have hQ_sum : ∑ g ∈ (A - A) ∩ (B - B), A.diffRepCount g * B.diffRepCount g = #Q := by
    rw [← sum_congr rfl hQ_fib, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    intro x hx; have hxQ := mem_filter.mp hx; have hxP := mem_product.mp hxQ.1
    refine mem_inter.mpr ⟨Finset.sub_mem_sub (mem_product.mp hxP.1).1 (mem_product.mp hxP.1).2, ?_⟩
    rw [hxQ.2]; exact Finset.sub_mem_sub (mem_product.mp hxP.2).1 (mem_product.mp hxP.2).2
  rw [hQ_sum, Finset.addEnergy]
  refine Finset.card_nbij' (fun x ↦ (x.1, (x.2.2, x.2.1))) (fun x ↦ (x.1, (x.2.2, x.2.1)))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · simp only [Q, mem_coe, mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩,
      by simpa [add_comm] using sub_eq_sub_iff_add_eq_add.mp hx.2⟩
  · simp only [Q, mem_coe, mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩, sub_eq_sub_iff_add_eq_add.mpr (by rw [hx.2, add_comm])⟩

/-- The difference-representation inner product summed over `A - A` equals `E[A, B]`. -/
theorem sum_diffRepCount_mul_eq_addEnergy_left (A B : Finset G) :
    ∑ g ∈ A - A, A.diffRepCount g * B.diffRepCount g = E[A, B] := by
  rw [← sum_diffRepCount_mul_eq_addEnergy A B]
  refine (Finset.sum_subset inter_subset_left fun g _ hg ↦ ?_).symm
  simp [diffRepCount_eq_zero_of_notMem_sub (fun hgB ↦ hg (mem_inter.mpr ⟨‹_›, hgB⟩))]

/-- The difference-representation inner product summed over `B - B` equals `E[A, B]`. -/
theorem sum_diffRepCount_mul_eq_addEnergy_right (A B : Finset G) :
    ∑ g ∈ B - B, A.diffRepCount g * B.diffRepCount g = E[A, B] := by
  rw [← sum_diffRepCount_mul_eq_addEnergy A B]
  refine (Finset.sum_subset inter_subset_right fun g _ hg ↦ ?_).symm
  simp [diffRepCount_eq_zero_of_notMem_sub (fun hgA ↦ hg (mem_inter.mpr ⟨hgA, ‹_›⟩))]

/-- The real-valued difference-representation product `g ↦ d_A(g) * d_B(g)` has finite support
contained in `A - A` and is therefore unconditionally summable over the ambient group `G`. -/
theorem summable_diffRepCount_mul (A B : Finset G) :
    Summable fun g : G ↦ (A.diffRepCount g : ℝ) * (B.diffRepCount g : ℝ) :=
  summable_of_ne_finset_zero (s := A - A) fun g hg ↦ by
    simp [diffRepCount_eq_zero_of_notMem_sub hg]

/-- The ambient-group series `∑' g : G, d_A(g) * d_B(g)` coincides with the finite sum over
`A - A`. -/
theorem tsum_diffRepCount_mul (A B : Finset G) :
    (∑' g : G, (A.diffRepCount g : ℝ) * (B.diffRepCount g : ℝ)) =
      ∑ g ∈ A - A, (A.diffRepCount g : ℝ) * (B.diffRepCount g : ℝ) :=
  tsum_eq_sum fun g hg ↦ by simp [diffRepCount_eq_zero_of_notMem_sub hg]

/-- The ambient-group series `∑' g : G, d_A(g) * d_B(g)` equals the additive energy
`(E[A, B] : ℝ)`. -/
theorem tsum_diffRepCount_mul_eq_addEnergy (A B : Finset G) :
    (∑' g : G, (A.diffRepCount g : ℝ) * (B.diffRepCount g : ℝ)) = (E[A, B] : ℝ) := by
  rw [tsum_diffRepCount_mul]
  exact_mod_cast sum_diffRepCount_mul_eq_addEnergy_left A B

/-- Cleared-denominator natural-number form of the additive-energy inequality:
`(#A) ^ 2 * (#B) ^ 2 ≤ #(A + B) * ∑ g ∈ A - A, A.diffRepCount g * B.diffRepCount g`. -/
theorem card_sq_mul_card_sq_le_card_add_mul_sum_diffRepCount (A B : Finset G) :
    (#A) ^ 2 * (#B) ^ 2 ≤ #(A + B) * ∑ g ∈ A - A, A.diffRepCount g * B.diffRepCount g := by
  rw [sum_diffRepCount_mul_eq_addEnergy_left]; exact Finset.le_card_add_mul_addEnergy A B

/-- Real division form of the additive-energy inequality over `A - A` for nonempty `B`:
`(#A : ℝ) ^ 2 ≤ (#(A + B) : ℝ) / (#B : ℝ) ^ 2 * ∑ g ∈ A - A, d_A(g) * d_B(g)`. -/
theorem card_sq_le_div_mul_sum_diffRepCount {A B : Finset G} (hB : B.Nonempty) :
    (#A : ℝ) ^ 2 ≤
      (#(A + B) : ℝ) / (#B : ℝ) ^ 2 *
        ∑ g ∈ A - A, (A.diffRepCount g : ℝ) * (B.diffRepCount g : ℝ) := by
  have hB_pos : (0 : ℝ) < (#B : ℝ) ^ 2 := by positivity [hB.card_pos]
  have hnat : ((#A) ^ 2 * (#B) ^ 2 : ℝ) ≤
      (#(A + B) : ℝ) * ∑ g ∈ A - A, (A.diffRepCount g : ℝ) * (B.diffRepCount g : ℝ) := by
    exact_mod_cast card_sq_mul_card_sq_le_card_add_mul_sum_diffRepCount A B
  rw [div_mul_eq_mul_div, le_div_iff₀ hB_pos]; exact hnat

/-- Ambient-group `tsum` form of Cilleruelo's additive-energy inequality for nonempty `B`:
`(#A : ℝ) ^ 2 ≤ (#(A + B) : ℝ) / (#B : ℝ) ^ 2 * ∑' g : G, d_A(g) * d_B(g)`. -/
theorem card_sq_le_div_mul_tsum_diffRepCount {A B : Finset G} (hB : B.Nonempty) :
    (#A : ℝ) ^ 2 ≤
      (#(A + B) : ℝ) / (#B : ℝ) ^ 2 *
        ∑' g : G, (A.diffRepCount g : ℝ) * (B.diffRepCount g : ℝ) := by
  rw [tsum_diffRepCount_mul]
  exact card_sq_le_div_mul_sum_diffRepCount hB

end DiffEnergy

/-! ### 2. Iterated Sumsets, Distinct Sumsets, Zero-Based Boxes, and Energy Bounds -/

section SumsetsAndSym

variable {α : Type*} [DecidableEq α]

private def tupleToSymLocal (t : ℕ) (a : Fin t → α) : Sym α t := ⟨↑(List.ofFn a), by simp⟩

/-- Cardinality of `A.sym t` via stars and bars: `#(A.sym t) = (#A + t - 1).choose t`. -/
theorem card_sym (A : Finset α) (t : ℕ) : #(A.sym t) = (#A + t - 1).choose t := by
  have hbij : Fintype.card (Sym A t) = #(A.sym t) := by
    rw [← Finset.card_univ]
    refine Finset.card_nbij (fun m : Sym A t ↦ m.map Subtype.val) (fun m _ ↦ ?_)
      (fun _ _ _ _ h ↦ Sym.map_injective Subtype.val_injective t h) fun m hm ↦ ?_
    · rw [mem_coe, mem_sym_iff]
      exact fun x hx ↦ let ⟨y, _, hy⟩ := Sym.mem_map.mp hx; hy ▸ y.2
    · rw [mem_coe, mem_sym_iff] at hm
      refine ⟨Sym.map (fun ⟨x, hx⟩ ↦ ⟨x, hm x hx⟩) m.attach, mem_coe.mpr (mem_univ _), ?_⟩
      simp only [Sym.map_map, Function.comp_apply]
      exact (Sym.map_congr fun _ _ ↦ rfl).trans m.attach_map_coe
  rw [← hbij, Sym.card_sym_eq_choose, Fintype.card_coe]

/-- Upper bound `#(A.sym t) ≤ #A ^ t` for every finite set `A` and `t : ℕ`. -/
theorem card_sym_le_card_pow (A : Finset α) (t : ℕ) : #(A.sym t) ≤ #A ^ t := by
  rw [← Fintype.card_piFinset_const A t]
  refine Finset.card_le_card_of_surjOn (tupleToSymLocal t) fun m hm ↦ ?_
  obtain ⟨a, rfl⟩ := Sym.ofFn_surjective m
  exact ⟨a, mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦
    mem_sym_iff.mp hm (a i) (Sym.mem_ofFn.mpr ⟨i, rfl⟩)),
    Sym.coe_injective (by simp [tupleToSymLocal])⟩

end SumsetsAndSym

section OrderMono

/-- Every $B_h[g]$ set with `1 ≤ g` is also a $B_t[g]$ set for all `t ≤ h`. -/
theorem isAddSidonOfOrder_of_le {G : Type*} [AddCommMonoid G] {S : Set G} {t h g : ℕ}
    (hth : t ≤ h) (hg : 1 ≤ g) (hS : Set.IsAddSidonOfOrder S h g) :
    Set.IsAddSidonOfOrder S t g := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact Set.isAddSidonOfOrder_zero hg
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hth
    induction k with
    | zero => simpa using hS
    | succ k ih => exact ih (Nat.le_add_right t k) (hS.of_succ (by omega))

end OrderMono

section IteratedAndRestrictedSumsets

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- The iterated sumset `t • A` equals the image of `A.sym t` under multiset summation. -/
theorem nsmul_eq_image_sym (t : ℕ) (A : Finset G) :
    t • A = (A.sym t).image (fun m : Sym G t ↦ (m : Multiset G).sum) := by
  induction t with
  | zero => rw [zero_nsmul, sym_zero, image_singleton]; rfl
  | succ t ih =>
    rw [succ_nsmul, ih]; ext x; simp only [mem_add, mem_image, mem_sym_iff]
    constructor
    · rintro ⟨u, ⟨m, hm, rfl⟩, a, ha, rfl⟩
      exact ⟨a ::ₛ m, fun b hb ↦ (Sym.mem_cons.mp hb).elim (· ▸ ha) (hm b),
        by simp [Sym.coe_cons, add_comm]⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨a, m', rfl⟩ := m.exists_eq_cons_of_succ
      exact ⟨(m' : Multiset G).sum, ⟨m', fun b hb ↦ hm b (Sym.mem_cons_of_mem hb), rfl⟩,
        a, hm a (Sym.mem_cons_self a m'), by simp [Sym.coe_cons, add_comm]⟩

/-- Membership characterization for iterated sumsets `t • A` in terms of `A.sym t`. -/
theorem mem_nsmul_iff_exists_sym {t : ℕ} {A : Finset G} {x : G} :
    x ∈ t • A ↔ ∃ m ∈ A.sym t, (m : Multiset G).sum = x := by rw [nsmul_eq_image_sym, mem_image]

/-- Every distinct-summand `t`-fold sumset `A.restrictedSumset t` is contained in `(t : ℕ) • A`. -/
theorem restrictedSumset_subset_nsmul (t : ℕ+) (A : Finset G) :
    A.restrictedSumset t ⊆ (t : ℕ) • A := by
  intro x hx
  rw [Finset.restrictedSumset_eq_image_sum, Finset.mem_image] at hx
  obtain ⟨S, hS, rfl⟩ := hx
  obtain ⟨hSA, hScard⟩ := Finset.mem_powersetCard.mp hS
  let m : Sym G (t : ℕ) := ⟨S.val, hScard⟩
  refine mem_nsmul_iff_exists_sym.mpr ⟨m, mem_sym_iff.mpr fun a ha ↦ hSA (mem_val.mp ha), ?_⟩
  change S.val.sum = ∑ x ∈ S, x
  rw [← Multiset.map_id' S.val]
  exact Finset.sum_eq_multiset_sum S (fun x ↦ x)

/-- When `A` is a $B_h$-set and `t ≤ h`, multiset summation is injective on `A.sym t`. -/
theorem injOn_sym_sum_of_isAddSidonOfOrder {A : Finset G} {t h : ℕ} (hth : t ≤ h)
    (hA : Set.IsAddSidonOfOrder (A : Set G) h 1) :
    (A.sym t : Set (Sym G t)).InjOn (fun m : Sym G t ↦ (m : Multiset G).sum) := by
  have hAt := isAddSidonOfOrder_of_le hth (le_refl 1) hA
  intro m₁ hm₁ m₂ hm₂ hsum; by_contra hne
  have hcard : ({m₁, m₂} : Finset (Sym G t)).card ≤ 1 := by
    refine hAt (m₁ : Multiset G).sum {m₁, m₂} fun m hm ↦ ?_
    rcases mem_insert.mp hm with rfl | hm'
    · exact ⟨fun a ha ↦ mem_coe.mpr (mem_sym_iff.mp hm₁ a ha), rfl⟩
    · rw [mem_singleton.mp hm']; exact ⟨fun a ha ↦ mem_coe.mpr (mem_sym_iff.mp hm₂ a ha), hsum.symm⟩
  have h2 : ({m₁, m₂} : Finset (Sym G t)).card = 2 := card_pair hne; omega

/-- Exact cardinality `#(t • A) = (#A + t - 1).choose t` when `A` is a $B_h$-set and `t ≤ h`. -/
theorem card_nsmul_eq_choose_of_isAddSidonOfOrder {A : Finset G} {t h : ℕ} (hth : t ≤ h)
    (hA : Set.IsAddSidonOfOrder (A : Set G) h 1) : #(t • A) = (#A + t - 1).choose t := by
  rw [nsmul_eq_image_sym,
    Finset.card_image_of_injOn (injOn_sym_sum_of_isAddSidonOfOrder hth hA), card_sym]

/-- Lower bound `#A ^ t ≤ t! * #(t • A)` when `A` is a $B_h$-set and `t ≤ h`. -/
theorem card_pow_le_factorial_mul_card_nsmul_of_isAddSidonOfOrder {A : Finset G} {t h : ℕ}
    (hth : t ≤ h) (hA : Set.IsAddSidonOfOrder (A : Set G) h 1) :
    #A ^ t ≤ t.factorial * #(t • A) := by
  rw [card_nsmul_eq_choose_of_isAddSidonOfOrder hth hA, ← Nat.descFactorial_eq_factorial_mul_choose]
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rcases eq_or_ne #A 0 with h0 | hA0
  · rw [h0, zero_pow ht0]; exact Nat.zero_le _
  · rw [(by simp : #A ^ t = ∏ _i ∈ Finset.range t, #A), Nat.descFactorial_eq_prod_range]
    exact Finset.prod_le_prod fun i hi ↦ by rw [Finset.mem_range] at hi; omega

omit [DecidableEq G] in
/-- When `A` is a $B_h$-set and `t ≤ h`, `S ↦ ∑ x ∈ S, x` is injective on `A.powersetCard t`. -/
theorem injOn_sum_powersetCard_of_isAddSidonOfOrder {A : Finset G} {t h : ℕ} (hth : t ≤ h)
    (hA : Set.IsAddSidonOfOrder (A : Set G) h 1) :
    (A.powersetCard t : Set (Finset G)).InjOn (fun S ↦ ∑ x ∈ S, x) := by
  classical
  have hinj := injOn_sym_sum_of_isAddSidonOfOrder hth hA
  intro S₁ hS₁ S₂ hS₂ hsum
  have hS₁' := mem_powersetCard.mp (mem_coe.mp hS₁)
  have hS₂' := mem_powersetCard.mp (mem_coe.mp hS₂)
  let m₁ : Sym G t := ⟨S₁.val, hS₁'.2⟩; let m₂ : Sym G t := ⟨S₂.val, hS₂'.2⟩
  have hm₁ : m₁ ∈ A.sym t := mem_sym_iff.mpr fun a ha ↦ hS₁'.1 (mem_val.mp ha)
  have hm₂ : m₂ ∈ A.sym t := mem_sym_iff.mpr fun a ha ↦ hS₂'.1 (mem_val.mp ha)
  have hsum' : (m₁ : Multiset G).sum = (m₂ : Multiset G).sum := by
    change S₁.val.sum = S₂.val.sum
    rw [← Multiset.map_id' S₁.val, ← Multiset.map_id' S₂.val]
    exact (Finset.sum_eq_multiset_sum S₁ (fun x ↦ x)).symm.trans
      (hsum.trans (Finset.sum_eq_multiset_sum S₂ (fun x ↦ x)))
  exact Finset.val_injective
    (congrArg Sym.toMultiset (hinj (mem_coe.mpr hm₁) (mem_coe.mpr hm₂) hsum'))

/-- Exact cardinality `#(A.restrictedSumset t) = (#A).choose t` when `A` is a $B_h$-set and
`(t : ℕ) ≤ h`. -/
theorem card_restrictedSumset_of_isAddSidonOfOrder {A : Finset G} {t : ℕ+} {h : ℕ}
    (hth : (t : ℕ) ≤ h) (hA : Set.IsAddSidonOfOrder (A : Set G) h 1) :
    #(A.restrictedSumset t) = (#A).choose t := by
  rw [Finset.restrictedSumset_eq_image_sum,
    Finset.card_image_of_injOn (injOn_sum_powersetCard_of_isAddSidonOfOrder hth hA),
    Finset.card_powersetCard]

private lemma pow_sub_le_descFactorial_real (m t : ℕ) :
    (m : ℝ) ^ t - ((t * (t - 1) : ℕ) : ℝ) / 2 * (m : ℝ) ^ (t - 1) ≤ (m.descFactorial t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0; · simp
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    by_cases hmt : m < t + 1
    · have htri : (t : ℝ) ≤ ((t + 1) * t : ℕ) / (2 : ℝ) := by
        have h2 : ((2 * t : ℕ) : ℝ) ≤ (((t + 1) * t : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : 2 * t ≤ (t + 1) * t)
        push_cast at h2 ⊢; linarith
      have hpow_le : (m : ℝ) ^ (t + 1) ≤ (((t + 1) * t : ℕ) : ℝ) / 2 * (m : ℝ) ^ t := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right
          ((by exact_mod_cast Nat.le_of_lt_succ hmt : (m : ℝ) ≤ t).trans htri) (by positivity)
      simpa [Nat.add_sub_cancel] using
        (sub_nonpos.mpr hpow_le).trans (by positivity : (0 : ℝ) ≤ (m.descFactorial (t + 1) : ℝ))
    · have hm_ge : t + 1 ≤ m := Nat.le_of_not_lt hmt
      have hdesc : ((m.descFactorial (t + 1) : ℕ) : ℝ) =
          ((m : ℝ) - (t : ℝ)) * (m.descFactorial t : ℝ) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hm_ge)]
      have hexp : (m : ℝ) ^ t = (m : ℝ) * (m : ℝ) ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
      have htri_eq : (t : ℝ) + ((t * (t - 1) : ℕ) : ℝ) / 2 = (((t + 1) * t : ℕ) : ℝ) / 2 := by
        have hnat : 2 * t + t * (t - 1) = (t + 1) * t := by
          cases t with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; ring
        have h2 : ((2 * t + t * (t - 1) : ℕ) : ℝ) = (((t + 1) * t : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at h2 ⊢; linarith
      rw [hdesc, Nat.add_sub_cancel]
      calc
        (m : ℝ) ^ (t + 1) - (((t + 1) * t : ℕ) : ℝ) / 2 * (m : ℝ) ^ t
            ≤ (m : ℝ) ^ (t + 1) - (((t + 1) * t : ℕ) : ℝ) / 2 * (m : ℝ) ^ t +
                (t : ℝ) * (((t * (t - 1) : ℕ) : ℝ) / 2 * (m : ℝ) ^ (t - 1)) :=
              le_add_of_nonneg_right (by positivity)
        _ = ((m : ℝ) - (t : ℝ)) *
              ((m : ℝ) ^ t - ((t * (t - 1) : ℕ) : ℝ) / 2 * (m : ℝ) ^ (t - 1)) := by
              rw [← htri_eq, pow_succ' (m : ℝ) t, hexp]; ring
        _ ≤ ((m : ℝ) - (t : ℝ)) * (m.descFactorial t : ℝ) :=
              mul_le_mul_of_nonneg_left ih (by
                have : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt hm_ge
                linarith)

/-- Lower bound `(#A : ℝ) ^ (t : ℕ) - ((t * (t - 1) : ℕ) : ℝ) / 2 * (#A : ℝ) ^ ((t : ℕ) - 1) ≤
((t : ℕ)! : ℝ) * (#(A.restrictedSumset t) : ℝ)` when `A` is a $B_h$-set and `(t : ℕ) ≤ h`. -/
theorem card_pow_sub_le_factorial_mul_card_restrictedSumset {A : Finset G} {t : ℕ+} {h : ℕ}
    (hth : (t : ℕ) ≤ h) (hA : Set.IsAddSidonOfOrder (A : Set G) h 1) :
    (#A : ℝ) ^ (t : ℕ) - (((t : ℕ) * ((t : ℕ) - 1) : ℕ) : ℝ) / 2 * (#A : ℝ) ^ ((t : ℕ) - 1) ≤
      ((t : ℕ).factorial : ℝ) * (#(A.restrictedSumset t) : ℝ) := by
  rw [card_restrictedSumset_of_isAddSidonOfOrder hth hA]
  have hcast : ((#A).descFactorial t : ℝ) = ((t : ℕ).factorial : ℝ) * ((#A).choose t : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose #A t
  rw [← hcast]; exact pow_sub_le_descFactorial_real #A t

end IteratedAndRestrictedSumsets

section ZeroBoxEnergy

/-- The zero-based `d`-dimensional box `[0, i_0 - 1] × ⋯ × [0, i_{d-1} - 1] ⊆ ℤ^d`. -/
def zeroBox {d : ℕ} (i : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Ico 0 (i j : ℤ)

theorem zeroBox_def {d : ℕ} (i : Fin d → ℕ) :
    zeroBox i = Fintype.piFinset fun j ↦ Finset.Ico 0 (i j : ℤ) := by rfl

@[simp, grind =]
theorem mem_zeroBox {d : ℕ} {i : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ zeroBox i ↔ ∀ j, 0 ≤ x j ∧ x j < i j := by simp [zeroBox_def, Fintype.mem_piFinset]

@[simp]
theorem card_zeroBox {d : ℕ} (i : Fin d → ℕ) : #(zeroBox i) = ∏ j, i j := by
  rw [zeroBox_def, Fintype.card_piFinset]; simp

theorem zeroBox_nonempty_iff {d : ℕ} {i : Fin d → ℕ} :
    (zeroBox i).Nonempty ↔ ∀ j, 1 ≤ i j := by
  refine ⟨fun ⟨x, hx⟩ j ↦ by have := mem_zeroBox.mp hx j; omega,
    fun hi ↦ ⟨0, mem_zeroBox.mpr fun j ↦ ⟨le_refl 0, by change (0 : ℤ) < i j; exact_mod_cast hi j⟩⟩⟩

/-- Every difference vector has at most `∏ j, i j` representations in `zeroBox i`. -/
theorem diffRepCount_zeroBox_le {d : ℕ} (i : Fin d → ℕ) (z : Fin d → ℤ) :
    (zeroBox i).diffRepCount z ≤ ∏ j, i j :=
  (diffRepCount_le_card (zeroBox i) z).trans_eq (card_zeroBox i)

private lemma disjoint_multiset_le_of_add_eq_add {G : Type*} {m₁ m₂ m₁' m₂' : Multiset G}
    (hcard : m₁.card = m₁'.card) (hdisj : Disjoint m₁ m₂)
    (heq : m₁ + m₂' = m₁' + m₂) : m₁ = m₁' := by
  classical
  refine Multiset.eq_of_le_of_card_le ?_ hcard.ge
  rw [Multiset.le_iff_count]; intro a
  by_cases ha : a ∈ m₁
  · have hcount0 : m₂.count a = 0 := Multiset.count_eq_zero.mpr (Multiset.disjoint_left.mp hdisj ha)
    have hc := congrArg (Multiset.count a) heq
    simp only [Multiset.count_add, hcount0, add_zero] at hc; omega
  · simp [Multiset.count_eq_zero.mpr ha]

section GroupEnergyBounds

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- General additive-group form of the even-order additive-energy bound: if `1 ≤ t` and `A` is
a $B_{2t}$-set, then
`∑ z ∈ (t • A) - (t • A), d_{tA}(z) d_B(z) ≤ #B ^ 2 + #B * #A ^ (2 * t - 1)`. -/
theorem sum_diffRepCount_nsmul_mul_le {t : ℕ} (ht : 1 ≤ t) {A B : Finset G}
    (hA : Set.IsAddSidonOfOrder (A : Set G) (2 * t) 1) :
    ∑ z ∈ (t • A) - (t • A), (t • A).diffRepCount z * B.diffRepCount z ≤
      #B ^ 2 + #B * #A ^ (2 * t - 1) := by
  classical
  have hA_add : Set.IsAddSidonOfOrder (A : Set G) (t + t) 1 := by simpa [two_mul] using hA
  have hmem : ∀ u ∈ t • A, ∃ m ∈ A.sym t, (m : Multiset G).sum = u :=
    fun u hu ↦ mem_nsmul_iff_exists_sym.mp hu
  let m : G → Sym G t := fun u ↦ if hu : u ∈ t • A then Classical.choose (hmem u hu) else
    Sym.replicate t 0
  have hm_spec : ∀ {u}, u ∈ t • A → m u ∈ A.sym t ∧ ((m u : Sym G t) : Multiset G).sum = u :=
    fun {u} hu ↦ by have : m u = Classical.choose (hmem u hu) := by dsimp only [m]; split_ifs; rfl
                    rw [this]; exact Classical.choose_spec (hmem u hu)
  let P := (t • A) ×ˢ (t • A)
  let P_disj := P.filter fun p ↦ Disjoint (m p.1 : Multiset G) (m p.2 : Multiset G)
  let P_over := P.filter fun p ↦ ¬ Disjoint (m p.1 : Multiset G) (m p.2 : Multiset G)
  have hpart : ∑ p ∈ P, B.diffRepCount (p.1 - p.2) =
      (∑ p ∈ P_disj, B.diffRepCount (p.1 - p.2)) + ∑ p ∈ P_over, B.diffRepCount (p.1 - p.2) :=
    (Finset.sum_filter_add_sum_filter_not P _ _).symm
  have hinj_disj : (P_disj : Set (G × G)).InjOn (fun p ↦ p.1 - p.2) := by
    intro p hp q hq hdiff
    simp only [P_disj, P, mem_coe, mem_filter, mem_product] at hp hq
    have hp1 := hm_spec hp.1.1; have hp2 := hm_spec hp.1.2
    have hq1 := hm_spec hq.1.1; have hq2 := hm_spec hq.1.2
    have hsum_eq :
        (((m p.1).append (m q.2) : Sym G (t + t)) : Multiset G).sum =
          (((m q.1).append (m p.2) : Sym G (t + t)) : Multiset G).sum := by
      simp only [Sym.coe_append, Multiset.sum_add, hp1.2, hp2.2, hq1.2, hq2.2]
      exact sub_eq_sub_iff_add_eq_add.mp hdiff
    have hsym_mem : ∀ {x y : G}, x ∈ t • A → y ∈ t • A →
        ∀ a ∈ (m x).append (m y), a ∈ (A : Set G) := fun hx hy a ha ↦ by
      rw [← Sym.mem_coe, Sym.coe_append, Multiset.mem_add] at ha
      exact mem_coe.mpr (ha.elim (fun h ↦ mem_sym_iff.mp (hm_spec hx).1 a (Sym.mem_coe.mp h))
        (fun h ↦ mem_sym_iff.mp (hm_spec hy).1 a (Sym.mem_coe.mp h)))
    have happ_eq : (m p.1).append (m q.2) = (m q.1).append (m p.2) := by
      by_contra hne
      have hcard_1 : ({(m p.1).append (m q.2), (m q.1).append (m p.2)} :
          Finset (Sym G (t + t))).card ≤ 1 := by
        refine hA_add (((m p.1).append (m q.2) : Sym G (t + t)) : Multiset G).sum _ fun s hs ↦ ?_
        rcases mem_insert.mp hs with rfl | hs'
        · exact ⟨hsym_mem hp.1.1 hq.1.2, rfl⟩
        · rw [mem_singleton.mp hs']; exact ⟨hsym_mem hq.1.1 hp.1.2, hsum_eq.symm⟩
      have h2 : ({(m p.1).append (m q.2), (m q.1).append (m p.2)} :
          Finset (Sym G (t + t))).card = 2 := card_pair hne
      omega
    have hm1_eq := disjoint_multiset_le_of_add_eq_add
      (((m p.1).card_coe).trans (m q.1).card_coe.symm) hp.2
      (by simpa [Sym.coe_append] using congrArg Sym.toMultiset happ_eq)
    have hp1_eq : p.1 = q.1 := by rw [← hp1.2, ← hq1.2, hm1_eq]
    exact Prod.ext hp1_eq (sub_right_injective (hdiff.trans (hp1_eq ▸ rfl)))
  have hdisj_bound : ∑ p ∈ P_disj, B.diffRepCount (p.1 - p.2) ≤ #B ^ 2 := by
    rw [(Finset.sum_image (fun p hp q hq h ↦ hinj_disj hp hq h)).symm]
    exact (Finset.sum_le_sum_of_subset subset_union_left).trans_eq
      (sum_diffRepCount_of_subset subset_union_right)
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  let f : G × Sym G t' × Sym G t' → G × G := fun x ↦
    (((Sym.cons x.1 x.2.1 : Sym G (t' + 1)) : Multiset G).sum,
     ((Sym.cons x.1 x.2.2 : Sym G (t' + 1)) : Multiset G).sum)
  have hP_over_sub : P_over ⊆ (A ×ˢ A.sym t' ×ˢ A.sym t').image f := by
    intro p hp; simp only [P_over, P, mem_filter, mem_product] at hp
    obtain ⟨a, ha1, ha2⟩ : ∃ a, a ∈ (m p.1 : Multiset G) ∧ a ∈ (m p.2 : Multiset G) := by
      simpa [Multiset.disjoint_left, not_forall] using hp.2
    have ha1' : a ∈ m p.1 := Sym.mem_coe.mp ha1; have ha2' : a ∈ m p.2 := Sym.mem_coe.mp ha2
    have hm_erase {u : G} (hu : u ∈ (t' + 1) • A) (hau : a ∈ m u) :
        (m u).erase a hau ∈ A.sym t' := mem_sym_iff.mpr fun b hb ↦ mem_sym_iff.mp (hm_spec hu).1 b
      (Sym.mem_coe.mpr (Multiset.mem_of_mem_erase (Sym.mem_coe.mp hb)))
    refine mem_image.mpr ⟨(a, (m p.1).erase a ha1', (m p.2).erase a ha2'),
      mem_product.mpr ⟨mem_sym_iff.mp (hm_spec hp.1.1).1 a ha1',
        mem_product.mpr ⟨hm_erase hp.1.1 ha1', hm_erase hp.1.2 ha2'⟩⟩, ?_⟩
    ext <;> dsimp only [f]
    · rw [Sym.cons_erase ha1', (hm_spec hp.1.1).2]
    · rw [Sym.cons_erase ha2', (hm_spec hp.1.2).2]
  have hP_over_card : #P_over ≤ #A ^ (2 * (t' + 1) - 1) := by
    calc #P_over ≤ #((A ×ˢ A.sym t' ×ˢ A.sym t').image f) := Finset.card_le_card hP_over_sub
      _ ≤ #(A ×ˢ A.sym t' ×ˢ A.sym t') := Finset.card_image_le
      _ ≤ #A * (#A ^ t' * #A ^ t') := by
          simp only [card_product]; gcongr <;> exact card_sym_le_card_pow A t'
      _ = #A ^ (2 * (t' + 1) - 1) := by
          rw [(by omega : 2 * (t' + 1) - 1 = 1 + (t' + t')), pow_add, pow_one, pow_add]
  have hover_bound : ∑ p ∈ P_over, B.diffRepCount (p.1 - p.2) ≤ #B * #A ^ (2 * (t' + 1) - 1) :=
    (Finset.sum_le_sum fun p _ ↦ diffRepCount_le_card B _).trans
      (by simpa [mul_comm] using Nat.mul_le_mul_right #B hP_over_card)
  rw [sum_diffRepCount_mul_eq_sum_prod, hpart]
  exact Nat.add_le_add hdisj_bound hover_bound

/-- Cleared-denominator natural-number form of the odd-order additive-energy bound: if `t : ℕ+`
and `A` is a $B_{2t - 1}$-set, then
`t * ∑ z ∈ (A.restrictedSumset t) - (A.restrictedSumset t), d_{t * A}(z) d_B(z) ≤
#A * #B ^ 2 + t * (#B * #A ^ (2 * t - 1))`. -/
theorem mul_sum_diffRepCount_restrictedSumset_mul_le (t : ℕ+) {A B : Finset G}
    (hA : Set.IsAddSidonOfOrder (A : Set G) (2 * (t : ℕ) - 1) 1) :
    (t : ℕ) * ∑ z ∈ (A.restrictedSumset t) - (A.restrictedSumset t),
        (A.restrictedSumset t).diffRepCount z * B.diffRepCount z ≤
      #A * #B ^ 2 + (t : ℕ) * (#B * #A ^ (2 * (t : ℕ) - 1)) := by
  classical
  have ht : 1 ≤ (t : ℕ) := t.pos
  have hmem : ∀ u ∈ A.restrictedSumset t, ∃ S ∈ A.powersetCard (t : ℕ), ∑ a ∈ S, a = u := by
    intro u hu; rwa [Finset.restrictedSumset_eq_image_sum, Finset.mem_image] at hu
  let U : G → Finset G := fun u ↦ if hu : u ∈ A.restrictedSumset t then
    Classical.choose (hmem u hu) else ∅
  have hU_spec : ∀ {u}, u ∈ A.restrictedSumset t →
      U u ∈ A.powersetCard (t : ℕ) ∧ ∑ a ∈ U u, a = u :=
    fun {u} hu ↦ by have : U u = Classical.choose (hmem u hu) := by dsimp only [U]; split_ifs; rfl
                    rw [this]; exact Classical.choose_spec (hmem u hu)
  let P := (A.restrictedSumset t) ×ˢ (A.restrictedSumset t)
  let P_disj := P.filter fun p ↦ Disjoint (U p.1) (U p.2)
  let P_over := P.filter fun p ↦ ¬ Disjoint (U p.1) (U p.2)
  have hpart : ∑ p ∈ P, B.diffRepCount (p.1 - p.2) =
      (∑ p ∈ P_disj, B.diffRepCount (p.1 - p.2)) + ∑ p ∈ P_over, B.diffRepCount (p.1 - p.2) :=
    (Finset.sum_filter_add_sum_filter_not P _ _).symm
  have hfiber_bound : ∀ z : G, (t : ℕ) * #{p ∈ P_disj | p.1 - p.2 = z} ≤ #A := by
    intro z; let Fz := P_disj.filter fun p ↦ p.1 - p.2 = z
    have hcard_Tz : #(Fz.sigma fun p ↦ U p.2) = (t : ℕ) * #Fz := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun p hp ↦ (mem_powersetCard.mp (hU_spec
        (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).1).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hcard_Tz]
    refine Finset.card_le_card_of_injOn Sigma.snd (fun ⟨p, x⟩ hpx ↦ ?_)
      (fun ⟨p, x⟩ hpx ⟨q, y⟩ hqy hxy ↦ ?_)
    · rw [mem_coe, Finset.mem_sigma] at hpx
      have hp' := mem_filter.mp (mem_filter.mp hpx.1).1
      exact mem_coe.mpr ((mem_powersetCard.mp (hU_spec (mem_product.mp hp'.1).2).1).1 hpx.2)
    · dsimp only at hxy; subst hxy; rw [mem_coe, Finset.mem_sigma] at hpx hqy
      have hpF := mem_filter.mp hpx.1; have hqF := mem_filter.mp hqy.1
      have hpD := mem_filter.mp hpF.1; have hqD := mem_filter.mp hqF.1
      have hp1 := hU_spec (mem_product.mp hpD.1).1; have hp2 := hU_spec (mem_product.mp hpD.1).2
      have hq1 := hU_spec (mem_product.mp hqD.1).1; have hq2 := hU_spec (mem_product.mp hqD.1).2
      have hp2_sum := (Finset.add_sum_erase (U p.2) (fun a ↦ a) hpx.2).trans hp2.2
      have hq2_sum := (Finset.add_sum_erase (U q.2) (fun a ↦ a) hqy.2).trans hq2.2
      have hcancel_sum : (∑ a ∈ U p.1, a) + (∑ a ∈ (U q.2).erase x, a) =
          (∑ a ∈ U q.1, a) + (∑ a ∈ (U p.2).erase x, a) := by
        rw [hp1.2, hq1.2]; refine add_left_cancel (a := x) ?_
        calc x + (p.1 + ∑ a ∈ (U q.2).erase x, a) = p.1 + (x + ∑ a ∈ (U q.2).erase x, a) := by abel
          _ = p.1 + q.2 := congrArg (p.1 + ·) hq2_sum
          _ = q.1 + p.2 := sub_eq_sub_iff_add_eq_add.mp (hpF.2.trans hqF.2.symm)
          _ = q.1 + (x + ∑ a ∈ (U p.2).erase x, a) := congrArg (q.1 + ·) hp2_sum.symm
          _ = x + (q.1 + ∑ a ∈ (U p.2).erase x, a) := by abel
      have hc1 : ((U p.1).val + ((U q.2).erase x).val).card = 2 * (t : ℕ) - 1 := by
        simp only [Multiset.card_add, Finset.card_val, (mem_powersetCard.mp hp1.1).2,
          Finset.card_erase_of_mem hqy.2, (mem_powersetCard.mp hq2.1).2]; omega
      have hc2 : ((U q.1).val + ((U p.2).erase x).val).card = 2 * (t : ℕ) - 1 := by
        simp only [Multiset.card_add, Finset.card_val, (mem_powersetCard.mp hq1.1).2,
          Finset.card_erase_of_mem hpx.2, (mem_powersetCard.mp hp2.1).2]; omega
      let m₁ : Sym G (2 * (t : ℕ) - 1) := ⟨(U p.1).val + ((U q.2).erase x).val, hc1⟩
      let m₂ : Sym G (2 * (t : ℕ) - 1) := ⟨(U q.1).val + ((U p.2).erase x).val, hc2⟩
      have hm_sum (S₁ S₂ : Finset G) :
          (S₁.val + S₂.val).sum = (∑ a ∈ S₁, a) + (∑ a ∈ S₂, a) := by
        simp [Multiset.sum_add]
      have hm_mem {S₁ S₂ : Finset G} (hS₁ : S₁ ⊆ A) (hS₂ : S₂ ⊆ A)
          (m : Sym G (2 * (t : ℕ) - 1)) (hm : (m : Multiset G) = S₁.val + S₂.val) :
          ∀ a ∈ m, a ∈ (A : Set G) := fun a ha ↦ by
        rw [← Sym.mem_coe, hm, Multiset.mem_add] at ha
        exact mem_coe.mpr (ha.elim (fun h ↦ hS₁ h) (fun h ↦ hS₂ h))
      have hcard_pair : ({m₁, m₂} : Finset (Sym G (2 * (t : ℕ) - 1))).card ≤ 1 := by
        refine hA ((∑ a ∈ U p.1, a) + ∑ a ∈ (U q.2).erase x, a) _ fun s hs ↦ ?_
        rcases mem_insert.mp hs with rfl | hs'
        · exact ⟨hm_mem (mem_powersetCard.mp hp1.1).1
            ((Finset.erase_subset _ _).trans (mem_powersetCard.mp hq2.1).1) m₁ rfl,
            (hm_sum _ _).trans rfl⟩
        · rw [mem_singleton.mp hs']
          exact ⟨hm_mem (mem_powersetCard.mp hq1.1).1
            ((Finset.erase_subset _ _).trans (mem_powersetCard.mp hp2.1).1) m₂ rfl,
            (hm_sum _ _).trans hcancel_sum.symm⟩
      have hm_eq : m₁ = m₂ := by
        by_contra hne
        have h2 : ({m₁, m₂} : Finset (Sym G (2 * (t : ℕ) - 1))).card = 2 := card_pair hne; omega
      have hmulti : (U p.1).val + ((U q.2).erase x).val = (U q.1).val + ((U p.2).erase x).val :=
        congrArg Sym.toMultiset hm_eq
      have hsub : U p.1 ⊆ U q.1 := fun a ha ↦ by
        rcases Multiset.mem_add.mp (hmulti ▸ Multiset.mem_add.mpr (Or.inl ha)) with haq1 | hap2
        · exact haq1
        · exact (Finset.disjoint_left.mp hpD.2 ha (Finset.erase_subset _ _ hap2)).elim
      have hp1_eq : p.1 = q.1 := by
        rw [← hp1.2, ← hq1.2, Finset.eq_of_subset_of_card_le hsub (by
          rw [(mem_powersetCard.mp hp1.1).2, (mem_powersetCard.mp hq1.1).2])]
      exact Sigma.ext (Prod.ext hp1_eq
        (sub_right_injective (hpF.2.trans (hp1_eq ▸ hqF.2.symm)))) HEq.rfl
  have hdisj_bound : (t : ℕ) * ∑ p ∈ P_disj, B.diffRepCount (p.1 - p.2) ≤ #A * #B ^ 2 := by
    let P_disjB := P_disj.filter fun p ↦ p.1 - p.2 ∈ B - B
    have hsum_eq : ∑ p ∈ P_disj, B.diffRepCount (p.1 - p.2) =
        ∑ p ∈ P_disjB, B.diffRepCount (p.1 - p.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not P_disj (fun p ↦ p.1 - p.2 ∈ B - B)]
      rw [Finset.sum_eq_zero fun p hp ↦ diffRepCount_eq_zero_of_notMem_sub (mem_filter.mp hp).2,
        add_zero]
    have hfib : ∑ p ∈ P_disjB, B.diffRepCount (p.1 - p.2) =
        ∑ z ∈ B - B, #{p ∈ P_disjB | p.1 - p.2 = z} * B.diffRepCount z := by
      rw [← Finset.sum_fiberwise_of_maps_to' (s := P_disjB) (t := B - B)
        (g := fun p : G × G ↦ p.1 - p.2) (fun p hp ↦ (mem_filter.mp hp).2) (Finset.diffRepCount B)]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum_eq, hfib, Finset.mul_sum]
    calc ∑ z ∈ B - B, (t : ℕ) * (#{p ∈ P_disjB | p.1 - p.2 = z} * B.diffRepCount z)
          = ∑ z ∈ B - B, ((t : ℕ) * #{p ∈ P_disjB | p.1 - p.2 = z}) * B.diffRepCount z :=
            Finset.sum_congr rfl fun z _ ↦ by ring
      _ ≤ ∑ z ∈ B - B, #A * B.diffRepCount z := Finset.sum_le_sum fun z _ ↦
          Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (t : ℕ) (Finset.card_le_card
            (filter_subset_filter _ (filter_subset _ _)))).trans (hfiber_bound z))
      _ = #A * #B ^ 2 := by rw [← Finset.mul_sum, sum_diffRepCount_sub B]
  let f : G × Finset G × Finset G → G × G := fun x ↦ (x.1 + ∑ a ∈ x.2.1, a, x.1 + ∑ a ∈ x.2.2, a)
  have hP_over_sub :
      P_over ⊆ (A ×ˢ A.powersetCard ((t : ℕ) - 1) ×ˢ A.powersetCard ((t : ℕ) - 1)).image f := by
    intro p hp; simp only [P_over, P, mem_filter, mem_product] at hp
    obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp hp.2
    have hp1 := hU_spec hp.1.1; have hp2 := hU_spec hp.1.2
    have h_erase : ∀ {u : G} (hu : u ∈ A.restrictedSumset t) (ha : a ∈ U u),
        (U u).erase a ∈ A.powersetCard ((t : ℕ) - 1) := fun hu ha ↦
      mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans (mem_powersetCard.mp (hU_spec hu).1).1,
        by rw [Finset.card_erase_of_mem ha, (mem_powersetCard.mp (hU_spec hu).1).2]⟩
    refine mem_image.mpr ⟨(a, (U p.1).erase a, (U p.2).erase a),
      mem_product.mpr ⟨(mem_powersetCard.mp hp1.1).1 ha1,
        mem_product.mpr ⟨h_erase hp.1.1 ha1, h_erase hp.1.2 ha2⟩⟩, ?_⟩
    ext <;> dsimp only [f]
    · exact (Finset.add_sum_erase (U p.1) (fun x ↦ x) ha1).trans hp1.2
    · exact (Finset.add_sum_erase (U p.2) (fun x ↦ x) ha2).trans hp2.2
  have hcard_powerset : #(A.powersetCard ((t : ℕ) - 1)) ≤ #A ^ ((t : ℕ) - 1) := by
    rw [Finset.card_powersetCard]
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
      ((Nat.descFactorial_eq_factorial_mul_choose #A ((t : ℕ) - 1)).symm.trans_le
        (Nat.descFactorial_le_pow #A ((t : ℕ) - 1)))
  have hP_over_card : #P_over ≤ #A ^ (2 * (t : ℕ) - 1) := by
    calc #P_over ≤
          #((A ×ˢ A.powersetCard ((t : ℕ) - 1) ×ˢ A.powersetCard ((t : ℕ) - 1)).image f) :=
          Finset.card_le_card hP_over_sub
      _ ≤ #(A ×ˢ A.powersetCard ((t : ℕ) - 1) ×ˢ A.powersetCard ((t : ℕ) - 1)) :=
          Finset.card_image_le
      _ ≤ #A * (#A ^ ((t : ℕ) - 1) * #A ^ ((t : ℕ) - 1)) := by
          simp only [card_product]; gcongr
      _ = #A ^ (2 * (t : ℕ) - 1) := by
          rw [(by omega : 2 * (t : ℕ) - 1 = 1 + (((t : ℕ) - 1) + ((t : ℕ) - 1))),
            pow_add, pow_one, pow_add]
  have hover_bound : ∑ p ∈ P_over, B.diffRepCount (p.1 - p.2) ≤ #B * #A ^ (2 * (t : ℕ) - 1) :=
    (Finset.sum_le_sum fun p _ ↦ diffRepCount_le_card B _).trans
      (by simpa [mul_comm] using Nat.mul_le_mul_right #B hP_over_card)
  rw [sum_diffRepCount_mul_eq_sum_prod, hpart, mul_add]
  exact Nat.add_le_add hdisj_bound (Nat.mul_le_mul_left (t : ℕ) hover_bound)

/-- Real division form of the odd-order additive-energy bound: if `t : ℕ+` and `A` is a
$B_{2t - 1}$-set, then
`∑ z ∈ (A.restrictedSumset t) - (A.restrictedSumset t), d_{t * A}(z) d_B(z) ≤
(#A / t) * #B ^ 2 + #B * #A ^ (2 * t - 1)`. -/
theorem sum_diffRepCount_restrictedSumset_mul_le (t : ℕ+) {A B : Finset G}
    (hA : Set.IsAddSidonOfOrder (A : Set G) (2 * (t : ℕ) - 1) 1) :
    ∑ z ∈ (A.restrictedSumset t) - (A.restrictedSumset t),
        ((A.restrictedSumset t).diffRepCount z : ℝ) * (B.diffRepCount z : ℝ) ≤
      (#A : ℝ) / (t : ℝ) * (#B : ℝ) ^ 2 + (#B : ℝ) * (#A : ℝ) ^ (2 * (t : ℕ) - 1) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast t.pos
  have hreal : (t : ℝ) * ∑ z ∈ (A.restrictedSumset t) - (A.restrictedSumset t),
        ((A.restrictedSumset t).diffRepCount z : ℝ) * (B.diffRepCount z : ℝ) ≤
      (#A : ℝ) * (#B : ℝ) ^ 2 + (t : ℝ) * ((#B : ℝ) * (#A : ℝ) ^ (2 * (t : ℕ) - 1)) := by
    exact_mod_cast mul_sum_diffRepCount_restrictedSumset_mul_le t hA
  rw [← le_div_iff₀' ht_pos] at hreal
  exact hreal.trans_eq (by field_simp [ht_pos.ne'])

end GroupEnergyBounds

section ZeroBoxEnergyBounds

/-- Even-order box additive-energy bound over `(t • A) - (t • A)` for `B = zeroBox i`. -/
theorem sum_diffRepCount_nsmul_zeroBox_le {d t : ℕ} (ht : 1 ≤ t) (i : Fin d → ℕ)
    {A : Finset (Fin d → ℤ)} (hA : Set.IsAddSidonOfOrder (A : Set (Fin d → ℤ)) (2 * t) 1) :
    ∑ z ∈ (t • A) - (t • A), (t • A).diffRepCount z * (zeroBox i).diffRepCount z ≤
      #(zeroBox i) ^ 2 + #(zeroBox i) * #A ^ (2 * t - 1) :=
  sum_diffRepCount_nsmul_mul_le ht hA

/-- Odd-order box additive-energy bound over `(A.restrictedSumset t) - (A.restrictedSumset t)` for
`B = zeroBox i`. -/
theorem sum_diffRepCount_restrictedSumset_zeroBox_le {d : ℕ} (t : ℕ+) (i : Fin d → ℕ)
    {A : Finset (Fin d → ℤ)}
    (hA : Set.IsAddSidonOfOrder (A : Set (Fin d → ℤ)) (2 * (t : ℕ) - 1) 1) :
    ∑ z ∈ (A.restrictedSumset t) - (A.restrictedSumset t),
        ((A.restrictedSumset t).diffRepCount z : ℝ) * ((zeroBox i).diffRepCount z : ℝ) ≤
      (#A : ℝ) / (t : ℝ) * (#(zeroBox i) : ℝ) ^ 2 +
        (#(zeroBox i) : ℝ) * (#A : ℝ) ^ (2 * (t : ℕ) - 1) :=
  sum_diffRepCount_restrictedSumset_mul_le t hA

/-- Ambient-lattice `∑' z : Fin d → ℤ` form of the even-order zero-box additive-energy bound:
for `1 ≤ t` and a $B_{2t}$-set `A ⊆ ℤ^d`,
`∑' z : ℤ^d, d_{tA}(z) * d_B(z) ≤ |B| ^ 2 + |B| * |A| ^ (2t - 1)`. -/
theorem tsum_diffRepCount_nsmul_zeroBox_le {d t : ℕ} (ht : 1 ≤ t) (i : Fin d → ℕ)
    {A : Finset (Fin d → ℤ)} (hA : Set.IsAddSidonOfOrder (A : Set (Fin d → ℤ)) (2 * t) 1) :
    (∑' z : Fin d → ℤ, ((t • A).diffRepCount z : ℝ) * ((zeroBox i).diffRepCount z : ℝ)) ≤
      (#(zeroBox i) : ℝ) ^ 2 + (#(zeroBox i) : ℝ) * (#A : ℝ) ^ (2 * t - 1) := by
  rw [tsum_diffRepCount_mul]
  exact_mod_cast sum_diffRepCount_nsmul_zeroBox_le ht i hA

/-- Ambient-lattice `∑' z : Fin d → ℤ` form of the odd-order zero-box additive-energy bound:
for `t : ℕ+` and a $B_{2t - 1}$-set `A ⊆ ℤ^d`,
`∑' z : ℤ^d, d_{t * A}(z) * d_B(z) ≤ (|A| / t) * |B| ^ 2 + |B| * |A| ^ (2t - 1)`. -/
theorem tsum_diffRepCount_restrictedSumset_zeroBox_le {d : ℕ} (t : ℕ+) (i : Fin d → ℕ)
    {A : Finset (Fin d → ℤ)}
    (hA : Set.IsAddSidonOfOrder (A : Set (Fin d → ℤ)) (2 * (t : ℕ) - 1) 1) :
    (∑' z : Fin d → ℤ,
        ((A.restrictedSumset t).diffRepCount z : ℝ) * ((zeroBox i).diffRepCount z : ℝ)) ≤
      (#A : ℝ) / (t : ℝ) * (#(zeroBox i) : ℝ) ^ 2 +
        (#(zeroBox i) : ℝ) * (#A : ℝ) ^ (2 * (t : ℕ) - 1) := by
  rw [tsum_diffRepCount_mul]
  exact sum_diffRepCount_restrictedSumset_zeroBox_le t i hA

end ZeroBoxEnergyBounds

end ZeroBoxEnergy

end Papers.arxiv_2111_08076
