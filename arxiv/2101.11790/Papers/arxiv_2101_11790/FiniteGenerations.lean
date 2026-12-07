module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "A propos des nombres de
   Conway: Lettre \`a un ami", arXiv:2101.11790 (v2), https://arxiv.org/abs/2101.11790. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11790.Multiplication
public import PaperLib.SetTheory.Game.Infinitesimal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Algebra.Order.Field.Subfield
public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Generations, the Dyadic Ring, and Real Numbers in Conway Numbers

This module formalizes Section 8 (*Les générations finies*) of Labib Haddad's *A propos des
nombres de Conway : Lettre à un ami* (`arXiv:2101.11790v2`), proving the natural and integer
embeddings, exact cardinalities `|S_n| = 2^n`, the identification of `T_ω` with the ring of dyadic
rationals `ℤ[1/2]`, and the ordered-field isomorphism between Haddad's real surreals and `ℝ`.

## Main declarations

- `SurrealNumber.natCast_eq_ordinalToSurreal`, `SurrealNumber.gen_natCast`,
  `SurrealNumber.gen_intCast`, `SurrealNumber.mem_closedInterval_gen_natCast`,
  `SurrealNumber.intCast_simpleName`: natural/integer embeddings and interval bounds.
- `SurrealNumber.cutFinEquiv`, `SurrealNumber.instFintypeTotal`, `SurrealNumber.instFintypeGen`,
  `SurrealNumber.natCard_total`, `SurrealNumber.natCard_gen`: `|T_n| = 2^n - 1` and `|S_n| = 2^n`.
- `SurrealNumber.dyadicSubring`, `SurrealNumber.mem_totalOmega_iff_dyadic`,
  `SurrealNumber.dyadicToSurreal`, `SurrealNumber.dyadicRingEquiv`: `T_ω ≃+* ℤ[1/2]`.
- `SurrealNumber.IsReal`, `SurrealNumber.RealSurreals`,
  `SurrealNumber.instConditionallyCompleteLinearOrderRealSurreals`,
  `SurrealNumber.realSurrealsOrderRingIso`, `SurrealNumber.realToSurreal`: real surreals `≃+*o ℝ`.

## Source correspondence

- `Conway.tex` lines 765–767: `S_n ⊆ [-n, n]`, `|S_n| = 2^n`, `T_ω = ⋃_{n ∈ ℕ} S_n`, `ℤ ⊆ T_ω`,
  halving closure, and `T_ω = {k / 2^h : k ∈ ℤ, h ∈ ℕ}`.
- `Conway.tex` lines 771–775: `𝐃 = {1 / 2^n : n ∈ ℕ}`, definition of real numbers
  `{a - 𝐃 | a + 𝐃} ~ a`, and copy of the ordered field `ℝ` inside `SurrealNumber.{u}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace SurrealNumber

/-! ### 1. Natural and Integer Embeddings (`Conway.tex` lines 765–766) -/

theorem two_eq_ofNat : (two : SurrealNumber.{u}) = 2 := by rw [← one_add_one]; norm_num

@[simp] theorem toConwaySurreal_natCast (n : ℕ) :
    toConwaySurreal (n : SurrealNumber.{u}) = (n : SetTheory.Surreal.{u}) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, toConwaySurreal_add, ih, toConwaySurreal_one]

/-- Natural number casts into `SurrealNumber.{u}` coincide with `ordinalToSurreal`. -/
theorem natCast_eq_ordinalToSurreal (n : ℕ) :
    (n : SurrealNumber.{u}) = ordinalToSurreal (n : Ordinal.{u}) :=
  toConwaySurreal.injective (by
    rw [toConwaySurreal_natCast, ← Ordinal.toSurreal_natCast, toConwaySurreal_ordinalToSurreal])

@[simp] theorem gen_natCast (n : ℕ) : gen (n : SurrealNumber.{u}) = n := by
  rw [natCast_eq_ordinalToSurreal, gen_ordinalToSurreal]

@[simp] theorem gen_intCast (k : ℤ) : gen (k : SurrealNumber.{u}) = k.natAbs := by
  cases k with
  | ofNat n => simp
  | negSucc n => rw [Int.cast_negSucc, gen_neg, gen_natCast, Int.natAbs_negSucc]

theorem intCast_mem_totalOmega (k : ℤ) : gen (k : SurrealNumber.{u}) < Ordinal.omega0 := by
  rw [gen_intCast]; exact Ordinal.lt_omega0.mpr ⟨k.natAbs, rfl⟩

theorem gen_lt_omega0_of_mem_range_intCast {x : SurrealNumber.{u}}
    (hx : x ∈ Set.range (Int.cast : ℤ → SurrealNumber.{u})) : gen x < Ordinal.omega0 :=
  let ⟨k, hk⟩ := hx; hk ▸ intCast_mem_totalOmega k

/-- Every surreal number of generation `n : ℕ` lies in `[-n, n]` (`Conway.tex` line 765). -/
theorem mem_closedInterval_gen_natCast (n : ℕ) {x : SurrealNumber.{u}} (hx : gen x = n) :
    x ∈ closedInterval (-(n : SurrealNumber.{u})) (n : SurrealNumber.{u}) := by
  simpa only [← natCast_eq_ordinalToSurreal] using
    mem_closedInterval_ordinalToSurreal (le_of_eq hx)

theorem mem_closedInterval_gen_le_natCast (n : ℕ) {x : SurrealNumber.{u}} (hx : gen x ≤ n) :
    x ∈ closedInterval (-(n : SurrealNumber.{u})) (n : SurrealNumber.{u}) := by
  simpa only [← natCast_eq_ordinalToSurreal] using mem_closedInterval_ordinalToSurreal hx

/-- Simple singleton left name `{(m : SurrealNumber.{u}) | ∅}` for `m + 1`. -/
noncomputable def natSuccSimpleName (m : ℕ) : Name.{u} where
  left := {(m : SurrealNumber.{u})}; right := ∅
  small_left := small_single _; small_right := inferInstance
  lt := by rw [setLtSet_def]; intro _ _ _ h; exact False.elim h

@[simp] theorem natSuccSimpleName_left (m : ℕ) :
    (natSuccSimpleName m : Name.{u}).left = {(m : SurrealNumber.{u})} := by rfl

@[simp] theorem natSuccSimpleName_right (m : ℕ) :
    (natSuccSimpleName m : Name.{u}).right = ∅ := by rfl

/-- Simple singleton right name `{∅ | -(m : SurrealNumber.{u})}` for `-(m + 1 : ℤ)`. -/
noncomputable def negNatSuccSimpleName (m : ℕ) : Name.{u} where
  left := ∅; right := {-(m : SurrealNumber.{u})}
  small_left := inferInstance; small_right := small_single _
  lt := by rw [setLtSet_def]; intro _ h; exact False.elim h

@[simp] theorem negNatSuccSimpleName_left (m : ℕ) :
    (negNatSuccSimpleName m : Name.{u}).left = ∅ := by rfl

@[simp] theorem negNatSuccSimpleName_right (m : ℕ) :
    (negNatSuccSimpleName m : Name.{u}).right = {-(m : SurrealNumber.{u})} := by rfl

/-- For every `m : ℕ`, `{(m) | ∅}` names `m + 1` and `{∅ | -(m)}` names `-(m + 1 : ℤ)`. -/
theorem intCast_simpleName (m : ℕ) :
    (natSuccSimpleName m).IsNameOf ((m + 1 : ℕ) : SurrealNumber.{u}) ∧
      (negNatSuccSimpleName m).IsNameOf ((-(m + 1 : ℤ) : ℤ) : SurrealNumber.{u}) := by
  have hpos : (natSuccSimpleName m).IsNameOf ((m + 1 : ℕ) : SurrealNumber.{u}) := by
    rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
      cutOf_right, natSuccSimpleName_left, natSuccSimpleName_right]
    have hlt_cast : (m : SurrealNumber.{u}) < ((m + 1 : ℕ) : SurrealNumber.{u}) := by
      exact_mod_cast Nat.lt_succ_self m
    have hle_m : ∀ t : Total (gen ((m + 1 : ℕ) : SurrealNumber.{u})),
        t.val ≤ (m : SurrealNumber.{u}) := fun t ↦ by
      have ht_gen : gen t.val ≤ (m : Ordinal.{u}) := Order.lt_add_one_iff.mp
        (lt_of_lt_of_eq (lt_of_lt_of_eq t.gen_lt (gen_natCast (m + 1))) (Nat.cast_succ m))
      simpa only [← natCast_eq_ordinalToSurreal] using le_ordinalToSurreal_of_gen_le ht_gen
    refine ⟨⟨by rintro _ rfl; exact hlt_cast, fun _ h ↦ False.elim h⟩,
      fun t _ ↦ ⟨m, rfl, hle_m t⟩, fun t ht ↦ False.elim
        (lt_asymm (mem_rightSet_iff.mp ht) (lt_of_le_of_lt (hle_m t) hlt_cast))⟩
  have hneg_eq : negName (natSuccSimpleName m) = negNatSuccSimpleName m := by
    ext z <;> simp [setNeg_def]
  exact ⟨hpos, by
    rw [← hneg_eq, show ((-(m + 1 : ℤ) : ℤ) : SurrealNumber.{u}) =
      -((m + 1 : ℕ) : SurrealNumber.{u}) by push_cast; rfl]
    exact negName_isNameOf hpos⟩

/-! ### 2. Exact Cardinality of Finite Generations (`Conway.tex` lines 765–766) -/

private theorem mem_fin_lowerSet_iff_val_lt {m : ℕ} (B : Finset (Fin m))
    (hB : ∀ i j : Fin m, i ≤ j → j ∈ B → i ∈ B) (i : Fin m) : i ∈ B ↔ i.1 < B.card := by
  refine ⟨fun hi ↦ ?_, fun hlt ↦ by_contra fun hi ↦ ?_⟩
  · have h := Finset.card_le_card (fun j hj ↦ hB j i (Finset.mem_Iic.mp hj) hi : Finset.Iic i ⊆ B)
    rw [Fin.card_Iic] at h; exact Nat.lt_of_succ_le h
  · have h := Finset.card_le_card (fun j hj ↦ Finset.mem_Iio.mpr
      ((lt_or_ge j i).resolve_right fun hij ↦ absurd (hB i j hij hj) hi) : B ⊆ Finset.Iio i)
    rw [Fin.card_Iio] at h; exact Nat.not_lt_of_ge h hlt

private noncomputable def cutOfFin {E : Type*} [LinearOrder E] {m : ℕ} (e : Fin m ≃o E)
    (k : Fin (m + 1)) : Cut E :=
  Cut.ofIsLowerSet {x : E | (e.symm x : ℕ) < k.1} (fun _ _ hba ha ↦
    lt_of_le_of_lt (Fin.val_le_of_le (e.symm.le_iff_le.mpr hba)) ha :
      IsLowerSet {x : E | (e.symm x : ℕ) < k.1})

private theorem mem_cutOfFin_left_iff {E : Type*} [LinearOrder E] {m : ℕ} (e : Fin m ≃o E)
    (k : Fin (m + 1)) (x : E) : x ∈ (cutOfFin e k).left ↔ (e.symm x : ℕ) < k.1 := by
  have h := Cut.left_ofIsLowerSet {x : E | (e.symm x : ℕ) < k.1}
    (fun _ _ hba ha ↦ lt_of_le_of_lt (Fin.val_le_of_le (e.symm.le_iff_le.mpr hba)) ha)
  change x ∈ (Cut.ofIsLowerSet {x : E | (e.symm x : ℕ) < k.1} _).left ↔ _
  rw [h]; rfl

/-- Canonical bijection between cuts of a finite linear order `E` and
`Fin (Fintype.card E + 1)`. -/
noncomputable def cutFinEquiv {E : Type*} [Fintype E] [LinearOrder E] :
    Cut E ≃ Fin (Fintype.card E + 1) := by
  classical
  let e : Fin (Fintype.card E) ≃o E := Fintype.orderIsoFinOfCardEq E rfl
  have hbij : ∀ (P : E → Prop) [DecidablePred P] (Q : Fin (Fintype.card E) → Prop)
      [DecidablePred Q], (∀ x, P x ↔ Q (e.symm x)) →
      (Finset.univ.filter P).card = (Finset.univ.filter Q).card := fun P _ Q _ hPQ ↦
    Finset.card_nbij' (fun y ↦ e.symm y) (fun j ↦ e j)
      (fun y hy ↦ by simpa [Finset.mem_coe] using (hPQ y).mp (by simpa using hy))
      (fun j hj ↦ by simpa [Finset.mem_coe] using (hPQ (e j)).mpr (by simpa using hj))
      (fun y _ ↦ e.apply_symm_apply y) (fun j _ ↦ e.symm_apply_apply j)
  exact {
    toFun := fun c ↦ ⟨(Finset.univ.filter (· ∈ c.left)).card,
      Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    invFun := cutOfFin e
    left_inv := fun c ↦ Cut.ext_left <| Set.ext fun x ↦ by
      dsimp only; rw [mem_cutOfFin_left_iff]
      change (e.symm x).1 < (Finset.univ.filter (· ∈ c.left)).card ↔ x ∈ c.left
      let B : Finset (Fin (Fintype.card E)) := Finset.univ.filter (fun j ↦ e j ∈ c.left)
      rw [hbij (· ∈ c.left) (fun j ↦ e j ∈ c.left) (fun y ↦ by rw [OrderIso.apply_symm_apply])]
      have hB : ∀ i j : Fin (Fintype.card E), i ≤ j → j ∈ B → i ∈ B := fun i j hij hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          c.mem_left_of_le (Finset.mem_filter.mp hj).2 (e.le_iff_le.mpr hij)⟩
      simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and, OrderIso.apply_symm_apply]
        using (mem_fin_lowerSet_iff_val_lt B hB (e.symm x)).symm
    right_inv := fun k ↦ Fin.ext <| by
      dsimp only; rw [hbij _ (fun j ↦ j.1 < k.1) (mem_cutOfFin_left_iff e k)]
      refine (Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun n hn ↦ ⟨⟨n, Nat.lt_of_lt_of_le
          (Finset.mem_range.mp hn) (Nat.lt_succ_iff.mp k.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩).trans
        (Finset.card_range k.1) }

private noncomputable def totalSuccEquiv (n : ℕ) :
    Total ((n + 1 : ℕ) : Ordinal.{u}) ≃ Total (n : Ordinal.{u}) ⊕ Gen (n : Ordinal.{u}) := by
  classical
  exact {
    toFun := fun w ↦ if h : gen w.val < (n : Ordinal.{u}) then Sum.inl ⟨w.val, h⟩
      else Sum.inr ⟨w.val, le_antisymm (Order.lt_add_one_iff.mp
        (by simpa only [Nat.cast_succ] using w.gen_lt)) (le_of_not_gt h)⟩
    invFun := Sum.elim
      (fun t ↦ ⟨t.val, lt_trans t.gen_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩)
      (fun s ↦ ⟨s.val, by rw [s.gen_eq]; exact Nat.cast_lt.mpr (Nat.lt_succ_self n)⟩)
    left_inv := fun w ↦ by by_cases h : gen w.val < (n : Ordinal.{u}) <;> simp [h]
    right_inv := fun | Sum.inl t => by simp [t.gen_lt] | Sum.inr s => by simp [s.gen_eq] }

private noncomputable def fintypeTotalAndGen :
    ∀ n : ℕ, Fintype (Total (n : Ordinal.{u})) × Fintype (Gen (n : Ordinal.{u}))
  | 0 =>
    let ftT : Fintype (Total ((0 : ℕ) : Ordinal.{u})) :=
      @Fintype.ofIsEmpty _ ⟨fun t ↦ not_lt_zero (by simpa only [Nat.cast_zero] using t.gen_lt)⟩
    ⟨ftT, @Fintype.ofEquiv _ _ (@Fin.fintype (Fintype.card (Total ((0 : ℕ) : Ordinal.{u})) + 1))
      ((@cutFinEquiv _ ftT _).symm.trans (genCutIso _).toEquiv.symm)⟩
  | n + 1 =>
    let ftT : Fintype (Total ((n + 1 : ℕ) : Ordinal.{u})) := @Fintype.ofEquiv _ _
      (@instFintypeSum _ _ (fintypeTotalAndGen n).1 (fintypeTotalAndGen n).2)
      (totalSuccEquiv n).symm
    ⟨ftT, @Fintype.ofEquiv _ _
      (@Fin.fintype (Fintype.card (Total ((n + 1 : ℕ) : Ordinal.{u})) + 1))
      ((@cutFinEquiv _ ftT _).symm.trans (genCutIso _).toEquiv.symm)⟩

@[no_expose] noncomputable instance instFintypeTotal (n : ℕ) :
    Fintype (Total (n : Ordinal.{u})) := (fintypeTotalAndGen n).1

@[no_expose] noncomputable instance instFintypeGen (n : ℕ) :
    Fintype (Gen (n : Ordinal.{u})) := (fintypeTotalAndGen n).2

private theorem natCard_total_and_gen (n : ℕ) :
    Nat.card (Total (n : Ordinal.{u})) = 2 ^ n - 1 ∧
      Nat.card (Gen (n : Ordinal.{u})) = 2 ^ n := by
  induction n with
  | zero =>
    have : IsEmpty (Total ((0 : ℕ) : Ordinal.{u})) :=
      ⟨fun t ↦ not_lt_zero (by simpa only [Nat.cast_zero] using t.gen_lt)⟩
    have hT : Nat.card (Total ((0 : ℕ) : Ordinal.{u})) = 0 := by
      rw [← Fintype.card_eq_nat_card, Fintype.card_eq_zero]
    exact ⟨by simpa using hT, by
      rw [Nat.card_congr ((genCutIso ((0 : ℕ) : Ordinal.{u})).toEquiv.trans cutFinEquiv),
        Nat.card_fin, Fintype.card_eq_nat_card, hT, pow_zero]; norm_num⟩
  | succ k ih =>
    have hT : Nat.card (Total ((k + 1 : ℕ) : Ordinal.{u})) = 2 ^ (k + 1) - 1 := by
      rw [Nat.card_congr (totalSuccEquiv k), Nat.card_sum, ih.1, ih.2, pow_succ']
      have := @Nat.one_le_two_pow k; omega
    exact ⟨hT, by
      rw [Nat.card_congr ((genCutIso ((k + 1 : ℕ) : Ordinal.{u})).toEquiv.trans cutFinEquiv),
        Nat.card_fin, Fintype.card_eq_nat_card, hT]
      have := @Nat.one_le_two_pow (k + 1); omega⟩

/-- Exact cardinality of the cumulative finite generation `T_n`: `|T_n| = 2^n - 1`. -/
theorem natCard_total (n : ℕ) : Nat.card (Total (n : Ordinal.{u})) = 2 ^ n - 1 :=
  (natCard_total_and_gen n).1

/-- Exact cardinality of the `n`-th generation `S_n`: `|S_n| = 2^n` (`Conway.tex` line 765). -/
theorem natCard_gen (n : ℕ) : Nat.card (Gen (n : Ordinal.{u})) = 2 ^ n :=
  (natCard_total_and_gen n).2

/-! ### 3. The Dyadic Ring `T_ω` (`Conway.tex` lines 766–767) -/

/-- The cumulative generation `T_ω = {x | gen x < ω}` of finite-generation numbers. -/
def totalOmega : Set SurrealNumber.{u} := {x : SurrealNumber.{u} | gen x < Ordinal.omega0}

theorem totalOmega_def :
    totalOmega.{u} = {x : SurrealNumber.{u} | gen x < Ordinal.omega0} := by rfl

@[simp] theorem mem_totalOmega_iff {x : SurrealNumber.{u}} :
    x ∈ totalOmega.{u} ↔ gen x < Ordinal.omega0 := Iff.rfl

theorem totalOmega_eq_iUnion_gen :
    totalOmega.{u} = ⋃ n : ℕ, {x : SurrealNumber.{u} | gen x = n} := by
  ext x; simp only [mem_totalOmega_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Ordinal.lt_omega0]

theorem totalOmega_eq_exists_gen_lt_nat :
    totalOmega.{u} = {x : SurrealNumber.{u} | ∃ n : ℕ, gen x < n} := by
  ext x; rw [totalOmega_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Ordinal.lt_omega0]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, hn ▸ (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩,
    fun ⟨n, hn⟩ ↦ Ordinal.lt_omega0.mp (lt_trans hn (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))⟩

private theorem two_inv_pos : (0 : SurrealNumber.{u}) < two⁻¹ := by
  rw [inv_two]; exact zero_lt_half

private theorem two_mul_two_inv : (2 : SurrealNumber.{u}) * two⁻¹ = 1 := by
  rw [← two_eq_ofNat, inv_two, mul_comm]; exact half_mul_two

/-- Singleton dyadic step name `{m * 2⁻ʰ | (m + 1) * 2⁻ʰ}` naming `(2 * m + 1) * 2⁻⁽ʰ⁺¹⁾`. -/
noncomputable def dyadicStepName (m : ℤ) (h : ℕ) : Name.{u} where
  left := {(m : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h}
  right := {((m + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h}
  small_left := small_single _; small_right := small_single _
  lt := by
    rw [setLtSet_def]; rintro _ rfl _ rfl
    refine mul_lt_mul_of_pos_right ?_ (pow_pos two_inv_pos h); exact_mod_cast Int.lt_succ m

@[simp] theorem dyadicStepName_left (m : ℤ) (h : ℕ) : (dyadicStepName m h : Name.{u}).left =
    {(m : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h} := by rfl

@[simp] theorem dyadicStepName_right (m : ℤ) (h : ℕ) : (dyadicStepName m h : Name.{u}).right =
    {((m + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h} := by rfl

private theorem eq_one_of_gen_eq_one_pos {w : SurrealNumber.{u}} (hg : gen w = 1) (hp : 0 < w) :
    w = 1 := by
  refine ext_of_gen_eq (hg.trans gen_one.symm) fun u hu ↦ ?_
  rw [hg, Order.lt_one_iff] at hu; rw [eq_zero_of_gen_eq_zero hu]
  exact iff_of_true (le_of_lt hp) (le_of_lt zero_lt_one)

private theorem eq_negOne_or_zero_or_one_of_gen_lt_two {w : SurrealNumber.{u}} (hg : gen w < 2) :
    w = -1 ∨ w = 0 ∨ w = 1 := by
  rw [Order.lt_two_iff] at hg
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ gen w) with hz | hpos
  · exact Or.inr (Or.inl (eq_zero_of_gen_eq_zero hz.symm))
  · have hg1 : gen w = 1 := le_antisymm hg (Order.one_le_iff_pos.mpr hpos)
    rcases lt_trichotomy w 0 with hw0 | rfl | h0w
    · exact Or.inl (neg_eq_iff_eq_neg.mp (eq_one_of_gen_eq_one_pos ((gen_neg w).trans hg1)
        (neg_pos.mpr hw0)))
    · simp at hg1
    · exact Or.inr (Or.inr (eq_one_of_gen_eq_one_pos hg1 h0w))

private theorem dyadicStepName_zero_zero_isNameOf :
    (dyadicStepName (0 : ℤ) 0).IsNameOf (half : SurrealNumber.{u}) := by
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right, dyadicStepName_left, dyadicStepName_right]
  simp only [Int.cast_zero, zero_add, Int.cast_one, pow_zero, mul_one]
  refine ⟨⟨by rintro _ rfl; exact zero_lt_half, by rintro _ rfl; exact half_lt_one⟩,
    fun t ht ↦ ⟨0, rfl, ?_⟩, fun t ht ↦ ⟨1, rfl, ?_⟩⟩ <;>
    rcases eq_negOne_or_zero_or_one_of_gen_lt_two
        (lt_of_lt_of_eq t.gen_lt gen_half) with h | h | h
  · rw [h]; exact le_of_lt (neg_lt_zero.mpr zero_lt_one)
  · rw [h]
  · exact absurd (mem_leftSet_iff.mp ht) (by rw [h]; exact not_le_of_gt half_lt_one)
  · exact absurd (mem_rightSet_iff.mp ht)
      (by rw [h]; exact lt_asymm (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_half))
  · exact absurd (mem_rightSet_iff.mp ht) (by rw [h]; exact lt_asymm zero_lt_half)
  · rw [h]

/-- By induction on `h : ℕ`, for every `m : ℤ`, `{m / 2^h | (m + 1) / 2^h}` names
`(2 * m + 1) / 2^(h + 1)`. -/
theorem half_pow_isNameOf (h : ℕ) (m : ℤ) : (dyadicStepName m h).IsNameOf
    (((2 * m + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ (h + 1)) := by
  induction h generalizing m with
  | zero =>
    have hnat : ∀ n : ℕ, (dyadicStepName (n : ℤ) 0).IsNameOf
        (((2 * (n : ℤ) + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ 1) := by
      intro n; induction n with
      | zero => simpa only [Nat.cast_zero, mul_zero, zero_add, Int.cast_one, one_mul, pow_one,
          inv_two] using dyadicStepName_zero_zero_isNameOf
      | succ k ih =>
        let a : SurrealNumber.{u} :=
          ((2 * (k : ℤ) + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ 1
        have h1 : (natSuccSimpleName 0).IsNameOf (1 : SurrealNumber.{u}) := by
          simpa using (intCast_simpleName 0).1
        let nadd := addName (dyadicStepName (k : ℤ) 0) (natSuccSimpleName 0) a 1 ih h1
        have hsum := addName_isNameOf (dyadicStepName (k : ℤ) 0) (natSuccSimpleName 0) a 1 ih h1
        have ha1 : a + 1 = ((2 * ((k + 1 : ℕ) : ℤ) + 1 : ℤ) : SurrealNumber.{u}) *
            (two⁻¹ : SurrealNumber.{u}) ^ 1 := by
          dsimp only [a]; push_cast; rw [pow_one, show (2 * (k : SurrealNumber.{u}) + 1) * two⁻¹ +
            1 = (2 * ((k : SurrealNumber.{u}) + 1) + 1) * two⁻¹ + (1 - 2 * two⁻¹) by ring,
            two_mul_two_inv]; ring
        have ha_lt : a < ((k + 1 : ℕ) : SurrealNumber.{u}) := by
          have hlt := mul_lt_mul_of_pos_right (by linarith :
            2 * (k : SurrealNumber.{u}) + 1 < ((k : SurrealNumber.{u}) + 1) * 2) two_inv_pos
          dsimp only [a]; push_cast; rw [pow_one]
          rwa [mul_assoc, two_mul_two_inv, mul_one] at hlt
        have hright : nadd.right = (dyadicStepName ((k + 1 : ℕ) : ℤ) 0).right := by
          ext z; simp only [nadd, addName_right, Set.mem_union, mem_setAddEl_iff,
            mem_elAddSet_iff, dyadicStepName_right, natSuccSimpleName_right,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and, exists_false, or_false,
            pow_zero, mul_one]
          exact ⟨fun ⟨_, h', h''⟩ ↦ by rw [← h'', h']; push_cast; ring,
            fun hz ↦ ⟨_, rfl, by rw [hz]; push_cast; ring⟩⟩
        have hsyn : nadd.Synonymous (dyadicStepName ((k + 1 : ℕ) : ℤ) 0) := by
          refine synonymous_of_mutuallyCofinal_mutuallyCoinitial ?_ ?_
          · rw [mutuallyCofinal_iff, isCofinalTo_iff, isCofinalTo_iff]
            simp only [nadd, addName_left, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff,
              dyadicStepName_left, natSuccSimpleName_left, Set.mem_singleton_iff, pow_zero,
              mul_one]
            refine ⟨fun z hz ↦ ⟨((k + 1 : ℕ) : SurrealNumber.{u}), by push_cast; rfl, ?_⟩,
              fun z hz ↦ ⟨((k + 1 : ℕ) : SurrealNumber.{u}), Or.inl ⟨k, rfl, by push_cast; ring⟩,
                by rw [hz]; push_cast; exact le_rfl⟩⟩
            rcases hz with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
            · push_cast; exact le_rfl
            · simpa only [Nat.cast_zero, _root_.add_zero] using le_of_lt ha_lt
          · rw [hright, mutuallyCoinitial_iff, isCoinitialTo_iff]
            exact ⟨fun y hy ↦ ⟨y, hy, le_rfl⟩, fun y hy ↦ ⟨y, hy, le_rfl⟩⟩
        rw [Name.synonymous_iff, (Name.isNameOf_iff _ _).mp hsum, ha1] at hsyn
        exact (Name.isNameOf_iff _ _).mpr hsyn.symm
    cases m with
    | ofNat n => exact hnat n
    | negSucc n =>
      have hneg := negName_isNameOf (hnat n)
      have hname : negName (dyadicStepName (n : ℤ) 0) = dyadicStepName (Int.negSucc n) 0 := by
        ext z <;> simp only [negName_left, negName_right, mem_setNeg_iff, dyadicStepName_right,
            dyadicStepName_left, Set.mem_singleton_iff, pow_zero, mul_one, Int.cast_negSucc]
        · exact ⟨fun ⟨_, h1, h2⟩ ↦ by rw [← h2, h1]; push_cast; ring,
            fun h ↦ ⟨(((n : ℤ) + 1 : ℤ) : SurrealNumber.{u}), rfl, by rw [h]; push_cast; ring⟩⟩
        · exact ⟨fun ⟨_, h1, h2⟩ ↦ by rw [← h2, h1, Int.negSucc_eq]; push_cast; ring,
            fun h ↦ ⟨_, rfl, by rw [h, Int.negSucc_eq]; push_cast; ring⟩⟩
      rwa [hname, show -(((2 * (n : ℤ) + 1 : ℤ) : SurrealNumber.{u}) *
          (two⁻¹ : SurrealNumber.{u}) ^ 1) = ((2 * Int.negSucc n + 1 : ℤ) : SurrealNumber.{u}) *
          (two⁻¹ : SurrealNumber.{u}) ^ 1 by rw [Int.negSucc_eq]; push_cast; ring] at hneg
  | succ h ih =>
    let b : SurrealNumber.{u} :=
      ((2 * m + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ (h + 1)
    have hmul := mulName_isNameOf (dyadicStepName 0 0) (dyadicStepName m h) half b
      dyadicStepName_zero_zero_isNameOf (ih m)
    have h0L : (dyadicStepName (0 : ℤ) 0).left = {(0 : SurrealNumber.{u})} := by simp
    have h0R : (dyadicStepName (0 : ℤ) 0).right = {(1 : SurrealNumber.{u})} := by simp
    have h0y : ∀ k : ℤ, (0 : SurrealNumber.{u}) * b + half * ((k : SurrealNumber.{u}) *
        two⁻¹ ^ h) - 0 * ((k : SurrealNumber.{u}) * two⁻¹ ^ h) =
        (k : SurrealNumber.{u}) * two⁻¹ ^ (h + 1) := fun k ↦ by
      rw [half_eq_two_inv, pow_succ]; ring
    have h1y : ∀ k : ℤ, (1 : SurrealNumber.{u}) * b + half * ((k : SurrealNumber.{u}) *
        two⁻¹ ^ h) - 1 * ((k : SurrealNumber.{u}) * two⁻¹ ^ h) =
        ((2 * m + 1 - k : ℤ) : SurrealNumber.{u}) * two⁻¹ ^ (h + 1) := fun k ↦ by
      dsimp only [b]; rw [half_eq_two_inv, pow_succ]; push_cast
      rw [show 1 * ((2 * (m : SurrealNumber.{u}) + 1) * (two⁻¹ ^ h * two⁻¹)) +
          two⁻¹ * ((k : SurrealNumber.{u}) * two⁻¹ ^ h) -
          1 * ((k : SurrealNumber.{u}) * two⁻¹ ^ h) = (2 * (m : SurrealNumber.{u}) + 1 - k) *
          (two⁻¹ ^ h * two⁻¹) + (k : SurrealNumber.{u}) * two⁻¹ ^ h * (2 * two⁻¹ - 1) by ring,
        two_mul_two_inv]; ring
    have hname : mulName (dyadicStepName 0 0) (dyadicStepName m h) half b
        dyadicStepName_zero_zero_isNameOf (ih m) = dyadicStepName m (h + 1) := by
      ext z <;> simp only [mulName_left, mulName_right, mem_mulNameLeft_iff, mem_mulNameRight_iff,
          h0L, h0R, dyadicStepName_left, dyadicStepName_right, Set.mem_singleton_iff]
      · refine ⟨?_, fun h' ↦ Or.inl ⟨0, rfl, _, rfl, (h0y m).trans h'.symm⟩⟩
        rintro (⟨_, rfl, _, rfl, rfl⟩ | ⟨_, rfl, _, rfl, rfl⟩)
        · exact h0y m
        · rw [h1y (m + 1), show 2 * m + 1 - (m + 1) = m by omega]
      · refine ⟨?_, fun h' ↦ Or.inl ⟨0, rfl, _, rfl, (h0y (m + 1)).trans h'.symm⟩⟩
        rintro (⟨_, rfl, _, rfl, rfl⟩ | ⟨_, rfl, _, rfl, rfl⟩)
        · exact h0y (m + 1)
        · rw [h1y m, show 2 * m + 1 - m = m + 1 by omega]
    have hval : half * b = ((2 * m + 1 : ℤ) : SurrealNumber.{u}) *
        (two⁻¹ : SurrealNumber.{u}) ^ (h + 1 + 1) := by
      dsimp only [b]; rw [half_eq_two_inv, pow_succ' _ (h + 1)]; ring
    rwa [hname, hval] at hmul

private theorem gen_le_of_isNameOf {n : Name.{u}} {a : SurrealNumber.{u}} (hn : n.IsNameOf a)
    (α : Ordinal.{u}) (hL : ∀ x ∈ n.left, gen x < α) (hR : ∀ y ∈ n.right, gen y < α) :
    gen a ≤ α := by
  let A : Set (Total α) := {t | ∃ x ∈ n.left, t.val ≤ x}
  have hA : IsLowerSet A := fun _ _ hle ⟨x, hx, htx⟩ ↦ ⟨x, hx, le_trans hle htx⟩
  let z : SurrealNumber.{u} := (ofCut α (Cut.ofIsLowerSet A hA)).val
  have hgz : gen z = α := gen_ofCut α (Cut.ofIsLowerSet A hA)
  have hz_int : z ∈ setOpenInterval n.left n.right := by
    rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ by_contra fun hzy ↦ ?_⟩
    · exact lt_of_le_of_gen_lt (hgz.symm ▸ hL x hx) ((mem_leftSet_ofCut_iff α _ ⟨x, hL x hx⟩).mpr
        (by rw [Cut.left_ofIsLowerSet]; exact ⟨x, hx, le_rfl⟩))
    · have hyA := (mem_leftSet_ofCut_iff α _ ⟨y, hR y hy⟩).mp (le_of_not_gt hzy)
      rw [Cut.left_ofIsLowerSet] at hyA; obtain ⟨x, hx, hyx⟩ := hyA
      exact not_lt_of_ge hyx (setLtSet_def.mp n.lt x hx y hy)
  rw [← (Name.isNameOf_iff n a).mp hn, ← hgz]; exact n.gen_val_le hz_int

private theorem gen_lt_omega0_of_isNameOf_finite {n : Name.{u}} {a : SurrealNumber.{u}}
    (hn : n.IsNameOf a) (hLf : n.left.Finite) (hRf : n.right.Finite)
    (hL : ∀ x ∈ n.left, gen x < Ordinal.omega0)
    (hR : ∀ y ∈ n.right, gen y < Ordinal.omega0) : gen a < Ordinal.omega0 := by
  classical
  have hS : (n.left ∪ n.right).Finite := hLf.union hRf
  let deg : SurrealNumber.{u} → ℕ := fun z ↦
    if hz : gen z < Ordinal.omega0 then Classical.choose (Ordinal.lt_omega0.mp hz) + 1 else 0
  have hm : ∀ z ∈ n.left ∪ n.right, gen z < ((hS.toFinset.sup deg : ℕ) : Ordinal.{u}) := by
    intro z hz; have hω : gen z < Ordinal.omega0 := hz.elim (hL z) (hR z)
    have hlt : Classical.choose (Ordinal.lt_omega0.mp hω) < deg z := by
      simp only [deg, dite_eq_left hω, lt_add_iff_pos_right]; exact Nat.zero_lt_one
    rw [Classical.choose_spec (Ordinal.lt_omega0.mp hω)]
    exact_mod_cast lt_of_lt_of_le hlt (Finset.le_sup (hS.mem_toFinset.mpr hz))
  exact lt_of_le_of_lt (gen_le_of_isNameOf hn _ (fun x hx ↦ hm x (Or.inl hx))
    (fun y hy ↦ hm y (Or.inr hy))) (Ordinal.lt_omega0.mpr ⟨_, rfl⟩)

/-- Every dyadic rational `k * 2⁻ʰ` has finite generation (`gen < ω`). -/
theorem dyadic_mem_totalOmega (k : ℤ) (h : ℕ) :
    gen ((k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h) < Ordinal.omega0 := by
  induction h generalizing k with
  | zero => simpa only [pow_zero, mul_one] using intCast_mem_totalOmega k
  | succ h ih =>
    rcases Int.even_or_odd' k with ⟨q, rfl | rfl⟩
    · have heq : ((2 * q : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ (h + 1) =
          (q : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h := by
        push_cast; rw [pow_succ, show 2 * (q : SurrealNumber.{u}) * (two⁻¹ ^ h * two⁻¹) =
          (q : SurrealNumber.{u}) * two⁻¹ ^ h * (2 * two⁻¹) by ring, two_mul_two_inv, mul_one]
      rw [heq]; exact ih q
    · exact gen_lt_omega0_of_isNameOf_finite (half_pow_isNameOf h q)
        (dyadicStepName_left q h ▸ Set.finite_singleton _)
        (dyadicStepName_right q h ▸ Set.finite_singleton _)
        (by rw [dyadicStepName_left]; rintro _ rfl; exact ih q)
        (by rw [dyadicStepName_right]; rintro _ rfl; exact ih (q + 1))

private def singletonPairName (a b : SurrealNumber.{u}) (hab : a < b) : Name.{u} where
  left := {a}; right := {b}; small_left := small_single a; small_right := small_single b
  lt := by rw [setLtSet_def]; rintro _ rfl _ rfl; exact hab

private theorem isNameOf_singleton_of_adjacent {n : ℕ} {x : SurrealNumber.{u}} (hx : gen x = n)
    {a b : SurrealNumber.{u}} (ha : a < x) (hb : x < b)
    (hadj : ∀ t : Total (n : Ordinal.{u}), t.val ≤ a ∨ b ≤ t.val) :
    (singletonPairName a b (lt_trans ha hb)).IsNameOf x := by
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right]; dsimp only [singletonPairName]
  refine ⟨⟨by rintro _ rfl; exact ha, by rintro _ rfl; exact hb⟩,
    fun t ht ↦ ⟨a, rfl, (hadj ⟨t.val, hx ▸ t.gen_lt⟩).resolve_right
      (fun hbt ↦ not_lt_of_ge hbt (lt_of_le_of_lt (mem_leftSet_iff.mp ht) hb))⟩,
    fun t ht ↦ ⟨b, rfl, (hadj ⟨t.val, hx ▸ t.gen_lt⟩).resolve_left
      (fun hta ↦ not_lt_of_ge hta (lt_trans ha (mem_rightSet_iff.mp ht)))⟩⟩

private theorem dyadic_of_adjacent_split {n : ℕ} {x a b : SurrealNumber.{u}}
    (hx : gen x = (n : Ordinal.{u})) (hax : a < x) (hxb : x < b)
    (hadj : ∀ w : Total (n : Ordinal.{u}), w.val ≤ a ∨ b ≤ w.val)
    (hstep : ∃ (k : ℤ) (h : ℕ), a = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h ∧
      b = ((k + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h) :
    ∃ (k : ℤ) (h : ℕ), a = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h ∧
      x = ((2 * k + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ (h + 1) ∧
      b = ((k + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h := by
  obtain ⟨k, h, ha_eq, hb_eq⟩ := hstep
  have hname_x := isNameOf_singleton_of_adjacent hx hax hxb hadj
  have hname_eq : singletonPairName a b (lt_trans hax hxb) = dyadicStepName k h := by
    ext z <;> simp [singletonPairName, ha_eq, hb_eq]
  rw [hname_eq] at hname_x
  exact ⟨k, h, ha_eq, by
    rw [← (Name.isNameOf_iff _ _).mp hname_x, (Name.isNameOf_iff _ _).mp (half_pow_isNameOf h k)],
    hb_eq⟩

private theorem dyadicGenInvariant_holds (m : ℕ) :
    (∀ t : Total ((m + 1 : ℕ) : Ordinal.{u}),
      ∃ (k : ℤ) (h : ℕ), t.val = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h) ∧
    (∀ u v : Total ((m + 1 : ℕ) : Ordinal.{u}), u.val < v.val →
      (∀ w : Total ((m + 1 : ℕ) : Ordinal.{u}), w.val ≤ u.val ∨ v.val ≤ w.val) →
      ∃ (k : ℤ) (h : ℕ), u.val = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h ∧
        v.val = ((k + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h) := by
  classical
  induction m with
  | zero =>
    have hz : ∀ w : Total ((1 : ℕ) : Ordinal.{u}), w.val = 0 := fun w ↦
      eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp (by simpa using w.gen_lt))
    refine ⟨fun t ↦ ⟨0, 0, by simp [hz t]⟩, fun u v huv _ ↦ ?_⟩
    exact False.elim (lt_irrefl (0 : SurrealNumber.{u}) (by rwa [hz u, hz v] at huv))
  | succ m ih =>
    let Tm : Finset SurrealNumber.{u} :=
      Finset.univ.image (Total.val : Total ((m + 1 : ℕ) : Ordinal.{u}) → SurrealNumber.{u})
    have hTm : ∀ z : SurrealNumber.{u}, z ∈ Tm ↔ gen z < ((m + 1 : ℕ) : Ordinal.{u}) := fun z ↦
      Finset.mem_image.trans ⟨fun ⟨t, _, ht⟩ ↦ ht ▸ t.gen_lt, fun hz ↦ ⟨⟨z, hz⟩, by simp, rfl⟩⟩
    have hm_bd : ∀ t : Total ((m + 1 : ℕ) : Ordinal.{u}), t.val ≤ ((m : ℤ) : SurrealNumber.{u}) :=
      fun t ↦ by
        have hc := mem_closedInterval_gen_le_natCast m
          (Order.lt_add_one_iff.mp (by simpa only [Nat.cast_succ] using t.gen_lt))
        rw [mem_closedInterval_iff] at hc; exact_mod_cast hc.2
    have hadj_LR : ∀ (x a b : SurrealNumber.{u}), (∀ z ∈ Tm.filter (· ≤ x), z ≤ a) →
        (∀ z ∈ Tm.filter (x < ·), b ≤ z) →
        ∀ w : Total ((m + 1 : ℕ) : Ordinal.{u}), w.val ≤ a ∨ b ≤ w.val := fun x a b ha hb w ↦
      (le_or_gt w.val x).imp
        (fun h ↦ ha w.val (Finset.mem_filter.mpr ⟨(hTm w.val).mpr w.gen_lt, h⟩))
        (fun h ↦ hb w.val (Finset.mem_filter.mpr ⟨(hTm w.val).mpr w.gen_lt, h⟩))
    have hright_adj : ∀ u v : Total ((m + 1 + 1 : ℕ) : Ordinal.{u}), u.val < v.val →
        gen u.val < ((m + 1 : ℕ) : Ordinal.{u}) → gen v.val = ((m + 1 : ℕ) : Ordinal.{u}) →
        (∀ w : Total ((m + 1 + 1 : ℕ) : Ordinal.{u}), w.val ≤ u.val ∨ v.val ≤ w.val) →
        ∃ (k : ℤ) (h : ℕ), u.val = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h ∧
          v.val = ((k + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h := by
      intro u v huv hu_lt hv_eq hadj
      let x := v.val; let Lf := Tm.filter (· ≤ x); let Rf := Tm.filter (x < ·)
      have hu_mem : u.val ∈ Lf := Finset.mem_filter.mpr ⟨(hTm u.val).mpr hu_lt, le_of_lt huv⟩
      let a := Lf.max' ⟨_, hu_mem⟩
      have ha_mem := Finset.mem_filter.mp (Finset.max'_mem Lf ⟨_, hu_mem⟩)
      have ha_gen := (hTm a).mp ha_mem.1
      have hax : a < x := lt_of_le_of_gen_lt (hv_eq.symm ▸ ha_gen) ha_mem.2
      have hua_eq : u.val = a := (eq_or_lt_of_le (Finset.le_max' Lf u.val hu_mem)).resolve_right
        fun hlt ↦ (hadj ⟨a, lt_trans ha_gen (Nat.cast_lt.mpr (Nat.lt_succ_self _))⟩).elim
          (fun h1 ↦ not_lt_of_ge h1 hlt) (fun h2 ↦ not_lt_of_ge h2 hax)
      by_cases hR : Rf.Nonempty
      · let b := Rf.min' hR; have hb_mem := Finset.mem_filter.mp (Finset.min'_mem Rf hR)
        have hadj_ab := hadj_LR x a b (fun _ ↦ Finset.le_max' Lf _) (fun _ ↦ Finset.min'_le Rf _)
        obtain ⟨k, h, ha_eq, hx_eq, _⟩ := dyadic_of_adjacent_split hv_eq hax hb_mem.2 hadj_ab
          (ih.2 ⟨a, ha_gen⟩ ⟨b, (hTm b).mp hb_mem.1⟩ (lt_trans hax hb_mem.2) hadj_ab)
        refine ⟨2 * k, h + 1, ?_, hx_eq⟩
        rw [hua_eq, ha_eq]; push_cast; rw [pow_succ, show (k : SurrealNumber.{u}) * two⁻¹ ^ h =
          (k : SurrealNumber.{u}) * two⁻¹ ^ h * (2 * two⁻¹) by rw [two_mul_two_inv, mul_one]]
        ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        have hle : ∀ t : Total ((m + 1 : ℕ) : Ordinal.{u}), t.val ≤ x := fun t ↦ by_contra fun h ↦
          Finset.notMem_empty t.val
            (hR ▸ Finset.mem_filter.mpr ⟨(hTm _).mpr t.gen_lt, not_le.mp h⟩)
        have hx_eq : v.val = (((m + 1 : ℕ) : ℤ) : SurrealNumber.{u}) :=
          ext_of_gen_eq (by rw [hv_eq, gen_intCast, Int.natAbs_natCast]) fun w hw ↦
            iff_of_true (hle ⟨w, hv_eq ▸ hw⟩)
              (le_of_lt (lt_of_le_of_lt (hm_bd ⟨w, hv_eq ▸ hw⟩) (by push_cast; linarith)))
        have hma : ((m : ℤ) : SurrealNumber.{u}) ≤ a := Finset.le_max' Lf _ (Finset.mem_filter.mpr
          ⟨(hTm _).mpr
              (by rw [gen_intCast, Int.natAbs_natCast]; exact Nat.cast_lt.mpr (by omega)),
            le_of_lt (by change _ < v.val; rw [hx_eq]; push_cast; linarith)⟩)
        exact ⟨m, 0, by
            rw [pow_zero, mul_one]; exact hua_eq.trans (le_antisymm (hm_bd ⟨a, ha_gen⟩) hma),
          by rw [pow_zero, mul_one, hx_eq]; push_cast; rfl⟩
    have hadj_succ : ∀ u v : Total ((m + 1 + 1 : ℕ) : Ordinal.{u}), u.val < v.val →
        (∀ w : Total ((m + 1 + 1 : ℕ) : Ordinal.{u}), w.val ≤ u.val ∨ v.val ≤ w.val) →
        ∃ (k : ℤ) (h : ℕ), u.val = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h ∧
          v.val = ((k + 1 : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h := by
      have hsplit : ∀ w : Total ((m + 1 + 1 : ℕ) : Ordinal.{u}),
          gen w.val < ((m + 1 : ℕ) : Ordinal.{u}) ∨ gen w.val = ((m + 1 : ℕ) : Ordinal.{u}) :=
        fun w ↦ lt_or_eq_of_le (Order.lt_add_one_iff.mp (by simpa [Nat.cast_succ] using w.gen_lt))
      intro u v huv hadj
      rcases hsplit u with hu_lt | hu_eq <;> rcases hsplit v with hv_lt | hv_eq
      · exact ih.2 ⟨u.val, hu_lt⟩ ⟨v.val, hv_lt⟩ huv
          (fun w ↦ hadj ⟨w.val, lt_trans w.gen_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))⟩)
      · exact hright_adj u v huv hu_lt hv_eq hadj
      · obtain ⟨k, h, hnv, hnu⟩ := hright_adj ⟨-v.val, by simpa only [gen_neg] using v.gen_lt⟩
          ⟨-u.val, by simpa only [gen_neg] using u.gen_lt⟩ (neg_lt_neg huv)
          (by simpa only [gen_neg] using hv_lt) (by simpa only [gen_neg] using hu_eq)
          fun w ↦ (hadj ⟨-w.val, by simpa only [gen_neg] using w.gen_lt⟩).elim
            (fun h1 ↦ Or.inr (neg_le.mp h1)) (fun h2 ↦ Or.inl (le_neg.mp h2))
        change -v.val = _ at hnv; change -u.val = _ at hnu
        refine ⟨-k - 1, h, ?_, ?_⟩ <;>
          [rw [← neg_neg u.val, hnu]; rw [← neg_neg v.val, hnv]] <;> push_cast <;> ring
      · obtain ⟨z, hz_gen, huz, hzv⟩ := exists_older_between (hu_eq.trans hv_eq.symm) huv
        exact (hadj ⟨z, lt_trans (hu_eq ▸ hz_gen) (Nat.cast_lt.mpr (Nat.lt_succ_self _))⟩).elim
          (fun h1 ↦ False.elim (not_lt_of_ge h1 huz)) (fun h2 ↦ False.elim (not_lt_of_ge h2 hzv))
    refine ⟨fun t ↦ ?_, hadj_succ⟩
    let B : Finset SurrealNumber.{u} := (Finset.univ.image
      (Total.val : Total ((m + 1 + 1 : ℕ) : Ordinal.{u}) → SurrealNumber.{u})).filter (t.val < ·)
    by_cases hB : B.Nonempty
    · have hm := Finset.mem_filter.mp (Finset.min'_mem B hB)
      obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp hm.1
      obtain ⟨k, h, htk, _⟩ := hadj_succ t v (hv_eq ▸ hm.2) fun w ↦
        (le_or_gt w.val t.val).imp_right fun htw ↦ hv_eq ▸ Finset.min'_le B w.val
          (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩, htw⟩)
      exact ⟨k, h, htk⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hle_max : ∀ w : Total ((m + 1 + 1 : ℕ) : Ordinal.{u}), w.val ≤ t.val := fun w ↦
        by_contra fun h ↦ Finset.notMem_empty w.val (hB ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩, not_le.mp h⟩)
      have hc := mem_closedInterval_gen_le_natCast (m + 1) (Order.lt_add_one_iff.mp
        (by simpa only [Nat.cast_succ] using t.gen_lt))
      rw [mem_closedInterval_iff] at hc
      exact ⟨((m + 1 : ℕ) : ℤ), 0, by
        rw [pow_zero, mul_one, Int.cast_natCast]
        exact le_antisymm hc.2 (hle_max ⟨((m + 1 : ℕ) : SurrealNumber.{u}), by
          rw [gen_natCast]; exact_mod_cast Nat.lt_succ_self (m + 1)⟩)⟩

/-- Every surreal number of finite generation is a dyadic rational `k * 2⁻ʰ`. -/
theorem mem_dyadics_of_gen_lt_nat (n : ℕ) {x : SurrealNumber.{u}} (hx : gen x < n) :
    ∃ (k : ℤ) (h : ℕ), x = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h := by
  cases n with
  | zero => exact False.elim (not_lt_zero (by simpa only [Nat.cast_zero] using hx))
  | succ m => exact (dyadicGenInvariant_holds m).1 ⟨x, hx⟩

/-- `T_ω` coincides with the dyadic rationals `ℤ[1/2]` (`Conway.tex` lines 766–767). -/
theorem mem_totalOmega_iff_dyadic {x : SurrealNumber.{u}} :
    gen x < Ordinal.omega0 ↔
      ∃ (k : ℤ) (h : ℕ), x = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h :=
  ⟨fun hx ↦ let ⟨n, hn⟩ := Ordinal.lt_omega0.mp hx
    mem_dyadics_of_gen_lt_nat (n + 1) (by rw [hn]; exact_mod_cast Nat.lt_succ_self n),
   fun ⟨k, h, hx⟩ ↦ hx ▸ dyadic_mem_totalOmega k h⟩

theorem totalOmega_closed_neg {a : SurrealNumber.{u}} (ha : gen a < Ordinal.omega0) :
    gen (-a) < Ordinal.omega0 := by rwa [gen_neg]

theorem totalOmega_closed_add {a b : SurrealNumber.{u}}
    (ha : gen a < Ordinal.omega0) (hb : gen b < Ordinal.omega0) :
    gen (a + b) < Ordinal.omega0 := by
  obtain ⟨k₁, h₁, rfl⟩ := mem_totalOmega_iff_dyadic.mp ha
  obtain ⟨k₂, h₂, rfl⟩ := mem_totalOmega_iff_dyadic.mp hb
  have hpow : ∀ (k : ℤ) (p q : ℕ), (k : SurrealNumber.{u}) * two⁻¹ ^ p =
      ((k * (2 : ℤ) ^ q : ℤ) : SurrealNumber.{u}) * two⁻¹ ^ (p + q) := fun k p q ↦ by
    push_cast; rw [pow_add, show (k : SurrealNumber.{u}) * two⁻¹ ^ p =
      (k : SurrealNumber.{u}) * two⁻¹ ^ p * ((2 : SurrealNumber.{u}) * two⁻¹) ^ q by
      rw [two_mul_two_inv, one_pow, mul_one], mul_pow]; ring
  rw [show (k₁ : SurrealNumber.{u}) * two⁻¹ ^ h₁ + (k₂ : SurrealNumber.{u}) * two⁻¹ ^ h₂ =
      ((k₁ * (2 : ℤ) ^ h₂ + k₂ * (2 : ℤ) ^ h₁ : ℤ) : SurrealNumber.{u}) *
        (two⁻¹ : SurrealNumber.{u}) ^ (h₁ + h₂) by
    rw [hpow k₁ h₁ h₂, hpow k₂ h₂ h₁, add_comm h₂ h₁]; push_cast; ring]
  exact dyadic_mem_totalOmega _ (h₁ + h₂)

theorem totalOmega_closed_mul {a b : SurrealNumber.{u}}
    (ha : gen a < Ordinal.omega0) (hb : gen b < Ordinal.omega0) :
    gen (a * b) < Ordinal.omega0 := by
  obtain ⟨k₁, h₁, rfl⟩ := mem_totalOmega_iff_dyadic.mp ha
  obtain ⟨k₂, h₂, rfl⟩ := mem_totalOmega_iff_dyadic.mp hb
  rw [show ((k₁ : SurrealNumber.{u}) * two⁻¹ ^ h₁) * ((k₂ : SurrealNumber.{u}) * two⁻¹ ^ h₂) =
      ((k₁ * k₂ : ℤ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ (h₁ + h₂) by
    push_cast; rw [pow_add]; ring]
  exact dyadic_mem_totalOmega (k₁ * k₂) (h₁ + h₂)

theorem totalOmega_closed_half {a : SurrealNumber.{u}} (ha : gen a < Ordinal.omega0) :
    gen (half * a) < Ordinal.omega0 :=
  totalOmega_closed_mul (by rw [gen_half]; exact Ordinal.lt_omega0.mpr ⟨2, rfl⟩) ha

/-- The subring `T_ω` of `SurrealNumber.{u}` consisting of all finite-generation (dyadic)
numbers (`Conway.tex` line 766). -/
def dyadicSubring : Subring SurrealNumber.{u} where
  carrier := totalOmega.{u}
  zero_mem' := by rw [mem_totalOmega_iff, gen_zero]; exact Ordinal.lt_omega0.mpr ⟨0, by simp⟩
  one_mem' := by rw [mem_totalOmega_iff, gen_one]; exact Ordinal.lt_omega0.mpr ⟨1, by simp⟩
  add_mem' := totalOmega_closed_add
  neg_mem' := totalOmega_closed_neg
  mul_mem' := totalOmega_closed_mul

@[simp] theorem mem_dyadicSubring_iff {x : SurrealNumber.{u}} :
    x ∈ dyadicSubring.{u} ↔ gen x < Ordinal.omega0 := Iff.rfl

theorem mem_dyadicSubring_iff_dyadic {x : SurrealNumber.{u}} :
    x ∈ dyadicSubring.{u} ↔
      ∃ (k : ℤ) (h : ℕ), x = (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h :=
  mem_totalOmega_iff_dyadic

/-- If `a ∈ T_ω`, then its half `a / 2` also belongs to `T_ω` (`Conway.tex` line 767). -/
theorem half_mul_mem_dyadicSubring {a : SurrealNumber.{u}} (ha : a ∈ dyadicSubring.{u}) :
    half * a ∈ dyadicSubring.{u} := totalOmega_closed_half ha

/-- Canonical ring homomorphism from `Localization.Away (2 : ℤ)` to `SurrealNumber.{u}`. -/
noncomputable def dyadicToSurreal : Localization.Away (2 : ℤ) →+* SurrealNumber.{u} :=
  Localization.awayLift (Int.castRingHom SurrealNumber.{u}) 2
    (isUnit_iff_exists_inv.mpr ⟨two⁻¹, by norm_cast; exact two_mul_two_inv⟩)

/-- Canonical ring homomorphism from `Localization.Away (2 : ℤ)` to `ℝ`. -/
noncomputable def dyadicToReal : Localization.Away (2 : ℤ) →+* ℝ :=
  Localization.awayLift (Int.castRingHom ℝ) 2 (isUnit_iff_exists_inv.mpr ⟨(2 : ℝ)⁻¹, by norm_num⟩)

private def dyadicMk (k : ℤ) (h : ℕ) : Localization.Away (2 : ℤ) :=
  Localization.mk k ⟨(2 : ℤ) ^ h, (Submonoid.mem_powers_iff _ _).mpr ⟨h, rfl⟩⟩

theorem dyadicToSurreal_mk (k : ℤ) (h : ℕ) :
    dyadicToSurreal
        (Localization.mk k ⟨(2 : ℤ) ^ h, (Submonoid.mem_powers_iff _ _).mpr ⟨h, rfl⟩⟩) =
      (k : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ h := by
  rw [dyadicToSurreal]
  simpa using Localization.awayLift_mk (Int.castRingHom SurrealNumber.{u}) 2 k two⁻¹
    (by norm_cast; exact two_mul_two_inv) h

theorem dyadicToReal_mk (k : ℤ) (h : ℕ) :
    dyadicToReal (Localization.mk k ⟨(2 : ℤ) ^ h, (Submonoid.mem_powers_iff _ _).mpr ⟨h, rfl⟩⟩) =
      (k : ℝ) * (2 : ℝ)⁻¹ ^ h := by
  rw [dyadicToReal]
  simpa using Localization.awayLift_mk (Int.castRingHom ℝ) 2 k (2 : ℝ)⁻¹ (by norm_num) h

private theorem dyadic_mk_surjective (x : Localization.Away (2 : ℤ)) :
    ∃ (k : ℤ) (h : ℕ), x = dyadicMk k h := by
  refine Localization.induction_on x fun ⟨k, s⟩ ↦ ?_; obtain ⟨h, hh⟩ := s.2
  exact ⟨k, h, by rw [dyadicMk, show s = ⟨(2 : ℤ) ^ h, _⟩ from Subtype.ext hh.symm]⟩

theorem dyadicToSurreal_injective :
    Function.Injective (dyadicToSurreal : Localization.Away (2 : ℤ) → SurrealNumber.{u}) := by
  rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨k, h, rfl⟩ := dyadic_mk_surjective x
  rw [dyadicMk, dyadicToSurreal_mk] at hx
  have hkZ : k = 0 := Int.cast_eq_zero.mp
    ((mul_eq_zero.mp hx).resolve_right (pow_ne_zero h (ne_of_gt two_inv_pos)))
  subst hkZ; exact Localization.mk_zero _

theorem dyadicToSurreal_range :
    Set.range (dyadicToSurreal : Localization.Away (2 : ℤ) → SurrealNumber.{u}) =
      dyadicSubring.{u} := by
  ext x; simp only [Set.mem_range, SetLike.mem_coe, mem_dyadicSubring_iff_dyadic]
  exact ⟨fun ⟨d, hd⟩ ↦ let ⟨k, h, hdk⟩ := dyadic_mk_surjective d
      ⟨k, h, hd ▸ hdk ▸ dyadicToSurreal_mk k h⟩,
    fun ⟨k, h, hx⟩ ↦ ⟨dyadicMk k h, hx ▸ dyadicToSurreal_mk k h⟩⟩

/-- Ring isomorphism between `Localization.Away (2 : ℤ)` and `dyadicSubring`. -/
noncomputable def dyadicRingEquiv : Localization.Away (2 : ℤ) ≃+* dyadicSubring.{u} :=
  RingEquiv.ofBijective (dyadicToSurreal.codRestrict dyadicSubring.{u} fun d ↦
    SetLike.mem_coe.mp (dyadicToSurreal_range ▸ Set.mem_range_self d))
    ⟨fun _ _ h ↦ dyadicToSurreal_injective (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦
      let ⟨d, hd⟩ := Set.mem_range.mp (dyadicToSurreal_range.symm ▸ hx); ⟨d, Subtype.ext hd⟩⟩

private theorem dyadic_clear_denom {R : Type*} [CommRing R] (inv2 : R) (h2 : (2 : R) * inv2 = 1)
    (k : ℤ) (a b : ℕ) :
    (k : R) * inv2 ^ a * (2 : R) ^ (a + b) = ((k * (2 : ℤ) ^ b : ℤ) : R) := by
  push_cast; rw [pow_add, show (k : R) * inv2 ^ a * (2 ^ a * 2 ^ b) =
    (k : R) * 2 ^ b * ((2 : R) * inv2) ^ a by rw [mul_pow]; ring, h2, one_pow, mul_one]

private theorem dyadic_le_iff_clear {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (inv2 : R) (h2 : (2 : R) * inv2 = 1) (h02 : (0 : R) < 2)
    (k₁ k₂ : ℤ) (h₁ h₂ : ℕ) : (k₁ : R) * inv2 ^ h₁ ≤ (k₂ : R) * inv2 ^ h₂ ↔
      k₁ * (2 : ℤ) ^ h₂ ≤ k₂ * (2 : ℤ) ^ h₁ := by
  rw [← mul_le_mul_iff_left₀ (pow_pos h02 (h₁ + h₂)), dyadic_clear_denom inv2 h2 k₁ h₁ h₂,
    add_comm h₁ h₂, dyadic_clear_denom inv2 h2 k₂ h₂ h₁, Int.cast_le]

theorem dyadicToSurreal_le_iff_dyadicToReal_le (x y : Localization.Away (2 : ℤ)) :
    (dyadicToSurreal x : SurrealNumber.{u}) ≤ dyadicToSurreal y ↔
      dyadicToReal x ≤ dyadicToReal y := by
  obtain ⟨k₁, h₁, rfl⟩ := dyadic_mk_surjective x; obtain ⟨k₂, h₂, rfl⟩ := dyadic_mk_surjective y
  simp only [dyadicMk, dyadicToSurreal_mk, dyadicToReal_mk]
  exact (dyadic_le_iff_clear two⁻¹ two_mul_two_inv (by positivity) k₁ k₂ h₁ h₂).trans
    (dyadic_le_iff_clear (2 : ℝ)⁻¹ (by norm_num) (by norm_num) k₁ k₂ h₁ h₂).symm

theorem dyadicToSurreal_lt_iff_dyadicToReal_lt (x y : Localization.Away (2 : ℤ)) :
    (dyadicToSurreal x : SurrealNumber.{u}) < dyadicToSurreal y ↔
      dyadicToReal x < dyadicToReal y := by
  simp only [lt_iff_le_not_ge, dyadicToSurreal_le_iff_dyadicToReal_le]

/-! ### 4. Real Numbers Inside `SurrealNumber.{u}` (`Conway.tex` lines 771–775) -/

/-- The set `𝐃 = {1 / 2^n : n ∈ ℕ}` of dyadic unit fractions (`Conway.tex` line 772). -/
noncomputable def dyadicPowHalfSet : Set SurrealNumber.{u} :=
  Set.range (fun n : ℕ ↦ (two⁻¹ : SurrealNumber.{u}) ^ n)

@[simp] theorem mem_dyadicPowHalfSet_iff {x : SurrealNumber.{u}} :
    x ∈ dyadicPowHalfSet.{u} ↔ ∃ n : ℕ, (two⁻¹ : SurrealNumber.{u}) ^ n = x := Set.mem_range

private instance small_dyadicPowHalfSet : Small.{u} dyadicPowHalfSet.{u} :=
  let _ : Small.{u} ℕ :=
    small_of_injective (ULift.up_injective : Function.Injective (ULift.up : ℕ → ULift.{u} ℕ))
  small_range _

/-- Setwise difference `a - Y = {a - y | y ∈ Y}` (`Conway.tex` line 774). -/
noncomputable def elSubSet (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) :
    Set SurrealNumber.{u} := (a - ·) '' Y

theorem elSubSet_def (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) :
    elSubSet a Y = (a - ·) '' Y := by rfl

@[simp] theorem mem_elSubSet_iff {a : SurrealNumber.{u}} {Y : Set SurrealNumber.{u}}
    {z : SurrealNumber.{u}} : z ∈ elSubSet a Y ↔ ∃ y ∈ Y, a - y = z := Set.mem_image _ _ _

instance small_elSubSet (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) [Small.{u} Y] :
    Small.{u} (elSubSet a Y) := small_image (a - ·) Y

/-- Haddad's dyadic approximation name `{a - 𝐃 | a + 𝐃}` (`Conway.tex` line 774). -/
noncomputable def realApproxName (a : SurrealNumber.{u}) : Name.{u} where
  left := elSubSet a dyadicPowHalfSet.{u}; right := elAddSet a dyadicPowHalfSet.{u}
  small_left := small_elSubSet a dyadicPowHalfSet.{u}
  small_right := small_elAddSet a dyadicPowHalfSet.{u}
  lt := by
    rw [setLtSet_def]; intro x hx y hy
    simp only [mem_elSubSet_iff, mem_elAddSet_iff, mem_dyadicPowHalfSet_iff] at hx hy
    rcases hx with ⟨_, ⟨m, rfl⟩, rfl⟩; rcases hy with ⟨_, ⟨n, rfl⟩, rfl⟩
    linarith [pow_pos two_inv_pos.{u} m, pow_pos two_inv_pos.{u} n]

@[simp] theorem realApproxName_left (a : SurrealNumber.{u}) :
    (realApproxName a).left = elSubSet a dyadicPowHalfSet.{u} := by rfl

@[simp] theorem realApproxName_right (a : SurrealNumber.{u}) :
    (realApproxName a).right = elAddSet a dyadicPowHalfSet.{u} := by rfl

/-- A Conway number `a` is real when bounded by an integer and named by `{a - 𝐃 | a + 𝐃}`
(`Conway.tex` lines 773–774). -/
def IsReal (a : SurrealNumber.{u}) : Prop :=
  (∃ n : ℕ, -(n : SurrealNumber.{u}) ≤ a ∧ a ≤ n) ∧ (realApproxName a).IsNameOf a

theorem isReal_def (a : SurrealNumber.{u}) : IsReal a =
    ((∃ n : ℕ, -(n : SurrealNumber.{u}) ≤ a ∧ a ≤ n) ∧ (realApproxName a).IsNameOf a) := by rfl

theorem isReal_iff (a : SurrealNumber.{u}) : IsReal a ↔
    (∃ n : ℕ, -(n : SurrealNumber.{u}) ≤ a ∧ a ≤ n) ∧ (realApproxName a).IsNameOf a := Iff.rfl

private theorem isNameOf_realApproxName_iff {a : SurrealNumber.{u}} :
    (realApproxName a).IsNameOf a ↔
      (∀ t ∈ leftSet a, ∃ n : ℕ, t.val ≤ a - (two⁻¹ : SurrealNumber.{u}) ^ n) ∧
      (∀ t ∈ rightSet a, ∃ n : ℕ, a + (two⁻¹ : SurrealNumber.{u}) ^ n ≤ t.val) := by
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right, realApproxName_left, realApproxName_right]
  simp only [mem_elSubSet_iff, mem_elAddSet_iff, mem_dyadicPowHalfSet_iff]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hle⟩ := h1 t ht; exact ⟨n, hle⟩
  · obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hle⟩ := h2 t ht; exact ⟨n, hle⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; linarith [pow_pos two_inv_pos.{u} n]
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; linarith [pow_pos two_inv_pos.{u} n]
  · exact fun t ht ↦ let ⟨n, hle⟩ := h1 t ht; ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hle⟩
  · exact fun t ht ↦ let ⟨n, hle⟩ := h2 t ht; ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hle⟩

private theorem exists_dyadicRat_btwn {x y : ℝ} (hxy : x < y) :
    ∃ d : Localization.Away (2 : ℤ), x < dyadicToReal d ∧ dyadicToReal d < y := by
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hxy) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let k : ℤ := ⌊x * (2 : ℝ) ^ h⌋ + 1
  have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ h := by positivity
  have h1 : (2 : ℝ) ^ h * (2 : ℝ)⁻¹ ^ h = 1 := by rw [← mul_pow]; norm_num
  refine ⟨dyadicMk k h, ?_, ?_⟩ <;> rw [dyadicMk, dyadicToReal_mk]
  · have hlt : x * (2 : ℝ) ^ h < k := by dsimp [k]; push_cast; exact Int.lt_floor_add_one _
    calc x = (x * (2 : ℝ) ^ h) * (2 : ℝ)⁻¹ ^ h := by rw [mul_assoc, h1, mul_one]
      _ < (k : ℝ) * (2 : ℝ)⁻¹ ^ h := mul_lt_mul_of_pos_right hlt hp
  · have hle : (k : ℝ) ≤ x * (2 : ℝ) ^ h + 1 := by
      dsimp [k]; push_cast; linarith [Int.floor_le (x * (2 : ℝ) ^ h)]
    have h2 := mul_le_mul_of_nonneg_right hle (le_of_lt hp)
    rw [add_mul, one_mul, mul_assoc, h1, mul_one] at h2; linarith

private instance small_localizationAwayTwo : Small.{u} (Localization.Away (2 : ℤ)) :=
  small_of_injective
    (ULift.up_injective : Function.Injective (ULift.up : Localization.Away (2 : ℤ) → ULift.{u} _))

private noncomputable def realCutName (r : ℝ) : Name.{u} where
  left := {x : SurrealNumber.{u} |
    ∃ d : Localization.Away (2 : ℤ), dyadicToReal d < r ∧ dyadicToSurreal.{u} d = x}
  right := {y : SurrealNumber.{u} |
    ∃ d : Localization.Away (2 : ℤ), r < dyadicToReal d ∧ dyadicToSurreal.{u} d = y}
  small_left := small_subset fun _ hx ↦
    let ⟨d, _, hd⟩ := Set.mem_ofPred_eq.mp hx; Set.mem_range.mpr ⟨d, hd⟩
  small_right := small_subset fun _ hy ↦
    let ⟨d, _, hd⟩ := Set.mem_ofPred_eq.mp hy; Set.mem_range.mpr ⟨d, hd⟩
  lt := by
    rw [setLtSet_def]; intro _ hx _ hy
    rcases Set.mem_ofPred_eq.mp hx with ⟨d₁, h₁, rfl⟩
    rcases Set.mem_ofPred_eq.mp hy with ⟨d₂, h₂, rfl⟩
    exact (dyadicToSurreal_lt_iff_dyadicToReal_lt d₁ d₂).mpr (lt_trans h₁ h₂)

private theorem mem_realCutName_left {r : ℝ} {x : SurrealNumber.{u}} :
    x ∈ (realCutName.{u} r).left ↔
      ∃ d : Localization.Away (2 : ℤ), dyadicToReal d < r ∧ dyadicToSurreal.{u} d = x := Iff.rfl

private theorem mem_realCutName_right {r : ℝ} {y : SurrealNumber.{u}} :
    y ∈ (realCutName.{u} r).right ↔
      ∃ d : Localization.Away (2 : ℤ), r < dyadicToReal d ∧ dyadicToSurreal.{u} d = y := Iff.rfl

private noncomputable def realMapFun (r : ℝ) : SurrealNumber.{u} := (realCutName.{u} r).val

private theorem gen_realMapFun_le (r : ℝ) : gen (realMapFun.{u} r) ≤ Ordinal.omega0.{u} := by
  refine gen_le_of_isNameOf ((Name.isNameOf_iff _ _).mpr rfl) Ordinal.omega0.{u} ?_ ?_ <;>
    exact fun _ hx ↦ let ⟨d, _, hd⟩ := Set.mem_ofPred_eq.mp hx; hd ▸ (by
      rw [← mem_dyadicSubring_iff, ← SetLike.mem_coe, ← dyadicToSurreal_range]; exact ⟨d, rfl⟩)

private theorem dyadic_lt_realMapFun {d : Localization.Away (2 : ℤ)} {r : ℝ}
    (hdr : dyadicToReal d < r) : (dyadicToSurreal.{u} d : SurrealNumber.{u}) < realMapFun r :=
  (setLtEl_def.mp (mem_setOpenInterval_iff.mp (realCutName r).val_mem_setOpenInterval).1) _
    (mem_realCutName_left.mpr ⟨d, hdr, rfl⟩)

private theorem realMapFun_lt_dyadic {r : ℝ} {d : Localization.Away (2 : ℤ)}
    (hrd : r < dyadicToReal d) : realMapFun.{u} r < (dyadicToSurreal d : SurrealNumber.{u}) :=
  (elLtSet_def.mp (mem_setOpenInterval_iff.mp (realCutName r).val_mem_setOpenInterval).2) _
    (mem_realCutName_right.mpr ⟨d, hrd, rfl⟩)

private theorem realMapFun_dyadic (d : Localization.Away (2 : ℤ)) :
    realMapFun.{u} (dyadicToReal d) = dyadicToSurreal.{u} d := by
  have hn : (realCutName.{u} (dyadicToReal d)).IsNameOf (dyadicToSurreal d) := by
    rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
      cutOf_right]
    have hd_gen : gen (dyadicToSurreal.{u} d : SurrealNumber.{u}) < Ordinal.omega0.{u} := by
      rw [← mem_dyadicSubring_iff, ← SetLike.mem_coe, ← dyadicToSurreal_range]; exact ⟨d, rfl⟩
    have hmem : ∀ t : Total (gen (dyadicToSurreal.{u} d : SurrealNumber.{u})),
        ∃ d', (dyadicToSurreal.{u} d' : SurrealNumber.{u}) = t.val := fun t ↦
      Set.mem_range.mp (dyadicToSurreal_range.{u}.symm ▸ (lt_trans t.gen_lt hd_gen))
    refine ⟨⟨fun _ hx ↦ let ⟨_, hd', h⟩ := mem_realCutName_left.mp hx
        h ▸ (dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mpr hd',
      fun _ hy ↦ let ⟨_, hd', h⟩ := mem_realCutName_right.mp hy
        h ▸ (dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mpr hd'⟩,
      fun t ht ↦ let ⟨d', hd'⟩ := hmem t; ⟨t.val, mem_realCutName_left.mpr ⟨d',
        (dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mp
          (hd'.symm ▸ lt_of_le_of_gen_lt t.gen_lt (mem_leftSet_iff.mp ht)), hd'⟩, le_rfl⟩,
      fun t ht ↦ let ⟨d', hd'⟩ := hmem t; ⟨t.val, mem_realCutName_right.mpr ⟨d',
        (dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mp
          (hd'.symm ▸ mem_rightSet_iff.mp ht), hd'⟩, le_rfl⟩⟩
  exact (Name.isNameOf_iff _ _).mp hn

private theorem realMapFun_strictMono : StrictMono (realMapFun.{u} : ℝ → SurrealNumber.{u}) := by
  intro r s hrs; obtain ⟨d, hrd, hds⟩ := exists_dyadicRat_btwn hrs
  exact lt_trans (realMapFun_lt_dyadic hrd) (dyadic_lt_realMapFun hds)

private theorem realCutName_neg (r : ℝ) : negName (realCutName.{u} r) = realCutName.{u} (-r) := by
  ext z <;> simp only [negName_left, negName_right, mem_setNeg_iff, mem_realCutName_left,
      mem_realCutName_right] <;> refine ⟨?_, by rintro ⟨d, hd, rfl⟩; exact ⟨dyadicToSurreal (-d),
      ⟨-d, by rw [map_neg]; linarith, rfl⟩, by rw [map_neg, neg_neg]⟩⟩ <;>
    rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩ <;> exact ⟨-d, by rw [map_neg]; linarith, by rw [map_neg]⟩

private theorem realMapFun_neg (r : ℝ) : realMapFun.{u} (-r) = -realMapFun.{u} r := by
  rw [realMapFun, ← realCutName_neg]
  exact (Name.isNameOf_iff (negName (realCutName r)) (-realMapFun.{u} r)).mp
    (negName_isNameOf ((Name.isNameOf_iff (realCutName r) (realMapFun.{u} r)).mpr rfl))

private theorem isCoinitialTo_of_cofinal_setNeg {A B : Set SurrealNumber.{u}}
    (h : IsCofinalTo (setNeg A) (setNeg B)) : IsCoinitialTo A B := by
  rw [isCoinitialTo_iff]; rw [isCofinalTo_iff] at h
  intro b hb; obtain ⟨z, hz, hzb⟩ := h (-b) (mem_setNeg_iff.mpr ⟨b, hb, rfl⟩)
  obtain ⟨a, ha, haz⟩ := mem_setNeg_iff.mp hz
  exact ⟨a, ha, neg_le_neg_iff.mp (by rw [haz]; exact hzb)⟩

private theorem realMapFun_add_cofinal (r s : ℝ) :
    MutuallyCofinal
      (addName (realCutName r) (realCutName s) (realMapFun r) (realMapFun s)
        ((Name.isNameOf_iff _ _).mpr rfl) ((Name.isNameOf_iff _ _).mpr rfl)).left
      (realCutName.{u} (r + s)).left := by
  let a := realMapFun.{u} r; let b := realMapFun.{u} s
  rw [mutuallyCofinal_iff, isCofinalTo_iff, isCofinalTo_iff]
  have hmem : ∀ {p q : ℝ} (dp : Localization.Away (2 : ℤ)), dyadicToReal dp < p →
      ∃ dq : Localization.Away (2 : ℤ), dyadicToReal (dp + dq) < p + q ∧
        realMapFun.{u} q < dyadicToSurreal dq := fun {p q} dp hdp ↦
    let ⟨dq, h1, _⟩ := exists_dyadicRat_btwn (by linarith : q < p + q - dyadicToReal dp)
    ⟨dq, by rw [map_add]; linarith, realMapFun_lt_dyadic h1⟩
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · rw [addName_left, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff] at hz
    rcases hz with ⟨_, hx, rfl⟩ | ⟨_, hy, rfl⟩
    · rcases mem_realCutName_left.mp hx with ⟨d₁, hd₁, rfl⟩
      obtain ⟨d₂, hlt, hbd⟩ := hmem (q := s) d₁ hd₁
      exact ⟨_, mem_realCutName_left.mpr ⟨d₁ + d₂, hlt, rfl⟩,
        by rw [map_add]; exact SurrealNumber.add_le_add le_rfl (le_of_lt hbd)⟩
    · rcases mem_realCutName_left.mp hy with ⟨d₂, hd₂, rfl⟩
      obtain ⟨d₁, hlt, hbd⟩ := hmem (q := r) d₂ hd₂
      exact ⟨_, mem_realCutName_left.mpr ⟨d₁ + d₂, by rwa [add_comm d₁ d₂, add_comm r s], rfl⟩,
        by rw [map_add]; exact SurrealNumber.add_le_add (le_of_lt hbd) le_rfl⟩
  · rcases mem_realCutName_left.mp hx with ⟨d, hd, rfl⟩
    obtain ⟨d₁, _, h2⟩ := exists_dyadicRat_btwn
      (sub_lt_iff_lt_add.mpr hd : dyadicToReal d - s < r)
    refine ⟨dyadicToSurreal d₁ + b, ?_, ?_⟩
    · rw [addName_left, Set.mem_union, mem_setAddEl_iff]
      exact Or.inl ⟨_, mem_realCutName_left.mpr ⟨d₁, h2, rfl⟩, rfl⟩
    · calc (dyadicToSurreal d : SurrealNumber.{u})
          = dyadicToSurreal d₁ + dyadicToSurreal (d - d₁) := by rw [← map_add]; ring_nf
        _ ≤ dyadicToSurreal d₁ + b := SurrealNumber.add_le_add le_rfl
          (le_of_lt (dyadic_lt_realMapFun (by rw [map_sub]; linarith)))

private theorem realMapFun_add (r s : ℝ) :
    realMapFun.{u} (r + s) = realMapFun r + realMapFun s := by
  let a := realMapFun.{u} r; let b := realMapFun.{u} s
  let nadd := addName (realCutName r) (realCutName s) a b
    ((Name.isNameOf_iff _ _).mpr rfl) ((Name.isNameOf_iff _ _).mpr rfl)
  let nadd' := addName (realCutName (-r)) (realCutName (-s)) (realMapFun (-r)) (realMapFun (-s))
    ((Name.isNameOf_iff _ _).mpr rfl) ((Name.isNameOf_iff _ _).mpr rfl)
  have hneg_add : setNeg nadd.right = nadd'.left := by
    ext z; simp only [nadd, nadd', mem_setNeg_iff, addName_right, addName_left, Set.mem_union,
      mem_setAddEl_iff, mem_elAddSet_iff, mem_realCutName_right, mem_realCutName_left,
      realMapFun_neg]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, (⟨_, ⟨d, hd, rfl⟩, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, rfl⟩), rfl⟩ <;>
        [left; right] <;> exact ⟨_, ⟨-d, by rw [map_neg]; linarith, rfl⟩, by rw [map_neg]; abel⟩
    · rintro (⟨_, ⟨d, hd, rfl⟩, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨_, ⟨-d, by rw [map_neg]; linarith, rfl⟩, rfl⟩, by rw [map_neg]; abel⟩
      · exact ⟨_, Or.inr ⟨_, ⟨-d, by rw [map_neg]; linarith, rfl⟩, rfl⟩, by rw [map_neg]; abel⟩
  have hneg_cut : setNeg (realCutName.{u} (r + s)).right = (realCutName.{u} (-r + -s)).left := by
    rw [← negName_left (realCutName (r + s)), realCutName_neg]; ring_nf
  have hR := mutuallyCofinal_iff.mp (realMapFun_add_cofinal (-r) (-s))
  have hsyn := synonymous_of_mutuallyCofinal_mutuallyCoinitial (realMapFun_add_cofinal r s)
    (mutuallyCoinitial_iff.mpr
      ⟨isCoinitialTo_of_cofinal_setNeg (by rw [hneg_add, hneg_cut]; exact hR.1),
       isCoinitialTo_of_cofinal_setNeg (by rw [hneg_add, hneg_cut]; exact hR.2)⟩)
  rw [Name.synonymous_iff] at hsyn
  exact hsyn.symm.trans ((Name.isNameOf_iff nadd (a + b)).mp (addName_isNameOf _ _ a b
    ((Name.isNameOf_iff _ _).mpr rfl) ((Name.isNameOf_iff _ _).mpr rfl)))

private theorem exists_dyadic_mul_approx (r s : ℝ) (dx dy : Localization.Away (2 : ℤ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ lo hi : Localization.Away (2 : ℤ),
      (dyadicToSurreal.{u} lo : SurrealNumber.{u}) ≤
        dyadicToSurreal dx * realMapFun s + realMapFun r * dyadicToSurreal dy -
          dyadicToSurreal dx * dyadicToSurreal dy ∧
      dyadicToSurreal dx * realMapFun s + realMapFun r * dyadicToSurreal dy -
          dyadicToSurreal dx * dyadicToSurreal dy ≤
        (dyadicToSurreal.{u} hi : SurrealNumber.{u}) ∧
      |dyadicToReal lo - (dyadicToReal dx * s + r * dyadicToReal dy -
          dyadicToReal dx * dyadicToReal dy)| ≤ (|dyadicToReal dx| + |dyadicToReal dy|) * δ ∧
      |dyadicToReal hi - (dyadicToReal dx * s + r * dyadicToReal dy -
          dyadicToReal dx * dyadicToReal dy)| ≤ (|dyadicToReal dx| + |dyadicToReal dy|) * δ := by
  obtain ⟨dx₁, _, hdx₁r⟩ := exists_dyadicRat_btwn (sub_lt_self r hδ)
  obtain ⟨dx₂, hdx₂l, _⟩ := exists_dyadicRat_btwn (lt_add_of_pos_right r hδ)
  obtain ⟨dy₁, _, hdy₁r⟩ := exists_dyadicRat_btwn (sub_lt_self s hδ)
  obtain ⟨dy₂, hdy₂l, _⟩ := exists_dyadicRat_btwn (lt_add_of_pos_right s hδ)
  have hmul_bd : ∀ (u w₁ w₂ : Localization.Away (2 : ℤ)) (v : ℝ),
      dyadicToReal w₁ ≤ v → v ≤ dyadicToReal w₂ →
      (dyadicToSurreal.{u} u * dyadicToSurreal (if 0 ≤ dyadicToReal u then w₁ else w₂) :
          SurrealNumber.{u}) ≤ dyadicToSurreal u * realMapFun v ∧
      dyadicToSurreal u * realMapFun v ≤
        dyadicToSurreal u * dyadicToSurreal (if 0 ≤ dyadicToReal u then w₂ else w₁) := by
    intro u w₁ w₂ v h₁ h₂
    by_cases hu : 0 ≤ dyadicToReal u <;> simp only [hu, ↓reduceIte] <;>
      rw [← realMapFun_dyadic w₁, ← realMapFun_dyadic w₂]
    · have hu0 : (0 : SurrealNumber.{u}) ≤ dyadicToSurreal u := by
        simpa only [map_zero] using (dyadicToSurreal_le_iff_dyadicToReal_le 0 u).mpr
          (by rwa [map_zero])
      exact ⟨mul_le_mul_of_nonneg_left (realMapFun_strictMono.monotone h₁) hu0,
        mul_le_mul_of_nonneg_left (realMapFun_strictMono.monotone h₂) hu0⟩
    · have hu0 : (dyadicToSurreal.{u} u : SurrealNumber.{u}) ≤ 0 := by
        simpa only [map_zero] using (dyadicToSurreal_le_iff_dyadicToReal_le u 0).mpr
          (by rw [map_zero]; linarith)
      exact ⟨mul_le_mul_of_nonpos_left (realMapFun_strictMono.monotone h₂) hu0,
        mul_le_mul_of_nonpos_left (realMapFun_strictMono.monotone h₁) hu0⟩
  have hdist : ∀ x' y' : Localization.Away (2 : ℤ),
      |dyadicToReal x' - r| ≤ δ → |dyadicToReal y' - s| ≤ δ →
      |dyadicToReal (dx * y' + x' * dy - dx * dy) - (dyadicToReal dx * s +
        r * dyadicToReal dy - dyadicToReal dx * dyadicToReal dy)| ≤
        (|dyadicToReal dx| + |dyadicToReal dy|) * δ := fun x' y' hx' hy' ↦ by
    rw [show dyadicToReal (dx * y' + x' * dy - dx * dy) - (dyadicToReal dx * s +
        r * dyadicToReal dy - dyadicToReal dx * dyadicToReal dy) = dyadicToReal dx *
        (dyadicToReal y' - s) + (dyadicToReal x' - r) * dyadicToReal dy by
      simp only [map_sub, map_add, map_mul]; ring]
    have := abs_add_le (dyadicToReal dx * (dyadicToReal y' - s))
      ((dyadicToReal x' - r) * dyadicToReal dy)
    rw [abs_mul, abs_mul] at this
    linarith [mul_le_mul_of_nonneg_left hy' (abs_nonneg (dyadicToReal dx)),
      mul_le_mul_of_nonneg_right hx' (abs_nonneg (dyadicToReal dy))]
  obtain ⟨hdxLo, hdxHi⟩ := hmul_bd dx dy₁ dy₂ s (le_of_lt hdy₁r) (le_of_lt hdy₂l)
  obtain ⟨hdyLo, hdyHi⟩ := hmul_bd dy dx₁ dx₂ r (le_of_lt hdx₁r) (le_of_lt hdx₂l)
  simp only [mul_comm (dyadicToSurreal dy)] at hdyLo hdyHi
  let px := if 0 ≤ dyadicToReal dy then dx₁ else dx₂
  let qx := if 0 ≤ dyadicToReal dy then dx₂ else dx₁
  let py := if 0 ≤ dyadicToReal dx then dy₁ else dy₂
  let qy := if 0 ≤ dyadicToReal dx then dy₂ else dy₁
  refine ⟨dx * py + px * dy - dx * dy, dx * qy + qx * dy - dx * dy,
    by simp only [map_sub, map_add, map_mul]; linarith,
    by simp only [map_sub, map_add, map_mul]; linarith,
    hdist _ _ (by dsimp [px]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩)
      (by dsimp [py]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩),
    hdist _ _ (by dsimp [qx]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩)
      (by dsimp [qy]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩)⟩

private theorem realMapFun_mul_cofinal (r s : ℝ) :
    MutuallyCofinal
      (mulName (realCutName r) (realCutName s) (realMapFun r) (realMapFun s)
        ((Name.isNameOf_iff _ _).mpr rfl) ((Name.isNameOf_iff _ _).mpr rfl)).left
      (realCutName.{u} (r * s)).left := by
  let a := realMapFun.{u} r; let b := realMapFun.{u} s
  rw [mutuallyCofinal_iff, isCofinalTo_iff, isCofinalTo_iff]
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · have hbr : ∀ (dx dy : Localization.Away (2 : ℤ)),
        0 < (r - dyadicToReal dx) * (s - dyadicToReal dy) →
        ∃ w ∈ (realCutName (r * s)).left, dyadicToSurreal.{u} dx * b +
          a * dyadicToSurreal dy - dyadicToSurreal dx * dyadicToSurreal dy ≤ w :=
        fun dx dy hpos ↦ by
      let t := (r - dyadicToReal dx) * (s - dyadicToReal dy)
      let δ := t / (2 * (|dyadicToReal dx| + |dyadicToReal dy| + 1))
      have hδ : 0 < δ := div_pos hpos (by positivity)
      obtain ⟨_, hi, _, hhiS, _, hhiR⟩ := exists_dyadic_mul_approx r s dx dy hδ
      have hbd : (|dyadicToReal dx| + |dyadicToReal dy|) * δ < t := by
        have h1 : (|dyadicToReal dx| + |dyadicToReal dy| + 1) * δ = t / 2 := by
          dsimp only [δ]; field_simp
        nlinarith [mul_lt_mul_of_pos_right
          (lt_add_one (|dyadicToReal dx| + |dyadicToReal dy|)) hδ]
      exact ⟨dyadicToSurreal hi,
        mem_realCutName_left.mpr ⟨hi, by linarith [(abs_le.mp hhiR).2], rfl⟩, hhiS⟩
    rw [mulName_left, mem_mulNameLeft_iff] at hz
    rcases hz with ⟨_, hx, _, hy, rfl⟩ | ⟨_, hx, _, hy, rfl⟩
    · rcases mem_realCutName_left.mp hx with ⟨dx, hdx, rfl⟩
      rcases mem_realCutName_left.mp hy with ⟨dy, hdy, rfl⟩
      exact hbr dx dy (mul_pos (sub_pos.mpr hdx) (sub_pos.mpr hdy))
    · rcases mem_realCutName_right.mp hx with ⟨dx, hdx, rfl⟩
      rcases mem_realCutName_right.mp hy with ⟨dy, hdy, rfl⟩
      exact hbr dx dy (mul_pos_of_neg_of_neg (sub_neg.mpr hdx) (sub_neg.mpr hdy))
  · rcases mem_realCutName_left.mp hx with ⟨d, hd, rfl⟩
    let ε := r * s - dyadicToReal d; have hε : 0 < ε := sub_pos.mpr hd
    let δ := min (1 / 2) (ε / (4 * (|r| + |s| + 2)))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    obtain ⟨dx, _, hdx₂⟩ := exists_dyadicRat_btwn (sub_lt_self r hδ)
    obtain ⟨dy, _, hdy₂⟩ := exists_dyadicRat_btwn (sub_lt_self s hδ)
    obtain ⟨lo, _, hloS, _, hloR, _⟩ := exists_dyadic_mul_approx r s dx dy hδ
    have hux : |dyadicToReal dx| ≤ |r| + δ := by
      linarith [abs_sub_abs_le_abs_sub (dyadicToReal dx) r,
        (abs_lt.mpr ⟨by linarith, by linarith⟩ : |dyadicToReal dx - r| < δ)]
    have huy : |dyadicToReal dy| ≤ |s| + δ := by
      linarith [abs_sub_abs_le_abs_sub (dyadicToReal dy) s,
        (abs_lt.mpr ⟨by linarith, by linarith⟩ : |dyadicToReal dy - s| < δ)]
    have hgap : |(r - dyadicToReal dx) * (s - dyadicToReal dy)| < δ * δ := by
      rw [abs_mul, abs_sub_comm r, abs_sub_comm s]; exact mul_lt_mul'' (abs_lt.mpr
        ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
        (abs_nonneg _)
    have hsum : (|dyadicToReal dx| + |dyadicToReal dy|) * δ +
        |(r - dyadicToReal dx) * (s - dyadicToReal dy)| < ε := by
      have h1 := mul_le_mul_of_nonneg_right (add_le_add hux huy) (le_of_lt hδ)
      have h2 : (|r| + |s| + 3 * δ) * δ ≤ (|r| + |s| + 2) * (ε / (4 * (|r| + |s| + 2))) :=
        mul_le_mul (by linarith [min_le_left (1 / 2) (ε / (4 * (|r| + |s| + 2)))])
          (min_le_right (1 / 2) (ε / (4 * (|r| + |s| + 2)))) (le_of_lt hδ) (by positivity)
      have h3 : (|r| + |s| + 2) * (ε / (4 * (|r| + |s| + 2))) = ε / 4 := by
        have : (0 : ℝ) < |r| + |s| + 2 := by positivity
        field_simp
      linarith [show (|r| + δ + (|s| + δ)) * δ + δ * δ = (|r| + |s| + 3 * δ) * δ by ring]
    have hlo_gt : dyadicToReal d < dyadicToReal lo := by
      have hid : (r - dyadicToReal dx) * (s - dyadicToReal dy) = r * s - (dyadicToReal dx * s +
        r * dyadicToReal dy - dyadicToReal dx * dyadicToReal dy) := by ring
      linarith [(abs_le.mp hloR).1, le_abs_self ((r - dyadicToReal dx) * (s - dyadicToReal dy))]
    refine ⟨dyadicToSurreal dx * b + a * dyadicToSurreal dy -
        dyadicToSurreal dx * dyadicToSurreal dy, ?_,
      le_trans (le_of_lt ((dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mpr hlo_gt)) hloS⟩
    rw [mulName_left, mem_mulNameLeft_iff]
    exact Or.inl ⟨_, mem_realCutName_left.mpr ⟨dx, hdx₂, rfl⟩, _,
      mem_realCutName_left.mpr ⟨dy, hdy₂, rfl⟩, rfl⟩

private theorem realMapFun_mul (r s : ℝ) :
    realMapFun.{u} (r * s) = realMapFun r * realMapFun s := by
  let a := realMapFun.{u} r; let b := realMapFun.{u} s
  let nmul := mulName (realCutName r) (realCutName s) a b
    ((Name.isNameOf_iff _ _).mpr rfl) ((Name.isNameOf_iff _ _).mpr rfl)
  let nmul' := mulName (realCutName r) (realCutName (-s)) a (realMapFun (-s))
    ((Name.isNameOf_iff _ _).mpr rfl) ((Name.isNameOf_iff _ _).mpr rfl)
  have hneg_mul : setNeg nmul.right = nmul'.left := by
    ext z; simp only [nmul, nmul', mem_setNeg_iff, mulName_right, mulName_left,
      mem_mulNameRight_iff, mem_mulNameLeft_iff, mem_realCutName_right, mem_realCutName_left,
      realMapFun_neg]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, (⟨_, ⟨dx, hdx, rfl⟩, _, ⟨dy, hdy, rfl⟩, rfl⟩ |
          ⟨_, ⟨dx, hdx, rfl⟩, _, ⟨dy, hdy, rfl⟩, rfl⟩), rfl⟩ <;>
        [left; right] <;> exact ⟨_, ⟨dx, hdx, rfl⟩, _, ⟨-dy, by rw [map_neg]; linarith, rfl⟩,
          by rw [map_neg]; ring⟩
    · rintro (h | h) <;> rcases h with ⟨_, ⟨dx, hdx, rfl⟩, _, ⟨dy, hdy, rfl⟩, rfl⟩
      · exact ⟨_, Or.inl ⟨_, ⟨dx, hdx, rfl⟩, _, ⟨-dy, by rw [map_neg]; linarith, rfl⟩, rfl⟩,
          by rw [map_neg]; ring⟩
      · exact ⟨_, Or.inr ⟨_, ⟨dx, hdx, rfl⟩, _, ⟨-dy, by rw [map_neg]; linarith, rfl⟩, rfl⟩,
          by rw [map_neg]; ring⟩
  have hneg_cut : setNeg (realCutName.{u} (r * s)).right = (realCutName.{u} (r * -s)).left := by
    rw [← negName_left (realCutName (r * s)), realCutName_neg, neg_mul_eq_mul_neg]
  have hR := mutuallyCofinal_iff.mp (realMapFun_mul_cofinal r (-s))
  have hsyn := synonymous_of_mutuallyCofinal_mutuallyCoinitial (realMapFun_mul_cofinal r s)
    (mutuallyCoinitial_iff.mpr
      ⟨isCoinitialTo_of_cofinal_setNeg (by rw [hneg_mul, hneg_cut]; exact hR.1),
       isCoinitialTo_of_cofinal_setNeg (by rw [hneg_mul, hneg_cut]; exact hR.2)⟩)
  rw [Name.synonymous_iff] at hsyn
  exact hsyn.symm.trans ((Name.isNameOf_iff nmul (a * b)).mp (mulName_isNameOf _ _ a b
    ((Name.isNameOf_iff _ _).mpr rfl) ((Name.isNameOf_iff _ _).mpr rfl)))

/-- Canonical ordered ring embedding of `ℝ` into `SurrealNumber.{u}` via Dedekind cuts of
dyadic rationals. -/
noncomputable def realMap : ℝ →+*o SurrealNumber.{u} where
  toFun := realMapFun
  map_one' := by simpa only [map_one] using realMapFun_dyadic (1 : Localization.Away (2 : ℤ))
  map_mul' := realMapFun_mul
  map_zero' := by simpa only [map_zero] using realMapFun_dyadic (0 : Localization.Away (2 : ℤ))
  map_add' := realMapFun_add
  monotone' := realMapFun_strictMono.monotone

private theorem realMap_apply (r : ℝ) : realMap.{u} r = realMapFun.{u} r := by rfl

private theorem isReal_iff_mem_range_realMap {a : SurrealNumber.{u}} :
    IsReal a ↔ a ∈ Set.range (realMap.{u} : ℝ → SurrealNumber.{u}) := by
  constructor
  · rintro ⟨⟨n, hnl, hnr⟩, ha_name⟩
    let S : Set ℝ :=
      {x : ℝ | ∃ d : Localization.Away (2 : ℤ), dyadicToReal d = x ∧ dyadicToSurreal d < a}
    have hSne : S.Nonempty := ⟨_, Set.mem_ofPred_eq.mpr ⟨dyadicMk (-(n + 1 : ℕ) : ℤ) 0, rfl, by
      rw [dyadicMk, dyadicToSurreal_mk, pow_zero, mul_one]
      exact lt_of_lt_of_le (by push_cast; linarith) hnl⟩⟩
    have hSbd : BddAbove S := ⟨(n : ℝ), fun x hx ↦ by
      rcases Set.mem_ofPred_eq.mp hx with ⟨d, rfl, hda⟩
      have h := (dyadicToSurreal_lt_iff_dyadicToReal_lt d (dyadicMk (n : ℤ) 0)).mp (by
        rw [dyadicMk, dyadicToSurreal_mk, pow_zero, mul_one, Int.cast_natCast]; linarith)
      rw [dyadicMk, dyadicToReal_mk, pow_zero, mul_one, Int.cast_natCast] at h; exact le_of_lt h⟩
    let r := sSup S
    have ha_int : a ∈ setOpenInterval (realCutName.{u} r).left (realCutName.{u} r).right := by
      rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
      refine ⟨fun _ hx ↦ ?_, fun _ hy ↦ ?_⟩
      · rcases mem_realCutName_left.mp hx with ⟨d, hdr, rfl⟩
        obtain ⟨_, hxS, hdd'⟩ := (lt_csSup_iff hSbd hSne).mp hdr
        rcases Set.mem_ofPred_eq.mp hxS with ⟨d', rfl, hd'a⟩
        exact lt_trans ((dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mpr hdd') hd'a
      · rcases mem_realCutName_right.mp hy with ⟨d, hrd, rfl⟩
        obtain ⟨d', hd'1, hd'2⟩ := exists_dyadicRat_btwn hrd
        have hle : a ≤ dyadicToSurreal d' := by_contra fun hlt ↦
          not_lt_of_ge (le_csSup hSbd (Set.mem_ofPred_eq.mpr ⟨d', rfl, not_le.mp hlt⟩)) hd'1
        exact lt_of_le_of_lt hle ((dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mpr hd'2)
    have hgen_le : gen (realMap r) ≤ gen a := realMap_apply r ▸ (realCutName r).gen_val_le ha_int
    have happrox := isNameOf_realApproxName_iff.mp ha_name
    have hpair : ∀ m : ℕ, ∃ d₁ d₂ : Localization.Away (2 : ℤ), dyadicToReal d₁ < r ∧
        r < dyadicToReal d₂ ∧ (dyadicToSurreal.{u} d₂ : SurrealNumber.{u}) - dyadicToSurreal d₁ <
          (two⁻¹ : SurrealNumber.{u}) ^ m := fun m ↦ by
      have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
      obtain ⟨d₁, _, hd₁r⟩ := exists_dyadicRat_btwn (sub_lt_self r hp)
      obtain ⟨d₂, hd₂l, _⟩ := exists_dyadicRat_btwn (lt_add_of_pos_right r hp)
      have hd := (dyadicToSurreal_lt_iff_dyadicToReal_lt.{u} (d₂ - d₁) (dyadicMk 1 m)).mpr (by
        rw [dyadicMk, dyadicToReal_mk, map_sub, Int.cast_one, one_mul, pow_succ] at *; linarith)
      rw [map_sub, dyadicMk, dyadicToSurreal_mk, Int.cast_one, one_mul] at hd
      exact ⟨d₁, d₂, hd₁r, hd₂l, hd⟩
    refine ⟨r, ?_⟩
    rcases lt_trichotomy (realMap.{u} r) a with hlt | heq | hgt
    · obtain ⟨t, ht, hbt⟩ : ∃ t ∈ leftSet a, realMap r ≤ t.val := (lt_or_eq_of_le hgen_le).elim
        (fun hltg ↦ ⟨⟨realMap r, hltg⟩, mem_leftSet_iff.mpr (le_of_lt hlt), le_rfl⟩)
        (fun heqg ↦ let ⟨c, hcg, hbc, hca⟩ := exists_older_between heqg hlt
          ⟨⟨c, heqg ▸ hcg⟩, mem_leftSet_iff.mpr (le_of_lt hca), le_of_lt hbc⟩)
      obtain ⟨m, htm⟩ := happrox.1 t ht; obtain ⟨d₁, d₂, hd₁r, hd₂l, hdiff⟩ := hpair m
      have hd₁_lt := realMap_apply r ▸ dyadic_lt_realMapFun hd₁r
      exact False.elim (not_lt_of_ge (le_csSup hSbd
        (Set.mem_ofPred_eq.mpr ⟨d₂, rfl, by linarith⟩)) hd₂l)
    · exact heq
    · obtain ⟨t, ht, htb⟩ : ∃ t ∈ rightSet a, t.val ≤ realMap r := (lt_or_eq_of_le hgen_le).elim
        (fun hltg ↦ ⟨⟨realMap r, hltg⟩, mem_rightSet_iff.mpr hgt, le_rfl⟩)
        (fun heqg ↦ let ⟨c, hcg, hac, hcb⟩ := exists_older_between heqg.symm hgt
          ⟨⟨c, hcg⟩, mem_rightSet_iff.mpr hac, le_of_lt hcb⟩)
      obtain ⟨m, htm⟩ := happrox.2 t ht; obtain ⟨d₁, d₂, hd₁r, hd₂l, hdiff⟩ := hpair m
      have h_lt_d₂ := realMap_apply r ▸ realMapFun_lt_dyadic hd₂l
      have hd₁_lt : (dyadicToSurreal.{u} d₁ : SurrealNumber.{u}) < a :=
        (setLtEl_def.mp (mem_setOpenInterval_iff.mp ha_int).1) _
          (mem_realCutName_left.mpr ⟨d₁, hd₁r, rfl⟩)
      exact False.elim (lt_asymm (by linarith) hd₁_lt)
  · rintro ⟨r, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |r|
    have hbd : -(n : SurrealNumber.{u}) ≤ realMap r ∧ realMap r ≤ n :=
      let ⟨h1, h2⟩ := abs_le.mp hn
      ⟨by simpa only [map_neg, map_natCast] using OrderHomClass.mono realMap h1,
       by simpa only [map_natCast] using OrderHomClass.mono realMap h2⟩
    have hdy : ∀ t : Total (gen (realMap r)),
        ∃ d : Localization.Away (2 : ℤ), dyadicToSurreal.{u} d = t.val := fun t ↦
      Set.mem_range.mp (dyadicToSurreal_range.{u}.symm ▸ (mem_dyadicSubring_iff.mpr
        (lt_of_lt_of_le t.gen_lt (realMap_apply r ▸ gen_realMapFun_le r))))
    have hmapm : ∀ m : ℕ,
        realMap.{u} (dyadicToReal (dyadicMk 1 m)) = (two⁻¹ : SurrealNumber.{u}) ^ m := fun m ↦ by
      rw [realMap_apply, realMapFun_dyadic, dyadicMk, dyadicToSurreal_mk, Int.cast_one, one_mul]
    refine ⟨⟨n, hbd⟩, isNameOf_realApproxName_iff.mpr ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
    · obtain ⟨d, hd⟩ := hdy t
      have hdr : dyadicToReal d < r := realMapFun_strictMono.lt_iff_lt.mp
        (by rw [realMapFun_dyadic, hd, ← realMap_apply]
            exact lt_of_le_of_gen_lt t.gen_lt (mem_leftSet_iff.mp ht))
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hdr) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hS := OrderHomClass.mono realMap.{u} (le_of_lt (show
          dyadicToReal (d + dyadicMk 1 m) < r from by
        rw [map_add, dyadicMk, dyadicToReal_mk, Int.cast_one, one_mul]; linarith))
      rw [map_add dyadicToReal, map_add realMap.{u}, hmapm m] at hS
      simp only [realMap_apply] at hS; rw [realMapFun_dyadic, hd, ← realMap_apply] at hS
      exact ⟨m, by linarith⟩
    · obtain ⟨d, hd⟩ := hdy t
      have hrd : r < dyadicToReal d := realMapFun_strictMono.lt_iff_lt.mp
        (by rw [realMapFun_dyadic, hd, ← realMap_apply]; exact mem_rightSet_iff.mp ht)
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hrd) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hS := OrderHomClass.mono realMap.{u} (le_of_lt (show
          r < dyadicToReal (d - dyadicMk 1 m) from by
        rw [map_sub, dyadicMk, dyadicToReal_mk, Int.cast_one, one_mul]; linarith))
      rw [map_sub dyadicToReal, map_sub realMap.{u}, hmapm m] at hS
      simp only [realMap_apply] at hS; rw [realMapFun_dyadic, hd, ← realMap_apply] at hS
      exact ⟨m, by linarith⟩

/-- The subfield of real surreal numbers inside `SurrealNumber.{u}`
(`Conway.tex` lines 773–775). -/
noncomputable def RealSurreals : Subfield SurrealNumber.{u} where
  carrier := {a : SurrealNumber.{u} | IsReal a}
  zero_mem' := isReal_iff_mem_range_realMap.mpr ⟨0, map_zero realMap⟩
  one_mem' := isReal_iff_mem_range_realMap.mpr ⟨1, map_one realMap⟩
  add_mem' ha hb := let ⟨r, hr⟩ := isReal_iff_mem_range_realMap.mp ha
    let ⟨s, hs⟩ := isReal_iff_mem_range_realMap.mp hb
    isReal_iff_mem_range_realMap.mpr ⟨r + s, hr ▸ hs ▸ map_add realMap r s⟩
  neg_mem' ha := let ⟨r, hr⟩ := isReal_iff_mem_range_realMap.mp ha
    isReal_iff_mem_range_realMap.mpr ⟨-r, hr ▸ map_neg realMap r⟩
  mul_mem' ha hb := let ⟨r, hr⟩ := isReal_iff_mem_range_realMap.mp ha
    let ⟨s, hs⟩ := isReal_iff_mem_range_realMap.mp hb
    isReal_iff_mem_range_realMap.mpr ⟨r * s, hr ▸ hs ▸ map_mul realMap r s⟩
  inv_mem' _ ha := let ⟨r, hr⟩ := isReal_iff_mem_range_realMap.mp ha
    isReal_iff_mem_range_realMap.mpr ⟨r⁻¹, hr ▸ map_inv₀ (realMap : ℝ →+* SurrealNumber.{u}) r⟩

@[simp] theorem mem_RealSurreals_iff {a : SurrealNumber.{u}} : a ∈ RealSurreals.{u} ↔ IsReal a :=
  Iff.rfl

/-- Ordered ring isomorphism `ℝ ≃+*o RealSurreals.{u}` from Dedekind cuts. -/
noncomputable def realOrderIso : ℝ ≃+*o RealSurreals.{u} where
  toFun r := ⟨realMap r, isReal_iff_mem_range_realMap.mpr ⟨r, rfl⟩⟩
  invFun a := (isReal_iff_mem_range_realMap.mp a.2).choose
  left_inv r := realMapFun_strictMono.injective (by
    have h := (isReal_iff_mem_range_realMap.mp
      (⟨realMap r, isReal_iff_mem_range_realMap.mpr ⟨r, rfl⟩⟩ : RealSurreals.{u}).2).choose_spec
    change realMap _ = realMap r at h; simpa only [realMap_apply] using h)
  right_inv a := Subtype.ext (isReal_iff_mem_range_realMap.mp a.2).choose_spec
  map_mul' r s := Subtype.ext (map_mul realMap r s)
  map_add' r s := Subtype.ext (map_add realMap r s)
  map_le_map_iff' := by
    intro r s; change realMap r ≤ realMap s ↔ r ≤ s
    simpa only [realMap_apply] using realMapFun_strictMono.le_iff_le (a := r) (b := s)

private theorem realOrderIso_apply_val (r : ℝ) :
    (realOrderIso.{u} r : RealSurreals.{u}).1 = realMap.{u} r := by rfl

noncomputable instance instSupSetRealSurreals : SupSet RealSurreals.{u} where
  sSup S := realOrderIso (sSup (realOrderIso.symm '' S))

noncomputable instance instInfSetRealSurreals : InfSet RealSurreals.{u} where
  sInf S := sSup (lowerBounds S)

noncomputable instance instConditionallyCompleteLinearOrderRealSurreals :
    ConditionallyCompleteLinearOrder RealSurreals.{u} :=
  have hlub : ∀ T : Set RealSurreals.{u}, T.Nonempty → BddAbove T →
      IsLUB T (realOrderIso (sSup (realOrderIso.symm '' T))) := fun T hn ⟨u, hu⟩ ↦
    have hbdR : BddAbove (realOrderIso.symm '' T) := ⟨realOrderIso.symm u, fun _ ⟨s, hs, h⟩ ↦
      h ▸ OrderHomClass.mono realOrderIso.symm (hu hs)⟩
    ⟨fun s hs ↦ realOrderIso.apply_symm_apply s ▸ OrderHomClass.mono realOrderIso
        (le_csSup hbdR ⟨s, hs, rfl⟩),
     fun v hv ↦ realOrderIso.apply_symm_apply v ▸ OrderHomClass.mono realOrderIso (csSup_le
       (hn.image _) fun _ ⟨s, hs, h⟩ ↦ h ▸ OrderHomClass.mono realOrderIso.symm (hv hs))⟩
  { __ := (inferInstance : LinearOrder RealSurreals.{u}), __ := LinearOrder.toLattice
    __ := instSupSetRealSurreals, __ := instInfSetRealSurreals, isLUB_csSup := hlub
    isGLB_csInf := fun S hn hb ↦ isLUB_lowerBounds.mp
      (hlub (lowerBounds S) hb ⟨Classical.choose hn, fun _ hx ↦ hx (Classical.choose_spec hn)⟩)
    csSup_of_not_bddAbove := fun S hnb ↦ by
      have hnbR : ¬BddAbove (realOrderIso.symm '' S) := fun ⟨u, hu⟩ ↦ hnb ⟨realOrderIso u,
        fun s hs ↦ (realOrderIso.apply_symm_apply s ▸ OrderHomClass.mono realOrderIso
          (hu ⟨s, hs, rfl⟩))⟩
      change realOrderIso (sSup (realOrderIso.symm '' S)) =
        realOrderIso (sSup (realOrderIso.symm '' ∅))
      rw [Set.image_empty, Real.sSup_of_not_bddAbove hnbR, Real.sSup_empty]
    csInf_of_not_bddBelow := fun S hnb ↦ by
      have hlb : lowerBounds S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        let ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hnb x; not_le_of_gt hyx (hx hy)
      have hnbR : ¬BddAbove (⇑realOrderIso.symm '' (Set.univ : Set RealSurreals.{u})) :=
        fun ⟨u, hu⟩ ↦ not_le_of_gt (lt_add_one u)
          (hu ⟨realOrderIso (u + 1), Set.mem_univ _, realOrderIso.left_inv _⟩)
      change realOrderIso (sSup (realOrderIso.symm '' lowerBounds S)) =
        realOrderIso (sSup (realOrderIso.symm '' lowerBounds ∅))
      rw [hlb, lowerBounds_empty, Set.image_empty,
        Real.sSup_of_not_bddAbove hnbR, Real.sSup_empty] }

/-- Dedekind cut name in `T_ω` defining the least upper bound of a subset `S ⊆ RealSurreals`. -/
noncomputable def dedekindSupName (S : Set RealSurreals.{u}) : Name.{u} where
  left := {x : SurrealNumber.{u} |
    ∃ d : Localization.Away (2 : ℤ), dyadicToSurreal d = x ∧ ∃ s ∈ S, dyadicToSurreal d < s.1}
  right := {y : SurrealNumber.{u} | ∃ d : Localization.Away (2 : ℤ), dyadicToSurreal d = y ∧
    ∃ d' : Localization.Away (2 : ℤ), (dyadicToSurreal d' : SurrealNumber.{u}) <
      dyadicToSurreal d ∧ ∀ s ∈ S, s.1 ≤ dyadicToSurreal d'}
  small_left := small_subset fun _ hx ↦
    let ⟨d, hd, _⟩ := Set.mem_ofPred_eq.mp hx; Set.mem_range.mpr ⟨d, hd⟩
  small_right := small_subset fun _ hy ↦
    let ⟨d, hd, _⟩ := Set.mem_ofPred_eq.mp hy; Set.mem_range.mpr ⟨d, hd⟩
  lt := by
    rw [setLtSet_def]; intro _ hx _ hy
    rcases Set.mem_ofPred_eq.mp hx with ⟨d₁, rfl, s, hs, hds⟩
    rcases Set.mem_ofPred_eq.mp hy with ⟨d₂, rfl, d', hd'd₂, hsd'⟩
    exact lt_trans hds (lt_of_le_of_lt (hsd' s hs) hd'd₂)

/-- For any nonempty bounded-above subset `S ⊆ RealSurreals`, `sSup S` equals the value of the
Dedekind cut `dedekindSupName S` in `T_ω`. -/
theorem sSup_eq_dedekind_cut (S : Set RealSurreals.{u}) (hS : S.Nonempty) (hb : BddAbove S) :
    (sSup S : RealSurreals.{u}).1 = (dedekindSupName S).val := by
  let r := sSup (realOrderIso.symm '' S)
  have hS_ne : (realOrderIso.symm '' S).Nonempty := hS.image _
  have hS_bd : BddAbove (realOrderIso.symm '' S) := let ⟨u, hu⟩ := hb; ⟨realOrderIso.symm u,
    fun _ ⟨s, hs, h⟩ ↦ h ▸ OrderHomClass.mono realOrderIso.symm (hu hs)⟩
  have hord : ∀ (d : Localization.Away (2 : ℤ)) (s : RealSurreals.{u}),
      ((dyadicToSurreal.{u} d : SurrealNumber.{u}) < s.1 ↔
          dyadicToReal d < realOrderIso.symm s) ∧
        (s.1 ≤ dyadicToSurreal.{u} d ↔ realOrderIso.symm s ≤ dyadicToReal d) := fun d s ↦ by
    have heq : (realOrderIso (realOrderIso.symm s) : RealSurreals.{u}).1 = s.1 :=
      congrArg Subtype.val (realOrderIso.apply_symm_apply s)
    rw [← heq, realOrderIso_apply_val, realMap_apply, ← realMapFun_dyadic d]
    exact ⟨realMapFun_strictMono.lt_iff_lt, realMapFun_strictMono.le_iff_le⟩
  have hname : dedekindSupName S = realCutName r := by
    ext z <;> simp only [dedekindSupName, realCutName, Set.mem_ofPred_eq] <;>
      refine exists_congr fun d ↦ ?_ <;> rw [and_comm (a := dyadicToSurreal d = z)] <;>
      refine and_congr_left fun _ ↦ ?_
    · dsimp only [r]; rw [lt_csSup_iff hS_bd hS_ne]
      exact ⟨fun ⟨s, hs, hds⟩ ↦ ⟨realOrderIso.symm s, ⟨s, hs, rfl⟩, (hord d s).1.mp hds⟩,
        fun ⟨_, ⟨s, hs, rfl⟩, hdy⟩ ↦ ⟨s, hs, (hord d s).1.mpr hdy⟩⟩
    · refine ⟨fun ⟨d', hd'd, hsd'⟩ ↦ lt_of_le_of_lt (csSup_le hS_ne fun _ ⟨s, hs, h⟩ ↦
          h ▸ (hord d' s).2.mp (hsd' s hs))
          ((dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mp hd'd),
        fun hrd ↦ let ⟨d', hd'1, hd'2⟩ := exists_dyadicRat_btwn hrd
          ⟨d', (dyadicToSurreal_lt_iff_dyadicToReal_lt _ _).mpr hd'2, fun s hs ↦
            (hord d' s).2.mpr (le_trans (le_csSup hS_bd ⟨s, hs, rfl⟩) (le_of_lt hd'1))⟩⟩
  rw [hname]; exact (realOrderIso_apply_val r).trans (realMap_apply r)

/-- Canonical ordered field isomorphism `RealSurreals.{u} ≃+*o ℝ` (`Conway.tex` line 775). -/
noncomputable def realSurrealsOrderRingIso : RealSurreals.{u} ≃+*o ℝ :=
  ConditionallyCompleteLinearOrderedField.inducedOrderRingIso RealSurreals.{u} ℝ

/-- Canonical ordered ring embedding `ℝ →+*o SurrealNumber.{u}` induced by
`realSurrealsOrderRingIso.symm`. -/
noncomputable def realToSurreal : ℝ →+*o SurrealNumber.{u} where
  toFun r := (realSurrealsOrderRingIso.symm r).1
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  monotone' _ _ h := OrderHomClass.mono realSurrealsOrderRingIso.symm h

theorem realToSurreal_eq_realMap : (realToSurreal : ℝ →+*o SurrealNumber.{u}) = realMap := by
  let _ : Unique (ℝ →+*o RealSurreals.{u}) :=
    ConditionallyCompleteLinearOrderedField.uniqueOrderRingHom ℝ RealSurreals.{u}
  have huniq : (realSurrealsOrderRingIso.symm.toOrderRingHom : ℝ →+*o RealSurreals.{u}) =
      realOrderIso.toOrderRingHom := Subsingleton.elim _ _
  ext r; exact (congrArg (fun f : ℝ →+*o RealSurreals.{u} ↦ (f r).1) huniq).trans
    (realOrderIso_apply_val r)

theorem range_realToSurreal :
    Set.range (realToSurreal : ℝ → SurrealNumber.{u}) = RealSurreals.{u} := by
  rw [realToSurreal_eq_realMap]; ext a; exact isReal_iff_mem_range_realMap.symm

theorem gen_realToSurreal_le (r : ℝ) : gen (realToSurreal r) ≤ Ordinal.omega0 := by
  rw [realToSurreal_eq_realMap, realMap_apply]; exact gen_realMapFun_le r

theorem realToSurreal_dyadic (d : Localization.Away (2 : ℤ)) :
    realToSurreal (dyadicToReal d) = dyadicToSurreal d := by
  rw [realToSurreal_eq_realMap, realMap_apply]; exact realMapFun_dyadic d

theorem realSurrealsOrderRingIso_symm_apply (r : ℝ) :
    (realSurrealsOrderRingIso.symm r : SurrealNumber.{u}) = realToSurreal r := by rfl

end SurrealNumber

end Papers.arxiv_2101_11790
