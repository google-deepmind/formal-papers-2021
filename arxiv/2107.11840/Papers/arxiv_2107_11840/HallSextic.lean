module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiong Chen, Ana I. Gómez, Domingo
   Gómez-Pérez, Andrew Tirkel, "Correlation, Linear Complexity, Maximum order Complexity on
   Families of binary Sequences", arXiv:2107.11840 (v1), https://arxiv.org/abs/2107.11840.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_11840.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.ExponentialSum.WeightedPerelmuterSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Hall's Sextic Residue Sequence and Correlation Measure Bounds

This module formalizes Hall's sextic residue sequence $\mathcal{H} = (h_n)_{n=0}^\infty$ on
canonical order-$6$ cyclotomic cosets (`ZMod.cyclotomicCoset`) and proves the Aly--Winterhof
$k$th-order aperiodic correlation bound (Eq. (9)) unconditionally under standard Lean
axioms via `PaperLib.NumberTheory.ExponentialSum.WeightedPerelmuterSum`.

## Main declarations

* `exists_primitiveRoot_zmod`, `isPrimitiveRoot_zmod_iff_orderOf_eq`: primitive roots modulo $T$.
* `hallCyclotomicCoset`, `hallCyclotomicCoset_eq_image_range`,
  `mem_hallCyclotomicCoset_iff_exists_lt`, `card_hallCyclotomicCoset`,
  `disjoint_hallCyclotomicCoset`: order-$6$ cyclotomic cosets (Eq. (7)).
* `hallSupport`, `zero_notMem_hallSupport`, `card_hallSupport`, `hallSexticSeq`,
  `hallSexticSeq_periodic`, `hallSexticSeq_zero`: Hall's sextic sequence (Eq. (8)).
* `corrSum_hallSexticSeq_natAbs_le_seven_thirds`,
  `aperiodicCorrelation_hallSexticSeq_le_seven_thirds`, `aperiodicCorrelation_hallSexticSeq_le`,
  `hallSexticSeq_seven_three_witness`: correlation bounds (Eq. (9)) and witness.
-/

public section

namespace Papers.arxiv_2107_11840

open Finset
open scoped Finset

/-! ### 1. Primitive Roots, Order-6 Cyclotomic Cosets, and Hall's Sextic Sequence -/

section Definitions

/-- For every prime `T`, there exists a natural number `g < T` whose residue modulo `T` has
multiplicative order `T - 1` (i.e. `g` is a primitive root modulo `T`). -/
theorem exists_primitiveRoot_zmod (T : ℕ) [Fact T.Prime] :
    ∃ g : ℕ, g < T ∧ orderOf (g : ZMod T) = T - 1 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod T)ˣ)
  have hord : orderOf u = T - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units,
      ZMod.card]
  exact ⟨(u : ZMod T).val, ZMod.val_lt (u : ZMod T),
    by rw [ZMod.natCast_zmod_val, orderOf_units, hord]⟩

/-- Characterization relating `IsPrimitiveRoot (g : ZMod T) (T - 1)` and
`orderOf (g : ZMod T) = T - 1`. -/
theorem isPrimitiveRoot_zmod_iff_orderOf_eq (T g : ℕ) :
    IsPrimitiveRoot (g : ZMod T) (T - 1) ↔ orderOf (g : ZMod T) = T - 1 :=
  IsPrimitiveRoot.iff_orderOf

private lemma seven_le_of_mod_six_eq_one {T g : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) : 7 ≤ T := by
  by_contra hlt; have hT1 : T = 1 := by omega
  subst hT1; rw [Subsingleton.elim (g : ZMod 1) 1, orderOf_one] at hg; omega
private lemma isUnit_zmod_of_orderOf_eq {T g : ℕ} (hT2 : 2 ≤ T)
    (hg : orderOf (g : ZMod T) = T - 1) : IsUnit (g : ZMod T) := by
  have hpow : (g : ZMod T) ^ (T - 1) = 1 := by rw [← hg, pow_orderOf_eq_one]
  rw [show T - 1 = 1 + (T - 2) by omega, pow_add, pow_one] at hpow
  exact IsUnit.of_mul_eq_one ((g : ZMod T) ^ (T - 2)) hpow
private lemma coprime_pow_six_of_orderOf_eq {T g : ℕ} (hT2 : 2 ≤ T)
    (hg : orderOf (g : ZMod T) = T - 1) : (g ^ 6).Coprime T :=
  ((ZMod.isUnit_iff_coprime g T).mp (isUnit_zmod_of_orderOf_eq hT2 hg)).pow_left 6
private lemma orderOf_pow_six_eq {T g : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) : orderOf ((g ^ 6 : ℕ) : ZMod T) = (T - 1) / 6 := by
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  rw [Nat.cast_pow, orderOf_pow' (g : ZMod T) (by decide : 6 ≠ 0), hg,
    Nat.gcd_eq_right (by omega : 6 ∣ T - 1)]

/-- The `ℓ`th cyclotomic coset $C_\ell = \{g^{6i + \ell} \bmod T \mid 0 \le i < (T - 1) / 6\}$ of
order `6` modulo `T`, defined via `ZMod.cyclotomicCoset T (g ^ 6) ((g : ZMod T) ^ ℓ)`
(Eq. (7)). -/
def hallCyclotomicCoset (T g ℓ : ℕ) : Finset (ZMod T) :=
  ZMod.cyclotomicCoset T (g ^ 6) ((g : ZMod T) ^ ℓ)

/-- Defining equation for `hallCyclotomicCoset`. -/
theorem hallCyclotomicCoset_def (T g ℓ : ℕ) :
    hallCyclotomicCoset T g ℓ = ZMod.cyclotomicCoset T (g ^ 6) ((g : ZMod T) ^ ℓ) := by
  unfold hallCyclotomicCoset; rfl

/-- Explicit range parametrization matching Eq. (7) of the paper: when `T % 6 = 1`
and `orderOf (g : ZMod T) = T - 1`, `hallCyclotomicCoset T g ℓ` is the image of
`Finset.range ((T - 1) / 6)` under `i ↦ (g : ZMod T) ^ (6 * i + ℓ)`. -/
theorem hallCyclotomicCoset_eq_image_range {T g : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) (ℓ : ℕ) :
    hallCyclotomicCoset T g ℓ =
      (Finset.range ((T - 1) / 6)).image (fun i ↦ (g : ZMod T) ^ (6 * i + ℓ)) := by
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg; let _ : NeZero T := ⟨by omega⟩
  rw [hallCyclotomicCoset_def,
    ZMod.cyclotomicCoset_eq_image_range_orderOf (coprime_pow_six_of_orderOf_eq (by omega) hg),
    orderOf_pow_six_eq hT6 hg]
  exact Finset.image_congr fun i _ ↦ by rw [Nat.cast_pow, ← pow_mul, ← pow_add, add_comm]

/-- Membership characterization for `hallCyclotomicCoset` matching Eq. (7):
`x ∈ hallCyclotomicCoset T g ℓ` iff `x = (g : ZMod T) ^ (6 * i + ℓ)` for some `i < (T - 1) / 6`. -/
theorem mem_hallCyclotomicCoset_iff_exists_lt {T g ℓ : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) {x : ZMod T} :
    x ∈ hallCyclotomicCoset T g ℓ ↔ ∃ i < (T - 1) / 6, (g : ZMod T) ^ (6 * i + ℓ) = x := by
  rw [hallCyclotomicCoset_eq_image_range hT6 hg ℓ, Finset.mem_image]; simp only [Finset.mem_range]

/-- Every order-`6` cyclotomic coset modulo `T` (`T % 6 = 1`, `orderOf (g : ZMod T) = T - 1`) has
cardinality `(T - 1) / 6`. -/
theorem card_hallCyclotomicCoset {T g : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) (ℓ : ℕ) :
    #(hallCyclotomicCoset T g ℓ) = (T - 1) / 6 := by
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg; let _ : NeZero T := ⟨by omega⟩
  rw [hallCyclotomicCoset_def,
    ZMod.card_cyclotomicCoset_of_isUnit (coprime_pow_six_of_orderOf_eq (by omega) hg)
      ((isUnit_zmod_of_orderOf_eq (by omega) hg).pow ℓ), orderOf_pow_six_eq hT6 hg]

/-- Distinct coset indices `ℓ₁, ℓ₂ < 6` give disjoint cyclotomic cosets `hallCyclotomicCoset`. -/
theorem disjoint_hallCyclotomicCoset {T g ℓ₁ ℓ₂ : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) (hℓ₁ : ℓ₁ < 6) (hℓ₂ : ℓ₂ < 6) (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (hallCyclotomicCoset T g ℓ₁) (hallCyclotomicCoset T g ℓ₂) := by
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rcases (mem_hallCyclotomicCoset_iff_exists_lt hT6 hg).mp hx₁ with ⟨i₁, hi₁, rfl⟩
  rcases (mem_hallCyclotomicCoset_iff_exists_lt hT6 hg).mp hx₂ with ⟨i₂, hi₂, heq⟩
  have hinj := pow_injOn_Iio_orderOf (by rw [hg]; omega : 6 * i₁ + ℓ₁ < orderOf (g : ZMod T))
    (by rw [hg]; omega : 6 * i₂ + ℓ₂ < orderOf (g : ZMod T)) heq.symm
  omega

/-- The support $C_0 \cup C_1 \cup C_3 \subseteq \mathbb{Z}/T\mathbb{Z}$ of Hall's sextic residue
sequence modulo `T`. -/
def hallSupport (T g : ℕ) : Finset (ZMod T) :=
  hallCyclotomicCoset T g 0 ∪ hallCyclotomicCoset T g 1 ∪ hallCyclotomicCoset T g 3

/-- Defining equation for `hallSupport`. -/
theorem hallSupport_def (T g : ℕ) : hallSupport T g =
    hallCyclotomicCoset T g 0 ∪ hallCyclotomicCoset T g 1 ∪ hallCyclotomicCoset T g 3 := by
  unfold hallSupport; rfl

/-- Membership equivalence for `hallSupport`. -/
@[simp, grind =]
theorem mem_hallSupport_iff {T g : ℕ} {x : ZMod T} : x ∈ hallSupport T g ↔
    x ∈ hallCyclotomicCoset T g 0 ∨ x ∈ hallCyclotomicCoset T g 1 ∨
      x ∈ hallCyclotomicCoset T g 3 := by
  rw [hallSupport_def, Finset.mem_union, Finset.mem_union, or_assoc]

/-- For `2 ≤ T` and `orderOf (g : ZMod T) = T - 1`, `0` does not belong to `hallSupport T g`. -/
theorem zero_notMem_hallSupport {T g : ℕ} (hT2 : 2 ≤ T) (hg : orderOf (g : ZMod T) = T - 1) :
    (0 : ZMod T) ∉ hallSupport T g := by
  let _ : NeZero T := ⟨by omega⟩; have _ : Fact (1 < T) := ⟨hT2⟩
  have hu : IsUnit (g : ZMod T) := isUnit_zmod_of_orderOf_eq hT2 hg
  have hnot : ∀ ℓ : ℕ, (0 : ZMod T) ∉ hallCyclotomicCoset T g ℓ := fun ℓ hmem ↦ by
    rcases ZMod.mem_cyclotomicCoset.mp (hallCyclotomicCoset_def T g ℓ ▸ hmem) with ⟨k, hk⟩
    rw [Nat.cast_pow, ← pow_mul, ← pow_add] at hk
    exact not_isUnit_zero (hk ▸ hu.pow (ℓ + 6 * k))
  rw [mem_hallSupport_iff]; rintro (h | h | h) <;> exact hnot _ h

/-- For `T % 6 = 1` and `orderOf (g : ZMod T) = T - 1`, `hallSupport T g` has cardinality
`(T - 1) / 2` (so Hall's sextic sequence is balanced on nonzero residues). -/
theorem card_hallSupport {T g : ℕ} (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1) :
    #(hallSupport T g) = (T - 1) / 2 := by
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  have hd01 := disjoint_hallCyclotomicCoset hT6 hg (by decide) (by decide) (by decide : 0 ≠ 1)
  have hd03 := disjoint_hallCyclotomicCoset hT6 hg (by decide) (by decide) (by decide : 0 ≠ 3)
  have hd13 := disjoint_hallCyclotomicCoset hT6 hg (by decide) (by decide) (by decide : 1 ≠ 3)
  rw [hallSupport_def, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩),
    Finset.card_union_of_disjoint hd01, card_hallCyclotomicCoset hT6 hg 0,
    card_hallCyclotomicCoset hT6 hg 1, card_hallCyclotomicCoset hT6 hg 3]; omega

/-- Hall's sextic residue sequence $\mathcal{H} = (h_n)_{n=0}^\infty$ with modulus `T` and
generator `g`, defined by $h_n = 1$ if $(n \bmod T) \in C_0 \cup C_1 \cup C_3$ and $h_n = 0$
otherwise (Eq. (8)). -/
def hallSexticSeq (T g : ℕ) (n : ℕ) : Fin 2 :=
  if (n : ZMod T) ∈ hallSupport T g then 1 else 0

/-- Unapplied defining equation for `hallSexticSeq`. -/
theorem hallSexticSeq_def (T g : ℕ) :
    hallSexticSeq T g = fun n : ℕ ↦ if (n : ZMod T) ∈ hallSupport T g then (1 : Fin 2) else 0 := by
  unfold hallSexticSeq; rfl

/-- Pointwise evaluation of `hallSexticSeq`. -/
@[simp, grind =]
theorem hallSexticSeq_apply (T g n : ℕ) :
    hallSexticSeq T g n = if (n : ZMod T) ∈ hallSupport T g then 1 else 0 := by
  unfold hallSexticSeq; rfl

/-- Hall's sextic sequence `hallSexticSeq T g` is `T`-periodic. -/
theorem hallSexticSeq_periodic (T g : ℕ) : Function.Periodic (hallSexticSeq T g) T := by
  intro n; simp [hallSexticSeq_apply]

/-- When `2 ≤ T` and `orderOf (g : ZMod T) = T - 1`, `hallSexticSeq T g 0 = 0`. -/
theorem hallSexticSeq_zero {T g : ℕ} (hT2 : 2 ≤ T) (hg : orderOf (g : ZMod T) = T - 1) :
    hallSexticSeq T g 0 = 0 := by
  rw [hallSexticSeq_apply, Nat.cast_zero, ite_eq_right_iff]
  exact fun h ↦ absurd h (zero_notMem_hallSupport hT2 hg)
end Definitions

/-! ### 2. Sextic Multiplicative Character Expansion Modulo `T` -/

section SexticCharacter
private noncomputable def omega6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
private lemma omega6_sq : omega6 ^ 2 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); apply Complex.ext
  · simp only [omega6, sq, Complex.mul_re]; ring_nf; rw [hsq]; norm_num
  · simp only [omega6, sq, Complex.mul_im]; ring_nf
private lemma omega6_minpoly : omega6 ^ 2 - omega6 + 1 = 0 := by
  rw [omega6_sq]; apply Complex.ext <;> simp [omega6]; norm_num
private lemma omega6_sq_eq : omega6 ^ 2 = omega6 - 1 := by linear_combination omega6_minpoly
private lemma omega6_cube : omega6 ^ 3 = -1 := by linear_combination (omega6 + 1) * omega6_minpoly
private lemma omega6_pow_four : omega6 ^ 4 = -omega6 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, omega6_cube]; ring
private lemma omega6_pow_five : omega6 ^ 5 = 1 - omega6 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, omega6_cube, omega6_sq_eq]; ring
private lemma omega6_pow_six : omega6 ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, omega6_cube]; norm_num
private lemma omega6_pow_mod (n : ℕ) : omega6 ^ n = omega6 ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, omega6_pow_six, one_pow, one_mul]
private lemma omega6_pow_ne_one {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k < 6) : omega6 ^ k ≠ 1 := by
  intro h; have hre := congrArg Complex.re h; interval_cases k
  · simp [omega6] at hre
  · rw [omega6_sq] at hre; norm_num at hre
  · rw [omega6_cube] at hre; norm_num at hre
  · rw [omega6_pow_four] at hre; simp [omega6] at hre; norm_num at hre
  · rw [omega6_pow_five] at hre; simp [omega6] at hre
private lemma norm_omega6 : ‖omega6‖ = 1 := by
  have h6 : ‖omega6‖ ^ 6 = 1 := by rw [← norm_pow, omega6_pow_six, norm_one]
  rcases lt_trichotomy ‖omega6‖ 1 with hlt | heq | hgt
  · exfalso; have := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 6 ≠ 0); norm_num [h6] at this
  · exact heq
  · exfalso; have := pow_lt_pow_left₀ hgt zero_le_one (by decide : 6 ≠ 0); norm_num [h6] at this
private lemma norm_two_mul_omega6_sub_one_le : ‖2 * omega6 - 1‖ ≤ 2 := by
  have hsq : (2 * omega6 - 1) ^ 2 = -3 := by linear_combination 4 * omega6_minpoly
  have hn : ‖2 * omega6 - 1‖ ^ 2 = 3 := by rw [← norm_pow, hsq]; norm_num
  nlinarith [norm_nonneg (2 * omega6 - 1)]
private noncomputable def hallCoeff (m : ℕ) : ℂ :=
  if m = 1 then (omega6 - 1) / 3 else if m = 2 then (omega6 - 2) / 3 else if m = 3 then 1 / 3
  else if m = 4 then (-omega6 - 1) / 3 else if m = 5 then -omega6 / 3 else 0
private lemma sum_Ico_one_six {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Ico 1 6, f m = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [sum_Ico_succ_top (by decide : 1 ≤ 5), sum_Ico_succ_top (by decide : 1 ≤ 4),
    sum_Ico_succ_top (by decide : 1 ≤ 3), sum_Ico_succ_top (by decide : 1 ≤ 2),
    sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add]
private lemma sum_norm_hallCoeff_le : (∑ m ∈ Finset.Ico 1 6, ‖hallCoeff m‖) ≤ (7 / 3 : ℝ) := by
  have h1 : hallCoeff 1 = omega6 ^ 2 / 3 := by simp only [hallCoeff, ↓reduceIte, omega6_sq_eq]
  have h2 : hallCoeff 2 = (2 * omega6 - 1) * omega6 / 3 := by
    simp only [hallCoeff]; norm_num
    rw [show (2 * omega6 - 1) * omega6 = 2 * omega6 ^ 2 - omega6 by ring, omega6_sq_eq]; ring
  have h4 : hallCoeff 4 = (2 * omega6 - 1) * omega6 ^ 2 / 3 := by
    simp only [hallCoeff]; norm_num
    rw [show (2 * omega6 - 1) * omega6 ^ 2 = 2 * omega6 ^ 3 - omega6 ^ 2 by ring,
      omega6_cube, omega6_sq_eq]; ring
  have h3n : ‖(3 : ℂ)‖ = 3 := by norm_num
  have hn1 : ‖hallCoeff 1‖ = 1 / 3 := by rw [h1, norm_div, norm_pow, norm_omega6]; norm_num
  have hn2 : ‖hallCoeff 2‖ ≤ 2 / 3 := by
    rw [h2, norm_div, norm_mul, norm_omega6, mul_one, h3n]
    linarith [norm_two_mul_omega6_sub_one_le]
  have hn3 : ‖hallCoeff 3‖ = 1 / 3 := by simp only [hallCoeff]; norm_num
  have hn4 : ‖hallCoeff 4‖ ≤ 2 / 3 := by
    rw [h4, norm_div, norm_mul, norm_pow, norm_omega6, one_pow, mul_one, h3n]
    linarith [norm_two_mul_omega6_sub_one_le]
  have hn5 : ‖hallCoeff 5‖ = 1 / 3 := by simp only [hallCoeff]; norm_num; exact norm_omega6
  rw [sum_Ico_one_six]; linarith
private lemma sum_hallCoeff_mul_omega6_pow {r : ℕ} (hr : r < 6) :
    (∑ m ∈ Finset.Ico 1 6, hallCoeff m * omega6 ^ (m * r)) =
      if r = 0 ∨ r = 1 ∨ r = 3 then -1 else 1 := by
  rw [sum_Ico_one_six, omega6_pow_mod (1 * r), omega6_pow_mod (2 * r), omega6_pow_mod (3 * r),
    omega6_pow_mod (4 * r), omega6_pow_mod (5 * r)]
  simp only [hallCoeff]; interval_cases r <;> norm_num
  · ring
  · rw [omega6_sq_eq, omega6_cube, omega6_pow_four, omega6_pow_five]
    linear_combination (4 / 3 : ℂ) * omega6_minpoly
  · rw [omega6_sq_eq, omega6_pow_four]; ring
  · rw [omega6_cube]; ring
  · rw [omega6_sq_eq, omega6_pow_four]; ring
  · rw [omega6_sq_eq, omega6_cube, omega6_pow_four, omega6_pow_five]
    linear_combination (-4 / 3 : ℂ) * omega6_minpoly

variable {T g : ℕ} [Fact T.Prime]

private lemma exists_pow_eq_of_ne_zero (hg : orderOf (g : ZMod T) = T - 1) {x : ZMod T}
    (hx : x ≠ 0) : ∃ m < T - 1, (g : ZMod T) ^ m = x := by
  classical
  have hg0 : (g : ZMod T) ≠ 0 := (isUnit_zmod_of_orderOf_eq (Fact.out : T.Prime).two_le hg).ne_zero
  set S : Finset (ZMod T) := (Finset.range (T - 1)).image (fun m ↦ (g : ZMod T) ^ m)
  have hinj : Set.InjOn (fun m : ℕ ↦ (g : ZMod T) ^ m) ↑(Finset.range (T - 1)) := fun a ha b hb ↦
    pow_injOn_Iio_orderOf (by simpa [hg] using ha) (by simpa [hg] using hb)
  have hsub : S ⊆ Finset.univ.erase 0 := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨pow_ne_zero m hg0, Finset.mem_univ _⟩
  have heq : S = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card])
  have hxS : x ∈ S := heq.symm ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  rcases Finset.mem_image.mp hxS with ⟨m, hm, hpow⟩; exact ⟨m, Finset.mem_range.mp hm, hpow⟩
private noncomputable def hallDlog (T g : ℕ) (x : ZMod T) : ℕ := by
  classical exact if h : ∃ m < T - 1, (g : ZMod T) ^ m = x then Nat.find h else 0
private lemma hallDlog_spec (hg : orderOf (g : ZMod T) = T - 1) {x : ZMod T} (hx : x ≠ 0) :
    hallDlog T g x < T - 1 ∧ (g : ZMod T) ^ hallDlog T g x = x := by
  have hex := exists_pow_eq_of_ne_zero hg hx; unfold hallDlog; split_ifs with h
  · exact Nat.find_spec h
  · exact absurd hex h
private lemma hallDlog_pow (hg : orderOf (g : ZMod T) = T - 1) (m : ℕ) :
    hallDlog T g ((g : ZMod T) ^ m) = m % (T - 1) := by
  have hg0 : (g : ZMod T) ≠ 0 := (isUnit_zmod_of_orderOf_eq (Fact.out : T.Prime).two_le hg).ne_zero
  obtain ⟨hlt, hpow⟩ := hallDlog_spec hg (pow_ne_zero m hg0)
  have hmod_lt : m % (T - 1) < orderOf (g : ZMod T) := by rw [hg]; exact Nat.mod_lt m (by omega)
  have hpow_mod : (g : ZMod T) ^ (m % (T - 1)) = (g : ZMod T) ^ m := by rw [← hg, pow_mod_orderOf]
  exact pow_injOn_Iio_orderOf (hg ▸ hlt) hmod_lt (hpow.trans hpow_mod.symm)
private lemma mem_hallCyclotomicCoset_iff_hallDlog_mod {ℓ : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) (hℓ : ℓ < 6) {x : ZMod T} (hx : x ≠ 0) :
    x ∈ hallCyclotomicCoset T g ℓ ↔ hallDlog T g x % 6 = ℓ := by
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  obtain ⟨hlt, hpow⟩ := hallDlog_spec hg hx; rw [mem_hallCyclotomicCoset_iff_exists_lt hT6 hg]
  refine ⟨?_, fun hmod ↦ ⟨hallDlog T g x / 6, by omega, by rw [← hmod, Nat.div_add_mod, hpow]⟩⟩
  rintro ⟨i, hi, rfl⟩; rw [hallDlog_pow hg, Nat.mod_eq_of_lt (by omega : 6 * i + ℓ < T - 1)]; omega
private noncomputable def hallSexticChar (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) : MulChar (ZMod T) ℂ where
  toFun x := if x = 0 then 0 else omega6 ^ hallDlog T g x
  map_one' := by
    simp only [one_ne_zero, ↓reduceIte]
    rw [show hallDlog T g 1 = 0 by simpa using hallDlog_pow hg 0, pow_zero]
  map_mul' a b := by
    have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · simp only [ha, hb, mul_ne_zero ha hb, ↓reduceIte, ← pow_add]
        have hd_ab : hallDlog T g (a * b) = (hallDlog T g a + hallDlog T g b) % (T - 1) := by
          conv_lhs => rw [← (hallDlog_spec hg ha).2, ← (hallDlog_spec hg hb).2, ← pow_add,
            hallDlog_pow hg]
        rw [omega6_pow_mod (hallDlog T g (a * b)), hd_ab,
          Nat.mod_mod_of_dvd _ (by omega : 6 ∣ T - 1), ← omega6_pow_mod]
  map_nonunit' a ha := by simp [not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne)]
private lemma hallSexticChar_apply_ne_zero (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1)
    {x : ZMod T} (hx : x ≠ 0) : hallSexticChar hT6 hg x = omega6 ^ (hallDlog T g x % 6) := by
  change (if x = 0 then 0 else omega6 ^ hallDlog T g x) = _; split_ifs with h
  · exact absurd h hx
  · exact omega6_pow_mod _
private lemma orderOf_hallSexticChar (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1) :
    orderOf (hallSexticChar hT6 hg) = 6 := by
  set χ := hallSexticChar hT6 hg; have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  have h6 : χ ^ 6 = 1 := by
    ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe,
      hallSexticChar_apply_ne_zero hT6 hg u.ne_zero, ← pow_mul, mul_comm _ 6, pow_mul,
      omega6_pow_six, one_pow]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h6) ?_; by_contra hndvd
  have hpos : 0 < orderOf χ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, h6⟩)
  have hlt : orderOf χ < 6 := lt_of_le_of_ne
    (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h6)) fun heq ↦ hndvd (heq ▸ dvd_rfl)
  have hu : IsUnit (g : ZMod T) := isUnit_zmod_of_orderOf_eq (by omega) hg
  have hg_eval := congrArg (fun ψ : MulChar (ZMod T) ℂ ↦ ψ (g : ZMod T)) (pow_orderOf_eq_one χ)
  rw [MulChar.pow_apply' χ hpos.ne' (g : ZMod T), MulChar.one_apply hu,
    hallSexticChar_apply_ne_zero hT6 hg hu.ne_zero, show hallDlog T g (g : ZMod T) = 1 by
      simpa [Nat.mod_eq_of_lt (by omega : 1 < T - 1)] using hallDlog_pow hg 1,
    Nat.mod_eq_of_lt (by decide : 1 < 6), pow_one] at hg_eval
  exact omega6_pow_ne_one hpos hlt hg_eval
private noncomputable def hallCharPoly (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) (x : ZMod T) : ℂ :=
  ∑ m ∈ Ico 1 6, hallCoeff m * (hallSexticChar hT6 hg x) ^ m
private lemma hallCharPoly_zero (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1) :
    hallCharPoly hT6 hg 0 = 0 := by
  rw [hallCharPoly, MulChar.map_zero]; refine sum_eq_zero fun m hm ↦ ?_
  rw [zero_pow (by have := (mem_Ico.mp hm).1; omega), mul_zero]
private lemma hallCharPoly_eq_neg_one_pow (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1)
    {n : ℕ} (hn : (n : ZMod T) ≠ 0) :
    hallCharPoly hT6 hg (n : ZMod T) = (-1 : ℂ) ^ (hallSexticSeq T g n : ℕ) := by
  rw [hallCharPoly, hallSexticChar_apply_ne_zero hT6 hg hn]
  set r := hallDlog T g (n : ZMod T) % 6
  simp_rw [show ∀ m, (omega6 ^ r) ^ m = omega6 ^ (m * r) from fun m ↦ by rw [← pow_mul, mul_comm]]
  have hmem : (n : ZMod T) ∈ hallSupport T g ↔ r = 0 ∨ r = 1 ∨ r = 3 := by
    rw [mem_hallSupport_iff, mem_hallCyclotomicCoset_iff_hallDlog_mod hT6 hg (by decide) hn,
      mem_hallCyclotomicCoset_iff_hallDlog_mod hT6 hg (by decide) hn,
      mem_hallCyclotomicCoset_iff_hallDlog_mod hT6 hg (by decide) hn]
  rw [sum_hallCoeff_mul_omega6_pow (Nat.mod_lt _ (by decide)), hallSexticSeq_apply]
  simp only [hmem]; split_ifs <;> norm_num

end SexticCharacter

/-! ### 3. Incomplete Character Sum Reduction and Correlation Bounds -/

section CorrelationBound

private lemma one_div_add_one_lt_log_add_one_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hx hx1) ((div_lt_one hx1).mpr (lt_add_one x)).ne
  rw [Real.log_div hx.ne' hx1.ne', show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp; ring] at hlt
  linarith
private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 := one_div_add_one_lt_log_add_one_sub_log (x := 1) (by norm_num); norm_num at h1; exact h1
private lemma three_halves_lt_log_seven : (3 / 2 : ℝ) < Real.log 7 := by
  have h34 := one_div_add_one_lt_log_add_one_sub_log (x := 3) (by norm_num)
  have hp := Real.log_lt_log (by positivity) (by norm_num : ((4 : ℝ) / 3) ^ 6 < 7)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hp; norm_num at h34 hp; linarith
private lemma sum_stdAddChar_mul_eq_ite {T : ℕ} [NeZero T] (x : ZMod T) :
    (∑ b : ZMod T, ZMod.stdAddChar (b * x)) = if x = 0 then (T : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := T)) x (ZMod.isPrimitive_stdAddChar T)
  rw [ZMod.card] at h; exact h.trans (by split_ifs <;> simp)
private lemma sum_zmod_eq_sum_range {T : ℕ} [NeZero T] {M : Type*} [AddCommMonoid M]
    (F : ZMod T → M) : (∑ z : ZMod T, F z) = ∑ r ∈ range T, F (r : ZMod T) :=
  sum_bij (fun (z : ZMod T) _ ↦ z.val) (fun z _ ↦ mem_range.mpr (ZMod.val_lt z))
    (fun _ _ _ _ h ↦ ZMod.val_injective T h)
    (fun r hr ↦ ⟨(r : ZMod T), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hr)⟩)
    (fun z _ ↦ by rw [ZMod.natCast_zmod_val])
private lemma norm_sum_range_stdAddChar_half_le {T j : ℕ} [NeZero T]
    (hj1 : 1 ≤ j) (hj2 : 2 * j < T) (M : ℕ) :
    ‖∑ y ∈ range M, ZMod.stdAddChar ((j : ZMod T) * (y : ZMod T))‖ ≤ (T : ℝ) / (2 * j) ∧
      ‖∑ y ∈ range M, ZMod.stdAddChar (-(j : ZMod T) * (y : ZMod T))‖ ≤ (T : ℝ) / (2 * j) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hj_half : 2 * ((j : ℝ) / T) < 1 := by
    rw [mul_div_assoc']; exact (div_lt_one hT_pos).mpr (by exact_mod_cast hj2)
  set ζ : ℂ := ZMod.stdAddChar (j : ZMod T)
  have hζ_eq : ζ = CircleMethod.stdExp ((j : ℝ) / T) := by
    dsimp [ζ]; rw [← Int.cast_natCast (n := j), ← CircleMethod.stdExp_div_eq_stdAddChar,
      Int.cast_natCast]
  have hdist : (j : ℝ) / T ≤ Real.distInt ((j : ℝ) / T) := by
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((j : ℝ) / T); rw [hm]
    rcases le_or_gt m 0 with hm0 | hm1
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      exact (by linarith : (j : ℝ) / T ≤ (j : ℝ) / T - m).trans (le_abs_self _)
    · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      rw [abs_sub_comm]; exact (by linarith : (j : ℝ) / T ≤ m - (j : ℝ) / T).trans (le_abs_self _)
  have h4 := hζ_eq ▸ CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one ((j : ℝ) / T)
  have hdenom : 4 * (j : ℝ) / T ≤ ‖ζ - 1‖ := by
    have hmul := mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 4)
    rw [mul_div_assoc'] at hmul; exact hmul.trans h4
  have hpos_d : 0 < 4 * (j : ℝ) / T := by positivity
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by rw [h1, sub_self, norm_zero] at hdenom; linarith
  have hpos_sum : ‖∑ y ∈ range M, ZMod.stdAddChar ((j : ZMod T) * (y : ZMod T))‖ ≤
      (T : ℝ) / (2 * j) := by
    simp_rw [show ∀ y : ℕ, ZMod.stdAddChar ((j : ZMod T) * (y : ZMod T)) = ζ ^ y from fun y ↦ by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm], geom_sum_eq hζ_ne M, norm_div]
    have hnum : ‖ζ ^ M - 1‖ ≤ 2 := (norm_sub_le _ _).trans
      (by rw [norm_pow, hζ_eq, CircleMethod.norm_stdExp, one_pow, norm_one]; norm_num)
    exact (div_le_div₀ zero_le_two hnum hpos_d hdenom).trans_eq
      (by field_simp [hT_pos.ne', hj_pos.ne']; ring)
  refine ⟨hpos_sum, ?_⟩
  have hconj : (∑ y ∈ range M, ZMod.stdAddChar (-(j : ZMod T) * (y : ZMod T))) =
      star (∑ y ∈ range M, ZMod.stdAddChar ((j : ZMod T) * (y : ZMod T))) := by
    rw [star_sum]; refine sum_congr rfl fun y _ ↦ ?_
    have h1 := CircleMethod.stdExp_div_eq_stdAddChar (q := T) (-((j * y : ℕ) : ℤ))
    have h2 := CircleMethod.stdExp_div_eq_stdAddChar (q := T) ((j * y : ℕ) : ℤ)
    push_cast at h1 h2
    rw [neg_mul, ← h1, ← h2, CircleMethod.star_stdExp, neg_div]
  rw [hconj, norm_star]; exact hpos_sum
private lemma norm_incomplete_sum_le_of_complete_bounds {T U : ℕ} [NeZero T]
    (hT7 : 7 ≤ T) (hT_odd : T % 2 = 1) (hU : U ≤ T) (G : ZMod T → ℂ)
    {B₀ B₁ : ℝ} (hB₁_nn : 0 ≤ B₁) (hfull : ‖∑ x : ZMod T, G x‖ ≤ B₀)
    (htwist : ∀ b : ZMod T, b ≠ 0 → ‖∑ x : ZMod T, G x * (ZMod.stdAddChar (b * x) : ℂ)‖ ≤ B₁) :
    ‖∑ n ∈ range U, G (n : ZMod T)‖ ≤ B₀ + (1 - Real.log 2 + Real.log T) * B₁ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  set c : ZMod T → ℂ := fun b ↦ ∑ n ∈ range U, ZMod.stdAddChar ((-b) * (n : ZMod T))
  set S : ZMod T → ℂ := fun b ↦ ∑ x : ZMod T, G x * (ZMod.stdAddChar (b * x) : ℂ)
  have hid : (T : ℂ) * (∑ n ∈ range U, G (n : ZMod T)) = ∑ b : ZMod T, c b * S b := by
    have hpt : ∀ n : ℕ, (T : ℂ) * G (n : ZMod T) =
        ∑ b : ZMod T, ZMod.stdAddChar ((-b) * (n : ZMod T)) * S b := fun n ↦ by
      calc (T : ℂ) * G (n : ZMod T)
          = ∑ x : ZMod T, G x * (if x - (n : ZMod T) = 0 then (T : ℂ) else 0) := by
            simp_rw [sub_eq_zero]; rw [sum_eq_single (n : ZMod T)
              (fun x _ hne ↦ by simp [hne]) (fun h ↦ absurd (mem_univ _) h)]; simp [mul_comm]
        _ = ∑ x : ZMod T, G x * ∑ b : ZMod T, ZMod.stdAddChar (b * (x - (n : ZMod T))) := by
            simp_rw [sum_stdAddChar_mul_eq_ite]
        _ = ∑ x : ZMod T, ∑ b : ZMod T,
              ZMod.stdAddChar ((-b) * (n : ZMod T)) * (G x * ZMod.stdAddChar (b * x)) :=
            sum_congr rfl fun x _ ↦ by
              rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
              rw [show b * (x - (n : ZMod T)) = b * x + (-b) * (n : ZMod T) by ring,
                AddChar.map_add_eq_mul]; ring
        _ = ∑ b : ZMod T, ZMod.stdAddChar ((-b) * (n : ZMod T)) * S b := by
            rw [sum_comm]; simp_rw [← mul_sum]; rfl
    rw [mul_sum]; simp_rw [hpt]; rw [sum_comm]
    exact sum_congr rfl fun b _ ↦ (sum_mul _ _ _).symm
  have hrange : range T = insert 0 (Ico 1 T) := by
    ext b; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [sum_zmod_eq_sum_range, hrange, sum_insert (by simp : 0 ∉ Ico 1 T), Nat.cast_zero] at hid
  have hb0 : ‖c 0 * S 0‖ ≤ (T : ℝ) * B₀ := by
    rw [show c 0 = (U : ℂ) by simp [c], show S 0 = ∑ x : ZMod T, G x by simp [S],
      norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast hU) hfull (norm_nonneg _) hT_pos.le
  set m : ℕ := (T - 1) / 2
  set S_rest : ℂ := ∑ b ∈ Ico 1 T, c (b : ZMod T) * S (b : ZMod T)
  have hne_zmod : ∀ r : ℕ, 1 ≤ r → r < T → (r : ZMod T) ≠ 0 := fun r hr1 hrT h0 ↦ by
    have hv := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt hrT, ZMod.val_zero] at hv; omega
  have hsplit_m : (∑ b ∈ Ico 1 T, ‖c (b : ZMod T)‖ * ‖S (b : ZMod T)‖) ≤
      (T : ℝ) * (harmonic m : ℝ) * B₁ := by
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ T)]
    have hrefl : (∑ b ∈ Ico (m + 1) T, ‖c (b : ZMod T)‖ * ‖S (b : ZMod T)‖) =
        ∑ j ∈ Ico 1 (m + 1), ‖c ((T - j : ℕ) : ZMod T)‖ * ‖S ((T - j : ℕ) : ZMod T)‖ :=
      (sum_bij (fun j _ ↦ T - j) (fun j hj ↦ by rw [mem_Ico] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_Ico] at hj₁ hj₂; omega)
        (fun b hb ↦ ⟨T - b, mem_Ico.mpr ⟨by rw [mem_Ico] at hb; omega,
          by rw [mem_Ico] at hb; omega⟩, by rw [mem_Ico] at hb; omega⟩) (fun _ _ ↦ rfl)).symm
    rw [hrefl, ← sum_add_distrib, show Ico 1 (m + 1) = Icc 1 m by ext; simp [mem_Icc],
      harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum, sum_mul]
    refine sum_le_sum fun j hj ↦ ?_
    rw [mem_Icc] at hj; have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj.1
    obtain ⟨hpos_j, hneg_j⟩ := norm_sum_range_stdAddChar_half_le (T := T) hj.1 (by omega) U
    have hc_Tj : c ((T - j : ℕ) : ZMod T) =
        ∑ n ∈ range U, ZMod.stdAddChar ((j : ZMod T) * (n : ZMod T)) := by
      dsimp [c]; rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg]
    have h1 := mul_le_mul hneg_j (htwist _ (hne_zmod j hj.1 (by omega)))
      (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hc_Tj.symm ▸ hpos_j) (htwist _ (hne_zmod (T - j) (by omega) (by omega)))
      (norm_nonneg _) (by positivity)
    push_cast; exact (add_le_add h1 h2).trans_eq (by field_simp [hj_pos.ne']; ring)
  have hm_le : (m : ℝ) ≤ (T : ℝ) / 2 := by
    linarith [show 2 * (m : ℝ) ≤ (T : ℝ) by exact_mod_cast (by omega : 2 * m ≤ T)]
  have hharm_le : (harmonic m : ℝ) ≤ 1 - Real.log 2 + Real.log T := by
    have hlog := (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hm_le).trans_eq
      (Real.log_div (by positivity) (by norm_num))
    linarith [harmonic_le_one_add_log m, hlog]
  have hrest : ‖S_rest‖ ≤ (T : ℝ) * ((1 - Real.log 2 + Real.log T) * B₁) := by
    have h1 := ((norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _))).trans
      hsplit_m
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hharm_le hB₁_nn) hT_pos.le]
  refine le_of_mul_le_mul_left ?_ hT_pos
  have hlhs : (T : ℝ) * ‖∑ n ∈ range U, G (n : ZMod T)‖ = ‖c 0 * S 0 + S_rest‖ := by
    rw [← Complex.norm_natCast T, ← norm_mul, hid]
  linarith [hlhs, norm_add_le (c 0 * S 0) S_rest, hb0, hrest]
private lemma norm_incomplete_hallSexticChar_prod_le {T g k U : ℕ} [Fact T.Prime]
    (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1) (hk : 1 ≤ k)
    (hUT : U ≤ T) {D : Fin k → ℕ} (hD : StrictMono D) (hDT : ∀ j : Fin k, D j < T)
    {m : Fin k → ℕ} (hm : ∀ j : Fin k, m j ∈ Ico 1 6) :
    ‖∑ n ∈ range U, hallSexticChar hT6 hg (∏ j : Fin k, ((n : ZMod T) + (D j : ZMod T)) ^ (m j))‖ ≤
      2 * (k : ℝ) * Real.sqrt T * Real.log T := by
  classical
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg; let _ : NeZero T := ⟨by omega⟩
  set χ := hallSexticChar hT6 hg; have hord : orderOf χ = 6 := orderOf_hallSexticChar hT6 hg
  let φ : Fin k → ZMod T := fun j ↦ (D j : ZMod T)
  have hφ_inj : Function.Injective φ := fun i j hij ↦ hD.injective (by
    have hv := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (hDT i), ZMod.val_natCast_of_lt (hDT j)] at hv)
  set A : Finset (ZMod T) := univ.image φ; let j₀ : Fin k := ⟨0, hk⟩
  have hA_card : #A = k := by rw [card_image_of_injective _ hφ_inj, card_fin]
  let e : ZMod T → ℕ := fun a ↦ ∑ i : Fin k, if φ i = a then m i else 0
  have he_apply : ∀ j : Fin k, e (φ j) = m j := fun j ↦ by
    dsimp [e]; rw [sum_eq_single j (fun i _ hne ↦ ite_eq_right (fun h ↦ hne (hφ_inj h)))
      (fun h ↦ absurd (mem_univ j) h), ite_eq_left rfl]
  simp_rw [show ∀ x : ZMod T,
      (∏ j : Fin k, (x + (D j : ZMod T)) ^ (m j)) = ∏ a ∈ A, (x + a) ^ (e a) from fun x ↦ by
    rw [prod_image (fun _ _ _ _ h ↦ hφ_inj h)]; exact prod_congr rfl fun j _ ↦ by rw [he_apply j]]
  have he_ndvd : ∃ a ∈ A, ¬ orderOf χ ∣ e a := ⟨φ j₀, mem_image_of_mem φ (mem_univ j₀), by
    rw [hord, he_apply j₀]; have := mem_Ico.mp (hm j₀)
    exact fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega⟩
  have hfull := ZMod.norm_sum_mulChar_prod_add_pow_le e he_ndvd; rw [hA_card] at hfull
  have hinc := norm_incomplete_sum_le_of_complete_bounds h7 (by omega) hUT
    (fun x ↦ χ (∏ a ∈ A, (x + a) ^ (e a))) (B₁ := (k : ℝ) * Real.sqrt T) (by positivity) hfull
    fun b _ ↦ by simpa [hA_card] using
      ZMod.norm_sum_mulChar_prod_add_pow_mul_stdAddChar_le b e he_ndvd
  have hlogT : (3 / 2 : ℝ) < Real.log T := three_halves_lt_log_seven.trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast h7 : (7 : ℝ) ≤ T))
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcoef : ((k : ℝ) - 1) + (1 - Real.log 2 + Real.log T) * (k : ℝ) ≤
      2 * (k : ℝ) * Real.log T := by nlinarith [half_lt_log_two]
  exact (hinc.trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg T)).trans_eq (by ring))
private lemma norm_corrSum_sub_hallCharPoly_prod_le {T g k U : ℕ} [Fact T.Prime]
    (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1) (hUT : U ≤ T) (D : Fin k → ℕ) :
    ‖(corrSum (hallSexticSeq T g) U D : ℂ) -
        ∑ n ∈ range U, ∏ j : Fin k, hallCharPoly hT6 hg ((n + D j : ℕ) : ZMod T)‖ ≤ (k : ℝ) := by
  classical
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg; let _ : NeZero T := ⟨by omega⟩
  let term : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (∑ j : Fin k, (hallSexticSeq T g (n + D j) : ℕ)) -
    ∏ j : Fin k, hallCharPoly hT6 hg ((n + D j : ℕ) : ZMod T)
  set Bad : Finset ℕ := (range U).filter fun n ↦ ∃ j : Fin k, ((n + D j : ℕ) : ZMod T) = 0
  have hsub_eq : (corrSum (hallSexticSeq T g) U D : ℂ) -
      (∑ n ∈ range U, ∏ j : Fin k, hallCharPoly hT6 hg ((n + D j : ℕ) : ZMod T)) =
      ∑ n ∈ Bad, term n := by
    rw [corrSum_def, Int.cast_sum]; simp_rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← sum_sub_distrib, ← sum_filter_add_sum_filter_not (range U)
      (fun n ↦ ∃ j : Fin k, ((n + D j : ℕ) : ZMod T) = 0) term]
    have hgood : (∑ n ∈ (range U).filter
        (fun n ↦ ¬ ∃ j : Fin k, ((n + D j : ℕ) : ZMod T) = 0), term n) = 0 :=
      sum_eq_zero fun n hn ↦ by
        have hnot : ¬ ∃ j : Fin k, ((n + D j : ℕ) : ZMod T) = 0 := (mem_filter.mp hn).2
        push Not at hnot; dsimp [term]
        rw [sub_eq_zero, prod_congr rfl fun j _ ↦ hallCharPoly_eq_neg_one_pow hT6 hg (hnot j),
          prod_pow_eq_pow_sum]
    rw [hgood, add_zero]
  have hterm_norm : ∀ n ∈ Bad, ‖term n‖ = 1 := fun n hn ↦ by
    rcases (mem_filter.mp hn).2 with ⟨j₀, hj₀⟩; dsimp [term]
    rw [prod_eq_zero (mem_univ j₀) (by rw [hj₀, hallCharPoly_zero]), sub_zero, norm_pow, norm_neg,
      norm_one, one_pow]
  have hbad_sub : Bad ⊆ (univ : Finset (Fin k)).image (fun j ↦ (-(D j : ZMod T)).val) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnU, j, hj⟩
    rw [Nat.cast_add] at hj; have hval := congrArg ZMod.val (eq_neg_of_add_eq_zero_left hj)
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hnU) hUT)] at hval
    exact mem_image.mpr ⟨j, mem_univ j, hval.symm⟩
  have hbad_card : #Bad ≤ k := (card_le_card hbad_sub).trans (card_image_le.trans_eq (card_fin k))
  rw [hsub_eq]; exact (norm_sum_le _ _).trans ((sum_congr rfl hterm_norm).trans_le
    (by simpa using (by exact_mod_cast hbad_card : (#Bad : ℝ) ≤ k)))

/-- Sharper $(7/3)^k$ upper bound on individual correlation sums of Hall's sextic sequence: for
every prime $T \equiv 1 \pmod 6$, primitive root $g \bmod T$, $k \ge 1$, $N \le T$, $U \le N$, and
strictly increasing shifts $D : \mathrm{Fin}\, k \to \mathbb{N}$ with $U + D_j \le N$,
$|\mathrm{corrSum}(\mathcal{H}, U, D)| \le 3 (7/3)^k k \sqrt{T} \log T$. -/
theorem corrSum_hallSexticSeq_natAbs_le_seven_thirds
    {T g k N U : ℕ} [Fact T.Prime] (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1)
    (hk : 1 ≤ k) (hN : N ≤ T) {D : Fin k → ℕ} (hU : U ≤ N) (hD : StrictMono D)
    (hUD : ∀ j, U + D j ≤ N) : ((corrSum (hallSexticSeq T g) U D).natAbs : ℝ) ≤
      3 * (7 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt T * Real.log T := by
  classical
  have h7 : 7 ≤ T := seven_le_of_mod_six_eq_one hT6 hg
  have hlogT : (3 / 2 : ℝ) < Real.log T := three_halves_lt_log_seven.trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast h7 : (7 : ℝ) ≤ T))
  have hsqrtT : (1 : ℝ) ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ T))
  rcases Nat.eq_zero_or_pos U with rfl | hU_pos
  · rw [corrSum_def, range_zero, sum_empty, Int.natAbs_zero, Nat.cast_zero]; positivity
  have hUT : U ≤ T := hU.trans hN; have hDT : ∀ j, D j < T := fun j ↦ by have := hUD j; omega
  set χ := hallSexticChar hT6 hg; set P := Fintype.piFinset (fun _ : Fin k ↦ Ico 1 6)
  set S := ∑ n ∈ range U, ∏ j : Fin k, hallCharPoly hT6 hg ((n + D j : ℕ) : ZMod T)
  have hexpand : S = ∑ m ∈ P, (∏ j : Fin k, hallCoeff (m j)) *
      ∑ n ∈ range U, χ (∏ j : Fin k, ((n : ZMod T) + (D j : ZMod T)) ^ (m j)) := by
    have hpt : ∀ n : ℕ, (∏ j : Fin k, hallCharPoly hT6 hg ((n + D j : ℕ) : ZMod T)) =
        ∑ m ∈ P, (∏ j : Fin k, hallCoeff (m j)) *
          χ (∏ j : Fin k, ((n : ZMod T) + (D j : ZMod T)) ^ (m j)) := fun n ↦ by
      simp_rw [hallCharPoly]; dsimp [P]; rw [prod_univ_sum]; refine sum_congr rfl fun m _ ↦ ?_
      rw [prod_mul_distrib, map_prod]; congr 1
      exact prod_congr rfl fun j _ ↦ by rw [Nat.cast_add, map_pow]
    dsimp [S]; simp_rw [hpt]; rw [sum_comm]; exact sum_congr rfl fun m _ ↦ (mul_sum _ _ _).symm
  have hl1_pow : (∑ m ∈ P, ‖∏ j : Fin k, hallCoeff (m j)‖) ≤ (7 / 3 : ℝ) ^ k := by
    have h := prod_univ_sum (fun _ : Fin k ↦ Ico 1 6) (fun _ r ↦ ‖hallCoeff r‖)
    rw [prod_const, card_univ, Fintype.card_fin] at h; simp_rw [norm_prod]; rw [← h]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) sum_norm_hallCoeff_le k
  have hmain_norm : ‖S‖ ≤ 2 * (7 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt T * Real.log T := by
    rw [hexpand]
    calc ‖∑ m ∈ P, _‖
        ≤ ∑ m ∈ P, ‖∏ j : Fin k, hallCoeff (m j)‖ *
            ‖∑ n ∈ range U, χ (∏ j : Fin k, ((n : ZMod T) + (D j : ZMod T)) ^ (m j))‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _))
      _ ≤ ∑ m ∈ P, ‖∏ j : Fin k, hallCoeff (m j)‖ * (2 * (k : ℝ) * Real.sqrt T * Real.log T) :=
          sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
            (norm_incomplete_hallSexticChar_prod_le hT6 hg hk hUT hD hDT
              (Fintype.mem_piFinset.mp hm)) (norm_nonneg _)
      _ = (∑ m ∈ P, ‖∏ j : Fin k, hallCoeff (m j)‖) * (2 * (k : ℝ) * Real.sqrt T * Real.log T) :=
          (sum_mul _ _ _).symm
      _ ≤ 2 * (7 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt T * Real.log T := by
          linarith [mul_le_mul_of_nonneg_right hl1_pow
            (by positivity : 0 ≤ 2 * (k : ℝ) * Real.sqrt T * Real.log T)]
  have herr := norm_corrSum_sub_hallCharPoly_prod_le hT6 hg hUT D
  have h1 : (1 : ℝ) ≤ (7 / 3 : ℝ) ^ k * (Real.sqrt T * Real.log T) := by
    have hpow_ge1 : (1 : ℝ) ≤ (7 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [show (1 : ℝ) ≤ Real.sqrt T * Real.log T by nlinarith]
  have hk_le : (k : ℝ) ≤ (7 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt T * Real.log T := by
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k)]
  have hnatAbs_eq : ((corrSum (hallSexticSeq T g) U D).natAbs : ℝ) =
      ‖(corrSum (hallSexticSeq T g) U D : ℂ)‖ := by
    rcases Int.natAbs_eq (corrSum (hallSexticSeq T g) U D) with hz | hz <;>
      { have hzC := congrArg (Int.cast : ℤ → ℂ) hz
        simp only [Int.cast_neg, Int.cast_natCast] at hzC; rw [hzC]; simp }
  rw [hnatAbs_eq]
  have htri : ‖(corrSum (hallSexticSeq T g) U D : ℂ)‖ ≤
      ‖(corrSum (hallSexticSeq T g) U D : ℂ) - S‖ + ‖S‖ := by
    simpa [sub_add_cancel] using norm_add_le ((corrSum (hallSexticSeq T g) U D : ℂ) - S) S
  linarith

/-- Sharper $(7/3)^k$ upper bound on the $N$th aperiodic correlation measure of order `k` of Hall's
sextic sequence: for every prime $T \equiv 1 \pmod 6$, primitive root $g \bmod T$, $k \ge 1$, and
$N \le T$, $C_k(\mathcal{H}, N) \le 3 (7/3)^k k \sqrt{T} \log T$. -/
theorem aperiodicCorrelation_hallSexticSeq_le_seven_thirds
    {T g k N : ℕ} [Fact T.Prime] (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1)
    (hk : 1 ≤ k) (hN : N ≤ T) : (aperiodicCorrelation (hallSexticSeq T g) k N : ℝ) ≤
      3 * (7 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt T * Real.log T := by
  set R : ℝ := 3 * (7 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt T * Real.log T
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (Fact.out : T.Prime).one_le)
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hle_floor : aperiodicCorrelation (hallSexticSeq T g) k N ≤ Nat.floor R :=
    aperiodicCorrelation_le_of_forall fun U D hU hD hUD ↦ (Nat.le_floor_iff hR_nn).mpr
      (corrSum_hallSexticSeq_natAbs_le_seven_thirds hT6 hg hk hN hU hD hUD)
  exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hR_nn)

/-- **Aly--Winterhof $k$th-order aperiodic correlation bound** (Eq. (9)): for every
prime $T \equiv 1 \pmod 6$, primitive root $g \bmod T$ (`orderOf (g : ZMod T) = T - 1`), $k \ge 1$,
and $N \le T$, $C_k(\mathcal{H}, N) \le 2 (14/3)^k k \sqrt{T} \log T$. -/
theorem aperiodicCorrelation_hallSexticSeq_le
    {T g k N : ℕ} [Fact T.Prime] (hT6 : T % 6 = 1) (hg : orderOf (g : ZMod T) = T - 1)
    (hk : 1 ≤ k) (hN : N ≤ T) : (aperiodicCorrelation (hallSexticSeq T g) k N : ℝ) ≤
      2 * (14 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt T * Real.log T := by
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (Fact.out : T.Prime).one_le)
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h3_le : 3 * (7 / 3 : ℝ) ^ k ≤ 2 * (14 / 3 : ℝ) ^ k := by
    rw [show (14 / 3 : ℝ) ^ k = (2 : ℝ) ^ k * (7 / 3 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    nlinarith [show (0 : ℝ) ≤ (7 / 3 : ℝ) ^ k by positivity]
  exact (aperiodicCorrelation_hallSexticSeq_le_seven_thirds hT6 hg hk hN).trans (by
    linarith [mul_le_mul_of_nonneg_right h3_le
      (by positivity : 0 ≤ (k : ℝ) * Real.sqrt T * Real.log T)])

end CorrelationBound

/-! ### 4. Concrete Non-Vacuity Witness (`T = 7, g = 3`) -/

section Witness
private lemma orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  have h6 : (3 : ZMod 7) ^ 6 = 1 := by decide
  have hpos : 0 < orderOf (3 : ZMod 7) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, h6⟩)
  have hle : orderOf (3 : ZMod 7) ≤ 6 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h6)
  have hpow : (3 : ZMod 7) ^ orderOf (3 : ZMod 7) = 1 := pow_orderOf_eq_one _
  set d := orderOf (3 : ZMod 7); interval_cases d <;> revert hpow <;> decide
private lemma hallSupport_seven_three : hallSupport 7 3 = {1, 3, 6} := by
  rw [hallSupport_def,
    hallCyclotomicCoset_eq_image_range (by decide) orderOf_three_zmod_seven 0,
    hallCyclotomicCoset_eq_image_range (by decide) orderOf_three_zmod_seven 1,
    hallCyclotomicCoset_eq_image_range (by decide) orderOf_three_zmod_seven 3]; decide
private lemma hallSexticSeq_seven_three_table :
    List.ofFn (fun i : Fin 7 ↦ hallSexticSeq 7 3 i.val) = [0, 1, 0, 1, 0, 0, 1] := by
  simp only [hallSexticSeq_apply, hallSupport_seven_three]; decide

/-- Concrete non-vacuity witness at `T = 7` and primitive root `g = 3`: verifies `Nat.Prime 7`,
`7 % 6 = 1`, `orderOf (3 : ZMod 7) = 6`, the exact period-`7` truth table `[0, 1, 0, 1, 0, 0, 1]`
of `hallSexticSeq 7 3`, `#(hallSupport 7 3) = 3`, and the Aly--Winterhof correlation bound
`aperiodicCorrelation_hallSexticSeq_le` for all `1 ≤ k` and `N ≤ 7`. -/
theorem hallSexticSeq_seven_three_witness :
    Nat.Prime 7 ∧ 7 % 6 = 1 ∧ orderOf (3 : ZMod 7) = 6 ∧
      List.ofFn (fun i : Fin 7 ↦ hallSexticSeq 7 3 i.val) = [0, 1, 0, 1, 0, 0, 1] ∧
      #(hallSupport 7 3) = 3 ∧
      ∀ k N : ℕ, 1 ≤ k → N ≤ 7 →
        (aperiodicCorrelation (hallSexticSeq 7 3) k N : ℝ) ≤
          2 * (14 / 3 : ℝ) ^ k * (k : ℝ) * Real.sqrt 7 * Real.log 7 := by
  have hp7 : Nat.Prime 7 := by decide
  let _ : Fact (Nat.Prime 7) := ⟨hp7⟩
  have h76 : 7 % 6 = 1 := by decide
  exact ⟨hp7, h76, orderOf_three_zmod_seven, hallSexticSeq_seven_three_table,
    card_hallSupport h76 orderOf_three_zmod_seven,
    fun _ _ hk hN ↦ aperiodicCorrelation_hallSexticSeq_le h76 orderOf_three_zmod_seven hk hN⟩
end Witness

end Papers.arxiv_2107_11840
