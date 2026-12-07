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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2107_11840.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import PaperLib.NumberTheory.GaussSum.TwistedUnitNorm
import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.RootsOfUnity.Complex
import Papers.arxiv_2107_11840.ComplexityCorrelation
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Binary $m$-Sequences, Shift-and-Add Property, and Incomplete Correlation Bounds

This module formalizes binary $m$-sequences over `GaloisField 2 ℓ` via the finite-field trace,
proving their $(2^\ell - 1)$-periodicity, linear complexity bound $L(\mathcal{S}, N) \le \ell$,
shift-and-add property, periodic full-peak existence at order $k \le 3$ (Table 1), and
incomplete first- and second-order aperiodic correlation bounds
$C_1(\mathcal{S}, N), C_2(\mathcal{S}, N) \le 2^{\ell / 2} (\ell \log 2 + 1) + 1$ for
`arXiv:2107.11840v1`.

## Main declarations

* `Papers.arxiv_2107_11840.mSequence`: binary $m$-sequence
  $s_n = \mathrm{Tr}_{\mathbb{F}_{2^\ell}/\mathbb{F}_2}(\alpha^n)$.
* `Papers.arxiv_2107_11840.exists_primitive_unit_galoisField`: existence of a primitive element
  of order $2^\ell - 1$ in `(GaloisField 2 ℓ)ˣ`.
* `Papers.arxiv_2107_11840.mSequence_periodic`,
  `Papers.arxiv_2107_11840.nthLinearComplexity_mSequence_le`,
  `Papers.arxiv_2107_11840.mSequence_shift_add`,
  `Papers.arxiv_2107_11840.exists_hasPeriodicFullPeak_mSequence`: periodicity, linear complexity,
  shift-and-add property, and Table 1 periodic full-peak existence (`k ≤ 3`).
* `Papers.arxiv_2107_11840.aperiodicCorrelation_mSequence_one_le`,
  `Papers.arxiv_2107_11840.aperiodicCorrelation_mSequence_two_le`: incomplete first- and
  second-order aperiodic correlation bounds.

## Source correspondence

* `main.tex`: Section 2, Table 1 for
  $m$-sequences of period $2^\ell - 1$ and linear complexity $\ell$
  (`exists_hasPeriodicFullPeak_mSequence`).
-/

public section

namespace Papers.arxiv_2107_11840

open Finset

/-! ### 5. Binary $m$-Sequences via Finite-Field Trace -/

section MSequence

private lemma natCast_zmod_two_add (x y : Fin 2) :
    (((x + y : Fin 2) : ℕ) : ZMod 2) = ((x : ℕ) : ZMod 2) + ((y : ℕ) : ZMod 2) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma natCast_zmod_two_mul (x y : Fin 2) :
    (((x * y : Fin 2) : ℕ) : ZMod 2) = ((x : ℕ) : ZMod 2) * ((y : ℕ) : ZMod 2) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma natCast_zmod_two_sum {ι : Type*} (s : Finset ι) (u : ι → Fin 2) :
    (((∑ j ∈ s, u j : Fin 2) : ℕ) : ZMod 2) = ∑ j ∈ s, ((u j : ℕ) : ZMod 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, natCast_zmod_two_add, ih]

/-- Binary $m$-sequence associated to a unit `α : (GaloisField 2 ℓ)ˣ`, defined by
$s_n = \mathrm{Tr}_{\mathbb{F}_{2^\ell} / \mathbb{F}_2}(\alpha^n) \in \mathrm{Fin}\, 2$. -/
noncomputable def mSequence {ℓ : ℕ} (α : (GaloisField 2 ℓ)ˣ) (n : ℕ) : Fin 2 :=
  ⟨(Algebra.trace (ZMod 2) (GaloisField 2 ℓ) ((α : GaloisField 2 ℓ) ^ n)).val, ZMod.val_lt _⟩

/-- Defining equation for `mSequence`. -/
theorem mSequence_def {ℓ : ℕ} (α : (GaloisField 2 ℓ)ˣ) (n : ℕ) :
    mSequence α n =
      ⟨(Algebra.trace (ZMod 2) (GaloisField 2 ℓ) ((α : GaloisField 2 ℓ) ^ n)).val,
        ZMod.val_lt _⟩ := by
  unfold mSequence; rfl

/-- Evaluation of `mSequence α n` in `ZMod 2`. -/
@[simp, grind =]
theorem mSequence_apply {ℓ : ℕ} (α : (GaloisField 2 ℓ)ˣ) (n : ℕ) :
    ((mSequence α n : ℕ) : ZMod 2) =
      Algebra.trace (ZMod 2) (GaloisField 2 ℓ) ((α : GaloisField 2 ℓ) ^ n) := by
  rw [mSequence_def, ZMod.natCast_zmod_val]

/-- Non-vacuity witness: for every `ℓ ≥ 1`, `(GaloisField 2 ℓ)ˣ` admits a primitive element `α`
of order `2 ^ ℓ - 1`. -/
theorem exists_primitive_unit_galoisField (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ α : (GaloisField 2 ℓ)ˣ, orderOf α = 2 ^ ℓ - 1 := by
  classical
  have instPrime : Fact (Nat.Prime 2) := Nat.fact_prime_two
  let instFintypeF : Fintype (GaloisField 2 ℓ) := Fintype.ofFinite _
  obtain ⟨α, hgen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 ℓ)ˣ)
  refine ⟨α, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, Fintype.card_units,
    ← Nat.card_eq_fintype_card, GaloisField.card 2 ℓ (by omega)]

/-- Every trace sequence `mSequence α` over `GaloisField 2 ℓ` is `(2 ^ ℓ - 1)`-periodic. -/
theorem mSequence_periodic {ℓ : ℕ} (α : (GaloisField 2 ℓ)ˣ) :
    Function.Periodic (mSequence α) (2 ^ ℓ - 1) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    intro n
    rfl
  · classical
    intro n
    have instPrime : Fact (Nat.Prime 2) := Nat.fact_prime_two
    let instFintypeF : Fintype (GaloisField 2 ℓ) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField 2 ℓ)ˣ = 2 ^ ℓ - 1 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 ℓ hℓ]
    have hpow : α ^ (2 ^ ℓ - 1) = 1 := by
      rw [← hcard]
      exact pow_card_eq_one
    have hpow_coe : (α : GaloisField 2 ℓ) ^ (2 ^ ℓ - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    simp only [mSequence_def, pow_add, hpow_coe, mul_one]

/-- For `1 ≤ ℓ`, the $N$th linear complexity of `mSequence α` is at most `ℓ`. -/
theorem nthLinearComplexity_mSequence_le {ℓ : ℕ} (α : (GaloisField 2 ℓ)ˣ)
    (hℓ : 1 ≤ ℓ) (N : ℕ) :
    nthLinearComplexity (mSequence α) N ≤ ℓ := by
  have instPrime : Fact (Nat.Prime 2) := Nat.fact_prime_two
  let F := GaloisField 2 ℓ
  let x : F := (α : F)
  let P : Polynomial (ZMod 2) := minpoly (ZMod 2) x
  have hint : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral x
  have hdeg_le : P.natDegree ≤ ℓ := by
    have hle := minpoly.natDegree_le (A := ZMod 2) (B := GaloisField 2 ℓ) (α : GaloisField 2 ℓ)
    simpa [P, GaloisField.finrank 2 (by omega : ℓ ≠ 0)] using hle
  let Q : Polynomial (ZMod 2) := Polynomial.X ^ (ℓ - P.natDegree) * P
  have hQ_monic : Q.Monic := (Polynomial.monic_X_pow (ℓ - P.natDegree)).mul (minpoly.monic hint)
  have hQ_deg : Q.natDegree = ℓ := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (minpoly.ne_zero hint), Polynomial.natDegree_X_pow (ℓ - P.natDegree)]
    exact Nat.sub_add_cancel hdeg_le
  have hQ_aeval : Polynomial.aeval x Q = 0 := by
    simp [Q, P, minpoly.aeval]
  have hQ_expand : Q =
      (∑ j ∈ Finset.range ℓ, Polynomial.C (Q.coeff j) * Polynomial.X ^ j) +
        Polynomial.X ^ ℓ := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' Q (by omega : Q.natDegree < ℓ + 1)
    rw [Finset.sum_range_succ] at hsum
    have hlead : Q.coeff ℓ = 1 := by
      rw [← hQ_deg]
      exact hQ_monic.leadingCoeff
    rwa [hlead, map_one, one_mul] at hsum
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hneg : ∀ y : F, -y = y := fun y ↦
    (eq_neg_of_add_eq_zero_left (by rw [← two_mul y, h2, zero_mul])).symm
  have hx_pow : x ^ ℓ =
      ∑ j ∈ Finset.range ℓ, algebraMap (ZMod 2) F (Q.coeff j) * x ^ j := by
    have haev := congrArg (Polynomial.aeval x) hQ_expand
    rw [hQ_aeval, map_add, map_sum, map_pow, Polynomial.aeval_X] at haev
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] at haev
    have hsub := eq_neg_of_add_eq_zero_right haev.symm
    rwa [hneg] at hsub
  let taps : Fin ℓ → Fin 2 := fun j ↦ ⟨(Q.coeff j).val, ZMod.val_lt _⟩
  rw [nthLinearComplexity_def]
  refine linearComplexity_le_of_isLFSRGenerated (a := taps) (isLFSRGenerated_iff.mpr fun i hi ↦ ?_)
  have hx_shift : x ^ (i + ℓ) =
      ∑ j ∈ Finset.range ℓ, Q.coeff j • (x ^ (i + j)) := by
    calc
      x ^ (i + ℓ) = x ^ i * x ^ ℓ := pow_add x i ℓ
      _ = x ^ i * ∑ j ∈ Finset.range ℓ, algebraMap (ZMod 2) F (Q.coeff j) * x ^ j := by
          rw [hx_pow]
      _ = ∑ j ∈ Finset.range ℓ, Q.coeff j • (x ^ (i + j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.smul_def, pow_add]
          ring
  have htr : Algebra.trace (ZMod 2) F (x ^ (i + ℓ)) =
      ∑ j ∈ Finset.range ℓ, Q.coeff j * Algebra.trace (ZMod 2) F (x ^ (i + j)) := by
    rw [hx_shift, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul]
  have htr_fin : Algebra.trace (ZMod 2) F (x ^ (i + ℓ)) =
      ∑ j : Fin ℓ, Q.coeff j * Algebra.trace (ZMod 2) F (x ^ (i + (j : ℕ))) := by
    rw [htr, ← Fin.sum_univ_eq_sum_range]
  simp only [prefixSeq_apply]
  have hzmod :
      ((mSequence α (i + ℓ) : ℕ) : ZMod 2) =
        (((∑ j : Fin ℓ, taps j * mSequence α (i + (j : ℕ)) : Fin 2) : ℕ) : ZMod 2) := by
    rw [natCast_zmod_two_sum]
    simp_rw [natCast_zmod_two_mul]
    have h1 : ((mSequence α (i + ℓ) : ℕ) : ZMod 2) =
        Algebra.trace (ZMod 2) F (x ^ (i + ℓ)) :=
      ZMod.natCast_zmod_val
        (Algebra.trace (ZMod 2) (GaloisField 2 ℓ) ((α : GaloisField 2 ℓ) ^ (i + ℓ)))
    have h2' : ∀ j : Fin ℓ,
        ((taps j : ℕ) : ZMod 2) * ((mSequence α (i + (j : ℕ)) : ℕ) : ZMod 2) =
          Q.coeff j * Algebra.trace (ZMod 2) F (x ^ (i + (j : ℕ))) := fun j ↦ by
      have ht : ((taps j : ℕ) : ZMod 2) = Q.coeff (j : ℕ) :=
        ZMod.natCast_zmod_val (Q.coeff (j : ℕ))
      have hm : ((mSequence α (i + (j : ℕ)) : ℕ) : ZMod 2) =
          Algebra.trace (ZMod 2) F (x ^ (i + (j : ℕ))) :=
        ZMod.natCast_zmod_val
          (Algebra.trace (ZMod 2) (GaloisField 2 ℓ) ((α : GaloisField 2 ℓ) ^ (i + (j : ℕ))))
      rw [ht, hm]
    rw [h1, Finset.sum_congr rfl fun j _ ↦ h2' j, htr_fin]
  apply Fin.ext
  have hval := congrArg ZMod.val hzmod
  rwa [ZMod.val_natCast_of_lt (mSequence α (i + ℓ)).isLt,
    ZMod.val_natCast_of_lt (∑ j : Fin ℓ, taps j * mSequence α (i + (j : ℕ))).isLt] at hval

/-- Shift-and-add property of `mSequence α`: for a primitive unit `α : (GaloisField 2 ℓ)ˣ`
(`orderOf α = 2 ^ ℓ - 1`), whenever `(α : GaloisField 2 ℓ) ^ d₁ ≠ (α : GaloisField 2 ℓ) ^ d₂`,
there exists `d₃ < 2 ^ ℓ - 1` such that `mSequence α (n + d₁) + mSequence α (n + d₂) =
mSequence α (n + d₃)` for all `n : ℕ`. -/
theorem mSequence_shift_add {ℓ : ℕ} {α : (GaloisField 2 ℓ)ˣ}
    (hα : orderOf α = 2 ^ ℓ - 1) {d₁ d₂ : ℕ}
    (hd : (α : GaloisField 2 ℓ) ^ d₁ ≠ (α : GaloisField 2 ℓ) ^ d₂) :
    ∃ d₃ < 2 ^ ℓ - 1, ∀ n : ℕ,
      mSequence α (n + d₁) + mSequence α (n + d₂) = mSequence α (n + d₃) := by
  classical
  have instPrime : Fact (Nat.Prime 2) := Nat.fact_prime_two
  let F := GaloisField 2 ℓ
  let instFintypeF : Fintype F := Fintype.ofFinite F
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    have hpos : 0 < orderOf α := orderOf_pos α
    omega
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hneg : ∀ y : F, -y = y := fun y ↦
    (eq_neg_of_add_eq_zero_left (by rw [← two_mul y, h2, zero_mul])).symm
  have hsum_ne : (α : F) ^ d₁ + (α : F) ^ d₂ ≠ 0 := by
    intro h0
    have heq : (α : F) ^ d₁ = -(α : F) ^ d₂ := eq_neg_of_add_eq_zero_left h0
    rw [hneg] at heq
    exact hd heq
  let u : Fˣ := Units.mk0 ((α : F) ^ d₁ + (α : F) ^ d₂) hsum_ne
  have hcard : Fintype.card Fˣ = 2 ^ ℓ - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 ℓ hℓ0]
  have htop : Subgroup.zpowers α = ⊤ := by
    dsimp [F] at hcard
    exact Subgroup.eq_top_of_card_eq (Subgroup.zpowers α)
      (by rw [Nat.card_zpowers, hα, Nat.card_eq_fintype_card, hcard])
  have hu_mem : u ∈ Subgroup.zpowers α := htop ▸ Subgroup.mem_top u
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu_mem
  have hT_pos : 0 < 2 ^ ℓ - 1 := by rw [← hα]; exact orderOf_pos α
  let d₃ : ℕ := (m % ((2 ^ ℓ - 1 : ℕ) : ℤ)).toNat
  have hd₃_lt : d₃ < 2 ^ ℓ - 1 := by
    have hlt := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hT_pos)
    have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hT_pos.ne')
    dsimp [d₃]
    omega
  have hd₃_eq : α ^ d₃ = u := by
    have hdiv : ((d₃ : ℕ) : ℤ) + ((2 ^ ℓ - 1 : ℕ) : ℤ) * (m / ((2 ^ ℓ - 1 : ℕ) : ℤ)) = m := by
      have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hT_pos.ne')
      have h1 : ((d₃ : ℕ) : ℤ) = m % ((2 ^ ℓ - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
      rw [h1, add_comm]
      exact Int.mul_ediv_add_emod m ((2 ^ ℓ - 1 : ℕ) : ℤ)
    calc
      α ^ d₃ = α ^ ((d₃ : ℕ) : ℤ) := (zpow_natCast α d₃).symm
      _ = α ^ ((d₃ : ℕ) : ℤ) * (α ^ (2 ^ ℓ - 1)) ^ (m / ((2 ^ ℓ - 1 : ℕ) : ℤ)) := by
          rw [← hα, pow_orderOf_eq_one, one_zpow, mul_one]
      _ = α ^ (((d₃ : ℕ) : ℤ) + ((2 ^ ℓ - 1 : ℕ) : ℤ) * (m / ((2 ^ ℓ - 1 : ℕ) : ℤ))) := by
          rw [← zpow_natCast α (2 ^ ℓ - 1), ← zpow_mul, ← zpow_add]
      _ = α ^ m := by rw [hdiv]
      _ = u := hm
  refine ⟨d₃, hd₃_lt, fun n ↦ ?_⟩
  have hu_coe : (α : F) ^ d₃ = (α : F) ^ d₁ + (α : F) ^ d₂ := by
    rw [← Units.val_pow_eq_pow_val, hd₃_eq]
    rfl
  have hpow_eq : (α : F) ^ (n + d₁) + (α : F) ^ (n + d₂) = (α : F) ^ (n + d₃) := by
    rw [pow_add, pow_add, ← mul_add, ← hu_coe, ← pow_add]
  have htr_eq :
      Algebra.trace (ZMod 2) F ((α : F) ^ (n + d₁)) +
          Algebra.trace (ZMod 2) F ((α : F) ^ (n + d₂)) =
        Algebra.trace (ZMod 2) F ((α : F) ^ (n + d₃)) := by
    rw [← map_add, hpow_eq]
  apply Fin.ext
  have hval := congrArg ZMod.val htr_eq
  rw [ZMod.val_add] at hval
  exact hval

/-- Shift-and-add property for distinct shifts `d₁ < d₂ < 2 ^ ℓ - 1`. -/
theorem mSequence_shift_add_of_lt {ℓ : ℕ} {α : (GaloisField 2 ℓ)ˣ}
    (hα : orderOf α = 2 ^ ℓ - 1) {d₁ d₂ : ℕ} (hd₁₂ : d₁ < d₂)
    (hd₂ : d₂ < 2 ^ ℓ - 1) :
    ∃ d₃ < 2 ^ ℓ - 1, ∀ n : ℕ,
      mSequence α (n + d₁) + mSequence α (n + d₂) = mSequence α (n + d₃) := by
  refine mSequence_shift_add hα fun heq ↦ ?_
  have heq_u : α ^ d₁ = α ^ d₂ := Units.ext heq
  have hsub : α ^ (d₂ - d₁) = 1 := by
    rw [pow_sub α hd₁₂.le, heq_u, mul_inv_cancel]
  have hdvd : 2 ^ ℓ - 1 ∣ d₂ - d₁ := by
    rw [← hα]
    exact orderOf_dvd_of_pow_eq_one hsub
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma int_neg_one_pow_zmod_two_val (t : ZMod 2) :
    (((-1 : ℤ) ^ t.val : ℤ) : ℂ) = ZMod.stdAddChar t := by
  fin_cases t
  · change (((-1 : ℤ) ^ (0 : ZMod 2).val : ℤ) : ℂ) = ZMod.stdAddChar (0 : ZMod 2)
    simp
  · change (((-1 : ℤ) ^ ((1 : ℤ) : ZMod 2).val : ℤ) : ℂ) = ZMod.stdAddChar ((1 : ℤ) : ZMod 2)
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast (N := 2) 1]
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    have hval1 : (((1 : ℤ) : ZMod 2)).val = 1 := by decide
    rw [hval1]
    norm_num

private lemma norm_sum_range_stdExp_le {U : ℕ} {β : ℝ} (hβ : Real.distInt β ≠ 0) :
    ‖∑ r ∈ Finset.range U, CircleMethod.stdExp ((r : ℝ) * β)‖ ≤
      1 / (2 * Real.distInt β) := by
  have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one β
  have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm hβ)
  have hne1 : CircleMethod.stdExp β ≠ 1 := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at h4
    linarith
  have hsum_eq : (∑ r ∈ Finset.range U, CircleMethod.stdExp ((r : ℝ) * β)) =
      ∑ r ∈ Finset.range U, CircleMethod.stdExp β ^ r :=
    Finset.sum_congr rfl fun r _ ↦ CircleMethod.stdExp_nat_mul r β
  rw [hsum_eq, geom_sum_eq hne1 U, norm_div]
  have hnum : ‖CircleMethod.stdExp β ^ U - 1‖ ≤ 2 := by
    calc
      ‖CircleMethod.stdExp β ^ U - 1‖ ≤ ‖CircleMethod.stdExp β ^ U‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow]
  calc
    ‖CircleMethod.stdExp β ^ U - 1‖ / ‖CircleMethod.stdExp β - 1‖
        ≤ 2 / (4 * Real.distInt β) := div_le_div₀ zero_le_two hnum (by positivity) h4
    _ = 1 / (2 * Real.distInt β) := by ring

private lemma sum_Ico_inv_div_two_mul_distInt_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∑ j ∈ Finset.Ico (1 : ℕ) (2 ^ ℓ - 1),
      1 / (2 * Real.distInt ((j : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ)))) ≤
      ((2 ^ ℓ - 1 : ℕ) : ℝ) * (ℓ * Real.log 2 + 1) := by
  set T : ℕ := 2 ^ ℓ - 1
  have h2pow : 4 ≤ 2 ^ ℓ := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  have hT_ge : 3 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := by positivity
  set M : ℕ := 2 ^ (ℓ - 1) - 1
  have h2pow_pred : 2 ≤ 2 ^ (ℓ - 1) := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM_ge : 1 ≤ M := by omega
  have hT_eq : T = 2 * M + 1 := by
    have hp : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hT_real : (T : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hT_eq
  let g : ℕ → ℝ := fun j ↦ 1 / (2 * Real.distInt ((j : ℝ) / (T : ℝ)))
  have hsplit : (∑ j ∈ Finset.Ico 1 T, g j) =
      (∑ j ∈ Finset.Ico 1 (M + 1), g j) + ∑ j ∈ Finset.Ico (M + 1) T, g j :=
    (Finset.sum_Ico_consecutive g (by omega) (by omega)).symm
  have hlow : ∀ j ∈ Finset.Ico 1 (M + 1), g j = (T : ℝ) / (2 * (j : ℝ)) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjM⟩
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    have hj_le : (j : ℝ) ≤ (T : ℝ) / 2 := by
      have : (j : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp hjM
      linarith
    have hmul := GaussSum.mul_distInt_div_eq_of_le_half hT_pos hj_pos.le hj_le
    dsimp [g]
    have hd_ne : Real.distInt ((j : ℝ) / (T : ℝ)) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      linarith
    field_simp [hd_ne, hj_pos.ne']
    linarith
  have hhigh : (∑ j ∈ Finset.Ico (M + 1) T, g j) =
      ∑ k ∈ Finset.Ico 1 (M + 1), (T : ℝ) / (2 * (k : ℝ)) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ T - k)
      (fun k hk ↦ by
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hkM⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := (Finset.mem_Ico.mp hk₁).2
        have h2 := (Finset.mem_Ico.mp hk₂).2
        omega)
      (fun j hj ↦ by
        rcases Finset.mem_Ico.mp hj with ⟨hj1, hjT⟩
        exact ⟨T - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ ?_)
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkM⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_le : (k : ℝ) ≤ (T : ℝ) / 2 := by
      have : (k : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp hkM
      linarith
    have hsub_cast : (((T - k : ℕ) : ℝ)) / (T : ℝ) = ((T : ℝ) - (k : ℝ)) / (T : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hmul := GaussSum.mul_distInt_sub_div_eq_of_le_half hT_pos hk_pos.le hk_le
    dsimp [g]
    rw [hsub_cast]
    have hd_ne : Real.distInt (((T : ℝ) - (k : ℝ)) / (T : ℝ)) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      linarith
    field_simp [hd_ne, hk_pos.ne']
    linarith
  have hsum_eq : (∑ j ∈ Finset.Ico 1 T, g j) =
      (T : ℝ) * ∑ k ∈ Finset.Ico 1 (M + 1), (1 / (k : ℝ)) := by
    rw [hsplit, Finset.sum_congr rfl hlow, hhigh, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hharm : (∑ k ∈ Finset.Ico 1 (M + 1), (1 / (k : ℝ))) ≤ ℓ * Real.log 2 + 1 := by
    have hsplit1 : (∑ k ∈ Finset.Ico 1 (M + 1), (1 / (k : ℝ))) =
        1 + ∑ k ∈ Finset.Ico 1 M, (1 / ((k : ℝ) + 1)) := by
      have hsucc : Finset.Ico 1 (M + 1) = insert 1 (Finset.Ico 2 (M + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsucc, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, div_one]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by
          rcases Finset.mem_Ico.mp hk with ⟨hk2, hkM⟩
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 := (Finset.mem_Ico.mp hk₁).1
          have h2 := (Finset.mem_Ico.mp hk₂).1
          omega)
        (fun j hj ↦ by
          rcases Finset.mem_Ico.mp hj with ⟨hj1, hjM⟩
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk ↦ by
          have hk2 := (Finset.mem_Ico.mp hk).1
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          ring_nf)
    have hhalf : (∑ k ∈ Finset.Ico 1 M, (1 / ((k : ℝ) + 1))) ≤
        (1 / 2 : ℝ) *
          ∑ k ∈ Finset.Ico 1 ((M - 1) + 1), (1 / (k : ℝ) + 1 / ((k : ℝ) + 1)) := by
      rw [Nat.sub_add_cancel hM_ge, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1
      have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le hk1 (by linarith)
      linarith
    have hlog := GaussSum.sum_Ico_inv_add_inv_add_one_le_two_mul_log (M - 1)
    have hlog_bound : Real.log (2 * ((M - 1 : ℕ) : ℝ) + 1) ≤ ℓ * Real.log 2 := by
      have hpos1 : (0 : ℝ) < 2 * ((M - 1 : ℕ) : ℝ) + 1 := by positivity
      have hle2pow : 2 * ((M - 1 : ℕ) : ℝ) + 1 ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (M - 1) + 1 ≤ 2 ^ ℓ)
      calc
        Real.log (2 * ((M - 1 : ℕ) : ℝ) + 1) ≤ Real.log ((2 ^ ℓ : ℕ) : ℝ) :=
          Real.log_le_log hpos1 hle2pow
        _ = ℓ * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith
  change (∑ j ∈ Finset.Ico 1 T, g j) ≤ (T : ℝ) * (ℓ * Real.log 2 + 1)
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left hharm hT_pos.le

private lemma norm_sum_range_traceAddChar_mSequence_le {ℓ : ℕ} {α : (GaloisField 2 ℓ)ˣ}
    (hα : orderOf α = 2 ^ ℓ - 1) (hℓ : 2 ≤ ℓ) (β : (GaloisField 2 ℓ)ˣ)
    {U : ℕ} (hU : U ≤ 2 ^ ℓ - 1) :
    ‖∑ n ∈ Finset.range U,
        FiniteField.traceAddChar 2 (GaloisField 2 ℓ)
          ((β : GaloisField 2 ℓ) * (α : GaloisField 2 ℓ) ^ n)‖ ≤
      (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (ℓ * Real.log 2 + 1) + 1 := by
  classical
  have instPrime : Fact (Nat.Prime 2) := Nat.fact_prime_two
  let F := GaloisField 2 ℓ
  let instFintypeF : Fintype F := Fintype.ofFinite F
  let ψ₀ : AddChar F ℂ := FiniteField.traceAddChar 2 F
  set T : ℕ := 2 ^ ℓ - 1
  have h2pow : 4 ≤ 2 ^ ℓ := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  have hT_pos : 0 < T := by omega
  have hT_real_pos : (0 : ℝ) < T := by positivity
  have instNeZeroT : NeZero T := ⟨hT_pos.ne'⟩
  have hcardF : Fintype.card F = 2 ^ ℓ := by
    dsimp [F]
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 ℓ (by omega)]
  have hcardU : Nat.card Fˣ = T := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardF]
  have instNeZeroExp : NeZero (Monoid.exponent Fˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have instRoots : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  let instFinChar : Fintype (MulChar F ℂ) := Fintype.ofFinite _
  have hpow_inj : Set.InjOn (fun n : ℕ ↦ α ^ n) (Finset.range T) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 : n₁ < orderOf α := by rw [hα]; exact Finset.mem_range.mp hn₁
    have h2 : n₂ < orderOf α := by rw [hα]; exact Finset.mem_range.mp hn₂
    exact pow_injOn_Iio_orderOf h1 h2 heq
  have hfourier :
      (T : ℂ) * ∑ n ∈ Finset.range U, ψ₀ ((β : F) * (α : F) ^ n) =
        ∑ χ : MulChar F ℂ,
          (∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)) *
            (∑ n ∈ Finset.range T, χ ((α : F) ^ n) * ψ₀ ((β : F) * (α : F) ^ n)) := by
    have hswap :
        (∑ χ : MulChar F ℂ,
          (∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)) *
            (∑ n ∈ Finset.range T, χ ((α : F) ^ n) * ψ₀ ((β : F) * (α : F) ^ n))) =
          ∑ n ∈ Finset.range T, ψ₀ ((β : F) * (α : F) ^ n) *
            ∑ r ∈ Finset.range U,
              ∑ χ : MulChar F ℂ, χ ((α : F) ^ n) * χ⁻¹ (((α ^ r : Fˣ) : F)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (MulChar F ℂ)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun χ _ ↦ by push_cast; ring
    rw [hswap]
    have hinner : ∀ n ∈ Finset.range T,
        ψ₀ ((β : F) * (α : F) ^ n) *
          (∑ r ∈ Finset.range U,
            ∑ χ : MulChar F ℂ, χ ((α : F) ^ n) * χ⁻¹ (((α ^ r : Fˣ) : F))) =
          if n ∈ Finset.range U then (T : ℂ) * ψ₀ ((β : F) * (α : F) ^ n) else 0 := by
      intro n hn
      have horth : ∀ r ∈ Finset.range U,
          (∑ χ : MulChar F ℂ, χ ((α : F) ^ n) * χ⁻¹ (((α ^ r : Fˣ) : F))) =
            if r = n then (T : ℂ) else 0 := fun r hr ↦ by
        rw [MulChar.sum_mul_inv_apply_unit ((α : F) ^ n) (α ^ r), hcardU]
        have hrT : r ∈ Finset.range T :=
          Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hU)
        by_cases hrn : r = n
        · rw [ite_eq_left hrn, ite_eq_left (by rw [hrn]; push_cast; rfl)]
        · rw [ite_eq_right hrn, ite_eq_right
            (fun h ↦ hrn (hpow_inj hn hrT (Units.ext (by simpa using h))).symm)]
      rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq']
      by_cases hnU : n ∈ Finset.range U
      · rw [ite_eq_left hnU, ite_eq_left hnU, mul_comm]
      · rw [ite_eq_right hnU, ite_eq_right hnU, mul_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.range_mono hU),
      ← Finset.mul_sum]
  have hgauss_eval : ∀ χ : MulChar F ℂ,
      (∑ n ∈ Finset.range T, χ ((α : F) ^ n) * ψ₀ ((β : F) * (α : F) ^ n)) =
        χ⁻¹ (β : F) * gaussSum χ ψ₀ := by
    intro χ
    let φ : Fin T → Fˣ := fun n ↦ β * α ^ (n : ℕ)
    have hφ_inj : Function.Injective φ := fun n₁ n₂ heq ↦ Fin.ext <|
      hpow_inj (Finset.mem_range.mpr n₁.isLt) (Finset.mem_range.mpr n₂.isLt) (mul_left_cancel heq)
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by rw [Fintype.card_fin, Fintype.card_units, hcardF]⟩
    have hsum_u :
        (∑ n ∈ Finset.range T, χ ((α : F) ^ n) * ψ₀ ((β : F) * (α : F) ^ n)) =
          χ⁻¹ (β : F) * ∑ u : Fˣ, χ (u : F) * ψ₀ (u : F) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_bij (fun n _ ↦ φ n) (fun _ _ ↦ Finset.mem_univ _)
        (fun n₁ _ n₂ _ h ↦ hφ_inj h)
        (fun u _ ↦ ⟨Function.surjInv hφ_bij.surjective u, Finset.mem_univ _,
          Function.surjInv_eq hφ_bij.surjective u⟩) fun n _ ↦ ?_
      have h1 : χ ((α : F) ^ (n : ℕ)) = χ⁻¹ (β : F) * χ ((φ n : Fˣ) : F) := by
        rw [MulChar.inv_apply_unit, ← map_mul, ← Units.val_mul, inv_mul_cancel_left]
        push_cast; rfl
      rw [h1]; dsimp [φ]; ring
    rw [hsum_u]
    congr 1
    change (∑ u : Fˣ, χ (u : F) * ψ₀ (u : F)) = ∑ x : F, χ x * ψ₀ x
    conv_rhs =>
      rw [← Finset.add_sum_erase Finset.univ (fun x : F ↦ χ x * ψ₀ x) (Finset.mem_univ (0 : F)),
        MulChar.map_zero, zero_mul, zero_add]
    exact Finset.sum_bij (fun u _ ↦ (u : F))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h ↦ Units.ext h)
      (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have htriv_gauss : gaussSum (1 : MulChar F ℂ) ψ₀ = -1 := by
    change (∑ x : F, (1 : MulChar F ℂ) x * ψ₀ x) = -1
    rw [← Finset.add_sum_erase Finset.univ
      (fun x : F ↦ (1 : MulChar F ℂ) x * ψ₀ x) (Finset.mem_univ (0 : F)),
      MulChar.map_zero, zero_mul, zero_add]
    have hsub : (∑ x ∈ Finset.univ.erase (0 : F), (1 : MulChar F ℂ) x * ψ₀ x) =
        ∑ u : Fˣ, ψ₀ (1 * (u : F)) :=
      Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
        (fun u _ ↦ ⟨(u : F), Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩,
          Units.ext rfl⟩)
        fun x hx ↦ by
          rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (Finset.mem_erase.mp hx).1),
            one_mul, one_mul]; rfl
    rw [hsub]
    simpa [ψ₀] using FiniteField.sum_units_traceAddChar_mul 2 (1 : F)
  have hsplit_char :
      (T : ℂ) * ∑ n ∈ Finset.range U, ψ₀ ((β : F) * (α : F) ^ n) =
        -(U : ℂ) + ∑ χ ∈ (Finset.univ : Finset (MulChar F ℂ)).erase 1,
          (∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)) * (χ⁻¹ (β : F) * gaussSum χ ψ₀) := by
    rw [hfourier]; simp_rw [hgauss_eval]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar F ℂ))]
    congr 1
    have h1r : (∑ r ∈ Finset.range U, (1 : MulChar F ℂ)⁻¹ ((α : F) ^ r)) = U := by
      have hterm : ∀ r : ℕ, (1 : MulChar F ℂ)⁻¹ ((α : F) ^ r) = 1 := fun r ↦ by
        rw [inv_one, MulChar.one_apply (by exact_mod_cast (α ^ r).isUnit)]
      simp_rw [hterm]; simp
    have h1b : (1 : MulChar F ℂ)⁻¹ (β : F) = 1 := by rw [inv_one, MulChar.one_apply β.isUnit]
    rw [h1r, h1b, htriv_gauss]; ring
  have hroot_map : ∀ χ : MulChar F ℂ,
      ∃ j < T, CircleMethod.stdExp ((j : ℝ) / (T : ℝ)) = χ⁻¹ (α : F) := fun χ ↦ by
    have hpow1 : (χ⁻¹ (α : F)) ^ T = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hα, pow_orderOf_eq_one, Units.val_one,
        MulChar.map_one]
    obtain ⟨j, hjT, hj_eq⟩ :=
      (Complex.isPrimitiveRoot_exp T hT_pos.ne').eq_pow_of_pow_eq_one hpow1
    refine ⟨j, hjT, ?_⟩
    rw [← hj_eq, CircleMethod.stdExp_def, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  let jOf : MulChar F ℂ → ℕ := fun χ ↦ Classical.choose (hroot_map χ)
  have hjOf_spec : ∀ χ : MulChar F ℂ,
      jOf χ < T ∧ CircleMethod.stdExp ((jOf χ : ℝ) / (T : ℝ)) = χ⁻¹ (α : F) :=
    fun χ ↦ Classical.choose_spec (hroot_map χ)
  have htop : Subgroup.zpowers α = ⊤ :=
    Subgroup.eq_top_of_card_eq (Subgroup.zpowers α)
      (by rw [Nat.card_zpowers, hα, Nat.card_eq_fintype_card, Fintype.card_units, hcardF])
  have hjOf_inj : Function.Injective jOf := by
    intro χ₁ χ₂ heq
    have hinv_eq : χ₁⁻¹ (α : F) = χ₂⁻¹ (α : F) := by
      rw [← (hjOf_spec χ₁).2, ← (hjOf_spec χ₂).2, heq]
    have hmul_inv : ∀ χ : MulChar F ℂ, χ⁻¹ (α : F) * χ (α : F) = 1 := fun χ ↦ by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply α.isUnit]
    have hα_eq : χ₁ (α : F) = χ₂ (α : F) := by
      have h1 : χ₁⁻¹ (α : F) * χ₁ (α : F) = χ₁⁻¹ (α : F) * χ₂ (α : F) := by
        rw [hmul_inv χ₁, hinv_eq, hmul_inv χ₂]
      have hne0 : χ₁⁻¹ (α : F) ≠ 0 := fun h0 ↦ by
        have := hmul_inv χ₁; rw [h0, zero_mul] at this; exact zero_ne_one this
      exact mul_left_cancel₀ hne0 h1
    have hinv_a : χ₁ ((α⁻¹ : Fˣ) : F) = χ₂ ((α⁻¹ : Fˣ) : F) := by
      have hm1 : χ₁ ((α⁻¹ : Fˣ) : F) * χ₁ (α : F) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have hm2 : χ₂ ((α⁻¹ : Fˣ) : F) * χ₂ (α : F) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have hne0' : χ₂ (α : F) ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hm2; exact zero_ne_one hm2
      have heq_mul : χ₁ ((α⁻¹ : Fˣ) : F) * χ₂ (α : F) = χ₂ ((α⁻¹ : Fˣ) : F) * χ₂ (α : F) := by
        rw [← hα_eq, hm1, hα_eq, hm2]
      exact mul_right_cancel₀ hne0' heq_mul
    ext x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top x)
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · have hx_eq : (x : F) = (α : F) ^ k := by rw [← hm, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [hx_eq, map_pow, map_pow, hα_eq]
    · have hx_eq : (x : F) = ((α⁻¹ : Fˣ) : F) ^ k := by
        rw [← hm, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      rw [hx_eq, map_pow, map_pow, hinv_a]
  have hchar_sum_le :
      (∑ χ ∈ (Finset.univ : Finset (MulChar F ℂ)).erase 1,
        ‖∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)‖) ≤
        ∑ j ∈ Finset.Ico 1 T,
          ‖∑ r ∈ Finset.range U, CircleMethod.stdExp ((r : ℝ) * ((j : ℝ) / (T : ℝ)))‖ := by
    let gSum : ℕ → ℝ := fun j ↦
      ‖∑ r ∈ Finset.range U, CircleMethod.stdExp ((r : ℝ) * ((j : ℝ) / (T : ℝ)))‖
    have hcongr :
        (∑ χ ∈ (Finset.univ : Finset (MulChar F ℂ)).erase 1,
          ‖∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)‖) =
          ∑ χ ∈ (Finset.univ : Finset (MulChar F ℂ)).erase 1, gSum (jOf χ) :=
      Finset.sum_congr rfl fun χ _ ↦ congrArg norm <| Finset.sum_congr rfl fun r _ ↦ by
        rw [map_pow, ← (hjOf_spec χ).2, ← CircleMethod.stdExp_nat_mul, mul_comm (r : ℝ)]
    have himg : ((Finset.univ : Finset (MulChar F ℂ)).erase 1).image jOf ⊆ Finset.Ico 1 T := by
      rw [Finset.image_subset_iff]
      intro χ hχ
      have hne1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
      have hj0 : jOf χ ≠ 0 := fun h0 ↦ by
        have h1 : jOf 1 = 0 := by
          have hs := (hjOf_spec 1).2
          rw [inv_one, MulChar.one_apply α.isUnit] at hs
          by_contra hne
          have hlt := (hjOf_spec 1).1
          have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one ((jOf 1 : ℝ) / (T : ℝ))
          rw [hs, sub_self, norm_zero] at h4
          rcases le_total ((jOf 1 : ℝ)) ((T : ℝ) / 2) with hle | hgt
          · have h1m := GaussSum.mul_distInt_div_eq_of_le_half hT_real_pos (by positivity) hle
            have hjp : (0 : ℝ) < jOf 1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
            nlinarith
          · have hsub : ((jOf 1 : ℝ)) / (T : ℝ) = ((T : ℝ) - ((T - jOf 1 : ℕ) : ℝ)) / (T : ℝ) := by
              rw [Nat.cast_sub hlt.le]; ring
            have hk_nn : (0 : ℝ) ≤ ((T - jOf 1 : ℕ) : ℝ) := by positivity
            have hk_le : ((T - jOf 1 : ℕ) : ℝ) ≤ (T : ℝ) / 2 := by
              rw [Nat.cast_sub hlt.le]; linarith
            rw [hsub] at h4
            have h1m := GaussSum.mul_distInt_sub_div_eq_of_le_half hT_real_pos hk_nn hk_le
            have hjp : (0 : ℝ) < ((T - jOf 1 : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
            nlinarith
        exact hne1 (hjOf_inj (h0.trans h1.symm))
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, (hjOf_spec χ).1⟩
    rw [hcongr, ← Finset.sum_image (fun χ₁ _ χ₂ _ h ↦ hjOf_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ norm_nonneg _
  have hsqrt_eq : Real.sqrt (Fintype.card F) = (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
    rw [hcardF, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hterm_norm : ∀ χ ∈ (Finset.univ : Finset (MulChar F ℂ)).erase 1,
      ‖(∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)) * (χ⁻¹ (β : F) * gaussSum χ ψ₀)‖ ≤
        (2 : ℝ) ^ ((ℓ : ℝ) / 2) * ‖∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)‖ := fun χ hχ ↦ by
    have hng : ‖gaussSum χ ψ₀‖ = (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
      rw [TauCeti.norm_gaussSum (Finset.ne_of_mem_erase hχ)
        (FiniteField.isPrimitive_traceAddChar 2 F), hsqrt_eq]
    rw [norm_mul, norm_mul, MulChar.norm_apply_unit χ⁻¹ β, one_mul, hng, mul_comm]
  have hgeo_bound :
      (∑ j ∈ Finset.Ico 1 T,
        ‖∑ r ∈ Finset.range U, CircleMethod.stdExp ((r : ℝ) * ((j : ℝ) / (T : ℝ)))‖) ≤
        (T : ℝ) * (ℓ * Real.log 2 + 1) := by
    refine (Finset.sum_le_sum fun j hj ↦ norm_sum_range_stdExp_le ?_).trans
      (sum_Ico_inv_div_two_mul_distInt_le hℓ)
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjT⟩
    rw [ne_eq, Real.distInt_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hmul_int : (j : ℤ) = k * (T : ℤ) := by
      exact_mod_cast (div_eq_iff hT_real_pos.ne').mp hk
    have hk_pos : 0 < k := by nlinarith
    have hle : (T : ℤ) ≤ j := by nlinarith
    omega
  have htotal : (T : ℝ) * ‖∑ n ∈ Finset.range U, ψ₀ ((β : F) * (α : F) ^ n)‖ ≤
      (T : ℝ) * ((2 : ℝ) ^ ((ℓ : ℝ) / 2) * (ℓ * Real.log 2 + 1) + 1) := by
    have hUT : (U : ℝ) ≤ T := by exact_mod_cast hU
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by positivity
    calc
      (T : ℝ) * ‖∑ n ∈ Finset.range U, ψ₀ ((β : F) * (α : F) ^ n)‖
          = ‖(T : ℂ) * ∑ n ∈ Finset.range U, ψ₀ ((β : F) * (α : F) ^ n)‖ := by
            rw [norm_mul, Complex.norm_natCast]
      _ ≤ ‖-(U : ℂ)‖ + ∑ χ ∈ (Finset.univ : Finset (MulChar F ℂ)).erase 1,
            ‖(∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)) * (χ⁻¹ (β : F) * gaussSum χ ψ₀)‖ := by
          rw [hsplit_char]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ (U : ℝ) + (2 : ℝ) ^ ((ℓ : ℝ) / 2) *
            ∑ χ ∈ (Finset.univ : Finset (MulChar F ℂ)).erase 1,
              ‖∑ r ∈ Finset.range U, χ⁻¹ ((α : F) ^ r)‖ := by
          rw [norm_neg, Complex.norm_natCast, Finset.mul_sum]
          exact add_le_add le_rfl (Finset.sum_le_sum hterm_norm)
      _ ≤ (T : ℝ) + (2 : ℝ) ^ ((ℓ : ℝ) / 2) * ((T : ℝ) * (ℓ * Real.log 2 + 1)) :=
          add_le_add hUT (mul_le_mul_of_nonneg_left (hchar_sum_le.trans hgeo_bound) h2nn)
      _ = (T : ℝ) * ((2 : ℝ) ^ ((ℓ : ℝ) / 2) * (ℓ * Real.log 2 + 1) + 1) := by ring
  exact le_of_mul_le_mul_left htotal hT_real_pos

/-- Incomplete first-order aperiodic correlation bound for binary $m$-sequences: for `2 ≤ ℓ`,
primitive `α : (GaloisField 2 ℓ)ˣ` (`orderOf α = 2 ^ ℓ - 1`), and `N ≤ 2 ^ ℓ - 1`,
$C_1(\mathcal{S}, N) \le 2^{\ell / 2} (\ell \log 2 + 1) + 1$. -/
theorem aperiodicCorrelation_mSequence_one_le {ℓ : ℕ} {α : (GaloisField 2 ℓ)ˣ}
    (hα : orderOf α = 2 ^ ℓ - 1) (hℓ : 2 ≤ ℓ) {N : ℕ} (hN : N ≤ 2 ^ ℓ - 1) :
    (aperiodicCorrelation (mSequence α) 1 N : ℝ) ≤
      (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (ℓ * Real.log 2 + 1) + 1 := by
  have instPrime : Fact (Nat.Prime 2) := Nat.fact_prime_two
  let B : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (ℓ * Real.log 2 + 1) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  refine le_trans ?_ (Nat.floor_le hB_nn)
  rw [Nat.cast_le]
  refine aperiodicCorrelation_le_of_forall fun U D hUN _ _ ↦ Nat.le_floor ?_
  have hcorr_eq : corrSum (mSequence α) U D =
      ∑ n ∈ Finset.range U, (-1 : ℤ) ^ (mSequence α (n + D 0) : ℕ) := by
    rw [corrSum_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Fin.sum_univ_one]
  have hcast_eq : ((corrSum (mSequence α) U D).natAbs : ℝ) =
      ‖∑ n ∈ Finset.range U,
        FiniteField.traceAddChar 2 (GaloisField 2 ℓ)
          (((α ^ D 0 : (GaloisField 2 ℓ)ˣ) : GaloisField 2 ℓ) * (α : GaloisField 2 ℓ) ^ n)‖ := by
    have hnorm : ((corrSum (mSequence α) U D).natAbs : ℝ) =
        ‖(corrSum (mSequence α) U D : ℂ)‖ := by simp
    rw [hnorm, hcorr_eq, Int.cast_sum]
    refine congrArg norm (Finset.sum_congr rfl fun n _ ↦ ?_)
    have harg : (α : GaloisField 2 ℓ) ^ (n + D 0) =
        ((α ^ D 0 : (GaloisField 2 ℓ)ˣ) : GaloisField 2 ℓ) * (α : GaloisField 2 ℓ) ^ n := by
      push_cast; rw [pow_add, mul_comm]
    simp only [mSequence, harg]
    rw [FiniteField.traceAddChar_apply, int_neg_one_pow_zmod_two_val]
    congr 1
    let trEval : Algebra (ZMod 2) (GaloisField 2 ℓ) → ZMod 2 := fun instA ↦
      (@Algebra.trace (ZMod 2) (GaloisField 2 ℓ) _ _ instA).toFun
        (((α ^ D 0 : (GaloisField 2 ℓ)ˣ) : GaloisField 2 ℓ) * (α : GaloisField 2 ℓ) ^ n)
    exact congrArg trEval (Subsingleton.elim _ _)
  rw [hcast_eq]
  exact norm_sum_range_traceAddChar_mSequence_le hα hℓ (α ^ D 0) (hUN.trans hN)

/-- Incomplete second-order aperiodic correlation bound for binary $m$-sequences: for `2 ≤ ℓ`,
primitive `α : (GaloisField 2 ℓ)ˣ` (`orderOf α = 2 ^ ℓ - 1`), and `N ≤ 2 ^ ℓ - 1`,
$C_2(\mathcal{S}, N) \le 2^{\ell / 2} (\ell \log 2 + 1) + 1$. -/
theorem aperiodicCorrelation_mSequence_two_le {ℓ : ℕ} {α : (GaloisField 2 ℓ)ˣ}
    (hα : orderOf α = 2 ^ ℓ - 1) (hℓ : 2 ≤ ℓ) {N : ℕ} (hN : N ≤ 2 ^ ℓ - 1) :
    (aperiodicCorrelation (mSequence α) 2 N : ℝ) ≤
      (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (ℓ * Real.log 2 + 1) + 1 := by
  have instPrime : Fact (Nat.Prime 2) := Nat.fact_prime_two
  let B : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (ℓ * Real.log 2 + 1) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  refine le_trans ?_ (Nat.floor_le hB_nn)
  rw [Nat.cast_le]
  refine aperiodicCorrelation_le_of_forall fun U D hUN hD hUD ↦ Nat.le_floor ?_
  by_cases hU0 : U = 0
  · subst hU0; simpa [corrSum_def] using hB_nn
  · have hd12 : D 0 < D 1 := hD (by decide : (0 : Fin 2) < 1)
    have hd2 : D 1 < 2 ^ ℓ - 1 := by have := hUD 1; omega
    obtain ⟨d₃, _, hd₃⟩ := mSequence_shift_add_of_lt hα hd12 hd2
    have hcorr_eq : corrSum (mSequence α) U D =
        ∑ n ∈ Finset.range U, (-1 : ℤ) ^ (mSequence α (n + d₃) : ℕ) := by
      rw [corrSum_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Fin.sum_univ_two, ← hd₃ n]
      generalize mSequence α (n + D 0) = a
      generalize mSequence α (n + D 1) = b
      fin_cases a <;> fin_cases b <;> rfl
    have hcast_eq : ((corrSum (mSequence α) U D).natAbs : ℝ) =
        ‖∑ n ∈ Finset.range U,
          FiniteField.traceAddChar 2 (GaloisField 2 ℓ)
            (((α ^ d₃ : (GaloisField 2 ℓ)ˣ) : GaloisField 2 ℓ) * (α : GaloisField 2 ℓ) ^ n)‖ := by
      have hnorm : ((corrSum (mSequence α) U D).natAbs : ℝ) =
          ‖(corrSum (mSequence α) U D : ℂ)‖ := by simp
      rw [hnorm, hcorr_eq, Int.cast_sum]
      refine congrArg norm (Finset.sum_congr rfl fun n _ ↦ ?_)
      have harg : (α : GaloisField 2 ℓ) ^ (n + d₃) =
          ((α ^ d₃ : (GaloisField 2 ℓ)ˣ) : GaloisField 2 ℓ) * (α : GaloisField 2 ℓ) ^ n := by
        push_cast; rw [pow_add, mul_comm]
      simp only [mSequence, harg]
      rw [FiniteField.traceAddChar_apply, int_neg_one_pow_zmod_two_val]
      congr 1
      let trEval : Algebra (ZMod 2) (GaloisField 2 ℓ) → ZMod 2 := fun instA ↦
        (@Algebra.trace (ZMod 2) (GaloisField 2 ℓ) _ _ instA).toFun
          (((α ^ d₃ : (GaloisField 2 ℓ)ˣ) : GaloisField 2 ℓ) * (α : GaloisField 2 ℓ) ^ n)
      exact congrArg trEval (Subsingleton.elim _ _)
    rw [hcast_eq]
    exact norm_sum_range_traceAddChar_mSequence_le hα hℓ (α ^ d₃) (hUN.trans hN)

/-- Periodic full-peak bound for binary $m$-sequences (Table 1, row 1): for every `ℓ ≥ 2` and
unit `α : (GaloisField 2 ℓ)ˣ`, `mSequence α` has a full peak in the periodic correlation measure of
period `2 ^ ℓ - 1` at some order `k` with `1 < k ≤ 3`. -/
theorem exists_hasPeriodicFullPeak_mSequence {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (α : (GaloisField 2 ℓ)ˣ) :
    ∃ k, 1 < k ∧ k ≤ 3 ∧ HasPeriodicFullPeak (mSequence α) k (2 ^ ℓ - 1) := by
  have hT2 : 2 ≤ 2 ^ ℓ - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
    omega
  have hsum : ∑ i ∈ Finset.range ((3 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i = 2 ^ ℓ := by
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    rw [show (3 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.choose_zero_right, Nat.choose_one_right]
    omega
  have hle : 2 ^ nthLinearComplexity (mSequence α) (2 * (2 ^ ℓ - 1)) ≤
      ∑ i ∈ Finset.range ((3 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i := by
    rw [hsum]
    exact Nat.pow_le_pow_right (by decide) (nthLinearComplexity_mSequence_le α (by omega) _)
  exact exists_hasPeriodicFullPeak_of_sum_choose_ge (mSequence_periodic α) hT2 (by decide) hle

/-- Primitive-generator witness for Table 1 (row 1): for every `ℓ ≥ 2`, there exists a primitive
unit `α : (GaloisField 2 ℓ)ˣ` of order `2 ^ ℓ - 1` whose `mSequence α` admits a periodic full peak
at some order `k` with `1 < k ≤ 3`. -/
theorem exists_primitive_hasPeriodicFullPeak_mSequence (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ α : (GaloisField 2 ℓ)ˣ, orderOf α = 2 ^ ℓ - 1 ∧
      ∃ k, 1 < k ∧ k ≤ 3 ∧ HasPeriodicFullPeak (mSequence α) k (2 ^ ℓ - 1) := by
  obtain ⟨α, hα⟩ := exists_primitive_unit_galoisField ℓ (by omega)
  exact ⟨α, hα, exists_hasPeriodicFullPeak_mSequence hℓ α⟩

end MSequence

end Papers.arxiv_2107_11840
