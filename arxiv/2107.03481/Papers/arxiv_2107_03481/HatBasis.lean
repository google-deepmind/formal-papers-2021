module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Black, Philipp Schulze, Benjamin
   Unger, "Decomposition of flow data via gradient-based transport optimization",
   arXiv:2107.03481 (v1), https://arxiv.org/abs/2107.03481. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_03481.Defs
public import Papers.arxiv_2107_03481.PeriodicShift

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Periodic Hat Basis Functions and Periodic Sobolev Elements

Equivalence between `1`-indexed finite-element grid indices and `ZMod n`, `1`-periodic `P₁`
hat basis functions `ψ_k` and piecewise derivatives `ψ'_k` on `Ω = (0, 1)`, periodic Sobolev
elements `hatMode` in `H¹_per(0, 1)`, and grid-shift identities modulo `n` from
Black–Schulze–Unger (`arXiv:2107.03481v2`). All results use standard Lean axioms.

## Main declarations

- `finToZMod`, `zmodToFin`, `finZModEquiv`, `paperModIndex`,
  `zmodToFin_add_intCast_eq_paperModIndex`: bijection between `Fin n` (representing `1`-indexed
  grid nodes `{1, ..., n}`) and `ZMod n` matching `((ℓ + q - 1) mod n) + 1`.
- `hatBase`, `hatDerivBase`, `hatFun`, `hatDerivFun`: `1`-periodic `P₁` hat basis functions and
  piecewise derivatives on `ℝ`, with periodicity (`hatFun_periodic`, `hatDerivFun_periodic`),
  grid-shift identities (`hatFun_sub_grid`, `hatDerivFun_sub_grid`), and exact agreement with the
  piecewise formulas on `(0, 1]` and `(0, 1)` (`hatFun_zero_eq_paper_last`,
  `hatFun_eq_paper_interior`, `hatDerivFun_zero_eq_paper_last`, `hatDerivFun_eq_paper_interior`).
- `hatMode`, `value_hatMode_ae`, `gradient_hatMode_ae`, `pathRep_hatMode`: periodic Sobolev
  elements `ψ_k ∈ H¹_per(0, 1)` for `2 ≤ n`.
- `periodicShiftL_hatMode_ae`, `periodicShiftL_gradient_hatMode_ae`,
  `periodicShiftL_hatMode_grid`, `periodicShiftL_gradient_hatMode_grid`: pointwise almost
  everywhere shift evaluation and exact grid-shift action `T(q / n) ψ_ℓ = ψ_{ℓ + q}`.

## Source correspondence

- Compiled source `BlaSU21c.tex` (`arXiv:2107.03481v2`): Appendix A (`sec:shiftedInnerProducts`,
  L1083–1119 and L1134–1139).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2107_03481

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

section IndexEquiv

/-- Map a `0`-based index `i : Fin n` (representing the `1`-based grid index `ℓ = i.1 + 1 ∈
{1, ..., n}`) to `ZMod n`, sending the last node `ℓ = n` (`i.1 = n - 1`) to `0 : ZMod n` and
interior nodes `1 ≤ ℓ ≤ n - 1` to `(ℓ : ZMod n)`. -/
def finToZMod {n : ℕ} (i : Fin n) : ZMod n :=
  ((i.1 + 1 : ℕ) : ZMod n)

/-- Unfolded definition of `finToZMod`. -/
theorem finToZMod_def {n : ℕ} (i : Fin n) :
    finToZMod i = ((i.1 + 1 : ℕ) : ZMod n) := by rfl

/-- Map `k : ZMod n` back to `0`-based `Fin n` (representing `1`-based `ℓ ∈ {1, ..., n}`), sending
`0 : ZMod n` to `n - 1` (`ℓ = n`) and `k ≠ 0` to `k.val - 1` (`ℓ = k.val`). -/
def zmodToFin {n : ℕ} [NeZero n] (k : ZMod n) : Fin n :=
  ⟨(k - 1).val, ZMod.val_lt (k - 1)⟩

/-- Unfolded definition of `zmodToFin`. -/
theorem zmodToFin_def {n : ℕ} [NeZero n] (k : ZMod n) :
    zmodToFin k = ⟨(k - 1).val, ZMod.val_lt (k - 1)⟩ := by rfl

@[simp]
theorem finToZMod_zmodToFin {n : ℕ} [NeZero n] (k : ZMod n) :
    finToZMod (zmodToFin k) = k := by
  rw [finToZMod_def, zmodToFin_def, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val,
    sub_add_cancel]

@[simp]
theorem zmodToFin_finToZMod {n : ℕ} [NeZero n] (i : Fin n) :
    zmodToFin (finToZMod i) = i := by
  ext
  rw [zmodToFin_def, finToZMod_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact ZMod.val_natCast_of_lt i.2

/-- Equivalence between `Fin n` (representing `1`-indexed `{1, ..., n}`) and `ZMod n`. -/
def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun := finToZMod
  invFun := zmodToFin
  left_inv := zmodToFin_finToZMod
  right_inv := finToZMod_zmodToFin

@[simp]
theorem finZModEquiv_apply {n : ℕ} [NeZero n] (i : Fin n) :
    finZModEquiv n i = finToZMod i := by rfl

@[simp]
theorem finZModEquiv_symm_apply {n : ℕ} [NeZero n] (k : ZMod n) :
    (finZModEquiv n).symm k = zmodToFin k := by rfl

/-- The `1`-indexed modular grid-shift formula `((ℓ + q - 1) mod n) + 1`. -/
def paperModIndex (n : ℕ) (ℓ : ℕ) (q : ℤ) : ℕ :=
  (((ℓ : ℤ) + q - 1) % (n : ℤ)).toNat + 1

/-- Unfolded definition of `paperModIndex`. -/
theorem paperModIndex_def (n : ℕ) (ℓ : ℕ) (q : ℤ) :
    paperModIndex n ℓ q = (((ℓ : ℤ) + q - 1) % (n : ℤ)).toNat + 1 := by rfl

/-- Equivalence between `ZMod n` addition `finToZMod i + (q : ZMod n)` and the `1`-indexed modular
grid shift `((ℓ + q - 1) mod n) + 1` for `ℓ = i.1 + 1`. -/
theorem zmodToFin_add_intCast_eq_paperModIndex {n : ℕ} [NeZero n] (i : Fin n) (q : ℤ) :
    (zmodToFin (finToZMod i + (q : ZMod n))).1 + 1 = paperModIndex n (i.1 + 1) q := by
  have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [zmodToFin_def, finToZMod_def, paperModIndex_def]
  dsimp only
  congr 1
  set m : ℤ := ((i.1 + 1 : ℕ) : ℤ) + q - 1
  have hz : (((i.1 + 1 : ℕ) : ZMod n) + (q : ZMod n) - 1) = (m : ZMod n) := by
    simp only [m]
    push_cast
    ring
  have hm_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hn.ne'
  have hm_lt : (m % (n : ℤ)).toNat < n := by
    have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn
    omega
  have hcast : (m : ZMod n) = (((m % (n : ℤ)).toNat : ℕ) : ZMod n) := by
    have h1 : (((m % (n : ℤ)).toNat : ℕ) : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hm_nonneg
    calc (m : ZMod n) = ((m % (n : ℤ) : ℤ) : ZMod n) := (ZMod.intCast_mod m n).symm
      _ = ((((m % (n : ℤ)).toNat : ℕ) : ℤ) : ZMod n) := by rw [h1]
      _ = (((m % (n : ℤ)).toNat : ℕ) : ZMod n) := Int.cast_natCast _
  rw [hz, hcast, ZMod.val_natCast_of_lt hm_lt]

end IndexEquiv

section HatBasis

/-- Base `1`-periodic hat tent function centered at `0 ∈ ℝ` for grid size `n` (`h = 1 / n`). -/
noncomputable def hatBase (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - (n : ℝ) * min (Int.fract x) (1 - Int.fract x))

/-- Unfolded definition of `hatBase`. -/
theorem hatBase_def (n : ℕ) (x : ℝ) :
    hatBase n x = max 0 (1 - (n : ℝ) * min (Int.fract x) (1 - Int.fract x)) := by rfl

/-- Base `1`-periodic hat derivative centered at `0 ∈ ℝ` for grid size `n` (`h = 1 / n`),
agreeing with `ψ'_n` on `(0, 1)`. -/
noncomputable def hatDerivBase (n : ℕ) (x : ℝ) : ℝ :=
  let h : ℝ := (n : ℝ)⁻¹
  let y : ℝ := Int.fract x
  if 0 < y ∧ y < h then -(n : ℝ)
  else if 1 - h < y ∧ y < 1 then (n : ℝ)
  else 0

/-- Unfolded definition of `hatDerivBase`. -/
theorem hatDerivBase_def (n : ℕ) (x : ℝ) :
    hatDerivBase n x =
      if 0 < Int.fract x ∧ Int.fract x < (n : ℝ)⁻¹ then -(n : ℝ)
      else if 1 - (n : ℝ)⁻¹ < Int.fract x ∧ Int.fract x < 1 then (n : ℝ)
      else 0 := by rfl

/-- `1`-periodic `P₁` hat basis function `ψ_k` on `ℝ` indexed by `k : ZMod n`, where `k = 0`
corresponds to `ψ_n` and `1 ≤ k.val < n` corresponds to `ψ_{k.val}`. -/
noncomputable def hatFun (n : ℕ) (k : ZMod n) (x : ℝ) : ℝ :=
  hatBase n (x - (k.val : ℝ) / (n : ℝ))

/-- Unfolded definition of `hatFun`. -/
theorem hatFun_def (n : ℕ) (k : ZMod n) (x : ℝ) :
    hatFun n k x = hatBase n (x - (k.val : ℝ) / (n : ℝ)) := by rfl

/-- `1`-periodic `P₁` hat derivative `ψ'_k` on `ℝ` indexed by `k : ZMod n`. -/
noncomputable def hatDerivFun (n : ℕ) (k : ZMod n) (x : ℝ) : ℝ :=
  hatDerivBase n (x - (k.val : ℝ) / (n : ℝ))

/-- Unfolded definition of `hatDerivFun`. -/
theorem hatDerivFun_def (n : ℕ) (k : ZMod n) (x : ℝ) :
    hatDerivFun n k x = hatDerivBase n (x - (k.val : ℝ) / (n : ℝ)) := by rfl

/-- `hatBase n` is `1`-periodic on `ℝ`. -/
theorem hatBase_periodic (n : ℕ) : Function.Periodic (hatBase n) 1 := by
  intro x
  simp [hatBase_def, Int.fract_add_one]

/-- `hatDerivBase n` is `1`-periodic on `ℝ`. -/
theorem hatDerivBase_periodic (n : ℕ) : Function.Periodic (hatDerivBase n) 1 := by
  intro x
  simp [hatDerivBase_def, Int.fract_add_one]

/-- `hatFun n k` is `1`-periodic on `ℝ`. -/
theorem hatFun_periodic (n : ℕ) (k : ZMod n) : Function.Periodic (hatFun n k) 1 := by
  intro x
  rw [hatFun_def, hatFun_def]
  have hsub : x + 1 - (k.val : ℝ) / (n : ℝ) = (x - (k.val : ℝ) / (n : ℝ)) + 1 := by ring
  rw [hsub, hatBase_periodic]

/-- `hatDerivFun n k` is `1`-periodic on `ℝ`. -/
theorem hatDerivFun_periodic (n : ℕ) (k : ZMod n) : Function.Periodic (hatDerivFun n k) 1 := by
  intro x
  rw [hatDerivFun_def, hatDerivFun_def]
  have hsub : x + 1 - (k.val : ℝ) / (n : ℝ) = (x - (k.val : ℝ) / (n : ℝ)) + 1 := by ring
  rw [hsub, hatDerivBase_periodic]

@[simp]
theorem hatBase_zero (n : ℕ) : hatBase n 0 = 1 := by
  simp [hatBase_def]

@[simp]
theorem hatFun_zero_index (n : ℕ) (x : ℝ) : hatFun n 0 x = hatBase n x := by
  simp [hatFun_def]

/-- Centering `hatFun n k` at node `(k.val : ℝ) / n` reduces to `hatBase n`. -/
theorem hatFun_add_node {n : ℕ} (k : ZMod n) (u : ℝ) :
    hatFun n k (u + (k.val : ℝ) / (n : ℝ)) = hatBase n u := by
  rw [hatFun_def, add_sub_cancel_right]

/-- Grid-shift identity on `ℝ`: shifting `hatFun n ℓ` by `q * (1 / n)` gives
`hatFun n (ℓ + q)`. -/
theorem hatFun_sub_grid {n : ℕ} [NeZero n] (ℓ : ZMod n) (q : ℤ) (x : ℝ) :
    hatFun n ℓ (x - (q : ℝ) * (n : ℝ)⁻¹) = hatFun n (ℓ + (q : ZMod n)) x := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [hatFun_def, hatFun_def]
  have hcong : (((ℓ + (q : ZMod n)).val : ℤ) : ZMod n) = (((ℓ.val : ℤ) + q : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcong
  have hm_real : ((ℓ.val : ℝ) + (q : ℝ) - ((ℓ + (q : ZMod n)).val : ℝ)) = (n : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have harg : x - (q : ℝ) * (n : ℝ)⁻¹ - (ℓ.val : ℝ) / (n : ℝ) =
      (x - ((ℓ + (q : ZMod n)).val : ℝ) / (n : ℝ)) - (m : ℝ) := by
    field_simp [hn_ne]
    linarith [hm_real]
  rw [harg]
  simp [hatBase_def, Int.fract_sub_intCast]

/-- Grid-shift identity on `ℝ` for `hatDerivFun`. -/
theorem hatDerivFun_sub_grid {n : ℕ} [NeZero n] (ℓ : ZMod n) (q : ℤ) (x : ℝ) :
    hatDerivFun n ℓ (x - (q : ℝ) * (n : ℝ)⁻¹) = hatDerivFun n (ℓ + (q : ZMod n)) x := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [hatDerivFun_def, hatDerivFun_def]
  have hcong : (((ℓ + (q : ZMod n)).val : ℤ) : ZMod n) = (((ℓ.val : ℤ) + q : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcong
  have hm_real : ((ℓ.val : ℝ) + (q : ℝ) - ((ℓ + (q : ZMod n)).val : ℝ)) = (n : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have harg : x - (q : ℝ) * (n : ℝ)⁻¹ - (ℓ.val : ℝ) / (n : ℝ) =
      (x - ((ℓ + (q : ZMod n)).val : ℝ) / (n : ℝ)) - (m : ℝ) := by
    field_simp [hn_ne]
    linarith [hm_real]
  rw [harg]
  simp [hatDerivBase_def, Int.fract_sub_intCast]

/-- Translating `hatFun n ℓ` by node `(k.val : ℝ) / n` shifts the index to `ℓ - k`. -/
theorem hatFun_add_node_sub {n : ℕ} [NeZero n] (k ℓ : ZMod n) (u p : ℝ) :
    hatFun n ℓ (u + (k.val : ℝ) / (n : ℝ) - p) = hatFun n (ℓ - k) (u - p) := by
  have harg : u + (k.val : ℝ) / (n : ℝ) - p =
      (u - p) - ((-(k.val : ℤ) : ℤ) : ℝ) * (n : ℝ)⁻¹ := by
    push_cast
    ring
  have hmod : ℓ + ((-(k.val : ℤ) : ℤ) : ZMod n) = ℓ - k := by
    push_cast
    rw [ZMod.natCast_zmod_val, sub_eq_add_neg]
  rw [harg, hatFun_sub_grid, hmod]

private lemma step_facts {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) ∧ 0 < (n : ℝ)⁻¹ ∧ (n : ℝ) * (n : ℝ)⁻¹ = 1 ∧ 2 * (n : ℝ)⁻¹ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hnh : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2h : 2 * (n : ℝ)⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h2n hh_pos.le
    rwa [hnh] at this
  exact ⟨hn_pos, hh_pos, hnh, h2h⟩

/-- Rising linear branch `hatBase n x = 1 + n * x` on `[-(1 / n), 0]` for `2 ≤ n`. -/
theorem hatBase_eq_of_mem_Icc_neg {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (-(n : ℝ)⁻¹) 0) :
    hatBase n x = 1 + (n : ℝ) * x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_neg
  · simp
  obtain ⟨hn_pos, hh_pos, hnh, h2h⟩ := step_facts hn
  have hfr : Int.fract x = x + 1 := by
    rw [← Int.fract_add_one x]
    exact Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith⟩
  have hmin : min (x + 1) (1 - (x + 1)) = -x := by
    rw [show 1 - (x + 1) = -x by ring]
    exact min_eq_right (by linarith [hx.1])
  have hpos : 0 ≤ 1 - (n : ℝ) * (-x) := by
    have := mul_le_mul_of_nonneg_left (neg_le.mp hx.1) hn_pos.le
    linarith [hnh]
  rw [hatBase_def, hfr, hmin, max_eq_right hpos]
  ring

/-- Falling linear branch `hatBase n x = 1 - n * x` on `[0, 1 / n]` for `2 ≤ n`. -/
theorem hatBase_eq_of_mem_Icc_pos {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Icc 0 (n : ℝ)⁻¹) :
    hatBase n x = 1 - (n : ℝ) * x := by
  obtain ⟨hn_pos, hh_pos, hnh, h2h⟩ := step_facts hn
  have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1, by linarith [hx.2]⟩
  have hpos : 0 ≤ 1 - (n : ℝ) * x := by
    have := mul_le_mul_of_nonneg_left hx.2 hn_pos.le
    linarith [hnh]
  rw [hatBase_def, hfr, min_eq_left (by linarith [hx.2]), max_eq_right hpos]

/-- Zero branch `hatBase n x = 0` on `[-(1 - 1 / n), -(1 / n)]` for `2 ≤ n`. -/
theorem hatBase_eq_zero_of_mem_Icc_left {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (-(1 - (n : ℝ)⁻¹)) (-(n : ℝ)⁻¹)) :
    hatBase n x = 0 := by
  obtain ⟨hn_pos, hh_pos, hnh, _⟩ := step_facts hn
  have hfr : Int.fract x = x + 1 := by
    rw [← Int.fract_add_one x]
    exact Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmin : (n : ℝ)⁻¹ ≤ min (x + 1) (1 - (x + 1)) :=
    le_min (by linarith [hx.1]) (by linarith [hx.2])
  have hneg : 1 - (n : ℝ) * min (x + 1) (1 - (x + 1)) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hmin hn_pos.le
    linarith [hnh]
  rw [hatBase_def, hfr]
  exact max_eq_left hneg

/-- Zero branch `hatBase n x = 0` on `[1 / n, 1 - 1 / n]` for `2 ≤ n`. -/
theorem hatBase_eq_zero_of_mem_Icc_right {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (n : ℝ)⁻¹ (1 - (n : ℝ)⁻¹)) :
    hatBase n x = 0 := by
  obtain ⟨hn_pos, hh_pos, hnh, _⟩ := step_facts hn
  have hfr : Int.fract x = x :=
    Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmin : (n : ℝ)⁻¹ ≤ min x (1 - x) := le_min hx.1 (by linarith [hx.2])
  have hneg : 1 - (n : ℝ) * min x (1 - x) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hmin hn_pos.le
    linarith [hnh]
  rw [hatBase_def, hfr]
  exact max_eq_left hneg

/-- On `(0, 1]` with `2 ≤ n`, `hatFun n 0` (representing `ψ_n`) agrees with the boundary-wrapped
piecewise linear hat formula (`h = 1 / n`). -/
theorem hatFun_zero_eq_paper_last {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    let h : ℝ := (n : ℝ)⁻¹
    hatFun n 0 x =
      if ((n : ℝ) - 1) * h < x ∧ x ≤ (n : ℝ) * h then (x - ((n : ℝ) - 1) * h) / h
      else if 0 < x ∧ x < h then (h - x) / h
      else 0 := by
  obtain ⟨hn_pos, _, hnh, _⟩ := step_facts hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1h : ((n : ℝ) - 1) * (n : ℝ)⁻¹ = 1 - (n : ℝ)⁻¹ := by rw [sub_mul, hnh, one_mul]
  dsimp only
  rw [hatFun_zero_index, hnh, hn1h]
  split_ifs with h1 h2
  · have hper : hatBase n x = hatBase n (x - 1) := by
      conv_lhs => rw [show x = x - 1 + 1 by ring, hatBase_periodic]
    rw [hper, hatBase_eq_of_mem_Icc_neg hn ⟨by linarith [h1.1], by linarith [h1.2]⟩]
    field_simp [hn_ne]
    ring
  · rw [hatBase_eq_of_mem_Icc_pos hn ⟨h2.1.le, h2.2.le⟩]
    field_simp [hn_ne]
  · have hx_le : x ≤ 1 - (n : ℝ)⁻¹ := by
      by_contra hlt; exact h1 ⟨lt_of_not_ge hlt, hx.2⟩
    have hx_ge : (n : ℝ)⁻¹ ≤ x := by
      by_contra hlt; exact h2 ⟨hx.1, lt_of_not_ge hlt⟩
    exact hatBase_eq_zero_of_mem_Icc_right hn ⟨hx_ge, hx_le⟩

/-- On `(0, 1)` for interior index `1 ≤ ℓ < n`, `hatFun n (ℓ : ZMod n)` agrees with the two-branch
piecewise linear hat formula (`h = 1 / n`). -/
theorem hatFun_eq_paper_interior {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < n) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    let h : ℝ := (n : ℝ)⁻¹
    hatFun n (ℓ : ZMod n) x =
      if ((ℓ : ℝ) - 1) * h < x ∧ x ≤ (ℓ : ℝ) * h then (x - ((ℓ : ℝ) - 1) * h) / h
      else if (ℓ : ℝ) * h < x ∧ x < ((ℓ : ℝ) + 1) * h then (((ℓ : ℝ) + 1) * h - x) / h
      else 0 := by
  have hn : 2 ≤ n := by omega
  obtain ⟨hn_pos, hh_pos, hnh, _⟩ := step_facts hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hℓ_pos : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hℓ_le : (ℓ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hℓn
  have hℓh_ge : (n : ℝ)⁻¹ ≤ (ℓ : ℝ) * (n : ℝ)⁻¹ := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hℓ_pos hh_pos.le
  have hℓ1h_le : ((ℓ : ℝ) + 1) * (n : ℝ)⁻¹ ≤ 1 := by
    calc ((ℓ : ℝ) + 1) * (n : ℝ)⁻¹ ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hℓ_le hh_pos.le
      _ = 1 := hnh
  dsimp only
  rw [hatFun_def, ZMod.val_natCast_of_lt hℓn, div_eq_mul_inv]
  set d : ℝ := x - (ℓ : ℝ) * (n : ℝ)⁻¹
  split_ifs with h1 h2
  · rw [hatBase_eq_of_mem_Icc_neg hn
      ⟨by simp only [d]; linarith [h1.1], by simp only [d]; linarith [h1.2]⟩]
    simp only [d]; field_simp [hn_ne]; ring
  · rw [hatBase_eq_of_mem_Icc_pos hn
      ⟨by simp only [d]; linarith [h2.1], by simp only [d]; linarith [h2.2]⟩]
    simp only [d]; field_simp [hn_ne]; ring
  · rcases lt_or_ge d 0 with hd_neg | hd_nonneg
    · have hd_le : d ≤ -(n : ℝ)⁻¹ := by
        by_contra hgt
        exact h1 ⟨by simp only [d] at hgt; linarith, by simp only [d] at hd_neg; linarith⟩
      exact hatBase_eq_zero_of_mem_Icc_left hn
        ⟨by simp only [d]; linarith [hx.1, hℓ1h_le], hd_le⟩
    · have hd_ge : (n : ℝ)⁻¹ ≤ d := by
        by_contra hlt
        have hd_pos : 0 < d := by
          rcases eq_or_lt_of_le hd_nonneg with hd0 | hpos
          · exfalso
            have hxeq : x = (ℓ : ℝ) * (n : ℝ)⁻¹ := by simp only [d] at hd0; linarith
            exact h1 ⟨by linarith [hh_pos], hxeq.le⟩
          · exact hpos
        exact h2 ⟨by simp only [d] at hd_pos; linarith, by simp only [d] at hlt; linarith⟩
      exact hatBase_eq_zero_of_mem_Icc_right hn
        ⟨hd_ge, by simp only [d]; linarith [hx.2, hℓh_ge]⟩

/-- On `(0, 1)` with `2 ≤ n`, `hatDerivFun n 0` agrees with the boundary-wrapped piecewise constant
slope formula (`h = 1 / n`). -/
theorem hatDerivFun_zero_eq_paper_last {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let h : ℝ := (n : ℝ)⁻¹
    hatDerivFun n 0 x =
      if ((n : ℝ) - 1) * h < x ∧ x < (n : ℝ) * h then 1 / h
      else if 0 < x ∧ x < h then -(1 / h)
      else 0 := by
  obtain ⟨_, _, hnh, h2h⟩ := step_facts hn
  have hn1h : ((n : ℝ) - 1) * (n : ℝ)⁻¹ = 1 - (n : ℝ)⁻¹ := by rw [sub_mul, hnh, one_mul]
  dsimp only
  rw [hatDerivFun_def, ZMod.val_zero, Nat.cast_zero, zero_div, sub_zero, hatDerivBase_def,
    Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩, hnh, hn1h, one_div, inv_inv]
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; linarith [h1.2, h2.1, h2h])

/-- On `(0, 1)` for interior index `1 ≤ k < n`, `hatDerivFun n (k : ZMod n)` agrees with the
two-branch piecewise constant slope formula (`h = 1 / n`). -/
theorem hatDerivFun_eq_paper_interior {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    let h : ℝ := (n : ℝ)⁻¹
    hatDerivFun n (k : ZMod n) x =
      if ((k : ℝ) - 1) * h < x ∧ x < (k : ℝ) * h then 1 / h
      else if (k : ℝ) * h < x ∧ x < ((k : ℝ) + 1) * h then -(1 / h)
      else 0 := by
  have hn : 2 ≤ n := by omega
  obtain ⟨_, hh_pos, hnh, h2h⟩ := step_facts hn
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
  have hkh_ge : (n : ℝ)⁻¹ ≤ (k : ℝ) * (n : ℝ)⁻¹ := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hk_pos hh_pos.le
  have hk1h_le : ((k : ℝ) + 1) * (n : ℝ)⁻¹ ≤ 1 := by
    calc ((k : ℝ) + 1) * (n : ℝ)⁻¹ ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hk_le hh_pos.le
      _ = 1 := hnh
  dsimp only
  rw [hatDerivFun_def, ZMod.val_natCast_of_lt hkn, div_eq_mul_inv, hatDerivBase_def, one_div,
    inv_inv, sub_mul, add_mul, one_mul]
  set d : ℝ := x - (k : ℝ) * (n : ℝ)⁻¹
  rcases lt_trichotomy d 0 with hd_neg | hd0 | hd_pos
  · have hd1_mem : 0 ≤ d + 1 ∧ d + 1 < 1 :=
      ⟨by simp only [d]; linarith [hx.1, hk1h_le], by linarith⟩
    have hfr : Int.fract d = d + 1 := by
      rw [← Int.fract_add_one d, Int.fract_eq_self.mpr hd1_mem]
    rw [hfr]
    have hnot_pos : ¬ (0 < d + 1 ∧ d + 1 < (n : ℝ)⁻¹) := by
      rintro ⟨_, hlt⟩; simp only [d] at hlt; linarith [hx.1, hk1h_le]
    have hiff : (1 - (n : ℝ)⁻¹ < d + 1 ∧ d + 1 < 1) ↔
        ((k : ℝ) * (n : ℝ)⁻¹ - (n : ℝ)⁻¹ < x ∧ x < (k : ℝ) * (n : ℝ)⁻¹) := by
      simp only [d]; constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    have hnot_right : ¬ ((k : ℝ) * (n : ℝ)⁻¹ < x ∧ x < (k : ℝ) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
      rintro ⟨hlt, _⟩; simp only [d] at hd_neg; linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_pos]
    by_cases hc : (k : ℝ) * (n : ℝ)⁻¹ - (n : ℝ)⁻¹ < x ∧ x < (k : ℝ) * (n : ℝ)⁻¹
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hc) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_right]
  · have hx_eq : x = (k : ℝ) * (n : ℝ)⁻¹ := by simp only [d] at hd0; linarith
    rw [hd0, Int.fract_zero, hx_eq,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl 0),
      ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith [h.1, h2h, hh_pos],
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl _),
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl _)]
  · have hd_lt1 : d < 1 := by simp only [d]; linarith [hx.2, hkh_ge]
    rw [Int.fract_eq_self.mpr ⟨hd_pos.le, hd_lt1⟩]
    have hiff : (0 < d ∧ d < (n : ℝ)⁻¹) ↔
        ((k : ℝ) * (n : ℝ)⁻¹ < x ∧ x < (k : ℝ) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
      simp only [d]; constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    have hnot_left : ¬ ((k : ℝ) * (n : ℝ)⁻¹ - (n : ℝ)⁻¹ < x ∧ x < (k : ℝ) * (n : ℝ)⁻¹) := by
      rintro ⟨_, hlt⟩; simp only [d] at hd_pos; linarith
    have hnot_wrap : ¬ (1 - (n : ℝ)⁻¹ < d ∧ d < 1) := by
      rintro ⟨hgt, _⟩; simp only [d] at hgt; linarith [hx.2, hkh_ge]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_left]
    by_cases hc : (k : ℝ) * (n : ℝ)⁻¹ < x ∧ x < (k : ℝ) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hc) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_wrap,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc]

end HatBasis

section HatSobolev

private lemma measurable_hatBase (n : ℕ) : Measurable (hatBase n) := by
  have hmin : Measurable (fun x : ℝ ↦ min (Int.fract x) (1 - Int.fract x)) :=
    measurable_fract.min (measurable_const.sub measurable_fract)
  exact measurable_const.max (measurable_const.sub (measurable_const.mul hmin))

private lemma measurable_hatDerivBase (n : ℕ) : Measurable (hatDerivBase n) := by
  have hs1 : MeasurableSet {x : ℝ | 0 < Int.fract x ∧ Int.fract x < (n : ℝ)⁻¹} :=
    (measurableSet_lt measurable_const measurable_fract).inter
      (measurableSet_lt measurable_fract measurable_const)
  have hs2 : MeasurableSet {x : ℝ | 1 - (n : ℝ)⁻¹ < Int.fract x ∧ Int.fract x < 1} :=
    (measurableSet_lt measurable_const measurable_fract).inter
      (measurableSet_lt measurable_fract measurable_const)
  have heq : hatDerivBase n = fun x : ℝ ↦
      if x ∈ {x : ℝ | 0 < Int.fract x ∧ Int.fract x < (n : ℝ)⁻¹} then -(n : ℝ)
      else if x ∈ {x : ℝ | 1 - (n : ℝ)⁻¹ < Int.fract x ∧ Int.fract x < 1} then (n : ℝ)
      else 0 := funext fun _ ↦ rfl
  rw [heq]
  exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const measurable_const)

private lemma norm_hatBase_le_one (n : ℕ) (x : ℝ) : ‖hatBase n x‖ ≤ 1 := by
  have hnn : 0 ≤ hatBase n x := le_max_left 0 _
  have hmin_nn : 0 ≤ min (Int.fract x) (1 - Int.fract x) :=
    le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact max_le zero_le_one (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma norm_hatDerivBase_le (n : ℕ) (x : ℝ) : ‖hatDerivBase n x‖ ≤ (n : ℝ) := by
  rw [hatDerivBase_def]; split_ifs <;> simp

private lemma intervalIntegrable_hatDerivBase (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (hatDerivBase n) volume a b := by
  rw [IntervalIntegrable]
  refine ⟨Integrable.of_bound (measurable_hatDerivBase n).aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall (norm_hatDerivBase_le n)),
    Integrable.of_bound (measurable_hatDerivBase n).aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall (norm_hatDerivBase_le n))⟩

private lemma integral_hatDerivBase_of_subset {n : ℕ} {a b c : ℝ} (hab : a ≤ b)
    (hpt : ∀ t ∈ Ioo a b, hatDerivBase n t = c) :
    ∫ t in a..b, hatDerivBase n t = c * (b - a) := by
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → hatDerivBase n t = c := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ b := by rw [ae_iff]; simp
    filter_upwards [hne] with t htb ht
    rw [uIoc_of_le hab] at ht
    exact hpt t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

private lemma hatBase_sub_one_eq_integral_on_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    hatBase n x - 1 = ∫ t in (0 : ℝ)..x, hatDerivBase n t := by
  obtain ⟨_, hh_pos, hnh, h2h⟩ := step_facts hn
  have hseg1 : ∀ y : ℝ, 0 ≤ y → y ≤ (n : ℝ)⁻¹ →
      ∫ t in (0 : ℝ)..y, hatDerivBase n t = -(n : ℝ) * y := by
    intro y hy0 hyh
    rw [integral_hatDerivBase_of_subset hy0, sub_zero]
    intro t ht
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, by linarith [ht.2]⟩
    rw [hatDerivBase_def, hfr,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, lt_of_lt_of_le ht.2 hyh⟩ h]
  have hseg2 : ∀ y : ℝ, (n : ℝ)⁻¹ ≤ y → y ≤ 1 - (n : ℝ)⁻¹ →
      ∫ t in (n : ℝ)⁻¹..y, hatDerivBase n t = 0 := by
    intro y hy1 hy2
    rw [integral_hatDerivBase_of_subset (c := 0) hy1, zero_mul]
    intro t ht
    have hfr : Int.fract t = t :=
      Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hatDerivBase_def, hfr,
      ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith [h.2, ht.1],
      ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith [h.1, ht.2]]
  have hseg3 : ∀ y : ℝ, 1 - (n : ℝ)⁻¹ ≤ y → y ≤ 1 →
      ∫ t in (1 - (n : ℝ)⁻¹)..y, hatDerivBase n t = (n : ℝ) * (y - (1 - (n : ℝ)⁻¹)) := by
    intro y hy1 hy2
    refine integral_hatDerivBase_of_subset hy1 fun t ht ↦ ?_
    have hfr : Int.fract t = t :=
      Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hatDerivBase_def, hfr,
      ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith [h.2, ht.1],
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, lt_of_lt_of_le ht.2 hy2⟩ h]
  rcases le_total x (n : ℝ)⁻¹ with hxh | hhx
  · rw [hatBase_eq_of_mem_Icc_pos hn ⟨hx.1, hxh⟩, hseg1 x hx.1 hxh]; ring
  · rcases le_total x (1 - (n : ℝ)⁻¹) with hx1h | h1hx
    · rw [hatBase_eq_zero_of_mem_Icc_right hn ⟨hhx, hx1h⟩,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_hatDerivBase n 0 (n : ℝ)⁻¹)
          (intervalIntegrable_hatDerivBase n (n : ℝ)⁻¹ x),
        hseg1 (n : ℝ)⁻¹ hh_pos.le le_rfl, hseg2 x hhx hx1h]
      linarith [hnh]
    · have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_hatDerivBase n 0 (n : ℝ)⁻¹)
        (intervalIntegrable_hatDerivBase n (n : ℝ)⁻¹ (1 - (n : ℝ)⁻¹))).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_hatDerivBase n 0 (1 - (n : ℝ)⁻¹))
        (intervalIntegrable_hatDerivBase n (1 - (n : ℝ)⁻¹) x)).symm
      have hper : hatBase n x = hatBase n (x - 1) := by
        conv_lhs => rw [show x = x - 1 + 1 by ring, hatBase_periodic]
      rw [hper, hatBase_eq_of_mem_Icc_neg hn ⟨by linarith, by linarith [hx.2]⟩,
        hsplit2, hsplit1, hseg1 (n : ℝ)⁻¹ hh_pos.le le_rfl,
        hseg2 (1 - (n : ℝ)⁻¹) (by linarith) le_rfl, hseg3 x h1hx hx.2]
      linarith [hnh]

/-- Fundamental theorem of calculus representation for `hatFun n k` on all of `ℝ`. -/
theorem hatFun_eq_add_intervalIntegral {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) (x : ℝ) :
    hatFun n k x = hatFun n k 0 + ∫ t in (0 : ℝ)..x, hatDerivFun n k t := by
  have hper_int : ∫ t in (0 : ℝ)..1, hatDerivBase n t = 0 := by
    rw [← hatBase_sub_one_eq_integral_on_Icc hn ⟨zero_le_one, le_rfl⟩]
    have h1 : hatBase n 1 = hatBase n 0 := by simpa using hatBase_periodic n 0
    rw [h1, hatBase_zero, sub_self]
  have hbase : ∀ y : ℝ, hatBase n y - 1 = ∫ t in (0 : ℝ)..y, hatDerivBase n t := by
    intro y
    let ε := Int.fract y
    have hε : ε ∈ Icc 0 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    have hy_eq : ε + ⌊y⌋ • (1 : ℝ) = y := by simp [ε, Int.fract_add_floor]
    have hsplit : ∫ t in (0 : ℝ)..y, hatDerivBase n t =
        (∫ t in (0 : ℝ)..ε, hatDerivBase n t) +
          ∫ t in ε..(ε + ⌊y⌋ • (1 : ℝ)), hatDerivBase n t := by
      conv_lhs => rw [← hy_eq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_hatDerivBase n 0 ε)
        (intervalIntegrable_hatDerivBase n ε (ε + ⌊y⌋ • (1 : ℝ)))).symm
    have htail : ∫ t in ε..(ε + ⌊y⌋ • (1 : ℝ)), hatDerivBase n t = 0 := by
      rw [(hatDerivBase_periodic n).intervalIntegral_add_zsmul_eq ⌊y⌋ ε
          (intervalIntegrable_hatDerivBase n),
        (hatDerivBase_periodic n).intervalIntegral_add_eq ε 0, zero_add, hper_int, smul_zero]
    have hfr_val : hatBase n ε = hatBase n y := by simp [ε, hatBase_def, Int.fract_fract]
    rw [hsplit, htail, add_zero, ← hatBase_sub_one_eq_integral_on_Icc hn hε, hfr_val]
  let c : ℝ := (k.val : ℝ) / (n : ℝ)
  have hcomp : ∫ t in (0 : ℝ)..x, hatDerivFun n k t =
      ∫ u in (0 - c)..(x - c), hatDerivBase n u := by
    simp [hatDerivFun_def, c]
  rw [hcomp, ← intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_hatDerivBase n 0 (x - c))
      (intervalIntegrable_hatDerivBase n 0 (0 - c)),
    ← hbase (x - c), ← hbase (0 - c)]
  simp only [hatFun_def, c]
  ring

/-- `hatFun n k` is continuous on `ℝ` for `2 ≤ n`. -/
theorem continuous_hatFun {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) :
    Continuous (hatFun n k) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (hatDerivFun n k) volume a b := fun a b ↦ by
    rw [funext (hatDerivFun_def n k)]
    simpa [sub_add_cancel] using
      (intervalIntegrable_hatDerivBase n (a - (k.val : ℝ) / (n : ℝ))
        (b - (k.val : ℝ) / (n : ℝ))).comp_sub_right ((k.val : ℝ) / (n : ℝ))
  rw [funext (hatFun_eq_add_intervalIntegral hn k)]
  exact continuous_const.add (intervalIntegral.continuous_primitive hint 0)

private lemma memLp_hatFun (n : ℕ) (k : ZMod n) :
    MemLp (hatFun n k) 2 (volume.restrict (Ioo 0 1)) :=
  MemLp.of_bound
    ((measurable_hatBase n).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    1 (Eventually.of_forall fun _ ↦ norm_hatBase_le_one n _)

private lemma memLp_hatDerivFun (n : ℕ) (k : ZMod n) :
    MemLp (hatDerivFun n k) 2 (volume.restrict (Ioo 0 1)) :=
  MemLp.of_bound
    ((measurable_hatDerivBase n).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall fun _ ↦ norm_hatDerivBase_le n _)

private noncomputable def hatW1p {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) : PathScalarSpace 1 :=
  let uLp := (memLp_hatFun n k).toLp (hatFun n k)
  let gLp := (memLp_hatDerivFun n k).toLp (hatDerivFun n k)
  TauCeti.W1p.mk uLp gLp <| by
    have hg_int : IntegrableOn (hatDerivFun n k) (Ioo 0 1) volume :=
      (memLp_hatDerivFun n k).integrable (by norm_num)
    have hweak_prim := TauCeti.hasWeakLineDerivOn_intervalIntegral_left (a := (0 : ℝ)) (b := 1)
      (u' := hatDerivFun n k) hg_int
    have hconst := TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (v := (1 : ℝ)) (hatFun n k 0)
    have hsum := (hconst.add hweak_prim).congr_ae
      (EventuallyEq.of_eq (funext fun x ↦ (hatFun_eq_add_intervalIntegral hn k x).symm))
    have hw_line := hsum.congr_ae_deriv (EventuallyEq.of_eq (zero_add (hatDerivFun n k)))
    have hw_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (hatFun n k)
        (fun x ↦ innerSL ℝ (hatDerivFun n k x)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]
      intro v
      have hline : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (hatFun n k)
          (v • hatDerivFun n k) v := by
        simpa only [smul_eq_mul, mul_one] using hw_line.smul_direction v
      refine hline.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp [innerSL_apply_apply, smul_eq_mul]
    refine (hw_fderiv.congr_ae (MemLp.coeFn_toLp (memLp_hatFun n k)).symm).congr_ae_deriv ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_hatDerivFun n k)] with x hx
    rw [hx]

private lemma intervalRepresentativeL_hatW1p {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (hatW1p hn k) =
      ⟨fun t : Icc 0 1 ↦ hatFun n k t.1,
        (continuous_hatFun hn k).comp continuous_subtype_val⟩ := by
  apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one (hatW1p hn k) _).mpr
  have hval : TauCeti.W1p.value (hatW1p hn k) = (memLp_hatFun n k).toLp (hatFun n k) := by
    simp [hatW1p, TauCeti.W1p.value_mk]
  rw [hval]
  filter_upwards [MemLp.coeFn_toLp (memLp_hatFun n k), ae_restrict_mem measurableSet_Ioo]
    with t ht htIoo
  rw [ht, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htIoo)]
  rfl

/-- Periodic Sobolev hat basis element `ψ_k ∈ H¹_per(0, 1)` for `2 ≤ n` and `k : ZMod n`. -/
noncomputable def hatMode {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) : H1Per 1 zero_lt_one :=
  ⟨hatW1p hn k, by
    rw [mem_h1Per_iff, TauCeti.W1p.intervalTraceL_apply, intervalRepresentativeL_hatW1p hn k]
    simpa using (hatFun_periodic n k 0).symm⟩

/-- Pointwise almost-everywhere evaluation of `h1PerEmbed 1 zero_lt_one (hatMode hn k)` on
`(0, 1)`. -/
theorem value_hatMode_ae {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) :
    (h1PerEmbed 1 zero_lt_one (hatMode hn k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      hatFun n k := by
  simp only [hatMode, hatW1p, h1PerEmbed_apply, TauCeti.W1p.value_mk]
  exact MemLp.coeFn_toLp (memLp_hatFun n k)

/-- Pointwise almost-everywhere evaluation of the weak derivative of `hatMode hn k` on
`(0, 1)`. -/
theorem gradient_hatMode_ae {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) :
    (TauCeti.W1p.gradient (hatMode hn k : PathScalarSpace 1) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 1)] hatDerivFun n k := by
  simp only [hatMode, hatW1p, TauCeti.W1p.gradient_mk]
  exact MemLp.coeFn_toLp (memLp_hatDerivFun n k)

/-- Continuous representative `pathRep` of `hatMode hn k` agrees pointwise with `hatFun n k` on
`[0, 1]`. -/
theorem pathRep_hatMode {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) {x : ℝ} (hx : x ∈ Icc 0 1) :
    pathRep zero_lt_one (hatMode hn k : PathScalarSpace 1) x = hatFun n k x := by
  rw [pathRep_eq_intervalRepresentativeL zero_lt_one _ hx]
  change TauCeti.W1p.intervalRepresentativeL zero_lt_one (hatW1p hn k) ⟨x, hx⟩ = hatFun n k x
  rw [intervalRepresentativeL_hatW1p hn k]
  rfl

private lemma periodicShiftL_unit_ae_of_periodic {f : Lp ℝ 2 (volume.restrict (Ioo 0 1))}
    {F : ℝ → ℝ} (hper : Function.Periodic F 1)
    (hf : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] F) (p : ℝ) :
    (periodicShiftL 1 zero_lt_one p f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ F (x - p) := by
  let S : Set ℝ := Ioo 0 1 ∩ {y : ℝ | (f : ℝ → ℝ) y ≠ F y}
  have hS_null : volume S = 0 := by
    have hrestrict : volume.restrict (Ioo 0 1) {y : ℝ | (f : ℝ → ℝ) y ≠ F y} = 0 := by
      rwa [EventuallyEq, ae_iff] at hf
    rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at hrestrict
  let B : Set ℝ := S ∪ {0}
  have hB_null : volume B = 0 := measure_union_null hS_null (by simp)
  have hcov_null : volume (⋃ m : ℤ, (fun x : ℝ ↦ x - (p + (m : ℝ))) ⁻¹' B) = 0 := by
    refine measure_iUnion_null fun m ↦ ?_
    rw [show (fun x : ℝ ↦ x - (p + (m : ℝ))) = (fun x : ℝ ↦ x + -(p + (m : ℝ))) by ext x; ring,
      measure_preimage_add_right, hB_null]
  have hae_global : ∀ᵐ x : ℝ ∂volume, Int.fract (x - p) ∉ B := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hcov_null
    simp only [mem_ofPred_eq, Classical.not_not] at hx
    refine mem_iUnion.mpr ⟨⌊x - p⌋, ?_⟩
    have hfr : x - (p + (⌊x - p⌋ : ℝ)) = Int.fract (x - p) := by rw [Int.fract]; ring
    simpa [mem_preimage, hfr] using hx
  filter_upwards [periodicShiftL_apply_ae 1 zero_lt_one p f,
    ae_restrict_of_ae hae_global] with x hx_shift hx_notB
  rw [hx_shift, div_one, mul_one]
  have hy_ne0 : Int.fract (x - p) ≠ 0 := fun h0 ↦ hx_notB (Or.inr h0)
  have hy_Ioo : Int.fract (x - p) ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) hy_ne0.symm, Int.fract_lt_one _⟩
  have hy_eq : (f : ℝ → ℝ) (Int.fract (x - p)) = F (Int.fract (x - p)) := by
    by_contra hne; exact hx_notB (Or.inl ⟨hy_Ioo, hne⟩)
  have hF_per : F (Int.fract (x - p)) = F (x - p) := by
    simpa [Int.fract_add_floor] using (hper.zsmul ⌊x - p⌋ (Int.fract (x - p))).symm
  rw [hy_eq, hF_per]

/-- Pointwise almost-everywhere formula on `(0, 1)` for `periodicShiftL` applied to `hatMode`. -/
theorem periodicShiftL_hatMode_ae {n : ℕ} (hn : 2 ≤ n) (ℓ : ZMod n) (p : ℝ) :
    (periodicShiftL 1 zero_lt_one p (h1PerEmbed 1 zero_lt_one (hatMode hn ℓ)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ hatFun n ℓ (x - p) :=
  periodicShiftL_unit_ae_of_periodic (hatFun_periodic n ℓ) (value_hatMode_ae hn ℓ) p

/-- Pointwise almost-everywhere formula on `(0, 1)` for `periodicShiftL` applied to the weak
derivative of `hatMode`. -/
theorem periodicShiftL_gradient_hatMode_ae {n : ℕ} (hn : 2 ≤ n) (ℓ : ZMod n) (p : ℝ) :
    (periodicShiftL 1 zero_lt_one p
      (TauCeti.W1p.gradient (hatMode hn ℓ : PathScalarSpace 1)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ hatDerivFun n ℓ (x - p) :=
  periodicShiftL_unit_ae_of_periodic (hatDerivFun_periodic n ℓ) (gradient_hatMode_ae hn ℓ) p

/-- Exact grid-shift identity on `L²(0, 1)`: shifting `hatMode hn ℓ` by `q * (1 / n)` yields
`hatMode hn (ℓ + q)`. -/
theorem periodicShiftL_hatMode_grid {n : ℕ} (hn : 2 ≤ n) (ℓ : ZMod n) (q : ℤ) :
    periodicShiftL 1 zero_lt_one ((q : ℝ) * (n : ℝ)⁻¹)
        (h1PerEmbed 1 zero_lt_one (hatMode hn ℓ)) =
      h1PerEmbed 1 zero_lt_one (hatMode hn (ℓ + (q : ZMod n))) := by
  have : NeZero n := ⟨by omega⟩
  apply Lp.ext
  filter_upwards [periodicShiftL_hatMode_ae hn ℓ ((q : ℝ) * (n : ℝ)⁻¹),
    value_hatMode_ae hn (ℓ + (q : ZMod n))] with x hx1 hx2
  rw [hx1, hx2, hatFun_sub_grid]

/-- Exact grid-shift identity on `L²(0, 1)` for the weak derivative of `hatMode`. -/
theorem periodicShiftL_gradient_hatMode_grid {n : ℕ} (hn : 2 ≤ n) (ℓ : ZMod n) (q : ℤ) :
    periodicShiftL 1 zero_lt_one ((q : ℝ) * (n : ℝ)⁻¹)
        (TauCeti.W1p.gradient (hatMode hn ℓ : PathScalarSpace 1)) =
      TauCeti.W1p.gradient (hatMode hn (ℓ + (q : ZMod n)) : PathScalarSpace 1) := by
  have : NeZero n := ⟨by omega⟩
  apply Lp.ext
  filter_upwards [periodicShiftL_gradient_hatMode_ae hn ℓ ((q : ℝ) * (n : ℝ)⁻¹),
    gradient_hatMode_ae hn (ℓ + (q : ZMod n))] with x hx1 hx2
  rw [hx1, hx2, hatDerivFun_sub_grid]

end HatSobolev

end Papers.arxiv_2107_03481
