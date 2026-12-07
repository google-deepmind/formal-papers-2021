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

public import Papers.arxiv_2101_11790.FiniteGenerations
public import Papers.arxiv_2101_11790.MagnitudeExp
public import PaperLib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.SetTheory.Ordinal.Family

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.SuccPred.Limit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conway Normal Form and Coincidence with Cantor Normal Form

This module formalizes the second part of Section 9 (*Forme normale*) of Labib Haddad's
*A propos des nombres de Conway : Lettre à un ami* (`arXiv:2101.11790v2`), proving existence
and uniqueness of Conway normal form expansions `∑_{α < β} ω^{y_α} · r_α` on
`SurrealNumber.{u}` and their coincidence with base-`ω` Cantor normal form on ordinals. All
results are proved under standard Lean axioms.

## Main declarations

- `SurrealNumber.gen_add_le`, `SurrealNumber.gen_sub_le`: generation upper bounds via
  Hessenberg natural sum `Ordinal.nadd`.
- `SurrealNumber.NormalForm`, `SurrealNumber.nfPartialSum`, `SurrealNumber.NormalForm.eval`:
  well-ordered strictly decreasing normal form expansions and their transfinite partial sums.
- `SurrealNumber.NormalForm.abs_eval_sub_take_succ_domBy`, `SurrealNumber.NormalForm.gen_eval_le`:
  the fundamental remainder dominance property (H1) and minimal-generation simplicity property
  (H2).
- `SurrealNumber.existsUnique_normalForm`, `SurrealNumber.normalForm`: existence and uniqueness
  of Conway normal form for every surreal number.
- `SurrealNumber.cantorNormalForm`, `SurrealNumber.ordinalToSurreal_eq_eval_cantorNormalForm`,
  `SurrealNumber.normalForm_ordinalToSurreal`: coincidence with base-`ω` Cantor normal form for
  every ordinal.

## Source correspondence

- `Conway.tex` lines 844–850: existence and uniqueness of Conway normal form
  `a = ∑_{α < β} ω^{y_α} · r_α` with strictly decreasing exponents `(y_α)_{α < β}` and
  nonzero real coefficients `(r_α)_{α < β}`.
- `Conway.tex` lines 850–851: coincidence of Conway normal form with Cantor normal form when
  `a` is an ordinal.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace SurrealNumber

/-! ### 1. Generation and Dominance Helpers -/

private theorem small_natCast_univ : Small.{u} ℕ :=
  small_of_injective (ULift.up_injective : Function.Injective (ULift.up : ℕ → ULift.{u} ℕ))

private theorem two_inv_pos : (0 : SurrealNumber.{u}) < two⁻¹ := by
  rw [inv_two]
  exact zero_lt_half

private theorem inv_two_pow_pos (k : ℕ) :
    (0 : SurrealNumber.{u}) < (two⁻¹ : SurrealNumber.{u}) ^ k :=
  pow_pos two_inv_pos k

private theorem inv_two_pow_eq (k : ℕ) :
    (two⁻¹ : SurrealNumber.{u}) ^ k = (((2 ^ k : ℕ) : SurrealNumber.{u}))⁻¹ := by
  rw [two_eq_ofNat, inv_pow, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]

/-- If every left and right option of a name `n` of `a` has generation `< α`, then `gen a ≤ α`. -/
theorem gen_le_of_isNameOf {n : Name.{u}} {a : SurrealNumber.{u}} (hn : n.IsNameOf a)
    (α : Ordinal.{u}) (hL : ∀ x ∈ n.left, gen x < α) (hR : ∀ y ∈ n.right, gen y < α) :
    gen a ≤ α := by
  let A : Set (Total α) := {t | ∃ x ∈ n.left, t.val ≤ x}
  have hA : IsLowerSet A := fun _ _ hle ⟨x, hx, htx⟩ ↦ ⟨x, hx, le_trans hle htx⟩
  let z : SurrealNumber.{u} := (ofCut α (Cut.ofIsLowerSet A hA)).val
  have hgz : gen z = α := gen_ofCut α (Cut.ofIsLowerSet A hA)
  have hz_int : z ∈ setOpenInterval n.left n.right := by
    rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ by_contra fun hzy ↦ ?_⟩
    · exact lt_of_le_of_gen_lt (hgz.symm ▸ hL x hx)
        ((mem_leftSet_ofCut_iff α _ ⟨x, hL x hx⟩).mpr
          (by rw [Cut.left_ofIsLowerSet]; exact ⟨x, hx, le_rfl⟩))
    · have hyA := (mem_leftSet_ofCut_iff α _ ⟨y, hR y hy⟩).mp (le_of_not_gt hzy)
      rw [Cut.left_ofIsLowerSet] at hyA
      obtain ⟨x, hx, hyx⟩ := hyA
      exact not_lt_of_ge hyx (setLtSet_def.mp n.lt x hx y hy)
  rw [← (Name.isNameOf_iff n a).mp hn, ← hgz]
  exact n.gen_val_le hz_int

/-- The generation of a sum is bounded by the Hessenberg natural sum of the generations. -/
theorem gen_add_le (a b : SurrealNumber.{u}) :
    gen (a + b) ≤ Ordinal.nadd (gen a) (gen b) := by
  have hwf : WellFounded (fun p q : SurrealNumber.{u} × SurrealNumber.{u} ↦
      Ordinal.nadd (gen p.1) (gen p.2) < Ordinal.nadd (gen q.1) (gen q.2)) :=
    InvImage.wf (fun p : SurrealNumber.{u} × SurrealNumber.{u} ↦
      Ordinal.nadd (gen p.1) (gen p.2)) Ordinal.lt_wf
  refine WellFounded.induction hwf (a, b)
    (C := fun p ↦ gen (p.1 + p.2) ≤ Ordinal.nadd (gen p.1) (gen p.2)) ?_
  rintro ⟨a, b⟩ ih
  refine gen_le_of_isNameOf (addName_intimate a b) (Ordinal.nadd (gen a) (gen b)) ?_ ?_
  · intro z hz
    rw [addName_left, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff,
      intimateName_left, intimateName_left] at hz
    rcases hz with ⟨_, ⟨tx, _, rfl⟩, rfl⟩ | ⟨_, ⟨ty, _, rfl⟩, rfl⟩
    · have hlt := Ordinal.strictMono_nadd_left (gen b) tx.gen_lt
      exact lt_of_le_of_lt (ih (tx.val, b) hlt) hlt
    · have hlt := Ordinal.strictMono_nadd_right (gen a) ty.gen_lt
      exact lt_of_le_of_lt (ih (a, ty.val) hlt) hlt
  · intro w hw
    rw [addName_right, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff,
      intimateName_right, intimateName_right] at hw
    rcases hw with ⟨_, ⟨tu, _, rfl⟩, rfl⟩ | ⟨_, ⟨tv, _, rfl⟩, rfl⟩
    · have hlt := Ordinal.strictMono_nadd_left (gen b) tu.gen_lt
      exact lt_of_le_of_lt (ih (tu.val, b) hlt) hlt
    · have hlt := Ordinal.strictMono_nadd_right (gen a) tv.gen_lt
      exact lt_of_le_of_lt (ih (a, tv.val) hlt) hlt

/-- The generation of a difference is bounded by the Hessenberg natural sum of the generations. -/
theorem gen_sub_le (a b : SurrealNumber.{u}) :
    gen (a - b) ≤ Ordinal.nadd (gen a) (gen b) := by
  change gen (a + -b) ≤ _
  simpa only [gen_neg] using gen_add_le a (-b)

@[simp]
theorem domBy_neg_left {a b : SurrealNumber.{u}} : (-a) ≪ b ↔ a ≪ b := by
  simp only [domBy_iff, abs_neg]

@[simp]
theorem domBy_neg_right {a b : SurrealNumber.{u}} : a ≪ (-b) ↔ a ≪ b := by
  simp only [domBy_iff, abs_neg]

/-- Dominance `≪` is closed under addition on the left. -/
theorem domBy_add {a b c : SurrealNumber.{u}} (ha : a ≪ c) (hb : b ≪ c) : (a + b) ≪ c := by
  rw [domBy_iff] at ha hb ⊢
  intro n
  have hmul : (2 : SurrealNumber.{u}) * ((n : SurrealNumber.{u}) * |a + b|) <
      (2 : SurrealNumber.{u}) * |c| := by
    calc
      (2 : SurrealNumber.{u}) * ((n : SurrealNumber.{u}) * |a + b|)
        ≤ (2 : SurrealNumber.{u}) * ((n : SurrealNumber.{u}) * (|a| + |b|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_add_le a b) (Nat.cast_nonneg n)) (by positivity)
      _ = ((2 * n : ℕ) : SurrealNumber.{u}) * |a| +
            ((2 * n : ℕ) : SurrealNumber.{u}) * |b| := by
          rw [Nat.cast_mul, Nat.cast_ofNat]; ring
      _ < |c| + |c| := add_lt_add (ha (2 * n)) (hb (2 * n))
      _ = (2 : SurrealNumber.{u}) * |c| := by ring
  exact lt_of_mul_lt_mul_left hmul (by positivity)

/-- Dominance `≪` is closed under subtraction on the left. -/
theorem domBy_sub {a b c : SurrealNumber.{u}} (ha : a ≪ c) (hb : b ≪ c) : (a - b) ≪ c := by
  change (a + -b) ≪ c
  exact domBy_add ha (domBy_neg_left.mpr hb)

/-- `realToSurreal : ℝ →+*o SurrealNumber.{u}` is strictly monotone. -/
theorem realToSurreal_strictMono : StrictMono (realToSurreal : ℝ → SurrealNumber.{u}) := by
  intro a b hab
  rw [← realSurrealsOrderRingIso_symm_apply a, ← realSurrealsOrderRingIso_symm_apply b]
  exact Subtype.strictMono_coe _ (realSurrealsOrderRingIso.{u}.symm.toOrderIso.strictMono hab)

private theorem abs_realToSurreal (r : ℝ) :
    |realToSurreal.{u} r| = realToSurreal.{u} |r| := by
  rcases le_or_gt 0 r with hs | hs
  · rw [abs_of_nonneg hs, abs_of_nonneg
      (by simpa only [map_zero] using OrderHomClass.mono realToSurreal hs)]
  · rw [abs_of_neg hs, map_neg,
      abs_of_neg (by simpa only [map_zero] using realToSurreal_strictMono hs)]

/-- For `x < y` and any real number `r`, `ω^x * ι(r) ≪ ω^y`. -/
theorem domBy_real_mul_expOmega {x y : SurrealNumber.{u}} (hxy : x < y) (r : ℝ) :
    expOmega x * realToSurreal r ≪ expOmega y := by
  obtain ⟨N, hN⟩ := exists_nat_ge |r|
  have hr_abs : |realToSurreal.{u} r| ≤ (N : SurrealNumber.{u}) := by
    rw [abs_realToSurreal, ← map_natCast realToSurreal]
    exact OrderHomClass.mono realToSurreal hN
  rw [domBy_iff]; intro n
  calc
    (n : SurrealNumber.{u}) * |expOmega x * realToSurreal r|
      = (n : SurrealNumber.{u}) * (|expOmega x| * |realToSurreal r|) := by rw [abs_mul]
    _ ≤ (n : SurrealNumber.{u}) * (|expOmega x| * (N : SurrealNumber.{u})) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr_abs (abs_nonneg _)) (Nat.cast_nonneg n)
    _ = ((n * N : ℕ) : SurrealNumber.{u}) * |expOmega x| := by rw [Nat.cast_mul]; ring
    _ < |expOmega y| := ((domBy_iff _ _).mp (lt_iff_domBy_expOmega.mp hxy)) (n * N)

/-- Dyadic-power characterization of strict dominance `x ≪ b` for `0 < b`. -/
theorem domBy_iff_forall_lt_mul_inv_two_pow {x b : SurrealNumber.{u}} (hb : 0 < b) :
    x ≪ b ↔ ∀ k : ℕ, |x| < b * (two⁻¹ : SurrealNumber.{u}) ^ k := by
  constructor
  · intro h k
    rw [domBy_iff] at h
    have hk := h (2 ^ k)
    rw [abs_of_nonneg (le_of_lt hb)] at hk
    have hpos : (0 : SurrealNumber.{u}) < ((2 ^ k : ℕ) : SurrealNumber.{u}) :=
      Nat.cast_pos.mpr (pow_pos (by decide : 0 < 2) k)
    have hmul := mul_lt_mul_of_pos_left hk (inv_pos.mpr hpos)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, ← inv_two_pow_eq k, mul_comm] at hmul
  · intro h; rw [domBy_iff]; intro n
    have hpos : (0 : SurrealNumber.{u}) < ((2 ^ n : ℕ) : SurrealNumber.{u}) :=
      Nat.cast_pos.mpr (pow_pos (by decide : 0 < 2) n)
    have hmul : ((2 ^ n : ℕ) : SurrealNumber.{u}) * |x| <
        (((2 ^ n : ℕ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ n) * b := by
      calc
        ((2 ^ n : ℕ) : SurrealNumber.{u}) * |x|
          < ((2 ^ n : ℕ) : SurrealNumber.{u}) * (b * (two⁻¹ : SurrealNumber.{u}) ^ n) :=
            mul_lt_mul_of_pos_left (h n) hpos
        _ = (((2 ^ n : ℕ) : SurrealNumber.{u}) * (two⁻¹ : SurrealNumber.{u}) ^ n) * b := by ring
    rw [inv_two_pow_eq n, mul_inv_cancel₀ hpos.ne', one_mul,
      ← abs_of_nonneg (le_of_lt hb)] at hmul
    have hle : (n : SurrealNumber.{u}) * |x| ≤ ((2 ^ n : ℕ) : SurrealNumber.{u}) * |x| :=
      mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_of_lt Nat.lt_two_pow_self)) (abs_nonneg x)
    exact lt_of_le_of_lt hle hmul

/-- If `¬ (x ≪ d)` and `x' ≪ d` with `0 < d`, then some positive integer multiple of `|x - x'|`
bounds `d` from above. -/
theorem exists_nat_mul_sub_ge_of_not_domBy {x x' d : SurrealNumber.{u}}
    (hx : ¬ (x ≪ d)) (hx' : x' ≪ d) (hd : 0 < d) :
    ∃ m : ℕ, 0 < m ∧ d ≤ (m : SurrealNumber.{u}) * |x - x'| := by
  rw [domBy_iff] at hx hx'; push Not at hx; obtain ⟨n, hn⟩ := hx
  rw [abs_of_nonneg (le_of_lt hd)] at hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Nat.cast_zero, zero_mul] at hn; exact False.elim (not_lt_of_ge hn hd)
    · exact hpos
  have h2x' : ((2 * n : ℕ) : SurrealNumber.{u}) * |x'| < d := by
    simpa only [abs_of_nonneg (le_of_lt hd)] using hx' (2 * n)
  have htri : |x| ≤ |x - x'| + |x'| := by simpa only [sub_add_cancel] using abs_add_le (x - x') x'
  have hle_sum : (2 : SurrealNumber.{u}) * d ≤
      ((2 * n : ℕ) : SurrealNumber.{u}) * |x - x'| +
        ((2 * n : ℕ) : SurrealNumber.{u}) * |x'| := by
    calc
      (2 : SurrealNumber.{u}) * d ≤ (2 : SurrealNumber.{u}) * ((n : SurrealNumber.{u}) * |x|) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ (2 : SurrealNumber.{u}) * ((n : SurrealNumber.{u}) * (|x - x'| + |x'|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg n)) (by positivity)
      _ = ((2 * n : ℕ) : SurrealNumber.{u}) * |x - x'| +
            ((2 * n : ℕ) : SurrealNumber.{u}) * |x'| := by rw [Nat.cast_mul, Nat.cast_ofNat]; ring
  exact ⟨2 * n, Nat.mul_pos (by decide) hn0, by linarith⟩

private theorem eq_of_realToSurreal_sub_domBy_one {r₁ r₂ : ℝ}
    (h : (realToSurreal.{u} r₁ - realToSurreal r₂) ≪ 1) : r₁ = r₂ := by
  by_contra hne
  have hpos : 0 < |r₁ - r₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt |r₁ - r₂|⁻¹
  have h1 : 1 < (n : ℝ) * |r₁ - r₂| := by
    have hmul := mul_lt_mul_of_pos_right hn hpos; rwa [inv_mul_cancel₀ hpos.ne'] at hmul
  have h1S : (1 : SurrealNumber.{u}) <
      (n : SurrealNumber.{u}) * |realToSurreal.{u} r₁ - realToSurreal r₂| := by
    have h1' := realToSurreal_strictMono.{u} h1
    rwa [map_one, map_mul, map_natCast, ← abs_realToSurreal, map_sub] at h1'
  rw [domBy_iff] at h
  have hn_lt := h n
  rw [abs_one] at hn_lt
  exact lt_asymm h1S hn_lt

/-- Every finite-magnitude surreal number (`|q| ≤ N`) differs infinitesimally from a unique
real number (`(q - ι(r)) ≪ 1`). -/
theorem existsUnique_real_sub_domBy_one {q : SurrealNumber.{u}} {N : ℕ}
    (hq : |q| ≤ (N : SurrealNumber.{u})) :
    ∃! r : ℝ, (q - realToSurreal r) ≪ 1 := by
  let S : Set ℝ := {x : ℝ | realToSurreal.{u} x < q}
  have hSne : S.Nonempty := ⟨-((N + 1 : ℕ) : ℝ), by
    change realToSurreal.{u} (-((N + 1 : ℕ) : ℝ)) < q
    rw [map_neg, map_natCast, Nat.cast_succ]
    linarith [(abs_le.mp hq).1]⟩
  have hSbd : BddAbove S := ⟨(N : ℝ), fun x hx ↦ by
    have hlt : realToSurreal.{u} x < realToSurreal.{u} (N : ℝ) := by
      rw [map_natCast]; exact lt_of_lt_of_le hx (abs_le.mp hq).2
    exact le_of_lt (realToSurreal_strictMono.lt_iff_lt.mp hlt)⟩
  let r : ℝ := sSup S
  have hr_dom : (q - realToSurreal r) ≪ 1 := by
    rw [domBy_iff]; intro n
    let m : ℕ := 2 * n + 1
    have hm_inv : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
    obtain ⟨x, hxS, hrx⟩ := (lt_csSup_iff hSbd hSne).mp (sub_lt_self r hm_inv)
    have hlo : realToSurreal.{u} r - ((m : SurrealNumber.{u}))⁻¹ < q := by
      have h1 := realToSurreal_strictMono hrx; rw [map_sub, map_inv₀, map_natCast] at h1
      exact lt_trans h1 hxS
    have hnot : r + (m : ℝ)⁻¹ ∉ S := fun hmem ↦
      not_lt_of_ge (le_csSup hSbd hmem) (lt_add_of_pos_right r hm_inv)
    have hhi : q ≤ realToSurreal.{u} r + ((m : SurrealNumber.{u}))⁻¹ := by
      change ¬ (realToSurreal.{u} (r + (m : ℝ)⁻¹) < q) at hnot
      rw [map_add, map_inv₀, map_natCast] at hnot; exact le_of_not_gt hnot
    have habs : |q - realToSurreal.{u} r| ≤ ((m : SurrealNumber.{u}))⁻¹ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hmS : (0 : SurrealNumber.{u}) < (m : SurrealNumber.{u}) :=
      Nat.cast_pos.mpr (Nat.succ_pos _)
    have hnm : (n : SurrealNumber.{u}) < (m : SurrealNumber.{u}) := by
      exact_mod_cast (by omega : n < 2 * n + 1)
    rw [abs_one]
    calc
      (n : SurrealNumber.{u}) * |q - realToSurreal.{u} r|
        ≤ (n : SurrealNumber.{u}) * ((m : SurrealNumber.{u}))⁻¹ :=
          mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg n)
      _ < (m : SurrealNumber.{u}) * ((m : SurrealNumber.{u}))⁻¹ :=
          mul_lt_mul_of_pos_right hnm (inv_pos.mpr hmS)
      _ = 1 := mul_inv_cancel₀ hmS.ne'
  refine ⟨r, hr_dom, fun r' hr' ↦ eq_of_realToSurreal_sub_domBy_one ?_⟩
  rw [show realToSurreal.{u} r' - realToSurreal r =
    (q - realToSurreal r) - (q - realToSurreal r') by abel]
  exact domBy_sub hr_dom hr'

private theorem commensurable_add_of_domBy {x y d : SurrealNumber.{u}}
    (hx : Commensurable x d) (hy : y ≪ d) : Commensurable (x + y) d := by
  have hcomm := hx; rw [commensurable_iff] at hx ⊢; rw [domBy_iff] at hy
  obtain ⟨⟨N, hN⟩, _⟩ := hx
  refine ⟨⟨N + 1, ?_⟩, ?_⟩
  · have hy1 := hy 1; rw [Nat.cast_one, one_mul] at hy1
    calc
      |x + y| ≤ |x| + |y| := abs_add_le x y
      _ ≤ (N : SurrealNumber.{u}) * |d| + |d| := add_le_add hN (le_of_lt hy1)
      _ = ((N + 1 : ℕ) : SurrealNumber.{u}) * |d| := by rw [Nat.cast_succ]; ring
  · by_contra hnot; push Not at hnot
    have hxdom : x ≪ d := by
      rw [show x = (x + y) - y by abel]
      exact domBy_sub ((domBy_iff _ _).mpr hnot) ((domBy_iff _ _).mpr hy)
    exact not_domBy_of_commensurable hcomm hxdom

private theorem commensurable_realToSurreal {r : ℝ} (hr : r ≠ 0) :
    Commensurable (realToSurreal.{u} r) 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge |r|
  obtain ⟨M, hM⟩ := exists_nat_gt |r|⁻¹
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have h1 : 1 < (M : ℝ) * |r| := by
    have hmul := mul_lt_mul_of_pos_right hM hr_pos; rwa [inv_mul_cancel₀ hr_pos.ne'] at hmul
  rw [commensurable_iff]
  refine ⟨⟨N, ?_⟩, ⟨M, ?_⟩⟩
  · rw [abs_one, mul_one, abs_realToSurreal, ← map_natCast realToSurreal]
    exact OrderHomClass.mono realToSurreal hN
  · rw [abs_one, abs_realToSurreal]
    have h1' := realToSurreal_strictMono.{u} h1
    rw [map_one, map_mul, map_natCast] at h1'; exact le_of_lt h1'

/-! ### 2. `NormalForm.{u}` and Partial Sums (`nfPartialSum`) -/

/-- A Conway normal form expansion `∑_{α < len} ω^{exp α} · coeff α`, consisting of an ordinal
length `len`, a strictly decreasing `len`-indexed sequence of exponents `exp`, and nonzero real
coefficients `coeff` (`Conway.tex` lines 844–846). -/
structure NormalForm : Type (u + 1) where
  /-- Length ordinal of the normal form expansion. -/
  len : Ordinal.{u}
  /-- Strictly decreasing sequence of surreal exponents indexed by `α < len`. -/
  exp : Set.Iio len → SurrealNumber.{u}
  /-- Nonzero real coefficients indexed by `α < len`. -/
  coeff : Set.Iio len → ℝ
  /-- Exponents are strictly decreasing. -/
  exp_strictAnti : StrictAnti exp
  /-- Every coefficient is nonzero. -/
  coeff_ne_zero : ∀ α : Set.Iio len, coeff α ≠ 0

namespace NormalForm

/-- Extensionality for `NormalForm.{u}` via equality of lengths and pointwise equality of
exponents and coefficients. -/
theorem ext {f g : NormalForm.{u}} (hlen : f.len = g.len)
    (hexp : ∀ α (hα : α < f.len), f.exp ⟨α, hα⟩ = g.exp ⟨α, hlen ▸ hα⟩)
    (hcoeff : ∀ α (hα : α < f.len), f.coeff ⟨α, hα⟩ = g.coeff ⟨α, hlen ▸ hα⟩) : f = g := by
  rcases f with ⟨l1, e1, c1, he1, hc1⟩
  rcases g with ⟨l2, e2, c2, he2, hc2⟩
  dsimp only at hlen
  subst hlen
  have he : e1 = e2 := funext fun ⟨α, hα⟩ ↦ hexp α hα
  have hc : c1 = c2 := funext fun ⟨α, hα⟩ ↦ hcoeff α hα
  subst he hc
  rfl

/-- Totalized extension of `f.exp` to `Ordinal.{u}` (returning `0` for `α ≥ f.len`). -/
noncomputable def expExt (f : NormalForm.{u}) (α : Ordinal.{u}) : SurrealNumber.{u} := by
  classical exact if h : α < f.len then f.exp ⟨α, h⟩ else 0

/-- Totalized extension of `f.coeff` to `Ordinal.{u}` (returning `0` for `α ≥ f.len`). -/
noncomputable def coeffExt (f : NormalForm.{u}) (α : Ordinal.{u}) : ℝ := by
  classical exact if h : α < f.len then f.coeff ⟨α, h⟩ else 0

@[simp]
theorem expExt_of_lt (f : NormalForm.{u}) {α : Ordinal.{u}} (h : α < f.len) :
    f.expExt α = f.exp ⟨α, h⟩ := by
  classical exact dite_eq_left h

@[simp]
theorem expExt_of_le (f : NormalForm.{u}) {α : Ordinal.{u}} (h : f.len ≤ α) :
    f.expExt α = 0 := by
  classical exact dite_eq_right (not_lt_of_ge h)

theorem expExt_strictAntiOn (f : NormalForm.{u}) : StrictAntiOn f.expExt (Set.Iio f.len) := by
  intro α hα β hβ hlt
  rw [f.expExt_of_lt hα, f.expExt_of_lt hβ]
  exact f.exp_strictAnti hlt

@[simp]
theorem coeffExt_of_lt (f : NormalForm.{u}) {α : Ordinal.{u}} (h : α < f.len) :
    f.coeffExt α = f.coeff ⟨α, h⟩ := by
  classical exact dite_eq_left h

@[simp]
theorem coeffExt_of_le (f : NormalForm.{u}) {α : Ordinal.{u}} (h : f.len ≤ α) :
    f.coeffExt α = 0 := by
  classical exact dite_eq_right (not_lt_of_ge h)

/-- Initial prefix `f.take δ hδ` of length `δ ≤ f.len`. -/
def take (f : NormalForm.{u}) (δ : Ordinal.{u}) (hδ : δ ≤ f.len) : NormalForm.{u} where
  len := δ
  exp α := f.exp ⟨α.1, lt_of_lt_of_le α.2 hδ⟩
  coeff α := f.coeff ⟨α.1, lt_of_lt_of_le α.2 hδ⟩
  exp_strictAnti _ _ h := f.exp_strictAnti h
  coeff_ne_zero α := f.coeff_ne_zero ⟨α.1, lt_of_lt_of_le α.2 hδ⟩

@[simp]
theorem take_len (f : NormalForm.{u}) (δ : Ordinal.{u}) (hδ : δ ≤ f.len) :
    (f.take δ hδ).len = δ := by rfl

theorem take_exp (f : NormalForm.{u}) (δ : Ordinal.{u}) (hδ : δ ≤ f.len)
    {α : Ordinal.{u}} (hα : α < δ) :
    (f.take δ hδ).exp ⟨α, (take_len f δ hδ).symm ▸ hα⟩ = f.exp ⟨α, lt_of_lt_of_le hα hδ⟩ := by
  rfl

theorem take_coeff (f : NormalForm.{u}) (δ : Ordinal.{u}) (hδ : δ ≤ f.len)
    {α : Ordinal.{u}} (hα : α < δ) :
    (f.take δ hδ).coeff ⟨α, (take_len f δ hδ).symm ▸ hα⟩ = f.coeff ⟨α, lt_of_lt_of_le hα hδ⟩ := by
  rfl

@[simp]
theorem take_self (f : NormalForm.{u}) : f.take f.len le_rfl = f :=
  ext rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem take_expExt_of_lt (f : NormalForm.{u}) {δ α : Ordinal.{u}} (hδ : δ ≤ f.len)
    (hα : α < δ) : (f.take δ hδ).expExt α = f.expExt α := by
  rw [expExt_of_lt _ ((take_len f δ hδ).symm ▸ hα), take_exp f δ hδ hα,
    expExt_of_lt _ (lt_of_lt_of_le hα hδ)]

theorem take_coeffExt_of_lt (f : NormalForm.{u}) {δ α : Ordinal.{u}} (hδ : δ ≤ f.len)
    (hα : α < δ) : (f.take δ hδ).coeffExt α = f.coeffExt α := by
  rw [coeffExt_of_lt _ ((take_len f δ hδ).symm ▸ hα), take_coeff f δ hδ hα,
    coeffExt_of_lt _ (lt_of_lt_of_le hα hδ)]

end NormalForm

/-- Transfinite partial sums `∑_{α < β} ω^{y α} · ι(r α)` defined by ordinal limit recursion,
taking the mediator between `s_{α+1} - ω^{y α} · 2⁻ᵏ` and `s_{α+1} + ω^{y α} · 2⁻ᵏ` at
limit ordinals (`Conway.tex` lines 844–846). -/
noncomputable def nfPartialSum (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (β : Ordinal.{u}) : SurrealNumber.{u} :=
  Ordinal.limitRecOn β 0
    (fun α rec ↦ rec + expOmega (y α) * realToSurreal (r α))
    (fun lam hlim rec ↦
      let _ : Small.{u} ℕ := small_natCast_univ.{u}
      let L : Set SurrealNumber.{u} :=
        Set.range (fun p : Set.Iio lam × ℕ ↦
          rec (p.1.1 + 1) (hlim.add_one_lt p.1.2) -
            expOmega (y p.1.1) * (two⁻¹ : SurrealNumber.{u}) ^ p.2)
      let R : Set SurrealNumber.{u} :=
        Set.range (fun p : Set.Iio lam × ℕ ↦
          rec (p.1.1 + 1) (hlim.add_one_lt p.1.2) +
            expOmega (y p.1.1) * (two⁻¹ : SurrealNumber.{u}) ^ p.2)
      let _ : Small.{u} L := small_range _
      let _ : Small.{u} R := small_range _
      by
        classical
        exact if h : SetLtSet L R then mediator L R h else 0)

/-- Left cut set `{ s_{α+1} - ω^{y α} · 2⁻ᵏ | α < lam, k ∈ ℕ }` at a limit ordinal `lam`. -/
noncomputable def nfLimLeft (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (lam : Ordinal.{u}) : Set SurrealNumber.{u} :=
  Set.range (fun p : Set.Iio lam × ℕ ↦
    nfPartialSum y r (p.1.1 + 1) - expOmega (y p.1.1) * (two⁻¹ : SurrealNumber.{u}) ^ p.2)

/-- Right cut set `{ s_{α+1} + ω^{y α} · 2⁻ᵏ | α < lam, k ∈ ℕ }` at a limit ordinal `lam`. -/
noncomputable def nfLimRight (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (lam : Ordinal.{u}) : Set SurrealNumber.{u} :=
  Set.range (fun p : Set.Iio lam × ℕ ↦
    nfPartialSum y r (p.1.1 + 1) + expOmega (y p.1.1) * (two⁻¹ : SurrealNumber.{u}) ^ p.2)

theorem nfLimLeft_def (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (lam : Ordinal.{u}) :
    nfLimLeft y r lam =
      Set.range (fun p : Set.Iio lam × ℕ ↦
        nfPartialSum y r (p.1.1 + 1) - expOmega (y p.1.1) * (two⁻¹ : SurrealNumber.{u}) ^ p.2) := by
  rfl

theorem nfLimRight_def (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (lam : Ordinal.{u}) :
    nfLimRight y r lam =
      Set.range (fun p : Set.Iio lam × ℕ ↦
        nfPartialSum y r (p.1.1 + 1) + expOmega (y p.1.1) * (two⁻¹ : SurrealNumber.{u}) ^ p.2) := by
  rfl

@[simp]
theorem mem_nfLimLeft_iff {y : Ordinal.{u} → SurrealNumber.{u}} {r : Ordinal.{u} → ℝ}
    {lam : Ordinal.{u}} {z : SurrealNumber.{u}} :
    z ∈ nfLimLeft y r lam ↔
      ∃ α < lam, ∃ k : ℕ,
        nfPartialSum y r (α + 1) - expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ k = z := by
  rw [nfLimLeft_def]
  simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_Iio]
  exact ⟨fun ⟨α, hα, k, hk⟩ ↦ ⟨α, hα, k, hk⟩, fun ⟨α, hα, k, hk⟩ ↦ ⟨α, hα, k, hk⟩⟩

@[simp]
theorem mem_nfLimRight_iff {y : Ordinal.{u} → SurrealNumber.{u}} {r : Ordinal.{u} → ℝ}
    {lam : Ordinal.{u}} {z : SurrealNumber.{u}} :
    z ∈ nfLimRight y r lam ↔
      ∃ α < lam, ∃ k : ℕ,
        nfPartialSum y r (α + 1) + expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ k = z := by
  rw [nfLimRight_def]
  simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_Iio]
  exact ⟨fun ⟨α, hα, k, hk⟩ ↦ ⟨α, hα, k, hk⟩, fun ⟨α, hα, k, hk⟩ ↦ ⟨α, hα, k, hk⟩⟩

instance small_nfLimLeft (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (lam : Ordinal.{u}) : Small.{u} (nfLimLeft y r lam) := by
  rw [nfLimLeft_def]
  let _ : Small.{u} ℕ := small_natCast_univ.{u}
  exact small_range _

instance small_nfLimRight (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (lam : Ordinal.{u}) : Small.{u} (nfLimRight y r lam) := by
  rw [nfLimRight_def]
  let _ : Small.{u} ℕ := small_natCast_univ.{u}
  exact small_range _

@[simp]
theorem nfPartialSum_zero (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ) :
    nfPartialSum y r 0 = 0 := by
  simp only [nfPartialSum, Ordinal.limitRecOn_zero]

theorem nfPartialSum_succ (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (α : Ordinal.{u}) :
    nfPartialSum y r (α + 1) = nfPartialSum y r α + expOmega (y α) * realToSurreal (r α) := by
  simp only [nfPartialSum, Ordinal.limitRecOn_add_one]

private theorem nfPartialSum_limit_ite (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    {lam : Ordinal.{u}} (hlim : Order.IsSuccLimit lam) :
    nfPartialSum y r lam =
      (by
        classical
        exact if h : SetLtSet (nfLimLeft y r lam) (nfLimRight y r lam) then
          mediator (nfLimLeft y r lam) (nfLimRight y r lam) h else 0) := by
  classical
  unfold nfPartialSum
  rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
  rfl

theorem nfPartialSum_limit {y : Ordinal.{u} → SurrealNumber.{u}} {r : Ordinal.{u} → ℝ}
    {lam : Ordinal.{u}} (hlim : Order.IsSuccLimit lam)
    (h : SetLtSet (nfLimLeft y r lam) (nfLimRight y r lam)) :
    nfPartialSum y r lam = mediator (nfLimLeft y r lam) (nfLimRight y r lam) h := by
  classical
  rw [nfPartialSum_limit_ite y r hlim, dite_eq_left h]

private theorem mediator_ite_congr {L₁ L₂ R₁ R₂ : Set SurrealNumber.{u}}
    [Small.{u} L₁] [Small.{u} R₁] [Small.{u} L₂] [Small.{u} R₂]
    (hL : L₁ = L₂) (hR : R₁ = R₂) :
    (by classical exact if h : SetLtSet L₁ R₁ then mediator L₁ R₁ h else 0) =
      (by classical exact if h : SetLtSet L₂ R₂ then mediator L₂ R₂ h else 0) := by
  subst hL hR
  rfl

/-- Partial sums depend only on `y` and `r` restricted to `< β`. -/
theorem nfPartialSum_congr {y₁ y₂ : Ordinal.{u} → SurrealNumber.{u}}
    {r₁ r₂ : Ordinal.{u} → ℝ} {β : Ordinal.{u}}
    (hy : ∀ α < β, y₁ α = y₂ α) (hr : ∀ α < β, r₁ α = r₂ α) :
    nfPartialSum y₁ r₁ β = nfPartialSum y₂ r₂ β := by
  refine WellFoundedLT.induction (motive := fun β : Ordinal.{u} ↦
    (∀ α < β, y₁ α = y₂ α) → (∀ α < β, r₁ α = r₂ α) →
      nfPartialSum y₁ r₁ β = nfPartialSum y₂ r₂ β) β ?_ hy hr
  intro β ih hy hr
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨α, rfl⟩ | hlim
  · simp only [nfPartialSum_zero]
  · rw [Order.succ_eq_add_one, nfPartialSum_succ, nfPartialSum_succ,
      ih α (lt_add_one α) (fun δ hδ ↦ hy δ (hδ.trans (lt_add_one α)))
        (fun δ hδ ↦ hr δ (hδ.trans (lt_add_one α))),
      hy α (lt_add_one α), hr α (lt_add_one α)]
  · rw [nfPartialSum_limit_ite y₁ r₁ hlim, nfPartialSum_limit_ite y₂ r₂ hlim]
    refine mediator_ite_congr ?_ ?_ <;> ext z <;>
      simp only [mem_nfLimLeft_iff, mem_nfLimRight_iff] <;>
      exact exists_congr fun α ↦ and_congr_right fun hα ↦ exists_congr fun k ↦ by
        rw [ih (α + 1) (hlim.add_one_lt hα)
          (fun δ hδ ↦ hy δ (hδ.trans (hlim.add_one_lt hα)))
          (fun δ hδ ↦ hr δ (hδ.trans (hlim.add_one_lt hα))), hy α hα]

private theorem mem_expOmegaNameLeft_domBy {y eL : SurrealNumber.{u}}
    (h : eL ∈ (expOmegaName (intimateName y)).left) :
    0 ≤ eL ∧ eL ≪ expOmega y := by
  rw [expOmegaName_left, mem_expOmegaNameLeft_iff] at h
  rcases h with rfl | ⟨k, x, hx, rfl⟩
  · exact ⟨le_rfl, zero_domBy_iff.mpr (expOmega_ne_zero y)⟩
  · rw [intimateName_left] at hx
    obtain ⟨tx, htx, rfl⟩ := hx
    have hxy : tx.val < y := lt_of_le_of_gen_lt tx.gen_lt (mem_leftSet_iff.mp htx)
    refine ⟨mul_nonneg (Nat.cast_nonneg k) (expOmega_nonneg tx.val), ?_⟩
    rw [domBy_iff]
    intro n
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (expOmega_nonneg tx.val)),
      ← mul_assoc, ← Nat.cast_mul]
    simpa only [abs_of_nonneg (expOmega_nonneg _)] using
      ((domBy_iff _ _).mp (lt_iff_domBy_expOmega.mp hxy)) (n * k)

private theorem mem_expOmegaNameRight_domBy {y eR : SurrealNumber.{u}}
    (h : eR ∈ (expOmegaName (intimateName y)).right) :
    0 < eR ∧ expOmega y ≪ eR := by
  rw [expOmegaName_right, mem_expOmegaNameRight_iff] at h
  obtain ⟨m, z, hz, rfl⟩ := h
  rw [intimateName_right] at hz
  obtain ⟨tz, htz, rfl⟩ := hz
  have hyz : y < tz.val := mem_rightSet_iff.mp htz
  have hpos : 0 < (two⁻¹ : SurrealNumber.{u}) ^ m * expOmega tz.val :=
    SurrealNumber.mul_pos (inv_two_pow_pos m) (expOmega_pos tz.val)
  refine ⟨hpos, ?_⟩
  rw [domBy_iff]
  intro n
  rw [abs_of_nonneg (expOmega_nonneg y), abs_of_nonneg (le_of_lt hpos)]
  have hdom := ((domBy_iff _ _).mp (lt_iff_domBy_expOmega.mp hyz)) (2 ^ m * n)
  rw [abs_of_nonneg (expOmega_nonneg y), abs_of_nonneg (expOmega_nonneg tz.val),
    Nat.cast_mul, mul_assoc] at hdom
  have hpow : (0 : SurrealNumber.{u}) < ((2 ^ m : ℕ) : SurrealNumber.{u}) :=
    Nat.cast_pos.mpr (pow_pos (by decide : 0 < 2) m)
  have hmul := mul_lt_mul_of_pos_left hdom (inv_pos.mpr hpow)
  rwa [← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul, ← inv_two_pow_eq m] at hmul

private theorem nfPartialSum_props (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ) :
    ∀ β : Ordinal.{u}, StrictAntiOn y (Set.Iio β) →
      (Order.IsSuccLimit β → SetLtSet (nfLimLeft y r β) (nfLimRight y r β)) ∧
      (∀ δ < β, |nfPartialSum y r β - nfPartialSum y r (δ + 1)| ≪ expOmega (y δ)) ∧
      (∀ w : SurrealNumber.{u},
        (∀ δ < β, |w - nfPartialSum y r (δ + 1)| ≪ expOmega (y δ)) →
          gen (nfPartialSum y r β) ≤ gen w) := by
  intro β
  refine WellFoundedLT.induction (motive := fun β : Ordinal.{u} ↦
    StrictAntiOn y (Set.Iio β) →
      (Order.IsSuccLimit β → SetLtSet (nfLimLeft y r β) (nfLimRight y r β)) ∧
      (∀ δ < β, |nfPartialSum y r β - nfPartialSum y r (δ + 1)| ≪ expOmega (y δ)) ∧
      (∀ w : SurrealNumber.{u},
        (∀ δ < β, |w - nfPartialSum y r (δ + 1)| ≪ expOmega (y δ)) →
          gen (nfPartialSum y r β) ≤ gen w)) β ?_
  intro β ih hy
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨α, rfl⟩ | hlim
  · refine ⟨fun h ↦ False.elim (Ordinal.not_isSuccLimit_zero h),
      fun δ hδ ↦ False.elim (not_lt_zero hδ), fun w _ ↦ ?_⟩
    rw [nfPartialSum_zero, gen_zero]
    exact zero_le
  · rw [Order.succ_eq_add_one] at hy ⊢
    have hsub : StrictAntiOn y (Set.Iio α) := hy.mono (fun _ h ↦ h.trans (lt_add_one α))
    obtain ⟨_, ih1, ih2⟩ := ih α (lt_add_one α) hsub
    have hH1 : ∀ δ < α + 1,
        |nfPartialSum y r (α + 1) - nfPartialSum y r (δ + 1)| ≪ expOmega (y δ) := by
      intro δ hδ
      rw [domBy_abs_left]
      rcases (Order.lt_add_one_iff.mp hδ).eq_or_lt with rfl | hδα
      · rw [sub_self]
        exact zero_domBy_iff.mpr (expOmega_ne_zero _)
      · rw [nfPartialSum_succ,
          show nfPartialSum y r α + expOmega (y α) * realToSurreal (r α) -
              nfPartialSum y r (δ + 1) =
            (nfPartialSum y r α - nfPartialSum y r (δ + 1)) +
              expOmega (y α) * realToSurreal (r α) by abel]
        refine domBy_add ?_ (domBy_real_mul_expOmega
          (hy (hδα.trans (lt_add_one α)) (lt_add_one α) hδα) (r α))
        simpa only [domBy_abs_left] using ih1 δ hδα
    refine ⟨fun hlim ↦ False.elim (Order.not_isSuccLimit_add_one α hlim), hH1, fun w hw ↦ ?_⟩
    let c := nfPartialSum y r α
    let rα := realToSurreal.{u} (r α)
    let nc := intimateName c
    let ne := expOmegaName (intimateName (y α))
    let nr := realApproxName rα
    have hc_name : nc.IsNameOf c := intimateName_isNameOf c
    have he_name : ne.IsNameOf (expOmega (y α)) :=
      expOmegaName_isNameOf _ (intimateName_isNameOf (y α))
    have hr_name : nr.IsNameOf rα :=
      ((isReal_iff rα).mp (mem_RealSurreals_iff.mp (SetLike.mem_coe.mp
        (range_realToSurreal.{u} ▸ Set.mem_range_self (r α))))).2
    let nm := mulName ne nr (expOmega (y α)) rα he_name hr_name
    have hm_name : nm.IsNameOf (expOmega (y α) * rα) :=
      mulName_isNameOf _ _ (expOmega (y α)) rα he_name hr_name
    let na := addName nc nm c (expOmega (y α) * rα) hc_name hm_name
    have ha_name : na.IsNameOf (nfPartialSum y r (α + 1)) := by
      rw [nfPartialSum_succ]
      exact addName_isNameOf _ _ c (expOmega (y α) * rα) hc_name hm_name
    have hwα : (w - nfPartialSum y r (α + 1)) ≪ expOmega (y α) := by
      simpa only [domBy_abs_left] using hw α (lt_add_one α)
    have h2inv_sub : ∀ eL : SurrealNumber.{u},
        eL ∈ ne.left → eL - expOmega (y α) < -(expOmega (y α) * two⁻¹) := by
      intro eL heL
      obtain ⟨_, heL_dom⟩ := mem_expOmegaNameLeft_domBy heL
      have h2 := ((domBy_iff _ _).mp heL_dom) 2
      rw [abs_of_nonneg (expOmega_nonneg (y α)), Nat.cast_ofNat] at h2
      have h2' : (2 : SurrealNumber.{u}) * eL < expOmega (y α) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self eL) (by positivity)) h2
      have hlt : (2 : SurrealNumber.{u}) * (eL - expOmega (y α)) < -expOmega (y α) := by
        linarith
      have h2inv : (2 : SurrealNumber.{u}) * two⁻¹ = 1 := by
        rw [← two_eq_ofNat, mul_comm, inv_two, half_mul_two]
      have hmul := mul_lt_mul_of_pos_left hlt two_inv_pos
      rwa [← mul_assoc, mul_comm two⁻¹ 2, h2inv, one_mul, mul_neg, mul_comm two⁻¹ _] at hmul
    have h2inv_add : ∀ eR : SurrealNumber.{u},
        eR ∈ ne.right → expOmega (y α) - eR < -expOmega (y α) := by
      intro eR heR
      obtain ⟨heR_pos, heR_dom⟩ := mem_expOmegaNameRight_domBy heR
      have h2 := ((domBy_iff _ _).mp heR_dom) 2
      rw [abs_of_nonneg (expOmega_nonneg (y α)), abs_of_nonneg (le_of_lt heR_pos),
        Nat.cast_ofNat] at h2
      linarith
    have hw_int : w ∈ setOpenInterval na.left na.right := by
      have hlt_abs : ∀ u : SurrealNumber.{u}, gen u < gen c →
          |w - nfPartialSum y r (α + 1)| < |u - c| := by
        intro u hgu
        have hnot_dom : ¬ ((u - c) ≪ expOmega (y α)) := by
          intro hdom
          have hge : gen c ≤ gen u := ih2 u fun δ hδ ↦ by
            rw [domBy_abs_left, show u - nfPartialSum y r (δ + 1) =
              (c - nfPartialSum y r (δ + 1)) + (u - c) by abel]
            exact domBy_add (by simpa only [domBy_abs_left] using ih1 δ hδ)
              (domBy_trans hdom (lt_iff_domBy_expOmega.mp
                (hy (hδ.trans (lt_add_one α)) (lt_add_one α) hδ)))
          exact not_lt_of_ge hge hgu
        obtain ⟨m, hm0, hm_le⟩ := exists_nat_mul_sub_ge_of_not_domBy hnot_dom
          (zero_domBy_iff.mpr (expOmega_ne_zero _)) (expOmega_pos (y α))
        rw [sub_zero] at hm_le
        have hm_lt := ((domBy_iff _ _).mp hwα) m
        rw [abs_of_nonneg (expOmega_nonneg (y α))] at hm_lt
        exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hm_lt hm_le)
          (le_of_lt (Nat.cast_pos.mpr hm0 : (0 : SurrealNumber.{u}) < m))
      have hw_pow := (domBy_iff_forall_lt_mul_inv_two_pow (expOmega_pos (y α))).mp hwα
      rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [addName_left, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff] at hz
        rcases hz with ⟨u, hu, rfl⟩ | ⟨z₀, hz₀, rfl⟩
        · rw [intimateName_left] at hu
          obtain ⟨tu, htu, rfl⟩ := hu
          have huc : tu.val < c := lt_of_le_of_gen_lt tu.gen_lt (mem_leftSet_iff.mp htu)
          have h1 := hlt_abs tu.val tu.gen_lt
          rw [abs_of_neg (sub_neg.mpr huc), neg_sub] at h1
          have h2 : nfPartialSum y r (α + 1) - w < c - tu.val :=
            lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) h1
          rw [nfPartialSum_succ] at h2; change c + expOmega (y α) * rα - w < c - tu.val at h2
          linarith
        · rw [mulName_left, mem_mulNameLeft_iff] at hz₀
          rcases hz₀ with ⟨eL, heL, dL, hdL, rfl⟩ | ⟨eR, heR, dR, hdR, rfl⟩
          · obtain ⟨_, hdL', rfl⟩ := mem_elSubSet_iff.mp (realApproxName_left _ ▸ hdL)
            obtain ⟨n, rfl⟩ := mem_dyadicPowHalfSet_iff.mp hdL'
            have hid : c + (eL * rα + expOmega (y α) * (rα - (two⁻¹ : SurrealNumber.{u}) ^ n) -
                eL * (rα - (two⁻¹ : SurrealNumber.{u}) ^ n)) - nfPartialSum y r (α + 1) =
                (eL - expOmega (y α)) * (two⁻¹ : SurrealNumber.{u}) ^ n := by
              rw [nfPartialSum_succ]; change _ - (c + expOmega (y α) * rα) = _; ring
            have hsub : -(expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ (n + 1)) <
                w - nfPartialSum y r (α + 1) := by linarith [(abs_lt.mp (hw_pow (n + 1))).1]
            have hmul : (eL - expOmega (y α)) * (two⁻¹ : SurrealNumber.{u}) ^ n <
                -(expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ (n + 1)) := by
              calc
                (eL - expOmega (y α)) * (two⁻¹ : SurrealNumber.{u}) ^ n
                  < (-(expOmega (y α) * two⁻¹)) * (two⁻¹ : SurrealNumber.{u}) ^ n :=
                    mul_lt_mul_of_pos_right (h2inv_sub eL heL) (inv_two_pow_pos n)
                _ = -(expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ (n + 1)) := by
                    rw [pow_succ']; ring
            linarith
          · obtain ⟨_, hdR', rfl⟩ := mem_elAddSet_iff.mp (realApproxName_right _ ▸ hdR)
            obtain ⟨n, rfl⟩ := mem_dyadicPowHalfSet_iff.mp hdR'
            have hid : c + (eR * rα + expOmega (y α) * (rα + (two⁻¹ : SurrealNumber.{u}) ^ n) -
                eR * (rα + (two⁻¹ : SurrealNumber.{u}) ^ n)) - nfPartialSum y r (α + 1) =
                (expOmega (y α) - eR) * (two⁻¹ : SurrealNumber.{u}) ^ n := by
              rw [nfPartialSum_succ]; change _ - (c + expOmega (y α) * rα) = _; ring
            have hsub : -(expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ n) <
                w - nfPartialSum y r (α + 1) := by linarith [(abs_lt.mp (hw_pow n)).1]
            have hmul : (expOmega (y α) - eR) * (two⁻¹ : SurrealNumber.{u}) ^ n <
                -(expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ n) := by
              simpa only [neg_mul] using mul_lt_mul_of_pos_right (h2inv_add eR heR)
                (inv_two_pow_pos n)
            linarith
      · intro z hz
        rw [addName_right, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff] at hz
        rcases hz with ⟨v, hv, rfl⟩ | ⟨z₀, hz₀, rfl⟩
        · rw [intimateName_right] at hv
          obtain ⟨tv, htv, rfl⟩ := hv
          have hcv : c < tv.val := mem_rightSet_iff.mp htv
          have h1 := hlt_abs tv.val tv.gen_lt
          rw [abs_of_pos (sub_pos.mpr hcv)] at h1
          have h2 : w - nfPartialSum y r (α + 1) < tv.val - c := lt_of_le_of_lt (le_abs_self _) h1
          rw [nfPartialSum_succ] at h2; change w - (c + expOmega (y α) * rα) < tv.val - c at h2
          linarith
        · rw [mulName_right, mem_mulNameRight_iff] at hz₀
          rcases hz₀ with ⟨eL, heL, dR, hdR, rfl⟩ | ⟨eR, heR, dL, hdL, rfl⟩
          · obtain ⟨_, hdR', rfl⟩ := mem_elAddSet_iff.mp (realApproxName_right _ ▸ hdR)
            obtain ⟨n, rfl⟩ := mem_dyadicPowHalfSet_iff.mp hdR'
            have hid : c + (eL * rα + expOmega (y α) * (rα + (two⁻¹ : SurrealNumber.{u}) ^ n) -
                eL * (rα + (two⁻¹ : SurrealNumber.{u}) ^ n)) - nfPartialSum y r (α + 1) =
                (expOmega (y α) - eL) * (two⁻¹ : SurrealNumber.{u}) ^ n := by
              rw [nfPartialSum_succ]; change _ - (c + expOmega (y α) * rα) = _; ring
            have hsub : w - nfPartialSum y r (α + 1) <
                expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ (n + 1) :=
              (abs_lt.mp (hw_pow (n + 1))).2
            have hmul : expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ (n + 1) <
                (expOmega (y α) - eL) * (two⁻¹ : SurrealNumber.{u}) ^ n := by
              calc
                expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ (n + 1)
                  = expOmega (y α) * two⁻¹ * (two⁻¹ : SurrealNumber.{u}) ^ n := by
                    rw [pow_succ']; ring
                _ < (expOmega (y α) - eL) * (two⁻¹ : SurrealNumber.{u}) ^ n :=
                    mul_lt_mul_of_pos_right (by linarith [h2inv_sub eL heL]) (inv_two_pow_pos n)
            linarith
          · obtain ⟨_, hdL', rfl⟩ := mem_elSubSet_iff.mp (realApproxName_left _ ▸ hdL)
            obtain ⟨n, rfl⟩ := mem_dyadicPowHalfSet_iff.mp hdL'
            have hid : c + (eR * rα + expOmega (y α) * (rα - (two⁻¹ : SurrealNumber.{u}) ^ n) -
                eR * (rα - (two⁻¹ : SurrealNumber.{u}) ^ n)) - nfPartialSum y r (α + 1) =
                (eR - expOmega (y α)) * (two⁻¹ : SurrealNumber.{u}) ^ n := by
              rw [nfPartialSum_succ]; change _ - (c + expOmega (y α) * rα) = _; ring
            have hsub : w - nfPartialSum y r (α + 1) <
                expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ n := (abs_lt.mp (hw_pow n)).2
            have hmul : expOmega (y α) * (two⁻¹ : SurrealNumber.{u}) ^ n <
                (eR - expOmega (y α)) * (two⁻¹ : SurrealNumber.{u}) ^ n :=
              mul_lt_mul_of_pos_right (by linarith [h2inv_add eR heR]) (inv_two_pow_pos n)
            linarith
    rw [← (Name.isNameOf_iff na (nfPartialSum y r (α + 1))).mp ha_name]
    exact na.gen_val_le hw_int
  · have hlt_set : SetLtSet (nfLimLeft y r β) (nfLimRight y r β) := by
      rw [setLtSet_def]
      intro z₁ hz₁ z₂ hz₂
      rw [mem_nfLimLeft_iff] at hz₁
      rw [mem_nfLimRight_iff] at hz₂
      obtain ⟨α₁, hα₁, k₁, rfl⟩ := hz₁
      obtain ⟨α₂, hα₂, k₂, rfl⟩ := hz₂
      have hpos₁ : 0 < expOmega (y α₁) * (two⁻¹ : SurrealNumber.{u}) ^ k₁ :=
        SurrealNumber.mul_pos (expOmega_pos _) (inv_two_pow_pos k₁)
      have hpos₂ : 0 < expOmega (y α₂) * (two⁻¹ : SurrealNumber.{u}) ^ k₂ :=
        SurrealNumber.mul_pos (expOmega_pos _) (inv_two_pow_pos k₂)
      rcases lt_trichotomy α₁ α₂ with h12 | rfl | h21
      · have ih_α₂ := (ih (α₂ + 1) (hlim.add_one_lt hα₂)
          (hy.mono (fun _ h ↦ h.trans (hlim.add_one_lt hα₂)))).2.1 α₁
            (Order.lt_add_one_iff.mpr (le_of_lt h12))
        rw [domBy_abs_left] at ih_α₂
        have hlt := (domBy_iff_forall_lt_mul_inv_two_pow (expOmega_pos (y α₁))).mp ih_α₂ k₁
        have hdiff : nfPartialSum y r (α₁ + 1) -
            expOmega (y α₁) * (two⁻¹ : SurrealNumber.{u}) ^ k₁ <
            nfPartialSum y r (α₂ + 1) := by
          linarith [(abs_lt.mp hlt).1]
        exact lt_trans hdiff (lt_add_of_pos_right _ hpos₂)
      · linarith
      · have ih_α₁ := (ih (α₁ + 1) (hlim.add_one_lt hα₁)
          (hy.mono (fun _ h ↦ h.trans (hlim.add_one_lt hα₁)))).2.1 α₂
            (Order.lt_add_one_iff.mpr (le_of_lt h21))
        rw [domBy_abs_left] at ih_α₁
        have hlt := (domBy_iff_forall_lt_mul_inv_two_pow (expOmega_pos (y α₂))).mp ih_α₁ k₂
        have hdiff : nfPartialSum y r (α₁ + 1) <
            nfPartialSum y r (α₂ + 1) + expOmega (y α₂) * (two⁻¹ : SurrealNumber.{u}) ^ k₂ := by
          linarith [(abs_lt.mp hlt).2]
        exact lt_trans (sub_lt_self _ hpos₁) hdiff
    have hs_eq := nfPartialSum_limit hlim hlt_set
    have hs_int := mem_setOpenInterval_iff.mp (hs_eq ▸ mediator_mem_setOpenInterval hlt_set)
    rw [setLtEl_def, elLtSet_def] at hs_int
    refine ⟨fun _ ↦ hlt_set, fun δ hδ ↦ ?_, fun w hw ↦ ?_⟩
    · rw [domBy_abs_left, domBy_iff_forall_lt_mul_inv_two_pow (expOmega_pos (y δ))]
      intro k
      have hL := hs_int.1 _ (mem_nfLimLeft_iff.mpr ⟨δ, hδ, k, rfl⟩)
      have hR := hs_int.2 _ (mem_nfLimRight_iff.mpr ⟨δ, hδ, k, rfl⟩)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have hw_int : w ∈ setOpenInterval (nfLimLeft y r β) (nfLimRight y r β) := by
        rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
        refine ⟨?_, ?_⟩
        · intro z hz
          rw [mem_nfLimLeft_iff] at hz
          obtain ⟨δ, hδ, k, rfl⟩ := hz
          have hlt := (domBy_iff_forall_lt_mul_inv_two_pow (expOmega_pos (y δ))).mp
            ((domBy_abs_left _ _).mp (hw δ hδ)) k
          linarith [(abs_lt.mp hlt).1]
        · intro z hz
          rw [mem_nfLimRight_iff] at hz
          obtain ⟨δ, hδ, k, rfl⟩ := hz
          have hlt := (domBy_iff_forall_lt_mul_inv_two_pow (expOmega_pos (y δ))).mp
            ((domBy_abs_left _ _).mp (hw δ hδ)) k
          linarith [(abs_lt.mp hlt).2]
      rw [hs_eq]
      exact gen_mediator_le hlt_set hw_int

/-- For any limit ordinal `lam ≤ β` and strictly decreasing `y` on `< β`, the limit cut
`nfLimLeft y r lam < nfLimRight y r lam` is valid. -/
theorem nfLimLeft_setLtSet_nfLimRight {y : Ordinal.{u} → SurrealNumber.{u}}
    {r : Ordinal.{u} → ℝ} {β lam : Ordinal.{u}} (hy : StrictAntiOn y (Set.Iio β))
    (hlam_le : lam ≤ β) (hlim : Order.IsSuccLimit lam) :
    SetLtSet (nfLimLeft y r lam) (nfLimRight y r lam) :=
  (nfPartialSum_props y r lam (hy.mono (Set.Iio_subset_Iio hlam_le))).1 hlim

/-- At a limit ordinal `lam ≤ β`, `nfPartialSum y r lam` belongs to `]nfLimLeft, nfLimRight[`. -/
theorem nfPartialSum_limit_mem_setOpenInterval {y : Ordinal.{u} → SurrealNumber.{u}}
    {r : Ordinal.{u} → ℝ} {β lam : Ordinal.{u}} (hy : StrictAntiOn y (Set.Iio β))
    (hlam_le : lam ≤ β) (hlim : Order.IsSuccLimit lam) :
    nfPartialSum y r lam ∈ setOpenInterval (nfLimLeft y r lam) (nfLimRight y r lam) := by
  have hlt := nfLimLeft_setLtSet_nfLimRight (r := r) hy hlam_le hlim
  rw [nfPartialSum_limit hlim hlt]
  exact mediator_mem_setOpenInterval hlt

/-- **(H1)**: For `δ < γ ≤ β` and strictly decreasing `y` on `< β`,
`|nfPartialSum y r γ - nfPartialSum y r (δ + 1)| ≪ ω^{y δ}`. -/
theorem abs_nfPartialSum_sub_succ_domBy {y : Ordinal.{u} → SurrealNumber.{u}}
    {r : Ordinal.{u} → ℝ} {β γ δ : Ordinal.{u}} (hy : StrictAntiOn y (Set.Iio β))
    (hγ : γ ≤ β) (hδ : δ < γ) :
    |nfPartialSum y r γ - nfPartialSum y r (δ + 1)| ≪ expOmega (y δ) :=
  (nfPartialSum_props y r γ (hy.mono (Set.Iio_subset_Iio hγ))).2.1 δ hδ

/-- **(H2)**: For `γ ≤ β`, if `w` approximates `nfPartialSum y r (δ + 1)` within `≪ ω^{y δ}` for
every `δ < γ`, then `gen (nfPartialSum y r γ) ≤ gen w`. -/
theorem gen_nfPartialSum_le {y : Ordinal.{u} → SurrealNumber.{u}} {r : Ordinal.{u} → ℝ}
    {β γ : Ordinal.{u}} (hy : StrictAntiOn y (Set.Iio β)) (hγ : γ ≤ β) {w : SurrealNumber.{u}}
    (hw : ∀ δ < γ, |w - nfPartialSum y r (δ + 1)| ≪ expOmega (y δ)) :
    gen (nfPartialSum y r γ) ≤ gen w :=
  (nfPartialSum_props y r γ (hy.mono (Set.Iio_subset_Iio hγ))).2.2 w hw

namespace NormalForm

/-- Evaluation of a normal form `f : NormalForm.{u}` as the transfinite partial sum
`nfPartialSum f.expExt f.coeffExt f.len`. -/
noncomputable def eval (f : NormalForm.{u}) : SurrealNumber.{u} :=
  nfPartialSum f.expExt f.coeffExt f.len

theorem eval_def (f : NormalForm.{u}) :
    f.eval = nfPartialSum f.expExt f.coeffExt f.len := by rfl

theorem eval_zero {f : NormalForm.{u}} (hf : f.len = 0) : f.eval = 0 := by
  rw [eval_def, hf, nfPartialSum_zero]

theorem eval_take_succ (f : NormalForm.{u}) {α : Ordinal.{u}} (hα : α < f.len) :
    (f.take (α + 1) (Order.add_one_le_iff.mpr hα)).eval =
      (f.take α (le_of_lt hα)).eval +
        expOmega (f.exp ⟨α, hα⟩) * realToSurreal (f.coeff ⟨α, hα⟩) := by
  rw [eval_def, take_len, nfPartialSum_succ, eval_def, take_len,
    f.take_expExt_of_lt (Order.add_one_le_iff.mpr hα) (lt_add_one α),
    f.take_coeffExt_of_lt (Order.add_one_le_iff.mpr hα) (lt_add_one α),
    f.expExt_of_lt hα, f.coeffExt_of_lt hα]
  congr 1
  refine nfPartialSum_congr (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
  · rw [f.take_expExt_of_lt (Order.add_one_le_iff.mpr hα) (hδ.trans (lt_add_one α)),
      f.take_expExt_of_lt (le_of_lt hα) hδ]
  · rw [f.take_coeffExt_of_lt (Order.add_one_le_iff.mpr hα) (hδ.trans (lt_add_one α)),
      f.take_coeffExt_of_lt (le_of_lt hα) hδ]

/-- Canonical limit name `{nfLimLeft | nfLimRight}` of `f.eval` when `f.len` is a limit ordinal.
-/
noncomputable def limName (f : NormalForm.{u}) (hlim : Order.IsSuccLimit f.len) : Name.{u} where
  left := nfLimLeft f.expExt f.coeffExt f.len
  right := nfLimRight f.expExt f.coeffExt f.len
  small_left := small_nfLimLeft _ _ _
  small_right := small_nfLimRight _ _ _
  lt := nfLimLeft_setLtSet_nfLimRight f.expExt_strictAntiOn le_rfl hlim

@[simp]
theorem limName_left (f : NormalForm.{u}) (hlim : Order.IsSuccLimit f.len) :
    (f.limName hlim).left = nfLimLeft f.expExt f.coeffExt f.len := by rfl

@[simp]
theorem limName_right (f : NormalForm.{u}) (hlim : Order.IsSuccLimit f.len) :
    (f.limName hlim).right = nfLimRight f.expExt f.coeffExt f.len := by rfl

/-- When `f.len` is a limit ordinal, `f.limName hlim` is a name of `f.eval`. -/
theorem eval_limit_isNameOf (f : NormalForm.{u}) (hlim : Order.IsSuccLimit f.len) :
    (f.limName hlim).IsNameOf f.eval := by
  rw [Name.isNameOf_iff, Name.val_def, eval_def]
  exact (nfPartialSum_limit hlim (f.limName hlim).lt).symm

/-- Remainder dominance **(H1)** for a normal form `f`: for every `δ < f.len`,
`|f.eval - (f.take (δ + 1) _).eval| ≪ ω^{f.exp δ}`. -/
theorem abs_eval_sub_take_succ_domBy (f : NormalForm.{u}) {δ : Ordinal.{u}} (hδ : δ < f.len) :
    |f.eval - (f.take (δ + 1) (Order.add_one_le_iff.mpr hδ)).eval| ≪
      expOmega (f.exp ⟨δ, hδ⟩) := by
  have htake : (f.take (δ + 1) (Order.add_one_le_iff.mpr hδ)).eval =
      nfPartialSum f.expExt f.coeffExt (δ + 1) := by
    rw [eval_def, take_len]
    exact nfPartialSum_congr
      (fun γ hγ ↦ f.take_expExt_of_lt (Order.add_one_le_iff.mpr hδ) hγ)
      (fun γ hγ ↦ f.take_coeffExt_of_lt (Order.add_one_le_iff.mpr hδ) hγ)
  rw [eval_def, htake, ← f.expExt_of_lt hδ]
  exact abs_nfPartialSum_sub_succ_domBy f.expExt_strictAntiOn le_rfl hδ

/-- Minimal-generation simplicity property **(H2)** for a normal form `f`. -/
theorem gen_eval_le (f : NormalForm.{u}) {w : SurrealNumber.{u}}
    (hw : ∀ δ (hδ : δ < f.len),
      |w - (f.take (δ + 1) (Order.add_one_le_iff.mpr hδ)).eval| ≪ expOmega (f.exp ⟨δ, hδ⟩)) :
    gen f.eval ≤ gen w := by
  rw [eval_def]
  refine gen_nfPartialSum_le f.expExt_strictAntiOn le_rfl fun δ hδ ↦ ?_
  have htake : nfPartialSum f.expExt f.coeffExt (δ + 1) =
      (f.take (δ + 1) (Order.add_one_le_iff.mpr hδ)).eval := by
    rw [eval_def, take_len]
    exact nfPartialSum_congr
      (fun γ hγ ↦ (f.take_expExt_of_lt (Order.add_one_le_iff.mpr hδ) hγ).symm)
      (fun γ hγ ↦ (f.take_coeffExt_of_lt (Order.add_one_le_iff.mpr hδ) hγ).symm)
  rw [htake, f.expExt_of_lt hδ]
  exact hw δ hδ

private theorem commensurable_eval_sub_take (f : NormalForm.{u}) {α : Ordinal.{u}}
    (hα : α < f.len) :
    Commensurable (f.eval - (f.take α (le_of_lt hα)).eval) (expOmega (f.exp ⟨α, hα⟩)) := by
  have heq : f.eval - (f.take α (le_of_lt hα)).eval =
      expOmega (f.exp ⟨α, hα⟩) * realToSurreal (f.coeff ⟨α, hα⟩) +
        (f.eval - (f.take (α + 1) (Order.add_one_le_iff.mpr hα)).eval) := by
    rw [f.eval_take_succ hα]; abel
  have hc := commensurable_mul_left (expOmega (f.exp ⟨α, hα⟩))
    (commensurable_realToSurreal.{u} (f.coeff_ne_zero ⟨α, hα⟩))
  rw [mul_one] at hc
  rw [heq]
  exact commensurable_add_of_domBy hc ((domBy_abs_left _ _).mp (f.abs_eval_sub_take_succ_domBy hα))

/-- Uniqueness of Conway normal form (`Conway.tex` lines 844–850): equal evaluations imply
identical normal forms. -/
theorem eq_of_eval_eq {f g : NormalForm.{u}} (h : f.eval = g.eval) : f = g := by
  have hterm : ∀ α : Ordinal.{u}, (α < f.len ↔ α < g.len) ∧
      (∀ (hαf : α < f.len) (hαg : α < g.len),
        f.exp ⟨α, hαf⟩ = g.exp ⟨α, hαg⟩ ∧ f.coeff ⟨α, hαf⟩ = g.coeff ⟨α, hαg⟩) := by
    intro α
    refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦ (α < f.len ↔ α < g.len) ∧
      (∀ (hαf : α < f.len) (hαg : α < g.len),
        f.exp ⟨α, hαf⟩ = g.exp ⟨α, hαg⟩ ∧ f.coeff ⟨α, hαf⟩ = g.coeff ⟨α, hαg⟩)) α ?_
    intro α ih
    have htake : ∀ (hαf : α ≤ f.len) (hαg : α ≤ g.len),
        (f.take α hαf).eval = (g.take α hαg).eval := fun hαf hαg ↦ by
      rw [eval_def, eval_def, take_len, take_len]
      refine nfPartialSum_congr (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
      · rw [f.take_expExt_of_lt hαf hδ, g.take_expExt_of_lt hαg hδ,
          f.expExt_of_lt (lt_of_lt_of_le hδ hαf), g.expExt_of_lt (lt_of_lt_of_le hδ hαg)]
        exact ((ih δ hδ).2 _ _).1
      · rw [f.take_coeffExt_of_lt hαf hδ, g.take_coeffExt_of_lt hαg hδ,
          f.coeffExt_of_lt (lt_of_lt_of_le hδ hαf), g.coeffExt_of_lt (lt_of_lt_of_le hδ hαg)]
        exact ((ih δ hδ).2 _ _).2
    have hlen_imp : ∀ {p q : NormalForm.{u}}, p.eval = q.eval →
        (∀ δ < α, (δ < p.len ↔ δ < q.len) ∧
          (∀ (hδp : δ < p.len) (hδq : δ < q.len),
            p.exp ⟨δ, hδp⟩ = q.exp ⟨δ, hδq⟩ ∧ p.coeff ⟨δ, hδp⟩ = q.coeff ⟨δ, hδq⟩)) →
        (∀ (hαp : α ≤ p.len) (hαq : α ≤ q.len), (p.take α hαp).eval = (q.take α hαq).eval) →
        α < p.len → α < q.len := by
      intro p q hpq ih_pq htake_pq hαp
      by_contra hnq
      have hα_ge : q.len ≤ α := le_of_not_gt hnq
      have hα_le : α ≤ q.len := by
        by_contra! hlt
        exact absurd ((ih_pq q.len hlt).1.mp (hlt.trans hαp)) (lt_irrefl q.len)
      have hlen_q : q.len = α := le_antisymm hα_ge hα_le
      have hev : (p.take α (le_of_lt hαp)).eval = p.eval := by
        rw [htake_pq (le_of_lt hαp) (le_of_eq hlen_q.symm), hpq]
        exact congrArg eval (by subst hlen_q; exact q.take_self)
      have hcomm := p.commensurable_eval_sub_take hαp
      rw [hev, sub_self, commensurable_zero_iff] at hcomm
      exact expOmega_ne_zero _ hcomm
    have hiff : α < f.len ↔ α < g.len :=
      ⟨hlen_imp h ih htake,
       hlen_imp h.symm (fun δ hδ ↦ ⟨(ih δ hδ).1.symm, fun h1 h2 ↦
          ⟨((ih δ hδ).2 h2 h1).1.symm, ((ih δ hδ).2 h2 h1).2.symm⟩⟩)
        (fun h1 h2 ↦ (htake h2 h1).symm)⟩
    refine ⟨hiff, fun hαf hαg ↦ ?_⟩
    have hc : (f.take α (le_of_lt hαf)).eval = (g.take α (le_of_lt hαg)).eval :=
      htake (le_of_lt hαf) (le_of_lt hαg)
    have hcomm_f := f.commensurable_eval_sub_take hαf
    have hcomm_g := g.commensurable_eval_sub_take hαg
    rw [← h, ← hc] at hcomm_g
    have hcc := commensurable_trans (commensurable_symm hcomm_f) hcomm_g
    have hexp : f.exp ⟨α, hαf⟩ = g.exp ⟨α, hαg⟩ := by
      rcases lt_trichotomy (f.exp ⟨α, hαf⟩) (g.exp ⟨α, hαg⟩) with hlt | heq | hgt
      · exact False.elim (not_commensurable_of_domBy (lt_iff_domBy_expOmega.mp hlt) hcc)
      · exact heq
      · exact False.elim (not_commensurable_of_domBy (lt_iff_domBy_expOmega.mp hgt)
          (commensurable_symm hcc))
    refine ⟨hexp, ?_⟩
    have hf_dom : (f.eval - (f.take α (le_of_lt hαf)).eval -
        expOmega (f.exp ⟨α, hαf⟩) * realToSurreal (f.coeff ⟨α, hαf⟩)) ≪
        expOmega (f.exp ⟨α, hαf⟩) := by
      rw [show f.eval - (f.take α (le_of_lt hαf)).eval -
        expOmega (f.exp ⟨α, hαf⟩) * realToSurreal (f.coeff ⟨α, hαf⟩) =
        f.eval - (f.take (α + 1) (Order.add_one_le_iff.mpr hαf)).eval by
        rw [f.eval_take_succ hαf]; abel]
      exact (domBy_abs_left _ _).mp (f.abs_eval_sub_take_succ_domBy hαf)
    have hg_dom : (f.eval - (f.take α (le_of_lt hαf)).eval -
        expOmega (f.exp ⟨α, hαf⟩) * realToSurreal (g.coeff ⟨α, hαg⟩)) ≪
        expOmega (f.exp ⟨α, hαf⟩) := by
      rw [show f.eval - (f.take α (le_of_lt hαf)).eval -
        expOmega (f.exp ⟨α, hαf⟩) * realToSurreal (g.coeff ⟨α, hαg⟩) =
        g.eval - (g.take (α + 1) (Order.add_one_le_iff.mpr hαg)).eval by
        rw [h, hc, hexp, g.eval_take_succ hαg]; abel, hexp]
      exact (domBy_abs_left _ _).mp (g.abs_eval_sub_take_succ_domBy hαg)
    have hmul_dom : (expOmega (f.exp ⟨α, hαf⟩) *
        (realToSurreal (f.coeff ⟨α, hαf⟩) - realToSurreal (g.coeff ⟨α, hαg⟩))) ≪
        expOmega (f.exp ⟨α, hαf⟩) := by
      rw [show expOmega (f.exp ⟨α, hαf⟩) *
        (realToSurreal (f.coeff ⟨α, hαf⟩) - realToSurreal (g.coeff ⟨α, hαg⟩)) =
        (f.eval - (f.take α (le_of_lt hαf)).eval -
          expOmega (f.exp ⟨α, hαf⟩) * realToSurreal (g.coeff ⟨α, hαg⟩)) -
        (f.eval - (f.take α (le_of_lt hαf)).eval -
          expOmega (f.exp ⟨α, hαf⟩) * realToSurreal (f.coeff ⟨α, hαf⟩)) by ring]
      exact domBy_sub hg_dom hf_dom
    have hdiff_dom := domBy_mul_left (inv_ne_zero (expOmega_ne_zero (f.exp ⟨α, hαf⟩))) hmul_dom
    rw [← mul_assoc, inv_mul_cancel₀ (expOmega_ne_zero _), one_mul] at hdiff_dom
    exact eq_of_realToSurreal_sub_domBy_one hdiff_dom
  have hlen : f.len = g.len := le_antisymm
    (by by_contra! hlt; exact absurd ((hterm g.len).1.mp hlt) (lt_irrefl g.len))
    (by by_contra! hlt; exact absurd ((hterm f.len).1.mpr hlt) (lt_irrefl f.len))
  exact ext hlen (fun α hα ↦ ((hterm α).2 hα (hlen ▸ hα)).1)
    (fun α hα ↦ ((hterm α).2 hα (hlen ▸ hα)).2)

end NormalForm

/-! ### 3. Existence and Uniqueness of Conway Normal Form -/

private theorem gen_abs (z : SurrealNumber.{u}) : gen |z| = gen z := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_neg hz, gen_neg]

private noncomputable def greedyY0 (a s : SurrealNumber.{u}) (h0 : a - s ≠ 0) :
    SurrealNumber.{u} :=
  Classical.choose (existsUnique_commensurable_expOmega (abs_pos.mpr h0)).exists

private theorem greedyY0_spec (a s : SurrealNumber.{u}) (h0 : a - s ≠ 0) :
    Commensurable (a - s) (expOmega (greedyY0 a s h0)) ∧
      gen (expOmega (greedyY0 a s h0)) ≤ gen (a - s) := by
  have hs := Classical.choose_spec (existsUnique_commensurable_expOmega (abs_pos.mpr h0)).exists
  rw [greedyY0]
  exact ⟨(commensurable_abs_left _ _).mp hs.1, by simpa only [gen_abs] using hs.2⟩

private theorem greedyR0_bound (a s : SurrealNumber.{u}) (h0 : a - s ≠ 0) :
    |(a - s) * (expOmega (greedyY0 a s h0))⁻¹| ≤
      ((Classical.choose ((commensurable_iff _ _).mp
        (greedyY0_spec a s h0).1).1 : ℕ) : SurrealNumber.{u}) := by
  set N := Classical.choose ((commensurable_iff _ _).mp (greedyY0_spec a s h0).1).1
  have hN := Classical.choose_spec ((commensurable_iff _ _).mp (greedyY0_spec a s h0).1).1
  have hpos : 0 < expOmega (greedyY0 a s h0) := expOmega_pos _
  rw [abs_mul, abs_inv, abs_of_nonneg (le_of_lt hpos)]
  calc
    |a - s| * (expOmega (greedyY0 a s h0))⁻¹
      ≤ ((N : SurrealNumber.{u}) * |expOmega (greedyY0 a s h0)|) *
          (expOmega (greedyY0 a s h0))⁻¹ :=
        mul_le_mul_of_nonneg_right hN (inv_nonneg.mpr (le_of_lt hpos))
    _ = (N : SurrealNumber.{u}) := by
        rw [abs_of_nonneg (le_of_lt hpos), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

private noncomputable def greedyR0 (a s : SurrealNumber.{u}) (h0 : a - s ≠ 0) : ℝ :=
  Classical.choose (existsUnique_real_sub_domBy_one (greedyR0_bound a s h0)).exists

private noncomputable def greedyChoice (a s : SurrealNumber.{u}) (h0 : a - s ≠ 0) :
    SurrealNumber.{u} × ℝ :=
  (greedyY0 a s h0, greedyR0 a s h0)

private theorem greedyChoice_spec (a s : SurrealNumber.{u}) (h0 : a - s ≠ 0) :
    Commensurable (a - s) (expOmega (greedyChoice a s h0).1) ∧
      gen (expOmega (greedyChoice a s h0).1) ≤ gen (a - s) ∧
      (greedyChoice a s h0).2 ≠ 0 ∧
      ((a - s) - expOmega (greedyChoice a s h0).1 *
        realToSurreal (greedyChoice a s h0).2) ≪ expOmega (greedyChoice a s h0).1 := by
  obtain ⟨hcomm, hgen⟩ := greedyY0_spec a s h0
  have hr_dom : ((a - s) * (expOmega (greedyY0 a s h0))⁻¹ -
      realToSurreal (greedyR0 a s h0)) ≪ 1 :=
    Classical.choose_spec (existsUnique_real_sub_domBy_one (greedyR0_bound a s h0)).exists
  have hpos := expOmega_pos (greedyY0 a s h0)
  have hsub_dom : ((a - s) - expOmega (greedyY0 a s h0) *
      realToSurreal (greedyR0 a s h0)) ≪ expOmega (greedyY0 a s h0) := by
    have hmul := domBy_mul_left hpos.ne' hr_dom
    have hid : expOmega (greedyY0 a s h0) *
        ((a - s) * (expOmega (greedyY0 a s h0))⁻¹ - realToSurreal (greedyR0 a s h0)) =
        (a - s) - expOmega (greedyY0 a s h0) * realToSurreal (greedyR0 a s h0) := by
      rw [mul_sub, mul_left_comm, mul_inv_cancel₀ hpos.ne', mul_one]
    rwa [hid, mul_one] at hmul
  have hr_ne : greedyR0 a s h0 ≠ 0 := fun hr0 ↦ by
    rw [hr0, map_zero, mul_zero, sub_zero] at hsub_dom
    exact not_domBy_of_commensurable hcomm hsub_dom
  exact ⟨hcomm, hgen, hr_ne, hsub_dom⟩

private noncomputable def greedyStep (a : SurrealNumber.{u}) (γ : Ordinal.{u})
    (rec : ∀ δ < γ, SurrealNumber.{u} × ℝ) : SurrealNumber.{u} × ℝ := by
  classical
  let s : SurrealNumber.{u} := nfPartialSum
    (fun δ ↦ if h : δ < γ then (rec δ h).1 else 0)
    (fun δ ↦ if h : δ < γ then (rec δ h).2 else 0) γ
  exact if h0 : a - s = 0 then (0, 0) else greedyChoice a s h0

private noncomputable def greedyPair (a : SurrealNumber.{u}) :
    Ordinal.{u} → SurrealNumber.{u} × ℝ := WellFoundedLT.fix (greedyStep a)

private noncomputable def greedyY (a : SurrealNumber.{u}) (γ : Ordinal.{u}) :
    SurrealNumber.{u} := (greedyPair a γ).1

private noncomputable def greedyR (a : SurrealNumber.{u}) (γ : Ordinal.{u}) : ℝ :=
  (greedyPair a γ).2

private noncomputable def greedyS (a : SurrealNumber.{u}) (γ : Ordinal.{u}) :
    SurrealNumber.{u} := nfPartialSum (greedyY a) (greedyR a) γ

private theorem greedyStep_spec (a : SurrealNumber.{u}) (γ : Ordinal.{u})
    (h0 : a - greedyS a γ ≠ 0) :
    Commensurable (a - greedyS a γ) (expOmega (greedyY a γ)) ∧
      gen (expOmega (greedyY a γ)) ≤ gen (a - greedyS a γ) ∧
      greedyR a γ ≠ 0 ∧
      ((a - greedyS a γ) - expOmega (greedyY a γ) * realToSurreal (greedyR a γ)) ≪
        expOmega (greedyY a γ) := by
  classical
  have hpair : greedyPair a γ = greedyStep a γ (fun δ _ ↦ greedyPair a δ) :=
    WellFoundedLT.fix_eq (greedyStep a) γ
  have hstep : greedyStep a γ (fun δ _ ↦ greedyPair a δ) =
      if h : a - greedyS a γ = 0 then (0, 0) else greedyChoice a (greedyS a γ) h := by
    unfold greedyStep
    have hs : nfPartialSum (fun δ ↦ if h : δ < γ then (greedyPair a δ).1 else 0)
        (fun δ ↦ if h : δ < γ then (greedyPair a δ).2 else 0) γ = greedyS a γ :=
      nfPartialSum_congr (fun δ hδ ↦ dite_eq_left hδ) (fun δ hδ ↦ dite_eq_left hδ)
    dsimp only; rw [hs]
  have hval : greedyPair a γ = greedyChoice a (greedyS a γ) h0 := by
    rw [hpair, hstep, dite_eq_right h0]
  rw [greedyY, greedyR, hval]
  exact greedyChoice_spec a (greedyS a γ) h0

private theorem greedyInvariant (a : SurrealNumber.{u}) :
    ∀ γ : Ordinal.{u}, (∀ δ < γ, a - greedyS a δ ≠ 0) →
      StrictAntiOn (greedyY a) (Set.Iio γ) ∧ (∀ δ < γ, greedyR a δ ≠ 0) ∧
      (∀ δ < γ, |a - greedyS a (δ + 1)| ≪ expOmega (greedyY a δ)) ∧
      gen (greedyS a γ) ≤ gen a := by
  intro γ
  refine WellFoundedLT.induction (motive := fun γ : Ordinal.{u} ↦
    (∀ δ < γ, a - greedyS a δ ≠ 0) → StrictAntiOn (greedyY a) (Set.Iio γ) ∧
      (∀ δ < γ, greedyR a δ ≠ 0) ∧
      (∀ δ < γ, |a - greedyS a (δ + 1)| ≪ expOmega (greedyY a δ)) ∧
      gen (greedyS a γ) ≤ gen a) γ ?_
  intro γ ih hne
  have hanti : StrictAntiOn (greedyY a) (Set.Iio γ) := by
    intro δ hδ η hη hδη
    obtain ⟨hanti_η, _, hdom_η, _⟩ := ih η hη fun ξ hξ ↦ hne ξ (hξ.trans hη)
    have hcomm := (greedyStep_spec a η (hne η hη)).1
    have h1 := (domBy_abs_left _ _).mp (hdom_η δ hδη)
    have h2 : (greedyS a η - greedyS a (δ + 1)) ≪ expOmega (greedyY a δ) :=
      (domBy_abs_left _ _).mp
        (abs_nfPartialSum_sub_succ_domBy (r := greedyR a) hanti_η le_rfl hδη)
    have hsub : (a - greedyS a η) ≪ expOmega (greedyY a δ) := by
      rw [show a - greedyS a η = (a - greedyS a (δ + 1)) - (greedyS a η - greedyS a (δ + 1)) by
        abel]
      exact domBy_sub h1 h2
    exact lt_iff_domBy_expOmega.mpr (domBy_of_commensurable_left (commensurable_symm hcomm) hsub)
  have hr_ne : ∀ δ < γ, greedyR a δ ≠ 0 := fun δ hδ ↦
    (greedyStep_spec a δ (hne δ hδ)).2.2.1
  have hrem : ∀ δ < γ, |a - greedyS a (δ + 1)| ≪ expOmega (greedyY a δ) := fun δ hδ ↦ by
    have hs : greedyS a (δ + 1) =
        greedyS a δ + expOmega (greedyY a δ) * realToSurreal (greedyR a δ) :=
      nfPartialSum_succ _ _ δ
    rw [domBy_abs_left, hs, ← sub_sub]
    exact (greedyStep_spec a δ (hne δ hδ)).2.2.2
  exact ⟨hanti, hr_ne, hrem, gen_nfPartialSum_le hanti le_rfl hrem⟩

private theorem greedy_terminates (a : SurrealNumber.{u}) :
    ∃ β : Ordinal.{u}, a - greedyS a β = 0 := by
  by_contra hnone
  push Not at hnone
  have hgen : ∀ γ : Ordinal.{u},
      gen (expOmega (greedyY a γ)) < Ordinal.nadd (gen a) (gen a) + 1 := fun γ ↦ by
    have hinv := greedyInvariant a γ fun δ _ ↦ hnone δ
    exact Order.lt_add_one_iff.mpr (le_trans (greedyStep_spec a γ (hnone γ)).2.1
      (le_trans (gen_sub_le a (greedyS a γ)) (Ordinal.nadd_le_nadd le_rfl hinv.2.2.2)))
  have hanti : ∀ δ η : Ordinal.{u}, δ < η → greedyY a η < greedyY a δ := fun δ η hδη ↦
    (greedyInvariant a (η + 1) fun _ _ ↦ hnone _).1 (hδη.trans (lt_add_one η)) (lt_add_one η) hδη
  let φ : Ordinal.{u} → Total (Ordinal.nadd (gen a) (gen a) + 1) :=
    fun γ ↦ ⟨expOmega (greedyY a γ), hgen γ⟩
  have hφ_inj : Function.Injective φ := fun δ η heq ↦ by
    have hy : greedyY a δ = greedyY a η := expOmega_inj.mp (congrArg Total.val heq)
    rcases lt_trichotomy δ η with hlt | rfl | hgt
    · exact False.elim ((hanti δ η hlt).ne hy.symm)
    · rfl
    · exact False.elim ((hanti η δ hgt).ne hy)
  exact not_small_ordinal.{u, u} (small_of_injective hφ_inj)

/-- Existence and uniqueness of Conway normal form (`Conway.tex` lines 844–850): every surreal
number `a` has a unique representation `a = f.eval` with `f : NormalForm.{u}`. -/
theorem existsUnique_normalForm (a : SurrealNumber.{u}) : ∃! f : NormalForm.{u}, f.eval = a := by
  let S : Set Ordinal.{u} := {β : Ordinal.{u} | a - greedyS a β = 0}
  have hSne : S.Nonempty := greedy_terminates a
  let β : Ordinal.{u} := WellFounded.min Ordinal.lt_wf S hSne
  have hβ0 : a - greedyS a β = 0 := WellFounded.min_mem Ordinal.lt_wf S hSne
  have hne : ∀ δ < β, a - greedyS a δ ≠ 0 := fun δ hδ hmem ↦
    WellFounded.not_lt_min Ordinal.lt_wf S hmem hδ
  obtain ⟨hanti, hr_ne, _, _⟩ := greedyInvariant a β hne
  let f : NormalForm.{u} := {
    len := β
    exp := fun α ↦ greedyY a α.1
    coeff := fun α ↦ greedyR a α.1
    exp_strictAnti := fun α₁ α₂ h ↦ hanti α₁.2 α₂.2 h
    coeff_ne_zero := fun α ↦ hr_ne α.1 α.2 }
  have heval : f.eval = a := by
    rw [NormalForm.eval_def, nfPartialSum_congr (y₂ := greedyY a) (r₂ := greedyR a)
      (fun δ hδ ↦ f.expExt_of_lt hδ) (fun δ hδ ↦ f.coeffExt_of_lt hδ)]
    exact (sub_eq_zero.mp hβ0).symm
  exact ⟨f, heval, fun g hg ↦ NormalForm.eq_of_eval_eq (hg.trans heval.symm)⟩

/-- Canonical Conway normal form of `a : SurrealNumber.{u}`. -/
noncomputable def normalForm (a : SurrealNumber.{u}) : NormalForm.{u} :=
  Classical.choose (existsUnique_normalForm a).exists

@[simp]
theorem eval_normalForm (a : SurrealNumber.{u}) : (normalForm a).eval = a :=
  Classical.choose_spec (existsUnique_normalForm a).exists

@[simp]
theorem normalForm_eval (f : NormalForm.{u}) : normalForm f.eval = f :=
  NormalForm.eq_of_eval_eq (eval_normalForm f.eval)

/-! ### 4. Coincidence with Cantor Normal Form for Ordinals -/

private theorem natCast_toNat_eq_of_lt_omega0 {o : Ordinal.{u}} (ho : o < Ordinal.omega0) :
    (o.card.toNat : Ordinal.{u}) = o := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  rw [Ordinal.card_nat, Cardinal.toNat_natCast]

private theorem toNat_lt_of_lt_natCast {α : Ordinal.{u}} {n : ℕ} (h : α < (n : Ordinal.{u})) :
    α.card.toNat < n :=
  Nat.cast_lt.mp
    (by rw [natCast_toNat_eq_of_lt_omega0 (h.trans (Ordinal.natCast_lt_omega0 n))]; exact h)

private theorem cnf_list_exp_strictAnti {γ : Ordinal.{u}} {i j : ℕ}
    (hi : i < (Ordinal.CNF Ordinal.omega0 γ).length)
    (hj : j < (Ordinal.CNF Ordinal.omega0 γ).length) (hij : i < j) :
    (Ordinal.CNF Ordinal.omega0 γ)[j].1 < (Ordinal.CNF Ordinal.omega0 γ)[i].1 := by
  have hp := List.pairwise_iff_getElem.mp (Ordinal.CNF.sortedGT Ordinal.omega0 γ).pairwise
    i j (by simp [hi]) (by simp [hj]) hij
  simpa only [List.getElem_map] using hp

/-- Base-`ω` Cantor normal form of an ordinal `γ` viewed as a `NormalForm.{u}`
(`Conway.tex` lines 850–851). -/
noncomputable def cantorNormalForm (γ : Ordinal.{u}) : NormalForm.{u} where
  len := ((Ordinal.CNF Ordinal.omega0 γ).length : Ordinal.{u})
  exp α := ordinalToSurreal
    ((Ordinal.CNF Ordinal.omega0 γ)[α.1.card.toNat]'(toNat_lt_of_lt_natCast α.2)).1
  coeff α :=
    (((Ordinal.CNF Ordinal.omega0 γ)[α.1.card.toNat]'(toNat_lt_of_lt_natCast α.2)).2.card.toNat :
      ℝ)
  exp_strictAnti α₁ α₂ hlt := by
    have hidx : α₁.1.card.toNat < α₂.1.card.toNat := by
      refine (Nat.cast_lt (α := Ordinal.{u})).mp ?_
      rw [natCast_toNat_eq_of_lt_omega0 (α₁.2.trans (Ordinal.natCast_lt_omega0 _)),
        natCast_toNat_eq_of_lt_omega0 (α₂.2.trans (Ordinal.natCast_lt_omega0 _))]
      exact hlt
    exact ordinalToSurreal.strictMono (cnf_list_exp_strictAnti (toNat_lt_of_lt_natCast α₁.2)
      (toNat_lt_of_lt_natCast α₂.2) hidx)
  coeff_ne_zero α := by
    let p := (Ordinal.CNF Ordinal.omega0 γ)[α.1.card.toNat]'(toNat_lt_of_lt_natCast α.2)
    have hp : p ∈ Ordinal.CNF Ordinal.omega0 γ := List.getElem_mem _
    have hp_pos : 0 < p.2 := Ordinal.CNF.snd_pos hp
    have hp_lt : p.2 < Ordinal.omega0 := Ordinal.CNF.snd_lt Ordinal.one_lt_omega0 hp
    have hc_pos : 0 < p.2.card.toNat := by
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      have heq := natCast_toNat_eq_of_lt_omega0 hp_lt
      rw [h0, Nat.cast_zero] at heq
      exact hp_pos.ne' heq.symm
    exact Nat.cast_ne_zero.mpr hc_pos.ne'

theorem cantorNormalForm_len (γ : Ordinal.{u}) :
    (cantorNormalForm γ).len = ((Ordinal.CNF Ordinal.omega0 γ).length : Ordinal.{u}) := by
  rfl

theorem cantorNormalForm_exp (γ : Ordinal.{u}) {i : ℕ}
    (hi : i < (Ordinal.CNF Ordinal.omega0 γ).length) :
    (cantorNormalForm γ).exp ⟨(i : Ordinal.{u}),
      by rw [cantorNormalForm_len]; exact (Nat.cast_lt (α := Ordinal.{u})).mpr hi⟩ =
      ordinalToSurreal (Ordinal.CNF Ordinal.omega0 γ)[i].1 := by
  change ordinalToSurreal
    ((Ordinal.CNF Ordinal.omega0 γ)[(i : Ordinal.{u}).card.toNat]'_).1 = _
  simp only [Ordinal.card_nat, Cardinal.toNat_natCast]

theorem cantorNormalForm_coeff (γ : Ordinal.{u}) {i : ℕ}
    (hi : i < (Ordinal.CNF Ordinal.omega0 γ).length) :
    (cantorNormalForm γ).coeff ⟨(i : Ordinal.{u}),
      by rw [cantorNormalForm_len]; exact (Nat.cast_lt (α := Ordinal.{u})).mpr hi⟩ =
      (((Ordinal.CNF Ordinal.omega0 γ)[i].2).card.toNat : ℝ) := by
  change (((Ordinal.CNF Ordinal.omega0 γ)[(i : Ordinal.{u}).card.toNat]'_).2.card.toNat : ℝ) = _
  simp only [Ordinal.card_nat, Cardinal.toNat_natCast]

theorem cantorNormalForm_coeff_eq_cnfCoeff (γ : Ordinal.{u}) {i : ℕ}
    (hi : i < (Ordinal.CNF Ordinal.omega0 γ).length) :
    ((Ordinal.cnfCoeff γ (Ordinal.CNF Ordinal.omega0 γ)[i].1 : ℕ) : ℝ) =
      (cantorNormalForm γ).coeff ⟨(i : Ordinal.{u}),
        by rw [cantorNormalForm_len]; exact (Nat.cast_lt (α := Ordinal.{u})).mpr hi⟩ := by
  rw [cantorNormalForm_coeff γ hi, Ordinal.cnfCoeff_apply]
  have hp : ((Ordinal.CNF Ordinal.omega0 γ)[i].1, (Ordinal.CNF Ordinal.omega0 γ)[i].2) ∈
      Ordinal.CNF Ordinal.omega0 γ := List.getElem_mem _
  rw [Ordinal.CNF.coeff_of_mem_CNF hp]

private theorem nfPartialSum_natCast (y : Ordinal.{u} → SurrealNumber.{u}) (r : Ordinal.{u} → ℝ)
    (n : ℕ) :
    nfPartialSum y r (n : Ordinal.{u}) =
      ∑ i : Fin n, expOmega (y i) * realToSurreal (r i) := by
  induction n with
  | zero => simp [nfPartialSum_zero]
  | succ n ih =>
    rw [Nat.cast_succ, nfPartialSum_succ, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

private theorem cnf_list_foldr_props :
    ∀ l : List (Ordinal.{u} × Ordinal.{u}),
      (l.map Prod.fst).SortedGT → (∀ p ∈ l, 0 < p.2 ∧ p.2 < Ordinal.omega0) →
      (∀ b : Ordinal.{u}, (∀ p ∈ l, p.1 < b) →
        l.foldr (fun p r ↦ Ordinal.omega0 ^ p.1 * p.2 + r) 0 < Ordinal.omega0 ^ b) ∧
      ordinalToSurreal (l.foldr (fun p r ↦ Ordinal.omega0 ^ p.1 * p.2 + r) 0) =
        ∑ i : Fin l.length,
          expOmega (ordinalToSurreal l[i].1) * realToSurreal (l[i].2.card.toNat : ℝ) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨fun b _ ↦ Ordinal.opow_pos b Ordinal.omega0_pos, by simp⟩
  | cons p tl ih =>
    intro hsort hpos
    rw [List.map_cons, List.sortedGT_cons] at hsort
    have htl_lt : ∀ q ∈ tl, q.1 < p.1 := fun q hq ↦ hsort.1 q.1 (List.mem_map_of_mem hq)
    have htl_pos : ∀ q ∈ tl, 0 < q.2 ∧ q.2 < Ordinal.omega0 := fun q hq ↦
      hpos q (List.mem_cons_of_mem p hq)
    obtain ⟨ih_lt, ih_eq⟩ := ih hsort.2 htl_pos
    set tail : Ordinal.{u} := tl.foldr (fun q r ↦ Ordinal.omega0 ^ q.1 * q.2 + r) 0
    have htail_lt : tail < Ordinal.omega0 ^ p.1 := ih_lt p.1 htl_lt
    have hp2_lt : p.2 < Ordinal.omega0 := (hpos p List.mem_cons_self).2
    let n : ℕ := p.2.card.toNat
    have hn_eq : (n : Ordinal.{u}) = p.2 := natCast_toNat_eq_of_lt_omega0 hp2_lt
    have hsupp : ∀ e ∈ (Ordinal.cnfCoeff tail).support, e < p.1 := fun e he ↦
      Ordinal.mem_support_cnfCoeff_lt_of_lt_opow htail_lt he
    have hcnf : Ordinal.omega0 ^ p.1 * p.2 + tail =
        Ordinal.cnfEval (Finsupp.single p.1 n + Ordinal.cnfCoeff tail) := by
      rw [Ordinal.cnfEval_single_add' hsupp, Ordinal.cnfEval_cnfCoeff, hn_eq]
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · rw [List.foldr_cons, hcnf]
      refine Ordinal.cnfEval_lt_opow fun e he ↦ ?_
      rcases Finset.mem_union.mp (Finsupp.support_add he) with he1 | he2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset he1)]
        exact hb p List.mem_cons_self
      · exact (hsupp e he2).trans (hb p List.mem_cons_self)
    · rw [List.foldr_cons, hcnf, Ordinal.cnfEval_add_eq_nadd, Ordinal.cnfEval_single,
        Ordinal.cnfEval_cnfCoeff, ordinalToSurreal_nadd,
        ordinalToSurreal_omega0_opow_mul_natCast, ← expOmega_ordinalToSurreal, ih_eq]
      have hsum := Fin.sum_univ_succ (fun i : Fin (tl.length + 1) ↦
        expOmega (ordinalToSurreal (p :: tl)[i].1) *
          realToSurreal ((p :: tl)[i].2.card.toNat : ℝ))
      change _ = expOmega (ordinalToSurreal p.1) * realToSurreal (n : ℝ) +
        ∑ j : Fin tl.length, expOmega (ordinalToSurreal tl[j].1) *
          realToSurreal (tl[j].2.card.toNat : ℝ) at hsum
      change _ = ∑ i : Fin (tl.length + 1), _
      rw [hsum, map_natCast, mul_comm (n : SurrealNumber.{u}) _]

/-- On ordinals, the Conway normal form evaluation coincides with the base-`ω` Cantor normal form
(`Conway.tex` lines 850–851). -/
theorem ordinalToSurreal_eq_eval_cantorNormalForm (γ : Ordinal.{u}) :
    ordinalToSurreal γ = (cantorNormalForm γ).eval := by
  let L := Ordinal.CNF Ordinal.omega0 γ
  have hsum := nfPartialSum_natCast (cantorNormalForm γ).expExt (cantorNormalForm γ).coeffExt
    L.length
  rw [← cantorNormalForm_len γ, ← NormalForm.eval_def] at hsum
  rw [hsum]
  have hL := (cnf_list_foldr_props L (Ordinal.CNF.sortedGT Ordinal.omega0 γ)
    fun p hp ↦ ⟨Ordinal.CNF.snd_pos hp, Ordinal.CNF.snd_lt Ordinal.one_lt_omega0 hp⟩).2
  rw [Ordinal.CNF.foldr] at hL
  rw [hL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i.1 : Ordinal.{u}) < (cantorNormalForm γ).len := by
    rw [cantorNormalForm_len]; exact (Nat.cast_lt (α := Ordinal.{u})).mpr i.2
  rw [(cantorNormalForm γ).expExt_of_lt hi, (cantorNormalForm γ).coeffExt_of_lt hi,
    cantorNormalForm_exp γ i.2, cantorNormalForm_coeff γ i.2]
  rfl

/-- The Conway normal form of any ordinal `ordinalToSurreal γ` is `cantorNormalForm γ`
(`Conway.tex` lines 850–851). -/
theorem normalForm_ordinalToSurreal (γ : Ordinal.{u}) :
    normalForm (ordinalToSurreal γ) = cantorNormalForm γ := by
  rw [ordinalToSurreal_eq_eval_cantorNormalForm γ, normalForm_eval]

end SurrealNumber

end Papers.arxiv_2101_11790
