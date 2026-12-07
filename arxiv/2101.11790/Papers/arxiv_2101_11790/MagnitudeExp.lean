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
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.SetTheory.Ordinal.Exponential
public import PaperLib.SetTheory.Ordinal.Hessenberg

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Orders of Magnitude, Surreal `ω`-Exponential, and Leading-Term Lemma

This module formalizes the first part of Section 9 (*Forme normale*) of Labib Haddad's
*A propos des nombres de Conway : Lettre à un ami* (`arXiv:2101.11790v2`), covering orders of
magnitude (`Commensurable`, `DomBy` / `≪`), Conway's recursive `ω^a` exponential `expOmega`, its
algebraic and ordinal laws, and the leading-term / oldest-representative lemma. All results are
proved under standard Lean axioms.

## Main declarations

- `SurrealNumber.Commensurable`, `SurrealNumber.DomBy` (`≪`): commensurability equivalence relation
  and strict dominance relation on `SurrealNumber.{u}`, together with `commensurable_equivalence`,
  `commensurable_trichotomy`, and interval convexity `commensurable_of_mem_Icc`.
- `SurrealNumber.expOmega`: Conway's recursive `ω`-exponential `ω^a` defined on `SurrealNumber.{u}`
  by transfinite recursion on `gen a`.
- `SurrealNumber.expOmega_pos`, `SurrealNumber.lt_iff_domBy_expOmega`,
  `SurrealNumber.expOmega_strictMono`: positivity, order-of-magnitude characterization
  `a < b ↔ ω^a ≪ ω^b`, and strict monotonicity of `expOmega`.
- `SurrealNumber.expOmegaName`, `SurrealNumber.expOmegaName_isNameOf`: general name-invariance
  theorem showing `{{0} ∪ ℕ · ω^X | D · ω^Y}` names `ω^a` for any name `{X | Y}` of `a`.
- `SurrealNumber.expOmega_zero`, `SurrealNumber.expOmega_add`, `SurrealNumber.expOmega_neg`,
  `SurrealNumber.expOmega_sub`, `SurrealNumber.expOmega_one`,
  `SurrealNumber.expOmega_ordinalToSurreal`: homomorphism properties and agreement with ordinal
  exponentiation `Ordinal.omega0 ^ α`.
- `SurrealNumber.existsUnique_commensurable_expOmega`,
  `SurrealNumber.gen_expOmega_le_of_commensurable`: unique leading-term exponent `y` for every
  `x > 0`, with `ω^y` having minimal generation in the order-of-magnitude class of `x`.

## Source correspondence

- `Conway.tex` lines 789–799: absolute value, commensurability, dominance `≪`, trichotomy, and
  interval convexity of orders of magnitude.
- `Conway.tex` lines 804–828: recursive definition of `ω^a` and its algebraic and ordinal laws.
- `Conway.tex` lines 836–840: unique commensurable `ω^y` and minimal generation in the class of `x`.
- `Conway.tex` lines 859–861: inequalities for `ω⁻¹ ≪ 1 ≪ ω` relative to `ℕ` and `ℕ⁻¹`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace SurrealNumber

/-! ### Orders of Magnitude (`Conway.tex` lines 789–799) -/

/-- Two Conway numbers `a` and `b` are *commensurable* (have the same order of magnitude) if
`|a| ≤ n * |b|` and `|b| ≤ m * |a|` for some natural numbers `n, m : ℕ` (`Conway.tex` line 795). -/
def Commensurable (a b : SurrealNumber.{u}) : Prop :=
  (∃ n : ℕ, |a| ≤ (n : SurrealNumber.{u}) * |b|) ∧
    (∃ m : ℕ, |b| ≤ (m : SurrealNumber.{u}) * |a|)

/-- Definitional unfolding of `SurrealNumber.Commensurable`. -/
theorem commensurable_def (a b : SurrealNumber.{u}) :
    Commensurable a b =
      ((∃ n : ℕ, |a| ≤ (n : SurrealNumber.{u}) * |b|) ∧
        (∃ m : ℕ, |b| ≤ (m : SurrealNumber.{u}) * |a|)) := by
  rfl

/-- Characterization of `Commensurable a b` in terms of natural multiples of absolute values. -/
theorem commensurable_iff (a b : SurrealNumber.{u}) :
    Commensurable a b ↔
      (∃ n : ℕ, |a| ≤ (n : SurrealNumber.{u}) * |b|) ∧
        (∃ m : ℕ, |b| ≤ (m : SurrealNumber.{u}) * |a|) :=
  Iff.rfl

/-- On nonnegative Conway numbers, commensurability simplifies without absolute values
(`Conway.tex` line 795). -/
theorem commensurable_iff_of_nonneg {a b : SurrealNumber.{u}} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Commensurable a b ↔
      (∃ n : ℕ, a ≤ (n : SurrealNumber.{u}) * b) ∧
        (∃ m : ℕ, b ≤ (m : SurrealNumber.{u}) * a) := by
  rw [commensurable_iff, abs_of_nonneg ha, abs_of_nonneg hb]

/-- `DomBy a b` (`a ≪ b`) holds when `b` has strictly larger order of magnitude than `a`, i.e.,
`n * |a| < |b|` for every `n : ℕ` (`Conway.tex` line 795). -/
def DomBy (a b : SurrealNumber.{u}) : Prop :=
  ∀ n : ℕ, (n : SurrealNumber.{u}) * |a| < |b|

/-- Scoped notation `a ≪ b` for strict dominance of orders of magnitude. -/
scoped infix:50 " ≪ " => DomBy

/-- Definitional unfolding of `SurrealNumber.DomBy`. -/
theorem domBy_def (a b : SurrealNumber.{u}) :
    DomBy a b = (∀ n : ℕ, (n : SurrealNumber.{u}) * |a| < |b|) := by
  rfl

/-- Characterization of `a ≪ b` as `∀ n : ℕ, n * |a| < |b|`. -/
theorem domBy_iff (a b : SurrealNumber.{u}) :
    a ≪ b ↔ ∀ n : ℕ, (n : SurrealNumber.{u}) * |a| < |b| :=
  Iff.rfl

/-- On nonnegative Conway numbers, `a ≪ b` simplifies to `∀ n : ℕ, (n : SurrealNumber.{u}) * a < b`
(`Conway.tex` line 795). -/
theorem domBy_iff_of_nonneg {a b : SurrealNumber.{u}} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≪ b ↔ ∀ n : ℕ, (n : SurrealNumber.{u}) * a < b := by
  rw [domBy_iff, abs_of_nonneg ha, abs_of_nonneg hb]

@[simp]
theorem commensurable_abs_left (a b : SurrealNumber.{u}) :
    Commensurable |a| b ↔ Commensurable a b := by
  simp [Commensurable]

@[simp]
theorem commensurable_abs_right (a b : SurrealNumber.{u}) :
    Commensurable a |b| ↔ Commensurable a b := by
  simp [Commensurable]

@[simp]
theorem domBy_abs_left (a b : SurrealNumber.{u}) : |a| ≪ b ↔ a ≪ b := by
  simp [DomBy]

@[simp]
theorem domBy_abs_right (a b : SurrealNumber.{u}) : a ≪ |b| ↔ a ≪ b := by
  simp [DomBy]

/-- Commensurability is an equivalence relation on `SurrealNumber.{u}` (`Conway.tex` line 795). -/
theorem commensurable_equivalence :
    Equivalence (Commensurable : SurrealNumber.{u} → SurrealNumber.{u} → Prop) where
  refl a := ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
  symm h := ⟨h.2, h.1⟩
  trans {a b c} hab hbc := by
    obtain ⟨⟨n₁, hn₁⟩, ⟨m₁, hm₁⟩⟩ := hab
    obtain ⟨⟨n₂, hn₂⟩, ⟨m₂, hm₂⟩⟩ := hbc
    refine ⟨⟨n₁ * n₂, ?_⟩, ⟨m₂ * m₁, ?_⟩⟩
    · calc
        |a| ≤ (n₁ : SurrealNumber.{u}) * |b| := hn₁
        _ ≤ (n₁ : SurrealNumber.{u}) * ((n₂ : SurrealNumber.{u}) * |c|) :=
            mul_le_mul_of_nonneg_left hn₂ (Nat.cast_nonneg n₁)
        _ = ((n₁ * n₂ : ℕ) : SurrealNumber.{u}) * |c| := by rw [Nat.cast_mul, mul_assoc]
    · calc
        |c| ≤ (m₂ : SurrealNumber.{u}) * |b| := hm₂
        _ ≤ (m₂ : SurrealNumber.{u}) * ((m₁ : SurrealNumber.{u}) * |a|) :=
            mul_le_mul_of_nonneg_left hm₁ (Nat.cast_nonneg m₂)
        _ = ((m₂ * m₁ : ℕ) : SurrealNumber.{u}) * |a| := by rw [Nat.cast_mul, mul_assoc]

theorem commensurable_refl (a : SurrealNumber.{u}) : Commensurable a a :=
  commensurable_equivalence.refl a

theorem commensurable_symm {a b : SurrealNumber.{u}} (h : Commensurable a b) :
    Commensurable b a :=
  commensurable_equivalence.symm h

theorem commensurable_trans {a b c : SurrealNumber.{u}} (hab : Commensurable a b)
    (hbc : Commensurable b c) : Commensurable a c :=
  commensurable_equivalence.trans hab hbc

theorem domBy_pos_right {a b : SurrealNumber.{u}} (h : a ≪ b) : 0 < |b| := by
  simpa using h 0

theorem not_domBy_zero (a : SurrealNumber.{u}) : ¬ (a ≪ 0) := by
  intro h
  simpa using domBy_pos_right h

@[simp]
theorem zero_domBy_iff {a : SurrealNumber.{u}} :
    (0 : SurrealNumber.{u}) ≪ a ↔ a ≠ 0 := by
  simp [DomBy, abs_pos]

@[simp]
theorem commensurable_zero_iff {a : SurrealNumber.{u}} :
    Commensurable (0 : SurrealNumber.{u}) a ↔ a = 0 := by
  constructor
  · rintro ⟨_, ⟨m, hm⟩⟩
    rw [abs_zero, mul_zero] at hm
    exact abs_eq_zero.mp (le_antisymm hm (abs_nonneg a))
  · rintro rfl
    exact commensurable_refl 0

theorem domBy_irrefl (a : SurrealNumber.{u}) : ¬ (a ≪ a) := by
  intro h
  have h1 := h 1
  simp only [Nat.cast_one, one_mul] at h1
  exact lt_irrefl |a| h1

theorem domBy_asymm {a b : SurrealNumber.{u}} (h : a ≪ b) : ¬ (b ≪ a) := by
  intro hba
  have h1 := h 1
  have h2 := hba 1
  simp only [Nat.cast_one, one_mul] at h1 h2
  exact lt_asymm h1 h2

theorem domBy_trans {a b c : SurrealNumber.{u}} (hab : a ≪ b) (hbc : b ≪ c) : a ≪ c := by
  intro n
  have h1 : (n : SurrealNumber.{u}) * |a| < |b| := hab n
  have h2 : (1 : SurrealNumber.{u}) * |b| < |c| := by simpa using hbc 1
  rw [one_mul] at h2
  exact lt_trans h1 h2

theorem domBy_of_commensurable_left {a b c : SurrealNumber.{u}} (hab : Commensurable a b)
    (hbc : b ≪ c) : a ≪ c := by
  obtain ⟨⟨m, hm⟩, _⟩ := hab
  intro n
  calc
    (n : SurrealNumber.{u}) * |a| ≤ (n : SurrealNumber.{u}) * ((m : SurrealNumber.{u}) * |b|) :=
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
    _ = ((n * m : ℕ) : SurrealNumber.{u}) * |b| := by rw [Nat.cast_mul, mul_assoc]
    _ < |c| := hbc (n * m)

theorem domBy_of_commensurable_right {a b c : SurrealNumber.{u}} (hab : a ≪ b)
    (hbc : Commensurable b c) : a ≪ c := by
  obtain ⟨⟨m, hm⟩, _⟩ := hbc
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero, zero_mul] at hm
    have hb0 : |b| = 0 := le_antisymm hm (abs_nonneg b)
    have h0 := domBy_pos_right hab
    rw [hb0] at h0
    exact False.elim (lt_irrefl 0 h0)
  · have hm_pos : (0 : SurrealNumber.{u}) < (m : SurrealNumber.{u}) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    intro n
    have hlt : ((m * n : ℕ) : SurrealNumber.{u}) * |a| < |b| := hab (m * n)
    have hlt' : (m : SurrealNumber.{u}) * ((n : SurrealNumber.{u}) * |a|) <
        (m : SurrealNumber.{u}) * |c| := by
      calc
        (m : SurrealNumber.{u}) * ((n : SurrealNumber.{u}) * |a|) =
            ((m * n : ℕ) : SurrealNumber.{u}) * |a| := by rw [Nat.cast_mul, mul_assoc]
        _ < |b| := hlt
        _ ≤ (m : SurrealNumber.{u}) * |c| := hm
    exact lt_of_mul_lt_mul_left hlt' (le_of_lt hm_pos)

theorem not_commensurable_of_domBy {a b : SurrealNumber.{u}} (h : a ≪ b) :
    ¬ Commensurable a b := by
  rintro ⟨_, ⟨m, hm⟩⟩
  exact not_lt_of_ge hm (h m)

theorem not_domBy_of_commensurable {a b : SurrealNumber.{u}} (h : Commensurable a b) :
    ¬ (a ≪ b) :=
  fun hdom ↦ not_commensurable_of_domBy hdom h

/-- Trichotomy for orders of magnitude (`Conway.tex` line 795): for any `a, b`, exactly one of
`a ≪ b`, `b ≪ a`, or `Commensurable a b` holds. -/
theorem commensurable_trichotomy (a b : SurrealNumber.{u}) :
    (a ≪ b ∨ b ≪ a ∨ Commensurable a b) ∧
      ¬ (a ≪ b ∧ b ≪ a) ∧
      ¬ (a ≪ b ∧ Commensurable a b) ∧
      ¬ (b ≪ a ∧ Commensurable a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hab : a ≪ b
    · exact Or.inl hab
    · by_cases hba : b ≪ a
      · exact Or.inr (Or.inl hba)
      · right; right
        rw [domBy_iff] at hab hba
        push Not at hab hba
        exact ⟨hba, hab⟩
  · rintro ⟨hab, hba⟩
    exact domBy_asymm hab hba
  · rintro ⟨hab, hc⟩
    exact not_commensurable_of_domBy hab hc
  · rintro ⟨hba, hc⟩
    exact not_commensurable_of_domBy hba (commensurable_symm hc)

/-- Convexity of orders of magnitude (`Conway.tex` line 799): if `0 ≤ a ≤ b` and `a` is
commensurable with `b`, then every `z ∈ [a, b]` is commensurable with `a`. -/
theorem commensurable_of_mem_Icc {a b z : SurrealNumber.{u}} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : Commensurable a b) (hz : z ∈ closedInterval a b) : Commensurable a z := by
  obtain ⟨haz, hzb⟩ := mem_closedInterval_iff.mp hz
  have hz0 : 0 ≤ z := le_trans ha haz
  have hb0 : 0 ≤ b := le_trans ha hab
  rw [commensurable_iff_of_nonneg ha hz0]
  rw [commensurable_iff_of_nonneg ha hb0] at hc
  refine ⟨⟨1, by simpa only [Nat.cast_one, one_mul] using haz⟩, ?_⟩
  obtain ⟨_, ⟨m, hm⟩⟩ := hc
  exact ⟨m, le_trans hzb hm⟩

theorem commensurable_mul_left (c : SurrealNumber.{u}) {a b : SurrealNumber.{u}}
    (h : Commensurable a b) : Commensurable (c * a) (c * b) := by
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := h
  refine ⟨⟨n, ?_⟩, ⟨m, ?_⟩⟩
  · calc
      |c * a| = |c| * |a| := abs_mul c a
      _ ≤ |c| * ((n : SurrealNumber.{u}) * |b|) := mul_le_mul_of_nonneg_left hn (abs_nonneg c)
      _ = (n : SurrealNumber.{u}) * |c * b| := by rw [abs_mul, mul_left_comm]
  · calc
      |c * b| = |c| * |b| := abs_mul c b
      _ ≤ |c| * ((m : SurrealNumber.{u}) * |a|) := mul_le_mul_of_nonneg_left hm (abs_nonneg c)
      _ = (m : SurrealNumber.{u}) * |c * a| := by rw [abs_mul, mul_left_comm]

theorem domBy_mul_left {c a b : SurrealNumber.{u}} (hc : c ≠ 0) (h : a ≪ b) :
    c * a ≪ c * b := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  intro n
  calc
    (n : SurrealNumber.{u}) * |c * a| = |c| * ((n : SurrealNumber.{u}) * |a|) := by
        rw [abs_mul, mul_left_comm]
    _ < |c| * |b| := mul_lt_mul_of_pos_left (h n) hc_pos
    _ = |c * b| := (abs_mul c b).symm

/-! ### Conway's `ω^a` Exponential (`Conway.tex` lines 804–828) -/

private theorem small_natCast_univ : Small.{u} ℕ :=
  small_of_injective (ULift.up_injective : Function.Injective (ULift.up : ℕ → ULift.{u} ℕ))

private noncomputable def expRecStep (a : SurrealNumber.{u})
    (rec : ∀ x : SurrealNumber.{u}, gen x < gen a → SurrealNumber.{u}) :
    SurrealNumber.{u} :=
  let _ : Small.{u} ℕ := small_natCast_univ.{u}
  let _ : Small.{u} (leftSet a) := small_of_injective Subtype.val_injective
  let _ : Small.{u} (rightSet a) := small_of_injective Subtype.val_injective
  let E : Set SurrealNumber.{u} :=
    {0} ∪ Set.range (fun q : ℕ × leftSet a ↦
      (q.1 : SurrealNumber.{u}) * rec q.2.1.val q.2.1.gen_lt)
  let F : Set SurrealNumber.{u} :=
    Set.range (fun q : ℕ × rightSet a ↦
      (two⁻¹ : SurrealNumber.{u}) ^ q.1 * rec q.2.1.val q.2.1.gen_lt)
  have _ : Small.{u} (Set.range (fun q : ℕ × leftSet a ↦
      (q.1 : SurrealNumber.{u}) * rec q.2.1.val q.2.1.gen_lt)) := small_range _
  have _ : Small.{u} ({0} : Set SurrealNumber.{u}) := small_single 0
  have hE : Small.{u} E := inferInstance
  have hF : Small.{u} F := small_range _
  by
    classical
    exact if h : SetLtSet E F then @mediator E F hE hF h else 1

private abbrev expRel : SurrealNumber.{u} → SurrealNumber.{u} → Prop :=
  InvImage (· < ·) gen

private theorem expRel_wf : WellFounded (expRel.{u}) :=
  InvImage.wf gen Ordinal.lt_wf

/-- Conway's surreal `ω`-exponential `expOmega a` (`ω^a`), defined recursively on `gen a` via the
cut `{{0} ∪ ℕ · ω^X | D · ω^Y}` (`Conway.tex` lines 804–809). -/
noncomputable def expOmega : SurrealNumber.{u} → SurrealNumber.{u} :=
  WellFounded.fix expRel_wf expRecStep

private noncomputable def expL (a : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {0} ∪ Set.range (fun q : ℕ × leftSet a ↦ (q.1 : SurrealNumber.{u}) * expOmega q.2.1.val)

private noncomputable def expR (a : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  Set.range (fun q : ℕ × rightSet a ↦ (two⁻¹ : SurrealNumber.{u}) ^ q.1 * expOmega q.2.1.val)

private instance small_expL (a : SurrealNumber.{u}) : Small.{u} (expL a) := by
  unfold expL
  have _ : Small.{u} ℕ := small_natCast_univ.{u}
  have _ : Small.{u} (leftSet a) := small_of_injective Subtype.val_injective
  have _ := small_range (fun q : ℕ × leftSet a ↦ (q.1 : SurrealNumber.{u}) * expOmega q.2.1.val)
  have _ := small_single (0 : SurrealNumber.{u})
  infer_instance

private instance small_expR (a : SurrealNumber.{u}) : Small.{u} (expR a) := by
  unfold expR
  have _ : Small.{u} ℕ := small_natCast_univ.{u}
  have _ : Small.{u} (rightSet a) := small_of_injective Subtype.val_injective
  exact small_range _

private theorem mem_expL_iff {a z : SurrealNumber.{u}} :
    z ∈ expL a ↔
      z = 0 ∨ ∃ n : ℕ, ∃ t ∈ leftSet a, (n : SurrealNumber.{u}) * expOmega t.val = z := by
  simp only [expL, Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Prod.exists,
    Subtype.exists]
  exact ⟨Or.rec Or.inl (fun ⟨n, t, ht, h⟩ ↦ Or.inr ⟨n, t, ht, h⟩),
    Or.rec Or.inl (fun ⟨n, t, ht, h⟩ ↦ Or.inr ⟨n, t, ht, h⟩)⟩

private theorem mem_expR_iff {a z : SurrealNumber.{u}} :
    z ∈ expR a ↔
      ∃ k : ℕ, ∃ t ∈ rightSet a, (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega t.val = z := by
  simp only [expR, Set.mem_range, Prod.exists, Subtype.exists]
  exact ⟨fun ⟨k, t, ht, h⟩ ↦ ⟨k, t, ht, h⟩, fun ⟨k, t, ht, h⟩ ↦ ⟨k, t, ht, h⟩⟩

private theorem expOmega_eq_mediator (a : SurrealNumber.{u}) (h : SetLtSet (expL a) (expR a)) :
    expOmega a = mediator (expL a) (expR a) h := by
  classical
  rw [expOmega, WellFounded.fix_eq]
  change (if h' : SetLtSet (expL a) (expR a) then
    @mediator (expL a) (expR a) (small_expL a) (small_expR a) h' else 1) = _
  rw [dite_eq_left h]

private theorem two_eq_natCast : (two : SurrealNumber.{u}) = ((2 : ℕ) : SurrealNumber.{u}) := by
  rw [Nat.cast_ofNat, ← one_add_one_eq_two, one_add_one]

private theorem inv_two_pos : (0 : SurrealNumber.{u}) < two⁻¹ := by
  rw [inv_two]
  exact zero_lt_half

private theorem inv_two_pow_pos (k : ℕ) :
    (0 : SurrealNumber.{u}) < (two⁻¹ : SurrealNumber.{u}) ^ k :=
  pow_pos inv_two_pos k

private theorem two_pow_natCast_pos (k : ℕ) :
    (0 : SurrealNumber.{u}) < ((2 ^ k : ℕ) : SurrealNumber.{u}) :=
  Nat.cast_pos.mpr (pow_pos (by decide : 0 < 2) k)

private theorem inv_two_pow_eq (k : ℕ) :
    (two⁻¹ : SurrealNumber.{u}) ^ k = (((2 ^ k : ℕ) : SurrealNumber.{u}))⁻¹ := by
  rw [two_eq_natCast, inv_pow, ← Nat.cast_pow]

private theorem lt_inv_two_pow_mul_iff {x y : SurrealNumber.{u}} (k : ℕ) :
    x < (two⁻¹ : SurrealNumber.{u}) ^ k * y ↔ ((2 ^ k : ℕ) : SurrealNumber.{u}) * x < y := by
  rw [inv_two_pow_eq]
  have hpos := two_pow_natCast_pos.{u} k
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hpos
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_left h (inv_pos.mpr hpos)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h1

private theorem exp_mutual_aux :
    ∀ α : Ordinal.{u},
      (∀ a : SurrealNumber.{u}, gen a = α → SetLtSet (expL a) (expR a) ∧ 0 < expOmega a) ∧
      (∀ a b : SurrealNumber.{u}, max (gen a) (gen b) = α → a < b → expOmega a ≪ expOmega b) := by
  intro α
  refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦
    (∀ a : SurrealNumber.{u}, gen a = α → SetLtSet (expL a) (expR a) ∧ 0 < expOmega a) ∧
    (∀ a b : SurrealNumber.{u}, max (gen a) (gen b) = α → a < b → expOmega a ≪ expOmega b)) α ?_
  intro α ih
  have ih_pos : ∀ z : SurrealNumber.{u}, gen z < α → 0 < expOmega z := fun z hz ↦
    ((ih (gen z) hz).1 z rfl).2
  have ih_dom : ∀ u v : SurrealNumber.{u}, max (gen u) (gen v) < α → u < v →
      expOmega u ≪ expOmega v := fun u v huv hlt ↦
    (ih (max (gen u) (gen v)) huv).2 u v rfl hlt
  have hstep1 : ∀ a : SurrealNumber.{u}, gen a = α →
      SetLtSet (expL a) (expR a) ∧ 0 < expOmega a := by
    intro a ha
    have hlt_set : SetLtSet (expL a) (expR a) := by
      rw [setLtSet_def]
      intro l hl r hr
      rw [mem_expR_iff] at hr
      obtain ⟨k, v, hv, rfl⟩ := hr
      have hv_gen : gen v.val < α := ha ▸ v.gen_lt
      have hv_pos : 0 < expOmega v.val := ih_pos v.val hv_gen
      rw [mem_expL_iff] at hl
      rcases hl with rfl | ⟨n, u, hu, rfl⟩
      · exact SurrealNumber.mul_pos (inv_two_pow_pos k) hv_pos
      · have hu_gen : gen u.val < α := ha ▸ u.gen_lt
        have hu_pos : 0 < expOmega u.val := ih_pos u.val hu_gen
        have huv : u.val < v.val :=
          lt_of_le_of_lt (mem_leftSet_iff.mp hu) (mem_rightSet_iff.mp hv)
        have hdom := ih_dom u.val v.val (max_lt hu_gen hv_gen) huv
        rw [domBy_iff_of_nonneg (le_of_lt hu_pos) (le_of_lt hv_pos)] at hdom
        rw [lt_inv_two_pow_mul_iff, ← mul_assoc, ← Nat.cast_mul]
        exact hdom (2 ^ k * n)
    have ha_int : expOmega a ∈ setOpenInterval (expL a) (expR a) := by
      rw [expOmega_eq_mediator a hlt_set]
      exact mediator_mem_setOpenInterval hlt_set
    have ha_int' := mem_setOpenInterval_iff.mp ha_int
    rw [setLtEl_def] at ha_int'
    exact ⟨hlt_set, ha_int'.1 0 (mem_expL_iff.mpr (Or.inl rfl))⟩
  have h_all_pos : ∀ z : SurrealNumber.{u}, gen z ≤ α → 0 < expOmega z := fun z hz ↦
    (lt_or_eq_of_le hz).elim (ih_pos z) (fun h ↦ (hstep1 z h).2)
  have h_all_int : ∀ z : SurrealNumber.{u}, gen z ≤ α →
      expOmega z ∈ setOpenInterval (expL z) (expR z) := by
    intro z hz
    have hlt_set : SetLtSet (expL z) (expR z) :=
      (lt_or_eq_of_le hz).elim (fun h ↦ ((ih (gen z) h).1 z rfl).1) (fun h ↦ (hstep1 z h).1)
    rw [expOmega_eq_mediator z hlt_set]
    exact mediator_mem_setOpenInterval hlt_set
  refine ⟨hstep1, ?_⟩
  intro a b hab hlt
  have ha_le : gen a ≤ α := hab ▸ le_max_left _ _
  have hb_le : gen b ≤ α := hab ▸ le_max_right _ _
  have hlt_left : ∀ {u v : SurrealNumber.{u}}, gen u < gen v → gen v ≤ α → u < v →
      expOmega u ≪ expOmega v := by
    intro u v hguv hgv huv
    have hu_pos : 0 < expOmega u := h_all_pos u (le_trans (le_of_lt hguv) hgv)
    have hv_pos : 0 < expOmega v := h_all_pos v hgv
    have hv_int := (mem_setOpenInterval_iff.mp (h_all_int v hgv)).1
    rw [setLtEl_def] at hv_int
    rw [domBy_iff_of_nonneg (le_of_lt hu_pos) (le_of_lt hv_pos)]
    intro n
    have hmem : ((n + 1 : ℕ) : SurrealNumber.{u}) * expOmega u ∈ expL v :=
      mem_expL_iff.mpr (Or.inr ⟨n + 1, ⟨u, hguv⟩, mem_leftSet_iff.mpr (le_of_lt huv), rfl⟩)
    exact lt_trans (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hu_pos)
      (hv_int _ hmem)
  have hlt_right : ∀ {u v : SurrealNumber.{u}}, gen v < gen u → gen u ≤ α → u < v →
      expOmega u ≪ expOmega v := by
    intro u v hgvu hgu huv
    have hu_pos : 0 < expOmega u := h_all_pos u hgu
    have hv_pos : 0 < expOmega v := h_all_pos v (le_trans (le_of_lt hgvu) hgu)
    have hu_int := (mem_setOpenInterval_iff.mp (h_all_int u hgu)).2
    rw [elLtSet_def] at hu_int
    rw [domBy_iff_of_nonneg (le_of_lt hu_pos) (le_of_lt hv_pos)]
    intro n
    have hmem : (two⁻¹ : SurrealNumber.{u}) ^ n * expOmega v ∈ expR u :=
      mem_expR_iff.mpr ⟨n, ⟨v, hgvu⟩, mem_rightSet_iff.mpr huv, rfl⟩
    have hlt1 := hu_int _ hmem
    rw [lt_inv_two_pow_mul_iff] at hlt1
    exact lt_trans (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr Nat.lt_two_pow_self) hu_pos) hlt1
  rcases lt_trichotomy (gen a) (gen b) with hgab | hgab | hgba
  · exact hlt_left hgab hb_le hlt
  · obtain ⟨z, hzg, haz, hzb⟩ := exists_older_between hgab hlt
    exact domBy_trans (hlt_right hzg ha_le haz) (hlt_left (hgab ▸ hzg) hb_le hzb)
  · exact hlt_right hgba ha_le hlt

private theorem setLtSet_exp (a : SurrealNumber.{u}) : SetLtSet (expL a) (expR a) :=
  (exp_mutual_aux (gen a)).1 a rfl |>.1

/-- `ω^a > 0` for every Conway number `a` (`Conway.tex` line 812). -/
theorem expOmega_pos (a : SurrealNumber.{u}) : 0 < expOmega a :=
  (exp_mutual_aux (gen a)).1 a rfl |>.2

theorem expOmega_ne_zero (a : SurrealNumber.{u}) : expOmega a ≠ 0 :=
  (expOmega_pos a).ne'

theorem expOmega_nonneg (a : SurrealNumber.{u}) : 0 ≤ expOmega a :=
  le_of_lt (expOmega_pos a)

private theorem expOmega_mem_interval (a : SurrealNumber.{u}) :
    expOmega a ∈ setOpenInterval (expL a) (expR a) := by
  rw [expOmega_eq_mediator a (setLtSet_exp a)]
  exact mediator_mem_setOpenInterval (setLtSet_exp a)

private theorem domBy_expOmega_of_lt {a b : SurrealNumber.{u}} (h : a < b) :
    expOmega a ≪ expOmega b :=
  (exp_mutual_aux (max (gen a) (gen b))).2 a b rfl h

/-- Strict monotonicity of `expOmega`: `a < b → ω^a < ω^b`. -/
theorem expOmega_strictMono : StrictMono (expOmega : SurrealNumber.{u} → SurrealNumber.{u}) := by
  intro a b h
  have hdom := domBy_expOmega_of_lt h 1
  rwa [Nat.cast_one, one_mul, abs_of_nonneg (expOmega_nonneg a),
    abs_of_nonneg (expOmega_nonneg b)] at hdom

theorem expOmega_lt_expOmega {a b : SurrealNumber.{u}} : expOmega a < expOmega b ↔ a < b :=
  expOmega_strictMono.lt_iff_lt

theorem expOmega_le_expOmega {a b : SurrealNumber.{u}} : expOmega a ≤ expOmega b ↔ a ≤ b :=
  expOmega_strictMono.le_iff_le

theorem expOmega_inj {a b : SurrealNumber.{u}} : expOmega a = expOmega b ↔ a = b :=
  expOmega_strictMono.injective.eq_iff

/-- Order-of-magnitude characterization of `expOmega` (`Conway.tex` line 820):
`a < b ↔ ω^a ≪ ω^b`. -/
theorem lt_iff_domBy_expOmega {a b : SurrealNumber.{u}} : a < b ↔ expOmega a ≪ expOmega b := by
  refine ⟨domBy_expOmega_of_lt, fun h ↦ ?_⟩
  have h1 := h 1
  rw [Nat.cast_one, one_mul, abs_of_nonneg (expOmega_nonneg a),
    abs_of_nonneg (expOmega_nonneg b)] at h1
  exact expOmega_lt_expOmega.mp h1

/-! ### General Exponential Name and Algebraic Laws (`Conway.tex` lines 805–820) -/

/-- Left set `{0} ∪ ℕ · ω^X` of the exponential name associated to `{X | Y}`
(`Conway.tex` line 807). -/
noncomputable def expOmegaNameLeft (X : Set SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {0} ∪ {z | ∃ n : ℕ, ∃ x ∈ X, (n : SurrealNumber.{u}) * expOmega x = z}

/-- Right set `D · ω^Y` of the exponential name associated to `{X | Y}`
(`Conway.tex` line 807). -/
noncomputable def expOmegaNameRight (Y : Set SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {z | ∃ k : ℕ, ∃ y ∈ Y, (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega y = z}

theorem expOmegaNameLeft_def (X : Set SurrealNumber.{u}) :
    expOmegaNameLeft X =
      {0} ∪ {z | ∃ n : ℕ, ∃ x ∈ X, (n : SurrealNumber.{u}) * expOmega x = z} := by
  rfl

theorem expOmegaNameRight_def (Y : Set SurrealNumber.{u}) :
    expOmegaNameRight Y =
      {z | ∃ k : ℕ, ∃ y ∈ Y, (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega y = z} := by
  rfl

@[simp]
theorem mem_expOmegaNameLeft_iff {X : Set SurrealNumber.{u}} {z : SurrealNumber.{u}} :
    z ∈ expOmegaNameLeft X ↔
      z = 0 ∨ ∃ n : ℕ, ∃ x ∈ X, (n : SurrealNumber.{u}) * expOmega x = z :=
  Iff.rfl

@[simp]
theorem mem_expOmegaNameRight_iff {Y : Set SurrealNumber.{u}} {z : SurrealNumber.{u}} :
    z ∈ expOmegaNameRight Y ↔
      ∃ k : ℕ, ∃ y ∈ Y, (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega y = z :=
  Iff.rfl

private instance small_expOmegaNameLeft (X : Set SurrealNumber.{u}) [Small.{u} X] :
    Small.{u} (expOmegaNameLeft X) := by
  unfold expOmegaNameLeft
  have _ : Small.{u} ℕ := small_natCast_univ.{u}
  have _ : Small.{u} (Set.univ : Set ℕ) := inferInstance
  have _ := small_image2 (fun (n : ℕ) (x : SurrealNumber.{u}) ↦
    (n : SurrealNumber.{u}) * expOmega x) Set.univ X
  have h1 : {z | ∃ n : ℕ, ∃ x ∈ X, (n : SurrealNumber.{u}) * expOmega x = z} =
      Set.image2 (fun (n : ℕ) (x : SurrealNumber.{u}) ↦ (n : SurrealNumber.{u}) * expOmega x)
        Set.univ X := by
    ext z; simp
  have _ := small_single (0 : SurrealNumber.{u})
  rw [h1]
  infer_instance

private instance small_expOmegaNameRight (Y : Set SurrealNumber.{u}) [Small.{u} Y] :
    Small.{u} (expOmegaNameRight Y) := by
  unfold expOmegaNameRight
  have _ : Small.{u} ℕ := small_natCast_univ.{u}
  have _ : Small.{u} (Set.univ : Set ℕ) := inferInstance
  have h1 : {z | ∃ k : ℕ, ∃ y ∈ Y, (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega y = z} =
      Set.image2 (fun (k : ℕ) (y : SurrealNumber.{u}) ↦
        (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega y) Set.univ Y := by
    ext z; simp
  rw [h1]
  exact small_image2 _ Set.univ Y

/-- Exponential name `{{0} ∪ ℕ · ω^X | D · ω^Y}` formed from a name `n = {X | Y}`
(`Conway.tex` lines 807–809). -/
noncomputable def expOmegaName (n : Name.{u}) : Name.{u} where
  left := expOmegaNameLeft n.left
  right := expOmegaNameRight n.right
  small_left := by have := n.small_left; infer_instance
  small_right := by have := n.small_right; infer_instance
  lt := by
    rw [setLtSet_def]
    rintro l (rfl | ⟨m, x, hx, rfl⟩) r ⟨k, y, hy, rfl⟩
    · exact SurrealNumber.mul_pos (inv_two_pow_pos k) (expOmega_pos y)
    · have hdom := lt_iff_domBy_expOmega.mp (setLtSet_def.mp n.lt x hx y hy)
      rw [domBy_iff_of_nonneg (expOmega_nonneg x) (expOmega_nonneg y)] at hdom
      rw [lt_inv_two_pow_mul_iff, ← mul_assoc, ← Nat.cast_mul]
      exact hdom (2 ^ k * m)

@[simp]
theorem expOmegaName_left (n : Name.{u}) :
    (expOmegaName n).left = expOmegaNameLeft n.left := by
  rfl

@[simp]
theorem expOmegaName_right (n : Name.{u}) :
    (expOmegaName n).right = expOmegaNameRight n.right := by
  rfl

/-- General name-invariance theorem for `expOmega`: for any name `n = {X | Y}` of `a`,
`{{0} ∪ ℕ · ω^X | D · ω^Y}` is a name of `ω^a` (`Conway.tex` lines 807–809). -/
theorem expOmegaName_isNameOf (n : Name.{u}) {a : SurrealNumber.{u}} (hn : n.IsNameOf a) :
    (expOmegaName n).IsNameOf (expOmega a) := by
  obtain ⟨ha_int, hL_wit, hR_wit⟩ := (isNameOf_iff_witness n a).mp hn
  have ha' := mem_setOpenInterval_iff.mp ha_int
  rw [setLtEl_def, elLtSet_def] at ha'
  have hint_exp : (⟨expL a, expR a, small_expL a, small_expR a, setLtSet_exp a⟩ :
      Name.{u}).IsNameOf (expOmega a) := by
    rw [Name.isNameOf_iff, Name.val_def]
    exact (expOmega_eq_mediator a (setLtSet_exp a)).symm
  obtain ⟨_, hL_exp, hR_exp⟩ := (isNameOf_iff_witness _ (expOmega a)).mp hint_exp
  rw [cutOf_left] at hL_wit hL_exp
  rw [cutOf_right] at hR_wit hR_exp
  rw [isNameOf_iff_witness]
  refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
    refine ⟨?_, ?_⟩
    · rintro z (rfl | ⟨k, x, hx, rfl⟩)
      · exact expOmega_pos a
      · have hdom := lt_iff_domBy_expOmega.mp (ha'.1 x hx)
        rw [domBy_iff_of_nonneg (expOmega_nonneg x) (expOmega_nonneg a)] at hdom
        exact hdom k
    · rintro w ⟨k, y, hy, rfl⟩
      have hdom := lt_iff_domBy_expOmega.mp (ha'.2 y hy)
      rw [domBy_iff_of_nonneg (expOmega_nonneg a) (expOmega_nonneg y)] at hdom
      rw [lt_inv_two_pow_mul_iff]
      exact hdom (2 ^ k)
  · rw [cutOf_left] at ht
    obtain ⟨w, hw, htw⟩ := hL_exp t ht
    rw [mem_expL_iff] at hw
    rcases hw with rfl | ⟨k, x₀, hx₀, rfl⟩
    · exact ⟨0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), htw⟩
    · obtain ⟨x, hx, hxx⟩ := hL_wit x₀ hx₀
      refine ⟨(k : SurrealNumber.{u}) * expOmega x,
        mem_expOmegaNameLeft_iff.mpr (Or.inr ⟨k, x, hx, rfl⟩), le_trans htw ?_⟩
      exact mul_le_mul_of_nonneg_left (expOmega_le_expOmega.mpr hxx) (Nat.cast_nonneg k)
  · rw [cutOf_right] at ht
    obtain ⟨w, hw, hwt⟩ := hR_exp t ht
    rw [mem_expR_iff] at hw
    obtain ⟨k, y₀, hy₀, rfl⟩ := hw
    obtain ⟨y, hy, hyy⟩ := hR_wit y₀ hy₀
    refine ⟨(two⁻¹ : SurrealNumber.{u}) ^ k * expOmega y,
      mem_expOmegaNameRight_iff.mpr ⟨k, y, hy, rfl⟩, le_trans ?_ hwt⟩
    exact mul_le_mul_of_nonneg_left (expOmega_le_expOmega.mpr hyy)
      (le_of_lt (inv_two_pow_pos k))

private theorem eq_of_synonymous_exp {n₁ n₂ : Name.{u}} {a b : SurrealNumber.{u}}
    (h₁ : n₁.IsNameOf a) (h₂ : n₂.IsNameOf b) (hs : n₁.Synonymous n₂) : a = b := by
  rw [Name.isNameOf_iff] at h₁ h₂
  rw [Name.synonymous_iff] at hs
  exact h₁.symm.trans (hs.trans h₂)

/-- `ω^0 = 1` (`Conway.tex` line 814). -/
@[simp]
theorem expOmega_zero : expOmega (0 : SurrealNumber.{u}) = 1 := by
  have hn := expOmegaName_isNameOf (intimateName 0) (intimateName_isNameOf (0 : SurrealNumber.{u}))
  have h1 : (expOmegaName (intimateName (0 : SurrealNumber.{u}))).IsNameOf 1 := by
    rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
      cutOf_right, expOmegaName_left, expOmegaName_right, intimateName_zero_left,
      intimateName_zero_right]
    refine ⟨⟨?_, ?_⟩, fun t _ ↦ ⟨0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), ?_⟩,
      fun t ht ↦ ?_⟩
    · rintro z (rfl | ⟨_, _, hx, _⟩)
      · exact zero_lt_one
      · exact False.elim hx
    · rintro _ ⟨_, _, hy, _⟩
      exact False.elim hy
    · have ht0 : gen t.val < 1 := gen_one ▸ t.gen_lt
      rw [Order.lt_one_iff] at ht0
      rw [eq_zero_of_gen_eq_zero ht0]
    · have ht0 : gen t.val < 1 := gen_one ▸ t.gen_lt
      rw [Order.lt_one_iff] at ht0
      exact False.elim (lt_asymm zero_lt_one (eq_zero_of_gen_eq_zero ht0 ▸ mem_rightSet_iff.mp ht))
  exact ((Name.isNameOf_iff _ _).mp hn).symm.trans ((Name.isNameOf_iff _ _).mp h1)

private theorem mul_term_neg_of_two_mul_lt {A B p q : SurrealNumber.{u}}
    (hp : 0 < p) (hq : 0 < q) (hAp : 2 * A < p) (hBq : 2 * B < q) :
    p * B + A * q - p * q < 0 := by
  have h2 : (2 : SurrealNumber.{u}) * (p * B + A * q - p * q) < 0 := by
    calc
      (2 : SurrealNumber.{u}) * (p * B + A * q - p * q) =
          p * (2 * B - q) + q * (2 * A - p) := by ring
      _ < 0 := add_neg (mul_neg_of_pos_of_neg hp (sub_neg.mpr hBq))
          (mul_neg_of_pos_of_neg hq (sub_neg.mpr hAp))
  by_contra hge
  push Not at hge
  exact not_le_of_gt h2 (mul_nonneg (le_of_lt two_pos) hge)

private theorem two_eq_two : (two : SurrealNumber.{u}) = 2 :=
  one_add_one.symm.trans one_add_one_eq_two

private theorem half_mul_le_mul_term_left {A B p q : SurrealNumber.{u}}
    (hp : 0 ≤ p) (hB : 0 ≤ B) (hq : 0 < q) (hpA : 2 * p ≤ A) :
    two⁻¹ * (A * q) ≤ p * B + A * q - p * q := by
  have h2 : A * q ≤ (2 : SurrealNumber.{u}) * (p * B + A * q - p * q) := by
    calc
      A * q ≤ A * q + (2 * p * B + (A - 2 * p) * q) :=
          le_add_of_nonneg_right (add_nonneg (mul_nonneg (mul_nonneg (le_of_lt two_pos) hp) hB)
            (mul_nonneg (sub_nonneg.mpr hpA) (le_of_lt hq)))
      _ = (2 : SurrealNumber.{u}) * (p * B + A * q - p * q) := by ring
  calc
    two⁻¹ * (A * q) ≤ two⁻¹ * ((2 : SurrealNumber.{u}) * (p * B + A * q - p * q)) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt inv_two_pos)
    _ = p * B + A * q - p * q := by
        rw [← mul_assoc, ← two_eq_two, inv_two, half_mul_two, one_mul]

private theorem two_mul_expOmega_lt_inv_two_pow {a u : SurrealNumber.{u}} (hau : a < u) (k : ℕ) :
    (2 : SurrealNumber.{u}) * expOmega a < (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega u := by
  have hdom := lt_iff_domBy_expOmega.mp hau
  rw [domBy_iff_of_nonneg (expOmega_nonneg a) (expOmega_nonneg u)] at hdom
  rw [lt_inv_two_pow_mul_iff, ← mul_assoc]
  have h1 := hdom (2 ^ k * 2)
  rwa [Nat.cast_mul, Nat.cast_ofNat] at h1

private theorem two_mul_natCast_expOmega_lt {x a : SurrealNumber.{u}} (hxa : x < a) (m : ℕ) :
    (2 : SurrealNumber.{u}) * ((m : SurrealNumber.{u}) * expOmega x) < expOmega a := by
  have hdom := lt_iff_domBy_expOmega.mp hxa
  rw [domBy_iff_of_nonneg (expOmega_nonneg x) (expOmega_nonneg a)] at hdom
  have h1 := hdom (2 * m)
  rwa [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h1

/-- `ω^(a + b) = ω^a * ω^b` (`Conway.tex` line 816). -/
theorem expOmega_add (a b : SurrealNumber.{u}) :
    expOmega (a + b) = expOmega a * expOmega b := by
  have hwf : WellFounded (fun p q : SurrealNumber.{u} × SurrealNumber.{u} ↦
      Ordinal.nadd (gen p.1) (gen p.2) < Ordinal.nadd (gen q.1) (gen q.2)) :=
    InvImage.wf (fun p : SurrealNumber.{u} × SurrealNumber.{u} ↦
      Ordinal.nadd (gen p.1) (gen p.2)) Ordinal.lt_wf
  refine WellFounded.induction hwf (a, b)
    (C := fun p ↦ expOmega (p.1 + p.2) = expOmega p.1 * expOmega p.2) ?_
  rintro ⟨a, b⟩ ih
  have hn_a := expOmegaName_isNameOf (intimateName a) (intimateName_isNameOf a)
  have hn_b := expOmegaName_isNameOf (intimateName b) (intimateName_isNameOf b)
  have hn_ab := addName_intimate a b
  let nL := expOmegaName (addName (intimateName a) (intimateName b) a b
    (intimateName_isNameOf a) (intimateName_isNameOf b))
  let nR := mulName (expOmegaName (intimateName a)) (expOmegaName (intimateName b))
    (expOmega a) (expOmega b) hn_a hn_b
  have hL_name : nL.IsNameOf (expOmega (a + b)) := expOmegaName_isNameOf _ hn_ab
  have hR_name : nR.IsNameOf (expOmega a * expOmega b) :=
    mulName_isNameOf _ _ (expOmega a) (expOmega b) hn_a hn_b
  have ih_l : ∀ t ∈ leftSet a, expOmega (t.val + b) = expOmega t.val * expOmega b := fun t _ ↦
    ih (t.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le t.gen_lt le_rfl)
  have ih_r : ∀ t ∈ rightSet a, expOmega (t.val + b) = expOmega t.val * expOmega b := fun t _ ↦
    ih (t.val, b) (Ordinal.nadd_lt_nadd_of_lt_of_le t.gen_lt le_rfl)
  have ih_lb : ∀ t ∈ leftSet b, expOmega (a + t.val) = expOmega a * expOmega t.val := fun t _ ↦
    ih (a, t.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl t.gen_lt)
  have ih_rb : ∀ t ∈ rightSet b, expOmega (a + t.val) = expOmega a * expOmega t.val := fun t _ ↦
    ih (a, t.val) (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl t.gen_lt)
  have hmem_addL_l : ∀ tx ∈ leftSet a, tx.val + b ∈
      (addName (intimateName a) (intimateName b) a b
        (intimateName_isNameOf a) (intimateName_isNameOf b)).left := fun tx htx ↦ by
    rw [addName_left, Set.mem_union]
    exact Or.inl (add_mem_setAddEl (by rw [intimateName_left]; exact ⟨tx, htx, rfl⟩) b)
  have hmem_addL_r : ∀ ty ∈ leftSet b, a + ty.val ∈
      (addName (intimateName a) (intimateName b) a b
        (intimateName_isNameOf a) (intimateName_isNameOf b)).left := fun ty hty ↦ by
    rw [addName_left, Set.mem_union]
    exact Or.inr (add_mem_elAddSet a (by rw [intimateName_left]; exact ⟨ty, hty, rfl⟩))
  have hmem_addR_l : ∀ tu ∈ rightSet a, tu.val + b ∈
      (addName (intimateName a) (intimateName b) a b
        (intimateName_isNameOf a) (intimateName_isNameOf b)).right := fun tu htu ↦ by
    rw [addName_right, Set.mem_union]
    exact Or.inl (add_mem_setAddEl (by rw [intimateName_right]; exact ⟨tu, htu, rfl⟩) b)
  have hmem_addR_r : ∀ tv ∈ rightSet b, a + tv.val ∈
      (addName (intimateName a) (intimateName b) a b
        (intimateName_isNameOf a) (intimateName_isNameOf b)).right := fun tv htv ↦ by
    rw [addName_right, Set.mem_union]
    exact Or.inr (add_mem_elAddSet a (by rw [intimateName_right]; exact ⟨tv, htv, rfl⟩))
  refine eq_of_synonymous_exp hL_name hR_name
    (synonymous_of_mutuallyCofinal_mutuallyCoinitial ?_ ?_)
  · rw [mutuallyCofinal_iff, isCofinalTo_iff, isCofinalTo_iff]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [expOmegaName_left, mem_expOmegaNameLeft_iff] at hz
      dsimp only [nR]
      simp only [mulName_left, mem_mulNameLeft_iff, expOmegaName_left, expOmegaName_right]
      rcases hz with rfl | ⟨k, w, hw, rfl⟩
      · exact ⟨0, Or.inl ⟨0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), 0,
          mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), by simp⟩, le_rfl⟩
      · simp only [addName_left, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff,
          intimateName_left] at hw
        rcases hw with ⟨_, ⟨tx, htx, rfl⟩, rfl⟩ | ⟨_, ⟨ty, hty, rfl⟩, rfl⟩
        · refine ⟨(k : SurrealNumber.{u}) * expOmega (tx.val + b), Or.inl ⟨
            (k : SurrealNumber.{u}) * expOmega tx.val,
            mem_expOmegaNameLeft_iff.mpr (Or.inr ⟨k, tx.val,
              by rw [intimateName_left]; exact ⟨tx, htx, rfl⟩, rfl⟩),
            0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), ?_⟩, le_rfl⟩
          rw [ih_l tx htx]; ring
        · refine ⟨(k : SurrealNumber.{u}) * expOmega (a + ty.val), Or.inl ⟨
            0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl),
            (k : SurrealNumber.{u}) * expOmega ty.val,
            mem_expOmegaNameLeft_iff.mpr (Or.inr ⟨k, ty.val,
              by rw [intimateName_left]; exact ⟨ty, hty, rfl⟩, rfl⟩), ?_⟩, le_rfl⟩
          rw [ih_lb ty hty]; ring
    · intro z hz
      rw [mulName_left, mem_mulNameLeft_iff] at hz
      rcases hz with ⟨p, hp, q, hq, rfl⟩ | ⟨u, hu, v, hv, rfl⟩
      · rw [expOmegaName_left, mem_expOmegaNameLeft_iff, intimateName_left] at hp hq
        rcases hp with rfl | ⟨m, _, ⟨tx, htx, rfl⟩, rfl⟩ <;>
          rcases hq with rfl | ⟨n, _, ⟨ty, hty, rfl⟩, rfl⟩
        · exact ⟨0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), by simp⟩
        · refine ⟨(n : SurrealNumber.{u}) * expOmega (a + ty.val),
            mem_expOmegaNameLeft_iff.mpr (Or.inr ⟨n, a + ty.val, hmem_addL_r ty hty, rfl⟩),
            by rw [ih_lb ty hty]; ring_nf; exact le_rfl⟩
        · refine ⟨(m : SurrealNumber.{u}) * expOmega (tx.val + b),
            mem_expOmegaNameLeft_iff.mpr (Or.inr ⟨m, tx.val + b, hmem_addL_l tx htx, rfl⟩),
            by rw [ih_l tx htx]; ring_nf; exact le_rfl⟩
        · have hle_sum :
              (m : SurrealNumber.{u}) * expOmega tx.val * expOmega b +
                expOmega a * ((n : SurrealNumber.{u}) * expOmega ty.val) -
                (m : SurrealNumber.{u}) * expOmega tx.val *
                  ((n : SurrealNumber.{u}) * expOmega ty.val) ≤
                (m : SurrealNumber.{u}) * expOmega (tx.val + b) +
                  (n : SurrealNumber.{u}) * expOmega (a + ty.val) := by
            rw [ih_l tx htx, ih_lb ty hty]
            have hnn : 0 ≤ (m : SurrealNumber.{u}) * expOmega tx.val *
                ((n : SurrealNumber.{u}) * expOmega ty.val) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (expOmega_nonneg tx.val))
                (mul_nonneg (Nat.cast_nonneg n) (expOmega_nonneg ty.val))
            calc
              _ ≤ (m : SurrealNumber.{u}) * expOmega tx.val * expOmega b +
                    expOmega a * ((n : SurrealNumber.{u}) * expOmega ty.val) := sub_le_self _ hnn
              _ = _ := by ring
          rcases le_total (tx.val + b) (a + ty.val) with hcmp | hcmp
          · refine ⟨((m + n : ℕ) : SurrealNumber.{u}) * expOmega (a + ty.val),
              mem_expOmegaNameLeft_iff.mpr
                (Or.inr ⟨m + n, a + ty.val, hmem_addL_r ty hty, rfl⟩),
              le_trans hle_sum ?_⟩
            rw [Nat.cast_add, add_mul]
            exact _root_.add_le_add
              (mul_le_mul_of_nonneg_left (expOmega_le_expOmega.mpr hcmp) (Nat.cast_nonneg m)) le_rfl
          · refine ⟨((m + n : ℕ) : SurrealNumber.{u}) * expOmega (tx.val + b),
              mem_expOmegaNameLeft_iff.mpr
                (Or.inr ⟨m + n, tx.val + b, hmem_addL_l tx htx, rfl⟩),
              le_trans hle_sum ?_⟩
            rw [Nat.cast_add, add_mul]
            exact _root_.add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (expOmega_le_expOmega.mpr hcmp) (Nat.cast_nonneg n))
      · rw [expOmegaName_right, mem_expOmegaNameRight_iff, intimateName_right] at hu hv
        obtain ⟨k, _, ⟨tu, htu, rfl⟩, rfl⟩ := hu
        obtain ⟨l, _, ⟨tv, htv, rfl⟩, rfl⟩ := hv
        refine ⟨0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), le_of_lt ?_⟩
        exact mul_term_neg_of_two_mul_lt
          (SurrealNumber.mul_pos (inv_two_pow_pos k) (expOmega_pos tu.val))
          (SurrealNumber.mul_pos (inv_two_pow_pos l) (expOmega_pos tv.val))
          (two_mul_expOmega_lt_inv_two_pow (mem_rightSet_iff.mp htu) k)
          (two_mul_expOmega_lt_inv_two_pow (mem_rightSet_iff.mp htv) l)
  · rw [mutuallyCoinitial_iff, isCoinitialTo_iff, isCoinitialTo_iff]
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [expOmegaName_right, mem_expOmegaNameRight_iff] at hw
      obtain ⟨k, z, hz, rfl⟩ := hw
      dsimp only [nR]
      simp only [mulName_right, mem_mulNameRight_iff, expOmegaName_left, expOmegaName_right]
      simp only [addName_right, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff,
        intimateName_right] at hz
      rcases hz with ⟨_, ⟨tu, htu, rfl⟩, rfl⟩ | ⟨_, ⟨tv, htv, rfl⟩, rfl⟩
      · refine ⟨(two⁻¹ : SurrealNumber.{u}) ^ k * expOmega (tu.val + b), Or.inr ⟨
          (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega tu.val,
          mem_expOmegaNameRight_iff.mpr ⟨k, tu.val,
            by rw [intimateName_right]; exact ⟨tu, htu, rfl⟩, rfl⟩,
          0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), ?_⟩, le_rfl⟩
        rw [ih_r tu htu]; ring
      · refine ⟨(two⁻¹ : SurrealNumber.{u}) ^ k * expOmega (a + tv.val), Or.inl ⟨
          0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl),
          (two⁻¹ : SurrealNumber.{u}) ^ k * expOmega tv.val,
          mem_expOmegaNameRight_iff.mpr ⟨k, tv.val,
            by rw [intimateName_right]; exact ⟨tv, htv, rfl⟩, rfl⟩, ?_⟩, le_rfl⟩
        rw [ih_rb tv htv]; ring
    · intro w hw
      rw [mulName_right, mem_mulNameRight_iff] at hw
      rcases hw with ⟨p, hp, q, hq, rfl⟩ | ⟨u, hu, q, hq, rfl⟩
      · rw [expOmegaName_left, mem_expOmegaNameLeft_iff, intimateName_left] at hp
        rw [expOmegaName_right, mem_expOmegaNameRight_iff, intimateName_right] at hq
        obtain ⟨l, _, ⟨tv, htv, rfl⟩, rfl⟩ := hq
        rcases hp with rfl | ⟨m, _, ⟨tx, htx, rfl⟩, rfl⟩
        · refine ⟨(two⁻¹ : SurrealNumber.{u}) ^ l * expOmega (a + tv.val),
            mem_expOmegaNameRight_iff.mpr ⟨l, a + tv.val, hmem_addR_r tv htv, rfl⟩,
            by rw [ih_rb tv htv]; ring_nf; exact le_rfl⟩
        · have hle := half_mul_le_mul_term_left
            (mul_nonneg (Nat.cast_nonneg m) (expOmega_nonneg tx.val)) (expOmega_nonneg b)
            (SurrealNumber.mul_pos (inv_two_pow_pos l) (expOmega_pos tv.val))
            (le_of_lt (two_mul_natCast_expOmega_lt
              (lt_of_le_of_gen_lt tx.gen_lt (mem_leftSet_iff.mp htx)) m))
          refine ⟨(two⁻¹ : SurrealNumber.{u}) ^ (l + 1) * expOmega (a + tv.val),
            mem_expOmegaNameRight_iff.mpr ⟨l + 1, a + tv.val, hmem_addR_r tv htv, rfl⟩,
            ?_⟩
          have heq : (two⁻¹ : SurrealNumber.{u}) ^ (l + 1) * expOmega (a + tv.val) =
              two⁻¹ * (expOmega a * ((two⁻¹ : SurrealNumber.{u}) ^ l * expOmega tv.val)) := by
            rw [ih_rb tv htv, pow_succ']; ring
          rwa [heq]
      · rw [expOmegaName_right, mem_expOmegaNameRight_iff, intimateName_right] at hu
        rw [expOmegaName_left, mem_expOmegaNameLeft_iff, intimateName_left] at hq
        obtain ⟨k, _, ⟨tu, htu, rfl⟩, rfl⟩ := hu
        rcases hq with rfl | ⟨n, _, ⟨ty, hty, rfl⟩, rfl⟩
        · refine ⟨(two⁻¹ : SurrealNumber.{u}) ^ k * expOmega (tu.val + b),
            mem_expOmegaNameRight_iff.mpr ⟨k, tu.val + b, hmem_addR_l tu htu, rfl⟩,
            by rw [ih_r tu htu]; ring_nf; exact le_rfl⟩
        · have hle := half_mul_le_mul_term_left
            (mul_nonneg (Nat.cast_nonneg n) (expOmega_nonneg ty.val)) (expOmega_nonneg a)
            (SurrealNumber.mul_pos (inv_two_pow_pos k) (expOmega_pos tu.val))
            (le_of_lt (two_mul_natCast_expOmega_lt
              (lt_of_le_of_gen_lt ty.gen_lt (mem_leftSet_iff.mp hty)) n))
          have hcomm :
              ((n : SurrealNumber.{u}) * expOmega ty.val) * expOmega a +
                expOmega b * ((two⁻¹ : SurrealNumber.{u}) ^ k * expOmega tu.val) -
                ((n : SurrealNumber.{u}) * expOmega ty.val) *
                  ((two⁻¹ : SurrealNumber.{u}) ^ k * expOmega tu.val) =
              ((two⁻¹ : SurrealNumber.{u}) ^ k * expOmega tu.val) * expOmega b +
                expOmega a * ((n : SurrealNumber.{u}) * expOmega ty.val) -
                ((two⁻¹ : SurrealNumber.{u}) ^ k * expOmega tu.val) *
                  ((n : SurrealNumber.{u}) * expOmega ty.val) := by
            ring
          rw [hcomm] at hle
          refine ⟨(two⁻¹ : SurrealNumber.{u}) ^ (k + 1) * expOmega (tu.val + b),
            mem_expOmegaNameRight_iff.mpr ⟨k + 1, tu.val + b, hmem_addR_l tu htu, rfl⟩,
            ?_⟩
          have heq : (two⁻¹ : SurrealNumber.{u}) ^ (k + 1) * expOmega (tu.val + b) =
              two⁻¹ * (expOmega b * ((two⁻¹ : SurrealNumber.{u}) ^ k * expOmega tu.val)) := by
            rw [ih_r tu htu, pow_succ']; ring
          rwa [heq]


/-- `ω^(-a) = (ω^a)⁻¹` (`Conway.tex` line 818). -/
theorem expOmega_neg (a : SurrealNumber.{u}) : expOmega (-a) = (expOmega a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← expOmega_add, SurrealNumber.neg_add_cancel, expOmega_zero]

/-- `ω^(a - b) = ω^a * (ω^b)⁻¹` (`Conway.tex` lines 816–818). -/
theorem expOmega_sub (a b : SurrealNumber.{u}) :
    expOmega (a - b) = expOmega a * (expOmega b)⁻¹ := by
  change expOmega (a + -b) = expOmega a * (expOmega b)⁻¹
  rw [expOmega_add, expOmega_neg]

/-! ### Agreement with Ordinal Arithmetic and Exponentiation (`Conway.tex` lines 826–828) -/

private theorem forall_lt_nadd_le {α β δ : Ordinal.{u}} (h : δ < Ordinal.nadd α β) :
    (∃ α' < α, δ ≤ Ordinal.nadd α' β) ∨ (∃ β' < β, δ ≤ Ordinal.nadd α β') := by
  classical
  obtain ⟨e₀, hlt, heq⟩ := Ordinal.lt_iff_exists_cnfCoeff_lt.mp h
  rw [Ordinal.cnfCoeff_nadd, Finsupp.add_apply] at hlt
  have heq' : ∀ e > e₀, Ordinal.cnfCoeff δ e = Ordinal.cnfCoeff α e + Ordinal.cnfCoeff β e :=
    fun e he ↦ by simpa [Ordinal.cnfCoeff_nadd, Finsupp.add_apply] using heq e he
  have step : ∀ a b : Ordinal.{u},
      Ordinal.cnfCoeff δ e₀ < Ordinal.cnfCoeff a e₀ + Ordinal.cnfCoeff b e₀ →
      (∀ e > e₀, Ordinal.cnfCoeff δ e = Ordinal.cnfCoeff a e + Ordinal.cnfCoeff b e) →
      0 < Ordinal.cnfCoeff a e₀ → ∃ a' < a, δ ≤ Ordinal.nadd a' b := by
    intro a b hlt' heq_ab ha0
    let S : Finset Ordinal.{u} := (Ordinal.cnfCoeff a).support ∪ (Ordinal.cnfCoeff δ).support
    let g : Ordinal.{u} → ℕ := fun e ↦
      if e₀ < e then Ordinal.cnfCoeff a e
      else if e = e₀ then Ordinal.cnfCoeff a e₀ - 1
      else Ordinal.cnfCoeff δ e
    have hg_supp : ∀ e, g e ≠ 0 → e ∈ S := by
      intro e he
      simp only [g] at he
      split_ifs at he with h1 h2
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr he)
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (h2 ▸ ha0.ne'))
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr he)
    let f : Ordinal.{u} →₀ ℕ := Finsupp.onFinset S g hg_supp
    let a' : Ordinal.{u} := Ordinal.cnfEval f
    have ha'_lt : a' < a := by
      rw [Ordinal.lt_iff_exists_cnfCoeff_lt]
      refine ⟨e₀, ?_, fun e he ↦ ?_⟩
      · simp only [a', Ordinal.cnfCoeff_cnfEval, f, Finsupp.onFinset_apply, g]
        split_ifs with h1
        · exact False.elim (lt_irrefl e₀ h1)
        · omega
      · simp only [a', Ordinal.cnfCoeff_cnfEval, f, Finsupp.onFinset_apply, g]
        split_ifs with h1
        · rfl
        · exact False.elim (h1 he)
    refine ⟨a', ha'_lt, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨e₁, he₁, _⟩ := Ordinal.lt_iff_exists_cnfCoeff_lt.mp hnot
    rw [Ordinal.cnfCoeff_nadd, Finsupp.add_apply] at he₁
    simp only [a', Ordinal.cnfCoeff_cnfEval, f, Finsupp.onFinset_apply, g] at he₁
    split_ifs at he₁ with h1 h2
    · exact lt_irrefl _ (heq_ab e₁ h1 ▸ he₁)
    · subst h2; omega
    · omega
  rcases Nat.eq_zero_or_pos (Ordinal.cnfCoeff α e₀) with hα0 | hα0
  · have hβ0 : 0 < Ordinal.cnfCoeff β e₀ := by omega
    have hlt' : Ordinal.cnfCoeff δ e₀ < Ordinal.cnfCoeff β e₀ + Ordinal.cnfCoeff α e₀ := by omega
    have heq_ba : ∀ e > e₀, Ordinal.cnfCoeff δ e = Ordinal.cnfCoeff β e + Ordinal.cnfCoeff α e :=
      fun e he ↦ by rw [add_comm]; exact heq' e he
    obtain ⟨β', hβ', hle⟩ := step β α hlt' heq_ba hβ0
    exact Or.inr ⟨β', hβ', by rwa [Ordinal.nadd_comm]⟩
  · exact Or.inl (step α β hlt heq' hα0)

private theorem rightSet_ordinalToSurreal_eq_empty (α : Ordinal.{u}) :
    rightSet (ordinalToSurreal α) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro t ht
  have hle : t.val ≤ ordinalToSurreal α :=
    le_ordinalToSurreal_of_gen_le (by simpa [gen_ordinalToSurreal] using le_of_lt t.gen_lt)
  exact not_lt_of_ge hle (mem_rightSet_iff.mp ht)

/-- `ordinalToSurreal (Ordinal.nadd α β) = ordinalToSurreal α + ordinalToSurreal β`
(`Conway.tex` lines 826–828). -/
theorem ordinalToSurreal_nadd (α β : Ordinal.{u}) :
    ordinalToSurreal (Ordinal.nadd α β) = ordinalToSurreal α + ordinalToSurreal β := by
  have hwf : WellFounded (fun p q : Ordinal.{u} × Ordinal.{u} ↦
      Ordinal.nadd p.1 p.2 < Ordinal.nadd q.1 q.2) :=
    InvImage.wf (fun p : Ordinal.{u} × Ordinal.{u} ↦ Ordinal.nadd p.1 p.2) Ordinal.lt_wf
  refine WellFounded.induction hwf (α, β)
    (C := fun p ↦ ordinalToSurreal (Ordinal.nadd p.1 p.2) =
      ordinalToSurreal p.1 + ordinalToSurreal p.2) ?_
  rintro ⟨α, β⟩ ih
  let nα := intimateName (ordinalToSurreal α)
  let nβ := intimateName (ordinalToSurreal β)
  let nsum := addName nα nβ (ordinalToSurreal α) (ordinalToSurreal β)
    (intimateName_isNameOf _) (intimateName_isNameOf _)
  have hsum : nsum.IsNameOf (ordinalToSurreal α + ordinalToSurreal β) :=
    addName_intimate (ordinalToSurreal α) (ordinalToSurreal β)
  have hord : nsum.IsNameOf (ordinalToSurreal (Ordinal.nadd α β)) := by
    rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
      cutOf_right]
    refine ⟨⟨?_, ?_⟩, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only [nsum]
      rw [addName_left]
      intro z hz
      rw [Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff] at hz
      rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [intimateName_left] at hx
        obtain ⟨tx, _, rfl⟩ := hx
        have hgx : gen tx.val < α := by simpa [gen_ordinalToSurreal] using tx.gen_lt
        have hlt_nadd : Ordinal.nadd (gen tx.val) β < Ordinal.nadd α β :=
          Ordinal.nadd_lt_nadd_of_lt_of_le hgx le_rfl
        calc
          tx.val + ordinalToSurreal β ≤ ordinalToSurreal (gen tx.val) + ordinalToSurreal β :=
              SurrealNumber.add_le_add (le_ordinalToSurreal_of_gen_le le_rfl) le_rfl
          _ = ordinalToSurreal (Ordinal.nadd (gen tx.val) β) :=
              (ih (gen tx.val, β) hlt_nadd).symm
          _ < ordinalToSurreal (Ordinal.nadd α β) := ordinalToSurreal.lt_iff_lt.mpr hlt_nadd
      · rw [intimateName_left] at hy
        obtain ⟨ty, _, rfl⟩ := hy
        have hgy : gen ty.val < β := by simpa [gen_ordinalToSurreal] using ty.gen_lt
        have hlt_nadd : Ordinal.nadd α (gen ty.val) < Ordinal.nadd α β :=
          Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl hgy
        calc
          ordinalToSurreal α + ty.val ≤ ordinalToSurreal α + ordinalToSurreal (gen ty.val) :=
              SurrealNumber.add_le_add le_rfl (le_ordinalToSurreal_of_gen_le le_rfl)
          _ = ordinalToSurreal (Ordinal.nadd α (gen ty.val)) :=
              (ih (α, gen ty.val) hlt_nadd).symm
          _ < ordinalToSurreal (Ordinal.nadd α β) := ordinalToSurreal.lt_iff_lt.mpr hlt_nadd
    · dsimp only [nsum]
      rw [addName_right]
      intro w hw
      rw [Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
      · rw [intimateName_right] at hu
        obtain ⟨tu, htu, _⟩ := hu
        rw [rightSet_ordinalToSurreal_eq_empty] at htu
        exact False.elim htu
      · rw [intimateName_right] at hv
        obtain ⟨tv, htv, _⟩ := hv
        rw [rightSet_ordinalToSurreal_eq_empty] at htv
        exact False.elim htv
    · have hgt : gen t.val < Ordinal.nadd α β := by
        simpa [gen_ordinalToSurreal] using t.gen_lt
      have hle_t : t.val ≤ ordinalToSurreal (gen t.val) := le_ordinalToSurreal_of_gen_le le_rfl
      rcases forall_lt_nadd_le hgt with ⟨α', hα', hδ⟩ | ⟨β', hβ', hδ⟩
      · refine ⟨ordinalToSurreal α' + ordinalToSurreal β, ?_, ?_⟩
        · dsimp only [nsum]; rw [addName_left]
          refine Or.inl (add_mem_setAddEl ?_ (ordinalToSurreal β))
          rw [intimateName_left]
          exact ⟨⟨ordinalToSurreal α', by simpa [gen_ordinalToSurreal] using hα'⟩,
            mem_leftSet_iff.mpr (ordinalToSurreal.le_iff_le.mpr (le_of_lt hα')), rfl⟩
        · calc
            t.val ≤ ordinalToSurreal (gen t.val) := hle_t
            _ ≤ ordinalToSurreal (Ordinal.nadd α' β) := ordinalToSurreal.le_iff_le.mpr hδ
            _ = ordinalToSurreal α' + ordinalToSurreal β :=
                ih (α', β) (Ordinal.nadd_lt_nadd_of_lt_of_le hα' le_rfl)
      · refine ⟨ordinalToSurreal α + ordinalToSurreal β', ?_, ?_⟩
        · dsimp only [nsum]; rw [addName_left]
          refine Or.inr (add_mem_elAddSet (ordinalToSurreal α) ?_)
          rw [intimateName_left]
          exact ⟨⟨ordinalToSurreal β', by simpa [gen_ordinalToSurreal] using hβ'⟩,
            mem_leftSet_iff.mpr (ordinalToSurreal.le_iff_le.mpr (le_of_lt hβ')), rfl⟩
        · calc
            t.val ≤ ordinalToSurreal (gen t.val) := hle_t
            _ ≤ ordinalToSurreal (Ordinal.nadd α β') := ordinalToSurreal.le_iff_le.mpr hδ
            _ = ordinalToSurreal α + ordinalToSurreal β' :=
                ih (α, β') (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl hβ')
    · rw [rightSet_ordinalToSurreal_eq_empty] at ht
      exact False.elim ht
  exact ((Name.isNameOf_iff _ _).mp hord).symm.trans ((Name.isNameOf_iff _ _).mp hsum)

@[simp]
theorem ordinalToSurreal_natCast (n : ℕ) :
    ordinalToSurreal (n : Ordinal.{u}) = (n : SurrealNumber.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← Ordinal.nadd_one, ordinalToSurreal_nadd, ih, ordinalToSurreal_one,
      Nat.cast_succ]

theorem ordinalToSurreal_omega0_opow_mul_natCast (e : Ordinal.{u}) (n : ℕ) :
    ordinalToSurreal (Ordinal.omega0 ^ e * (n : Ordinal.{u})) =
      (n : SurrealNumber.{u}) * ordinalToSurreal (Ordinal.omega0 ^ e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Ordinal.omega0 ^ e * ((n + 1 : ℕ) : Ordinal.{u}) =
        Ordinal.nadd (Ordinal.omega0 ^ e * (n : Ordinal.{u}))
          (Ordinal.omega0 ^ e * ((1 : ℕ) : Ordinal.{u})) :=
      (Ordinal.nadd_omega0_opow_mul_natCast e n 1).symm
    rw [h1, ordinalToSurreal_nadd, Nat.cast_one, mul_one, ih, Nat.cast_succ, add_mul, one_mul]

/-- For every ordinal `α`, `expOmega (ordinalToSurreal α) = ordinalToSurreal (Ordinal.omega0 ^ α)`
(`Conway.tex` lines 826–828). -/
theorem expOmega_ordinalToSurreal (α : Ordinal.{u}) :
    expOmega (ordinalToSurreal α) = ordinalToSurreal (Ordinal.omega0 ^ α) := by
  refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦
    expOmega (ordinalToSurreal α) = ordinalToSurreal (Ordinal.omega0 ^ α)) α ?_
  intro α ih
  let nα := expOmegaName (intimateName (ordinalToSurreal α))
  have hexp : nα.IsNameOf (expOmega (ordinalToSurreal α)) :=
    expOmegaName_isNameOf (intimateName (ordinalToSurreal α)) (intimateName_isNameOf _)
  have hord : nα.IsNameOf (ordinalToSurreal (Ordinal.omega0 ^ α)) := by
    rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
      cutOf_right, expOmegaName_left, expOmegaName_right]
    refine ⟨⟨?_, ?_⟩, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · rintro z (rfl | ⟨k, x, hx, rfl⟩)
      · rw [← ordinalToSurreal_zero]
        exact ordinalToSurreal.lt_iff_lt.mpr (Ordinal.opow_pos α Ordinal.omega0_pos)
      · rw [intimateName_left] at hx
        obtain ⟨tx, _, rfl⟩ := hx
        have hlt_α : gen tx.val < α := by simpa [gen_ordinalToSurreal] using tx.gen_lt
        have hle_tx : tx.val ≤ ordinalToSurreal (gen tx.val) := le_ordinalToSurreal_of_gen_le le_rfl
        have hlt_opow : Ordinal.omega0 ^ gen tx.val * (k : Ordinal.{u}) <
            Ordinal.omega0 ^ α :=
          Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 k) hlt_α
        calc
          (k : SurrealNumber.{u}) * expOmega tx.val ≤
              (k : SurrealNumber.{u}) * expOmega (ordinalToSurreal (gen tx.val)) :=
            mul_le_mul_of_nonneg_left (expOmega_le_expOmega.mpr hle_tx) (Nat.cast_nonneg k)
          _ = (k : SurrealNumber.{u}) * ordinalToSurreal (Ordinal.omega0 ^ gen tx.val) := by
              rw [ih (gen tx.val) hlt_α]
          _ = ordinalToSurreal (Ordinal.omega0 ^ gen tx.val * (k : Ordinal.{u})) :=
              (ordinalToSurreal_omega0_opow_mul_natCast _ k).symm
          _ < ordinalToSurreal (Ordinal.omega0 ^ α) :=
              ordinalToSurreal.lt_iff_lt.mpr hlt_opow
    · rintro w ⟨k, y, hy, rfl⟩
      rw [intimateName_right] at hy
      obtain ⟨ty, hty, _⟩ := hy
      rw [rightSet_ordinalToSurreal_eq_empty] at hty
      exact False.elim hty
    · have hgt : gen t.val < Ordinal.omega0 ^ α := by
        simpa [gen_ordinalToSurreal] using t.gen_lt
      have hle_t : t.val ≤ ordinalToSurreal (gen t.val) := le_ordinalToSurreal_of_gen_le le_rfl
      rcases eq_or_ne α 0 with hα0 | hα0
      · have hgt0 : gen t.val < 1 := by simpa [hα0, Ordinal.opow_zero] using hgt
        rw [Order.lt_one_iff] at hgt0
        refine ⟨0, mem_expOmegaNameLeft_iff.mpr (Or.inl rfl), ?_⟩
        rw [eq_zero_of_gen_eq_zero hgt0]
      · obtain ⟨β, hβα, k, hk⟩ := (Ordinal.lt_omega0_opow hα0).mp hgt
        refine ⟨(k : SurrealNumber.{u}) * expOmega (ordinalToSurreal β),
          mem_expOmegaNameLeft_iff.mpr (Or.inr ⟨k, ordinalToSurreal β, ?_, rfl⟩), ?_⟩
        · rw [intimateName_left]
          exact ⟨⟨ordinalToSurreal β, by simpa [gen_ordinalToSurreal] using hβα⟩,
            mem_leftSet_iff.mpr (ordinalToSurreal.le_iff_le.mpr (le_of_lt hβα)), rfl⟩
        · calc
            t.val ≤ ordinalToSurreal (gen t.val) := hle_t
            _ ≤ ordinalToSurreal (Ordinal.omega0 ^ β * (k : Ordinal.{u})) :=
                ordinalToSurreal.le_iff_le.mpr (le_of_lt hk)
            _ = (k : SurrealNumber.{u}) * ordinalToSurreal (Ordinal.omega0 ^ β) :=
                ordinalToSurreal_omega0_opow_mul_natCast β k
            _ = (k : SurrealNumber.{u}) * expOmega (ordinalToSurreal β) := by rw [ih β hβα]
    · rw [rightSet_ordinalToSurreal_eq_empty] at ht
      exact False.elim ht
  exact ((Name.isNameOf_iff _ _).mp hexp).symm.trans ((Name.isNameOf_iff _ _).mp hord)

/-- `ω^1 = ordinalToSurreal ω` (`Conway.tex` lines 826–828). -/
theorem expOmega_one : expOmega (1 : SurrealNumber.{u}) = ordinalToSurreal Ordinal.omega0 := by
  simpa [ordinalToSurreal_one, Ordinal.opow_one] using expOmega_ordinalToSurreal (1 : Ordinal.{u})

/-! ### Concrete Magnitude Inequalities (`Conway.tex` lines 859–861) -/

/-- `ω⁻¹ ≪ 1` (`Conway.tex` line 860). -/
theorem expOmega_neg_one_domBy_one : expOmega (-1 : SurrealNumber.{u}) ≪ 1 := by
  simpa only [expOmega_zero] using lt_iff_domBy_expOmega.mp (neg_lt_zero.mpr zero_lt_one)

/-- `1 ≪ ω` (`Conway.tex` line 860). -/
theorem one_domBy_expOmega_one : (1 : SurrealNumber.{u}) ≪ expOmega 1 := by
  simpa only [expOmega_zero] using lt_iff_domBy_expOmega.mp zero_lt_one

/-- `0 < ω⁻¹ < 1/n ≤ 1 ≤ n < ω` for every positive natural `n > 0` (`Conway.tex` line 861). -/
theorem expOmega_neg_one_lt_inv_natCast_lt_expOmega_one {n : ℕ} (hn : 0 < n) :
    0 < expOmega (-1 : SurrealNumber.{u}) ∧
      expOmega (-1 : SurrealNumber.{u}) < (n : SurrealNumber.{u})⁻¹ ∧
      (n : SurrealNumber.{u})⁻¹ ≤ 1 ∧
      1 ≤ (n : SurrealNumber.{u}) ∧
      (n : SurrealNumber.{u}) < expOmega 1 := by
  have hn_pos : (0 : SurrealNumber.{u}) < (n : SurrealNumber.{u}) := Nat.cast_pos.mpr hn
  have hn_ge : (1 : SurrealNumber.{u}) ≤ (n : SurrealNumber.{u}) := Nat.one_le_cast.mpr hn
  have h1 : expOmega (-1 : SurrealNumber.{u}) < (n : SurrealNumber.{u})⁻¹ := by
    have hdom := expOmega_neg_one_domBy_one.{u} n
    rw [abs_of_nonneg (expOmega_nonneg (-1)), abs_one] at hdom
    have hmul := mul_lt_mul_of_pos_left hdom (inv_pos.mpr hn_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, mul_one] at hmul
  have h2 : (n : SurrealNumber.{u})⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge
  have h3 : (n : SurrealNumber.{u}) < expOmega 1 := by
    have hdom := one_domBy_expOmega_one.{u} n
    rwa [abs_one, mul_one, abs_of_nonneg (expOmega_nonneg 1)] at hdom
  exact ⟨expOmega_pos (-1), h1, h2, hn_ge, h3⟩

/-! ### Leading-Term / Order-of-Magnitude Lemma (`Conway.tex` lines 836–840) -/

private theorem gen_abs (z : SurrealNumber.{u}) : gen |z| = gen z := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_neg hz, gen_neg]

private theorem gen_expOmega_le_of_commensurable_self {y z : SurrealNumber.{u}}
    (hz : Commensurable z (expOmega y)) : gen (expOmega y) ≤ gen z := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := hz
  have hy_pos : 0 < expOmega y := expOmega_pos y
  rw [abs_of_nonneg (le_of_lt hy_pos)] at hm₁ hm₂
  have hm₂_ne : m₂ ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at hm₂
    exact not_lt_of_ge hm₂ hy_pos
  have hm₂_pos : (0 : SurrealNumber.{u}) < (m₂ : SurrealNumber.{u}) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₂_ne)
  have hz_pos : 0 < |z| := by
    by_contra hle
    push Not at hle
    have hz0 : |z| = 0 := le_antisymm hle (abs_nonneg z)
    rw [hz0, mul_zero] at hm₂
    exact not_lt_of_ge hm₂ hy_pos
  have hz_int : |z| ∈ setOpenInterval (expL y) (expR y) := by
    rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [mem_expL_iff] at hl
      rcases hl with rfl | ⟨n, u, hu, rfl⟩
      · exact hz_pos
      · have huy : u.val < y := lt_of_le_of_gen_lt u.gen_lt (mem_leftSet_iff.mp hu)
        have hdom := lt_iff_domBy_expOmega.mp huy (m₂ * n)
        rw [abs_of_nonneg (expOmega_nonneg u.val), abs_of_nonneg (le_of_lt hy_pos), Nat.cast_mul,
          mul_assoc] at hdom
        exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hdom hm₂) (le_of_lt hm₂_pos)
    · intro r hr
      rw [mem_expR_iff] at hr
      obtain ⟨k, v, hv, rfl⟩ := hr
      have hyv : y < v.val := mem_rightSet_iff.mp hv
      have hdom := lt_iff_domBy_expOmega.mp hyv (2 ^ k * m₁)
      rw [abs_of_nonneg (le_of_lt hy_pos), abs_of_nonneg (expOmega_nonneg v.val), Nat.cast_mul,
        mul_assoc] at hdom
      rw [← lt_inv_two_pow_mul_iff] at hdom
      exact lt_of_le_of_lt hm₁ hdom
  rw [expOmega_eq_mediator y (setLtSet_exp y), ← gen_abs z]
  exact gen_mediator_le (setLtSet_exp y) hz_int

/-- Minimal-generation property of `ω^y` (`Conway.tex` lines 836, 840): `ω^y` is the oldest number
in the order-of-magnitude class of `x`. -/
theorem gen_expOmega_le_of_commensurable {x y z : SurrealNumber.{u}}
    (hc : Commensurable x (expOmega y)) (hxz : Commensurable x z) :
    gen (expOmega y) ≤ gen z :=
  gen_expOmega_le_of_commensurable_self (commensurable_trans (commensurable_symm hxz) hc)

private theorem exists_commensurable_expOmega {x : SurrealNumber.{u}} (hx : 0 < x) :
    ∃ y : SurrealNumber.{u}, Commensurable x (expOmega y) := by
  classical
  generalize hα : gen x = α
  refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦
    ∀ x : SurrealNumber.{u}, 0 < x → gen x = α →
      ∃ y : SurrealNumber.{u}, Commensurable x (expOmega y)) α ?_ x hx hα
  intro α ih x hx hα
  have ih' : ∀ z : SurrealNumber.{u}, gen z < gen x → 0 < z →
      ∃ y : SurrealNumber.{u}, Commensurable z (expOmega y) := fun z hz hz0 ↦
    ih (gen z) (hα ▸ hz) z hz0 rfl
  let Lpos : Set (Total (gen x)) := {t | t ∈ leftSet x ∧ 0 < t.val}
  by_cases hL : ∃ t : Lpos, Commensurable x t.1.val
  · obtain ⟨⟨t, _, ht0⟩, hct⟩ := hL
    obtain ⟨y, hy⟩ := ih' t.val t.gen_lt ht0
    exact ⟨y, commensurable_trans hct hy⟩
  · by_cases hR : ∃ u : rightSet x, Commensurable x u.1.val
    · obtain ⟨⟨u, hu⟩, hcu⟩ := hR
      obtain ⟨y, hy⟩ := ih' u.val u.gen_lt (lt_trans hx (mem_rightSet_iff.mp hu))
      exact ⟨y, commensurable_trans hcu hy⟩
    · have hL_dom : ∀ t : Lpos, t.1.val ≪ x := by
        rintro ⟨t, htL, ht0⟩
        rcases (commensurable_trichotomy t.val x).1 with hdom | hdom | hc
        · exact hdom
        · have h1 := hdom 1
          rw [Nat.cast_one, one_mul, abs_of_nonneg (le_of_lt ht0),
            abs_of_nonneg (le_of_lt hx)] at h1
          exact False.elim (not_lt_of_ge (mem_leftSet_iff.mp htL) h1)
        · exact False.elim (hL ⟨⟨t, htL, ht0⟩, commensurable_symm hc⟩)
      have hR_dom : ∀ u : rightSet x, x ≪ u.1.val := by
        rintro ⟨u, huR⟩
        have hu_gt : x < u.val := mem_rightSet_iff.mp huR
        rcases (commensurable_trichotomy x u.val).1 with hdom | hdom | hc
        · exact hdom
        · have h1 := hdom 1
          rw [Nat.cast_one, one_mul, abs_of_nonneg (le_of_lt hx),
            abs_of_nonneg (le_of_lt (lt_trans hx hu_gt))] at h1
          exact False.elim (lt_asymm hu_gt h1)
        · exact False.elim (hR ⟨⟨u, huR⟩, hc⟩)
      choose yL hyL using fun t : Lpos ↦ ih' t.1.val t.1.gen_lt t.2.2
      choose yR hyR using fun u : rightSet x ↦
        ih' u.1.val u.1.gen_lt (lt_trans hx (mem_rightSet_iff.mp u.2))
      have _ : Small.{u} Lpos := small_of_injective Subtype.val_injective
      have _ : Small.{u} (rightSet x) := small_of_injective Subtype.val_injective
      have hYL_YR : SetLtSet (Set.range yL) (Set.range yR) := by
        rw [setLtSet_def]
        rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
        exact lt_iff_domBy_expOmega.mpr (domBy_trans
          (domBy_of_commensurable_left (commensurable_symm (hyL t)) (hL_dom t))
          (domBy_of_commensurable_right (hR_dom u) (hyR u)))
      let ny : Name.{u} :=
        ⟨Set.range yL, Set.range yR, small_range yL, small_range yR, hYL_YR⟩
      let y : SurrealNumber.{u} := ny.val
      obtain ⟨hy_int, hy_L, hy_R⟩ :=
        (isNameOf_iff_witness ny y).mp ((Name.isNameOf_iff ny y).mpr rfl)
      rw [cutOf_left] at hy_L; rw [cutOf_right] at hy_R
      have hx_int : x ∈ setOpenInterval (expL y) (expR y) := by
        rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
        refine ⟨?_, ?_⟩
        · intro l hl
          rw [mem_expL_iff] at hl
          rcases hl with rfl | ⟨n, a, ha, rfl⟩
          · exact hx
          · obtain ⟨_, ⟨t, rfl⟩, hat⟩ := hy_L a ha
            have hlt_n := domBy_of_commensurable_left (commensurable_symm (hyL t)) (hL_dom t) n
            rw [abs_of_nonneg (expOmega_nonneg (yL t)), abs_of_nonneg (le_of_lt hx)] at hlt_n
            exact lt_of_le_of_lt
              (mul_le_mul_of_nonneg_left (expOmega_le_expOmega.mpr hat) (Nat.cast_nonneg n)) hlt_n
        · intro r hr
          rw [mem_expR_iff] at hr
          obtain ⟨k, b, hb, rfl⟩ := hr
          obtain ⟨_, ⟨u, rfl⟩, hub⟩ := hy_R b hb
          have hlt_k := domBy_of_commensurable_right (hR_dom u) (hyR u) (2 ^ k)
          rw [abs_of_nonneg (le_of_lt hx), abs_of_nonneg (expOmega_nonneg (yR u))] at hlt_k
          rw [lt_inv_two_pow_mul_iff]
          exact lt_of_lt_of_le hlt_k (expOmega_le_expOmega.mpr hub)
      have hgen_le : gen (expOmega y) ≤ gen x := by
        rw [expOmega_eq_mediator y (setLtSet_exp y)]
        exact gen_mediator_le (setLtSet_exp y) hx_int
      rcases lt_or_eq_of_le hgen_le with hgen_lt | hgen_eq
      · exfalso
        let w : Total (gen x) := ⟨expOmega y, hgen_lt⟩
        have hny_int := mem_setOpenInterval_iff.mp hy_int
        rw [setLtEl_def, elLtSet_def] at hny_int
        rcases le_or_gt w.val x with hwx | hxw
        · let t : Lpos := ⟨w, mem_leftSet_iff.mpr hwx, expOmega_pos y⟩
          exact not_commensurable_of_domBy
            (lt_iff_domBy_expOmega.mp (hny_int.1 (yL t) ⟨t, rfl⟩)) (commensurable_symm (hyL t))
        · let u : rightSet x := ⟨w, mem_rightSet_iff.mpr hxw⟩
          exact not_commensurable_of_domBy
            (lt_iff_domBy_expOmega.mp (hny_int.2 (yR u) ⟨u, rfl⟩)) (hyR u)
      · have hxy_eq : expOmega y = x := by
          have hexp_int := mem_setOpenInterval_iff.mp (expOmega_mem_interval y)
          have hx_int' := mem_setOpenInterval_iff.mp hx_int
          rw [setLtEl_def, elLtSet_def] at hexp_int hx_int'
          rcases lt_trichotomy (expOmega y) x with hlt | heq | hgt
          · obtain ⟨z, hzg, hyz, hzx⟩ := exists_older_between hgen_eq hlt
            have hz_int : z ∈ setOpenInterval (expL y) (expR y) := by
              rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
              exact ⟨fun l hl ↦ lt_trans (hexp_int.1 l hl) hyz,
                fun r hr ↦ lt_trans hzx (hx_int'.2 r hr)⟩
            exact False.elim (not_lt_of_ge (by
              rw [expOmega_eq_mediator y (setLtSet_exp y)]
              exact gen_mediator_le (setLtSet_exp y) hz_int) hzg)
          · exact heq
          · obtain ⟨z, hzg, hxz, hzy⟩ := exists_older_between hgen_eq.symm hgt
            have hz_int : z ∈ setOpenInterval (expL y) (expR y) := by
              rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
              exact ⟨fun l hl ↦ lt_trans (hx_int'.1 l hl) hxz,
                fun r hr ↦ lt_trans hzy (hexp_int.2 r hr)⟩
            exact False.elim (not_lt_of_ge (by
              rw [← hgen_eq, expOmega_eq_mediator y (setLtSet_exp y)]
              exact gen_mediator_le (setLtSet_exp y) hz_int) hzg)
        exact ⟨y, hxy_eq ▸ commensurable_refl x⟩

/-- Leading-term / order-of-magnitude lemma (`Conway.tex` line 836): for every `x > 0`, there
exists a unique `y` such that `x` is commensurable with `ω^y`; moreover `gen (ω^y) ≤ gen x`. -/
theorem existsUnique_commensurable_expOmega {x : SurrealNumber.{u}} (hx : 0 < x) :
    ∃! y : SurrealNumber.{u}, Commensurable x (expOmega y) ∧ gen (expOmega y) ≤ gen x := by
  obtain ⟨y, hy⟩ := exists_commensurable_expOmega hx
  refine ⟨y, ⟨hy, gen_expOmega_le_of_commensurable hy (commensurable_refl x)⟩, ?_⟩
  rintro y' ⟨hy', _⟩
  have hcc : Commensurable (expOmega y') (expOmega y) :=
    commensurable_trans (commensurable_symm hy') hy
  rcases lt_trichotomy y' y with hlt | rfl | hgt
  · exact False.elim (not_commensurable_of_domBy (lt_iff_domBy_expOmega.mp hlt) hcc)
  · rfl
  · exact False.elim (not_commensurable_of_domBy (lt_iff_domBy_expOmega.mp hgt)
      (commensurable_symm hcc))

/-- Uniqueness of the `ω`-power order-of-magnitude class representative (`Conway.tex` line 836). -/
theorem existsUnique_expOmega_commensurable {x : SurrealNumber.{u}} (hx : 0 < x) :
    ∃! y : SurrealNumber.{u}, Commensurable x (expOmega y) := by
  obtain ⟨y, ⟨hy, _⟩, huniq⟩ := existsUnique_commensurable_expOmega hx
  exact ⟨y, hy, fun y' hy' ↦
    huniq y' ⟨hy', gen_expOmega_le_of_commensurable hy' (commensurable_refl x)⟩⟩

end SurrealNumber

end Papers.arxiv_2101_11790
