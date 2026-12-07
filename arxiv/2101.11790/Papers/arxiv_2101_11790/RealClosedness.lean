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

public import Papers.arxiv_2101_11790.HahnEvaluation
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Order.Hom.Ring

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import PaperLib.FieldTheory.IsRealClosed.RealClosure
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.FieldTheory.PrimeField
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Closedness of Conway Numbers and Universal Ordered-Field Embedding

This module formalizes the culminating theorems of Section 9 (*Forme normale*) of Labib Haddad's
*A propos des nombres de Conway : Lettre à un ami* (`arXiv:2101.11790v2`): `SurrealNumber.{u}`
satisfies the axioms of a real closed ordered field (including square roots of nonnegative elements,
odd-degree polynomial roots, and the polynomial intermediate value property), and every set-sized
ordered field `K : Type u` embeds into `SurrealNumber.{u}` as an ordered field. All results are
proved under standard Lean axioms.

## Main declarations

- `SurrealNumber.isSquare_of_nonneg`: every nonnegative Conway number is a square.
- `SurrealNumber.exists_isRoot_of_odd_natDegree`: every odd-degree polynomial over
  `SurrealNumber.{u}` has a root.
- `SurrealNumber.instIsRealClosedSurrealNumber`: `IsRealClosed SurrealNumber.{u}` instance.
- `SurrealNumber.intermediate_value`: polynomial intermediate value theorem on
  `SurrealNumber.{u}`.
- `SurrealNumber.exists_orderRingHom_of_orderedField`: every ordered field `K : Type u` admits
  an ordered ring homomorphism `K →+*o SurrealNumber.{u}`.

## Source correspondence

- `Conway.tex` lines 866–867: the class `S` satisfies the properties of a real closed ordered
  field and contains a copy of every set-sized ordered field.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11790

open scoped HahnSeries
open Polynomial

universe u

namespace SurrealNumber

/-! ### 1. Real-Closedness of `SurrealNumber.{u}` (`Conway.tex` line 866) -/

/-- Every nonnegative Conway number `x : SurrealNumber.{u}` is a square (`Conway.tex` line 866). -/
theorem isSquare_of_nonneg {x : SurrealNumber.{u}} (hx : 0 ≤ x) : IsSquare x := by
  let S : Set SurrealNumber.{u} := Set.range (normalForm x).exp
  have _ : Small.{u} S := small_range _
  obtain ⟨s, hs⟩ := mem_range_hahnEvalHom_of_subset (S := S) Set.Subset.rfl
  have hs0 : (0 : Lex ℝ⟦HahnExp S⟧) ≤ s :=
    hahnEval_strictMono.le_iff_le.mp (by
      rw [ofLex_zero, hahnEval_zero]
      exact hx.trans_eq (hahnEvalHom_apply S s ▸ hs.symm))
  have hsq : IsSquare (ofLex s) := (HahnSeries.isSquare_ofLex_iff_nonneg
    (fun {a} ha ↦ IsSquare.of_nonneg ha)
    (fun g ↦ DivisibleBy.surjective_smul (HahnExp S) ℕ (by decide : 2 ≠ 0) g) s).mpr hs0
  obtain ⟨y, hy⟩ := hsq
  refine ⟨hahnEvalRingHom S y, ?_⟩
  have hx_eq : x = hahnEvalRingHom S (ofLex s) := by
    rw [hahnEvalRingHom_apply, ← hahnEvalHom_apply (S := S) s, hs]
  rw [hx_eq, hy, map_mul]

/-- Every odd-degree polynomial over `SurrealNumber.{u}` has a root in `SurrealNumber.{u}`
(`Conway.tex` line 866). -/
theorem exists_isRoot_of_odd_natDegree {P : SurrealNumber.{u}[X]} (hP : Odd P.natDegree) :
    ∃ z : SurrealNumber.{u}, P.IsRoot z := by
  let S : Set SurrealNumber.{u} :=
    ⋃ i : Fin (P.natDegree + 1), Set.range (normalForm (P.coeff i)).exp
  have _ : Small.{u} S := by
    have _ : Small.{u} (Fin (P.natDegree + 1)) :=
      small_of_injective (fun i j h ↦ Fin.ext (ULift.up_injective h) :
        Function.Injective (fun i : Fin (P.natDegree + 1) ↦ ULift.up.{u} i.1))
    have _ (i : Fin (P.natDegree + 1)) :
        Small.{u} (Set.range (normalForm (P.coeff i)).exp) := small_range _
    exact small_iUnion fun i : Fin (P.natDegree + 1) ↦ Set.range (normalForm (P.coeff i)).exp
  have hmem : ∀ n : ℕ, P.coeff n ∈ Set.range (hahnEvalRingHom S) := by
    intro n
    by_cases hn : n < P.natDegree + 1
    · obtain ⟨s, hs⟩ := mem_range_hahnEvalHom_of_subset (S := S) (a := P.coeff n)
        (Set.subset_iUnion (fun i : Fin (P.natDegree + 1) ↦ Set.range (normalForm (P.coeff i)).exp)
          ⟨n, hn⟩)
      exact ⟨ofLex s, (hahnEvalRingHom_apply S (ofLex s)).trans
        ((hahnEvalHom_apply S s).symm.trans hs)⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge fun hle ↦
        hn (Nat.lt_succ_of_le hle))]
  classical
  let P₀ : ℝ⟦HahnExp S⟧[X] := ∑ i ∈ P.support, Polynomial.C (hmem i).choose * Polynomial.X ^ i
  have hP₀_map : P₀.map (hahnEvalRingHom S) = P := by
    conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [P₀, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(hmem n).choose_spec]
  have hdeg : P₀.natDegree = P.natDegree := by
    rw [← hP₀_map, Polynomial.natDegree_map_eq_of_injective (RingHom.injective (hahnEvalRingHom S))]
  obtain ⟨z₀, hz₀⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hdeg.symm ▸ hP)
  refine ⟨hahnEvalRingHom S z₀, ?_⟩
  rw [Polynomial.IsRoot.def, ← hP₀_map, Polynomial.eval_map, Polynomial.eval₂_hom, hz₀.eq_zero,
    map_zero]

/-- `SurrealNumber.{u}` is a real closed field (`Conway.tex` line 866). -/
instance instIsRealClosedSurrealNumber : IsRealClosed SurrealNumber.{u} :=
  IsRealClosed.of_linearOrderedField (fun {_} hx ↦ isSquare_of_nonneg hx)
    (fun {_} hf ↦ exists_isRoot_of_odd_natDegree hf)

/-- Polynomial intermediate value theorem on `SurrealNumber.{u}` (`Conway.tex` line 866). -/
theorem intermediate_value (p : SurrealNumber.{u}[X]) {a b : SurrealNumber.{u}} (hab : a ≤ b)
    (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) : ∃ x ∈ Set.Icc a b, p.eval x = 0 := by
  have h := (IsRealClosed.ordered_tfae SurrealNumber.{u}).out 1 3
  exact h.mp instIsRealClosedSurrealNumber p hab ha hb

/-! ### 2. Universal Embedding of Set-Sized Ordered Fields (`Conway.tex` lines 866–867) -/

section UniversalEmbedding

private theorem hom_mono {F₁ F₂ : Type*} [Ring F₁] [PartialOrder F₁]
    [Ring F₂] [PartialOrder F₂] (f : F₁ →+*o F₂) : Monotone f :=
  f.monotone'

private theorem hom_strictMono {F₁ F₂ : Type*} [Field F₁] [LinearOrder F₁]
    [Ring F₂] [Nontrivial F₂] [PartialOrder F₂] (f : F₁ →+*o F₂) : StrictMono f :=
  f.monotone'.strictMono_of_injective f.toRingHom.injective

private structure PartialEmb (R : Type u) [Field R] [LinearOrder R] : Type (u + 1) where
  sub : Subfield R
  hom : sub →+*o SurrealNumber.{u}

private def partialEmbLe {R : Type u} [Field R] [LinearOrder R] (e₁ e₂ : PartialEmb R) : Prop :=
  ∃ h : e₁.sub ≤ e₂.sub, ∀ x : e₁.sub, e₂.hom ⟨x.1, h x.2⟩ = e₁.hom x

private local instance instPartialOrderPartialEmb (R : Type u) [Field R] [LinearOrder R] :
    PartialOrder (PartialEmb R) where
  le := partialEmbLe
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ h12 h23 :=
    ⟨h12.1.trans h23.1, fun x ↦ (h23.2 ⟨x.1, h12.1 x.2⟩).trans (h12.2 x)⟩
  le_antisymm e₁ e₂ h12 h21 := by
    rcases e₁ with ⟨s₁, f₁⟩
    rcases e₂ with ⟨s₂, f₂⟩
    have hs : s₁ = s₂ := le_antisymm h12.1 h21.1
    dsimp only [partialEmbLe] at h12
    obtain ⟨h12_sub, h12_eq⟩ := h12
    subst hs
    congr 1
    ext x
    exact (h12_eq x).symm

private noncomputable def botEmb (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    PartialEmb R where
  sub := ⊥
  hom :=
    { toRingHom := (Rat.castHom SurrealNumber.{u}).comp (Subfield.botEquivRat R).toRingHom
      monotone' := fun x y hxy ↦ by
        have hcoe (z : (⊥ : Subfield R)) : ((Subfield.botEquivRat R z : ℚ) : R) = z.1 := by
          have hz : (Subfield.botEquivRat R).symm (Subfield.botEquivRat R z) = z :=
            (Subfield.botEquivRat R).symm_apply_apply z
          have hq : ((Subfield.botEquivRat R z : ℚ) : (⊥ : Subfield R)) =
              (Subfield.botEquivRat R).symm (Subfield.botEquivRat R z) :=
            (map_ratCast (Subfield.botEquivRat R).symm.toRingHom _).symm
          exact congrArg Subtype.val (hq.trans hz)
        have hrat : Subfield.botEquivRat R x ≤ Subfield.botEquivRat R y := by
          rw [← Rat.cast_le (K := R), hcoe x, hcoe y]
          exact hxy
        change (Subfield.botEquivRat R x : SurrealNumber.{u}) ≤
          (Subfield.botEquivRat R y : SurrealNumber.{u})
        exact Rat.cast_le.mpr hrat }

private theorem exists_upperBound_chain {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (c : Set (PartialEmb R)) (hc : IsChain (· ≤ ·) c)
    (y : PartialEmb R) (hy : y ∈ c) :
    ∃ ub : PartialEmb R, ∀ z ∈ c, z ≤ ub := by
  let U : Set R := {r : R | ∃ e ∈ c, r ∈ e.sub}
  have hmem_of_pair : ∀ {a b : R}, a ∈ U → b ∈ U →
      ∃ e ∈ c, a ∈ e.sub ∧ b ∈ e.sub := by
    rintro a b ⟨e₁, he₁, ha₁⟩ ⟨e₂, he₂, hb₂⟩
    rcases hc.total he₁ he₂ with h12 | h21
    · exact ⟨e₂, he₂, h12.1 ha₁, hb₂⟩
    · exact ⟨e₁, he₁, ha₁, h21.1 hb₂⟩
  let S_ub : Subfield R :=
    { carrier := U
      zero_mem' := ⟨y, hy, y.sub.zero_mem⟩
      one_mem' := ⟨y, hy, y.sub.one_mem⟩
      add_mem' := fun ha hb ↦ by
        obtain ⟨e, he, hae, hbe⟩ := hmem_of_pair ha hb
        exact ⟨e, he, e.sub.add_mem hae hbe⟩
      neg_mem' := by
        rintro _ ⟨e, he, hae⟩
        exact ⟨e, he, e.sub.neg_mem hae⟩
      mul_mem' := fun ha hb ↦ by
        obtain ⟨e, he, hae, hbe⟩ := hmem_of_pair ha hb
        exact ⟨e, he, e.sub.mul_mem hae hbe⟩
      inv_mem' := by
        rintro _ ⟨e, he, hae⟩
        exact ⟨e, he, e.sub.inv_mem hae⟩ }
  classical
  let f : S_ub → SurrealNumber.{u} := fun z ↦
    let h := z.2
    h.choose.hom ⟨z.1, h.choose_spec.2⟩
  have hf_eq : ∀ (z : S_ub) {e : PartialEmb R} (he : e ∈ c) (hze : z.1 ∈ e.sub),
      f z = e.hom ⟨z.1, hze⟩ := by
    intro z e he hze
    dsimp only [f]
    have hz := z.2
    rcases hc.total hz.choose_spec.1 he with h12 | h21
    · exact (h12.2 ⟨z.1, hz.choose_spec.2⟩).symm
    · exact h21.2 ⟨z.1, hze⟩
  let φ_ub : S_ub →+*o SurrealNumber.{u} :=
    { toFun := f
      map_one' := by
        rw [hf_eq 1 hy y.sub.one_mem]
        exact map_one y.hom
      map_zero' := by
        rw [hf_eq 0 hy y.sub.zero_mem]
        exact map_zero y.hom
      map_add' := fun a b ↦ by
        obtain ⟨e, he, hae, hbe⟩ := hmem_of_pair a.2 b.2
        rw [hf_eq (a + b) he (e.sub.add_mem hae hbe), hf_eq a he hae, hf_eq b he hbe]
        exact map_add e.hom ⟨a.1, hae⟩ ⟨b.1, hbe⟩
      map_mul' := fun a b ↦ by
        obtain ⟨e, he, hae, hbe⟩ := hmem_of_pair a.2 b.2
        rw [hf_eq (a * b) he (e.sub.mul_mem hae hbe), hf_eq a he hae, hf_eq b he hbe]
        exact map_mul e.hom ⟨a.1, hae⟩ ⟨b.1, hbe⟩
      monotone' := fun a b hab ↦ by
        obtain ⟨e, he, hae, hbe⟩ := hmem_of_pair a.2 b.2
        rw [hf_eq a he hae, hf_eq b he hbe]
        exact hom_mono e.hom hab }
  exact ⟨⟨S_ub, φ_ub⟩, fun e he ↦
    ⟨fun z hz ↦ ⟨e, he, hz⟩, fun z ↦ hf_eq ⟨z.1, ⟨e, he, z.2⟩⟩ he z.2⟩⟩

private theorem isRealClosed_of_maximal {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (M : PartialEmb R) (hM : Maximal (fun _ ↦ True) M) :
    IsRealClosed M.sub := by
  let E : IntermediateField M.sub R := algebraicClosure M.sub R
  have _ : IsRealClosure M.sub E :=
    algebraicClosure.isRealClosure fun x hx ↦
      IsSquare.of_nonneg (show (0 : R) ≤ algebraMap M.sub R x from hx)
  let ψ : E →+* SurrealNumber.{u} :=
    IsRealClosure.liftRingHom (R := E) M.hom.toRingHom fun x hx ↦
      IsSquare.of_nonneg (show (0 : SurrealNumber.{u}) ≤ M.hom.toRingHom x from by
        change (0 : SurrealNumber.{u}) ≤ M.hom x
        simpa only [map_zero] using hom_mono M.hom hx)
  let φE : E.toSubfield →+*o SurrealNumber.{u} :=
    { toRingHom := ψ
      monotone' := fun a b hab ↦ by
        have hsq : IsSquare (b - a) :=
          (IsRealClosed.le_iff_isSquare_sub (R := E)).mp hab
        have hnonneg : 0 ≤ ψ b - ψ a := by
          rw [← map_sub ψ b a]
          exact (hsq.map ψ).nonneg
        exact sub_nonneg.mp hnonneg }
  have hle : M ≤ ⟨E.toSubfield, φE⟩ :=
    ⟨fun z hz ↦ E.algebraMap_mem ⟨z, hz⟩, fun x ↦ by
      change ψ (algebraMap M.sub E x) = M.hom x
      exact IsRealClosure.liftRingHom_algebraMap _ _ x⟩
  have hge := hM.le_of_ge trivial hle
  have hbot : E = ⊥ := le_antisymm
    (show E ≤ ⊥ from fun z hz ↦ IntermediateField.mem_bot.mpr ⟨⟨z, hge.1 hz⟩, rfl⟩) bot_le
  exact (IsRealClosed.algebraicClosure_eq_bot_iff (F := M.sub) (E := R)).mp hbot

private theorem multiset_prod_sign_iff {α : Type*} {F₁ F₂ : Type*}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    (M : Multiset α) (f₁ : α → F₁) (f₂ : α → F₂)
    (h : ∀ a ∈ M, f₁ a ≠ 0 ∧ f₂ a ≠ 0 ∧ (0 < f₁ a ↔ 0 < f₂ a)) :
    (M.map f₁).prod ≠ 0 ∧ (M.map f₂).prod ≠ 0 ∧
      (0 < (M.map f₁).prod ↔ 0 < (M.map f₂).prod) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha := h a (Multiset.mem_cons_self a M)
    have hM := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero ha.1 hM.1, mul_ne_zero ha.2.1 hM.2.1, ?_⟩
    rw [mul_pos_iff, mul_pos_iff]
    have hneg_a : f₁ a < 0 ↔ f₂ a < 0 := by
      constructor <;> intro hlt
      · rcases lt_trichotomy 0 (f₂ a) with h2 | h2 | h2
        · exact absurd (ha.2.2.mpr h2) (lt_asymm hlt)
        · exact absurd h2.symm ha.2.1
        · exact h2
      · rcases lt_trichotomy 0 (f₁ a) with h1 | h1 | h1
        · exact absurd (ha.2.2.mp h1) (lt_asymm hlt)
        · exact absurd h1.symm ha.1
        · exact h1
    have hneg_M : (M.map f₁).prod < 0 ↔ (M.map f₂).prod < 0 := by
      have hne1 := hM.1; have hne2 := hM.2.1
      constructor <;> intro hlt
      · rcases lt_trichotomy 0 (M.map f₂).prod with h2 | h2 | h2
        · exact absurd (hM.2.2.mpr h2) (lt_asymm hlt)
        · exact absurd h2.symm hne2
        · exact h2
      · rcases lt_trichotomy 0 (M.map f₁).prod with h1 | h1 | h1
        · exact absurd (hM.2.2.mp h1) (lt_asymm hlt)
        · exact absurd h1.symm hne1
        · exact h1
    exact or_congr (and_congr ha.2.2 hM.2.2) (and_congr hneg_a hneg_M)

private theorem irreducible_quadratic_eval_pos {F₁ F₂ : Type*}
    [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁] [IsRealClosed F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    {q : F₁[X]} (hq_mon : q.Monic) (hq_irr : Irreducible q) (hq_deg : q.natDegree = 2)
    (f : F₁ →+*o F₂) (t : F₂) : 0 < (q.map f.toRingHom).eval t := by
  have hdisc : discrim (q.coeff 2) (q.coeff 1) (q.coeff 0) < 0 := by
    rcases (Polynomial.irreducible_iff_natDegree_or_discrim_neg (p := q)).mp hq_irr with
      _ | ⟨_, hd⟩
    · omega
    · exact hd
  have h2 : q.coeff 2 = 1 := by
    simpa only [Polynomial.leadingCoeff, hq_deg] using hq_mon.leadingCoeff
  have hrepr : q = C 1 * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    simpa only [h2] using Polynomial.eq_quadratic_of_degree_le_two
      (Polynomial.degree_le_of_natDegree_le hq_deg.le)
  have hpos_d : (0 : F₁) < 4 * q.coeff 0 - (q.coeff 1) ^ 2 := by
    rw [h2, discrim] at hdisc
    linarith
  have hpos_f : (0 : F₂) < f (4 * q.coeff 0 - (q.coeff 1) ^ 2) := by
    simpa only [map_zero] using hom_strictMono f hpos_d
  have hid : 4 * (q.map f.toRingHom).eval t =
      (2 * t + f (q.coeff 1)) ^ 2 + f (4 * q.coeff 0 - (q.coeff 1) ^ 2) := by
    have h1 : f.toRingHom 1 = 1 := map_one f.toRingHom
    have hc1 : f.toRingHom (q.coeff 1) = f (q.coeff 1) := rfl
    have hc0 : f.toRingHom (q.coeff 0) = f (q.coeff 0) := rfl
    conv_lhs => rw [hrepr]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, map_sub, map_pow, map_mul, map_ofNat]
    rw [h1, hc1, hc0]
    ring
  have h4pos : (0 : F₂) < 4 * (q.map f.toRingHom).eval t := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hpos_f
  exact pos_of_mul_pos_right h4pos (by positivity)

private theorem poly_map_eval_eq {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    {p : F₁[X]} {Q : Multiset F₁[X]}
    (hfac : p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod * Q.prod)
    (f : F₁ →+* F₂) (t : F₂) :
    (p.map f).eval t = f p.leadingCoeff * (p.roots.map fun r ↦ t - f r).prod *
      (Q.map fun q ↦ (q.map f).eval t).prod := by
  conv_lhs => rw [hfac]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Polynomial.eval_sub, Polynomial.eval_X]

private theorem eq_top_of_maximal {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (M : PartialEmb R) (hM : Maximal (fun _ ↦ True) M) :
    M.sub = ⊤ := by
  have _ : IsRealClosed M.sub := isRealClosed_of_maximal M hM
  by_contra hnt
  have hx_ex : ∃ x : R, x ∉ M.sub := by
    by_contra h
    push Not at h
    exact hnt (eq_top_iff.mpr fun x _ ↦ h x)
  obtain ⟨x, hx⟩ := hx_ex
  let L : Set SurrealNumber.{u} := Set.range (fun a : {a : M.sub // (a : R) < x} ↦ M.hom a.1)
  let U : Set SurrealNumber.{u} := Set.range (fun b : {b : M.sub // x < (b : R)} ↦ M.hom b.1)
  have _ : Small.{u} L := small_range _
  have _ : Small.{u} U := small_range _
  have hLU : SetLtSet L U := by
    rw [setLtSet_def]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hom_strictMono M.hom (show a.1 < b.1 from a.2.trans b.2)
  let m : SurrealNumber.{u} := mediator L U hLU
  have hm_int := mem_setOpenInterval_iff.mp (mediator_mem_setOpenInterval hLU)
  have hcut : ∀ r : M.sub, x - (r : R) ≠ 0 ∧ m - M.hom r ≠ 0 ∧
      (0 < x - (r : R) ↔ 0 < m - M.hom r) := by
    intro r
    have hne : x - (r : R) ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ r.2)
    have h1 : (r : R) < x → M.hom r < m := fun hlt ↦
      (setLtEl_def.mp hm_int.1) (M.hom r) ⟨⟨r, hlt⟩, rfl⟩
    have h2 : x < (r : R) → m < M.hom r := fun hgt ↦
      (elLtSet_def.mp hm_int.2) (M.hom r) ⟨⟨r, hgt⟩, rfl⟩
    have hiff : 0 < x - (r : R) ↔ 0 < m - M.hom r := by
      constructor <;> intro hpos
      · exact sub_pos.mpr (h1 (sub_pos.mp hpos))
      · rcases lt_trichotomy (r : R) x with hlt | heq | hgt
        · exact sub_pos.mpr hlt
        · exact absurd heq.symm (sub_ne_zero.mp hne)
        · exact absurd (sub_pos.mp hpos) (lt_asymm (h2 hgt))
    refine ⟨hne, fun hm0 ↦ ?_, hiff⟩
    rcases lt_trichotomy (r : R) x with hlt | heq | hgt
    · exact (h1 hlt).ne (sub_eq_zero.mp hm0).symm
    · exact hx (heq ▸ r.2)
    · exact (h2 hgt).ne (sub_eq_zero.mp hm0)
  let subtypeHom : M.sub →+*o R :=
    { toRingHom := M.sub.subtype
      monotone' := fun _ _ h ↦ h }
  have hpoly : ∀ p : M.sub[X], p ≠ 0 →
      (p.map M.sub.subtype).eval x ≠ 0 ∧ (p.map M.hom.toRingHom).eval m ≠ 0 ∧
        (0 < (p.map M.sub.subtype).eval x ↔ 0 < (p.map M.hom.toRingHom).eval m) := by
    intro p hp
    obtain ⟨Q, hQ, hfac⟩ := Polynomial.exists_prod_linear_mul_quadratics_of_isRealClosed hp
    have hlin := multiset_prod_sign_iff p.roots (fun r ↦ x - (r : R)) (fun r ↦ m - M.hom r)
      fun r _ ↦ hcut r
    have hquad := multiset_prod_sign_iff Q (fun q ↦ (q.map M.sub.subtype).eval x)
      (fun q ↦ (q.map M.hom.toRingHom).eval m) fun q hq ↦ by
        obtain ⟨hqm, hqi, hqd⟩ := hQ q hq
        have h1 := irreducible_quadratic_eval_pos hqm hqi hqd subtypeHom x
        have h2 := irreducible_quadratic_eval_pos hqm hqi hqd M.hom m
        exact ⟨h1.ne', h2.ne', iff_of_true h1 h2⟩
    have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hlc_pos : 0 < (p.leadingCoeff : R) ↔ 0 < M.hom p.leadingCoeff := by
      have hR : 0 < (p.leadingCoeff : R) ↔ 0 < p.leadingCoeff := Iff.rfl
      have hS : 0 < M.hom p.leadingCoeff ↔ 0 < p.leadingCoeff := by
        simpa only [map_zero] using (hom_strictMono M.hom).lt_iff_lt (a := (0 : M.sub))
      exact hR.trans hS.symm
    have htwo := multiset_prod_sign_iff (0 ::ₘ 1 ::ₘ 2 ::ₘ (0 : Multiset (Fin 3)))
      (fun i : Fin 3 ↦ match i with
        | 0 => (p.leadingCoeff : R)
        | 1 => (p.roots.map fun r : M.sub ↦ x - (r : R)).prod
        | 2 => (Q.map fun q : M.sub[X] ↦ (q.map M.sub.subtype).eval x).prod)
      (fun i : Fin 3 ↦ match i with
        | 0 => M.hom p.leadingCoeff
        | 1 => (p.roots.map fun r : M.sub ↦ m - M.hom r).prod
        | 2 => (Q.map fun q : M.sub[X] ↦ (q.map M.hom.toRingHom).eval m).prod)
      (fun i _ ↦ by
        fin_cases i
        · refine ⟨Subtype.coe_ne_coe.mpr hlc_ne, ?_, hlc_pos⟩
          simpa only [map_zero] using (hom_strictMono M.hom).injective.ne hlc_ne
        · exact hlin
        · exact hquad)
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
      mul_one, ← mul_assoc] at htwo
    have hr : ∀ r : M.sub, M.hom.toRingHom r = M.hom r := fun _ ↦ rfl
    rw [poly_map_eval_eq hfac M.sub.subtype x, poly_map_eval_eq hfac M.hom.toRingHom m]
    simpa only [Subfield.coe_subtype, hr] using htwo
  let evR (p : M.sub[X]) : R := (p.map M.sub.subtype).eval x
  let evS (p : M.sub[X]) : SurrealNumber.{u} := (p.map M.hom.toRingHom).eval m
  let Uset : Set R := {z : R | ∃ p q : M.sub[X], q ≠ 0 ∧ z = evR p / evR q}
  let T : Subfield R :=
    { carrier := Uset
      zero_mem' := ⟨0, 1, one_ne_zero, by simp [evR]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp [evR]⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        have h1 := (hpoly q₁ hq₁).1
        have h2 := (hpoly q₂ hq₂).1
        simp only [evR, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul]
        field_simp [h1, h2]
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        refine ⟨-p, q, hq, ?_⟩
        simp [evR, neg_div]
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        simp only [evR, Polynomial.map_mul, Polynomial.eval_mul]
        ring
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp
          simp only [evR, Polynomial.map_zero, Polynomial.eval_zero, zero_div]
          exact ⟨0, 1, one_ne_zero, by simp [evR]⟩
        · exact ⟨q, p, hp, by simp [inv_div]⟩ }
  have hev_wd : ∀ p₁ q₁ p₂ q₂ : M.sub[X], q₁ ≠ 0 → q₂ ≠ 0 →
      evR p₁ / evR q₁ = evR p₂ / evR q₂ → evS p₁ / evS q₁ = evS p₂ / evS q₂ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
    have hq₁R := (hpoly q₁ hq₁).1; have hq₂R := (hpoly q₂ hq₂).1
    have hq₁S := (hpoly q₁ hq₁).2.1; have hq₂S := (hpoly q₂ hq₂).2.1
    have hdiffR : evR (p₁ * q₂ - p₂ * q₁) = 0 := by
      simp only [evR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
        Polynomial.eval_mul]
      rw [div_eq_div_iff hq₁R hq₂R] at heq
      exact sub_eq_zero.mpr heq
    have hpol0 : p₁ * q₂ - p₂ * q₁ = 0 := by_contra fun hne ↦ (hpoly _ hne).1 hdiffR
    have hdiffS : evS p₁ * evS q₂ = evS p₂ * evS q₁ := by
      have h0 : evS (p₁ * q₂ - p₂ * q₁) = 0 := by rw [hpol0]; simp [evS]
      simp only [evS, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
        Polynomial.eval_mul] at h0
      exact sub_eq_zero.mp h0
    exact (div_eq_div_iff hq₁S hq₂S).mpr hdiffS
  have hev_pos : ∀ p q : M.sub[X], q ≠ 0 → (0 < evR p / evR q ↔ 0 < evS p / evS q) := by
    intro p q hq
    by_cases hp : p = 0
    · subst hp; simp [evR, evS]
    have hmul : p * q ≠ 0 := mul_ne_zero hp hq
    have hqR := (hpoly q hq).1; have hqS := (hpoly q hq).2.1
    have hiffR : 0 < evR p / evR q ↔ 0 < evR (p * q) := by
      rw [div_eq_mul_inv, show evR (p * q) = evR p * evR q by simp [evR]]
      rw [show evR p * (evR q)⁻¹ = (evR p * evR q) * ((evR q)⁻¹) ^ 2 by
        field_simp [hqR]]
      exact mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (inv_ne_zero hqR))
    have hiffS : 0 < evS p / evS q ↔ 0 < evS (p * q) := by
      rw [div_eq_mul_inv, show evS (p * q) = evS p * evS q by simp [evS]]
      rw [show evS p * (evS q)⁻¹ = (evS p * evS q) * ((evS q)⁻¹) ^ 2 by
        field_simp [hqS]]
      exact mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (inv_ne_zero hqS))
    exact hiffR.trans ((hpoly (p * q) hmul).2.2.trans hiffS.symm)
  classical
  let φT_fun (z : T) : SurrealNumber.{u} :=
    let h := z.2
    let p := h.choose
    let q := h.choose_spec.choose
    evS p / evS q
  have hφT_eval : ∀ (z : T) (p q : M.sub[X]), q ≠ 0 → z.1 = evR p / evR q →
      φT_fun z = evS p / evS q := fun z p q hq hz ↦ by
    dsimp only [φT_fun]
    have hz_eq := z.2.choose_spec.choose_spec
    exact hev_wd _ _ p q hz_eq.1 hq (hz_eq.2.symm.trans hz)
  let φT : T →+*o SurrealNumber.{u} :=
    { toFun := φT_fun
      map_one' := by
        rw [hφT_eval 1 1 1 one_ne_zero (by simp [evR])]
        simp [evS]
      map_zero' := by
        rw [hφT_eval 0 0 1 one_ne_zero (by simp [evR])]
        simp [evS]
      map_add' := fun a b ↦ by
        obtain ⟨p₁, q₁, hq₁, ha⟩ := a.2
        obtain ⟨p₂, q₂, hq₂, hb⟩ := b.2
        rw [hφT_eval a p₁ q₁ hq₁ ha, hφT_eval b p₂ q₂ hq₂ hb]
        have hq₁R := (hpoly q₁ hq₁).1; have hq₂R := (hpoly q₂ hq₂).1
        have hq₁S := (hpoly q₁ hq₁).2.1; have hq₂S := (hpoly q₂ hq₂).2.1
        rw [hφT_eval (a + b) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) (mul_ne_zero hq₁ hq₂) (by
          change a.1 + b.1 = _; rw [ha, hb]
          simp only [evR, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
            Polynomial.eval_mul]
          field_simp [hq₁R, hq₂R])]
        simp only [evS, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul]
        field_simp [hq₁S, hq₂S]
      map_mul' := fun a b ↦ by
        obtain ⟨p₁, q₁, hq₁, ha⟩ := a.2
        obtain ⟨p₂, q₂, hq₂, hb⟩ := b.2
        rw [hφT_eval a p₁ q₁ hq₁ ha, hφT_eval b p₂ q₂ hq₂ hb]
        rw [hφT_eval (a * b) (p₁ * p₂) (q₁ * q₂) (mul_ne_zero hq₁ hq₂) (by
          change a.1 * b.1 = _; rw [ha, hb]
          simp only [evR, Polynomial.map_mul, Polynomial.eval_mul]
          ring)]
        simp only [evS, Polynomial.map_mul, Polynomial.eval_mul]
        ring
      monotone' := fun a b hab ↦ by
        rw [← sub_nonneg]
        obtain ⟨p, q, hq, hsub⟩ := (b - a).2
        have hnonneg : (0 : R) ≤ evR p / evR q := hsub ▸ sub_nonneg.mpr hab
        have hdiff : φT_fun b - φT_fun a = φT_fun (b - a) := by
          obtain ⟨p₁, q₁, hq₁, ha⟩ := a.2
          obtain ⟨p₂, q₂, hq₂, hb⟩ := b.2
          have hq₁S := (hpoly q₁ hq₁).2.1; have hq₂S := (hpoly q₂ hq₂).2.1
          have hq₁R := (hpoly q₁ hq₁).1; have hq₂R := (hpoly q₂ hq₂).1
          rw [hφT_eval (b - a) (p₂ * q₁ - p₁ * q₂) (q₂ * q₁) (mul_ne_zero hq₂ hq₁) (by
            change b.1 - a.1 = _; rw [hb, ha]
            simp only [evR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
              Polynomial.eval_mul]
            field_simp [hq₁R, hq₂R]), hφT_eval b p₂ q₂ hq₂ hb, hφT_eval a p₁ q₁ hq₁ ha]
          simp only [evS, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
            Polynomial.eval_mul]
          field_simp [hq₁S, hq₂S]
        rw [hdiff, hφT_eval (b - a) p q hq hsub]
        rcases hnonneg.eq_or_lt with h0 | hpos
        · have hev0 : evR p = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right (hpoly q hq).1
          have hp0 : p = 0 := by_contra fun hp ↦ (hpoly p hp).1 hev0
          subst hp0
          simp [evS]
        · exact ((hev_pos p q hq).mp hpos).le }
  have hMT : M ≤ ⟨T, φT⟩ :=
    ⟨fun a ha ↦ ⟨C ⟨a, ha⟩, 1, one_ne_zero, by simp [evR]⟩, fun a ↦ by
      change φT_fun ⟨a.1, _⟩ = M.hom a
      rw [hφT_eval ⟨a.1, _⟩ (C a) 1 one_ne_zero (by
        simp only [evR, Polynomial.map_C, Polynomial.eval_C, Polynomial.map_one,
          Polynomial.eval_one, div_one]
        rfl)]
      simp only [evS, Polynomial.map_C, Polynomial.eval_C, Polynomial.map_one,
        Polynomial.eval_one, div_one]
      rfl⟩
  have hge := hM.le_of_ge trivial hMT
  have hxT : x ∈ T := ⟨X, 1, one_ne_zero, by simp [evR]⟩
  exact hx (hge.1 hxT)

/-- Every set-sized ordered field `K : Type u` embeds into `SurrealNumber.{u}` as an ordered field
(`Conway.tex` lines 866–867). -/
theorem exists_orderRingHom_of_orderedField (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : Nonempty (K →+*o SurrealNumber.{u}) := by
  let R : Type u := RealClosure K
  have hbot : ∃ M : PartialEmb R, botEmb R ≤ M ∧ Maximal (fun _ : PartialEmb R ↦ True) M :=
    zorn_le_nonempty₀ (Set.univ : Set (PartialEmb R))
      (fun c _ hc y hy ↦ let ⟨ub, hub⟩ := exists_upperBound_chain c hc y hy
        ⟨ub, trivial, hub⟩) (botEmb R) trivial
  obtain ⟨M, _, hM⟩ := hbot
  have htop : M.sub = ⊤ := eq_top_of_maximal M hM
  let embKR : K →+*o R :=
    { toRingHom := algebraMap K R
      monotone' := (RealClosure.algebraMap_strictMono K).monotone }
  let embRS : R →+*o SurrealNumber.{u} :=
    { toFun := fun r ↦ M.hom ⟨r, htop.symm ▸ Subfield.mem_top r⟩
      map_one' := map_one M.hom
      map_zero' := map_zero M.hom
      map_add' := fun a b ↦ map_add M.hom ⟨a, _⟩ ⟨b, _⟩
      map_mul' := fun a b ↦ map_mul M.hom ⟨a, _⟩ ⟨b, _⟩
      monotone' := fun _ _ h ↦ hom_mono M.hom h }
  exact ⟨embRS.comp embKR⟩

end UniversalEmbedding

end SurrealNumber

end Papers.arxiv_2101_11790
