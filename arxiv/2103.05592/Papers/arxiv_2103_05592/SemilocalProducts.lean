module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virgilio P. Sison, Charles R. Repizo,
   "One-Sided $k$-Orthogonal Matrices Over Finite Semi-Local Rings And Their Codes",
   arXiv:2103.05592 (v2), https://arxiv.org/abs/2103.05592. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarDistance.Orthogonal
public import PaperLib.RingTheory.LocalRing.Semilocal.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.RingTheory.ZMod.LocalRing
public import Papers.arxiv_2103_05592.Transport

import PaperLib.Data.ZMod.LocalStructure
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Semi-Local Ring Properties and Chinese Remainder Product Decompositions

This module formalizes the general linear group order formula, finite semi-local and chain ring
properties, idempotent characterizations and counts, Chinese Remainder product decompositions of
orthogonal groups and one-sided $k$-orthogonal matrix semigroups, and concrete splittings over
$\mathcal{R}_2 = \mathbb{F}_2 + v\mathbb{F}_2$, $\mathbb{Z}_6$,
$\mathbb{F}_{2^r} + v\mathbb{F}_{2^r}$ ($v^2 = v$), and
$\mathbb{F}_{p^r} + v\mathbb{F}_{p^r}$ ($v^2 = 1$) from Sison and Repizo (`arXiv:2103.05592v2`).

## Main declarations

* `card_GL_fin_field`: order formula $|GL_n(\mathbb{F}_q)| = q^{n(n-1)/2}\prod_{i=1}^n (q^i - 1)$.
* `isSemilocalRing_r2`, `not_isLocalRing_r2`, `r2_maximal_coprime_ideals`, `jacobson_r2_eq_bot`,
  `isSemilocalRing_zmod_six_paper`, `not_isLocalRing_zmod_six_paper`,
  `zmod_six_maximal_coprime_ideals`, `jacobson_zmod_six_eq_bot`, `isLocalRing_zmod_prime_pow`,
  `maximalIdeal_zmod_prime_pow`, `ideals_linearOrder_zmod_prime_pow`: §2.2 ring structure results.
* `isIdempotentElem_pi_iff`, `isIdempotentElem_prod_iff`,
  `isIdempotentElem_eq_zero_or_one_of_isLocalRing`, `zmod_six_idempotents_iff`,
  `not_forall_isIdempotentElem_zmod_six`, `card_idempotent_zmod`: §2.2 idempotent results.
* `glQuotientJacobsonMulEquiv`, `orthogonalGroupQuotientJacobsonMulEquiv`,
  `leftKOrthogonalQuotientJacobsonMulEquiv`, `rightKOrthogonalQuotientJacobsonMulEquiv`,
  `twoSidedKOrthogonalQuotientJacobsonMulEquiv`, `glSemilocalMulEquivOfJacobsonEqBot`,
  `natCard_gl_semilocal_of_jacobson_eq_bot`,
  `orthogonalGroupSemilocalMulEquivOfJacobsonEqBot`,
  `natCard_orthogonalGroup_semilocal_of_jacobson_eq_bot`,
  `leftKOrthogonalSemilocalMulEquivOfJacobsonEqBot`,
  `rightKOrthogonalSemilocalMulEquivOfJacobsonEqBot`,
  `twoSidedKOrthogonalSemilocalMulEquivOfJacobsonEqBot`,
  `natCard_leftKOrthogonal_semilocal_of_jacobson_eq_bot`,
  `natCard_rightKOrthogonal_semilocal_of_jacobson_eq_bot`,
  `natCard_twoSidedKOrthogonal_semilocal_of_jacobson_eq_bot`: §3.2 CRT decompositions and counts.
* `card_orthogonalGroup_fin_two_zmod_two`, `card_orthogonalGroup_fin_two_zmod_three_paper`,
  `orthogonalGroupFinTwoZModSixEquivZMod2ProdDihedral4`,
  `leftKOrthogonalQuadraticUnitSquareMulEquiv`,
  `leftKOrthogonalQuadraticUnitSquareDisplayMulEquiv`, and concrete §3.2 splittings for
  $\mathcal{R}_2$, $\mathbb{Z}_6$, and quadratic extensions.

## Formalization Notes

Passing from Theorem 2.1 ($M_n(R / \bigcap_j I_j) \cong \prod_j M_n(R / I_j)$) to $O_n(R)$ and
$LO_n(k, R)$ requires $\mathrm{Jac}(R) = 0$ (satisfied in all §3.2 examples); in general the
splitting holds over $R / \mathrm{Jac}(R)$. Both forms are proved here; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05592

open Matrix
open PaperLib (IsSemilocalRing)

/-- Scoped decidability of `IsIdempotentElem` on types with decidable equality. -/
scoped instance instDecidablePredIsIdempotentElem {M : Type*} [Mul M] [DecidableEq M] :
    DecidablePred (IsIdempotentElem : M → Prop) :=
  fun a ↦ inferInstanceAs (Decidable (a * a = a))

open scoped Papers.arxiv_2103_05592

/-! ### 1. Order formula for `GL_n(F)` over a finite field -/

/-- Over a finite field `F` of order `q`,
`|GL_n(F)| = q^(n(n-1)/2) * ∏_{i=0}^{n-1} (q^(i+1) - 1)`. -/
theorem card_GL_fin_field (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Matrix.GeneralLinearGroup (Fin n) F)] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.range n, (Fintype.card F ^ (i + 1) - 1) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field,
    Fin.prod_univ_eq_prod_range (fun j ↦ Fintype.card F ^ n - Fintype.card F ^ j) n]
  set q := Fintype.card F; clear! F
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ' (fun i ↦ q ^ (n + 1) - q ^ i) n]
    have hpull : ∏ x ∈ Finset.range n, (q ^ (n + 1) - q ^ (x + 1)) =
        q ^ n * ∏ x ∈ Finset.range n, (q ^ n - q ^ x) := by
      rw [show (∏ x ∈ Finset.range n, (q ^ (n + 1) - q ^ (x + 1))) =
          ∏ x ∈ Finset.range n, (q * (q ^ n - q ^ x)) from
        Finset.prod_congr rfl fun x _ ↦ by rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hexp : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        simp only [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
    rw [hpull, ih, pow_zero, Finset.prod_range_succ, Nat.add_sub_cancel, ← mul_assoc,
      ← mul_assoc, ← pow_add, hexp, mul_assoc]

/-! ### 2. Private helpers for binary field products -/

section FieldProdHelpers
section TwoFields
variable {S F₁ F₂ : Type*} [CommRing S] [Field F₁] [Field F₂]

private lemma span_eq_ker_snd_comp (e : S ≃+* F₁ × F₂) {x : S} (hx₁ : IsUnit (e x).1)
    (hx₂ : (e x).2 = 0) :
    Ideal.span ({x} : Set S) = RingHom.ker ((RingHom.snd F₁ F₂).comp e.toRingHom) := by
  ext y; rw [Ideal.mem_span_singleton, RingHom.mem_ker]
  simp only [RingHom.comp_apply, RingHom.coe_snd]
  refine ⟨fun ⟨r, hr⟩ ↦ by simp [hr, hx₂], fun hy ↦ ?_⟩
  change (e y).2 = 0 at hy
  exact ⟨e.symm (((e x).1)⁻¹ * (e y).1, 0),
    e.injective (Prod.ext (by simp [mul_inv_cancel_left₀ hx₁.ne_zero]) (by simp [hx₂, hy]))⟩
private lemma isMaximal_of_span_fst_unit (e : S ≃+* F₁ × F₂) {x : S} (hx₁ : IsUnit (e x).1)
    (hx₂ : (e x).2 = 0) : (Ideal.span ({x} : Set S)).IsMaximal :=
  span_eq_ker_snd_comp e hx₁ hx₂ ▸
    RingHom.ker_isMaximal_of_surjective _ (Prod.snd_surjective.comp e.surjective)
private lemma isMaximal_of_span_snd_unit (e : S ≃+* F₁ × F₂) {y : S} (hy₁ : (e y).1 = 0)
    (hy₂ : IsUnit (e y).2) : (Ideal.span ({y} : Set S)).IsMaximal :=
  isMaximal_of_span_fst_unit (e.trans RingEquiv.prodComm) hy₂ hy₁
private lemma span_ne_span_of_prod_split (e : S ≃+* F₁ × F₂) {x y : S} (hx₁ : IsUnit (e x).1)
    (hy₁ : (e y).1 = 0) (hy₂ : IsUnit (e y).2) :
    Ideal.span ({x} : Set S) ≠ Ideal.span ({y} : Set S) := fun hEq ↦ by
  have hx : x ∈ Ideal.span ({y} : Set S) := hEq ▸ Ideal.subset_span (Set.mem_singleton x)
  rw [span_eq_ker_snd_comp (e.trans RingEquiv.prodComm) hy₂ hy₁, RingHom.mem_ker] at hx
  exact hx₁.ne_zero hx
private lemma isMaximal_iff_of_prod_split (e : S ≃+* F₁ × F₂) {x y : S} (hx₁ : IsUnit (e x).1)
    (hx₂ : (e x).2 = 0) (hy₁ : (e y).1 = 0) (hy₂ : IsUnit (e y).2) (M : Ideal S) :
    M.IsMaximal ↔ M = Ideal.span ({x} : Set S) ∨ M = Ideal.span ({y} : Set S) := by
  have hMx := isMaximal_of_span_fst_unit e hx₁ hx₂
  have hMy := isMaximal_of_span_snd_unit e hy₁ hy₂
  refine ⟨fun hM ↦ ?_, fun h ↦ h.elim (· ▸ hMx) (· ▸ hMy)⟩
  have hxy : x * y = 0 := e.injective (by ext <;> simp [hx₂, hy₁])
  exact (hM.isPrime.mem_or_mem (hxy ▸ M.zero_mem : x * y ∈ M)).imp
    (fun hxM ↦ (hMx.eq_of_le hM.ne_top ((Ideal.span_singleton_le_iff_mem M).mpr hxM)).symm)
    (fun hyM ↦ (hMy.eq_of_le hM.ne_top ((Ideal.span_singleton_le_iff_mem M).mpr hyM)).symm)
private lemma proper_nontrivial_ideal_iff_of_prod_split (e : S ≃+* F₁ × F₂) {x y : S}
    (hx₁ : IsUnit (e x).1) (hx₂ : (e x).2 = 0) (hy₁ : (e y).1 = 0) (hy₂ : IsUnit (e y).2)
    (I : Ideal S) :
    (I ≠ ⊥ ∧ I ≠ ⊤) ↔ I = Ideal.span ({x} : Set S) ∨ I = Ideal.span ({y} : Set S) := by
  have hMx := isMaximal_of_span_fst_unit e hx₁ hx₂
  have hMy := isMaximal_of_span_snd_unit e hy₁ hy₂
  refine ⟨fun ⟨hbot, htop⟩ ↦ ?_, ?_⟩
  · obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    by_cases hz1 : (e z).1 = 0
    · have hz2 : (e z).2 ≠ 0 := fun h2 ↦ hz0 (e.injective (by ext <;> simp [hz1, h2]))
      have hyI : y ∈ I := (e.injective (Prod.ext (by simp [hz1, hy₁])
        (by simp [mul_assoc, inv_mul_cancel₀ hz2])) : y = e.symm (0, (e y).2 * ((e z).2)⁻¹) * z) ▸
        I.mul_mem_left _ hzI
      exact Or.inr (hMy.eq_of_le htop ((Ideal.span_singleton_le_iff_mem I).mpr hyI)).symm
    · by_cases hz2 : (e z).2 = 0
      · have hxI : x ∈ I := (e.injective (Prod.ext (by simp [mul_assoc, inv_mul_cancel₀ hz1])
          (by simp [hz2, hx₂])) : x = e.symm ((e x).1 * ((e z).1)⁻¹, 0) * z) ▸
          I.mul_mem_left _ hzI
        exact Or.inl (hMx.eq_of_le htop ((Ideal.span_singleton_le_iff_mem I).mpr hxI)).symm
      · exact False.elim (htop ((Ideal.eq_top_iff_one I).mpr ((e.injective (Prod.ext
          (by simp [inv_mul_cancel₀ hz1]) (by simp [inv_mul_cancel₀ hz2])) :
          (1 : S) = e.symm (((e z).1)⁻¹, ((e z).2)⁻¹) * z) ▸ I.mul_mem_left _ hzI)))
  · rintro (rfl | rfl)
    · exact ⟨fun hb ↦ hx₁.ne_zero
        (by simp [Ideal.mem_bot.mp (hb ▸ Ideal.subset_span (Set.mem_singleton x))]), hMx.ne_top⟩
    · exact ⟨fun hb ↦ hy₂.ne_zero
        (by simp [Ideal.mem_bot.mp (hb ▸ Ideal.subset_span (Set.mem_singleton y))]), hMy.ne_top⟩
private lemma natCard_span_fst_unit (e : S ≃+* F₁ × F₂) {x : S} (hx₁ : IsUnit (e x).1)
    (hx₂ : (e x).2 = 0) : Nat.card (Ideal.span ({x} : Set S)) = Nat.card F₁ :=
  Nat.card_congr
    { toFun := fun z ↦ (e z.1).1
      invFun := fun a ↦ ⟨e.symm (a, 0), by
        rw [span_eq_ker_snd_comp e hx₁ hx₂, RingHom.mem_ker]; simp⟩
      left_inv := fun z ↦ Subtype.ext <| e.injective <| by
        have hz : z.1 ∈ RingHom.ker ((RingHom.snd F₁ F₂).comp e.toRingHom) :=
          span_eq_ker_snd_comp e hx₁ hx₂ ▸ z.2
        rw [RingHom.mem_ker] at hz; ext <;> simp_all
      right_inv := fun a ↦ by simp }
private lemma natCard_span_snd_unit (e : S ≃+* F₁ × F₂) {y : S} (hy₁ : (e y).1 = 0)
    (hy₂ : IsUnit (e y).2) : Nat.card (Ideal.span ({y} : Set S)) = Nat.card F₂ :=
  natCard_span_fst_unit (e.trans RingEquiv.prodComm) hy₂ hy₁
private lemma jacobson_eq_bot_of_prod_fields (e : S ≃+* F₁ × F₂) : Ring.jacobson S = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]
  have hprod : Ring.jacobson (F₁ × F₂) = ⊥ := by
    rw [PaperLib.Ring.jacobson_prod, PaperLib.IsSimpleRing.jacobson_eq_bot (R := F₁),
      PaperLib.IsSimpleRing.jacobson_eq_bot (R := F₂)]
    ext p; simp
  have he : Ideal.Quotient.mk (Ring.jacobson (F₁ × F₂)) (e x) = 0 := by
    rw [← PaperLib.RingEquiv.quotientJacobson_mk e x,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, hprod, Ideal.mem_bot] at he
  exact e.injective (he.trans (map_zero e).symm)
end TwoFields

private lemma natCard_isUnit_of_equiv_prod_field {S F : Type*} [CommRing S] [Field F] [Fintype F]
    (e : S ≃+* F × F) : Nat.card {x : S // IsUnit x} = (Fintype.card F - 1) ^ 2 := by
  classical
  have heq1 : {x : S // IsUnit x} ≃ Sˣ :=
    { toFun := fun x ↦ x.2.unit, invFun := fun u ↦ ⟨↑u, u.isUnit⟩,
      left_inv := fun x ↦ Subtype.ext x.2.unit_spec, right_inv := fun _ ↦ Units.ext rfl }
  have heq2 : Sˣ ≃ Fˣ × Fˣ := ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  rw [Nat.card_congr (heq1.trans heq2), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_units, sq]
private lemma natCard_zeroDivisors_of_equiv_prod_field {S F : Type*} [CommRing S] [Field F]
    [Fintype F] (e : S ≃+* F × F) :
    Nat.card {x : S // x ≠ 0 ∧ x ∉ nonZeroDivisors S} = 2 * (Fintype.card F - 1) := by
  classical
  have hzd : ∀ (e' : S ≃+* F × F) (x : S), (e' x).1 ≠ 0 → (e' x).2 = 0 →
      x ≠ 0 ∧ x ∉ nonZeroDivisors S := fun e' x h1 h2 ↦
    ⟨fun hx0 ↦ h1 (by simp [hx0]), fun hxzd ↦ one_ne_zero (congrArg Prod.snd (by
      simpa [(mem_nonZeroDivisors_iff.mp hxzd).1 _
        (e'.injective (by ext <;> simp [h2]) : x * e'.symm (0, 1) = 0)] using
        (e'.apply_symm_apply (0, 1)).symm : ((0 : F), (1 : F)) = 0))⟩
  have hmem : ∀ x : S, (x ≠ 0 ∧ x ∉ nonZeroDivisors S) ↔
      ((e x).1 ≠ 0 ∧ (e x).2 = 0) ∨ ((e x).1 = 0 ∧ (e x).2 ≠ 0) := fun x ↦
    ⟨fun ⟨hx0, hxzd⟩ ↦ by
      by_cases h1 : (e x).1 = 0
      · exact Or.inr ⟨h1, fun h2 ↦ hx0 (e.injective (by ext <;> simp [h1, h2]))⟩
      · refine Or.inl ⟨h1, ?_⟩; by_contra h2
        have hux : IsUnit x := by
          simpa using (Prod.isUnit_iff.mpr ⟨Ne.isUnit h1, Ne.isUnit h2⟩).map e.symm.toMonoidHom
        exact hxzd hux.mem_nonZeroDivisors,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hzd e x h1 h2)
        (fun ⟨h1, h2⟩ ↦ hzd (e.trans RingEquiv.prodComm) x h2 h1)⟩
  let φ : Fˣ ⊕ Fˣ ≃ {x : S // x ≠ 0 ∧ x ∉ nonZeroDivisors S} :=
    { toFun := Sum.elim
        (fun u ↦ ⟨e.symm (↑u, 0), (hmem _).mpr (Or.inl ⟨by simp [u.ne_zero], by simp⟩)⟩)
        (fun u ↦ ⟨e.symm (0, ↑u), (hmem _).mpr (Or.inr ⟨by simp, by simp [u.ne_zero]⟩)⟩)
      invFun := fun x ↦ if h1 : (e x.1).1 = 0 then Sum.inr (Units.mk0 (e x.1).2
          ((hmem x.1).mp x.2 |>.elim (fun h ↦ absurd h1 h.1) And.right))
        else Sum.inl (Units.mk0 (e x.1).1 h1)
      left_inv := fun s ↦ by rcases s with u | u <;> simp [u.ne_zero]
      right_inv := fun x ↦ by
        rcases (hmem x.1).mp x.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [h1, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr] <;>
          exact Subtype.ext (e.injective (by ext <;> simp [h1, h2])) }
  rw [← Nat.card_congr φ, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_units, two_mul]
private lemma natCard_ideals_units_zd_of_prod_field {S F : Type*} [CommRing S] [Field F]
    [Fintype F] (e : S ≃+* F × F) {x y : S} (hx₁ : IsUnit (e x).1) (hx₂ : (e x).2 = 0)
    (hy₁ : (e y).1 = 0) (hy₂ : IsUnit (e y).2) :
    Nat.card (Ideal.span ({x} : Set S)) = Fintype.card F ∧
      Nat.card (Ideal.span ({y} : Set S)) = Fintype.card F ∧
      Nat.card {z : S // IsUnit z} = (Fintype.card F - 1) ^ 2 ∧
      Nat.card {z : S // z ≠ 0 ∧ z ∉ nonZeroDivisors S} = 2 * (Fintype.card F - 1) :=
  ⟨(natCard_span_fst_unit e hx₁ hx₂).trans (Nat.card_eq_fintype_card),
    (natCard_span_snd_unit e hy₁ hy₂).trans (Nat.card_eq_fintype_card),
    natCard_isUnit_of_equiv_prod_field e, natCard_zeroDivisors_of_equiv_prod_field e⟩
end FieldProdHelpers

/-! ### 3. Semi-local rings, finite chain rings, and idempotents -/

section SemilocalAndIdempotents
private lemma r2EquivZMod2Prod_zero : r2EquivZMod2Prod 0 = (0, 0) := map_zero r2EquivZMod2Prod
private lemma r2EquivZMod2Prod_v : r2EquivZMod2Prod R2.v = (1, 0) := by
  ext <;> simp [R2.v_eq_omega]
private lemma r2EquivZMod2Prod_one_add_v : r2EquivZMod2Prod (1 + R2.v) = (0, 1) := by
  rw [show (1 : R2) + R2.v = ⟨1, 1⟩ by rw [R2.v_eq_omega]; ext <;> decide, r2EquivZMod2Prod_apply]
  decide

/-- The four-element Boolean ring `R2 = F₂ + v F₂` is semi-local. -/
theorem isSemilocalRing_r2 : IsSemilocalRing R2 :=
  PaperLib.RingEquiv.isSemilocalRing r2EquivZMod2Prod.symm
/-- `R2 = F₂ + v F₂` is not a local ring. -/
theorem not_isLocalRing_r2 : ¬ IsLocalRing R2 := fun h ↦ by
  rcases h.isUnit_or_isUnit_of_add_one
      (by rw [R2.v_eq_omega]; ext <;> decide : R2.v + (1 + R2.v) = 1) with huv | hu1v
  · exact not_isUnit_zero (r2EquivZMod2Prod_v ▸ (Prod.isUnit_iff.mp (huv.map r2EquivZMod2Prod)).2)
  · exact not_isUnit_zero
      (r2EquivZMod2Prod_one_add_v ▸ (Prod.isUnit_iff.mp (hu1v.map r2EquivZMod2Prod)).1)
/-- `(v)` and `(1 + v)` are distinct coprime maximal ideals of `R2`. -/
theorem r2_maximal_coprime_ideals :
    (Ideal.span ({R2.v} : Set R2)).IsMaximal ∧ (Ideal.span ({1 + R2.v} : Set R2)).IsMaximal ∧
      IsCoprime (Ideal.span ({R2.v} : Set R2)) (Ideal.span ({1 + R2.v} : Set R2)) := by
  have hx1 : IsUnit (r2EquivZMod2Prod R2.v).1 := by rw [r2EquivZMod2Prod_v]; exact isUnit_one
  have hx2 : (r2EquivZMod2Prod R2.v).2 = 0 := by rw [r2EquivZMod2Prod_v]
  have hy1 : (r2EquivZMod2Prod (1 + R2.v)).1 = 0 := by rw [r2EquivZMod2Prod_one_add_v]
  have hy2 : IsUnit (r2EquivZMod2Prod (1 + R2.v)).2 := by
    rw [r2EquivZMod2Prod_one_add_v]; exact isUnit_one
  have hMv := isMaximal_of_span_fst_unit r2EquivZMod2Prod hx1 hx2
  have hM1v := isMaximal_of_span_snd_unit r2EquivZMod2Prod hy1 hy2
  exact ⟨hMv, hM1v, Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne hMv hM1v (span_ne_span_of_prod_split _ hx1 hy1 hy2))⟩
/-- The Jacobson radical of `R2` vanishes. -/
theorem jacobson_r2_eq_bot : Ring.jacobson R2 = ⊥ :=
  jacobson_eq_bot_of_prod_fields r2EquivZMod2Prod

/-- The ring `ZMod 6` is semi-local. -/
theorem isSemilocalRing_zmod_six_paper : IsSemilocalRing (ZMod 6) :=
  PaperLib.isSemilocalRing_zmod_six
/-- The ring `ZMod 6` is not a local ring. -/
theorem not_isLocalRing_zmod_six_paper : ¬ IsLocalRing (ZMod 6) :=
  PaperLib.isSemilocalRing_and_not_isLocalRing_zmod_six.2
/-- Canonical Chinese Remainder isomorphism `ZMod 6 ≃+* ZMod 2 × ZMod 3`. -/
def zmodSixRingEquiv : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
/-- `zmodSixRingEquiv` acts by reducing modulo `2` and modulo `3`. -/
theorem zmodSixRingEquiv_apply (x : ZMod 6) :
    zmodSixRingEquiv x = (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) x,
      ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x) := by fin_cases x <;> decide
/-- `(2)` and `(3)` are coprime maximal ideals of `ZMod 6`. -/
theorem zmod_six_maximal_coprime_ideals :
    (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6))).IsMaximal ∧
      (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))).IsMaximal ∧
      IsCoprime (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)))
        (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))) := by
  have h2 := ZMod.isMaximal_span_of_prime Nat.prime_two (by decide : 2 ∣ 6)
  have h3 := ZMod.isMaximal_span_of_prime Nat.prime_three (by decide : 3 ∣ 6)
  refine ⟨h2, h3,
    Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne h2 h3 fun hEq ↦ ?_)⟩
  rcases Ideal.mem_span_singleton.mp
      (hEq ▸ Ideal.subset_span (Set.mem_singleton (2 : ZMod 6))) with ⟨c, hc⟩
  revert c hc; decide
/-- The Jacobson radical of `ZMod 6` vanishes. -/
theorem jacobson_zmod_six_eq_bot : Ring.jacobson (ZMod 6) = ⊥ :=
  jacobson_eq_bot_of_prod_fields zmodSixRingEquiv

/-- For a prime `p` and positive integer `r`, `ZMod (p ^ r)` is a local ring. -/
theorem isLocalRing_zmod_prime_pow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    IsLocalRing (ZMod (p ^ r)) := inferInstance
/-- The unique maximal ideal of `ZMod (p ^ r)` (`p` prime, `r ≥ 1`) is generated by `p`. -/
theorem maximalIdeal_zmod_prime_pow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    IsLocalRing.maximalIdeal (ZMod (p ^ r)) = Ideal.span {(p : ZMod (p ^ r))} := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  exact (IsLocalRing.eq_maximalIdeal
    (ZMod.isMaximal_span_of_prime (Fact.out : p.Prime) (dvd_pow_self p (NeZero.ne r)))).symm
/-- `ZMod (p ^ r)` (`p` prime) is a finite chain ring: its ideals are linearly ordered. -/
theorem ideals_linearOrder_zmod_prime_pow (p r : ℕ) [Fact p.Prime]
    (I J : Ideal (ZMod (p ^ r))) : I ≤ J ∨ J ≤ I := by
  let f : ℤ →+* ZMod (p ^ r) := Int.castRingHom (ZMod (p ^ r))
  have hex : ∀ K : Ideal (ZMod (p ^ r)),
      ∃ k ≤ r, K.comap f = Ideal.span ({((p ^ k : ℕ) : ℤ)} : Set ℤ) := fun K ↦ by
    let g : ℕ := (Submodule.IsPrincipal.generator (K.comap f)).natAbs
    have hspan : K.comap f = Ideal.span ({(g : ℤ)} : Set ℤ) := by
      rw [← Submodule.IsPrincipal.span_singleton_generator (K.comap f),
        Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs _
    have hpr : ((p ^ r : ℕ) : ℤ) ∈ K.comap f := by
      rw [Ideal.mem_comap, show f ((p ^ r : ℕ) : ℤ) = ((p ^ r : ℕ) : ZMod (p ^ r)) from
        Int.cast_natCast _, ZMod.natCast_self]; exact K.zero_mem
    rw [hspan, Ideal.mem_span_singleton, Int.ofNat_dvd] at hpr
    obtain ⟨k, hkr, hg⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hpr
    exact ⟨k, hkr, hg ▸ hspan⟩
  have hsub : ∀ {K L : Ideal (ZMod (p ^ r))} {a b : ℕ},
      K.comap f = Ideal.span ({((p ^ a : ℕ) : ℤ)} : Set ℤ) →
      L.comap f = Ideal.span ({((p ^ b : ℕ) : ℤ)} : Set ℤ) → b ≤ a → K ≤ L :=
    fun hK hL hba x hx ↦ by
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x; change f z ∈ _
      rw [← Ideal.mem_comap, hL]
      exact Ideal.span_singleton_le_span_singleton.mpr
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hba)) (by rwa [← hK, Ideal.mem_comap])
  obtain ⟨i, _, hi⟩ := hex I; obtain ⟨j, _, hj⟩ := hex J
  exact (le_total i j).elim
    (fun hij ↦ Or.inr (hsub hj hi hij)) (fun hji ↦ Or.inl (hsub hi hj hji))

/-- A tuple in an indexed product is idempotent if and only if every coordinate is idempotent. -/
theorem isIdempotentElem_pi_iff {κ : Type*} {B : κ → Type*} [∀ j, Mul (B j)] {a : ∀ j, B j} :
    (∀ j, IsIdempotentElem (a j)) ↔ IsIdempotentElem a :=
  ⟨fun h ↦ funext fun j ↦ (h j).eq, fun h j ↦ congrFun h.eq j⟩
/-- A pair in a binary product is idempotent if and only if both coordinates are idempotent. -/
theorem isIdempotentElem_prod_iff {A B : Type*} [Mul A] [Mul B] {x : A × B} :
    (IsIdempotentElem x.1 ∧ IsIdempotentElem x.2) ↔ IsIdempotentElem x :=
  ⟨fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁.eq h₂.eq, fun h ↦ ⟨congrArg Prod.fst h.eq, congrArg Prod.snd h.eq⟩⟩
/-- In a commutative local ring, the only idempotents are `0` and `1`. -/
theorem isIdempotentElem_eq_zero_or_one_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    {a : R} (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  have hmul : a * (1 - a) = 0 := by rw [mul_sub, mul_one, ha.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel a 1) with hu | hu
  · exact Or.inr (sub_eq_zero.mp (by
      calc 1 - a = ↑hu.unit⁻¹ * (a * (1 - a)) := by rw [← mul_assoc, hu.val_inv_mul, one_mul]
        _ = 0 := by rw [hmul, mul_zero])).symm
  · exact Or.inl (by
      calc a = (a * (1 - a)) * ↑hu.unit⁻¹ := by rw [mul_assoc, hu.mul_val_inv, mul_one]
        _ = 0 := by rw [hmul, zero_mul])
/-- The idempotents of `ZMod 6` are precisely `0`, `1`, `3`, and `4`. -/
theorem zmod_six_idempotents_iff (x : ZMod 6) :
    IsIdempotentElem x ↔ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by revert x; decide
/-- `ZMod 6` is not a Boolean ring (not every element is idempotent). -/
theorem not_forall_isIdempotentElem_zmod_six : ¬ ∀ x : ZMod 6, IsIdempotentElem x := by decide
/-- Every element of `ZMod 2` is idempotent. -/
theorem isIdempotentElem_zmod_two (x : ZMod 2) : IsIdempotentElem x := by revert x; decide
/-- For any positive integer `n`, `ZMod n` has `2 ^ n.primeFactors.card` idempotent elements. -/
theorem card_idempotent_zmod (n : ℕ) [NeZero n] :
    Fintype.card {x : ZMod n // IsIdempotentElem x} = 2 ^ n.primeFactors.card := by
  let e := ZMod.equivPi n (NeZero.ne n)
  have he1 : {x : ZMod n // IsIdempotentElem x} ≃ ∀ p : n.primeFactors,
      {z : ZMod ((p : ℕ) ^ n.factorization (p : ℕ)) // IsIdempotentElem z} :=
    { toFun := fun x p ↦ ⟨e x.1 p, isIdempotentElem_pi_iff.mpr (x.2.map e) p⟩
      invFun := fun g ↦ ⟨e.symm fun p ↦ (g p).1,
        (isIdempotentElem_pi_iff.mp fun p ↦ (g p).2).map e.symm⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun g ↦ funext fun p ↦ Subtype.ext (congrFun (e.apply_symm_apply _) p) }
  have he2 : (∀ p : n.primeFactors,
      {z : ZMod ((p : ℕ) ^ n.factorization (p : ℕ)) // IsIdempotentElem z}) ≃
      (n.primeFactors → Bool) := Equiv.piCongrRight fun p ↦ by
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp⟩
    have : NeZero (n.factorization (p : ℕ)) := ⟨by
      have := (hp.dvd_iff_one_le_factorization (NeZero.ne n)).mp (Nat.dvd_of_mem_primeFactors p.2)
      omega⟩
    have : Fact (1 < (p : ℕ) ^ n.factorization (p : ℕ)) := ⟨one_lt_pow₀ hp.one_lt (NeZero.ne _)⟩
    exact { toFun := fun z ↦ decide (z.1 = 1)
            invFun := fun b ↦ if b then ⟨1, IsIdempotentElem.one⟩ else ⟨0, IsIdempotentElem.zero⟩
            left_inv := fun z ↦ by
              rcases isIdempotentElem_eq_zero_or_one_of_isLocalRing z.2 with h | h <;>
                (ext; simp [h])
            right_inv := fun b ↦ by cases b <;> simp }
  rw [Fintype.card_congr (he1.trans he2), Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
end SemilocalAndIdempotents

/-! ### 4. Chinese Remainder decompositions over semi-local rings -/

section SemilocalCRT
private def leftKOrthogonalSubsemigroupCongr {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {k₁ k₂ : R} (hk₁ : IsIdempotentElem k₁) (hk₂ : IsIdempotentElem k₂)
    (h : k₁ = k₂) :
    leftKOrthogonalSubsemigroup k₁ hk₁ ι ≃* leftKOrthogonalSubsemigroup k₂ hk₂ ι where
  toFun A := ⟨A.1, mem_leftKOrthogonalSubsemigroup.mpr
    (h ▸ mem_leftKOrthogonalSubsemigroup.mp A.2)⟩
  invFun A := ⟨A.1, mem_leftKOrthogonalSubsemigroup.mpr
    (h.symm ▸ mem_leftKOrthogonalSubsemigroup.mp A.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private def rightKOrthogonalSubsemigroupCongr {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {k₁ k₂ : R} (hk₁ : IsIdempotentElem k₁) (hk₂ : IsIdempotentElem k₂)
    (h : k₁ = k₂) :
    rightKOrthogonalSubsemigroup k₁ hk₁ ι ≃* rightKOrthogonalSubsemigroup k₂ hk₂ ι where
  toFun A := ⟨A.1, mem_rightKOrthogonalSubsemigroup.mpr
    (h ▸ mem_rightKOrthogonalSubsemigroup.mp A.2)⟩
  invFun A := ⟨A.1, mem_rightKOrthogonalSubsemigroup.mpr
    (h.symm ▸ mem_rightKOrthogonalSubsemigroup.mp A.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private def twoSidedKOrthogonalSubsemigroupCongr {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {k₁ k₂ : R} (hk₁ : IsIdempotentElem k₁) (hk₂ : IsIdempotentElem k₂)
    (h : k₁ = k₂) :
    twoSidedKOrthogonalSubsemigroup k₁ hk₁ ι ≃*
      twoSidedKOrthogonalSubsemigroup k₂ hk₂ ι where
  toFun A := ⟨A.1, mem_twoSidedKOrthogonalSubsemigroup.mpr
    (h ▸ mem_twoSidedKOrthogonalSubsemigroup.mp A.2)⟩
  invFun A := ⟨A.1, mem_twoSidedKOrthogonalSubsemigroup.mpr
    (h.symm ▸ mem_twoSidedKOrthogonalSubsemigroup.mp A.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private def mulEquivPiCongrRight {ι : Type*} {M N : ι → Type*} [∀ i, Mul (M i)]
    [∀ i, Mul (N i)] (e : ∀ i, M i ≃* N i) : (∀ i, M i) ≃* (∀ i, N i) where
  toFun f i := e i (f i)
  invFun g i := (e i).symm (g i)
  left_inv f := funext fun i ↦ (e i).left_inv (f i)
  right_inv g := funext fun i ↦ (e i).right_inv (g i)
  map_mul' f g := funext fun i ↦ (e i).map_mul (f i) (g i)

/-- Over any commutative ring `R`, `LO_ι(1, R)` is canonically isomorphic to `O_ι(R)`. -/
def leftKOrthogonalOneEquivOrthogonalGroup {R : Type*} [CommRing R] (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    leftKOrthogonalSubsemigroup (1 : R) IsIdempotentElem.one ι ≃* Matrix.orthogonalGroup ι R where
  toFun A := ⟨A.1, isLeftKOrthogonal_one_iff.mp (mem_leftKOrthogonalSubsemigroup.mp A.2)⟩
  invFun A := ⟨A.1, mem_leftKOrthogonalSubsemigroup.mpr (isLeftKOrthogonal_one_iff.mpr A.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

section SemilocalVars
variable {R : Type*} [CommRing R] [IsSemilocalRing R]
/-- Over any commutative semi-local ring `R`, `GL_ι(R ⧸ Ring.jacobson R)` splits across
`MaximalSpectrum R`. -/
noncomputable def glQuotientJacobsonMulEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.GeneralLinearGroup ι (R ⧸ Ring.jacobson R) ≃*
      ∀ m : MaximalSpectrum R, Matrix.GeneralLinearGroup ι (R ⧸ m.asIdeal) := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  exact (Matrix.GeneralLinearGroup.mapEquiv ι
    (PaperLib.CommRing.quotientJacobsonEquivPiQuotient R)).trans (glPiMulEquiv ι)
/-- Over any commutative semi-local ring `R`, `O_ι(R ⧸ Ring.jacobson R)` splits across
`MaximalSpectrum R`. -/
noncomputable def orthogonalGroupQuotientJacobsonMulEquiv (ι : Type*) [Fintype ι]
    [DecidableEq ι] : Matrix.orthogonalGroup ι (R ⧸ Ring.jacobson R) ≃*
      ∀ m : MaximalSpectrum R, Matrix.orthogonalGroup ι (R ⧸ m.asIdeal) := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  exact (orthogonalGroupMulEquiv (PaperLib.CommRing.quotientJacobsonEquivPiQuotient R) ι).trans
    (orthogonalGroupPiMulEquiv ι)
/-- Over any commutative semi-local ring `R`, `LO_ι(kbar, R ⧸ Ring.jacobson R)` splits across
`MaximalSpectrum R`. -/
noncomputable def leftKOrthogonalQuotientJacobsonMulEquiv (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup (Ideal.Quotient.mk (Ring.jacobson R) k)
        (hk.map (Ideal.Quotient.mk (Ring.jacobson R))) ι ≃*
      ∀ m : MaximalSpectrum R, leftKOrthogonalSubsemigroup (Ideal.Quotient.mk m.asIdeal k)
        (hk.map (Ideal.Quotient.mk m.asIdeal)) ι := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  let e := PaperLib.CommRing.quotientJacobsonEquivPiQuotient R
  let kbar := Ideal.Quotient.mk (Ring.jacobson R) k
  let hkbar := hk.map (Ideal.Quotient.mk (Ring.jacobson R))
  exact ((leftKOrthogonalMulEquiv e kbar hkbar ι).trans
    (leftKOrthogonalPiMulEquiv (e kbar)
      (fun m ↦ (isIdempotentElem_pi_iff.mpr (hkbar.map e)) m) ι)).trans
    (mulEquivPiCongrRight fun m ↦ leftKOrthogonalSubsemigroupCongr _ _
      (PaperLib.CommRing.quotientJacobsonEquivPiQuotient_mk k m))
/-- Over any commutative semi-local ring `R`, `RO_ι(kbar, R ⧸ Ring.jacobson R)` splits across
`MaximalSpectrum R`. -/
noncomputable def rightKOrthogonalQuotientJacobsonMulEquiv (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    rightKOrthogonalSubsemigroup (Ideal.Quotient.mk (Ring.jacobson R) k)
        (hk.map (Ideal.Quotient.mk (Ring.jacobson R))) ι ≃*
      ∀ m : MaximalSpectrum R, rightKOrthogonalSubsemigroup (Ideal.Quotient.mk m.asIdeal k)
        (hk.map (Ideal.Quotient.mk m.asIdeal)) ι := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  let e := PaperLib.CommRing.quotientJacobsonEquivPiQuotient R
  let kbar := Ideal.Quotient.mk (Ring.jacobson R) k
  let hkbar := hk.map (Ideal.Quotient.mk (Ring.jacobson R))
  exact ((rightKOrthogonalMulEquiv e kbar hkbar ι).trans
    (rightKOrthogonalPiMulEquiv (e kbar)
      (fun m ↦ (isIdempotentElem_pi_iff.mpr (hkbar.map e)) m) ι)).trans
    (mulEquivPiCongrRight fun m ↦ rightKOrthogonalSubsemigroupCongr _ _
      (PaperLib.CommRing.quotientJacobsonEquivPiQuotient_mk k m))
/-- Over any commutative semi-local ring `R`, `O_ι(kbar, R ⧸ Ring.jacobson R)` splits across
`MaximalSpectrum R`. -/
noncomputable def twoSidedKOrthogonalQuotientJacobsonMulEquiv (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    twoSidedKOrthogonalSubsemigroup (Ideal.Quotient.mk (Ring.jacobson R) k)
        (hk.map (Ideal.Quotient.mk (Ring.jacobson R))) ι ≃*
      ∀ m : MaximalSpectrum R, twoSidedKOrthogonalSubsemigroup (Ideal.Quotient.mk m.asIdeal k)
        (hk.map (Ideal.Quotient.mk m.asIdeal)) ι := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  let e := PaperLib.CommRing.quotientJacobsonEquivPiQuotient R
  let kbar := Ideal.Quotient.mk (Ring.jacobson R) k
  let hkbar := hk.map (Ideal.Quotient.mk (Ring.jacobson R))
  exact ((twoSidedKOrthogonalMulEquiv e kbar hkbar ι).trans
    (twoSidedKOrthogonalPiMulEquiv (e kbar)
      (fun m ↦ (isIdempotentElem_pi_iff.mpr (hkbar.map e)) m) ι)).trans
    (mulEquivPiCongrRight fun m ↦ twoSidedKOrthogonalSubsemigroupCongr _ _
      (PaperLib.CommRing.quotientJacobsonEquivPiQuotient_mk k m))
/-- Canonical CRT isomorphism `R ≃+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal` when `Jac(R) = ⊥`. -/
noncomputable def semilocalRingEquivPiQuotientOfJacobsonEqBot (hjac : Ring.jacobson R = ⊥) :
    R ≃+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  exact (RingEquiv.quotientBot R).symm.trans
    ((Ideal.quotEquivOfEq hjac.symm).trans (PaperLib.CommRing.quotientJacobsonEquivPiQuotient R))
/-- Coordinate evaluation of `semilocalRingEquivPiQuotientOfJacobsonEqBot`. -/
theorem semilocalRingEquivPiQuotient_of_jacobson_eq_bot_apply (hjac : Ring.jacobson R = ⊥)
    (r : R) (m : MaximalSpectrum R) :
    semilocalRingEquivPiQuotientOfJacobsonEqBot hjac r m = Ideal.Quotient.mk m.asIdeal r := by
  simp [semilocalRingEquivPiQuotientOfJacobsonEqBot]
/-- General linear group decomposition over a semi-local ring with `Ring.jacobson R = ⊥`. -/
noncomputable def glSemilocalMulEquivOfJacobsonEqBot (hjac : Ring.jacobson R = ⊥)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix.GeneralLinearGroup ι R ≃*
      ∀ m : MaximalSpectrum R, Matrix.GeneralLinearGroup ι (R ⧸ m.asIdeal) :=
  (Matrix.GeneralLinearGroup.mapEquiv ι
    (semilocalRingEquivPiQuotientOfJacobsonEqBot hjac)).trans (glPiMulEquiv ι)
/-- Product formula for `Nat.card (GL_ι(R))` when `Ring.jacobson R = ⊥`. -/
theorem natCard_gl_semilocal_of_jacobson_eq_bot (hjac : Ring.jacobson R = ⊥)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Nat.card (Matrix.GeneralLinearGroup ι R) =
      ∏ᶠ m : MaximalSpectrum R, Nat.card (Matrix.GeneralLinearGroup ι (R ⧸ m.asIdeal)) := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  rw [Nat.card_congr (glSemilocalMulEquivOfJacobsonEqBot hjac ι).toEquiv,
    Nat.card_pi, finprod_eq_prod_of_fintype]
/-- Orthogonal group decomposition over a semi-local ring with `Ring.jacobson R = ⊥`. -/
noncomputable def orthogonalGroupSemilocalMulEquivOfJacobsonEqBot
    (hjac : Ring.jacobson R = ⊥) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.orthogonalGroup ι R ≃*
      ∀ m : MaximalSpectrum R, Matrix.orthogonalGroup ι (R ⧸ m.asIdeal) :=
  (orthogonalGroupMulEquiv (semilocalRingEquivPiQuotientOfJacobsonEqBot hjac) ι).trans
    (orthogonalGroupPiMulEquiv ι)
/-- Product formula for `Nat.card (O_ι(R))` when `Ring.jacobson R = ⊥`. -/
theorem natCard_orthogonalGroup_semilocal_of_jacobson_eq_bot (hjac : Ring.jacobson R = ⊥)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Nat.card (Matrix.orthogonalGroup ι R) =
      ∏ᶠ m : MaximalSpectrum R, Nat.card (Matrix.orthogonalGroup ι (R ⧸ m.asIdeal)) := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  rw [Nat.card_congr (orthogonalGroupSemilocalMulEquivOfJacobsonEqBot hjac ι).toEquiv,
    Nat.card_pi, finprod_eq_prod_of_fintype]
/-- Left `k`-orthogonal semigroup decomposition when `Ring.jacobson R = ⊥`. -/
noncomputable def leftKOrthogonalSemilocalMulEquivOfJacobsonEqBot
    (hjac : Ring.jacobson R = ⊥) (k : R) (hk : IsIdempotentElem k) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : leftKOrthogonalSubsemigroup k hk ι ≃*
      ∀ m : MaximalSpectrum R, leftKOrthogonalSubsemigroup (Ideal.Quotient.mk m.asIdeal k)
        (hk.map (Ideal.Quotient.mk m.asIdeal)) ι :=
  let e := semilocalRingEquivPiQuotientOfJacobsonEqBot hjac
  ((leftKOrthogonalMulEquiv e k hk ι).trans
    (leftKOrthogonalPiMulEquiv (e k)
      (fun m ↦ (isIdempotentElem_pi_iff.mpr (hk.map e)) m) ι)).trans
    (mulEquivPiCongrRight fun m ↦ leftKOrthogonalSubsemigroupCongr _ _
      (semilocalRingEquivPiQuotient_of_jacobson_eq_bot_apply hjac k m))
/-- Right `k`-orthogonal semigroup decomposition when `Ring.jacobson R = ⊥`. -/
noncomputable def rightKOrthogonalSemilocalMulEquivOfJacobsonEqBot
    (hjac : Ring.jacobson R = ⊥) (k : R) (hk : IsIdempotentElem k) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : rightKOrthogonalSubsemigroup k hk ι ≃*
      ∀ m : MaximalSpectrum R, rightKOrthogonalSubsemigroup (Ideal.Quotient.mk m.asIdeal k)
        (hk.map (Ideal.Quotient.mk m.asIdeal)) ι :=
  let e := semilocalRingEquivPiQuotientOfJacobsonEqBot hjac
  ((rightKOrthogonalMulEquiv e k hk ι).trans
    (rightKOrthogonalPiMulEquiv (e k)
      (fun m ↦ (isIdempotentElem_pi_iff.mpr (hk.map e)) m) ι)).trans
    (mulEquivPiCongrRight fun m ↦ rightKOrthogonalSubsemigroupCongr _ _
      (semilocalRingEquivPiQuotient_of_jacobson_eq_bot_apply hjac k m))
/-- Two-sided `k`-orthogonal semigroup decomposition when `Ring.jacobson R = ⊥`. -/
noncomputable def twoSidedKOrthogonalSemilocalMulEquivOfJacobsonEqBot
    (hjac : Ring.jacobson R = ⊥) (k : R) (hk : IsIdempotentElem k) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : twoSidedKOrthogonalSubsemigroup k hk ι ≃*
      ∀ m : MaximalSpectrum R, twoSidedKOrthogonalSubsemigroup (Ideal.Quotient.mk m.asIdeal k)
        (hk.map (Ideal.Quotient.mk m.asIdeal)) ι :=
  let e := semilocalRingEquivPiQuotientOfJacobsonEqBot hjac
  ((twoSidedKOrthogonalMulEquiv e k hk ι).trans
    (twoSidedKOrthogonalPiMulEquiv (e k)
      (fun m ↦ (isIdempotentElem_pi_iff.mpr (hk.map e)) m) ι)).trans
    (mulEquivPiCongrRight fun m ↦ twoSidedKOrthogonalSubsemigroupCongr _ _
      (semilocalRingEquivPiQuotient_of_jacobson_eq_bot_apply hjac k m))
/-- Product formula for `Nat.card (LO_ι(k, R))` when `Ring.jacobson R = ⊥`. -/
theorem natCard_leftKOrthogonal_semilocal_of_jacobson_eq_bot (hjac : Ring.jacobson R = ⊥)
    (k : R) (hk : IsIdempotentElem k) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Nat.card (leftKOrthogonalSubsemigroup k hk ι) =
      ∏ᶠ m : MaximalSpectrum R, Nat.card (leftKOrthogonalSubsemigroup
        (Ideal.Quotient.mk m.asIdeal k) (hk.map (Ideal.Quotient.mk m.asIdeal)) ι) := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  rw [Nat.card_congr (leftKOrthogonalSemilocalMulEquivOfJacobsonEqBot hjac k hk ι).toEquiv,
    Nat.card_pi, finprod_eq_prod_of_fintype]
/-- Product formula for `Nat.card (RO_ι(k, R))` when `Ring.jacobson R = ⊥`. -/
theorem natCard_rightKOrthogonal_semilocal_of_jacobson_eq_bot (hjac : Ring.jacobson R = ⊥)
    (k : R) (hk : IsIdempotentElem k) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Nat.card (rightKOrthogonalSubsemigroup k hk ι) =
      ∏ᶠ m : MaximalSpectrum R, Nat.card (rightKOrthogonalSubsemigroup
        (Ideal.Quotient.mk m.asIdeal k) (hk.map (Ideal.Quotient.mk m.asIdeal)) ι) := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  rw [Nat.card_congr (rightKOrthogonalSemilocalMulEquivOfJacobsonEqBot hjac k hk ι).toEquiv,
    Nat.card_pi, finprod_eq_prod_of_fintype]
/-- Product formula for `Nat.card (O_ι(k, R))` when `Ring.jacobson R = ⊥`. -/
theorem natCard_twoSidedKOrthogonal_semilocal_of_jacobson_eq_bot (hjac : Ring.jacobson R = ⊥)
    (k : R) (hk : IsIdempotentElem k) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Nat.card (twoSidedKOrthogonalSubsemigroup k hk ι) =
      ∏ᶠ m : MaximalSpectrum R, Nat.card (twoSidedKOrthogonalSubsemigroup
        (Ideal.Quotient.mk m.asIdeal k) (hk.map (Ideal.Quotient.mk m.asIdeal)) ι) := by
  have : Finite (MaximalSpectrum R) :=
    PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing (R := R)
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  rw [Nat.card_congr
      (twoSidedKOrthogonalSemilocalMulEquivOfJacobsonEqBot hjac k hk ι).toEquiv,
    Nat.card_pi, finprod_eq_prod_of_fintype]
end SemilocalVars
end SemilocalCRT

/-! ### 5. Concrete examples over `R₂`, `ℤ₆`, `𝔽_{2^r} + v𝔽_{2^r}`, and `𝔽_{p^r} + v𝔽_{p^r}` -/

section ConcreteExamples

/-- Group isomorphism `GL_2(R2) ≃* GL_2(ZMod 2) × GL_2(ZMod 2)`. -/
def glFinTwoR2MulEquiv : Matrix.GeneralLinearGroup (Fin 2) R2 ≃*
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) × Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
  (Matrix.GeneralLinearGroup.mapEquiv (Fin 2) r2EquivZMod2Prod).trans (glProdMulEquiv (Fin 2))
/-- `|GL_2(R2)| = 36`. -/
theorem card_GL_fin_two_r2 : Fintype.card (Matrix.GeneralLinearGroup (Fin 2) R2) = 36 := by
  have h2 : Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [card_GL_fin_field (ZMod 2) 2]; decide
  rw [Fintype.card_congr glFinTwoR2MulEquiv.toEquiv, Fintype.card_prod, h2]

/-- Group isomorphism `O_2(R2) ≃* O_2(ZMod 2) × O_2(ZMod 2)`. -/
def orthogonalGroupFinTwoR2MulEquiv : Matrix.orthogonalGroup (Fin 2) R2 ≃*
    Matrix.orthogonalGroup (Fin 2) (ZMod 2) × Matrix.orthogonalGroup (Fin 2) (ZMod 2) :=
  (orthogonalGroupMulEquiv r2EquivZMod2Prod (Fin 2)).trans (orthogonalGroupProdMulEquiv (Fin 2))
/-- `|O_2(ZMod 2)| = 2`. -/
theorem card_orthogonalGroup_fin_two_zmod_two :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 2)) = 2 := by decide
/-- `|O_2(R2)| = 4`. -/
theorem card_orthogonalGroup_fin_two_r2 :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) R2) = 4 := by
  rw [Fintype.card_congr orthogonalGroupFinTwoR2MulEquiv.toEquiv, Fintype.card_prod,
    card_orthogonalGroup_fin_two_zmod_two]

private def orthogonalGroupFinTwoZModTwoEquiv :
    Matrix.orthogonalGroup (Fin 2) (ZMod 2) ≃* Multiplicative (ZMod 2) where
  toFun A := Multiplicative.ofAdd (A.1 0 1)
  invFun x := if Multiplicative.toAdd x = 0 then 1 else ⟨!![0, 1; 1, 0], by decide⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
/-- `O_2(R2)` is a Klein four-group. -/
theorem isKleinFour_orthogonalGroup_fin_two_r2 :
    IsKleinFour (Matrix.orthogonalGroup (Fin 2) R2) := by
  have : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    ⟨by rw [Nat.card_eq_fintype_card]; decide,
      (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg ↦
        orderOf_eq_prime (by revert g hg; decide) hg⟩
  exact (orthogonalGroupFinTwoR2MulEquiv.trans (orthogonalGroupFinTwoZModTwoEquiv.prodCongr
    orthogonalGroupFinTwoZModTwoEquiv)).symm.isKleinFour

/-- Group isomorphism `O_2(ZMod 6) ≃* O_2(ZMod 2) × O_2(ZMod 3)`. -/
def orthogonalGroupFinTwoZModSixMulEquiv : Matrix.orthogonalGroup (Fin 2) (ZMod 6) ≃*
    Matrix.orthogonalGroup (Fin 2) (ZMod 2) × Matrix.orthogonalGroup (Fin 2) (ZMod 3) :=
  (orthogonalGroupMulEquiv zmodSixRingEquiv (Fin 2)).trans (orthogonalGroupProdMulEquiv (Fin 2))
/-- `|O_2(ZMod 3)| = 8`. -/
theorem card_orthogonalGroup_fin_two_zmod_three_paper :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 3)) = 8 :=
  PlanarDistance.card_orthogonalGroup_fin_two_zmod_three
/-- `|O_2(ZMod 6)| = 16`. -/
theorem card_orthogonalGroup_fin_two_zmod_six :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 6)) = 16 := by
  rw [Fintype.card_congr orthogonalGroupFinTwoZModSixMulEquiv.toEquiv, Fintype.card_prod,
    card_orthogonalGroup_fin_two_zmod_two, card_orthogonalGroup_fin_two_zmod_three_paper]

private noncomputable def orthogonalGroupFinTwoZModThreeEquivDihedral4 :
    Matrix.orthogonalGroup (Fin 2) (ZMod 3) ≃* DihedralGroup 4 :=
  let s : Matrix.orthogonalGroup (Fin 2) (ZMod 3) := ⟨!![1, 0; 0, 2], by decide⟩
  let t : Matrix.orthogonalGroup (Fin 2) (ZMod 3) := ⟨!![0, 1; 1, 0], by decide⟩
  have hs : s * s = 1 := by decide
  have ht : t * t = 1 := by decide
  have hn : orderOf (s * t) = 4 := by
    have hle := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (by decide : (s * t) ^ 4 = 1))
    have hpos := orderOf_pos (s * t); have hp := pow_orderOf_eq_one (s * t)
    interval_cases hord : orderOf (s * t) <;> first | rfl | exact absurd hp (by decide)
  (MulEquiv.ofBijective (TauCeti.dihedralHom hs ht (hn ▸ pow_orderOf_eq_one (s * t)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨TauCeti.dihedralHom_injective hs ht (by decide) (by decide) hn,
        by rw [PlanarDistance.card_orthogonalGroup_fin_two_zmod_three]; decide⟩)).symm
/-- Group isomorphism `O_2(ZMod 6) ≃* Multiplicative (ZMod 2) × DihedralGroup 4`. -/
noncomputable def orthogonalGroupFinTwoZModSixEquivZMod2ProdDihedral4 :
    Matrix.orthogonalGroup (Fin 2) (ZMod 6) ≃* Multiplicative (ZMod 2) × DihedralGroup 4 :=
  orthogonalGroupFinTwoZModSixMulEquiv.trans
    (orthogonalGroupFinTwoZModTwoEquiv.prodCongr orthogonalGroupFinTwoZModThreeEquivDihedral4)

private def mulEquivProdCongr {A B C D : Type*} [Mul A] [Mul B] [Mul C] [Mul D]
    (e₁ : A ≃* C) (e₂ : B ≃* D) : A × B ≃* C × D where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_mul' p q := Prod.ext (e₁.map_mul p.1 q.1) (e₂.map_mul p.2 q.2)
private def splitLeftProdMulEquiv {R R₁ R₂' ι : Type*} [CommRing R] [CommRing R₁] [CommRing R₂']
    [Fintype ι] [DecidableEq ι] (e : R ≃+* R₁ × R₂') {k : R} {k₁ : R₁} {k₂ : R₂'}
    (hk : IsIdempotentElem k) (hk₁ : IsIdempotentElem k₁) (hk₂ : IsIdempotentElem k₂)
    (he : e k = (k₁, k₂)) : leftKOrthogonalSubsemigroup k hk ι ≃*
      leftKOrthogonalSubsemigroup k₁ hk₁ ι × leftKOrthogonalSubsemigroup k₂ hk₂ ι :=
  (leftKOrthogonalMulEquiv e k hk ι).trans ((leftKOrthogonalSubsemigroupCongr _ _ he).trans
    (leftKOrthogonalProdMulEquiv k₁ k₂ hk₁ hk₂ ι))

/-- General splitting `LO_ι(a + v b, R2) ≃* LO_ι(a + b, ZMod 2) × LO_ι(a, ZMod 2)`. -/
def leftKOrthogonalR2MulEquiv (a b : ZMod 2) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup (⟨a, b⟩ : R2) (BooleanRing.isIdempotentElem _) ι ≃*
      leftKOrthogonalSubsemigroup (a + b) (isIdempotentElem_zmod_two (a + b)) ι ×
        leftKOrthogonalSubsemigroup a (isIdempotentElem_zmod_two a) ι :=
  splitLeftProdMulEquiv r2EquivZMod2Prod _ _ _ (r2EquivZMod2Prod_apply ⟨a, b⟩)

section SpecializedLOSplittings
variable (ι : Type*) [Fintype ι] [DecidableEq ι]
/-- Specialized splitting `LO_ι(0, R2) ≃* LO_ι(0, ZMod 2) × LO_ι(0, ZMod 2)`. -/
def leftKOrthogonalR2ZeroMulEquiv :
    leftKOrthogonalSubsemigroup (0 : R2) IsIdempotentElem.zero ι ≃*
      leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero ι ×
        leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero ι :=
  splitLeftProdMulEquiv r2EquivZMod2Prod _ _ _ r2EquivZMod2Prod_zero
/-- Specialized splitting `LO_ι(v, R2) ≃* O_ι(ZMod 2) × LO_ι(0, ZMod 2)`. -/
def leftKOrthogonalR2VMulEquiv :
    leftKOrthogonalSubsemigroup R2.v (BooleanRing.isIdempotentElem R2.v) ι ≃*
      Matrix.orthogonalGroup ι (ZMod 2) ×
        leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero ι :=
  (splitLeftProdMulEquiv r2EquivZMod2Prod _ IsIdempotentElem.one IsIdempotentElem.zero
    r2EquivZMod2Prod_v).trans
    (mulEquivProdCongr (leftKOrthogonalOneEquivOrthogonalGroup ι) (MulEquiv.refl _))
/-- Specialized splitting `LO_ι(1 + v, R2) ≃* LO_ι(0, ZMod 2) × O_ι(ZMod 2)`. -/
def leftKOrthogonalR2OneAddVMulEquiv :
    leftKOrthogonalSubsemigroup (1 + R2.v) (BooleanRing.isIdempotentElem (1 + R2.v)) ι ≃*
      leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero ι ×
        Matrix.orthogonalGroup ι (ZMod 2) :=
  (splitLeftProdMulEquiv r2EquivZMod2Prod _ IsIdempotentElem.zero IsIdempotentElem.one
    r2EquivZMod2Prod_one_add_v).trans
    (mulEquivProdCongr (MulEquiv.refl _) (leftKOrthogonalOneEquivOrthogonalGroup ι))
/-- Specialized splitting `LO_ι(0, ZMod 6) ≃* LO_ι(0, ZMod 2) × LO_ι(0, ZMod 3)`. -/
def leftKOrthogonalZModSixZeroMulEquiv :
    leftKOrthogonalSubsemigroup (0 : ZMod 6) IsIdempotentElem.zero ι ≃*
      leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero ι ×
        leftKOrthogonalSubsemigroup (0 : ZMod 3) IsIdempotentElem.zero ι :=
  splitLeftProdMulEquiv zmodSixRingEquiv _ _ _ (by decide)
/-- Specialized splitting `LO_ι(3, ZMod 6) ≃* O_ι(ZMod 2) × LO_ι(0, ZMod 3)`. -/
def leftKOrthogonalZModSixThreeMulEquiv :
    leftKOrthogonalSubsemigroup (3 : ZMod 6) (by decide) ι ≃*
      Matrix.orthogonalGroup ι (ZMod 2) ×
        leftKOrthogonalSubsemigroup (0 : ZMod 3) IsIdempotentElem.zero ι :=
  (splitLeftProdMulEquiv zmodSixRingEquiv _ IsIdempotentElem.one IsIdempotentElem.zero
    (by decide)).trans
    (mulEquivProdCongr (leftKOrthogonalOneEquivOrthogonalGroup ι) (MulEquiv.refl _))
/-- Specialized splitting `LO_ι(4, ZMod 6) ≃* LO_ι(0, ZMod 2) × O_ι(ZMod 3)`. -/
def leftKOrthogonalZModSixFourMulEquiv :
    leftKOrthogonalSubsemigroup (4 : ZMod 6) (by decide) ι ≃*
      leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero ι ×
        Matrix.orthogonalGroup ι (ZMod 3) :=
  (splitLeftProdMulEquiv zmodSixRingEquiv _ IsIdempotentElem.zero IsIdempotentElem.one
    (by decide)).trans
    (mulEquivProdCongr (MulEquiv.refl _) (leftKOrthogonalOneEquivOrthogonalGroup ι))
end SpecializedLOSplittings

/-- Over any field `F`, `QuadraticAlgebra F 0 1 ≃+* F × F` via `a + v b ↦ (a + b, a)`. -/
def quadraticIdempotentEquivProd (F : Type*) [Field F] :
    QuadraticAlgebra F 0 1 ≃+* F × F := splitIdempotentRingEquiv F
private lemma splitIdempotent_omega {F : Type*} [Field F] :
    splitIdempotentRingEquiv F QuadraticAlgebra.omega = (1, 0) := by ext <;> simp
private lemma splitIdempotent_one_add_omega {F : Type*} [Field F] [CharP F 2] :
    splitIdempotentRingEquiv F (1 + QuadraticAlgebra.omega) = (0, 1) := by
  ext
  · simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, CharTwo.add_self_eq_zero]
  · simp [QuadraticAlgebra.re_one]
private lemma splitIdempotent_units (F : Type*) [Field F] [CharP F 2] :
    IsUnit (splitIdempotentRingEquiv F QuadraticAlgebra.omega).1 ∧
      (splitIdempotentRingEquiv F QuadraticAlgebra.omega).2 = 0 ∧
      (splitIdempotentRingEquiv F (1 + QuadraticAlgebra.omega)).1 = 0 ∧
      IsUnit (splitIdempotentRingEquiv F (1 + QuadraticAlgebra.omega)).2 :=
  ⟨by rw [splitIdempotent_omega]; exact isUnit_one, by rw [splitIdempotent_omega],
    by rw [splitIdempotent_one_add_omega],
    by rw [splitIdempotent_one_add_omega]; exact isUnit_one⟩
/-- In characteristic `2`, `v` and `1 + v` map to `(1, 0)` and `(0, 1)`. -/
theorem quadraticCharTwo_omega_images (F : Type*) [Field F] [CharP F 2] :
    quadraticIdempotentEquivProd F QuadraticAlgebra.omega = (1, 0) ∧
      quadraticIdempotentEquivProd F (1 + QuadraticAlgebra.omega) = (0, 1) :=
  ⟨splitIdempotent_omega, splitIdempotent_one_add_omega⟩
/-- Semi-locality, proper nontrivial ideals, and maximal ideals of `QuadraticAlgebra F 0 1` over a
characteristic-`2` field `F`. -/
theorem ideals_quadraticCharTwo (F : Type*) [Field F] [CharP F 2] :
    IsSemilocalRing (QuadraticAlgebra F 0 1) ∧
      Ideal.span {(QuadraticAlgebra.omega : QuadraticAlgebra F 0 1)} ≠
        Ideal.span {1 + (QuadraticAlgebra.omega : QuadraticAlgebra F 0 1)} ∧
      (∀ I : Ideal (QuadraticAlgebra F 0 1), (I ≠ ⊥ ∧ I ≠ ⊤) ↔
        I = Ideal.span {QuadraticAlgebra.omega} ∨ I = Ideal.span {1 + QuadraticAlgebra.omega}) ∧
      (∀ M : Ideal (QuadraticAlgebra F 0 1), M.IsMaximal ↔
        M = Ideal.span {QuadraticAlgebra.omega} ∨ M = Ideal.span {1 + QuadraticAlgebra.omega}) :=
  let ⟨hx1, hx2, hy1, hy2⟩ := splitIdempotent_units F
  ⟨PaperLib.RingEquiv.isSemilocalRing (splitIdempotentRingEquiv F).symm,
    span_ne_span_of_prod_split _ hx1 hy1 hy2,
    proper_nontrivial_ideal_iff_of_prod_split _ hx1 hx2 hy1 hy2,
    isMaximal_iff_of_prod_split _ hx1 hx2 hy1 hy2⟩
/-- Cardinality, ideal sizes, unit count, and nonzero zero-divisor count for
`QuadraticAlgebra F 0 1` over a finite characteristic-`2` field `F`. -/
theorem natCard_quadraticCharTwo_ideals_units_zeroDivisors (F : Type*) [Field F] [CharP F 2]
    [Fintype F] :
    Nat.card (QuadraticAlgebra F 0 1) = Fintype.card F ^ 2 ∧
      Nat.card (Ideal.span {(QuadraticAlgebra.omega : QuadraticAlgebra F 0 1)}) = Fintype.card F ∧
      Nat.card (Ideal.span {1 + (QuadraticAlgebra.omega : QuadraticAlgebra F 0 1)}) =
        Fintype.card F ∧
      Nat.card {x : QuadraticAlgebra F 0 1 // IsUnit x} = (Fintype.card F - 1) ^ 2 ∧
      Nat.card {x : QuadraticAlgebra F 0 1 //
        x ≠ 0 ∧ x ∉ nonZeroDivisors (QuadraticAlgebra F 0 1)} = 2 * (Fintype.card F - 1) :=
  let ⟨hx1, hx2, hy1, hy2⟩ := splitIdempotent_units F
  ⟨by rw [Nat.card_congr (splitIdempotentRingEquiv F).toEquiv, Nat.card_prod,
        Nat.card_eq_fintype_card, sq],
    natCard_ideals_units_zd_of_prod_field (splitIdempotentRingEquiv F) hx1 hx2 hy1 hy2⟩
/-- Splitting `LO_ι(a + v b, F + v F) ≃* LO_ι(a + b, F) × LO_ι(a, F)` for `v² = v`. -/
def leftKOrthogonalQuadraticIdempotentMulEquiv {F : Type*} [Field F]
    (a b : F) (hk : IsIdempotentElem (⟨a, b⟩ : QuadraticAlgebra F 0 1))
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup (⟨a, b⟩ : QuadraticAlgebra F 0 1) hk ι ≃*
      leftKOrthogonalSubsemigroup (a + b)
          (isIdempotentElem_prod_iff.mpr
            (splitIdempotentRingEquiv_apply ⟨a, b⟩ ▸ hk.map (splitIdempotentRingEquiv F))).1 ι ×
        leftKOrthogonalSubsemigroup a
          (isIdempotentElem_prod_iff.mpr
            (splitIdempotentRingEquiv_apply ⟨a, b⟩ ▸ hk.map (splitIdempotentRingEquiv F))).2 ι :=
  splitLeftProdMulEquiv (splitIdempotentRingEquiv F) hk _ _
    (splitIdempotentRingEquiv_apply ⟨a, b⟩)

/-- Over any field `F` with `2` invertible, `QuadraticAlgebra F 1 0 ≃+* F × F`. -/
noncomputable def quadraticUnitSquareEquivProd (F : Type*) [Field F] [Invertible (2 : F)] :
    QuadraticAlgebra F 1 0 ≃+* F × F := splitUnitSquareRingEquiv F
/-- Over any field `F` with `2` invertible, `QuadraticAlgebra F 1 0` (`v² = 1`) is semi-local. -/
theorem isSemilocalRing_quadraticUnitSquare (F : Type*) [Field F] [Invertible (2 : F)] :
    IsSemilocalRing (QuadraticAlgebra F 1 0) :=
  PaperLib.RingEquiv.isSemilocalRing (splitUnitSquareRingEquiv F).symm
private lemma splitUnitSquare_one_sub_omega {F : Type*} [Field F] [Invertible (2 : F)] :
    splitUnitSquareRingEquiv F (1 - QuadraticAlgebra.omega) = (2, 0) := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, one_add_one_eq_two]
private lemma splitUnitSquare_one_add_omega {F : Type*} [Field F] [Invertible (2 : F)] :
    splitUnitSquareRingEquiv F (1 + QuadraticAlgebra.omega) = (0, 2) := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, one_add_one_eq_two]
private lemma splitUnitSquare_units (F : Type*) [Field F] [Invertible (2 : F)] :
    IsUnit (splitUnitSquareRingEquiv F (1 - QuadraticAlgebra.omega)).1 ∧
      (splitUnitSquareRingEquiv F (1 - QuadraticAlgebra.omega)).2 = 0 ∧
      (splitUnitSquareRingEquiv F (1 + QuadraticAlgebra.omega)).1 = 0 ∧
      IsUnit (splitUnitSquareRingEquiv F (1 + QuadraticAlgebra.omega)).2 :=
  let hu2 : IsUnit (2 : F) := isUnit_of_invertible (2 : F)
  ⟨by rw [splitUnitSquare_one_sub_omega]; exact hu2, by rw [splitUnitSquare_one_sub_omega],
    by rw [splitUnitSquare_one_add_omega], by rw [splitUnitSquare_one_add_omega]; exact hu2⟩
/-- Maximal ideals of `QuadraticAlgebra F 1 0` over a field `F` with `2` invertible. -/
theorem maximal_ideals_quadraticUnitSquare (F : Type*) [Field F] [Invertible (2 : F)] :
    Ideal.span {1 + (QuadraticAlgebra.omega : QuadraticAlgebra F 1 0)} ≠
        Ideal.span {1 - (QuadraticAlgebra.omega : QuadraticAlgebra F 1 0)} ∧
      ∀ M : Ideal (QuadraticAlgebra F 1 0), M.IsMaximal ↔
        M = Ideal.span {1 + QuadraticAlgebra.omega} ∨
          M = Ideal.span {1 - QuadraticAlgebra.omega} := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := splitUnitSquare_units F
  refine ⟨(span_ne_span_of_prod_split _ hx1 hy1 hy2).symm, fun M ↦ ?_⟩
  rw [or_comm]; exact isMaximal_iff_of_prod_split _ hx1 hx2 hy1 hy2 M
/-- Ideal cardinalities, unit count, and zero-divisor count in `QuadraticAlgebra F 1 0`. -/
theorem natCard_ideals_units_zeroDivisors_quadraticUnitSquare (F : Type*) [Field F]
    [Invertible (2 : F)] [Fintype F] :
    Nat.card (Ideal.span {1 + (QuadraticAlgebra.omega : QuadraticAlgebra F 1 0)}) =
        Fintype.card F ∧
      Nat.card (Ideal.span {1 - (QuadraticAlgebra.omega : QuadraticAlgebra F 1 0)}) =
        Fintype.card F ∧
      Nat.card {x : QuadraticAlgebra F 1 0 // IsUnit x} = (Fintype.card F - 1) ^ 2 ∧
      Nat.card {x : QuadraticAlgebra F 1 0 //
        x ≠ 0 ∧ x ∉ nonZeroDivisors (QuadraticAlgebra F 1 0)} = 2 * (Fintype.card F - 1) := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := splitUnitSquare_units F
  obtain ⟨h1, h2, h3, h4⟩ :=
    natCard_ideals_units_zd_of_prod_field (splitUnitSquareRingEquiv F) hx1 hx2 hy1 hy2
  exact ⟨h2, h1, h3, h4⟩
/-- Splitting `LO_ι(a + v b, F + v F) ≃* LO_ι(a - b, F) × LO_ι(a + b, F)` for `v² = 1`. -/
noncomputable def leftKOrthogonalQuadraticUnitSquareMulEquiv {F : Type*} [Field F]
    [Invertible (2 : F)] (a b : F) (hk : IsIdempotentElem (⟨a, b⟩ : QuadraticAlgebra F 1 0))
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup (⟨a, b⟩ : QuadraticAlgebra F 1 0) hk ι ≃*
      leftKOrthogonalSubsemigroup (a - b)
          (isIdempotentElem_prod_iff.mpr
            (splitUnitSquareRingEquiv_apply ⟨a, b⟩ ▸ hk.map (splitUnitSquareRingEquiv F))).1 ι ×
        leftKOrthogonalSubsemigroup (a + b)
          (isIdempotentElem_prod_iff.mpr
            (splitUnitSquareRingEquiv_apply ⟨a, b⟩ ▸ hk.map (splitUnitSquareRingEquiv F))).2 ι :=
  splitLeftProdMulEquiv (splitUnitSquareRingEquiv F) hk _ _
    (splitUnitSquareRingEquiv_apply ⟨a, b⟩)

/-- Display-order splitting `LO_ι(a + v b, F + v F) ≃* LO_ι(a + b, F) × LO_ι(a - b, F)`
for `v² = 1`, matching the factor order printed in `main.tex:256`. -/
noncomputable def leftKOrthogonalQuadraticUnitSquareDisplayMulEquiv {F : Type*} [Field F]
    [Invertible (2 : F)] (a b : F) (hk : IsIdempotentElem (⟨a, b⟩ : QuadraticAlgebra F 1 0))
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup (⟨a, b⟩ : QuadraticAlgebra F 1 0) hk ι ≃*
      leftKOrthogonalSubsemigroup (a + b)
          (isIdempotentElem_prod_iff.mpr
            (splitUnitSquareRingEquiv_apply ⟨a, b⟩ ▸ hk.map (splitUnitSquareRingEquiv F))).2 ι ×
        leftKOrthogonalSubsemigroup (a - b)
          (isIdempotentElem_prod_iff.mpr
            (splitUnitSquareRingEquiv_apply ⟨a, b⟩ ▸ hk.map (splitUnitSquareRingEquiv F))).1 ι :=
  (leftKOrthogonalQuadraticUnitSquareMulEquiv a b hk ι).trans
    { toEquiv := Equiv.prodComm _ _, map_mul' := fun _ _ ↦ rfl }

end ConcreteExamples

end Papers.arxiv_2103_05592
