module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Arala, "On the density of a set of
   primes associated to an elliptic curve", arXiv:2111.02562, https://arxiv.org/abs/2111.02562,
   DOI: https://doi.org/10.1016/j.jnt.2022.06.007. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02562.Defs
public import Papers.arxiv_2111_02562.GlobalCount
public import Papers.arxiv_2111_02562.LocalCount
public import Papers.arxiv_2111_02562.SerreCondition

import PaperLib.NumberTheory.DirichletCharacter.Decomposition
import Mathlib.GroupTheory.Index
import TauCeti.Data.Nat.ExactDivisor
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Proof of `Theorem \ref{maincount}` for `arXiv:2111.02562`

This file proves Theorem 4.3 (`maincount`, `main.tex:538-619`) and its `5 / 24` specialization
(`Example \ref{-3n2}`, `main.tex:463-464`) from Nuno Arala's paper
*"On the density of a set of primes associated to an elliptic curve"* (`arXiv:2111.02562v3`,
*Journal of Number Theory*, 2023):

1. **`maincount_part_i`**: Case `D ≡ 0 (mod 4)` giving natural density `deltaFinset S`.
2. **`maincount_part_ii_not_dvd`**: Case `D ≡ 1 (mod 4)` and `2D ∤ ∏_{ℓ ∈ S} ℓ` giving
   `deltaFinset S`.
3. **`maincount_part_ii_dvd`**: Case `D ≡ 1 (mod 4)` and `2D ∣ ∏_{ℓ ∈ S} ℓ`, splitting
   `serreChar` into primitive components modulo `ℓ ∣ D` and evaluating the character sums
   `∑ sgn(M₂) = 2` and `∑ χ_ℓ(det M_ℓ) = -ℓ²` over non-bad matrices to yield
   `entanglementFactor (quadDiscr E) * deltaFinset S`.
4. **`maincount`** and **`hasNaturalDensity_avoidFinset_two_three_of_discr_neg_three`**:
   combined classification and specialization to `Δ = -3n²` (`S = {2, 3}`, density `5 / 24`).
-/

namespace Papers.arxiv_2111_02562

open IsDedekindDomain NumberField TauCeti WeierstrassCurve
open scoped Papers.arxiv_2111_02562 TauCeti.ExactDivisor WeierstrassCurve

public section

noncomputable section

/-- Local decidability predicate for `IsBadGL2Mod`. -/
local instance instDecidableIsBadGL2ModMain (N : ℕ) : DecidablePred (IsBadGL2Mod (N := N)) :=
  fun _ ↦ Classical.propDecidable _

/-- Local decidability predicate for `isGoodFinsetMat`. -/
local instance instDecidableIsGoodFinsetMatMain (S : Finset ℕ) :
    DecidablePred (isGoodFinsetMat S) :=
  fun _ ↦ Classical.propDecidable _

private def diagGL2Main {R : Type*} [CommRing R] (u : Rˣ) : GL (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (u : R) else 1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (u⁻¹ : Rˣ) else 1 else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem det_diagGL2Main {R : Type*} [CommRing R] (u : Rˣ) :
    (diagGL2Main u).det = u := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGL2Main]

private theorem serreChar_apply_unit_prod_primeFactors (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hD4 : quadDiscr E % 4 = 1) (u : (ZMod (quadDiscr E).natAbs)ˣ) :
    (serreChar E).toUnitHom u =
      ∏ p : (quadDiscr E).natAbs.primeFactors,
        (DirichletCharacter.exactDivisorFst
          (TauCeti.Nat.IsExactDivisor.of_not_sq_dvd (Nat.prime_of_mem_primeFactors p.2)
            (Nat.dvd_of_mem_primeFactors p.2)
            (fun hsq ↦ Nat.squarefree_iff_prime_squarefree.mp
              (squarefree_natAbs_quadDiscr_of_mod_four_eq_one (isFundamentalDiscr_quadDiscr E) hD4)
              p.1 (Nat.prime_of_mem_primeFactors p.2) (by rwa [← sq])))
          (serreChar E)).toUnitHom
          (ZMod.unitsMap (Nat.dvd_of_mem_primeFactors p.2) u) := by
  let D := (quadDiscr E).natAbs
  have hD_sf : Squarefree D :=
    squarefree_natAbs_quadDiscr_of_mod_four_eq_one (isFundamentalDiscr_quadDiscr E) hD4
  let eU := ZMod.unitsEquivPi (NeZero.ne D)
  have hu_prod : u = ∏ p : D.primeFactors, eU.symm (Pi.mulSingle p (eU u p)) := by
    conv_lhs => rw [← eU.symm_apply_apply u, ← Finset.univ_prod_mulSingle (eU u), map_prod]
  conv_lhs => rw [hu_prod, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  have hpD : p.1 ∣ D := Nat.dvd_of_mem_primeFactors p.2
  have hfac : D.factorization p.1 = 1 := by
    have h1 := hD_sf.natFactorization_le_one p.1
    have h2 : 1 ≤ D.factorization p.1 :=
      (hp.dvd_iff_one_le_factorization (NeZero.ne D)).mp hpD
    omega
  have hpow : p.1 ^ D.factorization p.1 = p.1 := by rw [hfac, pow_one]
  let hExact_p : p.1 ∥ D := TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hpD
    (fun hsq ↦ Nat.squarefree_iff_prime_squarefree.mp hD_sf p.1 hp (by rwa [← sq]))
  let up : (ZMod p.1)ˣ := ZMod.unitsMap hpD u
  have heq : eU.symm (Pi.mulSingle p (eU u p)) = hExact_p.unitsEquivProd.symm (up, 1) := by
    apply ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd
    intro q r hq hr hqr
    by_cases hqp : q = p.1
    · subst hqp
      have hr1 : r = 1 := by
        have := (hq.pow_dvd_iff_le_factorization (NeZero.ne D)).mp hqr
        omega
      subst hr1
      have h1 : p.1 ^ 1 ∣ p.1 := by rw [pow_one]
      have h1' : p.1 ^ 1 ∣ p.1 ^ D.factorization p.1 := by rw [hpow, pow_one]
      have hl : ZMod.unitsMap (Nat.ordProj_dvd D p.1) (eU.symm (Pi.mulSingle p (eU u p))) =
          ZMod.unitsMap (Nat.ordProj_dvd D p.1) u :=
        (ZMod.unitsMap_unitsEquivPi_symm (NeZero.ne D) (Pi.mulSingle p (eU u p)) p).trans
          (by rw [Pi.mulSingle_eq_same, ZMod.unitsEquivPi_apply])
      have hl' : ZMod.unitsMap hqr (eU.symm (Pi.mulSingle p (eU u p))) = ZMod.unitsMap h1 up := by
        rw [← ZMod.unitsMap_comp h1' (Nat.ordProj_dvd D p.1), MonoidHom.comp_apply, hl]
        have hcomp : ∀ (k : ℕ) (hk : k = p.1) (hdk : p.1 ^ 1 ∣ k) (hkp : k ∣ D) (hd : p.1 ∣ D),
            ZMod.unitsMap hdk (ZMod.unitsMap hkp u) = ZMod.unitsMap h1 (ZMod.unitsMap hd u) := by
          rintro k rfl hdk hkp hd
          rfl
        exact hcomp (p.1 ^ D.factorization p.1) hpow h1' (Nat.ordProj_dvd D p.1) hpD
      have hrhs :
          ZMod.unitsMap hqr (hExact_p.unitsEquivProd.symm (up, 1)) = ZMod.unitsMap h1 up := by
        have hfst : ZMod.unitsMap hExact_p.dvd (hExact_p.unitsEquivProd.symm (up, 1)) = up :=
          (hExact_p.unitsEquivProd_apply_fst (hExact_p.unitsEquivProd.symm (up, 1))).symm.trans
            (congrArg Prod.fst (hExact_p.unitsEquivProd.apply_symm_apply (up, 1)))
        rw [← ZMod.unitsMap_comp h1 hExact_p.dvd, MonoidHom.comp_apply, hfst]
      exact hl'.trans hrhs.symm
    · have hqD : q ^ r ∣ D := hqr
      have hq_mem : q ∈ D.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, dvd_trans (dvd_pow_self q hr) hqD, NeZero.ne D⟩
      let qS : D.primeFactors := ⟨q, hq_mem⟩
      have hne : qS ≠ p := fun h ↦ hqp (congrArg Subtype.val h)
      have hl := ZMod.unitsMap_unitsEquivPi_symm (NeZero.ne D) (Pi.mulSingle p (eU u p)) qS
      rw [Pi.mulSingle_eq_of_ne hne] at hl
      have hq_dvd_pow : q ^ r ∣ q ^ D.factorization q :=
        Nat.pow_dvd_pow q ((hq.pow_dvd_iff_le_factorization (NeZero.ne D)).mp hqr)
      have hl' : ZMod.unitsMap hqr (eU.symm (Pi.mulSingle p (eU u p))) = 1 := by
        rw [← ZMod.unitsMap_comp hq_dvd_pow (Nat.ordProj_dvd D q), MonoidHom.comp_apply, hl,
          map_one]
      have hq_dvd_div : q ^ r ∣ D / p.1 := by
        have hcop : Nat.Coprime (q ^ r) p.1 :=
          ((Nat.coprime_primes hq hp).mpr hqp).pow_left r
        exact hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hpD])
      have hrhs : ZMod.unitsMap hqr (hExact_p.unitsEquivProd.symm (up, 1)) = 1 := by
        rw [← ZMod.unitsMap_comp hq_dvd_div (Nat.div_dvd_of_dvd hpD), MonoidHom.comp_apply]
        have hsnd :
            ZMod.unitsMap (Nat.div_dvd_of_dvd hpD) (hExact_p.unitsEquivProd.symm (up, 1)) = 1 :=
          (hExact_p.unitsEquivProd_apply_snd (hExact_p.unitsEquivProd.symm (up, 1))).symm.trans
            (congrArg Prod.snd (hExact_p.unitsEquivProd.apply_symm_apply (up, 1)))
        change ZMod.unitsMap hq_dvd_div (ZMod.unitsMap (Nat.div_dvd_of_dvd hpD)
          (hExact_p.unitsEquivProd.symm (up, 1))) = 1
        rw [hsnd, map_one]
      exact hl'.trans hrhs.symm
  rw [heq]
  apply Units.ext
  rw [MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, DirichletCharacter.exactDivisorFst_apply_unit]

private lemma sum_chi_det_not_bad_eq (ℓ : ℕ) [Fact ℓ.Prime] (χ : DirichletCharacter ℤ ℓ)
    (hχ_prim : χ.IsPrimitive)
    (hquad : ∀ u : (ZMod ℓ)ˣ, χ.toUnitHom u = 1 ∨ χ.toUnitHom u = -1) :
    (∑ A : GL (Fin 2) (ZMod ℓ),
      if ¬ IsBadGL2Mod A then ((χ.toUnitHom A.det : ℤ) : ℝ) else 0) = -((ℓ : ℝ) ^ 2) := by
  have hℓ_ne1 : ℓ ≠ 1 := (Fact.out : ℓ.Prime).ne_one
  obtain ⟨ω, hω⟩ := exists_unit_neg_one_of_isPrimitive hℓ_ne1 hχ_prim hquad
  have hsum_all : ∑ A : GL (Fin 2) (ZMod ℓ), ((χ.toUnitHom A.det : ℤ) : ℝ) = 0 := by
    have hshift :
        (∑ A : GL (Fin 2) (ZMod ℓ), ((χ.toUnitHom (diagGL2Main ω * A).det : ℤ) : ℝ)) =
          ∑ A : GL (Fin 2) (ZMod ℓ), ((χ.toUnitHom A.det : ℤ) : ℝ) :=
      Equiv.sum_comp (Equiv.mulLeft (diagGL2Main ω))
        (fun A ↦ ((χ.toUnitHom A.det : ℤ) : ℝ))
    have hneg :
        (∑ A : GL (Fin 2) (ZMod ℓ), ((χ.toUnitHom (diagGL2Main ω * A).det : ℤ) : ℝ)) =
          -∑ A : GL (Fin 2) (ZMod ℓ), ((χ.toUnitHom A.det : ℤ) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [map_mul, det_diagGL2Main, map_mul, hω]
      push_cast
      ring
    linarith
  have hsplit :
      (∑ A : GL (Fin 2) (ZMod ℓ),
          if ¬ IsBadGL2Mod A then ((χ.toUnitHom A.det : ℤ) : ℝ) else 0) +
        (∑ A : GL (Fin 2) (ZMod ℓ),
          if IsBadGL2Mod A then ((χ.toUnitHom A.det : ℤ) : ℝ) else 0) =
        ∑ A : GL (Fin 2) (ZMod ℓ), ((χ.toUnitHom A.det : ℤ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases h : IsBadGL2Mod A
    · simp only [h, not_true_eq_false, ↓reduceIte, zero_add]
    · simp only [h, not_false_eq_true, ↓reduceIte, add_zero]
  have hbad :
      (∑ A : GL (Fin 2) (ZMod ℓ),
          if IsBadGL2Mod A then ((χ.toUnitHom A.det : ℤ) : ℝ) else 0) =
        (ℓ : ℝ) ^ 2 := by
    have heq : (∑ A : GL (Fin 2) (ZMod ℓ),
          if IsBadGL2Mod A then ((χ.toUnitHom A.det : ℤ) : ℝ) else 0) =
        ∑ _A ∈ Finset.univ.filter (fun A : GL (Fin 2) (ZMod ℓ) ↦ IsBadGL2Mod A), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases h : IsBadGL2Mod A
      · have hdet : A.det = 1 := ((isBadGL2Mod_def A).mp h).1
        simp only [h, ↓reduceIte, hdet, map_one, Units.val_one, Int.cast_one]
      · simp only [h, ↓reduceIte]
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, card_badGL2_prime_eq]
    push_cast; rfl
  linarith

private lemma sgnGL2F2_eq_one_of_not_isBadGL2Mod (A : GL (Fin 2) (ZMod 2))
    (hA : ¬ IsBadGL2Mod A) : sgnGL2F2 A = 1 := by
  by_contra hne
  have hsgn : sgnGL2F2 A = -1 := (Int.units_eq_one_or (sgnGL2F2 A)).resolve_left hne
  let v0 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    ⟨fun i ↦ if i = 0 then 1 else 0, fun h ↦ by simpa using congrFun h 0⟩
  let v1 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    ⟨fun i ↦ if i = 1 then 1 else 0, fun h ↦ by simpa using congrFun h 1⟩
  let v2 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
    ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩
  have h12 : v1 ≠ v2 := fun h ↦ by simpa [v1, v2] using congrFun (congrArg Subtype.val h) 0
  have h01 : v0 ≠ v1 := fun h ↦ by simpa [v0, v1] using congrFun (congrArg Subtype.val h) 0
  have h02 : v0 ≠ v2 := fun h ↦ by simpa [v0, v2] using congrFun (congrArg Subtype.val h) 1
  have hcases : ∀ v : {v : Fin 2 → ZMod 2 // v ≠ 0}, v = v0 ∨ v = v1 ∨ v = v2 := by
    rintro ⟨f, hf⟩
    have hc (z : ZMod 2) : z = 0 ∨ z = 1 := by
      have hlt := z.val_lt
      rcases (by omega : z.val = 0 ∨ z.val = 1) with h | h
      · left; exact ZMod.val_injective 2 h
      · right; exact ZMod.val_injective 2 h
    rcases hc (f 0) with h0 | h0 <;> rcases hc (f 1) with h1 | h1
    · exfalso; apply hf; ext j; fin_cases j <;> assumption
    · right; left; apply Subtype.ext; ext j; fin_cases j <;> simp [v1, h0, h1]
    · left; apply Subtype.ext; ext j; fin_cases j <;> simp [v0, h0, h1]
    · right; right; apply Subtype.ext; ext j; fin_cases j <;> simp [v2, h0, h1]
  let π := nonzeroVecPerm A
  have hfix : ∃ v : {v : Fin 2 → ZMod 2 // v ≠ 0}, π v = v := by
    by_contra hnofix
    push Not at hnofix
    have h1 : π v0 ≠ v0 := hnofix v0
    have h2 : π v1 ≠ v1 := hnofix v1
    have h3 : π v2 ≠ v2 := hnofix v2
    have hperm_one : Equiv.Perm.sign π = 1 := by
      rcases hcases (π v0) with h0 | h0 | h0
      · exact absurd h0 h1
      · rcases hcases (π v1) with h1' | h1' | h1'
        · exfalso
          rcases hcases (π v2) with h2' | h2' | h2'
          · exact h12 (π.injective (h1'.trans h2'.symm))
          · exact h02 (π.injective (h0.trans h2'.symm))
          · exact h3 h2'
        · exact absurd h1' h2
        · rcases hcases (π v2) with h2' | h2' | h2'
          · have hπ : π = Equiv.swap v0 v2 * Equiv.swap v0 v1 := by
              ext v
              rcases hcases v with rfl | rfl | rfl
              · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne h01.symm h12, h0]
              · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left, h1']
              · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
                  Equiv.swap_apply_right, h2']
            rw [hπ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h02, Equiv.Perm.sign_swap h01]
            decide
          · exact absurd (π.injective (h0.trans h2'.symm)) h02
          · exact absurd h2' h3
      · rcases hcases (π v2) with h2' | h2' | h2'
        · exfalso
          rcases hcases (π v1) with h1' | h1' | h1'
          · exact h12 (π.injective (h1'.trans h2'.symm))
          · exact h2 h1'
          · exact h01 (π.injective (h0.trans h1'.symm))
        · rcases hcases (π v1) with h1' | h1' | h1'
          · have hπ : π = Equiv.swap v0 v1 * Equiv.swap v0 v2 := by
              ext v
              rcases hcases v with rfl | rfl | rfl
              · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, h0]
              · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01.symm h12,
                  Equiv.swap_apply_right, h1']
              · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left, h2']
            rw [hπ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h02]
            decide
          · exact absurd h1' h2
          · exact absurd (π.injective (h0.trans h1'.symm)) h01
        · exact absurd h2' h3
    rw [sgnGL2F2_apply, hperm_one] at hsgn
    exact absurd hsgn (by decide)
  obtain ⟨v, hv⟩ := hfix
  exact hA ((isBadGL2Mod_iff A).mpr
    ⟨zmod2_unit_eq_one A.det, v.1, v.2,
      (nonzeroVecPerm_apply_coe A v).symm.trans (congrArg Subtype.val hv)⟩)

private lemma sum_sgn_not_bad_zmod_two :
    (∑ A : GL (Fin 2) (ZMod 2),
      if ¬ IsBadGL2Mod A then ((sgnGL2F2 A : ℤ) : ℝ) else 0) = 2 := by
  have h1 : (∑ A : GL (Fin 2) (ZMod 2),
        if ¬ IsBadGL2Mod A then ((sgnGL2F2 A : ℤ) : ℝ) else 0) =
      ∑ A : GL (Fin 2) (ZMod 2), if ¬ IsBadGL2Mod A then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases h : ¬ IsBadGL2Mod A
    · simp only [h, sgnGL2F2_eq_one_of_not_isBadGL2Mod A h, Units.val_one, Int.cast_one]
    · simp only [h, ↓reduceIte]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_not_badGL2_prime_eq 2, TauCeti.natCard_GL_fin_two_of_card_eq_two (Nat.card_zmod 2)]
  norm_num

private lemma localDensity_mul_natCard_GL (ℓ : ℕ) (hℓ : ℓ.Prime) :
    localDensity ℓ * (Nat.card (GL (Fin 2) (ZMod ℓ)) : ℝ) =
      (Nat.card {M : GL (Fin 2) (ZMod ℓ) // ¬ IsBadGL2Mod M} : ℝ) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [card_not_badGL2_prime_eq, TauCeti.natCard_GL_fin_two, Nat.card_zmod]
  have h2 : 2 ≤ ℓ := hℓ.two_le
  have hle : ℓ ^ 2 ≤ (ℓ - 1) ^ 2 * (ℓ * (ℓ + 1)) := by
    have : 1 ≤ ℓ - 1 := by omega
    have : 1 ≤ (ℓ - 1) ^ 2 := by nlinarith
    nlinarith
  rw [Nat.cast_sub hle, localDensity_def]
  have h2r : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
  have hℓ_r : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ1_r : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have hℓp_r : (ℓ : ℝ) + 1 ≠ 0 := by linarith
  have hsub1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  push_cast
  rw [hsub1]
  field_simp [hℓ_r, hℓ1_r, hℓp_r]

/-- **Theorem 4.3 (`maincount`), part (i)**: if `E/ℚ` is a Serre curve with `D ≡ 0 (mod 4)`,
then `avoidFinsetPrimeSet E S` has natural density `deltaFinset S` (`main.tex:544`). -/
theorem maincount_part_i (E : WeierstrassCurve ℚ) [E.IsElliptic] (hserre : IsSerreCurve E)
    (hD4 : quadDiscr E % 4 = 0) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    NumberField.Set.HasNaturalDensity (avoidFinsetPrimeSet E S) (deltaFinset S) := by
  have : NeZero (∏ ℓ ∈ S, ℓ) := neZero_prod_of_prime S hS
  exact hasNaturalDensity_avoidFinsetPrimeSet_of_surjective E S hS
    (surjective_galRepMod_prod_of_mod_four_eq_zero E hserre hD4 S hS)

/-- **Theorem 4.3 (`maincount`), part (ii), first case**: if `E/ℚ` is a Serre curve with
`D ≡ 1 (mod 4)` and `2D ∤ ∏_{ℓ ∈ S} ℓ`, then `avoidFinsetPrimeSet E S` has natural density
`deltaFinset S` (`main.tex:547`). -/
theorem maincount_part_ii_not_dvd (E : WeierstrassCurve ℚ) [E.IsElliptic] (hserre : IsSerreCurve E)
    (hD4 : quadDiscr E % 4 = 1) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (hndvd : ¬ 2 * (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S, ℓ) :
    NumberField.Set.HasNaturalDensity (avoidFinsetPrimeSet E S) (deltaFinset S) := by
  have : NeZero (∏ ℓ ∈ S, ℓ) := neZero_prod_of_prime S hS
  exact hasNaturalDensity_avoidFinsetPrimeSet_of_surjective E S hS
    (surjective_galRepMod_prod_of_mod_four_eq_one_not_dvd E hserre hD4 S hS hndvd)

private lemma mem_of_prime_dvd_finset_prod {p : ℕ} (hp : p.Prime)
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (hdvd : p ∣ ∏ ℓ ∈ S, ℓ) : p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpS
    · have ha_pr := hS a (Finset.mem_insert_self a S)
      exact ((ha_pr.dvd_iff_eq hp.ne_one).mp hpa) ▸ Finset.mem_insert_self a S
    · exact Finset.mem_insert_of_mem (ih (fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)) hpS)

/-- **Theorem 4.3 (`maincount`), part (ii), second case**: if `E/ℚ` is a Serre curve with
`D ≡ 1 (mod 4)` and `2D ∣ ∏_{ℓ ∈ S} ℓ`, then `avoidFinsetPrimeSet E S` has natural density
`entanglementFactor (quadDiscr E) * deltaFinset S` (`main.tex:548, 588-619`). -/
theorem maincount_part_ii_dvd (E : WeierstrassCurve ℚ) [E.IsElliptic] (hserre : IsSerreCurve E)
    (hD4 : quadDiscr E % 4 = 1) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (h2D : 2 * (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S, ℓ) :
    NumberField.Set.HasNaturalDensity (avoidFinsetPrimeSet E S)
      (entanglementFactor (quadDiscr E) * deltaFinset S) := by
  let D := (quadDiscr E).natAbs
  let N := ∏ ℓ ∈ S, ℓ
  have : NeZero N := neZero_prod_of_prime S hS
  have (ℓ : S) : NeZero ℓ.1 := ⟨(hS ℓ.1 ℓ.2).ne_zero⟩
  have hDN : D ∣ N := dvd_trans (dvd_mul_left _ _) h2D
  have h2N : 2 ∣ N := dvd_trans (dvd_mul_right _ _) h2D
  have h2S : 2 ∈ S := mem_of_prime_dvd_finset_prod Nat.prime_two hS h2N
  have hD_sf : Squarefree D :=
    squarefree_natAbs_quadDiscr_of_mod_four_eq_one (isFundamentalDiscr_quadDiscr E) hD4
  have hTS : ∀ p ∈ D.primeFactors, p ∈ S := fun p hp ↦
    mem_of_prime_dvd_finset_prod (Nat.prime_of_mem_primeFactors hp) hS
      (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hDN)
  have h2_not_D : 2 ∉ D.primeFactors := by
    intro h2m
    have h2D' : 2 ∣ D := Nat.dvd_of_mem_primeFactors h2m
    have h2Z : (2 : ℤ) ∣ quadDiscr E := Int.natCast_dvd.mpr h2D'
    omega
  let H := serreSubgroupMod E hDN h2N
  have hrange := range_galRepMod_prod_of_mod_four_eq_one_dvd E hserre S hS h2D
  have hdens := hasNaturalDensity_avoidFinsetPrimeSet_eq_card_div E S hS
  have hidx : H.index = 2 := index_serreSubgroupMod_eq_two E hDN h2N
  have hG_pos : 0 < Nat.card (GL (Fin 2) (ZMod N)) := Nat.card_pos
  have hmul_card : Nat.card (GL (Fin 2) (ZMod N)) = 2 * Nat.card H := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    change Nat.card (GL (Fin 2) (ZMod N)) = H.index * Nat.card H at h
    rw [h, hidx]
  have hH_pos : 0 < Nat.card H := by omega
  have hcard_den : Nat.card (galRepMod E N).range = Nat.card H := by
    change Nat.card (galRepMod E (∏ ℓ ∈ S, ℓ)).range = Nat.card (serreSubgroupMod E hDN h2N)
    rw [hrange]
  have hcard_num :
      Nat.card {g : (galRepMod E N).range // isGoodFinsetMat S g.1} =
        Nat.card {g : H // isGoodFinsetMat S g.1} :=
    Nat.card_congr
      { toFun g := ⟨⟨g.1.1, (SetLike.ext_iff.mp hrange g.1.1).mp g.1.2⟩, g.2⟩
        invFun g := ⟨⟨g.1.1, (SetLike.ext_iff.mp hrange g.1.1).mpr g.1.2⟩, g.2⟩
        left_inv _ := Subtype.ext (Subtype.ext rfl)
        right_inv _ := Subtype.ext (Subtype.ext rfl) }
  let eG : GL (Fin 2) (ZMod N) ≃ ∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1) :=
    (prodPrimeFinsetEquiv S hS).toEquiv
  have hsum_num :
      (2 * Nat.card {g : H // isGoodFinsetMat S g.1} : ℝ) =
        ∑ M : GL (Fin 2) (ZMod N),
          if isGoodFinsetMat S M then 1 + ((serreModChar E hDN h2N M : ℤ) : ℝ) else 0 := by
    have hind : ∀ M : GL (Fin 2) (ZMod N),
        (if isGoodFinsetMat S M then 1 + ((serreModChar E hDN h2N M : ℤ) : ℝ) else 0) =
          if isGoodFinsetMat S M ∧ serreModChar E hDN h2N M = 1 then 2 else 0 := by
      intro M
      by_cases hg : isGoodFinsetMat S M
      · by_cases hm : serreModChar E hDN h2N M = 1
        · simp only [hg, hm, and_self, ↓reduceIte, Units.val_one, Int.cast_one]
          norm_num
        · have hneg : serreModChar E hDN h2N M = -1 :=
            (Int.units_eq_one_or (serreModChar E hDN h2N M)).resolve_left hm
          simp only [hg, hneg]
          norm_num
      · simp only [hg, false_and, ↓reduceIte]
    simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (Finset.univ.filter (fun M : GL (Fin 2) (ZMod N) ↦
          isGoodFinsetMat S M ∧ serreModChar E hDN h2N M = 1)).card =
        Nat.card {g : H // isGoodFinsetMat S g.1} := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      let eSub : {M : GL (Fin 2) (ZMod N) //
            isGoodFinsetMat S M ∧ serreModChar E hDN h2N M = 1} ≃
          {g : H // isGoodFinsetMat S g.1} :=
        { toFun M :=
            ⟨⟨M.1, by
                dsimp only [H]
                rw [serreSubgroupMod_def, MonoidHom.mem_ker]
                exact M.2.2⟩,
              M.2.1⟩
          invFun g := ⟨g.1.1, g.2, by
            have hg1 := g.1.2
            change g.1.1 ∈ serreSubgroupMod E hDN h2N at hg1
            rwa [serreSubgroupMod_def, MonoidHom.mem_ker] at hg1⟩
          left_inv _ := Subtype.ext rfl
          right_inv _ := Subtype.ext (Subtype.ext rfl) }
      exact Nat.card_congr eSub
    rw [hcard_eq]
    ring
  have hsplit_sum :
      (∑ M : GL (Fin 2) (ZMod N),
          if isGoodFinsetMat S M then 1 + ((serreModChar E hDN h2N M : ℤ) : ℝ) else 0) =
        (∑ M : GL (Fin 2) (ZMod N), if isGoodFinsetMat S M then (1 : ℝ) else 0) +
          (∑ M : GL (Fin 2) (ZMod N),
            if isGoodFinsetMat S M then ((serreModChar E hDN h2N M : ℤ) : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hg : isGoodFinsetMat S M
    · simp only [hg, ↓reduceIte]
    · simp only [hg, ↓reduceIte, add_zero]
  have hsum_factor (v : ∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1) → ℝ) :
      (∑ f : (∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1)),
          if isGoodFinsetMat S (eG.symm f) then ∏ ℓ : S, v ℓ (f ℓ) else 0) =
        ∏ ℓ : S, ∑ A : GL (Fin 2) (ZMod ℓ.1), if ¬ IsBadGL2Mod A then v ℓ A else 0 := by
    have h1 : (∑ f : (∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1)),
          if isGoodFinsetMat S (eG.symm f) then ∏ ℓ : S, v ℓ (f ℓ) else 0) =
        ∑ f : (∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1)),
          ∏ ℓ : S, (if ¬ IsBadGL2Mod (f ℓ) then v ℓ (f ℓ) else 0) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hg_iff : isGoodFinsetMat S (eG.symm f) ↔ ∀ ℓ : S, ¬ IsBadGL2Mod (f ℓ) := by
        rw [isGoodFinsetMat_iff_prodPrimeFinsetEquiv S hS]
        refine forall_congr' fun ℓ ↦ ?_
        have happly : prodPrimeFinsetEquiv S hS (eG.symm f) ℓ = f ℓ :=
          congrFun (eG.apply_symm_apply f) ℓ
        rw [happly]
      by_cases hf : ∀ ℓ : S, ¬ IsBadGL2Mod (f ℓ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hg_iff.mpr hf) h)]
        refine (Finset.prod_congr rfl fun ℓ _ ↦ ?_).symm
        exact ite_eq_left_iff.mpr (fun h ↦ absurd (hf ℓ) h)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hg_iff.mp h) hf)]
        push Not at hf
        obtain ⟨ℓ₀, hℓ₀⟩ := hf
        exact (Finset.prod_eq_zero (Finset.mem_univ ℓ₀)
          (ite_eq_right_iff.mpr (fun h ↦ absurd hℓ₀ h))).symm
    rw [h1, ← Fintype.prod_sum (fun (ℓ : S) (A : GL (Fin 2) (ZMod ℓ.1)) ↦
      if ¬ IsBadGL2Mod A then v ℓ A else 0)]
  let gCount (ℓ : ℕ) : ℝ := (Nat.card {A : GL (Fin 2) (ZMod ℓ) // ¬ IsBadGL2Mod A} : ℝ)
  have hterm1 :
      (∑ M : GL (Fin 2) (ZMod N), if isGoodFinsetMat S M then (1 : ℝ) else 0) =
        ∏ ℓ : S, gCount ℓ.1 := by
    rw [← Equiv.sum_comp eG.symm]
    have h2 : (∑ f : (∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1)),
          if isGoodFinsetMat S (eG.symm f) then (1 : ℝ) else 0) =
        ∑ f : (∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1)),
          if isGoodFinsetMat S (eG.symm f) then ∏ _ℓ : S, (1 : ℝ) else 0 := by
      simp only [Finset.prod_const_one]
    rw [h2, hsum_factor (fun _ _ ↦ 1)]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let hEx (p : ℕ) (hp : p ∈ D.primeFactors) : p ∥ D :=
    TauCeti.Nat.IsExactDivisor.of_not_sq_dvd (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
      (fun hsq ↦ Nat.squarefree_iff_prime_squarefree.mp hD_sf p
        (Nat.prime_of_mem_primeFactors hp) (by rwa [← sq]))
  let wℓ (ℓ : S) (A : GL (Fin 2) (ZMod ℓ.1)) : ℝ :=
    if h2 : ℓ.1 = 2 then
      ((sgnGL2F2 (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (h2 ▸ dvd_rfl : 2 ∣ ℓ.1) (ZMod 2)) A) : ℤ) : ℝ)
    else if hT : ℓ.1 ∈ D.primeFactors then
      (((DirichletCharacter.exactDivisorFst (hEx ℓ.1 hT) (serreChar E)).toUnitHom A.det : ℤ) : ℝ)
    else 1
  have hchar_factor : ∀ f : (∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1)),
      ((serreModChar E hDN h2N (eG.symm f) : ℤ) : ℝ) = ∏ ℓ : S, wℓ ℓ (f ℓ) := by
    intro f
    let M := eG.symm f
    have heGM : ∀ ℓ : S, prodPrimeFinsetEquiv S hS M ℓ = f ℓ := fun ℓ ↦
      congrFun (eG.apply_symm_apply f) ℓ
    rw [serreModChar_apply, Units.val_mul, Int.cast_mul, mul_comm,
      serreChar_apply_unit_prod_primeFactors E hD4, Units.coe_prod, Int.cast_prod]
    have hw2 : ((sgnGL2F2 (Matrix.GeneralLinearGroup.map (ZMod.castHom h2N (ZMod 2)) M) : ℤ) : ℝ) =
        wℓ ⟨2, h2S⟩ (f ⟨2, h2S⟩) := by
      simp only [wℓ, ↓reduceDIte]
      have hid : ZMod.castHom (dvd_rfl : 2 ∣ 2) (ZMod 2) = RingHom.id (ZMod 2) :=
        RingHom.ext_zmod _ _
      have hm_id : Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_rfl : 2 ∣ 2) (ZMod 2))
          (f ⟨2, h2S⟩) = f ⟨2, h2S⟩ := by
        rw [hid]; apply Matrix.GeneralLinearGroup.ext; intro i j; rfl
      rw [hm_id, ← heGM ⟨2, h2S⟩, prodPrimeFinsetEquiv_apply S hS M ⟨2, h2S⟩]
    have hwD : (∏ p : D.primeFactors,
          (((DirichletCharacter.exactDivisorFst (hEx p.1 p.2) (serreChar E)).toUnitHom
            (ZMod.unitsMap (Nat.dvd_of_mem_primeFactors p.2)
              (Matrix.GeneralLinearGroup.map (ZMod.castHom hDN (ZMod D)) M).det) : ℤ) : ℝ)) =
        ∏ ℓ ∈ (Finset.univ : Finset S).erase ⟨2, h2S⟩, wℓ ℓ (f ℓ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ : Finset S).erase ⟨2, h2S⟩)
        (fun ℓ : S ↦ ℓ.1 ∈ D.primeFactors)]
      have hone : (∏ ℓ ∈ ((Finset.univ : Finset S).erase ⟨2, h2S⟩).filter
          (fun ℓ : S ↦ ℓ.1 ∉ D.primeFactors), wℓ ℓ (f ℓ)) = 1 := by
        refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
        rw [Finset.mem_filter, Finset.mem_erase] at hℓ
        have hne2 : ℓ.1 ≠ 2 := fun h2 ↦ hℓ.1.1 (Subtype.ext h2)
        dsimp only [wℓ]
        rw [dite_eq_right hne2, dite_eq_right hℓ.2]
      rw [hone, mul_one]
      refine Finset.prod_bij (fun p _ ↦ (⟨p.1, hTS p.1 p.2⟩ : S)) ?_ ?_ ?_ ?_
      · intro p _
        rw [Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨fun h ↦ h2_not_D (by
            have hp2 : p.1 = 2 := congrArg Subtype.val h
            exact hp2 ▸ p.2),
          Finset.mem_univ _⟩, p.2⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext (congrArg (Subtype.val : S → ℕ) h)
      · intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        exact ⟨⟨ℓ.1, hℓ.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro p _
        have hne2 : p.1 ≠ 2 := fun h2 ↦ h2_not_D (h2 ▸ p.2)
        dsimp only [wℓ]
        rw [dite_eq_right hne2, dite_eq_left p.2]
        have hdet_p :
            ZMod.unitsMap (Nat.dvd_of_mem_primeFactors p.2)
                (Matrix.GeneralLinearGroup.map (ZMod.castHom hDN (ZMod D)) M).det =
              (f ⟨p.1, hTS p.1 p.2⟩).det := by
          rw [← heGM ⟨p.1, hTS p.1 p.2⟩, prodPrimeFinsetEquiv_apply S hS M ⟨p.1, hTS p.1 p.2⟩]
          apply Units.ext
          rw [ZMod.unitsMap_val, Matrix.GeneralLinearGroup.map_det, Units.coe_map,
            MonoidHom.coe_ofClass, Matrix.GeneralLinearGroup.map_det, Units.coe_map,
            MonoidHom.coe_ofClass,
            ← ZMod.castHom_apply (R := ZMod p.1) (h := Nat.dvd_of_mem_primeFactors p.2),
            ← RingHom.comp_apply, ZMod.castHom_comp]
        rw [hdet_p]
    rw [hw2, hwD]
    exact Finset.mul_prod_erase (Finset.univ : Finset S) (fun ℓ ↦ wℓ ℓ (f ℓ))
      (Finset.mem_univ (⟨2, h2S⟩ : S))
  have hterm2 :
      (∑ M : GL (Fin 2) (ZMod N),
          if isGoodFinsetMat S M then ((serreModChar E hDN h2N M : ℤ) : ℝ) else 0) =
        (∏ ℓ : S, gCount ℓ.1) *
          ∏ ℓ ∈ D.primeFactors, (-(ℓ : ℝ)) / ((ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1) := by
    have h1 :
        (∑ M : GL (Fin 2) (ZMod N),
            if isGoodFinsetMat S M then ((serreModChar E hDN h2N M : ℤ) : ℝ) else 0) =
          ∏ ℓ : S, ∑ A : GL (Fin 2) (ZMod ℓ.1), if ¬ IsBadGL2Mod A then wℓ ℓ A else 0 := by
      rw [← Equiv.sum_comp eG.symm]
      have hcf : (∑ f : (∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1)),
            if isGoodFinsetMat S (eG.symm f) then ((serreModChar E hDN h2N (eG.symm f) : ℤ) : ℝ)
            else 0) =
          ∑ f : (∀ ℓ : S, GL (Fin 2) (ZMod ℓ.1)),
            if isGoodFinsetMat S (eG.symm f) then ∏ ℓ : S, wℓ ℓ (f ℓ) else 0 := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [hchar_factor f]
      exact hcf.trans (hsum_factor wℓ)
    let cℓ (ℓ : S) : ℝ :=
      if ℓ.1 ∈ D.primeFactors then
        (-(ℓ.1 : ℝ)) / ((ℓ.1 : ℝ) ^ 3 - (ℓ.1 : ℝ) ^ 2 - 2 * (ℓ.1 : ℝ) + 1)
      else 1
    have hfac_eq : ∀ ℓ : S,
        (∑ A : GL (Fin 2) (ZMod ℓ.1), if ¬ IsBadGL2Mod A then wℓ ℓ A else 0) =
          gCount ℓ.1 * cℓ ℓ := by
      intro ℓ
      by_cases h2 : ℓ.1 = 2
      · rcases ℓ with ⟨ℓv, hℓm⟩
        dsimp only at h2 ⊢
        subst h2
        have hnotT : (2 : ℕ) ∉ D.primeFactors := h2_not_D
        simp only [cℓ, hnotT, ↓reduceIte, mul_one]
        have hid : ZMod.castHom (dvd_rfl : 2 ∣ 2) (ZMod 2) = RingHom.id (ZMod 2) :=
          RingHom.ext_zmod _ _
        have hsimp : ∀ A : GL (Fin 2) (ZMod 2),
            wℓ ⟨2, hℓm⟩ A = ((sgnGL2F2 A : ℤ) : ℝ) := fun A ↦ by
          dsimp only [wℓ]
          rw [dite_eq_left rfl]
          have hm_id : Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_rfl : 2 ∣ 2) (ZMod 2)) A =
              A := by rw [hid]; apply Matrix.GeneralLinearGroup.ext; intro i j; rfl
          rw [hm_id]
        simp_rw [hsimp]
        rw [sum_sgn_not_bad_zmod_two]
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        dsimp only [gCount]
        rw [card_not_badGL2_prime_eq 2, TauCeti.natCard_GL_fin_two_of_card_eq_two (Nat.card_zmod 2)]
        norm_num
      · by_cases hT : ℓ.1 ∈ D.primeFactors
        · have hℓ_pr : ℓ.1.Prime := hS ℓ.1 ℓ.2
          have : Fact ℓ.1.Prime := ⟨hℓ_pr⟩
          have : NeZero ℓ.1 := ⟨hℓ_pr.ne_zero⟩
          have hsimp : ∀ A : GL (Fin 2) (ZMod ℓ.1),
              wℓ ℓ A = (((DirichletCharacter.exactDivisorFst (hEx ℓ.1 hT)
                (serreChar E)).toUnitHom A.det : ℤ) : ℝ) := fun A ↦ by
            dsimp only [wℓ]; rw [dite_eq_right h2, dite_eq_left hT]
          simp_rw [hsimp]
          have hχ_prim : (DirichletCharacter.exactDivisorFst (hEx ℓ.1 hT)
              (serreChar E)).IsPrimitive := by
            rw [DirichletCharacter.isPrimitive_exactDivisorFst_iff,
              (DirichletCharacter.isPrimitive_def _).mp (isPrimitive_serreChar E)]
            exact Nat.dvd_of_mem_primeFactors hT
          rw [sum_chi_det_not_bad_eq ℓ.1 _ hχ_prim (serreChar_unit_quad E (hEx ℓ.1 hT))]
          simp only [cℓ, hT, ↓reduceIte]
          dsimp only [gCount]
          rw [card_not_badGL2_prime_eq ℓ.1, TauCeti.natCard_GL_fin_two, Nat.card_zmod]
          have h3 : 3 ≤ ℓ.1 := by
            have := hℓ_pr.two_le; omega
          have hle : ℓ.1 ^ 2 ≤ (ℓ.1 - 1) ^ 2 * (ℓ.1 * (ℓ.1 + 1)) := by
            have : 1 ≤ ℓ.1 - 1 := by omega
            have : 1 ≤ (ℓ.1 - 1) ^ 2 := by nlinarith
            nlinarith
          rw [Nat.cast_sub hle]
          have h3r : (3 : ℝ) ≤ ℓ.1 := by exact_mod_cast h3
          have hsub1 : ((ℓ.1 - 1 : ℕ) : ℝ) = (ℓ.1 : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          push_cast
          rw [hsub1]
          have hden_pos : (0 : ℝ) < (ℓ.1 : ℝ) ^ 3 - (ℓ.1 : ℝ) ^ 2 - 2 * (ℓ.1 : ℝ) + 1 := by
            nlinarith
          have hnum_fac :
              (((ℓ.1 : ℝ) - 1) ^ 2 * ((ℓ.1 : ℝ) * ((ℓ.1 : ℝ) + 1)) - (ℓ.1 : ℝ) ^ 2) =
                (ℓ.1 : ℝ) * ((ℓ.1 : ℝ) ^ 3 - (ℓ.1 : ℝ) ^ 2 - 2 * (ℓ.1 : ℝ) + 1) := by ring
          calc -((ℓ.1 : ℝ) ^ 2)
              = (ℓ.1 : ℝ) * (-(ℓ.1 : ℝ)) *
                  (((ℓ.1 : ℝ) ^ 3 - (ℓ.1 : ℝ) ^ 2 - 2 * (ℓ.1 : ℝ) + 1) /
                    ((ℓ.1 : ℝ) ^ 3 - (ℓ.1 : ℝ) ^ 2 - 2 * (ℓ.1 : ℝ) + 1)) := by
                  rw [div_self hden_pos.ne', mul_one]; ring
            _ = (((ℓ.1 : ℝ) - 1) ^ 2 * ((ℓ.1 : ℝ) * ((ℓ.1 : ℝ) + 1)) - (ℓ.1 : ℝ) ^ 2) *
                  ((-(ℓ.1 : ℝ)) / ((ℓ.1 : ℝ) ^ 3 - (ℓ.1 : ℝ) ^ 2 - 2 * (ℓ.1 : ℝ) + 1)) := by
                  rw [hnum_fac]; ring
        · have hsimp : ∀ A : GL (Fin 2) (ZMod ℓ.1), wℓ ℓ A = 1 := fun A ↦ by
            dsimp only [wℓ]; rw [dite_eq_right h2, dite_eq_right hT]
          simp_rw [hsimp]
          dsimp only [cℓ, gCount]
          rw [ite_eq_right hT, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_one, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [h1]
    simp_rw [hfac_eq, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset S)
      (fun ℓ : S ↦ ℓ.1 ∈ D.primeFactors)]
    have hone : (∏ ℓ ∈ (Finset.univ : Finset S).filter (fun ℓ : S ↦ ℓ.1 ∉ D.primeFactors),
        cℓ ℓ) = 1 := by
      refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
      rw [Finset.mem_filter] at hℓ
      simp only [cℓ, hℓ.2, ↓reduceIte]
    rw [hone, mul_one]
    refine Finset.prod_bij (fun ℓ _ ↦ ℓ.1) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ
      exact hℓ.2
    · intro ℓ₁ _ ℓ₂ _ h
      exact Subtype.ext h
    · intro p hp
      exact ⟨⟨p, hTS p hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    · intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ
      simp only [cℓ, hℓ.2, ↓reduceIte]
  have hterm1_eq :
      (∏ ℓ : S, gCount ℓ.1) = deltaFinset S * (Nat.card (GL (Fin 2) (ZMod N)) : ℝ) := by
    have heG_card : Nat.card (GL (Fin 2) (ZMod N)) = ∏ ℓ ∈ S, Nat.card (GL (Fin 2) (ZMod ℓ)) := by
      rw [Nat.card_congr eG, Nat.card_pi,
        Finset.prod_coe_sort S (fun ℓ ↦ Nat.card (GL (Fin 2) (ZMod ℓ)))]
    rw [heG_card, deltaFinset_def, Nat.cast_prod, ← Finset.prod_mul_distrib,
      Finset.prod_coe_sort S (fun ℓ ↦ gCount ℓ)]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    dsimp only [gCount]
    rw [localDensity_mul_natCard_GL ℓ (hS ℓ hℓ)]
  have hmod_ne0 : quadDiscr E % 4 ≠ 0 := by omega
  have hent_eq :
      entanglementFactor (quadDiscr E) =
        1 + ∏ ℓ ∈ D.primeFactors, (-(ℓ : ℝ)) / ((ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1) := by
    rw [entanglementFactor_def, ite_eq_right hmod_ne0]
  have hfinal_eq :
      (Nat.card {g : (galRepMod E N).range // isGoodFinsetMat S g.1} : ℝ) /
          Nat.card (galRepMod E N).range =
        entanglementFactor (quadDiscr E) * deltaFinset S := by
    rw [hcard_num, hcard_den]
    have hmul : (2 : ℝ) * Nat.card {g : H // isGoodFinsetMat S g.1} =
        entanglementFactor (quadDiscr E) * deltaFinset S * (2 * Nat.card H) := by
      calc (2 : ℝ) * Nat.card {g : H // isGoodFinsetMat S g.1}
          = (2 * Nat.card {g : H // isGoodFinsetMat S g.1} : ℝ) := by ring
        _ = (∏ ℓ : S, gCount ℓ.1) + (∏ ℓ : S, gCount ℓ.1) *
              ∏ ℓ ∈ D.primeFactors,
                (-(ℓ : ℝ)) / ((ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1) := by
              rw [hsum_num, hsplit_sum, hterm1, hterm2]
        _ = (∏ ℓ : S, gCount ℓ.1) * entanglementFactor (quadDiscr E) := by
              rw [hent_eq]; ring
        _ = deltaFinset S * (Nat.card (GL (Fin 2) (ZMod N)) : ℝ) *
              entanglementFactor (quadDiscr E) := by rw [hterm1_eq]
        _ = entanglementFactor (quadDiscr E) * deltaFinset S * (2 * Nat.card H) := by
              rw [hmul_card]; push_cast; ring
    have h2H_ne : (2 : ℝ) * Nat.card H ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hH_pos.ne')
    have hH_ne : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
    apply mul_right_cancel₀ h2H_ne
    field_simp [hH_ne] at *
    linarith
  exact hfinal_eq ▸ hdens

/-- **Theorem 4.3 (`maincount`, `main.tex:538-550`)**: full classification of the natural density
of `avoidFinsetPrimeSet E S` for every Serre curve `E/ℚ` and finite set of primes `S`. -/
theorem maincount (E : WeierstrassCurve ℚ) [E.IsElliptic] (hserre : IsSerreCurve E)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    NumberField.Set.HasNaturalDensity (avoidFinsetPrimeSet E S)
      (if quadDiscr E % 4 = 0 then deltaFinset S
       else if 2 * (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S, ℓ then
         entanglementFactor (quadDiscr E) * deltaFinset S
       else deltaFinset S) := by
  rcases quadDiscr_mod_four E with h0 | h1
  · simp only [h0, ↓reduceIte]
    exact maincount_part_i E hserre h0 S hS
  · have hne : quadDiscr E % 4 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    split_ifs with h2D
    · exact maincount_part_ii_dvd E hserre h1 S hS h2D
    · exact maincount_part_ii_not_dvd E hserre h1 S hS h2D

/-- Specialization of Theorem 4.3 (`main.tex:463-464`) to `Example \ref{-3n2}`: for any Serre
curve `E/ℚ` with discriminant `-3 * n^2` (`n ≠ 0`), `avoidFinsetPrimeSet E {2, 3}` has natural
density `5 / 24`. -/
theorem hasNaturalDensity_avoidFinset_two_three_of_discr_neg_three (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (hserre : IsSerreCurve E) {n : ℤ} (hn : n ≠ 0)
    (hΔ : E.Δ = -3 * (n : ℚ) ^ 2) :
    NumberField.Set.HasNaturalDensity (avoidFinsetPrimeSet E {2, 3}) (5 / 24) := by
  have hD : quadDiscr E = -3 :=
    (quadField_le_inf_divisionField_of_Δ_eq_neg_three_mul_sq E hn hΔ).1
  have hS : ∀ ℓ ∈ ({2, 3} : Finset ℕ), ℓ.Prime := by
    intro ℓ hℓ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> decide
  have hmc := maincount E hserre {2, 3} hS
  have h2D : 2 * (quadDiscr E).natAbs ∣ ∏ ℓ ∈ ({2, 3} : Finset ℕ), ℓ := by
    rw [hD]; decide
  have hne : quadDiscr E % 4 ≠ 0 := by rw [hD]; decide
  simp only [hne, ↓reduceIte, h2D] at hmc
  rwa [hD, entanglementFactor_neg_three_mul_deltaFinset_eq] at hmc

end

end

end Papers.arxiv_2111_02562
