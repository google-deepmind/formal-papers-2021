module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edileno de Almeida Santos, Sergio
   Rodrigues, "Positive characteristic Darboux-Jouanolou integrability of differential forms",
   arXiv:2102.00520v1, https://arxiv.org/abs/2102.00520v1, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00520.FormSpacesAndCofactors
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Irreducible Polynomials over `ZMod 2` for Refutation Witnesses

Constructs concrete families of distinct irreducible polynomials over `ZMod 2` with nonvanishing
derivatives and verifies `toMvPolynomial` embedding properties inside
`namespace Papers.arxiv_2102_00520`.
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial
open scoped Polynomial

section MvPolynomialHelpers

private lemma eq_one_of_isUnit_zmod2_mvPoly {σ : Type*} {u : MvPolynomial σ (ZMod 2)}
    (hu : IsUnit u) : u = 1 := by
  obtain ⟨r, hr, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) r with rfl | rfl
  · exact absurd hr not_isUnit_zero
  · simp

/-- Over `ZMod 2`, two polynomials are distinct (`DistinctIrreds`) iff they are unequal. -/
theorem distinctIrreds_zmod2_iff {n : ℕ} {f g : MvPolynomial (Fin n) (ZMod 2)} :
    DistinctIrreds (ZMod 2) n f g ↔ f ≠ g := by
  rw [distinctIrreds_iff, not_iff_not]
  exact ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, eq_one_of_isUnit_zmod2_mvPoly u.isUnit, mul_one],
    fun h ↦ h ▸ Associated.refl f⟩

/-- Embedding a univariate irreducible polynomial along variable `i` preserves irreducibility. -/
theorem irreducible_toMvPolynomial {K : Type*} [Field K] {n : ℕ} (i : Fin n)
    {P : K[X]} (hP : Irreducible P) : Irreducible (P.toMvPolynomial i) := by
  let e : MvPolynomial { b : Fin n // b ≠ i } K[X] ≃ₐ[K] MvPolynomial (Fin n) K :=
    (MvPolynomial.optionEquivRight K { b : Fin n // b ≠ i }).symm.trans
      (MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe i))
  have heC : ∀ Q : K[X], e (MvPolynomial.C Q) = Q.toMvPolynomial i := by
    have hring : e.toRingHom.comp MvPolynomial.C =
        (Polynomial.toMvPolynomial (R := K) i).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        change rename (Equiv.optionSubtypeNe i) ((MvPolynomial.optionEquivRight K _).symm
          (MvPolynomial.C (Polynomial.C r))) = (Polynomial.C r).toMvPolynomial i
        rw [Polynomial.toMvPolynomial_C, ← MvPolynomial.optionEquivRight_C,
          AlgEquiv.symm_apply_apply, MvPolynomial.rename_C]
      · change rename (Equiv.optionSubtypeNe i) ((MvPolynomial.optionEquivRight K _).symm
          (MvPolynomial.C Polynomial.X)) = Polynomial.X.toMvPolynomial i
        rw [Polynomial.toMvPolynomial_X, ← MvPolynomial.optionEquivRight_X_none,
          AlgEquiv.symm_apply_apply, MvPolynomial.rename_X, Equiv.optionSubtypeNe_none]
    exact fun Q ↦ RingHom.congr_fun hring Q
  have hC : Irreducible (MvPolynomial.C P : MvPolynomial { b : Fin n // b ≠ i } K[X]) := by
    refine ⟨fun hu ↦ hP.not_isUnit ?_, fun A B hAB ↦ ?_⟩
    · obtain ⟨u, hu'⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨constantCoeff (u⁻¹ : _ˣ).val, ?_⟩
      have hm := congrArg constantCoeff u.mul_inv
      rwa [map_mul, map_one, hu', constantCoeff_C] at hm
    · have hP0 : (MvPolynomial.C P : MvPolynomial { b : Fin n // b ≠ i } K[X]) ≠ 0 := by
        simpa using hP.ne_zero
      have hA0 : A ≠ 0 := fun h0 ↦ hP0 (by simp [hAB, h0])
      have hB0 : B ≠ 0 := fun h0 ↦ hP0 (by simp [hAB, h0])
      have hdeg : A.totalDegree + B.totalDegree = 0 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain hA0 hB0, ← hAB, MvPolynomial.totalDegree_C]
      have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : A.totalDegree = 0)
      have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : B.totalDegree = 0)
      rw [hAC, hBC, ← map_mul, MvPolynomial.C_inj] at hAB
      rcases hP.isUnit_or_isUnit hAB with ha | hb
      · exact Or.inl (by rw [hAC]; exact RingHom.isUnit_map MvPolynomial.C ha)
      · exact Or.inr (by rw [hBC]; exact RingHom.isUnit_map MvPolynomial.C hb)
  rw [← heC P]; exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hC

/-- `Polynomial.toMvPolynomial i` is injective. -/
theorem toMvPolynomial_injective {K : Type*} [Field K] {n : ℕ} (i : Fin n) :
    Function.Injective (Polynomial.toMvPolynomial (R := K) i) := fun P Q hPQ ↦ by
  simpa [MvPolynomial.aeval_toMvPolynomial] using
    congrArg (MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : K[X]))) hPQ

/-- Partial derivative along `i` commutes with `Polynomial.toMvPolynomial i`. -/
theorem pderiv_toMvPolynomial_self {K : Type*} [Field K] {n : ℕ} (i : Fin n) (P : K[X]) :
    MvPolynomial.pderiv i (P.toMvPolynomial i) = (Polynomial.derivative P).toMvPolynomial i := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial k a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X, Derivation.leibniz,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
      Polynomial.derivative_C_mul_X_pow, map_natCast, smul_eq_mul]; ring

/-- Partial derivative along `j ≠ i` annihilates `P.toMvPolynomial i`. -/
theorem pderiv_toMvPolynomial_ne {K : Type*} [Field K] {n : ℕ} {i j : Fin n}
    (hij : j ≠ i) (P : K[X]) : MvPolynomial.pderiv j (P.toMvPolynomial i) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial k a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X, Derivation.leibniz,
      MvPolynomial.pderiv_C, smul_zero, add_zero, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne hij.symm, mul_zero]

/-- Differential of `P.toMvPolynomial 0` over `ZMod 2` when `P.derivative ≠ 0`. -/
theorem D_toMvPolynomial_zero {n : ℕ} [NeZero n] (P : (ZMod 2)[X])
    (hP : Polynomial.derivative P ≠ 0) :
    KaehlerDifferential.D (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))
        (P.toMvPolynomial (0 : Fin n)) =
      MvPolynomial.pderiv 0 (P.toMvPolynomial (0 : Fin n)) • polyKaehlerBasis (ZMod 2) n 0 ∧
      KaehlerDifferential.D (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))
        (P.toMvPolynomial (0 : Fin n)) ≠ 0 := by
  have hD : KaehlerDifferential.D (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))
      (P.toMvPolynomial (0 : Fin n)) ≠ 0 := fun h0 ↦ by
    have hp0 := (D_poly_eq_zero_iff_forall_pderiv (ZMod 2) n
      (P.toMvPolynomial (0 : Fin n))).mp h0 0
    rw [pderiv_toMvPolynomial_self,
      ← (Polynomial.toMvPolynomial (R := ZMod 2) 0).map_zero] at hp0
    exact hP (toMvPolynomial_injective 0 hp0)
  refine ⟨?_, hD⟩
  have hrep := ((polyKaehlerBasis (ZMod 2) n).sum_repr (KaehlerDifferential.D (ZMod 2)
    (MvPolynomial (Fin n) (ZMod 2)) (P.toMvPolynomial (0 : Fin n)))).symm
  rw [Finset.sum_eq_single 0] at hrep
  · rw [polyKaehlerBasis_def, KaehlerDifferential.mvPolynomialBasis_repr_apply,
      ← polyKaehlerBasis_def] at hrep
    exact hrep
  · intro j _ hj
    rw [polyKaehlerBasis_def, KaehlerDifferential.mvPolynomialBasis_repr_apply,
      pderiv_toMvPolynomial_ne hj, zero_smul]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin n)) h

end MvPolynomialHelpers

section BitmaskIrreducibles

private noncomputable def polyOfBits : ℕ → (ZMod 2)[X]
  | 0 => 0
  | n + 1 => (if (n + 1) % 2 = 1 then 1 else 0) + Polynomial.X * polyOfBits ((n + 1) / 2)

private lemma polyOfBits_zero : polyOfBits 0 = 0 := by simp [polyOfBits]

private lemma polyOfBits_step (n : ℕ) :
    polyOfBits n = (if n % 2 = 1 then 1 else 0) + Polynomial.X * polyOfBits (n / 2) := by
  cases n <;> simp [polyOfBits]

private lemma coeff_polyOfBits (n k : ℕ) :
    (polyOfBits n).coeff k = if n.testBit k then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    rw [polyOfBits_step, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero,
      Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : n % 2 = 1 <;> simp [h]
  | succ k ih =>
    rw [polyOfBits_step, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, pow_succ']
    split_ifs <;> simp [Polynomial.coeff_one]

private lemma polyOfBits_injective : Function.Injective polyOfBits := fun a b hab ↦
  Nat.eq_of_testBit_eq fun k ↦ by
    have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff k) hab
    rw [coeff_polyOfBits, coeff_polyOfBits] at hc
    by_cases ha : a.testBit k <;> by_cases hb : b.testBit k <;> simp_all

private lemma polyOfBits_xor (a b : ℕ) : polyOfBits (a ^^^ b) = polyOfBits a + polyOfBits b := by
  ext k; simp only [Polynomial.coeff_add, coeff_polyOfBits, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

private lemma polyOfBits_shiftLeft_one (n : ℕ) :
    polyOfBits (n <<< 1) = Polynomial.X * polyOfBits n := by
  rw [polyOfBits_step (n <<< 1)]; simp [Nat.shiftLeft_eq]

private def clMulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => (if a % 2 = 1 then b else 0) ^^^ (clMulAux k (a / 2) b <<< 1)

private lemma polyOfBits_clMulAux : ∀ (k a b : ℕ), a < 2 ^ k →
    polyOfBits (clMulAux k a b) = polyOfBits a * polyOfBits b
  | 0, a, b, ha => by rw [Nat.lt_one_iff.mp ha, clMulAux, polyOfBits_zero, zero_mul]
  | k + 1, a, b, ha => by
    rw [clMulAux, polyOfBits_xor, polyOfBits_shiftLeft_one,
      polyOfBits_clMulAux k (a / 2) b (by omega), polyOfBits_step a]
    split_ifs
    · ring
    · rw [polyOfBits_zero, zero_add]; ring

private lemma natDegree_polyOfBits_le : ∀ (k m : ℕ), m < 2 ^ k → (polyOfBits m).natDegree ≤ k - 1
  | 0, m, hm => by rw [Nat.lt_one_iff.mp hm, polyOfBits_zero]; simp
  | k + 1, m, hm => by
    rw [polyOfBits_step]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by split_ifs <;> simp) ?_)
    cases k with
    | zero => rw [show m / 2 = 0 by omega, polyOfBits_zero, mul_zero]; simp
    | succ k =>
      refine le_trans Polynomial.natDegree_mul_le ?_
      have ih := natDegree_polyOfBits_le (k + 1) (m / 2) (by omega)
      rw [Polynomial.natDegree_X]; omega

private lemma one_le_natDegree_polyOfBits {m : ℕ} (hm2 : 2 ≤ m) :
    1 ≤ (polyOfBits m).natDegree := by
  by_contra h0
  have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : (polyOfBits m).natDegree = 0)
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) ((polyOfBits m).coeff 0) with hc | hc
  · have := polyOfBits_injective (show polyOfBits m = polyOfBits 0 by
      rw [hC, hc, map_zero, polyOfBits_zero]); omega
  · have := polyOfBits_injective (show polyOfBits m = polyOfBits 1 by
      rw [hC, hc, map_one, polyOfBits_step 1]; simp [polyOfBits_zero]); omega

private lemma exists_polyOfBits_of_natDegree_lt :
    ∀ (k : ℕ) (g : (ZMod 2)[X]), g.natDegree < k → g ≠ 0 →
      ∃ m, 1 ≤ m ∧ m < 2 ^ k ∧ polyOfBits m = g
  | 0, _, h, _ => by omega
  | k + 1, g, hdeg, hg0 => by
    have h01 : g.coeff 0 = 0 ∨ g.coeff 0 = 1 :=
      (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (g.coeff 0)
    by_cases hdx : g.divX = 0
    · have hc : g = Polynomial.C (g.coeff 0) := by
        simpa [hdx] using (Polynomial.X_mul_divX_add g).symm
      rcases h01 with hc0 | hc1
      · exact absurd (by rw [hc, hc0, map_zero]) hg0
      · refine ⟨1, by decide, Nat.one_lt_two_pow (Nat.succ_ne_zero k), ?_⟩
        rw [polyOfBits_step 1, show (1 : ℕ) / 2 = 0 by decide, polyOfBits_zero, mul_zero,
          add_zero, hc, hc1, map_one]; norm_num
    · have hdx_deg : g.divX.natDegree < k := by
        have hmul : (Polynomial.X * g.divX).natDegree ≤ g.natDegree := by
          have := congrArg Polynomial.natDegree (Polynomial.X_mul_divX_add g)
          by_cases hc : Polynomial.C (g.coeff 0) = 0
          · rw [hc, add_zero] at this; exact this.le
          · rw [Polynomial.natDegree_add_C] at this; exact this.le
        rw [Polynomial.natDegree_X_mul hdx] at hmul; omega
      obtain ⟨m₁, hm₁1, hm₁k, hm₁eq⟩ := exists_polyOfBits_of_natDegree_lt k g.divX hdx_deg hdx
      let b0 := if g.coeff 0 = 0 then 0 else 1
      have hdiv : (b0 + 2 * m₁) / 2 = m₁ := by dsimp [b0]; split_ifs <;> omega
      have hmod : (b0 + 2 * m₁) % 2 = b0 := by dsimp [b0]; split_ifs <;> omega
      refine ⟨b0 + 2 * m₁, by omega, by dsimp [b0]; split_ifs <;> omega, ?_⟩
      rw [polyOfBits_step, hdiv, hmod, hm₁eq, add_comm]
      have hmain := Polynomial.X_mul_divX_add g
      rcases h01 with hc0 | hc1
      · simpa [b0, hc0] using hmain
      · simpa [b0, hc1] using hmain

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, a, p => p a
  | k + 1, a, p => allPow2 k a p && allPow2 k (a + 2 ^ k) p

private lemma allPow2_iff : ∀ k a p,
    allPow2 k a p = true ↔ ∀ x, a ≤ x → x < a + 2 ^ k → p x = true
  | 0, a, p => ⟨fun h x hx1 hx2 ↦ by rwa [show x = a by omega], fun h ↦ h a le_rfl (by omega)⟩
  | k + 1, a, p => by
    rw [allPow2, Bool.and_eq_true, allPow2_iff k a p, allPow2_iff k (a + 2 ^ k) p,
      Nat.pow_succ, mul_two]
    refine ⟨fun ⟨h1, h2⟩ x hax hx ↦ ?_,
      fun h ↦ ⟨fun x hax hx ↦ h x hax (by omega), fun x hax hx ↦ h x (by omega) (by omega)⟩⟩
    rcases lt_or_ge x (a + 2 ^ k) with hlt | hge
    · exact h1 x hax hlt
    · exact h2 x hge (by omega)

private lemma irreducible_polyOfBits_of_clMul {m : ℕ} (hm2 : 2 ≤ m) (hm256 : m < 256)
    (h16 : ∀ x ∈ Finset.Ico 2 16,
      ∃ d ∈ ([2, 3, 7, 11, 13] : List ℕ), ∃ q ∈ Finset.range 8, clMulAux 4 d q = x)
    (hchk : ∀ d ∈ ([2, 3, 7, 11, 13] : List ℕ), ∀ y, 2 ≤ y → y < 128 → clMulAux 4 d y ≠ m) :
    Irreducible (polyOfBits m) := by
  have hm_deg7 : (polyOfBits m).natDegree ≤ 7 := natDegree_polyOfBits_le 8 m hm256
  have hm_deg1 : 1 ≤ (polyOfBits m).natDegree := one_le_natDegree_polyOfBits hm2
  have hpm0 : polyOfBits m ≠ 0 := fun h0 ↦ by
    have := polyOfBits_injective (h0.trans polyOfBits_zero.symm); omega
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hpm0 (by simp [hab, h0])
  have hb0 : b ≠ 0 := fun h0 ↦ hpm0 (by simp [hab, h0])
  have hunit : ∀ p : (ZMod 2)[X], p ≠ 0 → p.natDegree = 0 → IsUnit p := fun p hp0 hp ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hp0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp, h0, map_zero]))
  by_cases ha : a.natDegree = 0; · exact Or.inl (hunit a ha0 ha)
  by_cases hb : b.natDegree = 0; · exact Or.inr (hunit b hb0 hb)
  exfalso
  have hhalf : ∀ x y : (ZMod 2)[X], x ≠ 0 → y ≠ 0 → polyOfBits m = x * y →
      x.natDegree ≠ 0 → y.natDegree ≠ 0 → x.natDegree ≤ y.natDegree → False := by
    intro x y hx0 hy0 hxy hx hy hle
    have hsum : x.natDegree + y.natDegree = (polyOfBits m).natDegree := by
      rw [hxy, Polynomial.natDegree_mul hx0 hy0]
    obtain ⟨mx, _, hmx16, hmxeq⟩ := exists_polyOfBits_of_natDegree_lt 4 x (by omega) hx0
    have hmx2 : 2 ≤ mx := by
      by_contra hlt
      have h0 : x.natDegree = 0 := by
        rcases (by omega : mx = 0 ∨ mx = 1) with rfl | rfl <;>
          rw [← hmxeq, polyOfBits_step] <;> simp [polyOfBits_zero]
      exact hx h0
    obtain ⟨d, hd_mem, q, _, hdq⟩ := h16 mx (Finset.mem_Ico.mpr ⟨hmx2, hmx16⟩)
    have hd16 : d < 2 ^ 4 :=
      (by decide : ∀ z ∈ ([2, 3, 7, 11, 13] : List ℕ), z < 16) d hd_mem
    have hdeq : polyOfBits d * (polyOfBits q * y) = polyOfBits m := by
      rw [← mul_assoc, ← polyOfBits_clMulAux 4 d q hd16, hdq, hmxeq, hxy]
    have hqy0 : polyOfBits q * y ≠ 0 := fun h0 ↦ hpm0 (by rw [← hdeq, h0, mul_zero])
    have hq0 : polyOfBits q ≠ 0 := fun h0 ↦ hqy0 (by rw [h0, zero_mul])
    have hd2 : 2 ≤ d := (by decide : ∀ z ∈ ([2, 3, 7, 11, 13] : List ℕ), 2 ≤ z) d hd_mem
    have hd0 : polyOfBits d ≠ 0 := fun h0 ↦ hpm0 (by rw [← hdeq, h0, zero_mul])
    have hd_deg : 1 ≤ (polyOfBits d).natDegree := one_le_natDegree_polyOfBits hd2
    have hsum2 : (polyOfBits d).natDegree + (polyOfBits q * y).natDegree =
        (polyOfBits m).natDegree := by rw [← hdeq, Polynomial.natDegree_mul hd0 hqy0]
    have hqy_deg1 : 1 ≤ (polyOfBits q * y).natDegree := by
      rw [Polynomial.natDegree_mul hq0 hy0]; omega
    obtain ⟨my, _, hmy128, hmyeq⟩ :=
      exists_polyOfBits_of_natDegree_lt 7 (polyOfBits q * y) (by omega) hqy0
    have hmy2 : 2 ≤ my := by
      by_contra hlt
      have h0 : (polyOfBits q * y).natDegree = 0 := by
        rcases (by omega : my = 0 ∨ my = 1) with rfl | rfl <;>
          rw [← hmyeq, polyOfBits_step] <;> simp [polyOfBits_zero]
      omega
    exact hchk d hd_mem my hmy2 hmy128
      (polyOfBits_injective (by rw [polyOfBits_clMulAux 4 d my hd16, hmyeq, hdeq]))
  rcases le_or_gt a.natDegree b.natDegree with hle | hgt
  · exact hhalf a b ha0 hb0 hab ha hb hle
  · exact hhalf b a hb0 ha0 (hab.trans (mul_comm a b)) hb ha hgt.le

private def masksList : List ℕ :=
  [2, 3, 7, 11, 13, 19, 25, 31, 37, 41, 47, 55, 59, 61, 67, 73, 87, 91, 97, 103, 109, 115, 117,
    131, 137]

private def masks25 : Fin 25 → ℕ :=
  ![2, 3, 7, 11, 13, 19, 25, 31, 37, 41, 47, 55, 59, 61, 67, 73, 87, 91, 97, 103, 109, 115, 117,
    131, 137]

private lemma masks25_strictMono : StrictMono masks25 :=
  Fin.strictMono_iff_lt_succ.mpr (by decide)

private lemma masks25_irred (i : Fin 25) : Irreducible (polyOfBits (masks25 i)) := by
  have hm_mem : ∀ j : Fin 25, masks25 j ∈ masksList := by decide
  have hm2 : ∀ j : Fin 25, 2 ≤ masks25 j := by decide
  have hm256 : ∀ j : Fin 25, masks25 j < 256 := by decide
  have h16 : ∀ x ∈ Finset.Ico 2 16,
      ∃ d ∈ ([2, 3, 7, 11, 13] : List ℕ), ∃ q ∈ Finset.range 8, clMulAux 4 d q = x := by decide
  have hchkB : masksList.all (fun m ↦ ([2, 3, 7, 11, 13] : List ℕ).all (fun d ↦
      allPow2 7 0 (fun y ↦ decide (y < 2) || (clMulAux 4 d y != m)))) = true := by decide
  have hchk : ∀ d ∈ ([2, 3, 7, 11, 13] : List ℕ), ∀ y, 2 ≤ y → y < 128 →
      clMulAux 4 d y ≠ masks25 i := by
    intro d hd y hy2 hy128
    have hb := (allPow2_iff 7 0 _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp hchkB _ (hm_mem i)) d hd) y (by omega) hy128
    simpa [show ¬ (y < 2) by omega] using hb
  exact irreducible_polyOfBits_of_clMul (hm2 i) (hm256 i) h16 hchk

private lemma masks25_deriv_ne_zero (i : Fin 25) :
    Polynomial.derivative (polyOfBits (masks25 i)) ≠ 0 := by
  have hodd : ∀ j : Fin 25,
      ∃ k ∈ ([1, 3, 5, 7] : List ℕ), (masks25 j).testBit k = true := by decide
  obtain ⟨k, hk, hbit⟩ := hodd i
  have hodd_k : k % 2 = 1 := (by decide : ∀ z ∈ ([1, 3, 5, 7] : List ℕ), z % 2 = 1) k hk
  intro h0
  have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff (2 * (k / 2))) h0
  rw [Polynomial.coeff_derivative, show 2 * (k / 2) + 1 = k by omega, coeff_polyOfBits] at hc
  simp only [hbit, ↓reduceIte, Polynomial.coeff_zero, one_mul] at hc
  rw [show ((2 * (k / 2) : ℕ) : ZMod 2) + 1 = 1 by
    rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add]] at hc
  exact one_ne_zero hc

private lemma polyOfBits_237 :
    polyOfBits 2 = Polynomial.X ∧ polyOfBits 3 = Polynomial.X + 1 ∧
      polyOfBits 7 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polyOfBits_step 2, polyOfBits_step 1, show (1 : ℕ) / 2 = 0 by decide, polyOfBits_zero]
    norm_num
  · rw [polyOfBits_step 3, polyOfBits_step 1, show (1 : ℕ) / 2 = 0 by decide, polyOfBits_zero]
    norm_num; ring
  · rw [polyOfBits_step 7, polyOfBits_step 3, polyOfBits_step 1, show (1 : ℕ) / 2 = 0 by decide,
      polyOfBits_zero]
    norm_num; ring

/-- The three irreducibles `X`, `X + 1`, `X^2 + X + 1` in `(ZMod 2)[X]` with nonvanishing
derivatives. -/
theorem zmod2_low_irreds :
    Irreducible (Polynomial.X : (ZMod 2)[X]) ∧
      Irreducible (Polynomial.X + 1 : (ZMod 2)[X]) ∧
      Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) ∧
      Polynomial.derivative (Polynomial.X : (ZMod 2)[X]) ≠ 0 ∧
      Polynomial.derivative (Polynomial.X + 1 : (ZMod 2)[X]) ≠ 0 ∧
      Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) ≠ 0 := by
  have h2 := polyOfBits_237.1; have h3 := polyOfBits_237.2.1; have h7 := polyOfBits_237.2.2
  exact ⟨h2 ▸ masks25_irred 0, h3 ▸ masks25_irred 1, h7 ▸ masks25_irred 2,
    h2 ▸ masks25_deriv_ne_zero 0, h3 ▸ masks25_deriv_ne_zero 1, h7 ▸ masks25_deriv_ne_zero 2⟩

/-- Six distinct irreducible polynomials over `ZMod 2` with nonvanishing derivatives whose product
equals `X ^ 16 + X`. -/
theorem exists_six_irred_dvd_X16_add_X_zmod2 :
    ∃ P : Fin 6 → (ZMod 2)[X],
      Function.Injective P ∧ (∀ i, Irreducible (P i)) ∧
        (∀ i, Polynomial.derivative (P i) ≠ 0) ∧
        (∏ i : Fin 6, P i) = Polynomial.X ^ 16 + Polynomial.X := by
  let idx6 : Fin 6 → Fin 25 := ![0, 1, 2, 5, 6, 7]
  let P : Fin 6 → (ZMod 2)[X] := fun i ↦ polyOfBits (masks25 (idx6 i))
  have hinj_idx : Function.Injective idx6 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [idx6] at hab ⊢
  have hinj : Function.Injective P := fun a b hab ↦
    hinj_idx (masks25_strictMono.injective (polyOfBits_injective hab))
  have h65538 : polyOfBits 65538 = Polynomial.X ^ 16 + Polynomial.X := by
    ext k; rw [coeff_polyOfBits, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    by_cases hk : k < 17
    · revert k; decide
    · have hlt : 65538 < 2 ^ k := lt_of_lt_of_le (by decide : 65538 < 2 ^ 17)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hlt, show k ≠ 16 by omega, show (1 : ℕ) ≠ k by omega]
  have hp6 : (∏ i : Fin 6, P i) = Polynomial.X ^ 16 + (Polynomial.X : (ZMod 2)[X]) := by
    rw [Fin.prod_univ_six]; dsimp [P, idx6, masks25]
    rw [← polyOfBits_clMulAux 4 2 3 (by decide), ← polyOfBits_clMulAux 4 _ 7 (by decide),
      ← polyOfBits_clMulAux 16 _ 19 (by decide), ← polyOfBits_clMulAux 16 _ 25 (by decide),
      ← polyOfBits_clMulAux 16 _ 31 (by decide), ← h65538]
    · exact congrArg polyOfBits (by decide)
  exact ⟨P, hinj, fun i ↦ masks25_irred (idx6 i), fun i ↦ masks25_deriv_ne_zero (idx6 i), hp6⟩

/-- Twenty-five distinct irreducible polynomials over `ZMod 2` with nonvanishing derivatives. -/
theorem exists_twentyfive_irred_zmod2 :
    ∃ P : Fin 25 → (ZMod 2)[X],
      Function.Injective P ∧ (∀ i, Irreducible (P i)) ∧
        (∀ i, Polynomial.derivative (P i) ≠ 0) :=
  ⟨fun i ↦ polyOfBits (masks25 i),
    fun _ _ h ↦ masks25_strictMono.injective (polyOfBits_injective h),
    masks25_irred, masks25_deriv_ne_zero⟩

end BitmaskIrreducibles

end Papers.arxiv_2102_00520
