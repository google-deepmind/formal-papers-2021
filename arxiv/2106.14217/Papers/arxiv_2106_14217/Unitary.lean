module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.GroupTheory.SpecificGroups.CFSG.SpecialUnitaryFrobenius

import Papers.arxiv_2106_14217.Minimal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Projective Special Unitary Groups (`arXiv:2106.14217` §§5.1–5.3)

This file formalizes the unitary-group non-cograph results from Section 5 of
Cameron–Manna–Mehatari (`arXiv:2106.14217v3`) under standard Lean axioms, using `TauCeti`'s
canonical finite special unitary model `Matrix.specialIsometryGroup` of
`TauCeti.typeAGraphConjugator r` over `GaloisField p (k * 2)` relative to `iterateFrobenius`:

* `thm_5_2` (**Theorem 5.2**): for every odd prime power `q = p ^ k`, `PSU(3, q)` is not a
  power-cograph group (proved uniformly via an embedding of `SL(2, 𝔽_q)` and the 4-6 test).
* `thm_5_3` (**Theorem 5.3**): for every power of `2` with `q = 2 ^ k ≥ 4`, `PSU(3, q)` is not a
  power-cograph group (proved uniformly for all `k ≥ 2`, including `q = 8`, via Theorem 3.1).
* `not_isPCG_psu_of_three_le`, `not_isPCG_psu4`, `not_isPCG_psu5` (**§§5.2, 5.3**): for every
  `r ≥ 3` (in particular `PSU(4, q)` and `PSU(5, q)`) and every prime power `q = p ^ k`,
  `PSU(r + 1, q)` is not a power-cograph group.
-/

public section

open scoped MatrixGroups
open Matrix Subgroup

namespace Papers.arxiv_2106_14217

/-- The finite special unitary group `SU(r + 1, p ^ k)` realized as `TauCeti`'s canonical special
isometry group of `TauCeti.typeAGraphConjugator r` over `GaloisField p (k * 2)` relative to the
involutive Frobenius `x ↦ x ^ (p ^ k)`. -/
noncomputable abbrev SpecialUnitaryGroup (r p k : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (GaloisField p (k * 2))) :=
  (TauCeti.typeAGraphConjugator r (GaloisField p (k * 2)) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) (GaloisField p (k * 2))).specialIsometryGroup
    (iterateFrobenius (GaloisField p (k * 2)) p k)

/-- The projective special unitary group
`PSU(r + 1, p ^ k) = SU(r + 1, p ^ k) ⧸ Z(SU(r + 1, p ^ k))`. -/
noncomputable abbrev ProjectiveSpecialUnitaryGroup (r p k : ℕ) [Fact p.Prime] : Type :=
  SpecialUnitaryGroup r p k ⧸ Subgroup.center (SpecialUnitaryGroup r p k)

section UnitaryHelpers

private lemma iterateFrobenius_galoisField_apply {p k : ℕ} [Fact p.Prime]
    (x : GaloisField p (k * 2)) :
    iterateFrobenius (GaloisField p (k * 2)) p k x = x ^ (p ^ k) := by
  rw [iterateFrobenius_def]

private lemma not_mem_central_of_not_commute {G : Type*} [Group G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) {x y : G} (hxy : x * y ≠ y * x) :
    x ∉ Z := fun hx ↦ hxy ((Subgroup.mem_center_iff.mp (hZ hx) y).symm)

private lemma exists_skew_frobenius_unit {p k : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hk : 0 < k) :
    ∃ μ : (GaloisField p (k * 2))ˣ,
      (μ : GaloisField p (k * 2)) ^ (p ^ k) = -(μ : GaloisField p (k * 2)) := by
  classical
  let F := GaloisField p (k * 2)
  let _ : Fintype F := Fintype.ofFinite F
  have h2k_ne : k * 2 ≠ 0 := by omega
  have hcard : Fintype.card F = p ^ (k * 2) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (k * 2) h2k_ne]
  have hcard_u : Fintype.card Fˣ = p ^ (k * 2) - 1 := by rw [Fintype.card_units, hcard]
  have hodd_p : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp2)
  have ⟨u, hu⟩ := Odd.pow hodd_p (n := k)
  have hq_pos : 0 < p ^ k := pow_pos hp.out.pos k
  have hsq : p ^ (k * 2) - 1 = (p ^ k - 1) * (p ^ k + 1) := by
    rw [pow_mul]
    have h1 : 1 ≤ (p ^ k) ^ 2 := Nat.one_le_pow 2 (p ^ k) hq_pos
    zify [h1, hq_pos]
    ring
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hω_ord : orderOf ω = (p ^ k - 1) * (p ^ k + 1) := by
    rw [← hsq, ← hcard_u, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hω
  let μ : Fˣ := ω ^ (u + 1)
  have hq1 : p ^ k + 1 = 2 * (u + 1) := by omega
  have hpk_gt1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.out.one_lt
  have hhalf_ord : orderOf (ω ^ ((p ^ k - 1) * (u + 1))) = 2 := by
    rw [orderOf_pow, hω_ord, hq1]
    have hrew : (p ^ k - 1) * (2 * (u + 1)) = ((p ^ k - 1) * (u + 1)) * 2 := by ring
    rw [hrew, Nat.gcd_eq_right (dvd_mul_right _ _)]
    exact Nat.mul_div_cancel_left 2 (Nat.mul_pos (by omega) (by omega))
  have hhalf_neg1 : ((ω ^ ((p ^ k - 1) * (u + 1)) : Fˣ) : F) = -1 := by
    have hsq_u : (ω ^ ((p ^ k - 1) * (u + 1))) ^ 2 = 1 :=
      (congrArg ((ω ^ ((p ^ k - 1) * (u + 1))) ^ ·) hhalf_ord.symm).trans (pow_orderOf_eq_one _)
    have hsq1 : ((ω ^ ((p ^ k - 1) * (u + 1)) : Fˣ) : F) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq_u, Units.val_one]
    have hne1 : ((ω ^ ((p ^ k - 1) * (u + 1)) : Fˣ) : F) ≠ 1 := by
      intro h1
      have h1u : ω ^ ((p ^ k - 1) * (u + 1)) = 1 := Units.ext h1
      have := orderOf_eq_one_iff.mpr h1u
      omega
    exact (sq_eq_one_iff.mp hsq1).resolve_left hne1
  refine ⟨μ, ?_⟩
  have hexp : (u + 1) * p ^ k = (p ^ k - 1) * (u + 1) + (u + 1) := by
    zify [hq_pos]; ring
  calc (μ : F) ^ (p ^ k)
      = ((ω ^ ((u + 1) * p ^ k) : Fˣ) : F) := by
          dsimp only [μ]; rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    _ = ((ω ^ ((p ^ k - 1) * (u + 1)) : Fˣ) : F) * (μ : F) := by
          rw [hexp, pow_add, Units.val_mul]
    _ = -(μ : F) := by rw [hhalf_neg1, neg_one_mul]

private lemma exists_trace_one_char_two {k : ℕ} (hk : 0 < k) :
    ∃ b : GaloisField 2 (k * 2), b + b ^ (2 ^ k) = 1 := by
  classical
  let F := GaloisField 2 (k * 2)
  let _ : Fintype F := Fintype.ofFinite F
  have h2k_ne : k * 2 ≠ 0 := by omega
  have hcard : Fintype.card F = 2 ^ (k * 2) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (k * 2) h2k_ne]
  have hex : ∃ c : F, c ^ (2 ^ k) ≠ c := by
    by_contra hall
    push Not at hall
    let P : Polynomial F := Polynomial.X ^ (2 ^ k) - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun f : Polynomial F ↦ f.coeff (2 ^ k)) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, ↓reduceIte] at hcoeff
      have hgt1 : 1 < 2 ^ k := Nat.one_lt_pow hk.ne' (by decide)
      rw [ite_eq_right (by omega)] at hcoeff
      simp at hcoeff
    have hsub : (Finset.univ : Finset F) ⊆ P.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, sub_eq_zero.mpr (hall x)]
    have hle : Fintype.card F ≤ 2 ^ k := by
      calc Fintype.card F = (Finset.univ : Finset F).card := rfl
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 2 ^ k := (Polynomial.natDegree_sub_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le _) (by simpa using Nat.one_le_two_pow))
    rw [hcard] at hle
    have hlt : 2 ^ k < 2 ^ (k * 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨c, hc⟩ := hex
  let t : F := c + c ^ (2 ^ k)
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have ht0 : t ≠ 0 := by
    intro h0
    apply hc
    linear_combination h0 - c * htwo
  have hc_pow2 : (c ^ (2 ^ k)) ^ (2 ^ k) = c := by
    rw [← pow_mul, ← pow_add, show k + k = k * 2 by omega]
    by_cases hc0 : c = 0
    · rw [hc0, zero_pow (pow_ne_zero _ (by decide))]
    · let u : Fˣ := Units.mk0 c hc0
      have hu : u ^ (2 ^ (k * 2) - 1) = 1 := by
        have h1 : u ^ Fintype.card Fˣ = 1 := pow_card_eq_one
        rwa [Fintype.card_units, hcard] at h1
      have hpos : 1 ≤ 2 ^ (k * 2) := Nat.one_le_two_pow
      rw [← Nat.sub_add_cancel hpos, pow_succ, ← Units.val_mk0 hc0, ← Units.val_pow_eq_pow_val,
        hu, Units.val_one, one_mul]
  have ht_fix : t ^ (2 ^ k) = t := by
    dsimp only [t]
    rw [add_pow_char_pow, hc_pow2, add_comm]
  refine ⟨c * t⁻¹, ?_⟩
  rw [mul_pow, inv_pow, ht_fix, ← add_mul, mul_inv_cancel₀ ht0]

private lemma exists_prime_gt_three_or_nine_dvd_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 2 ^ k + 1) ∨ 9 ∣ 2 ^ k + 1 := by
  by_cases h9 : 9 ∣ 2 ^ k + 1
  · exact Or.inr h9
  · left
    by_contra hnone
    push Not at hnone
    have h2k4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    have hodd : ¬ 2 ∣ 2 ^ k + 1 := by
      have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      omega
    have hall3 : ∀ p : ℕ, p.Prime → p ∣ 2 ^ k + 1 → p = 3 := by
      intro p hp hdvd
      by_contra hp3
      have hp2 : p ≠ 2 := fun h ↦ hodd (h ▸ hdvd)
      have := hp.two_le
      exact hnone p hp (by omega) hdvd
    let m := (2 ^ k + 1).factorization 3
    have hpow3 : 2 ^ k + 1 = 3 ^ m := by
      have hfac : (2 ^ k + 1).factorization = (3 ^ m).factorization := by
        ext r
        by_cases hr3 : r = 3
        · subst hr3
          rw [Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same]
        · by_cases hr : r.Prime
          · have hnd : ¬ r ∣ 2 ^ k + 1 := fun h ↦ hr3 (hall3 r hr h)
            rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.factorization_pow,
              Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd
                (fun h ↦ hr3 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)),
              mul_zero]
          · rw [Nat.factorization_eq_zero_of_not_prime _ hr,
              Nat.factorization_eq_zero_of_not_prime _ hr]
      exact Nat.factorization_inj (Nat.succ_ne_zero _) (pow_ne_zero m (by decide)) hfac
    have hm_lt : m < 2 := by
      by_contra hm2
      apply h9
      rw [hpow3]
      exact dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))
    rcases (show m = 0 ∨ m = 1 by omega) with hm0 | hm1
    · rw [hm0] at hpow3; omega
    · rw [hm1] at hpow3; omega

private lemma orderOf_eq_four_of_pow {G : Type*} [Group G] {x : G}
    (hx4 : x ^ 4 = 1) (hx2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
  have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hne2 : orderOf x ≠ 2 := fun h2 ↦ hx2 (by rw [← h2, pow_orderOf_eq_one])
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd hdvd (by decide)
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd hdvd (by decide)
  · rfl

private lemma orderOf_eq_six_of_pow {G : Type*} [Group G] {x : G}
    (hx6 : x ^ 6 = 1) (hx2 : x ^ 2 ≠ 1) (hx3 : x ^ 3 ≠ 1) : orderOf x = 6 := by
  have hdvd : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one hx6
  have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hne2 : orderOf x ≠ 2 := fun h2 ↦ hx2 (by rw [← h2, pow_orderOf_eq_one])
  have hne3 : orderOf x ≠ 3 := fun h3 ↦ hx3 (by rw [← h3, pow_orderOf_eq_one])
  have hle : orderOf x ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd hdvd (by decide)
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd rfl hne3
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · rfl

private lemma orderOf_eq_two_mul_prime {G : Type*} [Group G] {x : G} {m : ℕ}
    (hm : m.Prime) (hx2m : x ^ (2 * m) = 1) (hx2 : x ^ 2 ≠ 1) (hxm : x ^ m ≠ 1) :
    orderOf x = 2 * m := by
  have hdvd : orderOf x ∣ 2 * m := orderOf_dvd_of_pow_eq_one hx2m
  obtain ⟨d₁, d₂, hd₁, hd₂, hd_eq⟩ := Nat.dvd_mul.mp hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with rfl | rfl <;>
    rcases (Nat.dvd_prime hm).mp hd₂ with rfl | rfl
  · simp only [mul_one] at hd_eq
    exact absurd (by rw [orderOf_eq_one_iff.mp hd_eq.symm, one_pow]) hx2
  · simp only [one_mul] at hd_eq
    exact absurd (by rw [hd_eq, pow_orderOf_eq_one]) hxm
  · simp only [mul_one] at hd_eq
    exact absurd (by rw [hd_eq, pow_orderOf_eq_one]) hx2
  · exact hd_eq.symm

end UnitaryHelpers

section PSU3

/-- **Theorem 5.2 (general central quotient)**: for any odd prime power `q = p ^ k` and any central
subgroup `Z ≤ center SU(3, q)`, the quotient `SU(3, q) ⧸ Z` is not a power-cograph group. -/
theorem thm_5_2_quotient {p k : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hk : 0 < k)
    (Z : Subgroup (SpecialUnitaryGroup 2 p k)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (SpecialUnitaryGroup 2 p k)) :
    ¬ IsPCG (SpecialUnitaryGroup 2 p k ⧸ Z) := by
  let F := GaloisField p (k * 2)
  have htwo : (2 : F) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd zero_lt_two hdvd
    have := hp.out.two_le
    omega
  obtain ⟨μ, hμ⟩ := exists_skew_frobenius_unit (p := p) hp2 hk
  have hμi : ((μ : F)⁻¹) ^ (p ^ k) = -((μ : F)⁻¹) := by rw [inv_pow, hμ, inv_neg]
  have hQ2 : (TauCeti.typeAGraphConjugator 2 F : Matrix (Fin 3) (Fin 3) F) =
      !![0, 0, 1; 0, -1, 0; 1, 0, 0] :=
    TauCeti.coe_typeAGraphConjugator_two
  let gSL : SL(3, F) := ⟨!![0, 0, -(μ : F); 0, 1, 0; (μ : F)⁻¹, 0, 0], by
    simp [Matrix.det_fin_three]⟩
  let hSL : SL(3, F) := ⟨!![0, 0, -(μ : F); 0, 1, 0; (μ : F)⁻¹, 0, 1], by
    simp [Matrix.det_fin_three]⟩
  let bSL : SL(3, F) := ⟨!![1, 1, (2 : F)⁻¹; 0, 1, 1; 0, 0, 1], by
    simp [Matrix.det_fin_three]⟩
  have h2i_fix : ((2 : F)⁻¹) ^ (p ^ k) = (2 : F)⁻¹ := by
    rw [inv_pow]
    congr 1
    have h2pow : (2 : F) ^ p = 2 := by
      have : (2 : F) = (1 : F) + 1 := by norm_num
      rw [this, add_pow_char, one_pow]
    have hiter : ∀ n : ℕ, (2 : F) ^ (p ^ n) = 2 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, h2pow]
    exact hiter k
  have hneg_pow : (-1 : F) ^ (p ^ k) = -1 :=
    (Odd.pow (Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp2))).neg_one_pow
  have hzero_pow : (0 : F) ^ (p ^ k) = 0 := zero_pow (pow_ne_zero k hp.out.ne_zero)
  have hneg_μ : (-(μ : F)) ^ (p ^ k) = (μ : F) := by
    rw [neg_eq_neg_one_mul, mul_pow, hneg_pow, hμ]; ring
  have hg_mem : gSL ∈ SpecialUnitaryGroup 2 p k := by
    rw [Matrix.mem_specialIsometryGroup_iff, hQ2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gSL, Matrix.mul_apply, Fin.sum_univ_three, iterateFrobenius_galoisField_apply,
        hzero_pow, hneg_μ, hμi]
  have hh_mem : hSL ∈ SpecialUnitaryGroup 2 p k := by
    rw [Matrix.mem_specialIsometryGroup_iff, hQ2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hSL, Matrix.mul_apply, Fin.sum_univ_three, iterateFrobenius_galoisField_apply,
        hzero_pow, hneg_μ, hμi]
  have hb_mem : bSL ∈ SpecialUnitaryGroup 2 p k := by
    rw [Matrix.mem_specialIsometryGroup_iff, hQ2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bSL, Matrix.mul_apply, Fin.sum_univ_three, iterateFrobenius_galoisField_apply,
        hzero_pow, h2i_fix]
    have hhalf : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
      rw [← two_mul, mul_inv_cancel₀ htwo]
    linear_combination hhalf
  let g : SpecialUnitaryGroup 2 p k := ⟨gSL, hg_mem⟩
  let h : SpecialUnitaryGroup 2 p k := ⟨hSL, hh_mem⟩
  let b : SpecialUnitaryGroup 2 p k := ⟨bSL, hb_mem⟩
  let g2M : Matrix (Fin 3) (Fin 3) F := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  let h2M : Matrix (Fin 3) (Fin 3) F := !![-1, 0, -(μ : F); 0, 1, 0; (μ : F)⁻¹, 0, 0]
  have hg2_val : ((g ^ 2 : SpecialUnitaryGroup 2 p k) : Matrix (Fin 3) (Fin 3) F) = g2M := by
    rw [sq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, gSL, g2M, Matrix.mul_apply, Fin.sum_univ_three]
  have hg4 : g ^ 4 = 1 := by
    have h4 : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4, sq]
    apply Subtype.ext; apply Subtype.ext
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hg2_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g2M, Matrix.mul_apply, Fin.sum_univ_three]
  have hh2_val : ((h ^ 2 : SpecialUnitaryGroup 2 p k) : Matrix (Fin 3) (Fin 3) F) = h2M := by
    rw [sq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h, hSL, h2M, Matrix.mul_apply, Fin.sum_univ_three]
  have hh3 : h ^ 3 = g ^ 2 := by
    have h3 : h ^ 3 = h ^ 2 * h := by rw [← pow_succ]
    rw [h3]
    apply Subtype.ext; apply Subtype.ext
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hh2_val, hg2_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h, hSL, h2M, g2M, Matrix.mul_apply, Fin.sum_univ_three]
  have hh6 : h ^ 6 = 1 := by
    have h6 : h ^ 6 = (h ^ 3) ^ 2 := by rw [← pow_mul]
    have h4 : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h6, hh3, ← h4, hg4]
  let q := QuotientGroup.mk' Z
  have hg2_ne1 : (q g) ^ 2 ≠ 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]
    refine not_mem_central_of_not_commute Z hZ (y := b) fun hcomm ↦ ?_
    have h01 := congrArg (fun x : SpecialUnitaryGroup 2 p k ↦
      ((x : Matrix (Fin 3) (Fin 3) F) 0 1)) hcomm
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hg2_val] at h01
    have h01' : (-1 : F) = 1 := by
      simpa [g2M, b, bSL, Matrix.mul_apply, Fin.sum_univ_three] using h01
    exact htwo (by linear_combination -h01')
  have hh2_ne1 : (q h) ^ 2 ≠ 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]
    refine not_mem_central_of_not_commute Z hZ (y := g) fun hcomm ↦ ?_
    have h02 := congrArg (fun x : SpecialUnitaryGroup 2 p k ↦
      ((x : Matrix (Fin 3) (Fin 3) F) 0 2)) hcomm
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hh2_val] at h02
    simp [h2M, g, gSL, Matrix.mul_apply, Fin.sum_univ_three] at h02
  have hqg4 : orderOf (q g) = 4 :=
    orderOf_eq_four_of_pow (by rw [← map_pow, hg4, map_one]) hg2_ne1
  have hqh6 : orderOf (q h) = 6 :=
    orderOf_eq_six_of_pow (by rw [← map_pow, hh6, map_one]) hh2_ne1
      (by rw [← map_pow, hh3, map_pow]; exact hg2_ne1)
  exact not_isPCG_of_four_six_eq hqg4 hqh6 (by rw [← map_pow, ← map_pow, hh3])

/-- **Theorem 5.2**: for every odd prime power `q = p ^ k`, `PSU(3, q)` is not a power-cograph
group. -/
theorem thm_5_2 {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 0 < k) :
    ¬ IsPCG (ProjectiveSpecialUnitaryGroup 2 p k) :=
  thm_5_2_quotient hp2 hk _ le_rfl

/-- **Theorem 5.3 (general central quotient)**: for every `q = 2 ^ k ≥ 4` (`2 ≤ k`) and any
central subgroup `Z ≤ center SU(3, q)`, the quotient `SU(3, q) ⧸ Z` is not a power-cograph
group. -/
theorem thm_5_3_quotient {k : ℕ} (hk : 2 ≤ k)
    (Z : Subgroup (SpecialUnitaryGroup 2 2 k)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (SpecialUnitaryGroup 2 2 k)) :
    ¬ IsPCG (SpecialUnitaryGroup 2 2 k ⧸ Z) := by
  classical
  let F := GaloisField 2 (k * 2)
  let _ : Fintype F := Fintype.ofFinite F
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hneg1 : (-1 : F) = 1 := by linear_combination -htwo
  have hQ2 : (TauCeti.typeAGraphConjugator 2 F : Matrix (Fin 3) (Fin 3) F) =
      !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
    rw [TauCeti.coe_typeAGraphConjugator_two, hneg1]
  have h2k_ne : k * 2 ≠ 0 := by omega
  have hcard : Fintype.card F = 2 ^ (k * 2) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (k * 2) h2k_ne]
  have hcard_u : Fintype.card Fˣ = (2 ^ k - 1) * (2 ^ k + 1) := by
    rw [Fintype.card_units, hcard, pow_mul]
    have h1 : 1 ≤ (2 ^ k) ^ 2 := Nat.one_le_pow 2 (2 ^ k) (by positivity)
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    zify [h1, h2]
    ring
  obtain ⟨b, hb⟩ := exists_trace_one_char_two (k := k) (by omega)
  let uSL : SL(3, F) := ⟨!![1, 1, b; 0, 1, 1; 0, 0, 1], by simp [Matrix.det_fin_three]⟩
  let wSL : SL(3, F) := ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], by
    simp [Matrix.det_fin_three, hneg1]⟩
  have hu_mem : uSL ∈ SpecialUnitaryGroup 2 2 k := by
    rw [Matrix.mem_specialIsometryGroup_iff, hQ2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uSL, Matrix.mul_apply, Fin.sum_univ_three, iterateFrobenius_galoisField_apply]
    · linear_combination htwo
    · linear_combination htwo
    · linear_combination hb + htwo
  have hw_mem : wSL ∈ SpecialUnitaryGroup 2 2 k := by
    rw [Matrix.mem_specialIsometryGroup_iff, hQ2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [wSL, Matrix.mul_apply, Fin.sum_univ_three, iterateFrobenius_galoisField_apply]
  let u : SpecialUnitaryGroup 2 2 k := ⟨uSL, hu_mem⟩
  let w : SpecialUnitaryGroup 2 2 k := ⟨wSL, hw_mem⟩
  let u2M : Matrix (Fin 3) (Fin 3) F := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
  have hu2_val : ((u ^ 2 : SpecialUnitaryGroup 2 2 k) : Matrix (Fin 3) (Fin 3) F) = u2M := by
    rw [sq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, uSL, u2M, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination htwo
    · linear_combination b * htwo
    · linear_combination htwo
  have hu4 : u ^ 4 = 1 := by
    have h4 : u ^ 4 = (u ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4, sq]
    apply Subtype.ext; apply Subtype.ext
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hu2_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2M, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination htwo
  obtain ⟨m, hm_prime, hm_odd, α, hα_pow_q, hα_pow_m, hα_pow_m2, hα6_ne1⟩ :
      ∃ m : ℕ, m.Prime ∧ m ≠ 2 ∧ ∃ α : Fˣ,
        (α : F) ^ (2 ^ k) = (α : F)⁻¹ ∧ (α : F) ^ (3 * m) = 1 ∧
        (α : F) ^ (m * m) = 1 ∧ (α : F) ^ 6 ≠ 1 := by
    obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hω_ord : orderOf ω = (2 ^ k - 1) * (2 ^ k + 1) := by
      rw [← hcard_u, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hω
    have h2k_sub_pos : 0 < 2 ^ k - 1 := by
      have : 1 < 2 ^ k := Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2)
      omega
    rcases exists_prime_gt_three_or_nine_dvd_two_pow_add_one hk with
      ⟨r, hr, hr3, hr_dvd⟩ | h9_dvd
    · have ⟨t, ht⟩ := hr_dvd
      let α : Fˣ := ω ^ ((2 ^ k - 1) * t)
      have hα_ord : orderOf α = r := by
        dsimp only [α]
        rw [orderOf_pow, hω_ord, ht]
        have hrew : (2 ^ k - 1) * (r * t) = ((2 ^ k - 1) * t) * r := by ring
        rw [hrew, Nat.gcd_eq_right (dvd_mul_right _ _)]
        have ht_pos : 0 < t := by
          by_contra h0; have : t = 0 := by omega
          rw [this, mul_zero] at ht; omega
        exact Nat.mul_div_cancel_left r (Nat.mul_pos h2k_sub_pos ht_pos)
      have hα_q1 : α ^ (2 ^ k + 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hα_ord ▸ hr_dvd)
      have hα_q : (α : F) ^ (2 ^ k) = (α : F)⁻¹ := by
        apply mul_right_cancel₀ α.ne_zero
        rw [← pow_succ, ← Units.val_pow_eq_pow_val, hα_q1, Units.val_one, inv_mul_cancel₀ α.ne_zero]
      have hα_r : (α : F) ^ r = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← hα_ord, pow_orderOf_eq_one, Units.val_one]
      have hα_3r : (α : F) ^ (3 * r) = 1 := by rw [mul_comm 3 r, pow_mul, hα_r, one_pow]
      have hα_rr : (α : F) ^ (r * r) = 1 := by rw [pow_mul, hα_r, one_pow]
      have hα6 : (α : F) ^ 6 ≠ 1 := by
        intro h6
        have h6u : α ^ 6 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h6)
        have hdvd6 : r ∣ 6 := hα_ord ▸ orderOf_dvd_of_pow_eq_one h6u
        rcases hr.dvd_mul.mp (show r ∣ 2 * 3 from hdvd6) with h2 | h3
        · have := Nat.le_of_dvd (by decide) h2; omega
        · have := Nat.le_of_dvd (by decide) h3; omega
      exact ⟨r, hr, by omega, α, hα_q, hα_3r, hα_rr, hα6⟩
    · have ⟨t, ht⟩ := h9_dvd
      let α : Fˣ := ω ^ ((2 ^ k - 1) * t)
      have hα_ord : orderOf α = 9 := by
        dsimp only [α]
        rw [orderOf_pow, hω_ord, ht]
        have hrew : (2 ^ k - 1) * (9 * t) = ((2 ^ k - 1) * t) * 9 := by ring
        rw [hrew, Nat.gcd_eq_right (dvd_mul_right _ _)]
        have ht_pos : 0 < t := by
          by_contra h0; have : t = 0 := by omega
          rw [this, mul_zero] at ht; omega
        exact Nat.mul_div_cancel_left 9 (Nat.mul_pos h2k_sub_pos ht_pos)
      have hα_q1 : α ^ (2 ^ k + 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hα_ord ▸ h9_dvd)
      have hα_q : (α : F) ^ (2 ^ k) = (α : F)⁻¹ := by
        apply mul_right_cancel₀ α.ne_zero
        rw [← pow_succ, ← Units.val_pow_eq_pow_val, hα_q1, Units.val_one, inv_mul_cancel₀ α.ne_zero]
      have hα_9 : (α : F) ^ (3 * 3) = 1 := by
        rw [show 3 * 3 = 9 from rfl, ← Units.val_pow_eq_pow_val, ← hα_ord, pow_orderOf_eq_one,
          Units.val_one]
      have hα6 : (α : F) ^ 6 ≠ 1 := by
        intro h6
        have h6u : α ^ 6 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h6)
        have hdvd6 : 9 ∣ 6 := hα_ord ▸ orderOf_dvd_of_pow_eq_one h6u
        exact absurd hdvd6 (by decide)
      exact ⟨3, by decide, by decide, α, hα_q, hα_9, hα_9, hα6⟩
  let hSL : SL(3, F) := ⟨Matrix.diagonal ![(α : F), ((α : F)⁻¹) ^ 2, (α : F)], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change (α : F) * ((α : F)⁻¹ ^ 2) * (α : F) = 1
    field_simp [α.ne_zero]⟩
  have hzero_pow : (0 : F) ^ (2 ^ k) = 0 := zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))
  have hh_mem : hSL ∈ SpecialUnitaryGroup 2 2 k := by
    have hα2_q : ((α : F) ^ 2) ^ (2 ^ k) = ((α : F) ^ 2)⁻¹ := by
      rw [← pow_mul, mul_comm 2 (2 ^ k), pow_mul, hα_pow_q, inv_pow]
    rw [Matrix.mem_specialIsometryGroup_iff, hQ2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hSL, Matrix.mul_apply, Fin.sum_univ_three,
        iterateFrobenius_galoisField_apply, hzero_pow, hα_pow_q, hα2_q]
  let h : SpecialUnitaryGroup 2 2 k := ⟨hSL, hh_mem⟩
  have hcomm_u2h : Commute (u ^ 2) h := by
    apply Subtype.ext; apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, hu2_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2M, h, hSL, Matrix.mul_apply, Fin.sum_univ_three]
  have hh_pow : ∀ n : ℕ, ((h ^ n : SpecialUnitaryGroup 2 2 k) : Matrix (Fin 3) (Fin 3) F) =
      Matrix.diagonal ![(α : F) ^ n, ((α : F)⁻¹ ^ 2) ^ n, (α : F) ^ n] := by
    intro n
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [h, hSL, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
  have hh_mm : h ^ (m * m) = 1 := by
    apply Subtype.ext; apply Subtype.ext
    rw [hh_pow (m * m)]
    have hα2_mm : ((α : F) ^ 2) ^ (m * m) = 1 := by
      rw [← pow_mul, mul_comm 2 (m * m), pow_mul, hα_pow_m2, one_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hα_pow_m2, hα2_mm]
  let q := QuotientGroup.mk' Z
  have hu2_ne1 : (q u) ^ 2 ≠ 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]
    refine not_mem_central_of_not_commute Z hZ (y := w) fun hcomm ↦ ?_
    have h00 := congrArg (fun x : SpecialUnitaryGroup 2 2 k ↦
      ((x : Matrix (Fin 3) (Fin 3) F) 0 0)) hcomm
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hu2_val] at h00
    simp [u2M, w, wSL, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hqu4 : orderOf (q u) = 4 :=
    orderOf_eq_four_of_pow (by rw [← map_pow, hu4, map_one]) hu2_ne1
  have hm_mod2 : m % 2 = 1 := (hm_prime.eq_two_or_odd).resolve_left hm_odd
  have hfinish : ∀ h' : SpecialUnitaryGroup 2 2 k, Commute (u ^ 2) h' →
      (q h') ^ m = 1 → (q h') ^ 2 ≠ 1 → ¬ IsPCG (SpecialUnitaryGroup 2 2 k ⧸ Z) := by
    intro h' hcomm hqm hq2
    let v : SpecialUnitaryGroup 2 2 k := u ^ 2 * h'
    have hu2_sq : (u ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 from rfl]
      exact hu4
    have hq_u2_sq : (q (u ^ 2)) ^ 2 = 1 := by
      rw [← map_pow, hu2_sq, map_one]
    have hqu2_m : (q (u ^ 2)) ^ m = (q u) ^ 2 := by
      have hm_eq : 2 * (m / 2) + 1 = m := by omega
      calc (q (u ^ 2)) ^ m
          = (q (u ^ 2)) ^ (2 * (m / 2) + 1) := by rw [hm_eq]
        _ = ((q (u ^ 2)) ^ 2) ^ (m / 2) * q (u ^ 2) := by rw [pow_add, pow_mul, pow_one]
        _ = q (u ^ 2) := by rw [hq_u2_sq, one_pow, one_mul]
        _ = (q u) ^ 2 := map_pow q u 2
    have hv_m : (q v) ^ m = (q u) ^ 2 := by
      dsimp only [v]
      rw [map_mul, (hcomm.map q).mul_pow, hqm, mul_one, hqu2_m]
    have hv_2 : (q v) ^ 2 = (q h') ^ 2 := by
      dsimp only [v]
      rw [map_mul, (hcomm.map q).mul_pow, hq_u2_sq, one_mul]
    have hv_2m : (q v) ^ (2 * m) = 1 := by
      rw [pow_mul, hv_2, ← pow_mul, mul_comm 2 m, pow_mul, hqm, one_pow]
    have hqv_ord : orderOf (q v) = 2 * m :=
      orderOf_eq_two_mul_prime hm_prime hv_2m
        (by rw [hv_2]; exact hq2) (by rw [hv_m]; exact hu2_ne1)
    have hqu4' : orderOf (q u) = 2 * 2 := hqu4
    exact thm_3_1.mpr ⟨q u, q v, 2, m, 2, Nat.prime_two, hm_prime, Nat.prime_two,
      hm_odd.symm, hqu4', hqv_ord, hv_m.symm, fun h ↦ absurd h hm_odd⟩
  by_cases hmem : h ^ m ∈ Z
  · refine hfinish h hcomm_u2h
      (by rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hmem) ?_
    rw [← map_pow, QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]
    refine not_mem_central_of_not_commute Z hZ (y := u) fun hcomm ↦ ?_
    have h01 := congrArg (fun x : SpecialUnitaryGroup 2 2 k ↦
      ((x : Matrix (Fin 3) (Fin 3) F) 0 1)) hcomm
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hh_pow 2] at h01
    have h01' : (α : F) ^ 2 = ((α : F)⁻¹ ^ 2) ^ 2 := by
      simpa [u, uSL, Matrix.mul_apply, Fin.sum_univ_three] using h01
    apply hα6_ne1
    calc (α : F) ^ 6 = (α : F) ^ 2 * ((α : F) ^ 2) ^ 2 := by ring
      _ = ((α : F)⁻¹ ^ 2) ^ 2 * ((α : F) ^ 2) ^ 2 := by rw [h01']
      _ = 1 := by rw [inv_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 α.ne_zero))]
  · refine hfinish (h ^ m) (hcomm_u2h.pow_right m)
      (by rw [← map_pow, ← pow_mul, hh_mm, map_one]) ?_
    intro h2
    have h1 : q (h ^ m) = 1 := by
      have hm_eq : (q (h ^ m)) ^ m = 1 := by rw [← map_pow, ← pow_mul, hh_mm, map_one]
      have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2m ↦
        hm_odd ((Nat.dvd_prime hm_prime).mp h2m |>.resolve_left (by decide)).symm
      have hord : orderOf (q (h ^ m)) = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one h2)
          (orderOf_dvd_of_pow_eq_one hm_eq)
      exact orderOf_eq_one_iff.mp hord
    exact hmem ((QuotientGroup.eq_one_iff _).mp h1)

/-- **Theorem 5.3**: for every power of `2` with `q = 2 ^ k ≥ 4`, `PSU(3, q)` is not a
power-cograph group. -/
theorem thm_5_3 {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsPCG (ProjectiveSpecialUnitaryGroup 2 2 k) :=
  thm_5_3_quotient hk _ le_rfl

end PSU3

section HigherRankUnitary

private lemma matrix_embed_SL2_unitary {r p k : ℕ} [hp : Fact p.Prime] (hr : 3 ≤ r)
    (hp2 : p ≠ 2) (hk : 0 < k)
    (Z : Subgroup (SpecialUnitaryGroup r p k)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (SpecialUnitaryGroup r p k)) :
    ¬ IsPCG (SpecialUnitaryGroup r p k ⧸ Z) := by
  let F := GaloisField p (k * 2)
  have htwo : (2 : F) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd zero_lt_two hdvd
    have := hp.out.two_le
    omega
  obtain ⟨μ0, hμ0⟩ := exists_skew_frobenius_unit (p := p) hp2 hk
  obtain ⟨μ, hμ⟩ : ∃ μ : Fˣ, (μ : F) ^ (p ^ k) = -((-1 : F) ^ r) * (μ : F) := by
    rcases Nat.even_or_odd r with hev | hodd
    · exact ⟨μ0, by rw [hev.neg_one_pow, neg_one_mul, hμ0]⟩
    · exact ⟨1, by rw [hodd.neg_one_pow]; simp⟩
  have hμi : ((μ : F)⁻¹) ^ (p ^ k) = -((-1 : F) ^ r) * ((μ : F)⁻¹) := by
    have hsq : (-((-1 : F) ^ r)) ^ 2 = 1 := by
      rw [neg_sq, ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow]
    rw [inv_pow, hμ, mul_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
  let i0 : Fin (r + 1) := ⟨0, by omega⟩
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  let ir1 : Fin (r + 1) := ⟨r - 1, by omega⟩
  let ir : Fin (r + 1) := ⟨r, by omega⟩
  have h0_ne_r : i0 ≠ ir := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, ir] at this; omega
  have h0_ne_1 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h1_ne_r : i1 ≠ ir := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, ir] at this; omega
  have hr1_ne_r : ir1 ≠ ir := fun h ↦ by have := congrArg Fin.val h; dsimp [ir1, ir] at this; omega
  have h0_ne_r1 : i0 ≠ ir1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, ir1] at this; omega
  have h1_ne_r1 : i1 ≠ ir1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, ir1] at this; omega
  let mkMat (a b c d : F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    Matrix.of fun i j ↦
      if i = i0 ∧ j = i0 then a
      else if i = i0 ∧ j = ir then (μ : F) * b
      else if i = ir ∧ j = i0 then (μ : F)⁻¹ * c
      else if i = ir ∧ j = ir then d
      else if i = j then 1 else 0
  have hmkMat_mul : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : F,
      mkMat a₁ b₁ c₁ d₁ * mkMat a₂ b₂ c₂ d₂ =
        mkMat (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
              (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi0 : i = i0
    · subst hi0
      rw [Finset.sum_eq_add i0 ir h0_ne_r
        (fun l _ ⟨hl0, hlr⟩ ↦ by simp [mkMat, hl0, hlr, Ne.symm hl0])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hj0 : j = i0
      · subst hj0
        simp only [mkMat, Matrix.of_apply, h0_ne_r, h0_ne_r.symm, ↓reduceIte, and_self, and_false,
          false_and]
        have hmi : (μ : F) * (μ : F)⁻¹ = 1 := mul_inv_cancel₀ μ.ne_zero
        linear_combination (b₁ * c₂) * hmi
      · by_cases hjr : j = ir
        · subst hjr
          simp only [mkMat, Matrix.of_apply, h0_ne_r.symm, ↓reduceIte, and_self, and_false,
            false_and]
          ring
        · simp [mkMat, h0_ne_r, h0_ne_r.symm, hj0, hjr, Ne.symm hj0, Ne.symm hjr]
    · by_cases hir : i = ir
      · subst hir
        rw [Finset.sum_eq_add i0 ir h0_ne_r
          (fun l _ ⟨hl0, hlr⟩ ↦ by simp [mkMat, hl0, hlr, Ne.symm hlr, h0_ne_r.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hj0 : j = i0
        · subst hj0
          simp only [mkMat, Matrix.of_apply, h0_ne_r, h0_ne_r.symm, ↓reduceIte, and_self, and_false,
            false_and]
          ring
        · by_cases hjr : j = ir
          · subst hjr
            simp only [mkMat, Matrix.of_apply, h0_ne_r, h0_ne_r.symm, ↓reduceIte, and_self,
              and_false, false_and]
            have hmi : (μ : F)⁻¹ * (μ : F) = 1 := inv_mul_cancel₀ μ.ne_zero
            linear_combination (c₁ * b₂) * hmi
          · simp [mkMat, h0_ne_r, h0_ne_r.symm, hj0, hjr, Ne.symm hj0, Ne.symm hjr]
      · rw [Finset.sum_eq_single i
          (fun l _ hli ↦ by simp [mkMat, hi0, hir, Ne.symm hli])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [mkMat, hi0, hir]
  have hmkMat_one : mkMat 1 0 0 1 = 1 := by
    ext i j
    by_cases hi0 : i = i0
    · subst hi0
      by_cases hj0 : j = i0
      · subst hj0; simp [mkMat]
      · by_cases hjr : j = ir
        · subst hjr; simp [mkMat, h0_ne_r, h0_ne_r.symm]
        · simp [mkMat, Matrix.one_apply, hj0, hjr]
    · by_cases hir : i = ir
      · subst hir
        by_cases hj0 : j = i0
        · subst hj0; simp [mkMat, h0_ne_r, h0_ne_r.symm]
        · by_cases hjr : j = ir
          · subst hjr; simp [mkMat, h0_ne_r.symm]
          · simp [mkMat, Matrix.one_apply, hj0, hjr]
      · simp [mkMat, Matrix.one_apply, hi0, hir]
  have hmkMat_det_tv1 : ∀ x : F,
      mkMat 1 x 0 1 = Matrix.transvection i0 ir ((μ : F) * x) := by
    intro x
    ext i j
    simp only [mkMat, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single]
    by_cases hi0 : i = i0
    · subst hi0
      by_cases hj0 : j = i0
      · subst hj0; simp [h0_ne_r.symm]
      · by_cases hjr : j = ir
        · subst hjr; simp [h0_ne_r, h0_ne_r.symm]
        · simp [h0_ne_r, hj0, hjr, Ne.symm hj0, Ne.symm hjr]
    · by_cases hir : i = ir
      · subst hir
        by_cases hj0 : j = i0
        · subst hj0; simp [h0_ne_r, h0_ne_r.symm]
        · by_cases hjr : j = ir
          · subst hjr; simp [h0_ne_r, h0_ne_r.symm]
          · simp [h0_ne_r.symm, hj0, hjr, Ne.symm hjr]
      · simp [hi0, hir, Ne.symm hi0]
  have hmkMat_det_tv2 : ∀ x : F,
      mkMat 1 0 x 1 = Matrix.transvection ir i0 ((μ : F)⁻¹ * x) := by
    intro x
    ext i j
    simp only [mkMat, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single]
    by_cases hi0 : i = i0
    · subst hi0
      by_cases hj0 : j = i0
      · subst hj0; simp [h0_ne_r.symm]
      · by_cases hjr : j = ir
        · subst hjr; simp [h0_ne_r, h0_ne_r.symm]
        · simp [h0_ne_r, hj0, hjr, Ne.symm hj0]
    · by_cases hir : i = ir
      · subst hir
        by_cases hj0 : j = i0
        · subst hj0; simp [h0_ne_r, h0_ne_r.symm]
        · by_cases hjr : j = ir
          · subst hjr; simp [h0_ne_r, h0_ne_r.symm]
          · simp [h0_ne_r.symm, hj0, hjr, Ne.symm hj0, Ne.symm hjr]
      · simp [hi0, hir, Ne.symm hir]
  have hh_det : (mkMat 0 (-1) 1 1).det = 1 := by
    have hfac : mkMat 0 (-1) 1 1 = mkMat 1 (-1) 0 1 * mkMat 1 0 1 1 := by
      rw [hmkMat_mul]; ring_nf
    rw [hfac, Matrix.det_mul, hmkMat_det_tv1, hmkMat_det_tv2,
      Matrix.det_transvection_of_ne i0 ir h0_ne_r,
      Matrix.det_transvection_of_ne ir i0 h0_ne_r.symm, mul_one]
  have hg_det : (mkMat 0 (-1) 1 0).det = 1 := by
    have hfac : mkMat 0 (-1) 1 0 = mkMat 0 (-1) 1 1 * mkMat 1 (-1) 0 1 := by
      rw [hmkMat_mul]; ring_nf
    rw [hfac, Matrix.det_mul, hh_det, hmkMat_det_tv1,
      Matrix.det_transvection_of_ne i0 ir h0_ne_r, mul_one]
  have hneg_pow : (-1 : F) ^ (p ^ k) = -1 :=
    (Odd.pow (Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp2))).neg_one_pow
  have hmkMat_isom : ∀ a b c d : F,
      a ^ (p ^ k) = a → b ^ (p ^ k) = b → c ^ (p ^ k) = c → d ^ (p ^ k) = d →
      a * d - b * c = 1 →
      ((mkMat a b c d).map (iterateFrobenius F p k))ᵀ *
        (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) *
        mkMat a b c d =
        (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) := by
    intro a b c d ha hb hc hd hdet
    have hQ : ∀ u v : Fin (r + 1),
        (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) u v =
          if v = u.rev then (-1 : F) ^ (u : ℕ) else 0 :=
      TauCeti.typeAGraphConjugator_apply r
    have hi0_rev : i0.rev = ir := Fin.ext (by simp [i0, ir])
    have hir_rev : ir.rev = i0 := Fin.ext (by simp [i0, ir])
    have hrev_ne0 : ∀ l : Fin (r + 1), l ≠ i0 → l ≠ ir → l.rev ≠ i0 ∧ l.rev ≠ ir := by
      intro l hl0 hlr
      refine ⟨fun h ↦ hlr ?_, fun h ↦ hl0 ?_⟩
      · rw [← Fin.rev_rev l, h, hi0_rev]
      · rw [← Fin.rev_rev l, h, hir_rev]
    have hqm : ∀ l j : Fin (r + 1),
        ((TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) *
          mkMat a b c d) l j =
          (-1 : F) ^ (l : ℕ) * mkMat a b c d l.rev j := by
      intro l j
      rw [Matrix.mul_apply, Finset.sum_eq_single l.rev
        (fun t _ ht ↦ by simp only [hQ, ht, ↓reduceIte, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [hQ, ↓reduceIte]
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hterm : ∀ l : Fin (r + 1),
        ((mkMat a b c d).map (iterateFrobenius F p k))ᵀ i l *
          ((TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) *
            mkMat a b c d) l j =
        (mkMat a b c d l i) ^ (p ^ k) * ((-1 : F) ^ (l : ℕ) * mkMat a b c d l.rev j) := fun l ↦ by
      rw [hqm, Matrix.transpose_apply, Matrix.map_apply, iterateFrobenius_galoisField_apply]
    simp_rw [hterm]
    by_cases hi0 : i = i0
    · subst hi0
      rw [Finset.sum_eq_add i0 ir h0_ne_r
        (fun l _ ⟨hl0, hlr⟩ ↦ by
          have h0 : mkMat a b c d l i0 = 0 := by
            simp only [mkMat, Matrix.of_apply, hl0, hlr, false_and, ↓reduceIte]
          rw [h0, zero_pow (pow_ne_zero k hp.out.ne_zero), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hi0v : (i0 : ℕ) = 0 := rfl
      have hirv : (ir : ℕ) = r := rfl
      simp only [mkMat, Matrix.of_apply, hi0_rev, hir_rev, h0_ne_r, h0_ne_r.symm, ↓reduceIte,
        and_self, false_and, mul_pow, ha, hc, hμi, hi0v, hirv, pow_zero, one_mul]
      by_cases hj0 : j = i0
      · subst hj0
        simp only [h0_ne_r, ↓reduceIte, and_self, hQ, hi0_rev]
        have hsq : ((-1 : F) ^ r) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow]
        linear_combination -(a * c * (μ : F)⁻¹) * hsq
      · by_cases hjr : j = ir
        · subst hjr
          simp only [h0_ne_r.symm, ↓reduceIte, and_self, and_false, hQ, hi0_rev]
          have hsq : ((-1 : F) ^ r) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow]
          have hmi : (μ : F)⁻¹ * (μ : F) = 1 := inv_mul_cancel₀ μ.ne_zero
          linear_combination hdet - (b * c * (μ : F)⁻¹ * (μ : F)) * hsq - (b * c) * hmi
        · simp [hj0, hjr, Ne.symm hj0, Ne.symm hjr, hi0_rev]
    · by_cases hir : i = ir
      · subst hir
        rw [Finset.sum_eq_add i0 ir h0_ne_r
          (fun l _ ⟨hl0, hlr⟩ ↦ by
            have h0 : mkMat a b c d l ir = 0 := by
              simp only [mkMat, Matrix.of_apply, hl0, hlr, false_and, ↓reduceIte]
            rw [h0, zero_pow (pow_ne_zero k hp.out.ne_zero), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hi0v : (i0 : ℕ) = 0 := rfl
        have hirv : (ir : ℕ) = r := rfl
        simp only [mkMat, Matrix.of_apply, hi0_rev, hir_rev, h0_ne_r, h0_ne_r.symm, ↓reduceIte,
          and_self, and_false, false_and, mul_pow, hb, hd, hμ, hi0v, hirv, pow_zero, one_mul]
        by_cases hj0 : j = i0
        · subst hj0
          simp only [↓reduceIte, and_self, hQ, hir_rev]
          have hmi : (μ : F) * (μ : F)⁻¹ = 1 := mul_inv_cancel₀ μ.ne_zero
          linear_combination (-1 : F) ^ r * hdet - ((-1 : F) ^ r * b * c) * hmi
        · by_cases hjr : j = ir
          · subst hjr
            simp only [h0_ne_r.symm, ↓reduceIte, and_self, and_false, hQ, hir_rev]
            ring
          · simp [hj0, hjr, Ne.symm hj0, Ne.symm hjr, hir_rev]
      · rw [Finset.sum_eq_single i
          (fun l _ hli ↦ by
            have h0 : mkMat a b c d l i = 0 := by
              simp only [mkMat, Matrix.of_apply, hi0, hir, hli, and_false, ↓reduceIte]
            rw [h0, zero_pow (pow_ne_zero k hp.out.ne_zero), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have ⟨hri0, hrir⟩ := hrev_ne0 i hi0 hir
        simp [mkMat, hi0, hir, hri0, hrir, eq_comm]
  let gSL : SL(r + 1, F) := ⟨mkMat 0 (-1) 1 0, hg_det⟩
  let hSL : SL(r + 1, F) := ⟨mkMat 0 (-1) 1 1, hh_det⟩
  let tMat : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    Matrix.transvection i0 i1 1 * Matrix.transvection ir1 ir 1
  have hsingle_mul_zero : ∀ a b c d : Fin (r + 1), b ≠ c →
      ∀ x y : F, Matrix.single a b x * Matrix.single c d y = 0 := by
    intro a b c d hbc x y
    ext u v
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlb : l = b
    · subst hlb; simp [Matrix.single, Ne.symm hbc]
    · simp [Matrix.single, Ne.symm hlb]
  have htMat_eq : tMat = 1 + Matrix.single i0 i1 (1 : F) + Matrix.single ir1 ir (1 : F) := by
    ext u v
    dsimp only [tMat, Matrix.transvection]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hsingle_mul_zero i0 i1 ir1 ir h1_ne_r1, add_zero]
    simp only [Matrix.add_apply]
    ring
  have htMat_det : tMat.det = 1 := by
    dsimp only [tMat]
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne i0 i1 h0_ne_1,
      Matrix.det_transvection_of_ne ir1 ir hr1_ne_r, mul_one]
  let tSL : SL(r + 1, F) := ⟨tMat, htMat_det⟩
  have hg_mem : gSL ∈ SpecialUnitaryGroup r p k := by
    rw [Matrix.mem_specialIsometryGroup_iff]
    exact hmkMat_isom 0 (-1) 1 0 (zero_pow (pow_ne_zero k hp.out.ne_zero)) hneg_pow (one_pow _)
      (zero_pow (pow_ne_zero k hp.out.ne_zero)) (by ring)
  have hh_mem : hSL ∈ SpecialUnitaryGroup r p k := by
    rw [Matrix.mem_specialIsometryGroup_iff]
    exact hmkMat_isom 0 (-1) 1 1 (zero_pow (pow_ne_zero k hp.out.ne_zero)) hneg_pow (one_pow _)
      (one_pow _) (by ring)
  have ht_mem : tSL ∈ SpecialUnitaryGroup r p k := by
    rw [Matrix.mem_specialIsometryGroup_iff]
    let Q : Matrix (Fin (r + 1)) (Fin (r + 1)) F := TauCeti.typeAGraphConjugator r F
    have hQ : ∀ u v : Fin (r + 1), Q u v = if v = u.rev then (-1 : F) ^ (u : ℕ) else 0 :=
      TauCeti.typeAGraphConjugator_apply r
    have hmap_t : tMat.map (iterateFrobenius F p k) = tMat := by
      rw [htMat_eq]
      ext a b
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single,
        map_add, Matrix.of_apply]
      split_ifs <;> simp
    have hT_eq : tMatᵀ = 1 + Matrix.single i1 i0 (1 : F) + Matrix.single ir ir1 (1 : F) := by
      rw [htMat_eq, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_single, Matrix.transpose_single]
    have hsingle_Q : ∀ a b : Fin (r + 1), Matrix.single a b (1 : F) * Q =
        Matrix.single a b.rev ((-1 : F) ^ (b : ℕ)) := by
      intro a b
      ext u v
      rw [Matrix.mul_apply, Finset.sum_eq_single b
        (fun l _ hlb ↦ by simp [Matrix.single, Ne.symm hlb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Matrix.single, Matrix.of_apply, hQ, mul_ite, mul_zero, ite_mul, zero_mul, one_mul]
      by_cases hua : u = a <;> by_cases hvb : v = b.rev <;> simp [hua, hvb, eq_comm]
    have hQ_single : ∀ a b : Fin (r + 1), Q * Matrix.single a b (1 : F) =
        Matrix.single a.rev b ((-1 : F) ^ (a.rev : ℕ)) := by
      intro a b
      ext u v
      rw [Matrix.mul_apply, Finset.sum_eq_single a
        (fun l _ hla ↦ by simp [Matrix.single, Ne.symm hla])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Matrix.single, Matrix.of_apply, hQ, mul_ite, mul_zero, mul_one]
      have hrev_iff : a = u.rev ↔ u = a.rev := by rw [← Fin.rev_eq_iff, eq_comm]
      by_cases hua : u = a.rev
      · subst hua
        by_cases hvb : v = b
        · subst hvb; simp [Fin.rev_rev]
        · simp [Ne.symm hvb]
      · by_cases hvb : v = b
        · subst hvb; simp [hua, Ne.symm hua, hrev_iff]
        · simp [Ne.symm hvb]
    have hi0_rev : i0.rev = ir := Fin.ext (by simp [i0, ir])
    have hir1_rev : ir1.rev = i1 := Fin.ext (by simp [ir1, i1, Fin.val_rev]; omega)
    have hsign_r1 : (-1 : F) ^ (ir1 : ℕ) = -((-1 : F) ^ r) := by
      change (-1 : F) ^ (r - 1) = -((-1 : F) ^ r)
      have hsplit : (-1 : F) ^ r = (-1 : F) ^ (r - 1) * (-1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linear_combination hsplit
    change (tMat.map (iterateFrobenius F p k))ᵀ * Q * tMat = Q
    rw [hmap_t, hT_eq, htMat_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsingle_Q, hQ_single,
      hi0_rev, hir1_rev, hsingle_mul_zero _ _ _ _ h0_ne_r.symm,
      hsingle_mul_zero _ _ _ _ hr1_ne_r.symm, hsingle_mul_zero _ _ _ _ h0_ne_1.symm,
      hsingle_mul_zero _ _ _ _ h1_ne_r1, add_zero]
    have h0v : (i0 : ℕ) = 0 := rfl
    have h1v : (i1 : ℕ) = 1 := rfl
    have hrv : (ir : ℕ) = r := rfl
    rw [h0v, h1v, hrv, hsign_r1, pow_zero, pow_one]
    ext a b
    simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply]
    split_ifs <;> ring
  let g : SpecialUnitaryGroup r p k := ⟨gSL, hg_mem⟩
  let h : SpecialUnitaryGroup r p k := ⟨hSL, hh_mem⟩
  let t : SpecialUnitaryGroup r p k := ⟨tSL, ht_mem⟩
  have hg2_val : ((g ^ 2 : SpecialUnitaryGroup r p k) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      mkMat (-1) 0 0 (-1) := by
    rw [sq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    change mkMat 0 (-1) 1 0 * mkMat 0 (-1) 1 0 = mkMat (-1) 0 0 (-1)
    rw [hmkMat_mul]; ring_nf
  have hg4 : g ^ 4 = 1 := by
    have h4 : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4, sq]
    apply Subtype.ext; apply Subtype.ext
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hg2_val, hmkMat_mul]
    change mkMat _ _ _ _ = 1
    simpa using hmkMat_one
  have hh2_val : ((h ^ 2 : SpecialUnitaryGroup r p k) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      mkMat (-1) (-1) 1 0 := by
    rw [sq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    change mkMat 0 (-1) 1 1 * mkMat 0 (-1) 1 1 = mkMat (-1) (-1) 1 0
    rw [hmkMat_mul]; ring_nf
  have hh3 : h ^ 3 = g ^ 2 := by
    have h3 : h ^ 3 = h ^ 2 * h := by rw [← pow_succ]
    rw [h3]
    apply Subtype.ext; apply Subtype.ext
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hh2_val, hg2_val]
    change mkMat (-1) (-1) 1 0 * mkMat 0 (-1) 1 1 = mkMat (-1) 0 0 (-1)
    rw [hmkMat_mul]; ring_nf
  have hh6 : h ^ 6 = 1 := by
    have h6 : h ^ 6 = (h ^ 3) ^ 2 := by rw [← pow_mul]
    have h4 : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h6, hh3, ← h4, hg4]
  let q := QuotientGroup.mk' Z
  have hg2_ne1 : (q g) ^ 2 ≠ 1 := by
    rw [ne_eq, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine not_mem_central_of_not_commute Z hZ (y := t) fun hcomm ↦ ?_
    have h01 := congrArg (fun x : SpecialUnitaryGroup r p k ↦
      ((x : Matrix (Fin (r + 1)) (Fin (r + 1)) F) i0 i1)) hcomm
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hg2_val] at h01
    change (mkMat (-1) 0 0 (-1) * tMat) i0 i1 = (tMat * mkMat (-1) 0 0 (-1)) i0 i1 at h01
    rw [htMat_eq, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul] at h01
    have hlhs : ((mkMat (-1) 0 0 (-1) + mkMat (-1) 0 0 (-1) * Matrix.single i0 i1 (1 : F) +
        mkMat (-1) 0 0 (-1) * Matrix.single ir1 ir (1 : F)) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) F) i0 i1 = -1 := by
      simp [Matrix.add_apply, Matrix.mul_apply, Matrix.single,
        h0_ne_1, h0_ne_1.symm, h0_ne_r, h1_ne_r, h1_ne_r.symm, mkMat]
    have hrhs : ((mkMat (-1) 0 0 (-1) + Matrix.single i0 i1 (1 : F) * mkMat (-1) 0 0 (-1) +
        Matrix.single ir1 ir (1 : F) * mkMat (-1) 0 0 (-1)) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) F) i0 i1 = 1 := by
      simp [Matrix.add_apply, Matrix.mul_apply, Matrix.single,
        h0_ne_1, h0_ne_1.symm, h0_ne_r, h1_ne_r, h0_ne_r1.symm, mkMat]
    rw [hlhs, hrhs] at h01
    exact htwo (by linear_combination -h01)
  have hh2_ne1 : (q h) ^ 2 ≠ 1 := by
    rw [ne_eq, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine not_mem_central_of_not_commute Z hZ (y := g) fun hcomm ↦ ?_
    have h0r := congrArg (fun x : SpecialUnitaryGroup r p k ↦
      ((x : Matrix (Fin (r + 1)) (Fin (r + 1)) F) i0 ir)) hcomm
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hh2_val] at h0r
    change (mkMat (-1) (-1) 1 0 * mkMat 0 (-1) 1 0) i0 ir =
      (mkMat 0 (-1) 1 0 * mkMat (-1) (-1) 1 0) i0 ir at h0r
    rw [hmkMat_mul, hmkMat_mul] at h0r
    simp [mkMat, h0_ne_r.symm] at h0r
  have hqg4 : orderOf (q g) = 4 :=
    orderOf_eq_four_of_pow (by rw [← map_pow, hg4, map_one]) hg2_ne1
  have hqh6 : orderOf (q h) = 6 :=
    orderOf_eq_six_of_pow (by rw [← map_pow, hh6, map_one]) hh2_ne1
      (by rw [← map_pow, hh3, map_pow]; exact hg2_ne1)
  exact not_isPCG_of_four_six_eq hqg4 hqh6 (by rw [← map_pow, ← map_pow, hh3])

private lemma matrix_embed_char2_unitary {r k : ℕ} (hr : 3 ≤ r)
    (Z : Subgroup (SpecialUnitaryGroup r 2 k)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (SpecialUnitaryGroup r 2 k)) :
    ¬ IsPCG (SpecialUnitaryGroup r 2 k ⧸ Z) := by
  let F := GaloisField 2 (k * 2)
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hneg1 : (-1 : F) = 1 := by linear_combination -htwo
  let i0 : Fin (r + 1) := ⟨0, by omega⟩
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  let ir1 : Fin (r + 1) := ⟨r - 1, by omega⟩
  let ir : Fin (r + 1) := ⟨r, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ ir1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, ir1] at this; omega
  have h03 : i0 ≠ ir := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, ir] at this; omega
  have h12 : i1 ≠ ir1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, ir1] at this; omega
  have h13 : i1 ≠ ir := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, ir] at this; omega
  have h23 : ir1 ≠ ir := fun h ↦ by have := congrArg Fin.val h; dsimp [ir1, ir] at this; omega
  let idx : Fin 4 → Fin (r + 1) := ![i0, i1, ir1, ir]
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [idx, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm] at hab ⊢
  let z2 : ZMod 2 →+* F := ZMod.castHom (by decide : 2 ∣ 2) F
  let embed (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    fun u v ↦
      if hu : ∃ a : Fin 4, idx a = u then
        if hv : ∃ b : Fin 4, idx b = v then z2 (A hu.choose hv.choose) else 0
      else if u = v then 1 else 0
  have hembed_idx : ∀ (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b : Fin 4),
      embed A (idx a) (idx b) = z2 (A a b) := by
    intro A a b
    have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
    have hb : ∃ y : Fin 4, idx y = idx b := ⟨b, rfl⟩
    dsimp only [embed]
    simp only [ha, hb, ↓reduceDIte, hidx_inj ha.choose_spec, hidx_inj hb.choose_spec]
  have hembed_mul : ∀ A B : Matrix (Fin 4) (Fin 4) (ZMod 2),
      embed (A * B) = embed A * embed B := by
    intro A B
    ext u v
    rw [Matrix.mul_apply]
    by_cases hu : ∃ a : Fin 4, idx a = u
    · obtain ⟨a, rfl⟩ := hu
      have hsum : ∑ l : Fin (r + 1), embed A (idx a) l * embed B l v =
          ∑ c : Fin 4, embed A (idx a) (idx c) * embed B (idx c) v := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
        · exact Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)
        · intro l _ hl
          have hnone : ¬ ∃ c : Fin 4, idx c = l := fun ⟨c, hc⟩ ↦
            hl (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
          have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
          dsimp only [embed]
          simp only [ha, hnone, ↓reduceDIte, zero_mul]
      rw [hsum]
      by_cases hv : ∃ b : Fin 4, idx b = v
      · obtain ⟨b, rfl⟩ := hv
        rw [hembed_idx]
        simp_rw [hembed_idx, Matrix.mul_apply, map_sum, map_mul]
      · dsimp only [embed]
        have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
        simp only [ha, hv, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hc : ∃ x : Fin 4, idx x = idx c := ⟨c, rfl⟩
        simp only [hc, ↓reduceDIte, mul_zero]
    · rw [Finset.sum_eq_single u (fun l _ hlu ↦ by
        dsimp only [embed]; simp only [hu, hlu.symm, ↓reduceDIte, ↓reduceIte, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      dsimp only [embed]
      simp only [hu, ↓reduceDIte, ↓reduceIte, one_mul]
  have hembed_one : embed 1 = 1 := by
    ext u v
    by_cases hu : ∃ a : Fin 4, idx a = u
    · obtain ⟨a, rfl⟩ := hu
      by_cases hv : ∃ b : Fin 4, idx b = v
      · obtain ⟨b, rfl⟩ := hv
        rw [hembed_idx, Matrix.one_apply, Matrix.one_apply]
        by_cases hab : a = b <;> simp [hab, hidx_inj.eq_iff]
      · dsimp only [embed]
        have ha : ∃ x : Fin 4, idx x = idx a := ⟨a, rfl⟩
        have hne : idx a ≠ v := fun h ↦ hv ⟨a, h⟩
        simp only [ha, hv, Matrix.one_apply, hne, ↓reduceDIte, ↓reduceIte]
    · dsimp only [embed]
      simp only [hu, Matrix.one_apply, ↓reduceDIte]
  have hembed_tv : ∀ a b : Fin 4, a ≠ b →
      embed (Matrix.transvection a b (1 : ZMod 2)) =
        Matrix.transvection (idx a) (idx b) (1 : F) := by
    intro a b hab
    ext u v
    by_cases hu : ∃ x : Fin 4, idx x = u
    · obtain ⟨x, rfl⟩ := hu
      by_cases hv : ∃ y : Fin 4, idx y = v
      · obtain ⟨y, rfl⟩ := hv
        rw [hembed_idx]
        unfold Matrix.transvection
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply, map_add,
          hidx_inj.eq_iff]
        split_ifs <;> simp
      · unfold Matrix.transvection
        dsimp only [embed]
        have hx : ∃ t : Fin 4, idx t = idx x := ⟨x, rfl⟩
        have hne1 : idx x ≠ v := fun h ↦ hv ⟨x, h⟩
        have hne2 : ¬ (idx a = idx x ∧ idx b = v) := fun ⟨_, h⟩ ↦ hv ⟨b, h⟩
        simp only [hx, hv, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
          hne1, hne2, ↓reduceDIte, ↓reduceIte, add_zero]
    · unfold Matrix.transvection
      dsimp only [embed]
      have hne : ¬ (idx a = u ∧ idx b = v) := fun ⟨h, _⟩ ↦ hu ⟨a, h⟩
      simp only [hu, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply, hne,
        ↓reduceDIte, ↓reduceIte, add_zero]
  let Q4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  let Qmat : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    Matrix.of fun u v ↦ if v = u.rev then 1 else 0
  have hQ_eq :
      (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = Qmat := by
    ext u v
    rw [TauCeti.typeAGraphConjugator_apply, hneg1, one_pow]
    rfl
  have hidx_rev : ∀ a : Fin 4, (idx a).rev = idx a.rev := by
    intro a
    fin_cases a <;> ext <;> simp [idx, i0, i1, ir1, ir, Fin.val_rev]
    omega
  have hembed_isom : ∀ A : Matrix (Fin 4) (Fin 4) (ZMod 2), Aᵀ * Q4 * A = Q4 →
      ((embed A).map (iterateFrobenius F 2 k))ᵀ *
        (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) *
        embed A =
        (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) := by
    intro A hA
    have hmapA : (embed A).map (iterateFrobenius F 2 k) = embed A := by
      ext u v
      rw [Matrix.map_apply, iterateFrobenius_galoisField_apply]
      dsimp only [embed]
      split_ifs
      · generalize A _ _ = z
        fin_cases z
        · change (z2 0) ^ (2 ^ k) = z2 0
          rw [map_zero, zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]
        · change (z2 1) ^ (2 ^ k) = z2 1
          rw [map_one, one_pow]
      · exact zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))
      · exact one_pow _
      · exact zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))
    rw [hmapA, hQ_eq]
    have hmulQ : ∀ l v : Fin (r + 1), (Qmat * embed A) l v = embed A l.rev v := by
      intro l v
      rw [Matrix.mul_apply, Finset.sum_eq_single l.rev
        (fun t _ ht ↦ by simp only [Qmat, Matrix.of_apply, ht, ↓reduceIte, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Qmat, Matrix.of_apply, ↓reduceIte, one_mul]
    ext u v
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hmulQ, Matrix.transpose_apply]
    by_cases hu : ∃ a : Fin 4, idx a = u
    · obtain ⟨a, rfl⟩ := hu
      have hsum : ∑ l : Fin (r + 1), embed A l (idx a) * embed A l.rev v =
          ∑ c : Fin 4, embed A (idx c) (idx a) * embed A (idx c.rev) v := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)]
          refine Finset.sum_congr rfl fun c _ ↦ by rw [hidx_rev]
        · intro l _ hl
          have hnone : ¬ ∃ c : Fin 4, idx c = l := fun ⟨c, hc⟩ ↦
            hl (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
          have hne : l ≠ idx a := fun h ↦ hnone ⟨a, h.symm⟩
          dsimp only [embed]
          simp only [hnone, hne, ↓reduceDIte, ↓reduceIte, zero_mul]
      rw [hsum]
      by_cases hv : ∃ b : Fin 4, idx b = v
      · obtain ⟨b, rfl⟩ := hv
        have hAb := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) ↦ z2 (M a b)) hA
        have hQ4_ab : z2 (Q4 a b) = Qmat (idx a) (idx b) := by
          dsimp only [Qmat]
          simp only [Matrix.of_apply, hidx_rev, hidx_inj.eq_iff]
          fin_cases a <;> fin_cases b <;> simp [Q4]
        rw [hQ4_ab] at hAb
        rw [← hAb]
        have hmulQ4 : ∀ c : Fin 4, (Q4 * A) c b = A c.rev b := by
          intro c
          fin_cases c <;> simp [Q4, Matrix.mul_apply, Fin.sum_univ_four]
        rw [Matrix.mul_assoc, Matrix.mul_apply, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_mul, Matrix.transpose_apply, hmulQ4, hembed_idx, hembed_idx]
      · have hne : v ≠ (idx a).rev := fun h ↦ hv ⟨a.rev, (hidx_rev a).symm.trans h.symm⟩
        simp only [Qmat, Matrix.of_apply, hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        dsimp only [embed]
        have hc : ∃ t : Fin 4, idx t = idx c.rev := ⟨c.rev, rfl⟩
        simp only [hc, hv, ↓reduceDIte, mul_zero]
    · rw [Finset.sum_eq_single u (fun l _ hlu ↦ by
        by_cases hl : ∃ c : Fin 4, idx c = l
        · dsimp only [embed]; simp only [hl, hu, ↓reduceDIte, zero_mul]
        · dsimp only [embed]; simp only [hl, hlu, ↓reduceDIte, ↓reduceIte, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hu_rev : ¬ ∃ c : Fin 4, idx c = u.rev := fun ⟨c, hc⟩ ↦
        hu ⟨c.rev, by rw [← hidx_rev, hc, Fin.rev_rev]⟩
      dsimp only [embed, Qmat]
      by_cases hv : ∃ b : Fin 4, idx b = v
      · have hne : v ≠ u.rev := fun h ↦ hu_rev (h ▸ hv)
        simp only [hu, hu_rev, Matrix.of_apply, ↓reduceDIte, ↓reduceIte, one_mul, hne, hne.symm]
      · simp only [hu, hu_rev, Matrix.of_apply, ↓reduceDIte, ↓reduceIte, one_mul]
        by_cases h : v = u.rev <;> simp [h, eq_comm]
  let g4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 1, 0; 0, 0, 1, 0; 1, 0, 0, 0]
  let h4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 1, 1; 1, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0]
  have hg4_fac : g4 = Matrix.transvection (3 : Fin 4) 0 1 *
      Matrix.transvection (0 : Fin 4) 3 1 * Matrix.transvection (1 : Fin 4) 2 1 := by decide
  have hh4_fac : h4 = Matrix.transvection (0 : Fin 4) 2 1 *
      Matrix.transvection (1 : Fin 4) 3 1 * Matrix.transvection (3 : Fin 4) 0 1 *
      Matrix.transvection (0 : Fin 4) 3 1 := by decide
  have hg_det : (embed g4).det = 1 := by
    rw [hg4_fac, hembed_mul, hembed_mul, Matrix.det_mul, Matrix.det_mul,
      hembed_tv _ _ (by decide), hembed_tv _ _ (by decide), hembed_tv _ _ (by decide),
      Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
      Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
      Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)), mul_one, mul_one]
  have hh_det : (embed h4).det = 1 := by
    rw [hh4_fac, hembed_mul, hembed_mul, hembed_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_mul, hembed_tv _ _ (by decide), hembed_tv _ _ (by decide),
      hembed_tv _ _ (by decide), hembed_tv _ _ (by decide),
      Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
      Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
      Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
      Matrix.det_transvection_of_ne _ _ (hidx_inj.ne (by decide)),
      mul_one, mul_one, mul_one]
  let gSL : SL(r + 1, F) := ⟨embed g4, hg_det⟩
  let hSL : SL(r + 1, F) := ⟨embed h4, hh_det⟩
  have hg_mem : gSL ∈ SpecialUnitaryGroup r 2 k := by
    rw [Matrix.mem_specialIsometryGroup_iff]
    exact hembed_isom g4 (by decide)
  have hh_mem : hSL ∈ SpecialUnitaryGroup r 2 k := by
    rw [Matrix.mem_specialIsometryGroup_iff]
    exact hembed_isom h4 (by decide)
  have hQmat_sq : Qmat * Qmat = 1 := by
    ext u v
    rw [Matrix.mul_apply, Finset.sum_eq_single u.rev
      (fun l _ hl ↦ by simp only [Qmat, Matrix.of_apply, hl, ↓reduceIte, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Qmat, Matrix.of_apply, Matrix.one_apply, Fin.rev_rev, ↓reduceIte, one_mul, eq_comm]
  have hQ_det :
      (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F).det = 1 := by
    rw [hQ_eq]
    have hsq : Qmat.det * Qmat.det = 1 := by
      rw [← Matrix.det_mul, hQmat_sq, Matrix.det_one]
    have hsub : (Qmat.det - 1) ^ 2 = 0 := by
      linear_combination hsq + (1 - Qmat.det) * htwo
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  let qSL : SL(r + 1, F) := ⟨TauCeti.typeAGraphConjugator r F, hQ_det⟩
  have hq_mem : qSL ∈ SpecialUnitaryGroup r 2 k := by
    rw [Matrix.mem_specialIsometryGroup_iff]
    have hmapQ : (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F).map
        (iterateFrobenius F 2 k) = TauCeti.typeAGraphConjugator r F := by
      rw [hQ_eq]
      ext u v
      rw [Matrix.map_apply, iterateFrobenius_galoisField_apply]
      dsimp only [Qmat]; rw [Matrix.of_apply]
      split_ifs
      · exact one_pow _
      · exact zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))
    have hQT : (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F)ᵀ =
        TauCeti.typeAGraphConjugator r F := by
      rw [TauCeti.transpose_typeAGraphConjugator, hneg1, one_pow, one_smul]
    have hQ2 : (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) *
        (TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = 1 := by
      rw [hQ_eq]; exact hQmat_sq
    change ((TauCeti.typeAGraphConjugator r F : Matrix (Fin (r + 1)) (Fin (r + 1)) F).map _)ᵀ *
      _ * _ = _
    rw [hmapQ, hQT, hQ2, Matrix.one_mul]
  let g : SpecialUnitaryGroup r 2 k := ⟨gSL, hg_mem⟩
  let h : SpecialUnitaryGroup r 2 k := ⟨hSL, hh_mem⟩
  let qM : SpecialUnitaryGroup r 2 k := ⟨qSL, hq_mem⟩
  have hpow_embed : ∀ (x : SpecialUnitaryGroup r 2 k) (A : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      ((x : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = embed A) →
      ∀ n : ℕ, ((x ^ n : SpecialUnitaryGroup r 2 k) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
        embed (A ^ n) := by
    intro x A hx n
    induction n with
    | zero => simpa using hembed_one.symm
    | succ n ih =>
      rw [pow_succ, pow_succ, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ih, hx,
        hembed_mul]
  have hg6 : g ^ 6 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    rw [hpow_embed g g4 rfl 6, show g4 ^ 6 = 1 from by decide, hembed_one]
    rfl
  have hh6 : h ^ 6 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    rw [hpow_embed h h4 rfl 6, show h4 ^ 6 = 1 from by decide, hembed_one]
    rfl
  have hg3_eq_h3 : g ^ 3 = h ^ 3 := by
    apply Subtype.ext; apply Subtype.ext
    rw [hpow_embed g g4 rfl 3, hpow_embed h h4 rfl 3, show g4 ^ 3 = h4 ^ 3 from by decide]
  let π := QuotientGroup.mk' Z
  have hz2_dich : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hnot_cent_of_embed_Q : ∀ (x : SpecialUnitaryGroup r 2 k)
      (A : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      ((x : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = embed A) →
      (∃ a b : Fin 4, A a b.rev ≠ A a.rev b) → π x ≠ 1 := by
    intro x A hx ⟨a, b, hab⟩ h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    refine not_mem_central_of_not_commute Z hZ (y := qM) ?_ h1
    intro hcomm
    have hij := congrArg (fun u : SpecialUnitaryGroup r 2 k ↦
      ((u : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (idx a) (idx b))) hcomm
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hx] at hij
    change (embed A * (TauCeti.typeAGraphConjugator r F :
        Matrix (Fin (r + 1)) (Fin (r + 1)) F)) (idx a) (idx b) =
      ((TauCeti.typeAGraphConjugator r F :
        Matrix (Fin (r + 1)) (Fin (r + 1)) F) * embed A) (idx a) (idx b) at hij
    rw [hQ_eq, Matrix.mul_apply, Matrix.mul_apply] at hij
    rw [Finset.sum_eq_single (idx b).rev
      (fun l _ hl ↦ by
        have hne : idx b ≠ l.rev := fun h ↦ hl (by rw [h, Fin.rev_rev])
        simp only [Qmat, Matrix.of_apply, hne, ↓reduceIte, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (idx a).rev
      (fun l _ hl ↦ by simp only [Qmat, Matrix.of_apply, hl, ↓reduceIte, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hij
    simp only [Qmat, Matrix.of_apply, Fin.rev_rev, ↓reduceIte, mul_one, one_mul, hidx_rev,
      hembed_idx] at hij
    apply hab
    rcases hz2_dich (A a b.rev) with h1' | h1' <;> rcases hz2_dich (A a.rev b) with h2' | h2'
    · rw [h1', h2']
    · rw [h1', h2', map_zero, map_one] at hij; exact absurd hij zero_ne_one
    · rw [h1', h2', map_one, map_zero] at hij; exact absurd hij one_ne_zero
    · rw [h1', h2']
  have hnot_cent_of_embed_mul : ∀ (x y : SpecialUnitaryGroup r 2 k)
      (A B : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      ((x : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = embed A) →
      ((y : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = embed B) →
      (∃ a b : Fin 4, (A * B) a b ≠ (B * A) a b) → π x ≠ 1 := by
    intro x y A B hx hy ⟨a, b, hab⟩ h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    refine not_mem_central_of_not_commute Z hZ (y := y) ?_ h1
    intro hcomm
    have hij := congrArg (fun u : SpecialUnitaryGroup r 2 k ↦
      ((u : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (idx a) (idx b))) hcomm
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hx, hy, ← hembed_mul,
      hembed_idx] at hij
    apply hab
    rcases hz2_dich ((A * B) a b) with h1' | h1' <;> rcases hz2_dich ((B * A) a b) with h2' | h2'
    · rw [h1', h2']
    · rw [h1', h2', map_zero, map_one] at hij; exact absurd hij zero_ne_one
    · rw [h1', h2', map_one, map_zero] at hij; exact absurd hij one_ne_zero
    · rw [h1', h2']
  have hg3_ne1 : (π g) ^ 3 ≠ 1 := by
    rw [← map_pow]
    exact hnot_cent_of_embed_Q (g ^ 3) (g4 ^ 3) (hpow_embed g g4 rfl 3) ⟨1, 1, by decide⟩
  have hg2_ne1 : (π g) ^ 2 ≠ 1 := by
    rw [← map_pow]
    exact hnot_cent_of_embed_mul (g ^ 2) h (g4 ^ 2) h4 (hpow_embed g g4 rfl 2) rfl
      ⟨0, 2, by decide⟩
  have hh2_ne1 : (π h) ^ 2 ≠ 1 := by
    rw [← map_pow]
    exact hnot_cent_of_embed_mul (h ^ 2) g (h4 ^ 2) g4 (hpow_embed h h4 rfl 2) rfl
      ⟨0, 2, by decide⟩
  have hqg6 : orderOf (π g) = 6 :=
    orderOf_eq_six_of_pow (by rw [← map_pow, hg6, map_one]) hg2_ne1 hg3_ne1
  have hqh6 : orderOf (π h) = 6 :=
    orderOf_eq_six_of_pow (by rw [← map_pow, hh6, map_one]) hh2_ne1
      (by rw [← map_pow, ← hg3_eq_h3, map_pow]; exact hg3_ne1)
  have hnot_zpow : (π g) ^ 2 ∉ zpowers ((π h) ^ 2) := by
    intro hmem
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hord_h2 : orderOf ((π h) ^ 2) = 3 := by
      rw [orderOf_pow_eq_div hqh6 (by decide) (by decide)]
    have hnn : 0 ≤ m % 3 := Int.emod_nonneg m (by decide)
    have hmod : ((π h) ^ 2) ^ m = ((π h) ^ 2) ^ (m % 3).toNat := by
      have hdiv : 3 * (m / 3) + m % 3 = m := Int.mul_ediv_add_emod m 3
      have h3z : ((π h) ^ 2) ^ (3 : ℤ) = 1 := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← hord_h2, pow_orderOf_eq_one]
      calc ((π h) ^ 2) ^ m
          = ((π h) ^ 2) ^ (3 * (m / 3) + m % 3) := by rw [hdiv]
        _ = (((π h) ^ 2) ^ (3 : ℤ)) ^ (m / 3) * ((π h) ^ 2) ^ (m % 3) := by
            rw [_root_.zpow_add, _root_.zpow_mul]
        _ = ((π h) ^ 2) ^ (m % 3) := by rw [h3z, _root_.one_zpow, one_mul]
        _ = ((π h) ^ 2) ^ (m % 3).toNat := by
            conv_lhs => rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
    rw [hmod] at hm
    have hlt3 : (m % 3).toNat < 3 := by
      have := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 3)
      omega
    interval_cases t : (m % 3).toNat
    · simp only [pow_zero] at hm
      exact hg2_ne1 hm.symm
    · have heq : π (g ^ 2 * h ^ 4) = 1 := by
        rw [map_mul, map_pow, map_pow, ← hm, pow_one, ← pow_add, ← map_pow, hh6, map_one]
      exact hnot_cent_of_embed_Q (g ^ 2 * h ^ 4) (g4 ^ 2 * h4 ^ 4)
        (by rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hpow_embed g g4 rfl 2,
          hpow_embed h h4 rfl 4, hembed_mul]) ⟨1, 1, by decide⟩ heq
    · have heq : π (g ^ 2 * h ^ 2) = 1 := by
        rw [map_mul, map_pow, map_pow, ← hm, ← pow_mul, ← pow_add, ← map_pow, hh6, map_one]
      exact hnot_cent_of_embed_Q (g ^ 2 * h ^ 2) (g4 ^ 2 * h4 ^ 2)
        (by rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hpow_embed g g4 rfl 2,
          hpow_embed h h4 rfl 2, hembed_mul]) ⟨0, 1, by decide⟩ heq
  exact thm_3_1.mpr ⟨π g, π h, 2, 3, 3, Nat.prime_two, by decide, by decide, by decide,
    hqg6, hqh6, by rw [← map_pow, ← map_pow, hg3_eq_h3], fun _ ↦ hnot_zpow⟩

/-- **Sections 5.2–5.3 (`PSU(r + 1, q)` for `r ≥ 3`, general central quotient)**: for every `r ≥ 3`
and every prime power `q = p ^ k`, no central quotient of `SU(r + 1, q)` is a power-cograph
group. -/
theorem not_isPCG_psu_of_three_le_quotient {r p k : ℕ} [hp : Fact p.Prime] (hr : 3 ≤ r)
    (hk : 0 < k) (Z : Subgroup (SpecialUnitaryGroup r p k)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (SpecialUnitaryGroup r p k)) :
    ¬ IsPCG (SpecialUnitaryGroup r p k ⧸ Z) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact matrix_embed_char2_unitary hr Z hZ
  · exact matrix_embed_SL2_unitary hr hp2 hk Z hZ

/-- **Sections 5.2–5.3 (`PSU(r + 1, q)` for `r ≥ 3`)**: for every `r ≥ 3` and every prime power
`q = p ^ k`, `PSU(r + 1, q)` is not a power-cograph group. -/
theorem not_isPCG_psu_of_three_le {r p k : ℕ} [Fact p.Prime] (hr : 3 ≤ r) (hk : 0 < k) :
    ¬ IsPCG (ProjectiveSpecialUnitaryGroup r p k) :=
  not_isPCG_psu_of_three_le_quotient hr hk _ le_rfl

/-- **Section 5.2 (`PSU(4, q)`)**: for every prime power `q = p ^ k`, `PSU(4, q)` is not a
power-cograph group. -/
theorem not_isPCG_psu4 {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    ¬ IsPCG (ProjectiveSpecialUnitaryGroup 3 p k) :=
  not_isPCG_psu_of_three_le (by decide) hk

/-- **Section 5.2 (`PSU(5, q)`)**: for every prime power `q = p ^ k`, `PSU(5, q)` is not a
power-cograph group. -/
theorem not_isPCG_psu5 {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    ¬ IsPCG (ProjectiveSpecialUnitaryGroup 4 p k) :=
  not_isPCG_psu_of_three_le (by decide) hk

end HigherRankUnitary

end Papers.arxiv_2106_14217
