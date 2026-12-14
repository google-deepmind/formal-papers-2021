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
public import PaperLib.GroupTheory.PowerGraph.CographSimple
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Papers.arxiv_2106_14217.Minimal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Simple

/-!
# Finite Simple Groups and `SL(3, q)` Quotients (`arXiv:2106.14217` §§1, 5)

This file formalizes the simple-group and `SL(3, q)` results from Sections 1 and 5 of
Cameron–Manna–Mehatari (`arXiv:2106.14217v3`):

* `thm_1_3` (Theorem 1.3 / `simp:cograph`): classification of finite non-abelian simple groups
  whose power graph is a cograph via `PaperLib`
  (`Group.cameronMannaMehatari_isCograph_powerGraph_iff`, covering `PSL(2, q)`, `Sz(2 ^ (2m + 1))`,
  and `PSL(3, 4)` with `Group.IsPSL2CographParam` and `Group.IsSuzukiCographParam`).
* `thm_5_2_if` / `thm_5_3` / `thm_5_4_if`: sufficiency corollaries for `PSL(2, q)`, `PSL(3, 4)`,
  and `Sz(2 ^ (2m + 1))`.
* `thm_5_5_only_if` (Theorem 5.5 / `sl3q`): elementary proof that if any quotient `SL(3, F) ⧸ Z`
  by a central subgroup `Z ≤ center SL(3, F)` is a power-cograph group, then `|F| = 2` or `|F| = 4`.

(Theorem 5.1 for `A_n` is proved elementarily in `Papers.arxiv_2106_14217.Symmetric`.)
-/

@[expose] public section

namespace Papers.arxiv_2106_14217

open scoped MatrixGroups

/-- **Theorem 1.3** (`simp:cograph`). A finite non-abelian simple group `G` is a power-cograph
group if and only if it belongs to `Group.IsCMMCographSimpleFamily`: `PSL(2, q)` with
`Group.IsPSL2CographParam`, `Sz(2 ^ (2m + 1))` with `Group.IsSuzukiCographParam`, or
`PSL(3, 4)`. -/
theorem thm_1_3 {G : Type*} [Group G] [Finite G] [Group.IsNonabelianSimple G] :
    IsPCG G ↔ Group.IsCMMCographSimpleFamily G :=
  isPCG_iff.trans Group.cameronMannaMehatari_isCograph_powerGraph_iff

/-- Sufficiency direction of **Theorem 5.2** (`psl2`): `PSL(2, p ^ k)` is a power-cograph group
whenever `Group.IsPSL2CographParam p k` holds. -/
theorem thm_5_2_if {p k : ℕ} [Fact p.Prime] (h : Group.IsPSL2CographParam p k) :
    IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) :=
  isPCG_iff.mpr (Group.isCograph_powerGraph_psl_two_of_isPSL2CographParam h)

/-- **Theorem 5.3** (`psl34`): `PSL(3, 4)` is a power-cograph group. -/
theorem thm_5_3 :
    IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) :=
  isPCG_iff.mpr Group.isCograph_powerGraph_psl_three_four

/-- Sufficiency direction of **Theorem 5.4** (`suzuki`): `Sz(2 ^ (2m + 1))` is a power-cograph
group whenever `Group.IsSuzukiCographParam m` holds. -/
theorem thm_5_4_if {m : ℕ} (h : Group.IsSuzukiCographParam m) :
    IsPCG ↥(TauCeti.suzukiGroup m) :=
  isPCG_iff.mpr (Group.isCograph_powerGraph_suzukiGroup_of_isSuzukiCographParam h)

section SL3

private lemma sl3_center_scalar {F : Type*} [Field F]
    {z : Matrix.SpecialLinearGroup (Fin 3) F}
    (hz : z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F)) :
    ∃ c : F, (z : Matrix (Fin 3) (Fin 3) F) = c • (1 : Matrix (Fin 3) (Fin 3) F) := by
  classical
  have htrans : ∀ i j : Fin 3, i ≠ j →
      ∃ e : Matrix.SpecialLinearGroup (Fin 3) F,
        (e : Matrix (Fin 3) (Fin 3) F) = 1 + Matrix.single i j (1 : F) := by
    intro i j hij
    refine ⟨⟨1 + Matrix.single i j 1, ?_⟩, rfl⟩
    have hdet : (1 + Matrix.single i j (1 : F)).det = 1 := by
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.det_fin_three, Matrix.single]
    exact hdet
  have hcomm : ∀ i j : Fin 3, i ≠ j →
      (z : Matrix (Fin 3) (Fin 3) F) * Matrix.single i j (1 : F) =
        Matrix.single i j (1 : F) * (z : Matrix (Fin 3) (Fin 3) F) := by
    intro i j hij
    obtain ⟨e, he⟩ := htrans i j hij
    have hze := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz e)
    change (e : Matrix (Fin 3) (Fin 3) F) * z = z * e at hze
    rw [he, add_mul, one_mul, mul_add, mul_one] at hze
    exact (add_left_cancel hze).symm
  refine ⟨(z : Matrix (Fin 3) (Fin 3) F) 0 0, ?_⟩
  ext a b
  have hdiag : ∀ i j : Fin 3, i ≠ j →
      (z : Matrix (Fin 3) (Fin 3) F) i i = (z : Matrix (Fin 3) (Fin 3) F) j j := by
    intro i j hij
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) F ↦ M i j) (hcomm i j hij)
    simpa [Matrix.mul_apply, Matrix.single, Finset.sum_ite_eq'] using h
  have hoff : ∀ k i j : Fin 3, i ≠ j → k ≠ i →
      (z : Matrix (Fin 3) (Fin 3) F) k i = 0 := by
    intro k i j hij hki
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) F ↦ M k j) (hcomm i j hij)
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.mul_apply, Matrix.single]
  fin_cases a <;> fin_cases b
  · simp
  · simpa using hoff 0 1 2 (by decide) (by decide)
  · simpa using hoff 0 2 1 (by decide) (by decide)
  · simpa using hoff 1 0 2 (by decide) (by decide)
  · simpa using (hdiag 0 1 (by decide)).symm
  · simpa using hoff 1 2 0 (by decide) (by decide)
  · simpa using hoff 2 0 1 (by decide) (by decide)
  · simpa using hoff 2 1 0 (by decide) (by decide)
  · simpa using (hdiag 0 2 (by decide)).symm

private lemma exists_prime_gt_three_dvd_two_pow_sub_one {k : ℕ} (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 2 ^ k - 1 := by
  by_contra hnone
  push Not at hnone
  have hodd : ¬(2 ∣ 2 ^ k - 1) := by
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    intro h2
    have hmod : (2 ^ k) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    omega
  have hall3 : ∀ p : ℕ, p.Prime → p ∣ 2 ^ k - 1 → p = 3 := by
    intro p hp hdvd
    by_contra hp3
    have hp2 : p ≠ 2 := fun h ↦ hodd (h ▸ hdvd)
    have := hp.two_le
    exact hnone p hp (by omega) hdvd
  have hne0 : 2 ^ k - 1 ≠ 0 := by
    have h8 : 8 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    omega
  let m := (2 ^ k - 1).factorization 3
  have hpow3 : 2 ^ k - 1 = 3 ^ m := by
    have hfac : (2 ^ k - 1).factorization = (3 ^ m).factorization := by
      ext r
      by_cases hr3 : r = 3
      · subst hr3
        rw [Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same]
      · by_cases hr : r.Prime
        · have : ¬(r ∣ 2 ^ k - 1) := fun h ↦ hr3 (hall3 r hr h)
          rw [Nat.factorization_eq_zero_of_not_dvd this,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hr3 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)),
            mul_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime _ hr,
            Nat.factorization_eq_zero_of_not_prime _ hr]
    exact Nat.factorization_inj hne0 (pow_ne_zero m (by decide)) hfac
  have hm3 : 3 ≤ m := by
    have h8 : 8 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    by_contra hm_lt
    have hm2 : m ≤ 2 := by omega
    have h3_dvd4 : 3 ^ m % 4 = (2 ^ k - 1) % 4 := congrArg (· % 4) hpow3.symm
    have h4_dvd : 4 ∣ 2 ^ k := dvd_trans (by decide : 4 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 hk)
    have hk_mod4 : (2 ^ k - 1) % 4 = 3 := by omega
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with hm0 | hm1 | hm2'
    · rw [hm0] at hpow3; omega
    · rw [hm1] at hpow3; omega
    · rw [hm2'] at h3_dvd4; omega
  have h9_dvd : 9 ∣ 2 ^ k - 1 := by
    rw [hpow3]
    exact dvd_trans (by decide : 9 ∣ 3 ^ 3) (pow_dvd_pow 3 hm3)
  have hmod9 : 2 ^ k % 9 = 1 := by
    have h8 : 8 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨t, ht⟩ := h9_dvd
    omega
  have h6_dvd : 6 ∣ k := by
    have hpow6 : ∀ q : ℕ, 2 ^ (6 * q) % 9 = 1 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [mul_add, mul_one, pow_add, Nat.mul_mod, ih, show 2 ^ 6 % 9 = 1 from by decide]
    have hmod_r : 2 ^ (k % 6) % 9 = 1 := by
      have hk_eq : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
      rw [hk_eq, pow_add, Nat.mul_mod, hpow6, one_mul, Nat.mod_mod] at hmod9
      exact hmod9
    have hr_lt : k % 6 < 6 := Nat.mod_lt k (by decide)
    have hr0 : k % 6 = 0 := by
      interval_cases h : k % 6 <;> simp_all
    exact Nat.dvd_of_mod_eq_zero hr0
  have h7_dvd : 7 ∣ 3 ^ m := by
    obtain ⟨q, rfl⟩ := h6_dvd
    have hpow7 : ∀ n : ℕ, 2 ^ (6 * n) % 7 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [mul_add, mul_one, pow_add, Nat.mul_mod, ih, show 2 ^ 6 % 7 = 1 from by decide]
    have h8 : 1 ≤ 2 ^ (6 * q) := Nat.one_le_two_pow
    have h7_sub : 7 ∣ 2 ^ (6 * q) - 1 := by
      have := hpow7 q
      omega
    rwa [← hpow3]
  have h7_dvd3 : 7 ∣ 3 := (by decide : Nat.Prime 7).dvd_of_dvd_pow h7_dvd
  omega

/-- **Theorem 5.5** (`sl3q`, forward obstruction). Let `F` be a finite field and `Z` be a
subgroup of the centre of `SL(3, F)`. If `SL(3, F) ⧸ Z` is a power-cograph group, then
`|F| = 2` or `|F| = 4`. -/
theorem thm_5_5_only_if {F : Type*} [Field F] [Fintype F]
    (Z : Subgroup (Matrix.SpecialLinearGroup (Fin 3) F)) [Z.Normal]
    (hZ : Z ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F))
    (hPCG : IsPCG (Matrix.SpecialLinearGroup (Fin 3) F ⧸ Z)) :
    Fintype.card F = 2 ∨ Fintype.card F = 4 := by
  classical
  let q := QuotientGroup.mk' Z
  have hnotZ_of_entry : ∀ M : Matrix.SpecialLinearGroup (Fin 3) F,
      ((M : Matrix (Fin 3) (Fin 3) F) 1 0 ≠ 0 ∨
       (M : Matrix (Fin 3) (Fin 3) F) 0 2 ≠ 0 ∨
       (M : Matrix (Fin 3) (Fin 3) F) 0 0 ≠ (M : Matrix (Fin 3) (Fin 3) F) 2 2 ∨
       (M : Matrix (Fin 3) (Fin 3) F) 0 0 ≠ (M : Matrix (Fin 3) (Fin 3) F) 1 1) →
      q M ≠ 1 := by
    intro M hM h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    obtain ⟨c, hc⟩ := sl3_center_scalar (hZ h1)
    rcases hM with h | h | h | h
    · apply h; simp [hc]
    · apply h; simp [hc]
    · apply h; simp [hc]
    · apply h; simp [hc]
  by_cases h2 : (2 : F) = 0
  · by_contra hne24
    have hrc : ringChar F = 2 := by
      have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2
      have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
      exact (Nat.dvd_prime (by decide)).mp hdvd |>.resolve_left hne1
    have hchar2 : CharP F 2 := hrc ▸ ringChar.charP F
    obtain ⟨k, hcardF⟩ := FiniteField.card F 2
    obtain ⟨n, hn_pos, hcard_eq⟩ : ∃ n : ℕ, 0 < n ∧ Fintype.card F = 2 ^ n := ⟨k, k.2, hcardF.2⟩
    have hk3 : 3 ≤ n := by
      by_contra hk_lt
      interval_cases n
      · exact hne24 (Or.inl (by rw [hcard_eq]; decide))
      · exact hne24 (Or.inr (by rw [hcard_eq]; decide))
    obtain ⟨p, hp, hp3, hp_dvd⟩ := exists_prime_gt_three_dvd_two_pow_sub_one hk3
    have hp_dvd_u : p ∣ Fintype.card Fˣ := by
      rwa [Fintype.card_units, hcard_eq]
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨α, hα⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) p hp_dvd_u
    let g : Matrix.SpecialLinearGroup (Fin 3) F :=
      ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], by simp [Matrix.det_fin_three]⟩
    let kM : Matrix.SpecialLinearGroup (Fin 3) F :=
      ⟨Matrix.diagonal ![(α : F), ((α⁻¹ ^ 2 : Fˣ) : F), (α : F)], by
        simp [Matrix.det_diagonal, Fin.prod_univ_three]
        field_simp⟩
    let g2 : Matrix.SpecialLinearGroup (Fin 3) F :=
      ⟨!![1, 0, 1; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩
    have hg2 : g ^ 2 = g2 := by
      rw [sq]
      ext i j
      change ((g : Matrix (Fin 3) (Fin 3) F) * g) i j = _
      fin_cases i <;> fin_cases j <;>
        simp [g, g2, Matrix.mul_apply, Fin.sum_univ_three, one_add_one_eq_two, h2]
    have hg4 : g ^ 4 = 1 := by
      have hg4_eq : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
      rw [hg4_eq, hg2, sq]
      ext i j
      change ((g2 : Matrix (Fin 3) (Fin 3) F) * g2) i j = _
      fin_cases i <;> fin_cases j <;>
        simp [g2, Matrix.mul_apply, Fin.sum_univ_three, one_add_one_eq_two, h2]
    have hcomm_gk : Commute (g ^ 2) kM := by
      ext i j
      change (((g ^ 2 : Matrix.SpecialLinearGroup (Fin 3) F) :
          Matrix (Fin 3) (Fin 3) F) * kM) i j =
        ((kM : Matrix (Fin 3) (Fin 3) F) *
          ((g ^ 2 : Matrix.SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)) i j
      rw [hg2]
      fin_cases i <;> fin_cases j <;>
        simp [kM, g2, Matrix.mul_apply, Matrix.diagonal]
    have hkMp : kM ^ p = 1 := by
      have hαp_u : α ^ p = 1 := by rw [← hα, pow_orderOf_eq_one]
      have hαp : (α : F) ^ p = 1 := by
        rw [← Units.val_pow_eq_pow_val, hαp_u, Units.val_one]
      have hpow : ∀ m : ℕ, (kM ^ m : Matrix.SpecialLinearGroup (Fin 3) F) =
          ⟨Matrix.diagonal ![(α : F) ^ m, ((α⁻¹ ^ 2 : Fˣ) : F) ^ m, (α : F) ^ m], by
            simp [Matrix.det_diagonal, Fin.prod_univ_three, Units.val_pow_eq_pow_val,
              Units.val_inv_eq_inv_val]
            field_simp
            ring⟩ := by
        intro m
        induction m with
        | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
        | succ m ih =>
          rw [pow_succ, ih]
          ext i j
          change ((_ : Matrix (Fin 3) (Fin 3) F) * kM) i j = _
          fin_cases i <;> fin_cases j <;>
            simp [kM, Matrix.mul_apply, Matrix.diagonal, pow_succ]
      rw [hpow p]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hαp, ← pow_mul, mul_comm 2 p, show (α : F) ^ (p * 2) = ((α : F) ^ p) ^ 2 from
          pow_mul _ p 2]
    let h : Matrix.SpecialLinearGroup (Fin 3) F := g ^ 2 * kM
    have hp_odd : p % 2 = 1 := by
      have hp2 : p ≠ 2 := by omega
      exact (hp.eq_two_or_odd).resolve_left hp2
    have hhp : h ^ p = g ^ 2 := by
      rw [hcomm_gk.mul_pow, hkMp, mul_one]
      have hg2_sq : (g ^ 2) ^ 2 = 1 := by rwa [← pow_mul]
      rw [← Nat.div_add_mod p 2, hp_odd, pow_add, pow_mul, hg2_sq, one_pow, one_mul, pow_one]
    have hh2 : h ^ 2 = kM ^ 2 := by
      rw [hcomm_gk.mul_pow]
      have hg2_sq : (g ^ 2) ^ 2 = 1 := by rwa [← pow_mul]
      rw [hg2_sq, one_mul]
    have hh2p : h ^ (2 * p) = 1 := by
      rw [pow_mul, hh2, ← pow_mul, mul_comm 2 p, pow_mul, hkMp, one_pow]
    have hg2_ne1 : (q g) ^ 2 ≠ 1 := by
      rw [← map_pow]
      apply hnotZ_of_entry
      right; left; rw [hg2]; simp [g2]
    have hqg_ord : orderOf (q g) = 4 := by
      have hdvd : orderOf (q g) ∣ 4 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hg4, map_one])
      have hne1 : orderOf (q g) ≠ 1 := fun h1 ↦ hg2_ne1 (by
        rw [orderOf_eq_one_iff.mp h1, one_pow])
      have hne2 : orderOf (q g) ≠ 2 := fun h2' ↦ hg2_ne1 (by rw [← h2', pow_orderOf_eq_one])
      have hle : orderOf (q g) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      rcases (by omega : orderOf (q g) = 0 ∨ orderOf (q g) = 1 ∨ orderOf (q g) = 2 ∨
          orderOf (q g) = 3 ∨ orderOf (q g) = 4) with ho | ho | ho | ho | ho
      · rw [ho] at hdvd; exact absurd hdvd (by decide)
      · exact absurd ho hne1
      · exact absurd ho hne2
      · rw [ho] at hdvd; exact absurd hdvd (by decide)
      · exact ho
    have hh2_ne1 : (q h) ^ 2 ≠ 1 := by
      rw [← map_pow, hh2]
      apply hnotZ_of_entry
      right; right; right
      have hk2_00 : ((kM ^ 2 : Matrix.SpecialLinearGroup (Fin 3) F) :
          Matrix (Fin 3) (Fin 3) F) 0 0 = (α ^ 2 : Fˣ) := by
        rw [sq]
        change ((kM : Matrix (Fin 3) (Fin 3) F) * kM) 0 0 = _
        simp [kM, Matrix.mul_apply, Matrix.diagonal, sq]
      have hk2_11 : ((kM ^ 2 : Matrix.SpecialLinearGroup (Fin 3) F) :
          Matrix (Fin 3) (Fin 3) F) 1 1 = ((α⁻¹ ^ 2) ^ 2 : Fˣ) := by
        rw [sq]
        change ((kM : Matrix (Fin 3) (Fin 3) F) * kM) 1 1 = _
        simp [kM, Matrix.mul_apply, Matrix.diagonal, sq]
      rw [hk2_00, hk2_11]
      intro heq
      have heq_u : α ^ 2 = (α⁻¹ ^ 2) ^ 2 := Units.ext heq
      have h6 : α ^ 6 = 1 := by
        calc α ^ 6 = α ^ 2 * (α ^ 2) ^ 2 := by group
          _ = ((α⁻¹ ^ 2) ^ 2) * (α ^ 2) ^ 2 := by rw [← heq_u]
          _ = 1 := by simp [inv_pow]
      have hdvd6 : p ∣ 6 := hα ▸ orderOf_dvd_of_pow_eq_one h6
      rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hdvd6) with h2' | h3'
      · have := Nat.le_of_dvd (by decide) h2'; omega
      · have := Nat.le_of_dvd (by decide) h3'; omega
    have hhp_ne1 : (q h) ^ p ≠ 1 := by
      rw [← map_pow, hhp, map_pow]
      exact hg2_ne1
    have hqh_ord : orderOf (q h) = 2 * p := by
      have hdvd : orderOf (q h) ∣ 2 * p :=
        orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hh2p, map_one])
      rcases (Nat.dvd_mul.mp hdvd) with ⟨d₁, d₂, hd₁, hd₂, hd_eq⟩
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd₁ with rfl | hd1_eq <;>
        rcases (Nat.dvd_prime hp).mp hd₂ with rfl | hd2_eq
      · have h1 : q h = 1 := orderOf_eq_one_iff.mp (by rw [← hd_eq])
        exact absurd (by rw [h1, one_pow]) hh2_ne1
      · have hordp : orderOf (q h) = p := by rw [← hd_eq, hd2_eq, one_mul]
        exact absurd (by rw [← hordp, pow_orderOf_eq_one]) hhp_ne1
      · have hord2 : orderOf (q h) = 2 := by rw [← hd_eq, hd1_eq, mul_one]
        exact absurd (by rw [← hord2, pow_orderOf_eq_one]) hh2_ne1
      · exact hd_eq.symm.trans (by rw [hd1_eq, hd2_eq])
    have hpow_eq : (q g) ^ 2 = (q h) ^ p := by rw [← map_pow, ← map_pow, hhp]
    exact absurd hPCG (thm_3_1.mpr ⟨q g, q h, 2, p, 2, by decide, hp, by decide, by omega,
      hqg_ord, hqh_ord, hpow_eq, fun hp2 ↦ by omega⟩)
  · let f := Int.castRingHom F
    let gZ : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
    let hZ : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 1, 0; 0, 0, 1]
    let g2Z : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
    let h2Z : Matrix (Fin 3) (Fin 3) ℤ := !![-1, -1, 0; 1, 0, 0; 0, 0, 1]
    have hgZ_det : gZ.det = 1 := by decide
    have hhZ_det : hZ.det = 1 := by decide
    have hg2Z_det : g2Z.det = 1 := by decide
    have hh2Z_det : h2Z.det = 1 := by decide
    let g : Matrix.SpecialLinearGroup (Fin 3) F :=
      ⟨gZ.map f, by simpa [RingHom.mapMatrix_apply, hgZ_det] using (RingHom.map_det f gZ).symm⟩
    let h : Matrix.SpecialLinearGroup (Fin 3) F :=
      ⟨hZ.map f, by simpa [RingHom.mapMatrix_apply, hhZ_det] using (RingHom.map_det f hZ).symm⟩
    let g2 : Matrix.SpecialLinearGroup (Fin 3) F :=
      ⟨g2Z.map f, by simpa [RingHom.mapMatrix_apply, hg2Z_det] using (RingHom.map_det f g2Z).symm⟩
    let h2M : Matrix.SpecialLinearGroup (Fin 3) F :=
      ⟨h2Z.map f, by simpa [RingHom.mapMatrix_apply, hh2Z_det] using (RingHom.map_det f h2Z).symm⟩
    have hg2 : g ^ 2 = g2 := by
      rw [sq]; apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      change gZ.map f * gZ.map f = g2Z.map f
      rw [← Matrix.map_mul, show gZ * gZ = g2Z from by decide]
    have hg4 : g ^ 4 = 1 := by
      have hg4_eq : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
      rw [hg4_eq, hg2, sq]; apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      change g2Z.map f * g2Z.map f = (1 : Matrix (Fin 3) (Fin 3) F)
      rw [← Matrix.map_mul, show g2Z * g2Z = (1 : Matrix (Fin 3) (Fin 3) ℤ) from by decide,
        Matrix.map_one f (map_zero f) (map_one f)]
    have hcomm_hg : h ^ 2 = h2M := by
      rw [sq]; apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      change hZ.map f * hZ.map f = h2Z.map f
      rw [← Matrix.map_mul, show hZ * hZ = h2Z from by decide]
    have hh2 : h ^ 2 = h2M := hcomm_hg
    have hh3 : h ^ 3 = g ^ 2 := by
      have hh3_eq : h ^ 3 = h ^ 2 * h := by rw [← pow_succ]
      rw [hh3_eq, hh2, hg2]; apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      change h2Z.map f * hZ.map f = g2Z.map f
      rw [← Matrix.map_mul, show h2Z * hZ = g2Z from by decide]
    have hh6 : h ^ 6 = 1 := by
      have hh6_eq : h ^ 6 = (h ^ 3) ^ 2 := by rw [← pow_mul]
      have hg4_eq : g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
      rw [hh6_eq, hh3, ← hg4_eq, hg4]
    have hg2_ne1 : (q g) ^ 2 ≠ 1 := by
      rw [← map_pow]
      apply hnotZ_of_entry
      right; right; left
      have h00 : ((g ^ 2 : Matrix.SpecialLinearGroup (Fin 3) F) :
          Matrix (Fin 3) (Fin 3) F) 0 0 = -1 := by rw [hg2]; simp [g2, g2Z]
      have h22 : ((g ^ 2 : Matrix.SpecialLinearGroup (Fin 3) F) :
          Matrix (Fin 3) (Fin 3) F) 2 2 = 1 := by rw [hg2]; simp [g2, g2Z]
      rw [h00, h22]
      intro heq
      apply h2
      have : (2 : F) = 1 - (-1 : F) := by ring
      rw [this, heq, sub_self]
    have hqg_ord : orderOf (q g) = 4 := by
      have hdvd : orderOf (q g) ∣ 4 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hg4, map_one])
      have hne1 : orderOf (q g) ≠ 1 := fun h1 ↦ hg2_ne1 (by
        rw [orderOf_eq_one_iff.mp h1, one_pow])
      have hne2 : orderOf (q g) ≠ 2 := fun h2' ↦ hg2_ne1 (by rw [← h2', pow_orderOf_eq_one])
      have hle : orderOf (q g) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      rcases (by omega : orderOf (q g) = 0 ∨ orderOf (q g) = 1 ∨ orderOf (q g) = 2 ∨
          orderOf (q g) = 3 ∨ orderOf (q g) = 4) with ho | ho | ho | ho | ho
      · rw [ho] at hdvd; exact absurd hdvd (by decide)
      · exact absurd ho hne1
      · exact absurd ho hne2
      · rw [ho] at hdvd; exact absurd hdvd (by decide)
      · exact ho
    have hh2_ne1 : (q h) ^ 2 ≠ 1 := by
      rw [← map_pow]
      apply hnotZ_of_entry
      left
      rw [hh2]
      simp [h2M, h2Z]
    have hh3_ne1 : (q h) ^ 3 ≠ 1 := by
      rw [← map_pow, hh3, map_pow]
      exact hg2_ne1
    have hqh_ord : orderOf (q h) = 6 := by
      have hdvd : orderOf (q h) ∣ 6 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hh6, map_one])
      have hne1 : orderOf (q h) ≠ 1 := fun h1 ↦ hh2_ne1 (by
        rw [orderOf_eq_one_iff.mp h1, one_pow])
      have hne2 : orderOf (q h) ≠ 2 := fun h2' ↦ hh2_ne1 (by rw [← h2', pow_orderOf_eq_one])
      have hne3 : orderOf (q h) ≠ 3 := fun h3' ↦ hh3_ne1
        ((congrArg ((q h) ^ ·) h3'.symm).trans (pow_orderOf_eq_one (q h)))
      have hle : orderOf (q h) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      rcases (by omega : orderOf (q h) = 0 ∨ orderOf (q h) = 1 ∨ orderOf (q h) = 2 ∨
          orderOf (q h) = 3 ∨ orderOf (q h) = 4 ∨ orderOf (q h) = 5 ∨ orderOf (q h) = 6) with
        ho | ho | ho | ho | ho | ho | ho
      · rw [ho] at hdvd; exact absurd hdvd (by decide)
      · exact absurd ho hne1
      · exact absurd ho hne2
      · exact absurd ho hne3
      · rw [ho] at hdvd; exact absurd hdvd (by decide)
      · rw [ho] at hdvd; exact absurd hdvd (by decide)
      · exact ho
    have hpow_eq : (q g) ^ 2 = (q h) ^ 3 := by rw [← map_pow, ← map_pow, hh3]
    exact absurd hPCG (not_isPCG_of_four_six_eq hqg_ord hqh_ord hpow_eq)

end SL3

end Papers.arxiv_2106_14217
