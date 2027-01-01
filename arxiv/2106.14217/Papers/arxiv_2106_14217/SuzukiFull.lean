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

public import Papers.arxiv_2106_14217.Suzuki
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Generated

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Basic
import Papers.arxiv_2106_14217.Minimal

/-!
# Theorem 5.4: Suzuki Group Elements of Orders `q ± r + 1` (`arXiv:2106.14217` §5.1)

For `Sz(q) = TauCeti.suzukiGroup m` (`q = 2^(2m+1)`, `r = 2^(m+1)`, `m ≥ 1`), this file proves the
existence of elements of orders `q + r + 1` and `q - r + 1` inside `Sz(q)` using the explicit
characteristic polynomial of `u(0, b) * w`:

```
charpoly (u(0, b) * w) = X^4 + b^r X^3 + b^2 X^2 + b^r X + 1.
```

Combined with `isPrimePowOrSemiprime_sub_one_of_isPCG_suzukiGroup`, this establishes the necessity
direction of Theorem 5.4: if `Sz(q)` is a power-cograph group, then `q - 1`, `q + r + 1`, and
`q - r + 1` are each a prime power or product of two distinct primes.
-/

public section

namespace Papers.arxiv_2106_14217

open TauCeti TauCeti.Suzuki Polynomial

section Necessity

private lemma charpoly_unipotent_zero_mul_weyl (m : ℕ) (b : GaloisField 2 (2 * m + 1)) :
    (unipotentMatrix m 0 b * weylMatrix m).charpoly =
      X ^ 4 + C (b ^ 2 ^ (m + 1)) * X ^ 3 + C (b ^ 2) * X ^ 2 + C (b ^ 2 ^ (m + 1)) * X + 1 := by
  let _ : CharP (GaloisField 2 (2 * m + 1)) 2 := inferInstance
  have hM : unipotentMatrix m 0 b * weylMatrix m =
      ![![0, 0, 0, 1],
        ![0, 0, 1, 0],
        ![0, 1, 0, b],
        ![1, 0, b, b ^ 2 ^ (m + 1)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, unipotentMatrix_apply, weylMatrix_apply]
  have h2 : (2 : (GaloisField 2 (2 * m + 1))[X]) = 0 := by
    rw [show (2 : (GaloisField 2 (2 * m + 1))[X]) = (1 : _) + 1 from one_add_one_eq_two.symm]
    exact CharTwo.add_self_eq_zero 1
  have hneg : ∀ p : (GaloisField 2 (2 * m + 1))[X], -p = p := fun p ↦ by
    have : p + p = 0 := by rw [← two_mul, h2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left this).symm
  let CM : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))[X] :=
    Matrix.of ![![X, 0, 0, 1],
      ![0, X, 1, 0],
      ![0, 1, X, C b],
      ![1, 0, C b, X + C (b ^ 2 ^ (m + 1))]]
  have hCM : Matrix.charmatrix (unipotentMatrix m 0 b * weylMatrix m) = CM := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.charmatrix_apply, hM]
    fin_cases i <;> fin_cases j <;> simp [CM, hneg, sub_eq_add_neg]
  have hdet_eq : CM.det =
      X * (X * X * (X + C (b ^ 2 ^ (m + 1))) + C b * X * C b + (X + C (b ^ 2 ^ (m + 1)))) +
        (X * X + 1) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [CM, Matrix.det_fin_three, Fin.succAbove, hneg, sub_eq_add_neg, -map_pow]
  unfold Matrix.charpoly
  rw [hCM, hdet_eq]
  have h2C : ∀ p : (GaloisField 2 (2 * m + 1))[X], p + p = 0 := fun p ↦ by
    rw [← two_mul, h2, zero_mul]
  calc X * (X * X * (X + C (b ^ 2 ^ (m + 1))) + C b * X * C b + (X + C (b ^ 2 ^ (m + 1)))) +
        (X * X + 1)
      = X ^ 4 + C (b ^ 2 ^ (m + 1)) * X ^ 3 + C b * C b * X ^ 2 +
        (X ^ 2 + X ^ 2) + C (b ^ 2 ^ (m + 1)) * X + 1 := by ring
    _ = X ^ 4 + C (b ^ 2 ^ (m + 1)) * X ^ 3 + C (b ^ 2) * X ^ 2 +
        C (b ^ 2 ^ (m + 1)) * X + 1 := by rw [h2C, add_zero, ← map_mul, ← sq]

/-- In an extension `L` of `GaloisField 2 k`, any element satisfying `x ^ (2^k) = x` lies in the
image of `algebraMap (GaloisField 2 k) L`. -/
private lemma exists_in_galoisField_of_pow_eq {k n : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ n)
    (L : Type*) [Field L] [CharP L 2] [Algebra (GaloisField 2 k) L]
    (x : L) (hx : x ^ 2 ^ k = x) :
    ∃ a : GaloisField 2 k, algebraMap (GaloisField 2 k) L a = x := by
  classical
  let _ := hdvd
  let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField 2 k) = 2 ^ k :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 k (by omega))
  let f : L[X] := X ^ 2 ^ k - X
  have hq_ge : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have hdeg : f.natDegree = 2 ^ k := by
    have hlt : (X : L[X]).natDegree < (X ^ 2 ^ k : L[X]).natDegree := by simp; omega
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans (by simp)
  have hne0 : f ≠ 0 := fun h0 ↦ by
    have : f.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
    omega
  let S : Finset L := Finset.univ.image (algebraMap (GaloisField 2 k) L)
  have hScard : S.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ (algebraMap (GaloisField 2 k) L).injective,
      Finset.card_univ, hcardK]
  have hsub : S ⊆ f.roots.toFinset := fun y hy ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
    simp only [f, eval_sub, eval_pow, eval_X, ← map_pow, ← hcardK, FiniteField.pow_card, sub_self]
  have hle : f.roots.toFinset.card ≤ 2 ^ k := by
    calc f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = 2 ^ k := hdeg
  have hEq : S = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hx_mem : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
    simp only [f, eval_sub, eval_pow, eval_X, hx, sub_self]
  rw [← hEq] at hx_mem
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_mem
  exact ⟨a, ha⟩

/-- Given a divisor `d > 1` of either `q + r + 1` or `q - r + 1` (`m ≥ 1`), there exists
`g ∈ suzukiGroup m` with `orderOf g = d`. -/
private lemma exists_suzuki_elem_of_dvd_factor (m : ℕ) (hm : 1 ≤ m)
    {d : ℕ} (hd_gt : 1 < d)
    (hd : d ∣ 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1 ∨ d ∣ 2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) :
    ∃ g : suzukiGroup m, orderOf g = d := by
  classical
  set k : ℕ := 2 * m + 1
  set q : ℕ := 2 ^ k
  set r : ℕ := 2 ^ (m + 1)
  have hr_sq : r ^ 2 = 2 * q := by
    change (2 ^ (m + 1)) ^ 2 = 2 * 2 ^ (2 * m + 1)
    rw [← pow_mul, show (m + 1) * 2 = (2 * m + 1) + 1 from by omega, pow_succ']
  have hle_rq : r ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
  have hd_dvd_q2 : d ∣ q ^ 2 + 1 := by
    have hmul := suzuki_mul_eq m
    rcases hd with h | h
    · exact h.trans ⟨q - r + 1, hmul.symm⟩
    · exact h.trans ⟨q + r + 1, by rw [mul_comm]; exact hmul.symm⟩
  let K := GaloisField 2 k
  let L := AlgebraicClosure K
  let _ : CharP K 2 := inferInstance
  let _ : CharP L 2 :=
    ⟨fun x ↦ by
      rw [← map_natCast (algebraMap K L), ← map_zero (algebraMap K L),
        (algebraMap K L).injective.eq_iff]
      exact CharP.cast_eq_zero_iff K 2 x⟩
  have hnegL : ∀ x : L, -x = x := CharTwo.neg_eq
  have hd_ne0 : d ≠ 0 := by omega
  have hd_odd : Odd d := by
    have ⟨_, hop, hom⟩ := suzuki_orders_odd m
    rcases hd with h | h
    · exact hop.of_dvd_nat h
    · exact hom.of_dvd_nat h
  have hd_cast : (d : L) ≠ 0 := by
    intro h0
    have h2d : 2 ∣ d := (CharP.cast_eq_zero_iff L 2 d).mp h0
    obtain ⟨t, ht⟩ := hd_odd
    omega
  -- Obtain a primitive d-th root of unity in L via the cyclic subgroup rootsOfUnity d L
  have hdeg_d : (X ^ d - 1 : L[X]).natDegree = d := by
    have hlt : (1 : L[X]).natDegree < (X ^ d : L[X]).natDegree := by simp; omega
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans (by simp)
  have hne0_d : (X ^ d - 1 : L[X]) ≠ 0 := fun h0 ↦ by
    have : (X ^ d - 1 : L[X]).natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
    omega
  have hsep_d : (X ^ d - 1 : L[X]).Separable := by
    rw [Polynomial.Separable, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero]
    have hcop_X : IsCoprime (X ^ d - 1 : L[X]) X := by
      refine ⟨-1, X ^ (d - 1), ?_⟩
      calc (-1 : L[X]) * (X ^ d - 1) + X ^ (d - 1) * X
          = -X ^ d + 1 + X ^ d := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]; ring
        _ = 1 := by ring
    have hcop_C : IsCoprime (X ^ d - 1 : L[X]) (C (d : L)) :=
      ⟨0, C (d : L)⁻¹, by
        rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hd_cast, map_one]⟩
    exact hcop_C.mul_right (hcop_X.pow_right (n := d - 1))
  have hroots_card_d : (X ^ d - 1 : L[X]).roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep_d),
      (IsAlgClosed.splits _).natDegree_eq_card_roots.symm, hdeg_d]
  have : NeZero d := ⟨hd_ne0⟩
  let e : (rootsOfUnity d L) ≃ {x : L // x ∈ (X ^ d - 1 : L[X]).roots.toFinset} :=
    { toFun := fun u ↦ ⟨((u : Lˣ) : L), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0_d, Polynomial.IsRoot.def]
        have hL : (((u : Lˣ) : L)) ^ d = 1 := (mem_rootsOfUnity' d (u : Lˣ)).mp u.2
        simp [hL]⟩
      invFun := fun x ↦
        have hx : x.1 ^ d = 1 := by
          have h := x.2
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0_d, Polynomial.IsRoot.def] at h
          simpa [sub_eq_zero] using h
        have hne : x.1 ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hd_ne0] at hx; exact zero_ne_one hx
        ⟨Units.mk0 x.1 hne, (mem_rootsOfUnity' d (Units.mk0 x.1 hne)).mpr hx⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hfin_rou : Finite (rootsOfUnity d L) := Finite.of_equiv _ e.symm
  let _ : Fintype (rootsOfUnity d L) := Fintype.ofFinite _
  have hcard_rou : Fintype.card (rootsOfUnity d L) = d := by
    rw [Fintype.card_congr e, Fintype.card_coe, hroots_card_d]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := rootsOfUnity d L)
  have hu_ord : orderOf u = d := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, hcard_rou]
  set lam : L := ((u : Lˣ) : L)
  have hlam_ne0 : lam ≠ 0 := (u : Lˣ).ne_zero
  have hlam_ord : ∀ n : ℕ, lam ^ n = 1 ↔ d ∣ n := fun n ↦ by
    rw [← hu_ord, orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      exact Subtype.ext (Units.ext (by
        change (((u : Lˣ) : L)) ^ n = 1; exact h))
    · intro h
      have := congrArg (fun x : rootsOfUnity d L ↦ ((x : Lˣ) : L)) h
      simpa [lam] using this
  have hlam_q2 : lam ^ (q ^ 2) = lam⁻¹ := by
    have h1 : lam ^ (q ^ 2 + 1) = 1 := (hlam_ord _).mpr hd_dvd_q2
    rw [pow_succ] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hlam_inv_q2 : (lam⁻¹) ^ (q ^ 2) = lam := by
    rw [inv_pow, hlam_q2, inv_inv]
  -- Compute tL = lam + lam^q + lam⁻¹ + (lam⁻¹)^q
  set tL : L := lam + lam ^ q + lam⁻¹ + (lam⁻¹) ^ q
  have htL_fix : tL ^ q = tL := by
    have hpowq : ∀ a b : L, (a + b) ^ q = a ^ q + b ^ q := fun a b ↦
      add_pow_char_pow a b 2 k
    simp only [tL, hpowq, ← pow_mul, ← sq, hlam_q2, hlam_inv_q2]
    ring
  -- Key Suzuki identity: tL ^ r = (lam + lam⁻¹) * (lam ^ q + (lam⁻¹) ^ q)
  have hc2_eq : tL ^ r = (lam + lam⁻¹) * (lam ^ q + (lam⁻¹) ^ q) := by
    have hpowr : ∀ a b : L, (a + b) ^ r = a ^ r + b ^ r := fun a b ↦
      add_pow_char_pow a b 2 (m + 1)
    have hr_pair : lam ^ r + (lam⁻¹) ^ r = lam ^ (q + 1) + (lam⁻¹) ^ (q + 1) ∧
        (lam ^ q) ^ r + ((lam⁻¹) ^ q) ^ r = lam ^ (q - 1) + (lam⁻¹) ^ (q - 1) := by
      have hq_ge1 : 1 ≤ q := Nat.one_le_two_pow
      rcases hd with h | h
      · have h1 : lam ^ (q + r + 1) = 1 := (hlam_ord _).mpr h
        have hlam_r : lam ^ r = (lam⁻¹) ^ (q + 1) := by
          have : lam ^ r * lam ^ (q + 1) = 1 := by
            rw [← pow_add, show r + (q + 1) = q + r + 1 from by omega, h1]
          rw [inv_pow]; exact eq_inv_of_mul_eq_one_left this
        have hlam_ir : (lam⁻¹) ^ r = lam ^ (q + 1) := by
          rw [inv_pow, hlam_r, inv_pow, inv_inv]
        have hq_mul : lam ^ (q * r) = (lam⁻¹) ^ (q - 1) := by
          have h2 : lam ^ (q * (q + r + 1)) = 1 := by
            rw [mul_comm, pow_mul, h1, one_pow]
          have : lam ^ (q * r) * lam ^ (q - 1) = 1 := by
            have heq : q * (q + r + 1) = q * r + (q - 1) + (q ^ 2 + 1) := by
              zify [hq_ge1]; ring
            rw [heq, pow_add, (hlam_ord _).mpr hd_dvd_q2, mul_one, pow_add] at h2
            exact h2
          rw [inv_pow]; exact eq_inv_of_mul_eq_one_left this
        have hqi_mul : (lam⁻¹) ^ (q * r) = lam ^ (q - 1) := by
          rw [inv_pow, hq_mul, inv_pow, inv_inv]
        refine ⟨by rw [hlam_r, hlam_ir, add_comm], ?_⟩
        rw [← pow_mul, ← pow_mul, hq_mul, hqi_mul, add_comm]
      · have h1 : lam ^ (q - r + 1) = 1 := (hlam_ord _).mpr h
        have hlam_r : lam ^ r = lam ^ (q + 1) := by
          have h2 : lam ^ (q + 1) = lam ^ (q - r + 1) * lam ^ r := by
            rw [← pow_add]; congr 1; omega
          rw [h1, one_mul] at h2; exact h2.symm
        have hlam_ir : (lam⁻¹) ^ r = (lam⁻¹) ^ (q + 1) := by
          rw [inv_pow, hlam_r, inv_pow]
        have hq_mul : lam ^ (q * r) = lam ^ (q - 1) := by
          have h2 : lam ^ (q * (q - r + 1)) = 1 := by
            rw [mul_comm, pow_mul, h1, one_pow]
          have hmul_eq : lam ^ (q * (q - r + 1)) * lam ^ (q * r) = lam ^ (q - 1) := by
            have heq : q * (q - r + 1) + q * r = (q ^ 2 + 1) + (q - 1) := by
              zify [hle_rq, hq_ge1]; ring
            rw [← pow_add, heq, pow_add, (hlam_ord _).mpr hd_dvd_q2, one_mul]
          rw [h2, one_mul] at hmul_eq; exact hmul_eq
        have hqi_mul : (lam⁻¹) ^ (q * r) = (lam⁻¹) ^ (q - 1) := by
          rw [inv_pow, hq_mul, inv_pow]
        refine ⟨by rw [hlam_r, hlam_ir], ?_⟩
        rw [← pow_mul, ← pow_mul, hq_mul, hqi_mul]
    have hRHS : (lam + lam⁻¹) * (lam ^ q + (lam⁻¹) ^ q) =
        lam ^ (q + 1) + (lam⁻¹) ^ (q + 1) + (lam ^ (q - 1) + (lam⁻¹) ^ (q - 1)) := by
      have hq1 : lam * (lam⁻¹) ^ q = (lam⁻¹) ^ (q - 1) := by
        have hsplit : (lam⁻¹) ^ q = lam⁻¹ * (lam⁻¹) ^ (q - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
        rw [hsplit, ← mul_assoc, mul_inv_cancel₀ hlam_ne0, one_mul]
      have hq2 : lam⁻¹ * lam ^ q = lam ^ (q - 1) := by
        have hsplit : lam ^ q = lam * lam ^ (q - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
        rw [hsplit, ← mul_assoc, inv_mul_cancel₀ hlam_ne0, one_mul]
      have hq3 : lam * lam ^ q = lam ^ (q + 1) := by rw [← pow_succ']
      have hq4 : lam⁻¹ * (lam⁻¹) ^ q = (lam⁻¹) ^ (q + 1) := by rw [← pow_succ']
      calc (lam + lam⁻¹) * (lam ^ q + (lam⁻¹) ^ q)
          = lam * lam ^ q + lam * (lam⁻¹) ^ q + (lam⁻¹ * lam ^ q + lam⁻¹ * (lam⁻¹) ^ q) := by
              ring
        _ = lam ^ (q + 1) + (lam⁻¹) ^ (q - 1) + (lam ^ (q - 1) + (lam⁻¹) ^ (q + 1)) := by
              rw [hq3, hq1, hq2, hq4]
        _ = lam ^ (q + 1) + (lam⁻¹) ^ (q + 1) + (lam ^ (q - 1) + (lam⁻¹) ^ (q - 1)) := by
              ring
    rw [show tL = (lam + lam⁻¹) + (lam ^ q + (lam⁻¹) ^ q) from by simp only [tL]; ring,
      hpowr, hpowr, hpowr, hr_pair.1, hr_pair.2, hRHS]
  -- Descend tL to K = GaloisField 2 (2 * m + 1)
  obtain ⟨t, ht⟩ := exists_in_galoisField_of_pow_eq (by omega : 1 ≤ k) (dvd_refl k) L tL htL_fix
  set b : K := t ^ 2 ^ m
  have hbr : b ^ r = t := by
    change (t ^ 2 ^ m) ^ 2 ^ (m + 1) = t
    rw [← pow_mul, show 2 ^ m * 2 ^ (m + 1) = 2 ^ (2 * m + 1) from by
      rw [← pow_add]; congr 1; omega]
    let _ : Fintype K := Fintype.ofFinite _
    have hcardK : Fintype.card K = 2 ^ (2 * m + 1) :=
      Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 _ (by omega))
    rw [← hcardK, FiniteField.pow_card]
  have hb2 : b ^ 2 = t ^ r := by
    change (t ^ 2 ^ m) ^ 2 = t ^ 2 ^ (m + 1)
    rw [← pow_mul, ← pow_succ]
  -- Construct g = u(0, b) * w in suzukiGroup m
  let g : suzukiGroup m :=
    ⟨unipotent m 0 b * weyl m,
      mul_mem (unipotent_mem_suzukiGroup (n := m) 0 b) (weyl_mem_suzukiGroup (n := m))⟩
  let M : Matrix (Fin 4) (Fin 4) K := unipotentMatrix m 0 b * weylMatrix m
  let ML : Matrix (Fin 4) (Fin 4) L := (algebraMap K L).mapMatrix M
  have hcp_L : ML.charpoly =
      (X - C lam) * (X - C (lam ^ q)) * (X - C lam⁻¹) * (X - C ((lam⁻¹) ^ q)) := by
    rw [show ML = M.map (algebraMap K L) from rfl, Matrix.charpoly_map,
      charpoly_unipotent_zero_mul_weyl m b, hbr, hb2]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_one, map_pow]
    rw [ht, ← map_pow C tL r]
    have hprod1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne0
    have hprod2 : lam ^ q * (lam⁻¹) ^ q = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hlam_ne0, one_pow]
    have hLHS :
        (X - C lam) * (X - C (lam ^ q)) * (X - C lam⁻¹) * (X - C ((lam⁻¹) ^ q)) =
        (X ^ 2 + C (lam + lam⁻¹) * X + 1) * (X ^ 2 + C (lam ^ q + (lam⁻¹) ^ q) * X + 1) := by
      have f1 : (X - C lam) * (X - C lam⁻¹) = X ^ 2 + C (lam + lam⁻¹) * X + 1 := by
        simp only [sub_eq_add_neg, ← map_neg, hnegL]
        calc (X + C lam) * (X + C lam⁻¹)
            = X ^ 2 + (C lam + C lam⁻¹) * X + C lam * C lam⁻¹ := by ring
          _ = X ^ 2 + C (lam + lam⁻¹) * X + 1 := by
                rw [← map_add, ← map_mul, hprod1, map_one]
      have f2 : (X - C (lam ^ q)) * (X - C ((lam⁻¹) ^ q)) =
          X ^ 2 + C (lam ^ q + (lam⁻¹) ^ q) * X + 1 := by
        simp only [sub_eq_add_neg, ← map_neg, hnegL]
        calc (X + C (lam ^ q)) * (X + C ((lam⁻¹) ^ q))
            = X ^ 2 + (C (lam ^ q) + C ((lam⁻¹) ^ q)) * X + C (lam ^ q) * C ((lam⁻¹) ^ q) := by
                ring
          _ = X ^ 2 + C (lam ^ q + (lam⁻¹) ^ q) * X + 1 := by
                rw [← map_add, ← map_mul, hprod2, map_one]
      calc (X - C lam) * (X - C (lam ^ q)) * (X - C lam⁻¹) * (X - C ((lam⁻¹) ^ q))
          = ((X - C lam) * (X - C lam⁻¹)) * ((X - C (lam ^ q)) * (X - C ((lam⁻¹) ^ q))) := by
              ring
        _ = (X ^ 2 + C (lam + lam⁻¹) * X + 1) *
            (X ^ 2 + C (lam ^ q + (lam⁻¹) ^ q) * X + 1) := by rw [f1, f2]
    rw [← map_pow C lam q, ← map_pow C lam⁻¹ q, hLHS]
    set s1 : L := lam + lam⁻¹
    set s2 : L := lam ^ q + (lam⁻¹) ^ q
    have hts : s1 + s2 = tL := by simp only [s1, s2, tL]; ring
    have hcs : s1 * s2 = tL ^ r := hc2_eq.symm
    calc X ^ 4 + C tL * X ^ 3 + C (tL ^ r) * X ^ 2 + C tL * X + 1
        = X ^ 4 + C (s1 + s2) * X ^ 3 + C (s1 * s2) * X ^ 2 + C (s1 + s2) * X + 1 := by
            rw [hts, hcs]
      _ = X ^ 4 + (C s1 + C s2) * X ^ 3 + C s1 * C s2 * X ^ 2 +
          (X ^ 2 + X ^ 2) + (C s1 + C s2) * X + 1 := by
            simp only [map_add, map_mul, CharTwo.add_self_eq_zero, add_zero]
      _ = (X ^ 2 + C s1 * X + 1) * (X ^ 2 + C s2 * X + 1) := by ring
  -- Verify the 4 roots are pairwise distinct
  have hcop_q_sub : Nat.Coprime d (q - 1) := by
    obtain ⟨_, _, _, h0p, h0m, _⟩ := suzuki_four_coprime m
    rcases hd with h | h
    · exact (h0p.coprime_dvd_right h).symm
    · exact (h0m.coprime_dvd_right h).symm
  have hcop_q_add : Nat.Coprime d (q + 1) := by
    have hgcd : Nat.gcd (q ^ 2 + 1) (q + 1) ∣ 2 := by
      have hsub : q ^ 2 + 1 = 2 + (q - 1) * (q + 1) := by
        have hq_ge1 : 1 ≤ q := Nat.one_le_two_pow
        zify [hq_ge1]; ring
      rw [hsub, Nat.gcd_add_mul_right_left]
      exact dvd_refl _ |>.trans (Nat.gcd_dvd_left 2 (q + 1))
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd d (q + 1) ∣ 2 := (Nat.gcd_dvd_gcd_of_dvd_left _ hd_dvd_q2).trans hgcd
    have h2 : Nat.gcd d (q + 1) ∣ d := Nat.gcd_dvd_left _ _
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with hg1 | hg2
    · exact hg1
    · rw [hg2] at h2; obtain ⟨s, hs⟩ := hd_odd; omega
  have hne_1_q : lam ≠ lam ^ q := fun h ↦ by
    have h1 : lam ^ (q - 1) = 1 := by
      have : lam * lam ^ (q - 1) = lam * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, mul_one]; exact h.symm
      exact mul_left_cancel₀ hlam_ne0 this
    have hd1 : d ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl d) ((hlam_ord _).mp h1)
      rwa [Nat.coprime_iff_gcd_eq_one.mp hcop_q_sub] at this
    have := Nat.le_of_dvd (by decide) hd1; omega
  have hne_1_inv : lam ≠ lam⁻¹ := fun h ↦ by
    have h1 : lam ^ 2 = 1 := by
      rw [sq]
      calc lam * lam = lam * lam⁻¹ := by nth_rw 2 [h]
        _ = 1 := mul_inv_cancel₀ hlam_ne0
    have hd2 : d ∣ 2 := (hlam_ord _).mp h1
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
    · omega
    · rw [h2] at hd_odd; obtain ⟨s, hs⟩ := hd_odd; omega
  have hne_1_invq : lam ≠ (lam⁻¹) ^ q := fun h ↦ by
    have h1 : lam ^ (q + 1) = 1 := by
      have : lam * lam ^ q = 1 := by
        calc lam * lam ^ q = (lam⁻¹) ^ q * lam ^ q := by rw [← h]
          _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam_ne0, one_pow]
      rwa [← pow_succ'] at this
    have hd1 : d ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl d) ((hlam_ord _).mp h1)
      rwa [Nat.coprime_iff_gcd_eq_one.mp hcop_q_add] at this
    have := Nat.le_of_dvd (by decide) hd1; omega
  have hne_q_inv : lam ^ q ≠ lam⁻¹ := fun h ↦
    hne_1_invq (by
      calc lam = (lam⁻¹)⁻¹ := (inv_inv lam).symm
        _ = (lam ^ q)⁻¹ := by rw [h]
        _ = (lam⁻¹) ^ q := (inv_pow lam q).symm)
  have hne_q_invq : lam ^ q ≠ (lam⁻¹) ^ q := fun h ↦ by
    have := congrArg (· ^ q) (h : lam ^ q = (lam⁻¹) ^ q)
    simp only [← pow_mul, ← sq, hlam_q2, hlam_inv_q2] at this
    exact hne_1_inv this.symm
  have hne_inv_invq : lam⁻¹ ≠ (lam⁻¹) ^ q := fun h ↦
    hne_1_q (by have := congrArg Inv.inv h; simp only [inv_pow, inv_inv] at this; exact this)
  -- lam is an eigenvalue of ML, so ML^n = 1 ⇒ lam^n = 1 ⇒ d ∣ n
  have hex_eig : ∃ v : Fin 4 → L, v ≠ 0 ∧ ML.mulVec v = lam • v := by
    have hdet : (lam • (1 : Matrix (Fin 4) (Fin 4) L) - ML).det = 0 := by
      have heval : Polynomial.eval lam ML.charpoly = 0 := by rw [hcp_L]; simp
      have hchar_eval : Polynomial.eval lam ML.charpoly =
          (lam • (1 : Matrix (Fin 4) (Fin 4) L) - ML).det := by
        have hmap := RingHom.map_det (Polynomial.evalRingHom lam)
          (Matrix.charmatrix ML)
        change Polynomial.eval lam ML.charpoly = _ at hmap
        rw [hmap]
        congr 1; ext i j
        by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
      rw [← hchar_eval, heval]
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  have hroots_eq : ∀ n : ℕ, (ML ^ n = 1) ↔ d ∣ n := fun n ↦ by
    constructor
    · intro hn
      obtain ⟨v, hv_ne, hv_eig⟩ := hex_eig
      have hpow_eig : ∀ j : ℕ, (ML ^ j).mulVec v = lam ^ j • v := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul,
            ← pow_succ]
      have h1 : lam ^ n • v = (1 : L) • v := by
        rw [one_smul, ← hpow_eig n, hn, Matrix.one_mulVec]
      have hlam_n : lam ^ n = 1 := smul_left_injective L hv_ne h1
      exact (hlam_ord n).mp hlam_n
    · intro hdn
      have hcp_dvd : ML.charpoly ∣ (X ^ n - 1 : L[X]) := by
        rw [hcp_L]
        have hsub : ∀ μ : L, μ ^ n = 1 → (X - C μ : L[X]) ∣ (X ^ n - 1) := fun μ hμ ↦
          Polynomial.dvd_iff_isRoot.mpr (by simp [hμ])
        have hlam_n : lam ^ n = 1 := (hlam_ord n).mpr hdn
        have h1 := hsub lam hlam_n
        have h2 := hsub (lam ^ q) (by rw [← pow_mul, mul_comm, pow_mul, hlam_n, one_pow])
        have h3 := hsub lam⁻¹ (by rw [inv_pow, hlam_n, inv_one])
        have h4 := hsub ((lam⁻¹) ^ q) (by
          rw [← pow_mul, mul_comm, pow_mul, inv_pow, hlam_n, inv_one, one_pow])
        have hcop12 : IsCoprime (X - C lam) (X - C (lam ^ q)) :=
          Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne_1_q).isUnit
        have hcop3 : IsCoprime ((X - C lam) * (X - C (lam ^ q))) (X - C lam⁻¹) :=
          (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne_1_inv).isUnit).mul_left
            (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne_q_inv).isUnit)
        have hcop4 : IsCoprime ((X - C lam) * (X - C (lam ^ q)) * (X - C lam⁻¹))
            (X - C ((lam⁻¹) ^ q)) :=
          ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
              (sub_ne_zero.mpr hne_1_invq).isUnit).mul_left
            (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
              (sub_ne_zero.mpr hne_q_invq).isUnit)).mul_left
            (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne_inv_invq).isUnit)
        exact hcop4.mul_dvd (hcop3.mul_dvd (hcop12.mul_dvd h1 h2) h3) h4
      have hmin_dvd : minpoly L ML ∣ (X ^ n - 1 : L[X]) :=
        (Matrix.minpoly_dvd_charpoly ML).trans hcp_dvd
      have haev : Polynomial.aeval ML (X ^ n - 1 : L[X]) = 0 := by
        obtain ⟨s, hs⟩ := hmin_dvd
        rw [hs, map_mul, minpoly.aeval, zero_mul]
      simpa [sub_eq_zero] using haev
  have hg_pow_d : g ^ d = 1 := by
    apply Subtype.ext; apply Units.ext
    have hML : ML ^ d = 1 := (hroots_eq d).mpr (dvd_refl d)
    have hmap : (algebraMap K L).mapMatrix (M ^ d) = (algebraMap K L).mapMatrix 1 := by
      rw [map_pow, map_one]; exact hML
    have hMd : M ^ d = 1 := Matrix.ext fun i j ↦
      (algebraMap K L).injective (by
        have := congrFun (congrFun hmap i) j; simpa [RingHom.mapMatrix_apply] using this)
    simpa [g, M, Units.val_pow_eq_pow_val] using hMd
  refine ⟨g, orderOf_eq_of_pow_and_pow_div_prime hg_pow_d ?_⟩
  · intro p hp hpd hpow
    have hMn : M ^ (d / p) = 1 := by
      have := congrArg (fun x : suzukiGroup m ↦ (x.val : Matrix (Fin 4) (Fin 4) K)) hpow
      simpa [g, M, Units.val_pow_eq_pow_val] using this
    have hML : ML ^ (d / p) = 1 := by
      rw [show ML = (algebraMap K L).mapMatrix M from rfl, ← map_pow, hMn, map_one]
    have hd_dvd : d ∣ d / p := (hroots_eq (d / p)).mp hML
    have hle : d ≤ d / p := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos) hd_dvd
    have hlt : d / p < d := Nat.div_lt_self (by omega) hp.one_lt
    omega

/-- **Theorem 5.4 (`Sz(q)`, `q + r + 1` factor)**: for `m ≥ 1`, `Sz(2^(2m+1))` contains an element
of order `2^(2m+1) + 2^(m+1) + 1`. -/
theorem exists_orderOf_eq_suzuki_plus (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : suzukiGroup m, orderOf g = 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1 :=
  exists_suzuki_elem_of_dvd_factor m hm (by
    have hq : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
    have hr : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    omega) (Or.inl (dvd_refl _))

/-- **Theorem 5.4 (`Sz(q)`, `q - r + 1` factor)**: for `m ≥ 1`, `Sz(2^(2m+1))` contains an element
of order `2^(2m+1) - 2^(m+1) + 1`. -/
theorem exists_orderOf_eq_suzuki_minus (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : suzukiGroup m, orderOf g = 2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1 :=
  exists_suzuki_elem_of_dvd_factor m hm (by
    have hq : 8 ≤ 2 ^ (2 * m + 1) := calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hr : 2 ^ (m + 1) < 2 ^ (2 * m + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega) (Or.inr (dvd_refl _))

/-- **Theorem 5.4 (necessity direction)**: if `Sz(2^(2m+1))` (`m ≥ 1`) is a power-cograph group,
then `q - 1`, `q + r + 1`, and `q - r + 1` are each a prime power or product of two distinct
primes. -/
theorem isPCG_suzukiGroup_only_if (m : ℕ) (hm : 1 ≤ m) (hPCG : IsPCG (suzukiGroup m)) :
    (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime ∧
    (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime ∧
    (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime := by
  refine ⟨isPrimePowOrSemiprime_sub_one_of_isPCG_suzukiGroup m hPCG, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := exists_orderOf_eq_suzuki_plus m hm
    have : Finite (Subgroup.zpowers g) := inferInstance
    have hcyc : IsPCG (Subgroup.zpowers g) := hPCG.subgroup (Subgroup.zpowers g)
    have hcard : Nat.card (Subgroup.zpowers g) = 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1 := by
      rw [Nat.card_zpowers, hg]
    rw [← hcard]
    exact (Group.isCograph_powerGraph_of_isCyclic_iff (G := Subgroup.zpowers g)).mp
      (isPCG_iff.mp hcyc)
  · obtain ⟨g, hg⟩ := exists_orderOf_eq_suzuki_minus m hm
    have : Finite (Subgroup.zpowers g) := inferInstance
    have hcyc : IsPCG (Subgroup.zpowers g) := hPCG.subgroup (Subgroup.zpowers g)
    have hcard : Nat.card (Subgroup.zpowers g) = 2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1 := by
      rw [Nat.card_zpowers, hg]
    rw [← hcard]
    exact (Group.isCograph_powerGraph_of_isCyclic_iff (G := Subgroup.zpowers g)).mp
      (isPCG_iff.mp hcyc)

end Necessity

end Papers.arxiv_2106_14217
