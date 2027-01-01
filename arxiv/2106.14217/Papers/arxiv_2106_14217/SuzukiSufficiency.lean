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

public import Papers.arxiv_2106_14217.SuzukiFull
public import Papers.arxiv_2106_14217.SuzukiClass

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2106_14217.Minimal

/-!
# Theorem 5.4: Sufficiency and Full Characterization for `Sz(2^{2m+1})` (`arXiv:2106.14217` §5.1)

Completes **Theorem 5.4** of Cameron–Manna–Mehatari for the Suzuki groups
`Sz(q) = TauCeti.suzukiGroup m` (`q = 2^(2m+1)`, `r = 2^(m+1)`, `m ≥ 1`):
`Sz(q)` is a power-cograph group if and only if each of `q - 1`, `q + r + 1`, and `q - r + 1` is a
prime power or a product of two distinct primes.
-/

public section

namespace Papers.arxiv_2106_14217

open TauCeti TauCeti.Suzuki Polynomial Matrix

section Helpers

private lemma frob_pow_apply {R : Type*} [CommSemiring R] [CharP R 2] (n : ℕ) (a : R) :
    (frobenius R 2 ^ n) a = a ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show (frobenius R 2 ^ n * frobenius R 2) a =
      (frobenius R 2 ^ n) (frobenius R 2 a) from rfl,
      frobenius_def, map_pow, ih, ← pow_mul, pow_succ]

private lemma linearIndependent_of_eigenvectors {L : Type*} [Field L]
    (A : Matrix (Fin 4) (Fin 4) L) (ev : Fin 4 → L) (vs : Fin 4 → (Fin 4 → L))
    (hev_inj : Function.Injective ev)
    (hvs_ne : ∀ i : Fin 4, vs i ≠ 0)
    (hvs_eig : ∀ i : Fin 4, A.mulVec (vs i) = ev i • vs i) :
    LinearIndependent L vs := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hstep : ∀ (S : Finset (Fin 4)) (a : Fin 4 → L),
      (∑ i ∈ S, a i • vs i = 0) → ∀ i ∈ S, a i = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _ _ h; simp at h
    | insert x s hxs ih =>
      intro a hsum
      have happly : A.mulVec (∑ i ∈ insert x s, a i • vs i) -
          ev x • (∑ i ∈ insert x s, a i • vs i) = 0 := by
        rw [hsum, Matrix.mulVec_zero, smul_zero, sub_self]
      have hred : ∑ i ∈ s, ((ev i - ev x) * a i) • vs i = 0 := by
        have h0 := happly
        rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_insert hxs] at h0
        have hx0_term : A.mulVec (a x • vs x) - ev x • (a x • vs x) = 0 := by
          rw [Matrix.mulVec_smul, hvs_eig, smul_smul, smul_smul, ← sub_smul]
          simp [mul_comm]
        rw [hx0_term, zero_add] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_smul, hvs_eig, smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      have hs0 : ∀ i ∈ s, a i = 0 := fun i hi ↦ by
        have hmul : (ev i - ev x) * a i = 0 := ih (fun j ↦ (ev j - ev x) * a j) hred i hi
        exact (mul_eq_zero.mp hmul).resolve_left
          (sub_ne_zero.mpr (fun h ↦ hxs ((hev_inj h).symm ▸ hi)))
      have hx0 : a x = 0 := by
        rw [Finset.sum_insert hxs, Finset.sum_eq_zero (fun i hi ↦ by rw [hs0 i hi, zero_smul]),
          add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (hvs_ne x)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hx0
      · exact hs0 i his
  exact fun i ↦ hstep Finset.univ a ha i (Finset.mem_univ i)

private lemma exists_eigenvector_of_eval_charpoly_zero {L : Type*} [Field L]
    (A : Matrix (Fin 4) (Fin 4) L) (μ : L) (hev : Polynomial.eval μ A.charpoly = 0) :
    ∃ v : Fin 4 → L, v ≠ 0 ∧ A.mulVec v = μ • v := by
  have hdet : (μ • (1 : Matrix (Fin 4) (Fin 4) L) - A).det = 0 := by
    have hmap : Polynomial.eval μ A.charpoly =
        ((Matrix.charmatrix A).map (Polynomial.evalRingHom μ)).det :=
      RingHom.map_det (Polynomial.evalRingHom μ) (Matrix.charmatrix A)
    have hmat : (Matrix.charmatrix A).map (Polynomial.evalRingHom μ) =
        μ • (1 : Matrix (Fin 4) (Fin 4) L) - A := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    rw [← hmat, ← hmap, hev]
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
  exact hv_eq.symm

private lemma commute_conj {G : Type*} [Group G] (x : G) {a b : G} (h : Commute a b) :
    Commute (x⁻¹ * a * x) (x⁻¹ * b * x) := by
  change (x⁻¹ * a * x) * (x⁻¹ * b * x) = (x⁻¹ * b * x) * (x⁻¹ * a * x)
  calc (x⁻¹ * a * x) * (x⁻¹ * b * x) = x⁻¹ * (a * b) * x := by group
    _ = x⁻¹ * (b * a) * x := by rw [h.eq]
    _ = (x⁻¹ * b * x) * (x⁻¹ * a * x) := by group

private lemma orderOf_div_prime {G : Type*} [Group G] [Finite G] (y : G) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓy : ℓ ∣ orderOf y) :
    orderOf (y ^ (orderOf y / ℓ)) = ℓ := by
  have hpos : 0 < orderOf y / ℓ := Nat.div_pos (Nat.le_of_dvd (orderOf_pos y) hℓy) hℓ.pos
  rw [orderOf_pow_of_dvd hpos.ne' (Nat.div_dvd_of_dvd hℓy),
    Nat.div_div_self hℓy (orderOf_pos y).ne']

private lemma isUnit_det_of_symp_T {L : Type*} [Field L] {P : Matrix (Fin 4) (Fin 4) L}
    (hP : Pᵀ * JFin 2 L * P = JFin 2 L) :
    (-(JFin 2 L * Pᵀ * JFin 2 L)) * P = 1 ∧ IsUnit P.det := by
  have hmul : (-(JFin 2 L * Pᵀ * JFin 2 L)) * P = 1 := by
    calc (-(JFin 2 L * Pᵀ * JFin 2 L)) * P
        = -(JFin 2 L * (Pᵀ * JFin 2 L * P)) := by noncomm_ring
      _ = -(JFin 2 L * JFin 2 L) := by rw [hP]
      _ = 1 := by rw [JFin_mul_self, neg_neg]
  refine ⟨hmul, ?_⟩
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact isUnit_of_dvd_one ⟨_, by rw [mul_comm]; exact hd.symm⟩

private lemma charpoly_symplecticSpecialIsogeny_eq_diag {L : Type*} [Field L] [CharP L 2]
    {ML P : Matrix (Fin 4) (Fin 4) L} {ev : Fin 4 → L}
    (hMLsymp : ML * JFin 2 L * MLᵀ = JFin 2 L)
    (hPsymp : P * JFin 2 L * Pᵀ = JFin 2 L)
    (hPinv_symp : P⁻¹ * JFin 2 L * (P⁻¹)ᵀ = JFin 2 L)
    (hPunit : IsUnit P.det)
    (hP_diag : P⁻¹ * ML * P = Matrix.diagonal ev) :
    (Matrix.symplecticSpecialIsogeny ML).charpoly =
      (Matrix.diagonal fun i ↦ ev (specialIsogenyPair i).1 * ev (specialIsogenyPair i).2).charpoly
      := by
  have h1 : (P⁻¹ * ML) * JFin 2 L * (P⁻¹ * ML)ᵀ = JFin 2 L := by
    rw [Matrix.transpose_mul, show (P⁻¹ * ML) * JFin 2 L * (MLᵀ * (P⁻¹)ᵀ) =
      P⁻¹ * (ML * JFin 2 L * MLᵀ) * (P⁻¹)ᵀ from by simp only [Matrix.mul_assoc],
      hMLsymp, hPinv_symp]
  have hconj : Matrix.symplecticSpecialIsogeny P⁻¹ * Matrix.symplecticSpecialIsogeny ML *
      Matrix.symplecticSpecialIsogeny P =
      Matrix.diagonal (fun i ↦ ev (specialIsogenyPair i).1 * ev (specialIsogenyPair i).2) := by
    rw [← Matrix.symplecticSpecialIsogeny_mul hPinv_symp hMLsymp,
      ← Matrix.symplecticSpecialIsogeny_mul h1 hPsymp,
      hP_diag, Matrix.symplecticSpecialIsogeny_diagonal]
  have hinv_iso' : Matrix.symplecticSpecialIsogeny P * Matrix.symplecticSpecialIsogeny P⁻¹ = 1 := by
    rw [← Matrix.symplecticSpecialIsogeny_mul hPsymp hPinv_symp,
      Matrix.mul_nonsing_inv _ hPunit, Matrix.symplecticSpecialIsogeny_one]
  rw [← hconj, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hinv_iso',
    Matrix.mul_one]

private lemma suzuki_order_split_of_eval_zero {L : Type*} [Field L]
    {m d : ℕ} (hm : 1 ≤ m) {lam : L}
    (hlam_ne0 : lam ≠ 0) (hlam_ord_eq : orderOf lam = d)
    (hdvd_q2 : d ∣ (2 ^ (2 * m + 1)) ^ 2 + 1) (hd_odd : Odd d) (hd_gt : 1 < d)
    (hroot :
      lam ^ 2 ^ (m + 1) = lam * lam ^ 2 ^ (2 * m + 1) ∨
      lam ^ 2 ^ (m + 1) = lam * (lam⁻¹) ^ 2 ^ (2 * m + 1) ∨
      lam ^ 2 ^ (m + 1) = lam⁻¹ * (lam⁻¹) ^ 2 ^ (2 * m + 1) ∨
      lam ^ 2 ^ (m + 1) = lam ^ 2 ^ (2 * m + 1) * lam⁻¹) :
    d ∣ 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1 ∨ d ∣ 2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1 := by
  set k : ℕ := 2 * m + 1
  set q : ℕ := 2 ^ k
  set r : ℕ := 2 ^ (m + 1)
  have hq_ge1 : 1 ≤ q := Nat.one_le_two_pow
  have hle_rq : r ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
  have hr_sq : r ^ 2 = 2 * q := by
    change (2 ^ (m + 1)) ^ 2 = 2 * 2 ^ (2 * m + 1)
    rw [← pow_mul, show (m + 1) * 2 = (2 * m + 1) + 1 from by omega, pow_succ']
  have hq2_ge : r + 1 ≤ q := by
    have : 2 * r ≤ q := by
      change 2 * 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1)
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hbad_gcd : ∀ a : ℕ, (a = q - r - 1 ∨ a = q + r - 1) → Nat.Coprime d a := fun a ha ↦ by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g' := Nat.gcd d a
    have hg_d : g' ∣ d := Nat.gcd_dvd_left _ _
    have hg_q2 : g' ∣ q ^ 2 + 1 := hg_d.trans hdvd_q2
    have hg_odd : Odd g' := hd_odd.of_dvd_nat hg_d
    have hg_prod : g' ∣ (q - r - 1) * (q + r - 1) := by
      rcases ha with rfl | rfl
      · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
      · exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have hg_4q : g' ∣ 4 * q := by
      have h1le : 1 ≤ q - r := Nat.le_sub_of_add_le (by linarith [hq2_ge] : 1 + r ≤ q)
      have h1le' : 1 ≤ q + r := by linarith [hq_ge1]
      have hr_sq_Z : (r : ℤ) ^ 2 = 2 * (q : ℤ) := by exact_mod_cast hr_sq
      have heq : q ^ 2 + 1 = (q - r - 1) * (q + r - 1) + 4 * q := by
        zify
        rw [Nat.cast_sub h1le, Nat.cast_sub hle_rq, Nat.cast_sub h1le']
        push_cast; nlinarith [hr_sq_Z]
      rw [heq] at hg_q2; exact (Nat.dvd_add_right hg_prod).mp hg_q2
    have hcop_4q : Nat.Coprime g' (4 * q) := by
      have h2 : Nat.Coprime g' 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
          obtain ⟨s, hs⟩ := hg_odd; omega).symm
      have h4q : 4 * q = 2 ^ (k + 2) := by
        change 4 * 2 ^ k = 2 ^ (k + 2); rw [pow_add]; ring
      rw [h4q]; exact h2.pow_right (k + 2)
    exact Nat.dvd_one.mp (hcop_4q.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl g') hg_4q)
  rcases hroot with h0 | h1 | h2 | h3
  · right
    have h1' : lam ^ (q - r + 1) = 1 := by
      have : lam ^ r * lam ^ (q - r + 1) = lam ^ r * 1 := by
        rw [← pow_add, show r + (q - r + 1) = q + 1 from by omega, mul_one, pow_succ']
        exact h0.symm
      exact mul_left_cancel₀ (pow_ne_zero r hlam_ne0) this
    rw [← hlam_ord_eq]; exact orderOf_dvd_of_pow_eq_one h1'
  · exfalso
    have h1' : lam ^ (q + r - 1) = 1 := by
      have : lam ^ r * lam ^ q = lam := by
        calc lam ^ r * lam ^ q = lam * ((lam⁻¹) ^ q * lam ^ q) := by rw [h1]; ring
          _ = lam := by rw [← mul_pow, inv_mul_cancel₀ hlam_ne0, one_pow, mul_one]
      have : lam * lam ^ (q + r - 1) = lam * 1 := by
        have hr1 : 1 ≤ r := Nat.one_le_two_pow
        rw [← pow_succ', show q + r - 1 + 1 = r + q from by omega, mul_one, pow_add]; exact this
      exact mul_left_cancel₀ hlam_ne0 this
    have hd1 : d ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl d) (hlam_ord_eq ▸ orderOf_dvd_of_pow_eq_one h1')
      rwa [(hbad_gcd (q + r - 1) (Or.inr rfl)).gcd_eq_one] at this
    have := Nat.le_of_dvd (by decide) hd1; omega
  · left
    have h1' : lam ^ (q + r + 1) = 1 := by
      calc lam ^ (q + r + 1) = lam ^ r * (lam * lam ^ q) := by
            rw [show q + r + 1 = r + (1 + q) from by omega, pow_add, pow_add, pow_one]
        _ = (lam⁻¹ * lam) * ((lam⁻¹) ^ q * lam ^ q) := by rw [h2]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hlam_ne0, ← mul_pow, inv_mul_cancel₀ hlam_ne0,
            one_pow, one_mul]
    rw [← hlam_ord_eq]; exact orderOf_dvd_of_pow_eq_one h1'
  · exfalso
    have h1' : lam ^ (q - r - 1) = 1 := by
      have h2' : lam ^ r * lam = lam ^ q := by
        calc lam ^ r * lam = lam ^ q * (lam⁻¹ * lam) := by rw [h3]; ring
          _ = lam ^ q := by rw [inv_mul_cancel₀ hlam_ne0, mul_one]
      have : (lam ^ r * lam) * lam ^ (q - r - 1) = lam ^ r * lam * 1 := by
        rw [mul_one, mul_assoc, ← pow_succ', ← pow_add,
          show r + (q - r - 1 + 1) = q from by omega, h2']
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero r hlam_ne0) hlam_ne0) this
    have hd1 : d ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl d) (hlam_ord_eq ▸ orderOf_dvd_of_pow_eq_one h1')
      rwa [(hbad_gcd (q - r - 1) (Or.inl rfl)).gcd_eq_one] at this
    have := Nat.le_of_dvd (by decide) hd1; omega

private lemma isCyclic_centralizer_of_eig {m q : ℕ} {L : Type*}
    [Field L] [Algebra (GaloisField 2 (2 * m + 1)) L]
    {g : suzukiGroup m}
    {ev : Fin 4 → L} {lam : L} {u0 : Fin 4 → L} {fQ : L →+* L}
    (hev_def : ev = ![lam, lam ^ q, lam⁻¹, (lam⁻¹) ^ q])
    (hev_inj : Function.Injective ev)
    (hfQ_apply : ∀ x : L, fQ x = x ^ q)
    (hfQ_fix : ∀ a : GaloisField 2 (2 * m + 1),
      fQ (algebraMap (GaloisField 2 (2 * m + 1)) L a) =
        algebraMap (GaloisField 2 (2 * m + 1)) L a)
    (hlam_q2 : lam ^ (q ^ 2) = lam⁻¹)
    (hu0_ne : u0 ≠ 0)
    (hu0_eig : ((algebraMap (GaloisField 2 (2 * m + 1)) L).mapMatrix
      ((coordinateEquiv (GaloisField 2 (2 * m + 1)) g.val : GL (Fin 4) _) :
        Matrix (Fin 4) (Fin 4) _)).mulVec u0 = ev 0 • u0)
    (hu0_uniq : ∀ w : Fin 4 → L,
      ((algebraMap (GaloisField 2 (2 * m + 1)) L).mapMatrix
        ((coordinateEquiv (GaloisField 2 (2 * m + 1)) g.val : GL (Fin 4) _) :
          Matrix (Fin 4) (Fin 4) _)).mulVec w = ev 0 • w → ∃ c : L, w = c • u0) :
    IsCyclic (Subgroup.centralizer {g}) := by
  classical
  let K := GaloisField 2 (2 * m + 1)
  let M : Matrix (Fin 4) (Fin 4) K :=
    ((coordinateEquiv K g.val : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)
  let ML : Matrix (Fin 4) (Fin 4) L := (algebraMap K L).mapMatrix M
  let matL : Subgroup.centralizer {g} → Matrix (Fin 4) (Fin 4) L := fun y ↦
    (algebraMap K L).mapMatrix
      ((coordinateEquiv K y.1.val : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)
  have hmat_comm : ∀ y : Subgroup.centralizer {g}, matL y * ML = ML * matL y := fun y ↦ by
    have hc : (y.1.val * g.val : GL (Fin 4) K) = g.val * y.1.val :=
      congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp y.2).eq
    have hcoord : (coordinateEquiv K (y.1.val * g.val) : GL (Fin 4) K) =
        coordinateEquiv K (g.val * y.1.val) := congrArg (coordinateEquiv K) hc
    have hM := congrArg (fun x : GL (Fin 4) K ↦
      (algebraMap K L).mapMatrix (x : Matrix (Fin 4) (Fin 4) K)) hcoord
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul] at hM
    exact hM
  have hscalar : ∀ y : Subgroup.centralizer {g}, ∃ c : Lˣ, (matL y).mulVec u0 = (c : L) • u0 := by
    intro y
    have heig_y : ML.mulVec ((matL y).mulVec u0) = ev 0 • (matL y).mulVec u0 := by
      rw [Matrix.mulVec_mulVec, ← hmat_comm y, ← Matrix.mulVec_mulVec, hu0_eig, Matrix.mulVec_smul]
    obtain ⟨c, hc⟩ := hu0_uniq _ heig_y
    have hc_ne0 : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc
      have hinv : (matL y⁻¹).mulVec ((matL y).mulVec u0) = u0 := by
        rw [Matrix.mulVec_mulVec]
        have : matL y⁻¹ * matL y = 1 := by
          simp only [matL, ← map_mul]
          have : (coordinateEquiv K (y⁻¹.1.val * y.1.val) : GL (Fin 4) K) = 1 := by
            rw [show y⁻¹.1.val * y.1.val = 1 from by simp, map_one]
          rw [show ((coordinateEquiv K y⁻¹.1.val : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) *
              ((coordinateEquiv K y.1.val : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) =
            ((coordinateEquiv K (y⁻¹.1.val * y.1.val) : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)
            from by rw [map_mul, Units.val_mul]]
          rw [this, Units.val_one, map_one]
        rw [this, Matrix.one_mulVec]
      rw [hc, Matrix.mulVec_zero] at hinv
      exact hu0_ne hinv.symm
    exact ⟨Units.mk0 c hc_ne0, hc⟩
  let χ : Subgroup.centralizer {g} →* Lˣ :=
    { toFun := fun y ↦ (hscalar y).choose
      map_one' := Units.ext (smul_left_injective L hu0_ne (by
        set c1 : Lˣ := (hscalar 1).choose
        have hc1 : (matL 1).mulVec u0 = (c1 : L) • u0 := (hscalar 1).choose_spec
        have h1 : matL 1 = 1 := by simp [matL]
        rw [h1, Matrix.one_mulVec] at hc1
        exact hc1.symm.trans (one_smul L u0).symm))
      map_mul' := fun y₁ y₂ ↦ Units.ext (smul_left_injective L hu0_ne (by
        set c12 : Lˣ := (hscalar (y₁ * y₂)).choose
        set c1 : Lˣ := (hscalar y₁).choose
        set c2 : Lˣ := (hscalar y₂).choose
        have h12 : (matL (y₁ * y₂)).mulVec u0 = (c12 : L) • u0 := (hscalar (y₁ * y₂)).choose_spec
        have h1 : (matL y₁).mulVec u0 = (c1 : L) • u0 := (hscalar y₁).choose_spec
        have h2 : (matL y₂).mulVec u0 = (c2 : L) • u0 := (hscalar y₂).choose_spec
        have hm : matL (y₁ * y₂) = matL y₁ * matL y₂ := by
          change (algebraMap K L).mapMatrix
              ((coordinateEquiv K (y₁.1.val * y₂.1.val) : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)
            = matL y₁ * matL y₂
          rw [map_mul, Units.val_mul, map_mul]
        rw [hm, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h1, smul_smul] at h12
        rw [Units.val_mul, mul_comm]; exact h12.symm)) }
  have hχ_inj : Function.Injective χ := by
    intro y₁ y₂ h
    let y := y₁ * y₂⁻¹
    have h1 : χ y = 1 := by simp [y, map_mul, map_inv, h]
    have hy_fix : (matL y).mulVec u0 = u0 := by
      have hs := (hscalar y).choose_spec
      change (matL y).mulVec u0 = ((χ y : Lˣ) : L) • u0 at hs
      rw [h1, Units.val_one, one_smul] at hs; exact hs
    have hf_mat_mulVec : ∀ (A : Matrix (Fin 4) (Fin 4) K) (v : Fin 4 → L),
        fQ ∘ ((algebraMap K L).mapMatrix A).mulVec v =
          ((algebraMap K L).mapMatrix A).mulVec (fQ ∘ v) := fun A v ↦ by
      ext i; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hfQ_fix]
    let ws : Fin 4 → (Fin 4 → L) := ![u0, fQ ∘ u0, fQ ∘ (fQ ∘ u0), fQ ∘ (fQ ∘ (fQ ∘ u0))]
    have hML_w : ∀ j : Fin 4, ML.mulVec (ws j) = ev j • ws j := by
      have hstep : ∀ (v : Fin 4 → L) (μ : L), ML.mulVec v = μ • v →
          ML.mulVec (fQ ∘ v) = μ ^ q • (fQ ∘ v) := fun v μ hv ↦ by
        have := hf_mat_mulVec M v
        change fQ ∘ ML.mulVec v = ML.mulVec (fQ ∘ v) at this
        rw [← this, hv]; ext i; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
          hfQ_apply, mul_pow]
      have hu0_eig' : ML.mulVec u0 = lam • u0 := by rwa [hev_def] at hu0_eig
      have h1' : ML.mulVec (fQ ∘ u0) = lam ^ q • (fQ ∘ u0) := hstep u0 lam hu0_eig'
      have h2' : ML.mulVec (fQ ∘ (fQ ∘ u0)) = lam⁻¹ • (fQ ∘ (fQ ∘ u0)) := by
        have := hstep (fQ ∘ u0) (lam ^ q) h1'
        rwa [← pow_mul, ← sq, hlam_q2] at this
      have h3' : ML.mulVec (fQ ∘ (fQ ∘ (fQ ∘ u0))) = (lam⁻¹) ^ q • (fQ ∘ (fQ ∘ (fQ ∘ u0))) :=
        hstep _ lam⁻¹ h2'
      intro j; rw [hev_def]; fin_cases j <;> assumption
    have hw_ne : ∀ j : Fin 4, ws j ≠ 0 := by
      have hstep : ∀ v : Fin 4 → L, v ≠ 0 → fQ ∘ v ≠ 0 := fun v hv h0 ↦ hv (funext fun i ↦
        (map_eq_zero_iff fQ fQ.injective).mp (congrFun h0 i))
      intro j; fin_cases j
      · exact hu0_ne
      · exact hstep u0 hu0_ne
      · exact hstep _ (hstep u0 hu0_ne)
      · exact hstep _ (hstep _ (hstep u0 hu0_ne))
    have hw_li : LinearIndependent L ws :=
      linearIndependent_of_eigenvectors ML ev ws hev_inj hw_ne hML_w
    have hy_w : ∀ j : Fin 4, (matL y).mulVec (ws j) = ws j := by
      have hstep : ∀ v : Fin 4 → L, (matL y).mulVec v = v → (matL y).mulVec (fQ ∘ v) = fQ ∘ v :=
        fun v hv ↦ by
          have := hf_mat_mulVec
            ((coordinateEquiv K y.1.val : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) v
          change fQ ∘ (matL y).mulVec v = (matL y).mulVec (fQ ∘ v) at this
          rw [← this, hv]
      intro j; fin_cases j
      · exact hy_fix
      · exact hstep u0 hy_fix
      · exact hstep _ (hstep u0 hy_fix)
      · exact hstep _ (hstep _ (hstep u0 hy_fix))
    let bW : Module.Basis (Fin 4) L (Fin 4 → L) :=
      basisOfLinearIndependentOfCardEqFinrank hw_li (by simp)
    have hmat_one : matL y = 1 := by
      apply Matrix.toLin'.injective
      apply bW.ext; intro j
      have hbj : bW j = ws j := by simp [bW, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hbj, Matrix.toLin'_apply, Matrix.toLin'_apply, hy_w, Matrix.one_mulVec]
    have hM_one : ((coordinateEquiv K y.1.val : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) = 1 :=
      Matrix.ext fun i j ↦ (algebraMap K L).injective (by
        have := congrFun (congrFun hmat_one i) j
        simpa [matL, RingHom.mapMatrix_apply, Matrix.one_apply] using this)
    have hy_u : (coordinateEquiv K y.1.val : GL (Fin 4) K) = 1 := Units.ext hM_one
    exact eq_of_mul_inv_eq_one (Subtype.ext (Subtype.ext
      ((coordinateEquiv K).injective (hy_u.trans (map_one _).symm))))
  let _ : Fintype (Subgroup.centralizer {g}) := Fintype.ofFinite _
  refine isCyclic_of_card_pow_eq_one_le fun n hn ↦ ?_
  have hdeg : (X ^ n - 1 : L[X]).natDegree = n := by
    have hlt : (1 : L[X]).natDegree < (X ^ n : L[X]).natDegree := by simp; omega
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans (by simp)
  have hne0 : (X ^ n - 1 : L[X]) ≠ 0 := fun h0 ↦ by
    have : (X ^ n - 1 : L[X]).natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
    omega
  have hsub : (Finset.univ.filter fun y : Subgroup.centralizer {g} ↦ y ^ n = 1).image
      (fun y ↦ ((χ y : Lˣ) : L)) ⊆ (X ^ n - 1 : L[X]).roots.toFinset := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hyn : y ^ n = 1 := (Finset.mem_filter.mp hy).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
    simp only [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    have := congrArg (fun u : Lˣ ↦ (u : L)) (show χ y ^ n = 1 by rw [← map_pow, hyn, map_one])
    simpa using this
  calc (Finset.univ.filter fun y : Subgroup.centralizer {g} ↦ y ^ n = 1).card
      = ((Finset.univ.filter fun y : Subgroup.centralizer {g} ↦ y ^ n = 1).image
          (fun y ↦ ((χ y : Lˣ) : L))).card :=
        (Finset.card_image_of_injective _ (Units.val_injective.comp hχ_inj)).symm
    _ ≤ (X ^ n - 1 : L[X]).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (X ^ n - 1 : L[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ n - 1 : L[X]).natDegree := Polynomial.card_roots' _
    _ = n := hdeg

end Helpers

section Class3

/-- For any non-identity `g ∈ suzukiGroup m` with `orderOf g ∣ q² + 1`, its centralizer is cyclic
and `orderOf g` divides either `q + r + 1` or `q - r + 1`. -/
private lemma suzuki_class3_structure (m : ℕ) (hm : 1 ≤ m)
    {g : suzukiGroup m} (hg1 : g ≠ 1) (hdvd_q2 : orderOf g ∣ (2 ^ (2 * m + 1)) ^ 2 + 1) :
    IsCyclic (Subgroup.centralizer {g}) ∧
    (orderOf g ∣ 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1 ∨
      orderOf g ∣ 2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) := by
  classical
  set k : ℕ := 2 * m + 1
  set q : ℕ := 2 ^ k
  set r : ℕ := 2 ^ (m + 1)
  set d : ℕ := orderOf g
  have hd_gt : 1 < d := by
    have h0 : 0 < d := orderOf_pos g
    have h1 : d ≠ 1 := fun h ↦ hg1 (orderOf_eq_one_iff.mp h)
    omega
  have hd_odd : Odd d := by
    have hq_even : Even (q ^ 2) :=
      Even.pow_of_ne_zero ⟨2 ^ (2 * m), by change 2 ^ (2 * m + 1) = _; rw [pow_succ']; ring⟩
        (by decide)
    exact (hq_even.add_one).of_dvd_nat hdvd_q2
  have hcop_q_sub : Nat.Coprime d (q - 1) := by
    obtain ⟨_, _, _, h0p, h0m, _⟩ := suzuki_four_coprime m
    have hcop_q2 : Nat.Coprime (q - 1) (q ^ 2 + 1) := by
      rw [← suzuki_mul_eq m]; exact h0p.mul_right h0m
    exact (hcop_q2.coprime_dvd_right hdvd_q2).symm
  have hcop_q_add : Nat.Coprime d (q + 1) := by
    have hq_ge1 : 1 ≤ q := Nat.one_le_two_pow
    have hgcd : Nat.gcd (q ^ 2 + 1) (q + 1) ∣ 2 := by
      have hsub : q ^ 2 + 1 = 2 + (q - 1) * (q + 1) := by zify [hq_ge1]; ring
      rw [hsub, Nat.gcd_add_mul_right_left]
      exact Nat.gcd_dvd_left 2 (q + 1)
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd d (q + 1) ∣ 2 := (Nat.gcd_dvd_gcd_of_dvd_left _ hdvd_q2).trans hgcd
    have h2 : Nat.gcd d (q + 1) ∣ d := Nat.gcd_dvd_left _ _
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with hg1' | hg2'
    · exact hg1'
    · rw [hg2'] at h2; obtain ⟨s, hs⟩ := hd_odd; omega
  let K := GaloisField 2 k
  let L := AlgebraicClosure K
  let _ : CharP K 2 := inferInstance
  let instCharL : CharP L 2 :=
    ⟨fun x ↦ by
      rw [← map_natCast (algebraMap K L), ← map_zero (algebraMap K L),
        (algebraMap K L).injective.eq_iff]
      exact CharP.cast_eq_zero_iff K 2 x⟩
  let _ : Fintype K := Fintype.ofFinite _
  have hcardK : Fintype.card K = q :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 k (by omega))
  let M : Matrix (Fin 4) (Fin 4) K :=
    ((coordinateEquiv K g.val : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K)
  let ML : Matrix (Fin 4) (Fin 4) L := (algebraMap K L).mapMatrix M
  have hM_ord : ∀ n : ℕ, M ^ n = 1 ↔ d ∣ n := fun n ↦ by
    constructor
    · intro h
      have hval : ((coordinateEquiv K g.val ^ n : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) =
            ((1 : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) := by
        rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h
      have hgl : (coordinateEquiv K (g ^ n).val : GL (Fin 4) K) = coordinateEquiv K 1 := by
        rw [show (g ^ n).val = g.val ^ n from rfl, map_pow, map_one]
        exact Units.ext hval
      exact orderOf_dvd_of_pow_eq_one (Subtype.ext ((coordinateEquiv K).injective hgl))
    · intro h
      have hg_n : g ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      have h1 : (coordinateEquiv K (g ^ n).val : GL (Fin 4) K) = 1 := by
        rw [hg_n]; exact map_one _
      have h2 := congrArg (fun u : GL (Fin 4) K ↦ (u : Matrix (Fin 4) (Fin 4) K)) h1
      rw [show (g ^ n).val = g.val ^ n from rfl, map_pow, Units.val_pow_eq_pow_val] at h2
      exact h2
  have hML_d : ML ^ d = 1 := by
    rw [show ML = (algebraMap K L).mapMatrix M from rfl, ← map_pow, (hM_ord d).mpr (dvd_refl d),
      map_one]
  have hdeg_cp : ML.charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hroots_card : ML.charpoly.roots.card = 4 := by
    rw [← (IsAlgClosed.splits ML.charpoly).natDegree_eq_card_roots, hdeg_cp]
  have hroot_pow_d : ∀ μ : L, μ ∈ ML.charpoly.roots → μ ^ d = 1 := fun μ hμ ↦ by
    have hev : Polynomial.eval μ ML.charpoly = 0 :=
      (Polynomial.mem_roots (Matrix.charpoly_monic ML).ne_zero).mp hμ
    obtain ⟨v, hv_ne, heig⟩ := exists_eigenvector_of_eval_charpoly_zero ML μ hev
    have hpow : ∀ j : ℕ, (ML ^ j).mulVec v = μ ^ j • v := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, ← pow_succ]
    have h1 : μ ^ d • v = (1 : L) • v := by
      rw [one_smul, ← hpow d, hML_d, Matrix.one_mulVec]
    exact smul_left_injective L hv_ne h1
  let fQ : L →+* L := frobenius L 2 ^ k
  have hfQ_apply : ∀ x : L, fQ x = x ^ q := fun x ↦ frob_pow_apply k x
  have hfQ_fix : ∀ a : K, fQ (algebraMap K L a) = algebraMap K L a := fun a ↦ by
    rw [hfQ_apply, ← map_pow, ← hcardK, FiniteField.pow_card]
  have hroot_frob : ∀ μ : L, μ ∈ ML.charpoly.roots → μ ^ q ∈ ML.charpoly.roots := fun μ hμ ↦ by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic ML).ne_zero, Polynomial.IsRoot.def] at hμ ⊢
    have hcp_map : ML.charpoly = M.charpoly.map (algebraMap K L) := by
      rw [show ML = M.map (algebraMap K L) from rfl, Matrix.charpoly_map]
    rw [hcp_map, Polynomial.eval_map] at hμ ⊢
    have heval : fQ (Polynomial.eval₂ (algebraMap K L) μ M.charpoly) =
        Polynomial.eval₂ (algebraMap K L) (μ ^ q) M.charpoly := by
      rw [Polynomial.hom_eval₂, hfQ_apply]
      congr 1; ext a; exact hfQ_fix a
    rw [← heval, hμ, map_zero]
  have hex_ne1 : ∃ lam : L, lam ∈ ML.charpoly.roots ∧ lam ≠ 1 := by
    by_contra hall
    push Not at hall
    have hcp_eq : ML.charpoly = (X - 1 : L[X]) ^ 4 := by
      have hsp := (IsAlgClosed.splits ML.charpoly).eq_prod_roots
      rw [(Matrix.charpoly_monic ML).leadingCoeff, map_one, one_mul] at hsp
      rw [hsp]
      have hprod : (ML.charpoly.roots.map fun a ↦ X - C a) =
          Multiset.replicate 4 (X - 1 : L[X]) := by
        refine Multiset.eq_replicate.mpr ⟨by simp [hroots_card], fun p hp ↦ ?_⟩
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
        rw [hall a ha, map_one]
      rw [hprod, Multiset.prod_replicate]
    have hpow4 : (X - 1 : L[X]) ^ 4 = X ^ 4 - 1 := by
      have h2 : (2 : L[X]) = 0 := by
        rw [show (2 : L[X]) = 1 + 1 from one_add_one_eq_two.symm]
        exact CharTwo.add_self_eq_zero 1
      have h4 : (4 : L[X]) = 0 := by
        rw [show (4 : L[X]) = 2 + 2 from by norm_num, h2, add_zero]
      have h6 : (6 : L[X]) = 0 := by
        rw [show (6 : L[X]) = 2 + 2 + 2 from by norm_num, h2, add_zero, add_zero]
      calc (X - 1 : L[X]) ^ 4
          = X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1 := by ring
        _ = X ^ 4 + 1 := by rw [h4, h6]; ring
        _ = X ^ 4 - 1 := by
              rw [sub_eq_add_neg, show (-1 : L[X]) = 1 from by
                have : (1 : L[X]) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
                exact (eq_neg_of_add_eq_zero_left this).symm]
    have haev : Polynomial.aeval ML (X ^ 4 - 1 : L[X]) = 0 := by
      rw [← hpow4, ← hcp_eq, Matrix.aeval_self_charpoly]
    have hML4 : ML ^ 4 = 1 := by simpa [sub_eq_zero] using haev
    have hM4 : M ^ 4 = 1 := by
      have hmap : (algebraMap K L).mapMatrix (M ^ 4) = (algebraMap K L).mapMatrix 1 := by
        rw [map_pow, map_one]; exact hML4
      exact Matrix.ext fun i j ↦ (algebraMap K L).injective (by
        have := congrFun (congrFun hmap i) j
        simpa [RingHom.mapMatrix_apply] using this)
    have hd4 : d ∣ 4 := (hM_ord 4).mp hM4
    have hcop4 : Nat.Coprime d 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 from by decide]
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
        obtain ⟨s, hs⟩ := hd_odd; rw [hs] at h2; omega).symm).pow_right 2
    have hd1 : d ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl d) hd4; rwa [hcop4.gcd_eq_one] at this
    have hq_ge : 2 ≤ q := Nat.le_self_pow (by omega) 2
    have := Nat.le_of_dvd (by decide) hd1; omega
  obtain ⟨lam, hlam_root, hlam_ne1⟩ := hex_ne1
  have hlam_d : lam ^ d = 1 := hroot_pow_d lam hlam_root
  have hlam_ne0 : lam ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at hlam_d; exact zero_ne_one hlam_d
  have hlam_q2 : lam ^ (q ^ 2) = lam⁻¹ := by
    have h1 : lam ^ (q ^ 2 + 1) = 1 := by
      obtain ⟨t, ht⟩ := hdvd_q2; rw [ht, pow_mul, hlam_d, one_pow]
    rw [pow_succ] at h1; exact eq_inv_of_mul_eq_one_left h1
  have hne_0_1 : lam ≠ lam ^ q := fun h ↦ by
    have h1 : lam ^ (q - 1) = 1 := by
      have : lam * lam ^ (q - 1) = lam * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, mul_one]; exact h.symm
      exact mul_left_cancel₀ hlam_ne0 this
    have hd_sub : orderOf lam ∣ Nat.gcd d (q - 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hlam_d) (orderOf_dvd_of_pow_eq_one h1)
    rw [hcop_q_sub.gcd_eq_one] at hd_sub
    exact hlam_ne1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd_sub))
  have hne_0_2 : lam ≠ lam⁻¹ := fun h ↦ by
    have h1 : lam ^ 2 = 1 := by
      rw [sq]; calc lam * lam = lam * lam⁻¹ := by nth_rw 2 [h]
        _ = 1 := mul_inv_cancel₀ hlam_ne0
    have hcop2 : Nat.Coprime d 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
        obtain ⟨s, hs⟩ := hd_odd; rw [hs] at h2; omega).symm
    have hd_sub : orderOf lam ∣ Nat.gcd d 2 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hlam_d) (orderOf_dvd_of_pow_eq_one h1)
    rw [hcop2.gcd_eq_one] at hd_sub
    exact hlam_ne1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd_sub))
  have hne_0_3 : lam ≠ (lam⁻¹) ^ q := fun h ↦ by
    have h1 : lam ^ (q + 1) = 1 := by
      have : lam * lam ^ q = 1 := by
        calc lam * lam ^ q = (lam⁻¹) ^ q * lam ^ q := by rw [← h]
          _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam_ne0, one_pow]
      rwa [← pow_succ'] at this
    have hd_sub : orderOf lam ∣ Nat.gcd d (q + 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hlam_d) (orderOf_dvd_of_pow_eq_one h1)
    rw [hcop_q_add.gcd_eq_one] at hd_sub
    exact hlam_ne1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd_sub))
  have hne_1_2 : lam ^ q ≠ lam⁻¹ := fun h ↦
    hne_0_3 (by
      calc lam = (lam⁻¹)⁻¹ := (inv_inv lam).symm
        _ = (lam ^ q)⁻¹ := by rw [h]
        _ = (lam⁻¹) ^ q := (inv_pow lam q).symm)
  have hne_1_3 : lam ^ q ≠ (lam⁻¹) ^ q := fun h ↦ by
    have := congrArg (· ^ q) h
    simp only [← pow_mul, ← sq, hlam_q2, inv_pow, inv_inv] at this
    exact hne_0_2 this.symm
  have hne_2_3 : lam⁻¹ ≠ (lam⁻¹) ^ q := fun h ↦
    hne_0_1 (by have := congrArg Inv.inv h; simp only [inv_pow, inv_inv] at this; exact this)
  let ev : Fin 4 → L := ![lam, lam ^ q, lam⁻¹, (lam⁻¹) ^ q]
  have hev_inj : Function.Injective ev := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ev] at hij
    · rfl
    · exact absurd hij hne_0_1
    · exact absurd hij hne_0_2
    · exact absurd hij hne_0_3
    · exact absurd hij.symm hne_0_1
    · rfl
    · exact absurd hij hne_1_2
    · exact absurd hij hne_1_3
    · exact absurd hij.symm hne_0_2
    · exact absurd hij.symm hne_1_2
    · rfl
    · exact absurd hij hne_2_3
    · exact absurd hij.symm hne_0_3
    · exact absurd hij.symm hne_1_3
    · exact absurd hij.symm hne_2_3
    · rfl
  have hev_roots : ∀ i : Fin 4, ev i ∈ ML.charpoly.roots := by
    intro i
    have h1 := hroot_frob lam hlam_root
    have h2 := hroot_frob (lam ^ q) h1
    have h2' : lam⁻¹ ∈ ML.charpoly.roots := by
      rwa [← pow_mul, ← sq, hlam_q2] at h2
    have h3 := hroot_frob lam⁻¹ h2'
    fin_cases i <;> simp only [ev]
    · exact hlam_root
    · exact h1
    · exact h2'
    · exact h3
  have hcp_split : ML.charpoly =
      (X - C (ev 0)) * (X - C (ev 1)) * (X - C (ev 2)) * (X - C (ev 3)) := by
    have hS_sub : (Finset.univ.image ev) ⊆ ML.charpoly.roots.toFinset := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr (hev_roots i)
    have hS_card : (Finset.univ.image ev).card = 4 := by
      rw [Finset.card_image_of_injective _ hev_inj, Finset.card_univ, Fintype.card_fin]
    have hle : ML.charpoly.roots.toFinset.card ≤ 4 :=
      (Multiset.toFinset_card_le _).trans_eq hroots_card
    have hEq_set : (Finset.univ.image ev) = ML.charpoly.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hnodup : ML.charpoly.roots.Nodup := by
      rw [← Multiset.toFinset_card_eq_card_iff_nodup, ← hEq_set, hS_card, hroots_card]
    have hEq_ms : ML.charpoly.roots = (Finset.univ.image ev).val := by
      rw [hEq_set, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    have hsp := (IsAlgClosed.splits ML.charpoly).eq_prod_roots
    rw [(Matrix.charpoly_monic ML).leadingCoeff, map_one, one_mul, hEq_ms] at hsp
    have hprod_eq : ((Finset.univ.image ev).val.map fun a ↦ X - C a).prod =
        ∏ x ∈ Finset.univ.image ev, (X - C x) := rfl
    rw [hsp, hprod_eq, Finset.prod_image (fun i _ j _ h ↦ hev_inj h), Fin.prod_univ_four]
  have hlam_ord_eq : orderOf lam = d := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hlam_d) ?_
    set n := orderOf lam
    have hlam_n : lam ^ n = 1 := pow_orderOf_eq_one lam
    have hcp_dvd : ML.charpoly ∣ (X ^ n - 1 : L[X]) := by
      rw [hcp_split]
      have hsub : ∀ i : Fin 4, (X - C (ev i) : L[X]) ∣ (X ^ n - 1) := fun i ↦
        Polynomial.dvd_iff_isRoot.mpr (by
          rw [Polynomial.IsRoot.def]
          simp only [eval_sub, eval_pow, eval_X, eval_one]
          fin_cases i
          · change lam ^ n - 1 = 0; rw [hlam_n, sub_self]
          · change (lam ^ q) ^ n - 1 = 0
            rw [← pow_mul, mul_comm, pow_mul, hlam_n, one_pow, sub_self]
          · change (lam⁻¹) ^ n - 1 = 0; rw [inv_pow, hlam_n, inv_one, sub_self]
          · change ((lam⁻¹) ^ q) ^ n - 1 = 0
            rw [← pow_mul, mul_comm, pow_mul, inv_pow, hlam_n, inv_one, one_pow, sub_self])
      have hcop : ∀ i j : Fin 4, i ≠ j → IsCoprime (X - C (ev i)) (X - C (ev j)) :=
        fun i j hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.mpr (fun h ↦ hij (hev_inj h))).isUnit
      exact (((hcop 0 3 (by decide)).mul_left (hcop 1 3 (by decide))).mul_left
        (hcop 2 3 (by decide))).mul_dvd
        (((hcop 0 2 (by decide)).mul_left (hcop 1 2 (by decide))).mul_dvd
          ((hcop 0 1 (by decide)).mul_dvd (hsub 0) (hsub 1)) (hsub 2)) (hsub 3)
    have hmin_dvd : minpoly L ML ∣ (X ^ n - 1 : L[X]) :=
      (Matrix.minpoly_dvd_charpoly ML).trans hcp_dvd
    have haev : Polynomial.aeval ML (X ^ n - 1 : L[X]) = 0 := by
      obtain ⟨s, hs⟩ := hmin_dvd; rw [hs, map_mul, minpoly.aeval, zero_mul]
    have hMLn : ML ^ n = 1 := by simpa [sub_eq_zero] using haev
    have hMn : M ^ n = 1 := by
      have hmap : (algebraMap K L).mapMatrix (M ^ n) = (algebraMap K L).mapMatrix 1 := by
        rw [map_pow, map_one]; exact hMLn
      exact Matrix.ext fun i j ↦ (algebraMap K L).injective (by
        have := congrFun (congrFun hmap i) j
        simpa [RingHom.mapMatrix_apply] using this)
    exact (hM_ord n).mp hMn
  -- Obtain eigenvectors for all 4 eigenvalues.
  have hex_eig : ∀ i : Fin 4, ∃ v : Fin 4 → L, v ≠ 0 ∧ ML.mulVec v = ev i • v := fun i ↦
    exists_eigenvector_of_eval_charpoly_zero ML (ev i) (by rw [hcp_split]; fin_cases i <;> simp)
  obtain ⟨u0, hu0_ne, hu0_eig⟩ := hex_eig 0
  obtain ⟨u1, hu1_ne, hu1_eig⟩ := hex_eig 1
  obtain ⟨u2, hu2_ne, hu2_eig⟩ := hex_eig 2
  obtain ⟨u3, hu3_ne, hu3_eig⟩ := hex_eig 3
  let us : Fin 4 → (Fin 4 → L) := ![u0, u1, u2, u3]
  have hus_ne : ∀ i : Fin 4, us i ≠ 0 := by intro i; fin_cases i <;> assumption
  have hus_eig : ∀ i : Fin 4, ML.mulVec (us i) = ev i • us i := by
    intro i; fin_cases i <;> assumption
  have hus_li : LinearIndependent L us :=
    linearIndependent_of_eigenvectors ML ev us hev_inj hus_ne hus_eig
  let bU : Module.Basis (Fin 4) L (Fin 4 → L) :=
    basisOfLinearIndependentOfCardEqFinrank hus_li (by simp)
  have hbU_apply : ∀ j : Fin 4, bU j = us j := fun j ↦ by
    simp [bU, coe_basisOfLinearIndependentOfCardEqFinrank]
  -- Part A: C_G(g) is cyclic via the 1D ev 0-eigenspace and Frobenius conjugates of u0.
  have hu0_uniq : ∀ w : Fin 4 → L, ML.mulVec w = ev 0 • w → ∃ c : L, w = c • u0 := by
    intro w hw
    have hw_exp : w = ∑ i : Fin 4, bU.repr w i • us i := by
      simpa [hbU_apply] using (bU.sum_repr w).symm
    have hdiff : ∑ i : Fin 4, ((ev i - ev 0) * bU.repr w i) • us i = 0 := by
      have h0 : ML.mulVec w - ev 0 • w = 0 := by rw [hw, sub_self]
      rw [hw_exp, Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hus_eig, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
    have hc0 : ∀ i : Fin 4, i ≠ 0 → bU.repr w i = 0 := fun i hi ↦
      (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hus_li) _ hdiff i)).resolve_left
        (sub_ne_zero.mpr (fun h ↦ hi (hev_inj h)))
    have hbu0 : bU.repr u0 0 = 1 := by
      have : bU 0 = u0 := hbU_apply 0
      rw [← this, bU.repr_self]; simp
    refine ⟨bU.repr w 0, ?_⟩
    rw [hw_exp, Fin.sum_univ_four, hc0 1 (by decide), hc0 2 (by decide), hc0 3 (by decide)]
    simp only [us, zero_smul, add_zero, Matrix.cons_val_zero]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hbu0, mul_one]
  have hcyclic : IsCyclic (Subgroup.centralizer {g}) :=
    isCyclic_centralizer_of_eig rfl hev_inj hfQ_apply hfQ_fix hlam_q2 hu0_ne hu0_eig hu0_uniq
  -- Part B: Use symplecticSpecialIsogeny to prove d ∣ q + r + 1 ∨ d ∣ q - r + 1.
  have hsplit : d ∣ q + r + 1 ∨ d ∣ q - r + 1 := by
    obtain ⟨hMsymp, hMiso⟩ := suzuki_symplectic_and_isogeny m g
    have hMLsymp : ML * JFin 2 L * MLᵀ = JFin 2 L := by
      have hJmap : (JFin 2 K).map (algebraMap K L) = JFin 2 L := JFin_map 2 (algebraMap K L)
      rw [show ML = M.map (algebraMap K L) from rfl, ← Matrix.transpose_map, ← hJmap,
        ← Matrix.map_mul, ← Matrix.map_mul, hMsymp]
    have hMLiso : Matrix.symplecticSpecialIsogeny ML = ML.map (fun x ↦ x ^ r) := by
      rw [show ML = M.map (algebraMap K L) from rfl, Matrix.symplecticSpecialIsogeny_map, hMiso]
      ext i j; simp only [Matrix.map_apply, map_pow, r]; rfl
    have hdetML : IsUnit ML.det :=
      (Matrix.isUnit_iff_isUnit_det ML).mp
        ((Matrix.GeneralLinearGroup.map (algebraMap K L) (coordinateEquiv K g.val)).isUnit)
    have hJ_pair : ∀ i j : Fin 4,
        dotProduct (us i) ((JFin 2 L).mulVec (us j)) =
          ev i * ev j * dotProduct (us i) ((JFin 2 L).mulVec (us j)) := by
      intro i j
      have hJt : MLᵀ * JFin 2 L * ML = JFin 2 L := by
        have hadj : ML * -(JFin 2 L * MLᵀ * JFin 2 L) = 1 := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMLsymp, JFin_mul_self,
            neg_neg]
        have hinv : ML⁻¹ = -(JFin 2 L * MLᵀ * JFin 2 L) := by
          have := congrArg (ML⁻¹ * ·) hadj
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetML, Matrix.one_mul,
            Matrix.mul_one] at this
          exact this.symm
        have h1 : MLᵀ = -(JFin 2 L * ML⁻¹ * JFin 2 L) := by
          rw [hinv]
          calc MLᵀ = (-1) * MLᵀ * (-1) := by simp
            _ = (JFin 2 L * JFin 2 L) * MLᵀ * (JFin 2 L * JFin 2 L) := by rw [JFin_mul_self]
            _ = -(JFin 2 L * -(JFin 2 L * MLᵀ * JFin 2 L) * JFin 2 L) := by noncomm_ring
        rw [h1]
        calc -(JFin 2 L * ML⁻¹ * JFin 2 L) * JFin 2 L * ML
            = -(JFin 2 L * ML⁻¹ * (JFin 2 L * JFin 2 L) * ML) := by noncomm_ring
          _ = -(JFin 2 L * ML⁻¹ * (-1) * ML) := by rw [JFin_mul_self]
          _ = JFin 2 L * (ML⁻¹ * ML) := by noncomm_ring
          _ = JFin 2 L := by rw [Matrix.nonsing_inv_mul _ hdetML, Matrix.mul_one]
      calc dotProduct (us i) ((JFin 2 L).mulVec (us j))
          = dotProduct (us i) ((MLᵀ * JFin 2 L * ML).mulVec (us j)) := by rw [hJt]
        _ = dotProduct (ML.mulVec (us i)) ((JFin 2 L).mulVec (ML.mulVec (us j))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                Matrix.vecMul_transpose]
        _ = ev i * ev j * dotProduct (us i) ((JFin 2 L).mulVec (us j)) := by
              rw [hus_eig i, hus_eig j, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
                smul_eq_mul, smul_eq_mul]; ring
    have hJ_zero : ∀ i j : Fin 4, ev i * ev j ≠ 1 →
        dotProduct (us i) ((JFin 2 L).mulVec (us j)) = 0 := fun i j hne ↦ by
      have h0 : (1 - ev i * ev j) * dotProduct (us i) ((JFin 2 L).mulVec (us j)) = 0 := by
        linear_combination hJ_pair i j
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)
    have hJ_nondeg : ∀ i : Fin 4, (∀ j : Fin 4, dotProduct (us i) ((JFin 2 L).mulVec (us j)) = 0) →
        False := fun i hall ↦ by
      have hvec0 : (us i) ᵥ* JFin 2 L = 0 := by
        ext t
        have hexp : Pi.single t (1 : L) = ∑ j : Fin 4, bU.repr (Pi.single t 1) j • us j := by
          simpa [hbU_apply] using (bU.sum_repr (Pi.single t 1)).symm
        have := congrArg (fun v ↦ dotProduct ((us i) ᵥ* JFin 2 L) v) hexp
        have hrhs : dotProduct ((us i) ᵥ* JFin 2 L)
            (∑ j : Fin 4, bU.repr (Pi.single t 1) j • us j) = 0 := by
          rw [dotProduct_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul, ← Matrix.dotProduct_mulVec, hall j, mul_zero]
        rw [hrhs] at this; simpa using this
      have : us i = 0 := by
        calc us i = (us i) ᵥ* (-(JFin 2 L * JFin 2 L)) := by
              rw [JFin_mul_self, neg_neg, Matrix.vecMul_one]
          _ = -(((us i) ᵥ* JFin 2 L) ᵥ* JFin 2 L) := by
              rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul]
          _ = 0 := by rw [hvec0, Matrix.zero_vecMul, neg_zero]
      exact hus_ne i this
    have hJ_ne_02 : dotProduct (us 0) ((JFin 2 L).mulVec (us 2)) ≠ 0 := fun h0 ↦
      hJ_nondeg 0 fun j ↦ by
        fin_cases j
        · exact hJ_zero 0 0 (fun h ↦ hne_0_2 (eq_inv_of_mul_eq_one_left (by simpa [ev] using h)))
        · exact hJ_zero 0 1 (fun h ↦ hne_1_2 (eq_inv_of_mul_eq_one_left
            (by simpa [ev, mul_comm] using h)))
        · exact h0
        · exact hJ_zero 0 3 (fun h ↦ hne_2_3 (eq_inv_of_mul_eq_one_left
            (by simpa [ev, mul_comm] using h)).symm)
    have hJ_ne_13 : dotProduct (us 1) ((JFin 2 L).mulVec (us 3)) ≠ 0 := fun h0 ↦
      hJ_nondeg 1 fun j ↦ by
        fin_cases j
        · exact hJ_zero 1 0 (fun h ↦ hne_1_2 (eq_inv_of_mul_eq_one_left (by simpa [ev] using h)))
        · exact hJ_zero 1 1 (fun h ↦ hne_1_3 (by
            have h' : lam ^ q * lam ^ q = 1 := by simpa [ev] using h
            calc lam ^ q = (lam ^ q)⁻¹ := eq_inv_of_mul_eq_one_left h'
              _ = (lam⁻¹) ^ q := (inv_pow lam q).symm))
        · exact hJ_zero 1 2 (fun h ↦ hne_0_1 (by
            have h' : lam ^ q * lam⁻¹ = 1 := by simpa [ev] using h
            have e : lam ^ q = (lam⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left h'
            rw [inv_inv] at e; exact e.symm))
        · exact h0
    set α02 : L := (dotProduct (us 0) ((JFin 2 L).mulVec (us 2)))⁻¹
    set α13 : L := (dotProduct (us 1) ((JFin 2 L).mulVec (us 3)))⁻¹
    let P : Matrix (Fin 4) (Fin 4) L :=
      Matrix.of fun row col ↦ (![us 0, us 1, α02 • us 2, α13 • us 3] col) row
    have hPsymp_T : Pᵀ * JFin 2 L * P = JFin 2 L := by
      have hneg : ∀ x : L, -x = x := CharTwo.neg_eq
      have hJt_eq : (JFin 2 L)ᵀ = JFin 2 L := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [JFin_two_eq, hneg]
      have hskew : ∀ v w : Fin 4 → L,
          dotProduct v ((JFin 2 L).mulVec w) = dotProduct w ((JFin 2 L).mulVec v) := fun v w ↦
        calc dotProduct v ((JFin 2 L).mulVec w)
            = dotProduct (v ᵥ* JFin 2 L) w := Matrix.dotProduct_mulVec v (JFin 2 L) w
          _ = dotProduct w (v ᵥ* JFin 2 L) := dotProduct_comm _ _
          _ = dotProduct w ((JFin 2 L)ᵀ.mulVec v) := by
                rw [show (JFin 2 L)ᵀ.mulVec v = v ᵥ* JFin 2 L from by
                  ext k; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]]
          _ = dotProduct w ((JFin 2 L).mulVec v) := by rw [hJt_eq]
      have hJ_entry : ∀ a b : Fin 4, JFin 2 L a b =
          if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1)
          then 1 else 0 := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [JFin_two_eq, hneg]
      have hself : ∀ v : Fin 4 → L, dotProduct v ((JFin 2 L).mulVec v) = 0 := fun v ↦ by
        have hv : dotProduct v ((JFin 2 L).mulVec v) =
            v 0 * v 2 + v 1 * v 3 + v 2 * v 0 + v 3 * v 1 := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hJ_entry]
          simp
        rw [hv]
        linear_combination (v 0 * v 2 + v 1 * v 3) * (CharTwo.two_eq_zero : (2 : L) = 0)
      let cols : Fin 4 → (Fin 4 → L) := ![us 0, us 1, α02 • us 2, α13 • us 3]
      have hPcol : ∀ r c : Fin 4, P r c = cols c r := fun _ _ ↦ rfl
      ext i j
      have hentry : (Pᵀ * JFin 2 L * P) i j =
          dotProduct (cols i) ((JFin 2 L).mulVec (cols j)) := by
        rw [Matrix.mul_apply, dotProduct]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hPcol, Matrix.mulVec, dotProduct,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hentry]
      have h00 : dotProduct (cols 0) ((JFin 2 L).mulVec (cols 0)) = 0 := hself _
      have h11 : dotProduct (cols 1) ((JFin 2 L).mulVec (cols 1)) = 0 := hself _
      have h22 : dotProduct (cols 2) ((JFin 2 L).mulVec (cols 2)) = 0 := hself _
      have h33 : dotProduct (cols 3) ((JFin 2 L).mulVec (cols 3)) = 0 := hself _
      have h01 : dotProduct (cols 0) ((JFin 2 L).mulVec (cols 1)) = 0 :=
        hJ_zero 0 1 (fun h ↦ hne_1_2 (eq_inv_of_mul_eq_one_left
          (by simpa [ev, mul_comm] using h)))
      have h02 : dotProduct (cols 0) ((JFin 2 L).mulVec (cols 2)) = 1 := by
        change dotProduct (us 0) ((JFin 2 L).mulVec (α02 • us 2)) = 1
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; exact inv_mul_cancel₀ hJ_ne_02
      have h03 : dotProduct (cols 0) ((JFin 2 L).mulVec (cols 3)) = 0 := by
        change dotProduct (us 0) ((JFin 2 L).mulVec (α13 • us 3)) = 0
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          hJ_zero 0 3 (fun h ↦ hne_2_3 (eq_inv_of_mul_eq_one_left
            (by simpa [ev, mul_comm] using h)).symm),
          mul_zero]
      have h12 : dotProduct (cols 1) ((JFin 2 L).mulVec (cols 2)) = 0 := by
        change dotProduct (us 1) ((JFin 2 L).mulVec (α02 • us 2)) = 0
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          hJ_zero 1 2 (fun h ↦ hne_0_1 (by
            have h' : lam ^ q * lam⁻¹ = 1 := by simpa [ev] using h
            have e : lam ^ q = (lam⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left h'
            rw [inv_inv] at e; exact e.symm)),
          mul_zero]
      have h13 : dotProduct (cols 1) ((JFin 2 L).mulVec (cols 3)) = 1 := by
        change dotProduct (us 1) ((JFin 2 L).mulVec (α13 • us 3)) = 1
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; exact inv_mul_cancel₀ hJ_ne_13
      have h23 : dotProduct (cols 2) ((JFin 2 L).mulVec (cols 3)) = 0 := by
        change dotProduct (α02 • us 2) ((JFin 2 L).mulVec (α13 • us 3)) = 0
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          hJ_zero 2 3 (fun h ↦ hne_0_3 (by
            have h' : lam⁻¹ * (lam⁻¹) ^ q = 1 := by simpa [ev] using h
            have e : (lam⁻¹) ^ q = (lam⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right h'
            rw [inv_inv] at e; exact e.symm)), mul_zero, mul_zero]
      rw [hJ_entry]
      fin_cases i <;> fin_cases j <;> simp only [Fin.isValue]
      · exact h00
      · exact h01
      · exact h02
      · exact h03
      · rw [hskew]; exact h01
      · exact h11
      · exact h12
      · exact h13
      · rw [hskew]; exact h02
      · rw [hskew]; exact h12
      · exact h22
      · exact h23
      · rw [hskew]; exact h03
      · rw [hskew]; exact h13
      · rw [hskew]; exact h23
      · exact h33
    obtain ⟨hP_left, hPunit⟩ := isUnit_det_of_symp_T hPsymp_T
    have hPsymp : P * JFin 2 L * Pᵀ = JFin 2 L := by
      have hmul : P * -(JFin 2 L * Pᵀ * JFin 2 L) = 1 := mul_eq_one_comm.mp hP_left
      have hkey : P * JFin 2 L * Pᵀ * JFin 2 L = -1 := by
        rw [show P * JFin 2 L * Pᵀ * JFin 2 L = -(P * -(JFin 2 L * Pᵀ * JFin 2 L)) from by
          noncomm_ring, hmul]
      calc P * JFin 2 L * Pᵀ = P * JFin 2 L * Pᵀ * (JFin 2 L * -JFin 2 L) := by
            rw [Matrix.mul_neg, JFin_mul_self, neg_neg, Matrix.mul_one]
        _ = (P * JFin 2 L * Pᵀ * JFin 2 L) * -JFin 2 L := by noncomm_ring
        _ = JFin 2 L := by rw [hkey]; simp
    have hPinv_symp : P⁻¹ * JFin 2 L * (P⁻¹)ᵀ = JFin 2 L := by
      have hPinv_eq : P⁻¹ = -(JFin 2 L * Pᵀ * JFin 2 L) := by
        calc P⁻¹ = (-(JFin 2 L * Pᵀ * JFin 2 L) * P) * P⁻¹ := by rw [hP_left, Matrix.one_mul]
          _ = -(JFin 2 L * Pᵀ * JFin 2 L) := by
                rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPunit, Matrix.mul_one]
      rw [hPinv_eq]
      exact neg_JFin_mul_transpose_mul_JFin_mul_JFin_mul_transpose (m := 2) hPsymp
    have hP_diag : P⁻¹ * ML * P = Matrix.diagonal ev := by
      have hMP : ML * P = P * Matrix.diagonal ev := by
        ext i j
        have hL : (ML * P) i j = (ML.mulVec (![us 0, us 1, α02 • us 2, α13 • us 3] j)) i := by
          simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
        rw [hL, Matrix.mul_diagonal]
        fin_cases j
        · have h0 := congrFun (hus_eig 0) i
          change (ML.mulVec (us 0)) i = P i 0 * ev 0
          rw [h0]; change ev 0 * us 0 i = us 0 i * ev 0; exact mul_comm _ _
        · have h1 := congrFun (hus_eig 1) i
          change (ML.mulVec (us 1)) i = P i 1 * ev 1
          rw [h1]; change ev 1 * us 1 i = us 1 i * ev 1; exact mul_comm _ _
        · have h2 := congrFun (hus_eig 2) i
          change (ML.mulVec (α02 • us 2)) i = P i 2 * ev 2
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h2]
          change α02 * (ev 2 * us 2 i) = α02 * us 2 i * ev 2
          rw [mul_comm (ev 2) (us 2 i), ← mul_assoc]
        · have h3 := congrFun (hus_eig 3) i
          change (ML.mulVec (α13 • us 3)) i = P i 3 * ev 3
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h3]
          change α13 * (ev 3 * us 3 i) = α13 * us 3 i * ev 3
          rw [mul_comm (ev 3) (us 3 i), ← mul_assoc]
      rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPunit,
        Matrix.one_mul]
    have hchar_eq : (Matrix.symplecticSpecialIsogeny ML).charpoly =
        (Matrix.diagonal fun i ↦ ev (specialIsogenyPair i).1 * ev (specialIsogenyPair i).2).charpoly
        :=
      @charpoly_symplecticSpecialIsogeny_eq_diag L _ instCharL ML P ev
        hMLsymp hPsymp hPinv_symp hPunit hP_diag
    have hlam_r_root : Polynomial.eval (lam ^ r)
        (Matrix.diagonal fun i ↦ ev (specialIsogenyPair i).1 * ev (specialIsogenyPair i).2).charpoly
        = 0 := by
      rw [← hchar_eq, hMLiso]
      let fR : L →+* L := frobenius L 2 ^ (m + 1)
      have hfR_apply : ∀ x : L, fR x = x ^ r := fun x ↦ frob_pow_apply (m + 1) x
      have hmap_eq : ML.map (fun x ↦ x ^ r) = ML.map fR :=
        Matrix.ext fun i j ↦ (hfR_apply (ML i j)).symm
      have hcp_map : (ML.map fR).charpoly = ML.charpoly.map fR := Matrix.charpoly_map ML fR
      rw [hmap_eq, hcp_map, hcp_split]
      have h0 : ev 0 = lam := rfl
      rw [h0]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        eval_mul, eval_sub, eval_X, eval_C, hfR_apply, sub_self, zero_mul]
    rw [Matrix.charpoly_diagonal, Polynomial.eval_prod, Fin.prod_univ_four] at hlam_r_root
    simp only [eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
      specialIsogenyPair_zero, specialIsogenyPair_one, specialIsogenyPair_two,
      specialIsogenyPair_three] at hlam_r_root
    have hroot4 :
        lam ^ r = lam * lam ^ q ∨
        lam ^ r = lam * (lam⁻¹) ^ q ∨
        lam ^ r = lam⁻¹ * (lam⁻¹) ^ q ∨
        lam ^ r = lam ^ q * lam⁻¹ := by
      rcases hlam_r_root with ((h0 | h1) | h2) | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    exact suzuki_order_split_of_eval_zero hm hlam_ne0 hlam_ord_eq hdvd_q2 hd_odd hd_gt hroot4
  exact ⟨hcyclic, hsplit⟩

end Class3

section Sufficiency

private lemma contradiction_of_cyclic_prime_mul {G : Type*} [Group G] [Finite G]
    {g h : G} {p q r n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hog : orderOf g = p * r) (hoh : orderOf h = p * q)
    (hnot : q = r → g ^ p ∉ Subgroup.zpowers (h ^ p))
    (hn : n.IsPrimePowOrSemiprime)
    (hC_cyc : IsCyclic (Subgroup.centralizer {g ^ r}))
    (hC_dvd : ∀ x ∈ Subgroup.centralizer {g ^ r}, orderOf x ∣ n)
    (hgh : g ^ r = h ^ q) : False := by
  have hg_mem : g ∈ Subgroup.centralizer {g ^ r} :=
    Subgroup.mem_centralizer_singleton_iff.mpr (Commute.pow_right (Commute.refl g) r)
  have hh_mem : h ∈ Subgroup.centralizer {g ^ r} := by
    rw [hgh]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (Commute.pow_right (Commute.refl h) q)
  have hpg : p * r ∣ n := hog ▸ hC_dvd g hg_mem
  have hph : p * q ∣ n := hoh ▸ hC_dvd h hh_mem
  have hqr : q = r := by
    rcases hn with rfl | hpp | ⟨a, b, ha, hb, hne, hab⟩
    · have := Nat.le_of_dvd (by decide) hph; have := hp.two_le; have := hq.two_le; nlinarith
    · obtain ⟨t, m', ht, -, htm⟩ := (isPrimePow_nat_iff n).mp hpp
      rw [← htm] at hph
      have hp_t : p = t := (Nat.prime_dvd_prime_iff_eq hp ht).mp
        (hp.dvd_of_dvd_pow ((dvd_mul_right p q).trans hph))
      have hq_t : q = t := (Nat.prime_dvd_prime_iff_eq hq ht).mp
        (hq.dvd_of_dvd_pow ((dvd_mul_left q p).trans hph))
      exact absurd (hp_t.trans hq_t.symm) hpq
    · rw [hab] at hph hpg
      have hmem_pair : ∀ s : ℕ, s.Prime → s ∣ a * b → s = a ∨ s = b := fun s hs hsab ↦
        (hs.dvd_mul.mp hsab).imp
          (Nat.prime_dvd_prime_iff_eq hs ha).mp (Nat.prime_dvd_prime_iff_eq hs hb).mp
      have hp_pair := hmem_pair p hp ((dvd_mul_right p q).trans hph)
      have hq_pair := hmem_pair q hq ((dvd_mul_left q p).trans hph)
      have hr_pair := hmem_pair r hr ((dvd_mul_left r p).trans hpg)
      rcases hp_pair with hp_a | hp_b
      · rcases hq_pair with hq_a | hq_b
        · exact absurd (hp_a.trans hq_a.symm) hpq
        · rcases hr_pair with hr_a | hr_b
          · have hpp_dvd : p * p ∣ p * q := by
              rw [hp_a, hq_b]; rw [hp_a, hr_a] at hpg; exact hpg
            have hd := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp_dvd
            exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) hpq
          · exact hq_b.trans hr_b.symm
      · rcases hq_pair with hq_a | hq_b
        · rcases hr_pair with hr_a | hr_b
          · exact hq_a.trans hr_a.symm
          · have hpp_dvd : p * p ∣ q * p := by
              rw [hp_b, hq_a]; rw [hp_b, hr_b] at hpg; exact hpg
            have hd := (Nat.mul_dvd_mul_iff_right hp.pos).mp hpp_dvd
            exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) hpq
        · exact absurd (hp_b.trans hq_b.symm) hpq
  subst hqr
  have hgp_ord : orderOf (g ^ p) = q := by
    rw [orderOf_pow_of_dvd hp.ne_zero (by rw [hog]; exact dvd_mul_right p q), hog,
      Nat.mul_div_cancel_left _ hp.pos]
  have hhp_ord : orderOf (h ^ p) = q := by
    rw [orderOf_pow_of_dvd hp.ne_zero (by rw [hoh]; exact dvd_mul_right p q), hoh,
      Nat.mul_div_cancel_left _ hp.pos]
  have hgp_mem : g ^ p ∈ Subgroup.centralizer {g ^ q} := pow_mem hg_mem p
  have hhp_mem : h ^ p ∈ Subgroup.centralizer {g ^ q} := pow_mem hh_mem p
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := Subgroup.centralizer {g ^ q})
  have hmem : (⟨g ^ p, hgp_mem⟩ : Subgroup.centralizer {g ^ q}) ∈
      Subgroup.zpowers (⟨h ^ p, hhp_mem⟩ : Subgroup.centralizer {g ^ q}) :=
    mem_zpowers_of_orderOf_dvd (hc ⟨g ^ p, hgp_mem⟩) (hc ⟨h ^ p, hhp_mem⟩)
      (by simp [Subgroup.orderOf_mk, hgp_ord, hhp_ord])
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  exact hnot rfl (Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩)

/-- **Theorem 5.4 (sufficiency direction)**: if `q - 1`, `q + r + 1`, and `q - r + 1` are each a
prime power or a product of two distinct primes, then `Sz(2^(2m+1))` (`m ≥ 1`) is a power-cograph
group. -/
theorem isPCG_suzukiGroup_if (m : ℕ) (hm : 1 ≤ m)
    (h1 : (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime)
    (h2 : (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime)
    (h3 : (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime) :
    IsPCG (suzukiGroup m) := by
  by_contra hnot
  obtain ⟨g, h, p, q', r', hp, hq', hr', hpq', hog, hoh, hgh, hcond⟩ := thm_3_1.mp hnot
  set q := 2 ^ (2 * m + 1)
  set r := 2 ^ (m + 1)
  set z := g ^ r'
  have hz_ord : orderOf z = p := by
    rw [orderOf_pow_of_dvd hr'.ne_zero (by rw [hog]; exact dvd_mul_left r' p), hog,
      Nat.mul_div_cancel _ hr'.pos]
  have hcardG : Nat.card (suzukiGroup m) = q ^ 2 * (q ^ 2 + 1) * (q - 1) := suzuki_card m hm
  have hp_dvd_G : p ∣ q ^ 2 * (q - 1) * (q ^ 2 + 1) := by
    have : q ^ 2 * (q - 1) * (q ^ 2 + 1) = Nat.card (suzukiGroup m) := by rw [hcardG]; ring
    rw [this, ← hz_ord]; exact orderOf_dvd_natCard z
  have hcardU : Nat.card (GaloisField 2 (2 * m + 1))ˣ = q - 1 := by
    classical
    let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 (2 * m + 1) (by omega)]
  rcases hp.dvd_mul.mp hp_dvd_G with hp_B | hp_q2
  · rcases exists_conj_in_U_or_H_of_prime_order m hm hp hz_ord hp_B with
      ⟨hp2, x, hmemU, hne1⟩ | ⟨_, x, κ, hκ, hconj⟩
    · have hh_conj_U : x⁻¹ * h * x ∈ unipotentSubgroupOf m := by
        apply centralizer_unipotent_le_unipotentSubgroupOf m hm hmemU hne1
        rw [Subgroup.mem_centralizer_singleton_iff]
        have hcomm : Commute h z := by
          rw [show z = h ^ q' from hgh]; exact Commute.pow_right (Commute.refl h) q'
        exact commute_conj x hcomm
      obtain ⟨a, b, hab⟩ := mem_unipotentSubgroup.mp (Subgroup.mem_subgroupOf.mp hh_conj_U)
      have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra hab0; push Not at hab0
        have h1' : x⁻¹ * h * x = 1 := Subtype.ext (by
          rw [← hab, hab0.1, hab0.2, unipotent_zero_zero]; rfl)
        have hh1 : h = 1 := by
          calc h = x * (x⁻¹ * h * x) * x⁻¹ := by group
            _ = 1 := by rw [h1']; group
        rw [hh1, orderOf_one] at hoh
        have := hp.two_le; have := hq'.two_le; nlinarith
      have hoh_24 := orderOf_unipotent_eq_two_or_four m a b hne_ab
      have hoh_eq : orderOf (unipotent m a b) = 2 * q' := by
        have h1' : orderOf (x⁻¹ * h * x) = 2 * q' := by
          rw [show x⁻¹ * h * x = MulAut.conj x⁻¹ h from rfl, MulEquiv.orderOf_eq, hoh, hp2]
        have h2' : orderOf (x⁻¹ * h * x).val = orderOf (x⁻¹ * h * x) :=
          orderOf_injective (suzukiGroup m).subtype Subtype.val_injective (x⁻¹ * h * x)
        rw [hab, h2', h1']
      rw [hoh_eq] at hoh_24
      have hq'_ge2 : 2 ≤ q' := hq'.two_le
      rcases hoh_24 with h2' | h4'
      · omega
      · exact hpq' (hp2.trans (show 2 = q' by omega))
    · have hC_eq : Subgroup.centralizer {x⁻¹ * z * x} = (torusHom m).range := by
        rw [hconj]; exact centralizer_torus_eq_torusRange m hm hκ
      let eC : Subgroup.centralizer {z} ≃* Subgroup.centralizer {x⁻¹ * z * x} :=
        { toFun := fun y ↦ ⟨x⁻¹ * y.1 * x,
            Subgroup.mem_centralizer_singleton_iff.mpr
              (commute_conj x (Subgroup.mem_centralizer_singleton_iff.mp y.2))⟩
          invFun := fun y ↦ ⟨x * y.1 * x⁻¹,
            Subgroup.mem_centralizer_singleton_iff.mpr (by
              have hc := commute_conj x⁻¹ (Subgroup.mem_centralizer_singleton_iff.mp y.2)
              simpa [mul_assoc] using hc)⟩
          left_inv := fun y ↦ Subtype.ext (by group)
          right_inv := fun y ↦ Subtype.ext (by group)
          map_mul' := fun y₁ y₂ ↦ Subtype.ext (by
            change x⁻¹ * (y₁.1 * y₂.1) * x = (x⁻¹ * y₁.1 * x) * (x⁻¹ * y₂.1 * x); group) }
      have hC_cyc : IsCyclic (Subgroup.centralizer {z}) := by
        have hH_cyc : IsCyclic (torusHom m).range := by
          have eH : (GaloisField 2 (2 * m + 1))ˣ ≃* (torusHom m).range :=
            MonoidHom.ofInjective (torusHom_injective m)
          exact isCyclic_of_surjective eH.toMonoidHom eH.surjective
        rw [← hC_eq] at hH_cyc
        exact isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
      have hC_dvd : ∀ y ∈ Subgroup.centralizer {z}, orderOf y ∣ q - 1 := fun y hy ↦ by
        have hmem : (eC ⟨y, hy⟩).1 ∈ (torusHom m).range := hC_eq ▸ (eC ⟨y, hy⟩).2
        obtain ⟨μ, hμ⟩ := hmem
        have hord_eq : orderOf y = orderOf μ := by
          have h1' : orderOf y = orderOf (eC ⟨y, hy⟩).1 :=
            (MulEquiv.orderOf_eq (MulAut.conj x⁻¹) y).symm
          rw [h1', ← hμ]
          exact orderOf_injective (torusHom m) (torusHom_injective m) μ
        rw [hord_eq, ← hcardU]; exact orderOf_dvd_natCard μ
      exact contradiction_of_cyclic_prime_mul hp hq' hr' hpq' hog hoh hcond h1 hC_cyc hC_dvd hgh
  · obtain ⟨hC_cyc, hp_split⟩ := suzuki_class3_structure m hm
      (fun hz1 ↦ by rw [hz1, orderOf_one] at hz_ord; exact hp.ne_one hz_ord.symm)
      (hz_ord ▸ hp_q2)
    have hno_B : ∀ y ∈ Subgroup.centralizer {z}, orderOf y ∣ q ^ 2 + 1 := fun y hy ↦ by
      have hy_dvd_G : orderOf y ∣ q ^ 2 * (q - 1) * (q ^ 2 + 1) := by
        have : q ^ 2 * (q - 1) * (q ^ 2 + 1) = Nat.card (suzukiGroup m) := by rw [hcardG]; ring
        rw [this]; exact orderOf_dvd_natCard y
      have hcop_y : Nat.Coprime (orderOf y) (q ^ 2 * (q - 1)) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set ℓ := (Nat.gcd (orderOf y) (q ^ 2 * (q - 1))).minFac
        have hℓ : ℓ.Prime := Nat.minFac_prime hne
        have hℓy : ℓ ∣ orderOf y := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
        have hℓB : ℓ ∣ q ^ 2 * (q - 1) := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
        set w := y ^ (orderOf y / ℓ)
        have hw_ord : orderOf w = ℓ := orderOf_div_prime y hℓ hℓy
        have hz_comm_w : Commute z w :=
          ((Subgroup.mem_centralizer_singleton_iff.mp hy).symm).pow_right _
        rcases exists_conj_in_U_or_H_of_prime_order m hm hℓ hw_ord hℓB with
          ⟨_, x, hmemU, hne1⟩ | ⟨_, x, κ, hκ, hconj⟩
        · have hz_U : x⁻¹ * z * x ∈ unipotentSubgroupOf m :=
            centralizer_unipotent_le_unipotentSubgroupOf m hm hmemU hne1
              (Subgroup.mem_centralizer_singleton_iff.mpr (commute_conj x hz_comm_w))
          obtain ⟨a, b, hab⟩ := mem_unipotentSubgroup.mp (Subgroup.mem_subgroupOf.mp hz_U)
          have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
            by_contra hab0; push Not at hab0
            have hz1 : x⁻¹ * z * x = 1 := Subtype.ext (by
              rw [← hab, hab0.1, hab0.2, unipotent_zero_zero]; rfl)
            have : z = 1 := by
              calc z = x * (x⁻¹ * z * x) * x⁻¹ := by group
                _ = 1 := by rw [hz1]; group
            rw [this, orderOf_one] at hz_ord; exact hp.ne_one hz_ord.symm
          have ho := orderOf_unipotent_eq_two_or_four m a b hne_ab
          have hpeq : orderOf (unipotent m a b) = p := by
            have h1' : orderOf (x⁻¹ * z * x) = p := by
              rw [show x⁻¹ * z * x = MulAut.conj x⁻¹ z from rfl, MulEquiv.orderOf_eq, hz_ord]
            have h2' : orderOf (x⁻¹ * z * x).val = orderOf (x⁻¹ * z * x) :=
              orderOf_injective (suzukiGroup m).subtype Subtype.val_injective (x⁻¹ * z * x)
            rw [hab, h2', h1']
          rw [hpeq] at ho
          have hp2 : p = 2 := by
            rcases ho with h2' | h4'
            · exact h2'
            · rw [h4'] at hp; exact absurd hp (by decide)
          have ⟨_, hop, hom⟩ := suzuki_orders_odd m
          have hodd : Odd (q ^ 2 + 1) := by rw [← suzuki_mul_eq m]; exact hop.mul hom
          rw [hp2] at hp_q2; obtain ⟨s, hs⟩ := hodd; omega
        · have hz_H : x⁻¹ * z * x ∈ (torusHom m).range := by
            rw [← centralizer_torus_eq_torusRange m hm hκ, ← hconj,
              Subgroup.mem_centralizer_singleton_iff]
            exact commute_conj x hz_comm_w
          obtain ⟨μ, hμ⟩ := hz_H
          have hp_q1 : p ∣ q - 1 := by
            have hord_eq : orderOf μ = p := by
              have h1' : orderOf (torusHom m μ) = p := by
                rw [hμ, show x⁻¹ * z * x = MulAut.conj x⁻¹ z from rfl, MulEquiv.orderOf_eq, hz_ord]
              rw [← h1']
              exact (orderOf_injective (torusHom m) (torusHom_injective m) μ).symm
            rw [← hord_eq, ← hcardU]; exact orderOf_dvd_natCard μ
          have hcop : Nat.Coprime (q - 1) (q ^ 2 + 1) := by
            obtain ⟨_, _, _, h0p, h0m, _⟩ := suzuki_four_coprime m
            rw [← suzuki_mul_eq m]; exact h0p.mul_right h0m
          have hd1 : p ∣ 1 := by
            have := Nat.dvd_gcd hp_q1 hp_q2; rwa [hcop.gcd_eq_one] at this
          exact hp.not_dvd_one hd1
      exact hcop_y.dvd_of_dvd_mul_left hy_dvd_G
    have ⟨_, _, _, _, _, hcop_pm⟩ := suzuki_four_coprime m
    rcases hp_split with hp_plus | hp_minus
    · refine contradiction_of_cyclic_prime_mul hp hq' hr' hpq' hog hoh hcond h2 hC_cyc ?_ hgh
      intro y hy
      by_cases hy1 : y = 1
      · simp [hy1]
      · rcases (suzuki_class3_structure m hm hy1 (hno_B y hy)).2 with hy_p | hy_m
        · exact hy_p
        · have hcop_yz : Nat.Coprime (orderOf y) (orderOf z) := by
            rw [hz_ord]
            exact ((hcop_pm.coprime_dvd_left (hz_ord ▸ hp_plus)).coprime_dvd_right hy_m).symm
          have hyz_comm : Commute y z := Subgroup.mem_centralizer_singleton_iff.mp hy
          have hyz_ord : orderOf (y * z) = orderOf y * orderOf z :=
            hyz_comm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_yz
          have hyz_mem : y * z ∈ Subgroup.centralizer {z} :=
            mul_mem hy (Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl z))
          have hyz_ne1 : y * z ≠ 1 := fun h1' ↦ by
            rw [h1', orderOf_one, hz_ord] at hyz_ord
            have := hp.two_le; have := orderOf_pos y; nlinarith
          rcases (suzuki_class3_structure m hm hyz_ne1 (hno_B _ hyz_mem)).2 with hplus | hminus
          · have h1' : orderOf y ∣ 1 := by
              have := Nat.dvd_gcd ((hyz_ord ▸ dvd_mul_right _ _).trans hplus) hy_m
              rwa [hcop_pm.gcd_eq_one] at this
            exact absurd (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1')) hy1
          · have h1' : p ∣ 1 := by
              have := Nat.dvd_gcd (hz_ord ▸ hp_plus)
                ((hz_ord ▸ hyz_ord ▸ dvd_mul_left _ _).trans hminus)
              rwa [hcop_pm.gcd_eq_one] at this
            exact absurd h1' hp.not_dvd_one
    · refine contradiction_of_cyclic_prime_mul hp hq' hr' hpq' hog hoh hcond h3 hC_cyc ?_ hgh
      intro y hy
      by_cases hy1 : y = 1
      · simp [hy1]
      · rcases (suzuki_class3_structure m hm hy1 (hno_B y hy)).2 with hy_p | hy_m
        · have hcop_yz : Nat.Coprime (orderOf y) (orderOf z) := by
            rw [hz_ord]
            exact (hcop_pm.coprime_dvd_left hy_p).coprime_dvd_right (hz_ord ▸ hp_minus)
          have hyz_comm : Commute y z := Subgroup.mem_centralizer_singleton_iff.mp hy
          have hyz_ord : orderOf (y * z) = orderOf y * orderOf z :=
            hyz_comm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_yz
          have hyz_mem : y * z ∈ Subgroup.centralizer {z} :=
            mul_mem hy (Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl z))
          have hyz_ne1 : y * z ≠ 1 := fun h1' ↦ by
            rw [h1', orderOf_one, hz_ord] at hyz_ord
            have := hp.two_le; have := orderOf_pos y; nlinarith
          rcases (suzuki_class3_structure m hm hyz_ne1 (hno_B _ hyz_mem)).2 with hplus | hminus
          · have h1' : p ∣ 1 := by
              have := Nat.dvd_gcd ((hz_ord ▸ hyz_ord ▸ dvd_mul_left _ _).trans hplus)
                (hz_ord ▸ hp_minus)
              rwa [hcop_pm.gcd_eq_one] at this
            exact absurd h1' hp.not_dvd_one
          · have h1' : orderOf y ∣ 1 := by
              have := Nat.dvd_gcd hy_p ((hyz_ord ▸ dvd_mul_right _ _).trans hminus)
              rwa [hcop_pm.gcd_eq_one] at this
            exact absurd (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1')) hy1
        · exact hy_m

/-- **Theorem 5.4 (`arXiv:2106.14217` §5.1)**: for `m ≥ 1`, `q = 2^(2m+1)`, `r = 2^(m+1)`, the
Suzuki group `Sz(q)` is a power-cograph group if and only if each of `q - 1`, `q + r + 1`, and
`q - r + 1` is a prime power or a product of two distinct primes. -/
theorem isPCG_suzukiGroup_iff (m : ℕ) (hm : 1 ≤ m) :
    IsPCG (suzukiGroup m) ↔
      (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime ∧
      (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime ∧
      (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime :=
  ⟨isPCG_suzukiGroup_only_if m hm, fun ⟨h1, h2, h3⟩ ↦ isPCG_suzukiGroup_if m hm h1 h2 h3⟩

/-- **Theorem 5.4 on `TauCeti.SuzukiLieIndex.Group`**: transported across
`TauCeti.SuzukiLieIndex.groupEquivSuzukiGroup`. -/
theorem isPCG_suzukiLieGroup_iff (m : ℕ) (hm : 1 ≤ m)
    (hvalid : (LieTypeIndex.suzuki m).Valid) :
    IsPCG (SuzukiLieIndex.of m hvalid).Group ↔
      (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime ∧
      (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime ∧
      (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1).IsPrimePowOrSemiprime := by
  let e := SuzukiLieIndex.groupEquivSuzukiGroup m hvalid
  constructor
  · intro hPCG
    exact (isPCG_suzukiGroup_iff m hm).mp (hPCG.of_injective e.symm.toMonoidHom e.symm.injective)
  · intro h
    exact ((isPCG_suzukiGroup_iff m hm).mpr h).of_injective e.toMonoidHom e.injective

end Sufficiency

end Papers.arxiv_2106_14217
