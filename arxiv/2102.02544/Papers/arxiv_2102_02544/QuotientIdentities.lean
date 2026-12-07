module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magali Bardet, Rocco Mora, Jean-Pierre
   Tillich, "Decoding Reed-Solomon codes by solving a bilinear system with a Gr\"obner basis
   approach", arXiv:2102.02544 (v3), https://arxiv.org/abs/2102.02544. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02544.MainTheorem

/-!
# Quotient Polynomials $\mathcal{M}_{s, u}$ and Ideal Membership

This module formalizes the quotient polynomials
$\mathcal{M}_{s, u} = (\chi(s - 1, u)\chi(1, 0) - \chi(s, u)) \div G^{s - 1}$ (`mPoly`), the
congruence $\chi(s - 1, u)\chi(1, 0) \equiv \chi(s, u) \pmod{G^{s - 1}}$
(`chiPoly_mul_chiPoly_one_zero_mod_eq`), exact factorization
(`chiPoly_mul_chiPoly_one_zero_sub_eq_mPoly_mul`), ideal membership in $\mathcal{I}_{s + 1}$
(`coeffInIdeal_mPoly`), and dependence on error-locator variables alone (`vars_coeff_mPoly_subset`),
following Section 4 of Bardet, Mora, and Tillich (`arXiv:2102.02544v3`).

## Main declarations

- `Papers.«arxiv-2102.02544».mPoly`,
- `Papers.«arxiv-2102.02544».mPoly_def`,
- `Papers.«arxiv-2102.02544».chiPoly_mul_chiPoly_one_zero_mod_eq`,
- `Papers.«arxiv-2102.02544».chiPoly_mul_chiPoly_one_zero_sub_eq_mPoly_mul`,
- `Papers.«arxiv-2102.02544».coeffInIdeal_mPoly`,
- `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_mPoly`,
- `Papers.«arxiv-2102.02544».vars_coeff_mPoly_subset`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`, Section 4,
  `\label{sec:experiments}`, `\tag{$\mathcal M_{s,u}$}`):
  `Papers.«arxiv-2102.02544».mPoly`,
  `Papers.«arxiv-2102.02544».chiPoly_mul_chiPoly_one_zero_mod_eq`,
  `Papers.«arxiv-2102.02544».chiPoly_mul_chiPoly_one_zero_sub_eq_mPoly_mul`,
  `Papers.«arxiv-2102.02544».coeffInIdeal_mPoly`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_mPoly`,
  `Papers.«arxiv-2102.02544».vars_coeff_mPoly_subset`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators

section QuotientIdentities

/-- Quotient polynomial `M_{s, u} = (χ(s - 1, u) χ(1, 0) - χ(s, u)) /ₘ G^{s - 1}` over
`(MvPolynomial (Unknown k t) F)[X]`. -/
def mPoly (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t s u : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  (chiPoly F a b k t (s - 1) u * chiPoly F a b k t 1 0 - chiPoly F a b k t s u) /ₘ
    (((supportVanishingPoly a).map MvPolynomial.C) ^ (s - 1))

/-- Defining quotient formula for `mPoly`. -/
theorem mPoly_def (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t s u : ℕ) :
    mPoly F a b k t s u =
      (chiPoly F a b k t (s - 1) u * chiPoly F a b k t 1 0 - chiPoly F a b k t s u) /ₘ
        (((supportVanishingPoly a).map MvPolynomial.C) ^ (s - 1)) :=
  rfl

private lemma modByMonic_mul_left_qi {R : Type*} [CommRing R] (A B : R[X]) {H : R[X]}
    (hH : H.Monic) :
    ((A %ₘ H) * B) %ₘ H = (A * B) %ₘ H := by
  have hdiv := Polynomial.modByMonic_add_div A H
  have hmul : A * B = (A %ₘ H) * B + H * ((A /ₘ H) * B) := by
    calc
      A * B = (A %ₘ H + H * (A /ₘ H)) * B := by rw [hdiv]
      _ = (A %ₘ H) * B + H * ((A /ₘ H) * B) := by ring
  rw [hmul, Polynomial.add_modByMonic ((A %ₘ H) * B) (H * ((A /ₘ H) * B)),
    (Polynomial.modByMonic_eq_zero_iff_dvd hH).mpr (dvd_mul_right H _), add_zero]

private lemma modByMonic_modByMonic_of_dvd_qi {R : Type*} [CommRing R] (A : R[X])
    {H₁ H₂ : R[X]} (hH₁ : H₁.Monic) (hdvd : H₁ ∣ H₂) :
    (A %ₘ H₂) %ₘ H₁ = A %ₘ H₁ :=
  Polynomial.modByMonic_eq_of_dvd_sub hH₁ (dvd_trans hdvd (Polynomial.dvd_modByMonic_sub A H₂))

/-- Congruence `χ(s - 1, u) χ(1, 0) %ₘ G^{s - 1} = χ(s, u) %ₘ G^{s - 1}` for `1 ≤ s`. -/
theorem chiPoly_mul_chiPoly_one_zero_mod_eq (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) (k t : ℕ) {s : ℕ} (hs : 1 ≤ s) (u : ℕ) :
    (chiPoly F a b k t (s - 1) u * chiPoly F a b k t 1 0) %ₘ
        (((supportVanishingPoly a).map MvPolynomial.C) ^ (s - 1)) =
      (chiPoly F a b k t s u) %ₘ
        (((supportVanishingPoly a).map MvPolynomial.C) ^ (s - 1)) := by
  let Lam := errorLocatorVarPoly F k t
  let R_M := (lagrangeInterpPoly a b).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  let Omega := symbolicErrorEvaluator F a b k t
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hG : G_M.Monic := (monic_supportVanishingPoly a).map _
  have hGs1 : (G_M ^ (s - 1)).Monic := hG.pow (s - 1)
  have hGs : (G_M ^ s).Monic := hG.pow s
  have hchi10 : chiPoly F a b k t 1 0 = Lam := by
    rw [chiPoly_def, ite_eq_left (by omega : 0 < 1), Finset.range_one, Finset.sum_singleton]
    simp [Lam]
  rw [hchi10]
  rcases lt_trichotomy u (s - 1) with hlt | heq | hgt
  · have h1 : chiPoly F a b k t (s - 1) u * Lam = chiPoly F a b k t s u := by
      rw [chiPoly_def, ite_eq_left hlt, chiPoly_def, ite_eq_left (by omega : u < s),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiu : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsi : s - i = (s - 1 - i) + 1 := by omega
      rw [hsi, pow_succ]
      ring
    rw [h1]
  · rcases Nat.eq_zero_or_pos u with rfl | hu
    · have hs1 : s - 1 = 0 := heq.symm
      rw [hs1, pow_zero]
      simp [Polynomial.modByMonic_one]
    · have h1 : chiPoly F a b k t u u * Lam = chiPoly F a b k t (u + 1) u := by
        symm
        calc
          chiPoly F a b k t (u + 1) u
            = ∑ i ∈ Finset.range (u + 1),
                (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
                  Lam ^ (u + 1 - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i := by
                rw [chiPoly_def, ite_eq_left (by omega : u < u + 1)]
          _ = (∑ i ∈ Finset.range (u + 1),
                (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
                  Lam ^ (u - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i) * Lam := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hiu : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hsi : u + 1 - i = (u - i) + 1 := by omega
                rw [hsi, pow_succ]
                ring
          _ = ((Lam * R_M + Omega * G_M) ^ u) * Lam := by
                rw [add_pow, ← Finset.sum_range_reflect]
                simp_rw [Nat.add_sub_cancel]
                congr 1
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hiu : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [Nat.sub_sub_self hiu, Nat.choose_symm hiu, mul_pow, mul_pow]
                ring
          _ = chiPoly F a b k t u u * Lam := by rw [chiPoly_self F a b k t (s := u) hu]
      have hs_eq : s = u + 1 := by omega
      rw [← heq, hs_eq, h1]
  · have hsu : s ≤ u := by omega
    have hGs_dvd : G_M ^ (s - 1) ∣ G_M ^ s := ⟨G_M, by rw [← pow_succ, Nat.sub_add_cancel hs]⟩
    have h1 : (chiPoly F a b k t (s - 1) u * Lam) %ₘ (G_M ^ (s - 1)) =
        (∑ i ∈ Finset.range (s - 1),
          (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
            Lam ^ (s - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i) %ₘ (G_M ^ (s - 1)) := by
      rw [chiPoly_def, ite_eq_right (not_lt.mpr hgt.le), modByMonic_mul_left_qi _ Lam hGs1,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his : i < s - 1 := Finset.mem_range.mp hi
      have hsi : s - i = (s - 1 - i) + 1 := by omega
      rw [hsi, pow_succ]
      ring
    have h2 : (chiPoly F a b k t s u) %ₘ (G_M ^ (s - 1)) =
        (∑ i ∈ Finset.range (s - 1),
          (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
            Lam ^ (s - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i) %ₘ (G_M ^ (s - 1)) := by
      rw [chiPoly_def, ite_eq_right (not_lt.mpr hsu),
        modByMonic_modByMonic_of_dvd_qi _ hGs1 hGs_dvd]
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      have hm1 : m + 1 - 1 = m := by omega
      rw [hm1, Finset.sum_range_succ, Polynomial.add_modByMonic]
      have hmod0 : ((Nat.choose u m : (MvPolynomial (Unknown k t) F)[X]) *
            errorLocatorVarPoly F k t ^ (m + 1 - m) *
            ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - m) *
            symbolicErrorEvaluator F a b k t ^ m *
            ((supportVanishingPoly a).map MvPolynomial.C) ^ m) %ₘ (G_M ^ m) = 0 := by
        refine (Polynomial.modByMonic_eq_zero_iff_dvd (hG.pow m)).mpr ?_
        exact dvd_mul_left (G_M ^ m) _
      rw [hmod0, add_zero]
    exact h1.trans h2.symm

/-- Exact factorization `χ(s - 1, u) χ(1, 0) - χ(s, u) = M_{s, u} * G^{s - 1}` for `1 ≤ s`. -/
theorem chiPoly_mul_chiPoly_one_zero_sub_eq_mPoly_mul (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) (k t : ℕ) {s : ℕ} (hs : 1 ≤ s) (u : ℕ) :
    chiPoly F a b k t (s - 1) u * chiPoly F a b k t 1 0 - chiPoly F a b k t s u =
      mPoly F a b k t s u * (((supportVanishingPoly a).map MvPolynomial.C) ^ (s - 1)) := by
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hGs1 : (G_M ^ (s - 1)).Monic := ((monic_supportVanishingPoly a).map _).pow (s - 1)
  let D := chiPoly F a b k t (s - 1) u * chiPoly F a b k t 1 0 - chiPoly F a b k t s u
  have hdiv := Polynomial.modByMonic_add_div D (G_M ^ (s - 1))
  have hrem : D %ₘ (G_M ^ (s - 1)) = 0 := by
    rw [Polynomial.sub_modByMonic _ _ (G_M ^ (s - 1)),
      chiPoly_mul_chiPoly_one_zero_mod_eq F a b k t hs u, sub_self]
  rw [hrem, zero_add, mul_comm] at hdiv
  rw [mPoly_def]
  exact hdiv.symm

/-- For injective evaluation support `a : Fin n → F`, a graded monomial order `m`, `2 ≤ k`,
`t + k ≤ n`, `2 ≤ s`, and `u ≤ powerMaxIndex n k t (s - 1)`, every coefficient of
`mPoly F a b k t s u` lies in `dGroebnerSpan m (s + 1) (bilinearSystemList a b k t)`. -/
theorem coeffInIdeal_mPoly {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ}
    (hk : 2 ≤ k) (htk : t + k ≤ n)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m)
    {s u : ℕ} (hs : 2 ≤ s) (hu : u ≤ powerMaxIndex n k t (s - 1)) :
    coeffInIdeal (mPoly F a b k t s u)
      (dGroebnerSpan m (s + 1) (bilinearSystemList a b k t)) := by
  have hmix := coeffInIdeal_chiPoly_mixed ha b hk htk hm
    (s₁ := s - 1) (s₂ := 1) (u₁ := u) (u₂ := 0) (by omega) le_rfl hu (Nat.zero_le _)
  have hs_eq : s - 1 + 1 = s := by omega
  rw [hs_eq, add_zero] at hmix
  have hGs1_eq : (((supportVanishingPoly a).map MvPolynomial.C) ^ (s - 1) :
      (MvPolynomial (Unknown k t) F)[X]) =
      ((supportVanishingPoly a) ^ (s - 1)).map MvPolynomial.C :=
    (Polynomial.map_pow _ _).symm
  rw [mPoly_def, hGs1_eq]
  exact hmix.divByMonic_map_C ((monic_supportVanishingPoly a).pow (s - 1))

/-- Every coefficient of `mPoly F a b k t s u` has total degree at most `s` when `1 ≤ s`. -/
theorem coeffTotalDegreeLE_mPoly (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t : ℕ) {s : ℕ} (hs : 1 ≤ s) (u : ℕ) :
    coeffTotalDegreeLE s (mPoly F a b k t s u) := by
  have h1 : coeffTotalDegreeLE s (chiPoly F a b k t (s - 1) u * chiPoly F a b k t 1 0) := by
    have hmul := (coeffTotalDegreeLE_chiPoly F a b k t (s - 1) u).mul
      (coeffTotalDegreeLE_chiPoly F a b k t 1 0)
    have hss : s - 1 + 1 = s := Nat.sub_add_cancel hs
    rwa [hss] at hmul
  have h2 : coeffTotalDegreeLE s (chiPoly F a b k t s u) :=
    coeffTotalDegreeLE_chiPoly F a b k t s u
  have hsub : coeffTotalDegreeLE s
      (chiPoly F a b k t (s - 1) u * chiPoly F a b k t 1 0 - chiPoly F a b k t s u) := by
    intro d
    rw [Polynomial.coeff_sub]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (h1 d) (h2 d))
  have hGs1_eq : (((supportVanishingPoly a).map MvPolynomial.C) ^ (s - 1) :
      (MvPolynomial (Unknown k t) F)[X]) =
      ((supportVanishingPoly a) ^ (s - 1)).map MvPolynomial.C :=
    (Polynomial.map_pow _ _).symm
  rw [mPoly_def, hGs1_eq]
  exact hsub.divByMonic_map_C ((monic_supportVanishingPoly a).pow (s - 1))

private def restrictVarsSubmoduleQI (F : Type*) [Field F] {σ : Type*} (S : Finset σ) :
    Submodule F (MvPolynomial σ F) where
  carrier := { p | p.vars ⊆ S }
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    classical
    exact (MvPolynomial.vars_add_subset p q).trans (Finset.union_subset hp hq)
  smul_mem' c {p} hp := by
    classical
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset (by rw [MvPolynomial.vars_C]; exact Finset.empty_subset _) hp)

/-- Every coefficient of `mPoly F a b k t s u` depends only on the error-locator unknowns
`Sum.inr j`. -/
theorem vars_coeff_mPoly_subset (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t s u d : ℕ) :
    ((mPoly F a b k t s u).coeff d).vars ⊆ Finset.image Sum.inr Finset.univ := by
  let S := Finset.image (Sum.inr : Fin t → Unknown k t) Finset.univ
  let D := chiPoly F a b k t (s - 1) u * chiPoly F a b k t 1 0 - chiPoly F a b k t s u
  have hGs1_eq : (((supportVanishingPoly a).map MvPolynomial.C) ^ (s - 1) :
      (MvPolynomial (Unknown k t) F)[X]) =
      ((supportVanishingPoly a) ^ (s - 1)).map MvPolynomial.C :=
    (Polynomial.map_pow _ _).symm
  have hD : coeffInIdeal D (restrictVarsSubmoduleQI F S) := by
    intro r
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [D, Nat.zero_sub]
      rw [Polynomial.coeff_sub, sub_eq_add_neg]
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · rw [Polynomial.coeff_mul]
        refine (MvPolynomial.vars_sum_subset _ _).trans ?_
        rw [Finset.biUnion_subset]
        intro x _
        exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          (vars_coeff_chiPoly_subset F a b k t 0 u x.1)
          (vars_coeff_chiPoly_subset F a b k t 1 0 x.2))
      · exact (MvPolynomial.vars_neg _).subset.trans
          (vars_coeff_chiPoly_subset F a b k t 0 u r)
    · have hvars := vars_coeff_chiPoly_mixed_subset F a b k t (s - 1) 1 u 0 r
      rw [Nat.sub_add_cancel hs, add_zero] at hvars
      exact hvars
  rw [mPoly_def, hGs1_eq]
  exact hD.divByMonic_map_C ((monic_supportVanishingPoly a).pow (s - 1)) d

end QuotientIdentities

end Papers.arxiv_2102_02544
