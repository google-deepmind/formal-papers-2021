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

public import Papers.arxiv_2102_02544.PowerDecoding

/-!
# Main Gröbner Basis Degree-Fall Theorem

This module formalizes Lemma 8 (`coeffInIdeal_chiPoly_sub_and_high`), Theorem 5
(`coeffInIdeal_chiPolyHigh`, `coeffInIdeal_chiPoly_mixed`, `coeffInIdeal_chiPolyHigh_and_mixed`),
and the total-degree and variable-support properties of the mixed identities
(`coeffTotalDegreeLE_chiPoly_mixed`, `vars_coeff_chiPoly_mixed_subset`) from Sections 3.2 and 3.3
of Bardet, Mora, and Tillich (`arXiv:2102.02544v3`).

## Main declarations

- `Papers.«arxiv-2102.02544».coeffInIdeal_chiPoly_sub_and_high`,
- `Papers.«arxiv-2102.02544».coeffInIdeal_chiPolyHigh`,
- `Papers.«arxiv-2102.02544».coeffInIdeal_chiPoly_mixed`,
- `Papers.«arxiv-2102.02544».coeffInIdeal_chiPolyHigh_and_mixed`,
- `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_chiPoly_mixed`,
- `Papers.«arxiv-2102.02544».vars_coeff_chiPoly_mixed_subset`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`, Sections 3.2 and 3.3):
  - Lemma 8 (`\label{lem:main}`, equations `\label{eq:basic}` and `\label{eq:high}`):
    `Papers.«arxiv-2102.02544».coeffInIdeal_chiPoly_sub_and_high`.
  - Theorem 5 (`\label{th:main}`, equations `\label{eq:highcoeff}` and `\label{eq:mixed}`, total
    degree bound $s_1 + s_2$, and dependence on $\lambda_i$ only):
    `Papers.«arxiv-2102.02544».coeffInIdeal_chiPolyHigh`,
    `Papers.«arxiv-2102.02544».coeffInIdeal_chiPoly_mixed`,
    `Papers.«arxiv-2102.02544».coeffInIdeal_chiPolyHigh_and_mixed`,
    `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_chiPoly_mixed`,
    `Papers.«arxiv-2102.02544».vars_coeff_chiPoly_mixed_subset`.

## Formalization Notes

Theorem 5 (`\label{th:main}`) states "nonnegative integers $s, s'$", whereas its proof assumes
positive integers $s_1, s_2 \ge 1$ and at $s = 0, s' = 1$ we have
$\chi(0, 0)\chi(1, 0) - \chi(1, 0) = -\Lambda \notin_{\mathrm{coef}} \mathcal{I}_2$; both Lemma 8
and Theorem 5 also rely on the fixed-point stopping criterion of `dGroebnerBasis`. See
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators

/-! ### 1. Inductive step in degree `s + 1` -/

section MainLemma

private def lowPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) : A[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (Q.coeff i)

private lemma coeff_lowPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) (i : ℕ) :
    (lowPart d Q).coeff i = if i ≤ d then Q.coeff i else 0 := by
  change (Polynomial.lcoeff A i)
      (∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (Q.coeff j)) = _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hi : i ≤ d
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      exact ite_eq_right (fun h ↦ absurd h hbi)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have hb' := Finset.mem_range.mp hb
    omega

private lemma lowPart_add_highPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) :
    lowPart d Q + highPart d Q = Q := by
  ext i
  rw [Polynomial.coeff_add, coeff_lowPart, coeff_highPart]
  by_cases h1 : i ≤ d <;> by_cases h2 : d < i
  · omega
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

private lemma degree_lowPart_le {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) :
    (lowPart d Q).degree ≤ d := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro i hi
  rw [Nat.cast_lt] at hi
  rw [coeff_lowPart, ite_eq_right (by omega)]

private lemma modByMonic_modByMonic_mt {R : Type*} [CommRing R] (A : R[X]) {H : R[X]}
    (hH : H.Monic) :
    (A %ₘ H) %ₘ H = A %ₘ H := by
  nontriviality R
  exact (Polynomial.modByMonic_eq_self_iff hH).mpr (Polynomial.degree_modByMonic_lt A hH)

private lemma coeffTotalDegreeLE_pow_aux {σ F : Type*} [CommSemiring F] {d : ℕ}
    {Q : Polynomial (MvPolynomial σ F)} (hQ : coeffTotalDegreeLE d Q) (m : ℕ) :
    coeffTotalDegreeLE (m * d) (Q ^ m) := by
  induction m with
  | zero =>
    intro i
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hQ

private lemma coeffTotalDegreeLE_sum_aux {σ F ι : Type*} [CommSemiring F] (s : Finset ι) {d : ℕ}
    (Q : ι → Polynomial (MvPolynomial σ F)) (hQ : ∀ i ∈ s, coeffTotalDegreeLE d (Q i)) :
    coeffTotalDegreeLE d (∑ i ∈ s, Q i) := by
  intro k
  change ((Polynomial.lcoeff (MvPolynomial σ F) k) (∑ i ∈ s, Q i)).totalDegree ≤ d
  rw [map_sum]
  exact MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ hQ i hi k

private lemma coeffTotalDegreeLE_natCast_aux {σ F : Type*} [CommSemiring F] (c : ℕ) :
    coeffTotalDegreeLE 0 (c : Polynomial (MvPolynomial σ F)) := by
  intro i
  rw [← map_natCast Polynomial.C c, Polynomial.coeff_C]
  split_ifs
  · rw [← map_natCast MvPolynomial.C c, MvPolynomial.totalDegree_C]
  · simp

private lemma coeffTotalDegreeLE_add_aux {σ F : Type*} [CommSemiring F] {d : ℕ}
    {P Q : Polynomial (MvPolynomial σ F)}
    (hP : coeffTotalDegreeLE d P) (hQ : coeffTotalDegreeLE d Q) :
    coeffTotalDegreeLE d (P + Q) := by
  intro i
  rw [Polynomial.coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hP i) (hQ i))

private lemma coeffTotalDegreeLE_sub_aux {σ F : Type*} [CommRing F] {d : ℕ}
    {P Q : Polynomial (MvPolynomial σ F)}
    (hP : coeffTotalDegreeLE d P) (hQ : coeffTotalDegreeLE d Q) :
    coeffTotalDegreeLE d (P - Q) := by
  intro i
  rw [Polynomial.coeff_sub]
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hP i) (hQ i))

private lemma coeffTotalDegreeLE_keyEquation_sub_omega (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) (k t : ℕ) :
    coeffTotalDegreeLE 2
      (errorLocatorVarPoly F k t * messagePoly F k t -
        errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C -
        symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C) := by
  have hLam : coeffTotalDegreeLE 1 (errorLocatorVarPoly F k t) :=
    totalDegree_coeff_errorLocatorVarPoly_le F k t
  have hP : coeffTotalDegreeLE 1 (messagePoly F k t) := totalDegree_coeff_messagePoly_le F k t
  have hOmega : coeffTotalDegreeLE 1 (symbolicErrorEvaluator F a b k t) :=
    coeffTotalDegreeLE_symbolicErrorEvaluator F a b k t
  have hR : coeffTotalDegreeLE 0 ((lagrangeInterpPoly a b).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)) := by
    intro d
    rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
  have hG : coeffTotalDegreeLE 0 ((supportVanishingPoly a).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)) := by
    intro d
    rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
  have h1 : coeffTotalDegreeLE 2 (errorLocatorVarPoly F k t * messagePoly F k t) :=
    hLam.mul hP
  have h2 : coeffTotalDegreeLE 2
      (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C) := by
    intro d
    exact (hLam.mul hR d).trans (by omega)
  have h3 : coeffTotalDegreeLE 2
      (symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C) := by
    intro d
    exact (hOmega.mul hG d).trans (by omega)
  exact coeffTotalDegreeLE_sub_aux (coeffTotalDegreeLE_sub_aux h1 h2) h3

/-- For injective evaluation support `a : Fin n → F`, a graded monomial order `m`, `2 ≤ k`,
`t + k ≤ n`, `1 ≤ s`, and `u < powerMaxIndex n k t s`, both
`χ(s, u) P - χ(s, u + 1)` and `χ(s, u + 1)_H` have all coefficients in
`dGroebnerSpan m (s + 1) (bilinearSystemList a b k t)`. -/
theorem coeffInIdeal_chiPoly_sub_and_high {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ}
    (hk : 2 ≤ k) (htk : t + k ≤ n)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m)
    {s u : ℕ} (hs : 1 ≤ s) (hu : u < powerMaxIndex n k t s) :
    coeffInIdeal (chiPoly F a b k t s u * messagePoly F k t - chiPoly F a b k t s (u + 1))
        (dGroebnerSpan m (s + 1) (bilinearSystemList a b k t)) ∧
      coeffInIdeal (chiPolyHigh F a b k t s (u + 1))
        (dGroebnerSpan m (s + 1) (bilinearSystemList a b k t)) := by
  let I := dGroebnerSpan m (s + 1) (bilinearSystemList a b k t)
  let Lam := errorLocatorVarPoly F k t
  let P := messagePoly F k t
  let R_M := (lagrangeInterpPoly a b).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  let Omega := symbolicErrorEvaluator F a b k t
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hG : G_M.Monic := (monic_supportVanishingPoly a).map _
  have hGs : (G_M ^ s).Monic := hG.pow s
  have hGs_eq : G_M ^ s = ((supportVanishingPoly a) ^ s).map MvPolynomial.C := by
    simp [G_M, Polynomial.map_pow]
  have hts : s * t + 1 ≤ s * n := by nlinarith
  have hP_deg : coeffTotalDegreeLE 1 P := totalDegree_coeff_messagePoly_le F k t
  have hLam_deg : coeffTotalDegreeLE 1 Lam := totalDegree_coeff_errorLocatorVarPoly_le F k t
  have hOmega_deg : coeffTotalDegreeLE 1 Omega :=
    coeffTotalDegreeLE_symbolicErrorEvaluator F a b k t
  have hR_deg : coeffTotalDegreeLE 0 R_M := fun d ↦ by
    rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
  have hG_deg : coeffTotalDegreeLE 0 G_M := fun d ↦ by
    rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
  have hrel_mem : coeffInIdeal (Lam * P - Lam * R_M - Omega * G_M) I :=
    coeffInIdeal_keyEquation_sub_symbolicErrorEvaluator ha b htk hm (by omega : 2 ≤ s + 1)
  have hrel_deg : coeffTotalDegreeLE 2 (Lam * P - Lam * R_M - Omega * G_M) :=
    coeffTotalDegreeLE_keyEquation_sub_omega F a b k t
  induction u with
  | zero =>
    have h0s : 0 < s := by omega
    have hdiff_eq := chiPoly_mul_messagePoly_sub_succ_of_lt F a b k t h0s
    have hfac_deg : coeffTotalDegreeLE (s - 1)
        (Lam ^ (s - 0 - 1) * (Lam * R_M + Omega * G_M) ^ 0) := by
      have hs1 : s - 0 - 1 = s - 1 := by omega
      rw [hs1, pow_zero, mul_one]
      intro d
      have := coeffTotalDegreeLE_pow_aux hLam_deg (s - 1) d
      omega
    have hdiff_mem : coeffInIdeal (chiPoly F a b k t s 0 * P - chiPoly F a b k t s 1) I := by
      rw [hdiff_eq]
      exact hrel_mem.mul_of_coeffTotalDegreeLE_left hm (s + 1) (bilinearSystemList a b k t)
        hrel_deg hfac_deg (by omega)
    refine ⟨hdiff_mem, ?_⟩
    intro d
    rw [chiPolyHigh_def, coeff_highPart]
    split_ifs with hd
    · have hchi0 : chiPoly F a b k t s 0 = Lam ^ s := by
        rw [chiPoly_def, ite_eq_left h0s, Finset.range_one, Finset.sum_singleton]
        simp [Lam]
      have hdeg0 : (chiPoly F a b k t s 0 * P).degree ≤
          ((t * s + 1 * (k - 1) : ℕ) : WithBot ℕ) := by
        rw [hchi0]
        have hLam_pow : (Lam ^ s).natDegree ≤ t * s :=
          (Polynomial.natDegree_pow_le).trans
            (by rw [natDegree_errorLocatorVarPoly, mul_comm])
        have hP_nat : P.natDegree ≤ k - 1 := natDegree_messagePoly_le F k t
        have hmul_nat : (Lam ^ s * P).natDegree ≤ t * s + 1 * (k - 1) :=
          (Polynomial.natDegree_mul_le).trans (by omega)
        by_cases h0 : Lam ^ s * P = 0
        · rw [h0, Polynomial.degree_zero]
          exact bot_le
        · rw [Polynomial.degree_eq_natDegree h0]
          exact Nat.cast_le.mpr hmul_nat
      have hzero : (chiPoly F a b k t s 0 * P).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (hdeg0.trans_lt (Nat.cast_lt.mpr hd))
      have hsub := hdiff_mem d
      rw [Polynomial.coeff_sub, hzero, zero_sub] at hsub
      have hneg := neg_mem hsub
      rwa [neg_neg] at hneg
    · exact zero_mem I
  | succ u ih =>
    have ⟨_, hIH_high⟩ := ih (Nat.lt_of_succ_lt hu)
    let v := u + 1
    have hv_bound : s * t + (v + 1) * (k - 1) ≤ s * n - 1 :=
      (le_powerMaxIndex_iff hk hts).mp (Nat.succ_le_of_lt hu)
    let d₀ := t * s + v * (k - 1)
    have hlow_mul_deg : (lowPart d₀ (chiPoly F a b k t s v) * P).degree <
        ((t * s + (v + 1) * (k - 1) + 1 : ℕ) : WithBot ℕ) := by
      calc
        (lowPart d₀ (chiPoly F a b k t s v) * P).degree
          ≤ (lowPart d₀ (chiPoly F a b k t s v)).degree + P.degree := Polynomial.degree_mul_le _ _
        _ ≤ (d₀ : WithBot ℕ) + P.degree := add_le_add (degree_lowPart_le d₀ _) le_rfl
        _ < (d₀ : WithBot ℕ) + (k : WithBot ℕ) :=
            WithBot.add_lt_add_left WithBot.coe_ne_bot (degree_messagePoly_lt F k t)
        _ = ((d₀ + k : ℕ) : WithBot ℕ) := by norm_cast
        _ ≤ ((t * s + (v + 1) * (k - 1) + 1 : ℕ) : WithBot ℕ) := by
            rw [Nat.cast_le]
            have hmul : (v + 1) * (k - 1) = v * (k - 1) + (k - 1) := by ring
            omega
    have hhigh_mul_mem : coeffInIdeal (chiPolyHigh F a b k t s v * P) I :=
      hIH_high.mul_of_coeffTotalDegreeLE hm (s + 1) (bilinearSystemList a b k t)
        (coeffTotalDegreeLE_chiPolyHigh F a b k t s v) hP_deg le_rfl
    have hdiff_mem : coeffInIdeal (chiPoly F a b k t s v * P - chiPoly F a b k t s (v + 1)) I := by
      by_cases hvs : v < s
      · rw [chiPoly_mul_messagePoly_sub_succ_of_lt F a b k t hvs]
        have hLR_deg : coeffTotalDegreeLE 1 (Lam * R_M + Omega * G_M) := by
          refine coeffTotalDegreeLE_add_aux ?_ ?_
          · intro d; exact (hLam_deg.mul hR_deg d).trans (by omega)
          · intro d; exact (hOmega_deg.mul hG_deg d).trans (by omega)
        have hfac_deg : coeffTotalDegreeLE (s - 1)
            (Lam ^ (s - v - 1) * (Lam * R_M + Omega * G_M) ^ v) := by
          have h1 := (coeffTotalDegreeLE_pow_aux hLam_deg (s - v - 1)).mul
            (coeffTotalDegreeLE_pow_aux hLR_deg v)
          have hsum : (s - v - 1) * 1 + v * 1 = s - 1 := by omega
          rwa [hsum] at h1
        exact hrel_mem.mul_of_coeffTotalDegreeLE_left hm (s + 1) (bilinearSystemList a b k t)
          hrel_deg hfac_deg (by omega)
      · have hsv : s ≤ v := not_lt.mp hvs
        have hmod_eq := chiPoly_mul_messagePoly_sub_succ_mod_of_ge F a b k t hsv
        let B := ∑ i ∈ Finset.range s,
          (Nat.choose v i : (MvPolynomial (Unknown k t) F)[X]) *
            Lam ^ (s - 1 - i) * R_M ^ (v - i) * Omega ^ i * G_M ^ i
        have hB_deg : coeffTotalDegreeLE (s - 1) B := by
          refine coeffTotalDegreeLE_sum_aux _ _ fun i hi ↦ ?_
          have his : i < s := Finset.mem_range.mp hi
          have h1 : coeffTotalDegreeLE (s - 1 - i)
              ((Nat.choose v i : (MvPolynomial (Unknown k t) F)[X]) * Lam ^ (s - 1 - i)) := by
            intro d
            have := (coeffTotalDegreeLE_natCast_aux (σ := Unknown k t) (F := F)
              (Nat.choose v i)).mul (coeffTotalDegreeLE_pow_aux hLam_deg (s - 1 - i)) d
            omega
          have h2 : coeffTotalDegreeLE (s - 1 - i)
              ((Nat.choose v i : (MvPolynomial (Unknown k t) F)[X]) *
                Lam ^ (s - 1 - i) * R_M ^ (v - i)) := by
            intro d
            have := h1.mul (coeffTotalDegreeLE_pow_aux hR_deg (v - i)) d
            omega
          have h3 : coeffTotalDegreeLE (s - 1 - i + i)
              ((Nat.choose v i : (MvPolynomial (Unknown k t) F)[X]) *
                Lam ^ (s - 1 - i) * R_M ^ (v - i) * Omega ^ i) := by
            intro d
            have := h2.mul (coeffTotalDegreeLE_pow_aux hOmega_deg i) d
            omega
          have h4 : coeffTotalDegreeLE (s - 1 - i + i)
              ((Nat.choose v i : (MvPolynomial (Unknown k t) F)[X]) *
                Lam ^ (s - 1 - i) * R_M ^ (v - i) * Omega ^ i * G_M ^ i) := by
            intro d
            have := h3.mul (coeffTotalDegreeLE_pow_aux hG_deg i) d
            omega
          have hsum : s - 1 - i + i = s - 1 := by omega
          rwa [hsum] at h4
        have hmod_rhs_mem : coeffInIdeal
            (((Lam * P - Lam * R_M - Omega * G_M) * B) %ₘ (((supportVanishingPoly a) ^ s).map
              MvPolynomial.C)) I :=
          (hrel_mem.mul_of_coeffTotalDegreeLE hm (s + 1) (bilinearSystemList a b k t)
            hrel_deg hB_deg (by omega)).modByMonic_map_C ((monic_supportVanishingPoly a).pow s)
        have hmod_lhs_mem : coeffInIdeal
            ((chiPoly F a b k t s v * P - chiPoly F a b k t s (v + 1)) %ₘ (G_M ^ s)) I := by
          rw [hmod_eq, hGs_eq]
          exact hmod_rhs_mem
        have hlow_mod_self : (lowPart d₀ (chiPoly F a b k t s v) * P) %ₘ (G_M ^ s) =
            lowPart d₀ (chiPoly F a b k t s v) * P := by
          refine (Polynomial.modByMonic_eq_self_iff hGs).mpr ?_
          rw [Polynomial.degree_pow, (monic_supportVanishingPoly a).degree_map _,
            degree_supportVanishingPoly, Fintype.card_fin, nsmul_eq_mul]
          refine hlow_mul_deg.trans_le ?_
          rw [← Nat.cast_mul]
          exact Nat.cast_le.mpr (by have : s * t = t * s := mul_comm s t; omega)
        have hsucc_mod_self : chiPoly F a b k t s (v + 1) %ₘ (G_M ^ s) =
            chiPoly F a b k t s (v + 1) := by
          rw [chiPoly_def, ite_eq_right (by omega : ¬ v + 1 < s), modByMonic_modByMonic_mt _ hGs]
        have hhigh_mod_mem : coeffInIdeal ((chiPolyHigh F a b k t s v * P) %ₘ (G_M ^ s)) I := by
          rw [hGs_eq]
          exact hhigh_mul_mem.modByMonic_map_C ((monic_supportVanishingPoly a).pow s)
        have hdecomp : chiPoly F a b k t s v * P - chiPoly F a b k t s (v + 1) =
            (chiPoly F a b k t s v * P - chiPoly F a b k t s (v + 1)) %ₘ (G_M ^ s) +
              chiPolyHigh F a b k t s v * P -
              (chiPolyHigh F a b k t s v * P) %ₘ (G_M ^ s) := by
          have hmod_expand :
              (chiPoly F a b k t s v * P - chiPoly F a b k t s (v + 1)) %ₘ (G_M ^ s) =
                lowPart d₀ (chiPoly F a b k t s v) * P +
                  (chiPolyHigh F a b k t s v * P) %ₘ (G_M ^ s) -
                  chiPoly F a b k t s (v + 1) := by
            conv_lhs =>
              rw [← lowPart_add_highPart d₀ (chiPoly F a b k t s v), add_mul,
                Polynomial.sub_modByMonic _ _ (G_M ^ s), Polynomial.add_modByMonic,
                hlow_mod_self, hsucc_mod_self, ← chiPolyHigh_def F a b k t s v]
          have hsplit_lhs : chiPoly F a b k t s v * P - chiPoly F a b k t s (v + 1) =
              lowPart d₀ (chiPoly F a b k t s v) * P +
                chiPolyHigh F a b k t s v * P -
                chiPoly F a b k t s (v + 1) := by
            conv_lhs =>
              rw [← lowPart_add_highPart d₀ (chiPoly F a b k t s v), add_mul,
                ← chiPolyHigh_def F a b k t s v]
          rw [hmod_expand, hsplit_lhs]
          ring
        rw [hdecomp]
        exact (hmod_lhs_mem.add hhigh_mul_mem).sub hhigh_mod_mem
    refine ⟨hdiff_mem, ?_⟩
    intro d
    rw [chiPolyHigh_def, coeff_highPart]
    split_ifs with hd
    · have hzero_low : (lowPart d₀ (chiPoly F a b k t s v) * P).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (hlow_mul_deg.trans_le (Nat.cast_le.mpr hd))
      have hsplit_v : chiPoly F a b k t s v * P =
          lowPart d₀ (chiPoly F a b k t s v) * P + chiPolyHigh F a b k t s v * P := by
        conv_lhs =>
          rw [← lowPart_add_highPart d₀ (chiPoly F a b k t s v), add_mul,
            ← chiPolyHigh_def F a b k t s v]
      have hsucc_eq : chiPoly F a b k t s (v + 1) =
          lowPart d₀ (chiPoly F a b k t s v) * P +
            chiPolyHigh F a b k t s v * P -
            (chiPoly F a b k t s v * P - chiPoly F a b k t s (v + 1)) := by
        rw [← hsplit_v]
        ring
      rw [hsucc_eq, Polynomial.coeff_sub, Polynomial.coeff_add, hzero_low, zero_add]
      exact sub_mem (hhigh_mul_mem d) (hdiff_mem d)
    · exact zero_mem I

end MainLemma

/-! ### 2. High-degree and mixed Gröbner span identities -/

section MainTheorem

/-- For injective evaluation support `a : Fin n → F`, a graded monomial order `m`, `2 ≤ k`,
`t + k ≤ n`, `1 ≤ s`, and `u ≤ powerMaxIndex n k t s`, every coefficient of
`chiPolyHigh F a b k t s u` lies in `dGroebnerSpan m (s + 1) (bilinearSystemList a b k t)`. -/
theorem coeffInIdeal_chiPolyHigh {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ}
    (hk : 2 ≤ k) (htk : t + k ≤ n)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m)
    {s u : ℕ} (hs : 1 ≤ s) (hu : u ≤ powerMaxIndex n k t s) :
    coeffInIdeal (chiPolyHigh F a b k t s u)
      (dGroebnerSpan m (s + 1) (bilinearSystemList a b k t)) := by
  rcases Nat.eq_zero_or_pos u with rfl | hupos
  · intro d
    rw [chiPolyHigh_def, coeff_highPart]
    split_ifs with hd
    · have hchi0 : chiPoly F a b k t s 0 = errorLocatorVarPoly F k t ^ s := by
        rw [chiPoly_def, ite_eq_left (by omega : 0 < s), Finset.range_one, Finset.sum_singleton]
        simp
      have hdeg0 : (chiPoly F a b k t s 0).natDegree ≤ t * s + 0 * (k - 1) := by
        rw [hchi0]
        refine (Polynomial.natDegree_pow_le).trans ?_
        rw [natDegree_errorLocatorVarPoly, mul_comm]
        omega
      have hzero : (chiPoly F a b k t s 0).coeff d = 0 := by
        by_cases h0 : chiPoly F a b k t s 0 = 0
        · simp [h0]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg0.trans_lt hd)
      rw [hzero]
      exact zero_mem _
    · exact zero_mem _
  · obtain ⟨r, rfl⟩ : ∃ r, u = r + 1 := ⟨u - 1, by omega⟩
    exact (coeffInIdeal_chiPoly_sub_and_high ha b hk htk hm hs
      (Nat.lt_of_succ_le hu)).2

private lemma coeffTotalDegreeLE.mono {σ F : Type*} [CommSemiring F] {d₁ d₂ : ℕ}
    {Q : Polynomial (MvPolynomial σ F)} (hQ : coeffTotalDegreeLE d₁ Q) (h : d₁ ≤ d₂) :
    coeffTotalDegreeLE d₂ Q :=
  fun i ↦ (hQ i).trans h

private lemma coeffInIdeal_chiPoly_mul_zero_case {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ}
    (hk : 2 ≤ k) (htk : t + k ≤ n)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m)
    {s₁ s₂ u₁ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hu₁ : u₁ ≤ powerMaxIndex n k t s₁) :
    coeffInIdeal
      (chiPoly F a b k t s₁ u₁ * chiPoly F a b k t s₂ 0 - chiPoly F a b k t (s₁ + s₂) u₁)
      (dGroebnerSpan m (s₁ + s₂ + 1) (bilinearSystemList a b k t)) := by
  let I := dGroebnerSpan m (s₁ + s₂ + 1) (bilinearSystemList a b k t)
  let P := messagePoly F k t
  have hP_deg : coeffTotalDegreeLE 1 P := totalDegree_coeff_messagePoly_le F k t
  have htn : t + 1 ≤ n := by omega
  have hdeg_gen : ∀ f ∈ bilinearSystemList a b k t, f.totalDegree ≤ s₁ + 1 := by
    intro f hf
    obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b k t f).mp hf
    exact (totalDegree_bilinearSystemEq_le a b k t l).trans (by omega)
  have hmono : dGroebnerSpan m (s₁ + 1) (bilinearSystemList a b k t) ≤ I :=
    dGroebnerSpan_mono_degree hm (by omega) hdeg_gen
  induction u₁ with
  | zero =>
    have h0_s₁ : chiPoly F a b k t s₁ 0 = errorLocatorVarPoly F k t ^ s₁ := by
      rw [chiPoly_def, ite_eq_left (by omega : 0 < s₁), Finset.range_one, Finset.sum_singleton]
      simp
    have h0_s₂ : chiPoly F a b k t s₂ 0 = errorLocatorVarPoly F k t ^ s₂ := by
      rw [chiPoly_def, ite_eq_left (by omega : 0 < s₂), Finset.range_one, Finset.sum_singleton]
      simp
    have h0_sum : chiPoly F a b k t (s₁ + s₂) 0 = errorLocatorVarPoly F k t ^ (s₁ + s₂) := by
      rw [chiPoly_def, ite_eq_left (by omega : 0 < s₁ + s₂), Finset.range_one,
        Finset.sum_singleton]
      simp
    rw [h0_s₁, h0_s₂, h0_sum, ← pow_add, sub_self]
    exact coeffInIdeal_zero I
  | succ r ih =>
    have hr_le : r ≤ powerMaxIndex n k t s₁ := Nat.le_of_succ_le hu₁
    have hIH := ih hr_le
    have hsum_bound : r + 1 + 0 ≤ powerMaxIndex n k t (s₁ + s₂) :=
      powerMaxIndex_add_le_powerMaxIndex_add hk hs₁ hs₂ htn hu₁ (Nat.zero_le _)
    have hL1 : coeffInIdeal (chiPoly F a b k t s₁ r * P - chiPoly F a b k t s₁ (r + 1)) I :=
      fun d ↦ hmono ((coeffInIdeal_chiPoly_sub_and_high ha b hk htk hm hs₁
        (Nat.lt_of_succ_le hu₁)).1 d)
    have hL2 : coeffInIdeal
        (chiPoly F a b k t (s₁ + s₂) r * P - chiPoly F a b k t (s₁ + s₂) (r + 1)) I :=
      (coeffInIdeal_chiPoly_sub_and_high ha b hk htk hm (by omega : 1 ≤ s₁ + s₂)
        (by omega : r < powerMaxIndex n k t (s₁ + s₂))).1
    have hmulP : coeffInIdeal
        (P * (chiPoly F a b k t s₁ r * chiPoly F a b k t s₂ 0 -
          chiPoly F a b k t (s₁ + s₂) r)) I :=
      hIH.mul_of_coeffTotalDegreeLE_left hm (s₁ + s₂ + 1) (bilinearSystemList a b k t)
        (coeffTotalDegreeLE_sub_aux
          ((coeffTotalDegreeLE_chiPoly F a b k t s₁ r).mul
            (coeffTotalDegreeLE_chiPoly F a b k t s₂ 0))
          (coeffTotalDegreeLE_chiPoly F a b k t (s₁ + s₂) r))
        hP_deg le_rfl
    have hmulChi2 : coeffInIdeal
        ((chiPoly F a b k t s₁ r * P - chiPoly F a b k t s₁ (r + 1)) *
          chiPoly F a b k t s₂ 0) I :=
      hL1.mul_of_coeffTotalDegreeLE hm (s₁ + s₂ + 1) (bilinearSystemList a b k t)
        (coeffTotalDegreeLE_sub_aux
          ((coeffTotalDegreeLE_chiPoly F a b k t s₁ r).mul hP_deg)
          ((coeffTotalDegreeLE_chiPoly F a b k t s₁ (r + 1)).mono (by omega)))
        (coeffTotalDegreeLE_chiPoly F a b k t s₂ 0)
        (by omega)
    have hid : chiPoly F a b k t s₁ (r + 1) * chiPoly F a b k t s₂ 0 -
          chiPoly F a b k t (s₁ + s₂) (r + 1) =
        P * (chiPoly F a b k t s₁ r * chiPoly F a b k t s₂ 0 -
              chiPoly F a b k t (s₁ + s₂) r) -
          (chiPoly F a b k t s₁ r * P - chiPoly F a b k t s₁ (r + 1)) *
            chiPoly F a b k t s₂ 0 +
          (chiPoly F a b k t (s₁ + s₂) r * P - chiPoly F a b k t (s₁ + s₂) (r + 1)) := by
      ring
    rw [hid]
    exact (hmulP.sub hmulChi2).add hL2

/-- For injective evaluation support `a : Fin n → F`, a graded monomial order `m`, `2 ≤ k`,
`t + k ≤ n`, `1 ≤ s₁`, `1 ≤ s₂`, `u₁ ≤ powerMaxIndex n k t s₁`, and
`u₂ ≤ powerMaxIndex n k t s₂`, every coefficient of
`χ(s₁, u₁) χ(s₂, u₂) - χ(s₁ + s₂, u₁ + u₂)` lies in
`dGroebnerSpan m (s₁ + s₂ + 1) (bilinearSystemList a b k t)`. -/
theorem coeffInIdeal_chiPoly_mixed {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ}
    (hk : 2 ≤ k) (htk : t + k ≤ n)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m)
    {s₁ s₂ u₁ u₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hu₁ : u₁ ≤ powerMaxIndex n k t s₁) (hu₂ : u₂ ≤ powerMaxIndex n k t s₂) :
    coeffInIdeal
      (chiPoly F a b k t s₁ u₁ * chiPoly F a b k t s₂ u₂ -
        chiPoly F a b k t (s₁ + s₂) (u₁ + u₂))
      (dGroebnerSpan m (s₁ + s₂ + 1) (bilinearSystemList a b k t)) := by
  let I := dGroebnerSpan m (s₁ + s₂ + 1) (bilinearSystemList a b k t)
  let P := messagePoly F k t
  have hP_deg : coeffTotalDegreeLE 1 P := totalDegree_coeff_messagePoly_le F k t
  have htn : t + 1 ≤ n := by omega
  have hdeg_gen : ∀ f ∈ bilinearSystemList a b k t, f.totalDegree ≤ s₂ + 1 := by
    intro f hf
    obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b k t f).mp hf
    exact (totalDegree_bilinearSystemEq_le a b k t l).trans (by omega)
  have hmono : dGroebnerSpan m (s₂ + 1) (bilinearSystemList a b k t) ≤ I :=
    dGroebnerSpan_mono_degree hm (by omega) hdeg_gen
  induction u₂ with
  | zero =>
    have h0 := coeffInIdeal_chiPoly_mul_zero_case ha b hk htk hm hs₁ hs₂ hu₁
    rwa [add_zero]
  | succ r ih =>
    have hIH := ih (Nat.le_of_succ_le hu₂)
    have hsum_bound : u₁ + (r + 1) ≤ powerMaxIndex n k t (s₁ + s₂) :=
      powerMaxIndex_add_le_powerMaxIndex_add hk hs₁ hs₂ htn hu₁ hu₂
    have hL2 : coeffInIdeal (chiPoly F a b k t s₂ r * P - chiPoly F a b k t s₂ (r + 1)) I :=
      fun d ↦ hmono ((coeffInIdeal_chiPoly_sub_and_high ha b hk htk hm hs₂
        (Nat.lt_of_succ_le hu₂)).1 d)
    have hLsum : coeffInIdeal
        (chiPoly F a b k t (s₁ + s₂) (u₁ + r) * P -
          chiPoly F a b k t (s₁ + s₂) (u₁ + (r + 1))) I := by
      have hidx : u₁ + (r + 1) = (u₁ + r) + 1 := by omega
      rw [hidx]
      exact (coeffInIdeal_chiPoly_sub_and_high ha b hk htk hm (by omega : 1 ≤ s₁ + s₂)
        (by omega : u₁ + r < powerMaxIndex n k t (s₁ + s₂))).1
    have hmulP : coeffInIdeal
        (P * (chiPoly F a b k t s₁ u₁ * chiPoly F a b k t s₂ r -
          chiPoly F a b k t (s₁ + s₂) (u₁ + r))) I :=
      hIH.mul_of_coeffTotalDegreeLE_left hm (s₁ + s₂ + 1) (bilinearSystemList a b k t)
        (coeffTotalDegreeLE_sub_aux
          ((coeffTotalDegreeLE_chiPoly F a b k t s₁ u₁).mul
            (coeffTotalDegreeLE_chiPoly F a b k t s₂ r))
          (coeffTotalDegreeLE_chiPoly F a b k t (s₁ + s₂) (u₁ + r)))
        hP_deg le_rfl
    have hmulChi1 : coeffInIdeal
        (chiPoly F a b k t s₁ u₁ *
          (chiPoly F a b k t s₂ r * P - chiPoly F a b k t s₂ (r + 1))) I :=
      hL2.mul_of_coeffTotalDegreeLE_left hm (s₁ + s₂ + 1) (bilinearSystemList a b k t)
        (coeffTotalDegreeLE_sub_aux
          ((coeffTotalDegreeLE_chiPoly F a b k t s₂ r).mul hP_deg)
          ((coeffTotalDegreeLE_chiPoly F a b k t s₂ (r + 1)).mono (by omega)))
        (coeffTotalDegreeLE_chiPoly F a b k t s₁ u₁)
        (by omega)
    have hid : chiPoly F a b k t s₁ u₁ * chiPoly F a b k t s₂ (r + 1) -
          chiPoly F a b k t (s₁ + s₂) (u₁ + (r + 1)) =
        P * (chiPoly F a b k t s₁ u₁ * chiPoly F a b k t s₂ r -
              chiPoly F a b k t (s₁ + s₂) (u₁ + r)) -
          chiPoly F a b k t s₁ u₁ *
            (chiPoly F a b k t s₂ r * P - chiPoly F a b k t s₂ (r + 1)) +
          (chiPoly F a b k t (s₁ + s₂) (u₁ + r) * P -
            chiPoly F a b k t (s₁ + s₂) (u₁ + (r + 1))) := by
      ring
    rw [hid]
    exact (hmulP.sub hmulChi1).add hLsum

/-- Combined high-degree and mixed Gröbner span membership: for injective evaluation support
`a : Fin n → F`, a graded monomial order `m`, `2 ≤ k`, `t + k ≤ n`, `1 ≤ s₁`, `1 ≤ s₂`,
`u₁ ≤ powerMaxIndex n k t s₁`, and `u₂ ≤ powerMaxIndex n k t s₂`, both `χ(s₁, u₁)_H` (at degree
`s₁ + 1`) and `χ(s₁, u₁) χ(s₂, u₂) - χ(s₁ + s₂, u₁ + u₂)` (at degree `s₁ + s₂ + 1`) have all
coefficients in the corresponding `dGroebnerSpan` of `bilinearSystemList a b k t`. -/
theorem coeffInIdeal_chiPolyHigh_and_mixed {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ}
    (hk : 2 ≤ k) (htk : t + k ≤ n)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m)
    {s₁ s₂ u₁ u₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hu₁ : u₁ ≤ powerMaxIndex n k t s₁) (hu₂ : u₂ ≤ powerMaxIndex n k t s₂) :
    coeffInIdeal (chiPolyHigh F a b k t s₁ u₁)
        (dGroebnerSpan m (s₁ + 1) (bilinearSystemList a b k t)) ∧
      coeffInIdeal
        (chiPoly F a b k t s₁ u₁ * chiPoly F a b k t s₂ u₂ -
          chiPoly F a b k t (s₁ + s₂) (u₁ + u₂))
        (dGroebnerSpan m (s₁ + s₂ + 1) (bilinearSystemList a b k t)) :=
  ⟨coeffInIdeal_chiPolyHigh ha b hk htk hm hs₁ hu₁,
    coeffInIdeal_chiPoly_mixed ha b hk htk hm hs₁ hs₂ hu₁ hu₂⟩

/-- Every coefficient of `χ(s₁, u₁) χ(s₂, u₂) - χ(s₁ + s₂, u₁ + u₂)` has total degree at most
`s₁ + s₂`. -/
theorem coeffTotalDegreeLE_chiPoly_mixed (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t s₁ s₂ u₁ u₂ : ℕ) :
    coeffTotalDegreeLE (s₁ + s₂)
      (chiPoly F a b k t s₁ u₁ * chiPoly F a b k t s₂ u₂ -
        chiPoly F a b k t (s₁ + s₂) (u₁ + u₂)) :=
  coeffTotalDegreeLE_sub_aux
    ((coeffTotalDegreeLE_chiPoly F a b k t s₁ u₁).mul
      (coeffTotalDegreeLE_chiPoly F a b k t s₂ u₂))
    (coeffTotalDegreeLE_chiPoly F a b k t (s₁ + s₂) (u₁ + u₂))

/-- Every coefficient of `χ(s₁, u₁) χ(s₂, u₂) - χ(s₁ + s₂, u₁ + u₂)` depends only on the
error-locator unknowns `Sum.inr j`. -/
theorem vars_coeff_chiPoly_mixed_subset (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t s₁ s₂ u₁ u₂ d : ℕ) :
    ((chiPoly F a b k t s₁ u₁ * chiPoly F a b k t s₂ u₂ -
        chiPoly F a b k t (s₁ + s₂) (u₁ + u₂)).coeff d).vars ⊆
      Finset.image Sum.inr Finset.univ := by
  classical
  rw [Polynomial.coeff_sub, sub_eq_add_neg]
  refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
  · rw [Polynomial.coeff_mul]
    refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    rw [Finset.biUnion_subset]
    intro x _
    exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
      (vars_coeff_chiPoly_subset F a b k t s₁ u₁ x.1)
      (vars_coeff_chiPoly_subset F a b k t s₂ u₂ x.2))
  · exact (MvPolynomial.vars_neg _).subset.trans
      (vars_coeff_chiPoly_subset F a b k t (s₁ + s₂) (u₁ + u₂) d)

end MainTheorem

end Papers.arxiv_2102_02544
