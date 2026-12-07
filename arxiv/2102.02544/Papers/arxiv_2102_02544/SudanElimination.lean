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

public import Papers.arxiv_2102_02544.KeyEquation

/-!
# Linearized Elimination and Degree-2 Gröbner Elimination up to the Sudan Radius

This module formalizes the linearized degree-fall elimination and unique recovery up to the
unique-decoding bound $t \le (n - k) / 2$ in Section 2 (`linearized_elim_eq`,
`unique_recovery_of_two_mul_add_le`) and the degree-$2$ Gröbner basis elimination up to Sudan's
radius in Section 3.1 of Bardet, Mora, and Tillich (`arXiv:2102.02544v3`): the maximal power index
$q_1 = \lfloor (n - t - 1)/(k - 1) \rfloor$ (`sudanMaxPower`), the affine polynomials
$\mathrm{coeff}(\Lambda(X) R^j(X) \bmod G(X), X^u)$ (`sudanPoly`, `coeffTotalDegreeLE_sudanPoly`),
and the inductive span containment theorem (`mem_dGroebnerSpan_two_coeff_sudanPoly`).

## Main declarations

- **Linearized elimination of product variables and unique recovery**:
  `Papers.«arxiv-2102.02544».linearized_elim_eq_of_poly`,
  `Papers.«arxiv-2102.02544».linearized_elim_eq`,
  `Papers.«arxiv-2102.02544».unique_recovery_of_two_mul_add_le`.
- **Sudan bound parameter and affine polynomials**:
  `Papers.«arxiv-2102.02544».sudanMaxPower`,
  `Papers.«arxiv-2102.02544».sudanMaxPower_def`,
  `Papers.«arxiv-2102.02544».le_sudanMaxPower_iff`,
  `Papers.«arxiv-2102.02544».sudanPoly`,
  `Papers.«arxiv-2102.02544».sudanPoly_def`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_sudanPoly`,
  `Papers.«arxiv-2102.02544».vars_coeff_sudanPoly_subset`,
  `Papers.«arxiv-2102.02544».coeff_sudanPoly_eq_neg_diff`.
- **Degree-2 Gröbner elimination up to Sudan's radius**:
  `Papers.«arxiv-2102.02544».mem_dGroebnerSpan_two_coeff_sudanPoly`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`):
  - Section 2 (`\label{sec:algorithm}`, eliminating $z_s$ from `\label{eq:bilinearprime}` when
    $t < n - k$ and recovering $(\lambda_i, p_i)$ uniquely when $2t \le n - k$):
    `Papers.«arxiv-2102.02544».linearized_elim_eq_of_poly`,
    `Papers.«arxiv-2102.02544».linearized_elim_eq`,
    `Papers.«arxiv-2102.02544».unique_recovery_of_two_mul_add_le`.
  - Section 3.1 (`\label{ss:Sudan}`):
    - Maximal Sudan power $q_1 = \lfloor (n - t - 1)/(k - 1) \rfloor$:
      `Papers.«arxiv-2102.02544».sudanMaxPower`,
      `Papers.«arxiv-2102.02544».le_sudanMaxPower_iff`.
    - Remark 4 (`\label{rem:easy}`, affine dependence on $\lambda_i$):
      `Papers.«arxiv-2102.02544».sudanPoly`,
      `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_sudanPoly`,
      `Papers.«arxiv-2102.02544».vars_coeff_sudanPoly_subset`,
      `Papers.«arxiv-2102.02544».coeff_sudanPoly_eq_neg_diff`.
    - Proposition 3 (`\label{prop:S_1_elim}`, membership in the $D = 2$ Gröbner span):
      `Papers.«arxiv-2102.02544».mem_dGroebnerSpan_two_coeff_sudanPoly`.

## Formalization Notes

Proposition 3 (`\label{prop:S_1_elim}`) relies on Algorithm 1 (`\label{algo:simpleGrobner}`)
iterating past a degree-preserving first pass (`dGroebnerBasis` from
`Papers.«arxiv-2102.02544».MacaulayAlgorithm`); see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators

/-! ### 1. Linearized elimination via barycentric nodal weights -/

section LinearizedElimination

/-- When `t + k ≤ n - 1`, `a : Fin n → F` is injective, and `W : F[X]` has degree strictly
less than `n - (t + k)`, weighting the `n` linearized bilinear equations by
`W.eval (a l) * (TauCeti.grsNodalUnit ha l : F)` eliminates all linearized product variables
`z_s` (`0 ≤ s < t + k`) and yields a pure affine equation in the error-locator unknowns `λ_j`. -/
theorem linearized_elim_eq_of_poly {F : Type*} [Field F] {n : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ} (htk : t + k ≤ n - 1)
    {W : F[X]} (hW : W.degree < (n - (t + k) : ℕ)) :
    (∑ l : Fin n,
        (W.eval (a l) * (TauCeti.grsNodalUnit ha l : F)) • bilinearSystemEq a b k t l) =
      -(MvPolynomial.C (∑ l : Fin n,
            (W.eval (a l) * (TauCeti.grsNodalUnit ha l : F)) * (b l * a l ^ t)) +
        ∑ j : Fin t,
          MvPolynomial.C (∑ l : Fin n,
              (W.eval (a l) * (TauCeti.grsNodalUnit ha l : F)) * (b l * a l ^ (j : ℕ))) *
            MvPolynomial.X (Sum.inr j)) := by
  simp_rw [bilinearSystemEq_eq_linearized, smul_sub, Finset.sum_sub_distrib]
  have hz : (∑ l : Fin n, (W.eval (a l) * (TauCeti.grsNodalUnit ha l : F)) •
      ∑ s : Fin (t + k), MvPolynomial.C (a l ^ (s : ℕ)) * linearizedProductVar F k t s) = 0 := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs : (W * Polynomial.X ^ (s : ℕ) : F[X]).degree < ↑(Fintype.card (Fin n) - 1) := by
      rw [Fintype.card_fin]
      calc
        (W * Polynomial.X ^ (s : ℕ)).degree
          ≤ W.degree + (Polynomial.X ^ (s : ℕ) : F[X]).degree := Polynomial.degree_mul_le _ _
        _ = W.degree + (s : ℕ) := by rw [Polynomial.degree_X_pow]
        _ < ((n - (t + k) : ℕ) : WithBot ℕ) + (s : ℕ) :=
            WithBot.add_lt_add_right WithBot.coe_ne_bot hW
        _ = ((n - (t + k) + s : ℕ) : WithBot ℕ) := by norm_cast
        _ ≤ ((n - 1 : ℕ) : WithBot ℕ) := Nat.cast_le.mpr (by omega)
    have hej := TauCeti.sum_grsNodalUnit_mul_eval_eq_zero ha hs
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hej
    have hsum_eq : (∑ l : Fin n, (TauCeti.grsNodalUnit ha l : F) * (W.eval (a l) * a l ^ (s : ℕ))) =
        0 := by
      simpa [mul_assoc, mul_left_comm] using hej
    have hterm : (∑ l : Fin n, (W.eval (a l) * (TauCeti.grsNodalUnit ha l : F)) •
        (MvPolynomial.C (a l ^ (s : ℕ)) * linearizedProductVar F k t s)) =
        MvPolynomial.C (∑ l : Fin n, (TauCeti.grsNodalUnit ha l : F) *
            (W.eval (a l) * a l ^ (s : ℕ))) *
          linearizedProductVar F k t s := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      simp only [map_mul]
      ring
    rw [hterm, hsum_eq, map_zero, zero_mul]
  rw [hz, zero_sub]
  congr 1
  simp_rw [smul_add, Finset.sum_add_distrib]
  congr 1
  · rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]
  · simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, mul_assoc]

/-- When `t + k ≤ n - 1` and `a : Fin n → F` is injective, weighting the `n` linearized bilinear
equations (`bilinearSystemEq_eq_linearized`) by the barycentric nodal weights
`TauCeti.grsNodalUnit ha l` eliminates all linearized variables `z_s` (`0 ≤ s < t + k`) and
produces a pure affine equation in the error-locator unknowns `λ_j`. -/
theorem linearized_elim_eq {F : Type*} [Field F] {n : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ} (htk : t + k ≤ n - 1) :
    (∑ l : Fin n,
        (TauCeti.grsNodalUnit ha l : F) • bilinearSystemEq a b k t l) =
      -(MvPolynomial.C (∑ l : Fin n, (TauCeti.grsNodalUnit ha l : F) * (b l * a l ^ t)) +
        ∑ j : Fin t,
          MvPolynomial.C (∑ l : Fin n, (TauCeti.grsNodalUnit ha l : F) * (b l * a l ^ (j : ℕ))) *
            MvPolynomial.X (Sum.inr j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ht0 : t = 0 := by omega
    subst ht0
    simp
  · have h1 : (1 : F[X]).degree < (n - (t + k) : ℕ) := by
      rw [Polynomial.degree_one, Nat.cast_pos]
      omega
    simpa using linearized_elim_eq_of_poly ha b htk h1

private lemma eq_zero_of_sum_eval_eq_zero_sudan {F ι : Type*} [Field F]
    (a : ι → F) (ha : Function.Injective a) (E : Finset ι) (w : ι → F)
    (hw : ∀ Q : F[X], Q.degree < E.card → ∑ l ∈ E, w l * Q.eval (a l) = 0)
    {l₀ : ι} (hl₀ : l₀ ∈ E) : w l₀ = 0 := by
  classical
  let Q : F[X] := ∏ l ∈ E.erase l₀, (Polynomial.X - Polynomial.C (a l))
  have hQ_deg : Q.degree < E.card := by
    have hcard : (E.erase l₀).card = E.card - 1 := Finset.card_erase_of_mem hl₀
    have hpos : 0 < E.card := Finset.card_pos.mpr ⟨l₀, hl₀⟩
    calc
      Q.degree ≤ ∑ _l ∈ E.erase l₀, (1 : WithBot ℕ) :=
        (Polynomial.degree_prod_le _ _).trans
          (Finset.sum_le_sum fun l _ ↦ Polynomial.degree_X_sub_C_le (a l))
      _ = ((E.erase l₀).card : WithBot ℕ) := by simp
      _ = ((E.card - 1 : ℕ) : WithBot ℕ) := by rw [hcard]
      _ < (E.card : WithBot ℕ) := Nat.cast_lt.mpr (Nat.sub_lt hpos Nat.zero_lt_one)
  have hsum := hw Q hQ_deg
  have hsingle : ∑ l ∈ E, w l * Q.eval (a l) = w l₀ * Q.eval (a l₀) := by
    rw [Finset.sum_eq_single l₀]
    · intro l hl hll₀
      have hmem : l ∈ E.erase l₀ := Finset.mem_erase.mpr ⟨hll₀, hl⟩
      have hroot : Q.eval (a l) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [hroot, mul_zero]
    · intro hnot
      exact absurd hl₀ hnot
  rw [hsingle] at hsum
  have hQ_ne : Q.eval (a l₀) ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hl).1.symm)
  exact (mul_eq_zero.mp hsum).resolve_right hQ_ne

/-- Up to the unique decoding bound `2 * t + k ≤ n`, for injective `a : Fin n → F`, any message
polynomial `P_ground ∈ Polynomial.degreeLT F k`, and an exact error support `E : Finset (Fin n)`
of cardinality `t` with `b l = P_ground.eval (a l)` outside `E` and `b l ≠ P_ground.eval (a l)`
on `E`, the linear equations in `λ` produced by `linearized_elim_eq_of_poly` uniquely recover
`lamVal = fun j ↦ (groundErrorLocator a E).coeff j`, and substituting into `bilinearSystemEq`
uniquely recovers `pVal = fun i ↦ P_ground.coeff i`. -/
theorem unique_recovery_of_two_mul_add_le {F : Type*} [Field F] {n : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ} (h2t : 2 * t + k ≤ n)
    {P_ground : F[X]} (hP : P_ground ∈ Polynomial.degreeLT F k)
    {E : Finset (Fin n)} (hE : E.card = t)
    (hb_out : ∀ l ∉ E, b l = P_ground.eval (a l))
    (hb_in : ∀ l ∈ E, b l ≠ P_ground.eval (a l))
    {pVal : Fin k → F} {lamVal : Fin t → F}
    (hsol : ∀ l : Fin n,
      MvPolynomial.eval (Sum.elim pVal lamVal) (bilinearSystemEq a b k t l) = 0) :
    pVal = (fun i : Fin k ↦ P_ground.coeff i) ∧
      lamVal = (fun j : Fin t ↦ (groundErrorLocator a E).coeff j) := by
  classical
  let σ : Unknown k t → F := Sum.elim pVal lamVal
  let Lam_cand : F[X] := reconstructedErrorLocator lamVal
  have hLam_eq : Lam_cand = groundErrorLocator a E := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hE0 : E = ∅ := Finset.card_eq_zero.mp hE
      subst hE0
      ext d
      rw [coeff_reconstructedErrorLocator, groundErrorLocator_def, Finset.prod_empty,
        Polynomial.coeff_one]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · simp [hd.ne']
    · have htk : t + k ≤ n - 1 := by omega
      let u : Fin n → F := fun l ↦ (TauCeti.grsNodalUnit ha l : F)
      have hw : ∀ Q : F[X], Q.degree < E.card →
          ∑ l ∈ E, (u l * (b l - P_ground.eval (a l)) * Lam_cand.eval (a l)) *
            Q.eval (a l) = 0 := by
        intro Q hQ
        have hQ_bound : Q.degree < ((n - (t + k) : ℕ) : WithBot ℕ) := by
          rw [hE] at hQ
          exact hQ.trans_le (Nat.cast_le.mpr (by omega))
        have helim := congrArg (MvPolynomial.eval σ) (linearized_elim_eq_of_poly ha b htk hQ_bound)
        have hlhs0 : MvPolynomial.eval σ
            (∑ l : Fin n, (Q.eval (a l) * u l) • bilinearSystemEq a b k t l) = 0 := by
          rw [map_sum]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, hsol l, mul_zero]
        rw [hlhs0, map_neg, map_add, MvPolynomial.eval_C, map_sum] at helim
        have hb_sum : ∑ l : Fin n, u l * b l * Lam_cand.eval (a l) * Q.eval (a l) = 0 := by
          have hrhs : (∑ l : Fin n, (Q.eval (a l) * u l) * (b l * a l ^ t)) +
              ∑ x : Fin t, MvPolynomial.eval σ
                (MvPolynomial.C (∑ l : Fin n, (Q.eval (a l) * u l) * (b l * a l ^ (x : ℕ))) *
                  MvPolynomial.X (Sum.inr x)) =
              ∑ l : Fin n, u l * b l * Lam_cand.eval (a l) * Q.eval (a l) := by
            simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, σ, Sum.elim_inr,
              Lam_cand, eval_reconstructedErrorLocator]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
          rw [hrhs] at helim
          exact neg_eq_zero.mp helim.symm
        have hP_sum : ∑ l : Fin n,
            u l * P_ground.eval (a l) * Lam_cand.eval (a l) * Q.eval (a l) = 0 := by
          have hdeg_prod : (P_ground * Lam_cand * Q).degree < ↑(Fintype.card (Fin n) - 1) := by
            rw [Fintype.card_fin]
            by_cases hP0 : P_ground = 0
            · simp [hP0]
            · by_cases hQ0 : Q = 0
              · simp [hQ0]
              · have hP_nat : P_ground.natDegree < k :=
                  (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr (Polynomial.mem_degreeLT.mp hP)
                have hQ_nat : Q.natDegree < t :=
                  (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr (hE ▸ hQ)
                have hLam_nat : Lam_cand.natDegree = t := natDegree_reconstructedErrorLocator lamVal
                have h12 : (P_ground * Lam_cand * Q).natDegree ≤ (k - 1) + t + (t - 1) := by
                  refine Polynomial.natDegree_mul_le.trans ?_
                  have h1 : (P_ground * Lam_cand).natDegree ≤ (k - 1) + t :=
                    Polynomial.natDegree_mul_le.trans (by omega)
                  omega
                exact (Polynomial.degree_le_natDegree).trans_lt (Nat.cast_lt.mpr (by omega))
          have hej := TauCeti.sum_grsNodalUnit_mul_eval_eq_zero ha hdeg_prod
          convert hej using 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Polynomial.eval_mul, u]
          ring
        have hfull : ∑ l : Fin n,
            (u l * (b l - P_ground.eval (a l)) * Lam_cand.eval (a l)) * Q.eval (a l) = 0 := by
          have hdiff_eq : (∑ l : Fin n,
              (u l * (b l - P_ground.eval (a l)) * Lam_cand.eval (a l)) * Q.eval (a l)) =
              (∑ l : Fin n, u l * b l * Lam_cand.eval (a l) * Q.eval (a l)) -
                ∑ l : Fin n, u l * P_ground.eval (a l) * Lam_cand.eval (a l) * Q.eval (a l) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          rw [hdiff_eq, hb_sum, hP_sum, sub_self]
        rw [← hfull, Finset.sum_subset (Finset.subset_univ E)]
        intro l _ hlE
        rw [hb_out l hlE, sub_self, mul_zero, zero_mul, zero_mul]
      have hroots : ∀ l ∈ E, (Lam_cand - groundErrorLocator a E).eval (a l) = 0 := by
        intro l hl
        have hw0 := eq_zero_of_sum_eval_eq_zero_sudan a ha E
          (fun m ↦ u m * (b m - P_ground.eval (a m)) * Lam_cand.eval (a m)) hw hl
        have hu_ne : u l * (b l - P_ground.eval (a l)) ≠ 0 :=
          mul_ne_zero (TauCeti.grsNodalUnit ha l).ne_zero (sub_ne_zero.mpr (hb_in l hl))
        have hlam0 : Lam_cand.eval (a l) = 0 := (mul_eq_zero.mp hw0).resolve_left hu_ne
        rw [Polynomial.eval_sub, hlam0, eval_groundErrorLocator_mem a hl, sub_self]
      have hdeg_diff : (Lam_cand - groundErrorLocator a E).degree < E.card := by
        rw [hE, Polynomial.degree_lt_iff_coeff_zero]
        intro d hd
        rw [Polynomial.coeff_sub, coeff_reconstructedErrorLocator]
        rcases eq_or_lt_of_le (Nat.cast_le.mp hd) with rfl | hgt
        · have hlead : (groundErrorLocator a E).coeff t = 1 := by
            have hnd : (groundErrorLocator a E).natDegree = t :=
              (natDegree_groundErrorLocator a E).trans hE
            rw [← hnd, ← Polynomial.leadingCoeff, (monic_groundErrorLocator a E).leadingCoeff]
          simp [hlead]
        · have hzero : (groundErrorLocator a E).coeff d = 0 := by
            refine Polynomial.coeff_eq_zero_of_degree_lt ?_
            rw [degree_groundErrorLocator, hE]
            exact Nat.cast_lt.mpr hgt
          simp [hgt.ne', dite_eq_right (fun h ↦ absurd h (not_lt.mpr hgt.le)), hzero]
      exact sub_eq_zero.mp
        (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero E ha.injOn hdeg_diff hroots)
  have hlam_fun : lamVal = fun j : Fin t ↦ (groundErrorLocator a E).coeff j := by
    ext j
    have hj_coeff := congrArg (fun Q : F[X] ↦ Q.coeff j) hLam_eq
    simpa [Lam_cand, coeff_reconstructedErrorLocator, j.isLt.ne, j.isLt] using hj_coeff
  have hP_eq : reconstructedMessagePoly pVal = P_ground := by
    let U : Finset (Fin n) := Finset.univ \ E
    have hU_card : k ≤ U.card := by
      have hcard : U.card = n - t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ,
          Fintype.card_fin, hE]
      omega
    have hdeg_Pdiff : (reconstructedMessagePoly pVal - P_ground).degree < U.card := by
      refine (Polynomial.degree_sub_le _ _).trans_lt ?_
      refine (max_lt (Polynomial.mem_degreeLT.mp (mem_degreeLT_reconstructedMessagePoly pVal))
        (Polynomial.mem_degreeLT.mp hP)).trans_le (Nat.cast_le.mpr hU_card)
    have hroots_U : ∀ l ∈ U, (reconstructedMessagePoly pVal - P_ground).eval (a l) = 0 := by
      intro l hl
      have hlE : l ∉ E := (Finset.mem_sdiff.mp hl).2
      have hev := hsol l
      have hbilin : MvPolynomial.eval σ (bilinearSystemEq a b k t l) =
          ((reconstructedMessagePoly pVal).eval (a l) - b l) * Lam_cand.eval (a l) := by
        rw [bilinearSystemEq_eq_eval, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_C]
        have h1 : MvPolynomial.eval σ ((messagePoly F k t).eval (MvPolynomial.C (a l))) =
            (reconstructedMessagePoly pVal).eval (a l) := by
          rw [messagePoly_def, Polynomial.eval_finsetSum, reconstructedMessagePoly_def,
            Polynomial.eval_finsetSum]
          simp [Polynomial.eval_monomial, σ]
        have h2 : MvPolynomial.eval σ ((errorLocatorVarPoly F k t).eval (MvPolynomial.C (a l))) =
            Lam_cand.eval (a l) := by
          rw [errorLocatorVarPoly_def, Polynomial.eval_add, Polynomial.eval_X_pow,
            Polynomial.eval_finsetSum, eval_reconstructedErrorLocator]
          simp [Polynomial.eval_monomial, σ]
        change MvPolynomial.eval σ
          ((messagePoly F k t).eval (MvPolynomial.C (a l)) *
              (errorLocatorVarPoly F k t).eval (MvPolynomial.C (a l)) -
            MvPolynomial.C (b l) * (errorLocatorVarPoly F k t).eval (MvPolynomial.C (a l))) = _
        rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, h1, h2, sub_mul]
      rw [hbilin, hLam_eq] at hev
      have hlam_ne : (groundErrorLocator a E).eval (a l) ≠ 0 := by
        rw [eval_groundErrorLocator]
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (ha.ne ?_)
        rintro rfl
        exact hlE hj
      have hP_al : (reconstructedMessagePoly pVal).eval (a l) = b l :=
        sub_eq_zero.mp ((mul_eq_zero.mp hev).resolve_right hlam_ne)
      rw [Polynomial.eval_sub, hP_al, hb_out l hlE, sub_self]
    exact sub_eq_zero.mp
      (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero U ha.injOn hdeg_Pdiff hroots_U)
  refine ⟨?_, hlam_fun⟩
  ext i
  have hi_coeff := congrArg (fun Q : F[X] ↦ Q.coeff i) hP_eq
  simpa [coeff_reconstructedMessagePoly, i.isLt] using hi_coeff

end LinearizedElimination

/-! ### 2. Sudan parameter `q₁` and affine polynomials `Λ(X) R(X)^j mod G(X)` -/

section SudanPolynomials

/-- Maximal Sudan power parameter
`q₁ = max {u : t + (k - 1) * u ≤ n - 1} = ⌊(n - t - 1) / (k - 1)⌋`. -/
def sudanMaxPower (n k t : ℕ) : ℕ :=
  (n - t - 1) / (k - 1)

/-- Defining formula for `sudanMaxPower`. -/
theorem sudanMaxPower_def (n k t : ℕ) :
    sudanMaxPower n k t = (n - t - 1) / (k - 1) := rfl

/-- Characterization `u ≤ sudanMaxPower n k t ↔ t + (k - 1) * u ≤ n - 1` for `2 ≤ k` and
`t + 1 ≤ n`. -/
theorem le_sudanMaxPower_iff {n k t u : ℕ} (hk : 2 ≤ k) (ht : t + 1 ≤ n) :
    u ≤ sudanMaxPower n k t ↔ t + (k - 1) * u ≤ n - 1 := by
  rw [sudanMaxPower_def, Nat.le_div_iff_mul_le (by omega), mul_comm]
  omega

/-- The remainder polynomial `(Λ(X) * R(X)^j) %ₘ G(X)` over `(MvPolynomial (Unknown k t) F)[X]`.
-/
def sudanPoly (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t j : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  (errorLocatorVarPoly F k t * ((lagrangeInterpPoly a b) ^ j).map MvPolynomial.C) %ₘ
    (supportVanishingPoly a).map MvPolynomial.C

/-- Defining formula for `sudanPoly`. -/
theorem sudanPoly_def (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t j : ℕ) :
    sudanPoly F a b k t j =
      (errorLocatorVarPoly F k t * ((lagrangeInterpPoly a b) ^ j).map MvPolynomial.C) %ₘ
        (supportVanishingPoly a).map MvPolynomial.C :=
  rfl

/-- Every coefficient of `sudanPoly F a b k t j` has total degree at most `1` in the unknowns. -/
theorem coeffTotalDegreeLE_sudanPoly (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t j : ℕ) :
    coeffTotalDegreeLE 1 (sudanPoly F a b k t j) := by
  rw [sudanPoly_def]
  have hLam : coeffTotalDegreeLE 1 (errorLocatorVarPoly F k t) :=
    totalDegree_coeff_errorLocatorVarPoly_le F k t
  have hRj : coeffTotalDegreeLE 0 (((lagrangeInterpPoly a b) ^ j).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)) := by
    intro d
    rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
  have hprod : coeffTotalDegreeLE 1
      (errorLocatorVarPoly F k t * ((lagrangeInterpPoly a b) ^ j).map MvPolynomial.C) := by
    intro d
    exact (hLam.mul hRj d).trans (by omega)
  exact hprod.modByMonic_map_C (monic_supportVanishingPoly a)

private def restrictVarsSubmodule (F : Type*) [Field F] {σ : Type*} (S : Finset σ) :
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

private lemma vars_coeff_mul_map_C_subset {σ F : Type*} [CommRing F]
    {P : Polynomial (MvPolynomial σ F)} {R₀ : Polynomial F} {S : Finset σ}
    (hP : ∀ d, (P.coeff d).vars ⊆ S) (d : ℕ) :
    ((P * R₀.map MvPolynomial.C).coeff d).vars ⊆ S := by
  classical
  rw [Polynomial.coeff_mul]
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  rw [Finset.biUnion_subset]
  intro x _
  refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (hP x.1) ?_)
  rw [Polynomial.coeff_map, MvPolynomial.vars_C]
  exact Finset.empty_subset _

/-- Every coefficient of `sudanPoly F a b k t j` involves only the error-locator unknowns
`Sum.inr i` (never message unknowns `Sum.inl i`). -/
theorem vars_coeff_sudanPoly_subset (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t j u : ℕ) :
    ((sudanPoly F a b k t j).coeff u).vars ⊆ Finset.image Sum.inr Finset.univ := by
  have hQ : coeffInIdeal (errorLocatorVarPoly F k t *
      ((lagrangeInterpPoly a b) ^ j).map MvPolynomial.C)
      (restrictVarsSubmodule F (Finset.image Sum.inr Finset.univ)) := fun d ↦
    vars_coeff_mul_map_C_subset (vars_coeff_errorLocatorVarPoly_subset F k t) d
  rw [sudanPoly_def]
  exact hQ.modByMonic_map_C (monic_supportVanishingPoly a) u

private lemma degree_errorLocatorVarPoly_mul_messagePoly_pow_lt (F : Type*) [CommSemiring F]
    [Nontrivial F] (k t j : ℕ) :
    (errorLocatorVarPoly F k t * (messagePoly F k t) ^ j).degree <
      ((t + (k - 1) * j + 1 : ℕ) : WithBot ℕ) := by
  have hP : (messagePoly F k t).natDegree ≤ k - 1 := natDegree_messagePoly_le F k t
  have hPj : ((messagePoly F k t) ^ j).natDegree ≤ (k - 1) * j :=
    (Polynomial.natDegree_pow_le).trans
      ((Nat.mul_le_mul_left j hP).trans (Nat.mul_comm j (k - 1)).le)
  have hprod : (errorLocatorVarPoly F k t * (messagePoly F k t) ^ j).natDegree ≤
      t + (k - 1) * j := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [natDegree_errorLocatorVarPoly]
    exact Nat.add_le_add_left hPj t
  by_cases h0 : errorLocatorVarPoly F k t * (messagePoly F k t) ^ j = 0
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le hprod)

/-- For `t + (k - 1) * j + 1 ≤ u` and `t + (k - 1) * j < n`, the coefficient of `X^u` in
`(Λ(X) P(X)^j - Λ(X) R(X)^j) %ₘ G(X)` equals `- coeff(sudanPoly F a b k t j, X^u)`. -/
theorem coeff_sudanPoly_eq_neg_diff (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    {k t j u : ℕ} (hdeg : t + (k - 1) * j < n) (hu : t + (k - 1) * j + 1 ≤ u) :
    ((errorLocatorVarPoly F k t * (messagePoly F k t) ^ j -
        errorLocatorVarPoly F k t * ((lagrangeInterpPoly a b) ^ j).map MvPolynomial.C) %ₘ
        (supportVanishingPoly a).map MvPolynomial.C).coeff u =
      -(sudanPoly F a b k t j).coeff u := by
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hG : G_M.Monic := (monic_supportVanishingPoly a).map _
  have hmodP : (errorLocatorVarPoly F k t * (messagePoly F k t) ^ j) %ₘ G_M =
      errorLocatorVarPoly F k t * (messagePoly F k t) ^ j := by
    refine (Polynomial.modByMonic_eq_self_iff hG).mpr ?_
    rw [(monic_supportVanishingPoly a).degree_map _,
      degree_supportVanishingPoly, Fintype.card_fin]
    exact (degree_errorLocatorVarPoly_mul_messagePoly_pow_lt F k t j).trans_le
      (Nat.cast_le.mpr hdeg)
  rw [Polynomial.sub_modByMonic _ _ G_M, hmodP, sudanPoly_def, Polynomial.coeff_sub]
  have hzero : (errorLocatorVarPoly F k t * (messagePoly F k t) ^ j).coeff u = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt
      ((degree_errorLocatorVarPoly_mul_messagePoly_pow_lt F k t j).trans_le (Nat.cast_le.mpr hu))
  simp [G_M, hzero]

end SudanPolynomials

/-! ### 3. Degree-2 Gröbner elimination up to the Sudan radius -/

section SudanElimination

private def polyLowPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) : A[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (Q.coeff i)

private def polyHighPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) : A[X] :=
  ∑ i ∈ Q.support.filter (fun i ↦ d < i), Polynomial.monomial i (Q.coeff i)

private lemma coeff_polyLowPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) (i : ℕ) :
    (polyLowPart d Q).coeff i = if i ≤ d then Q.coeff i else 0 := by
  change (Polynomial.lcoeff A i) (∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (Q.coeff j)) = _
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

private lemma coeff_polyHighPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) (i : ℕ) :
    (polyHighPart d Q).coeff i = if d < i then Q.coeff i else 0 := by
  change (Polynomial.lcoeff A i)
      (∑ j ∈ Q.support.filter (fun j ↦ d < j), Polynomial.monomial j (Q.coeff j)) = _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hi : d < i
  · rw [ite_eq_left hi]
    by_cases hsupp : i ∈ Q.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        exact ite_eq_right (fun h ↦ absurd h hbi)
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hsupp, hi⟩) hnot
    · rw [Polynomial.notMem_support_iff.mp hsupp]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbsupp := (Finset.mem_filter.mp hb).1
      rw [ite_eq_right]
      intro h
      exact hsupp (h ▸ hbsupp)
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have hbd := (Finset.mem_filter.mp hb).2
    omega

private lemma polyLowPart_add_polyHighPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) :
    polyLowPart d Q + polyHighPart d Q = Q := by
  ext i
  rw [Polynomial.coeff_add, coeff_polyLowPart, coeff_polyHighPart]
  by_cases h1 : i ≤ d <;> by_cases h2 : d < i
  · omega
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

private lemma degree_polyLowPart_le {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) :
    (polyLowPart d Q).degree ≤ d := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro i hi
  rw [Nat.cast_lt] at hi
  rw [coeff_polyLowPart, ite_eq_right (by omega)]

private lemma modByMonic_mul_eq_modByMonic {R : Type*} [CommRing R]
    (A B : R[X]) {H : R[X]} (hH : H.Monic) :
    (A * (B %ₘ H)) %ₘ H = (A * B) %ₘ H := by
  have hdiv := Polynomial.modByMonic_add_div B H
  have hmul : A * B = A * (B %ₘ H) + (A * (B /ₘ H)) * H := by
    calc
      A * B = A * (B %ₘ H + H * (B /ₘ H)) := by rw [hdiv]
      _ = A * (B %ₘ H) + (A * (B /ₘ H)) * H := by ring
  rw [hmul, Polynomial.add_modByMonic (A * (B %ₘ H)) ((A * (B /ₘ H)) * H),
    (Polynomial.modByMonic_eq_zero_iff_dvd hH).mpr (dvd_mul_left H _), add_zero]

private lemma modByMonic_mul_left_eq_modByMonic {R : Type*} [CommRing R]
    (A B : R[X]) {H : R[X]} (hH : H.Monic) :
    ((A %ₘ H) * B) %ₘ H = (A * B) %ₘ H := by
  rw [mul_comm, modByMonic_mul_eq_modByMonic B A hH, mul_comm]

/-- For injective evaluation support `a : Fin n → F`, a graded monomial order `m` on `Unknown k t`,
`2 ≤ k`, `1 ≤ j ≤ sudanMaxPower n k t`, and `t + (k - 1) * j + 1 ≤ u ≤ n - 1`, the affine
polynomial `(sudanPoly F a b k t j).coeff u` lies in
`dGroebnerSpan m 2 (bilinearSystemList a b k t)`. -/
theorem mem_dGroebnerSpan_two_coeff_sudanPoly {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ} (hk : 2 ≤ k)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m)
    {j u : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ sudanMaxPower n k t)
    (hu1 : t + (k - 1) * j + 1 ≤ u) (hu2 : u ≤ n - 1) :
    (sudanPoly F a b k t j).coeff u ∈
      dGroebnerSpan m 2 (bilinearSystemList a b k t) := by
  have htn : t + 1 ≤ n := by omega
  let I₂ := dGroebnerSpan m 2 (bilinearSystemList a b k t)
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hG : G_M.Monic := (monic_supportVanishingPoly a).map _
  let P := messagePoly F k t
  let Lam := errorLocatorVarPoly F k t
  let R_M := (lagrangeInterpPoly a b).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hq_bound : ∀ r ≤ sudanMaxPower n k t, t + (k - 1) * r ≤ n - 1 :=
    fun r hr ↦ (le_sudanMaxPower_iff hk htn).mp hr
  have htk : t + k ≤ n := by
    have h1 := hq_bound j hjq
    have hmul : k - 1 ≤ (k - 1) * j := Nat.le_mul_of_pos_right (k - 1) hj1
    omega
  have hkey_span : dGroebnerSpan m 2 (keyEquationList F a b k t) = I₂ :=
    dGroebnerSpan_keyEquationList_eq ha b k t hm le_rfl
  have hE1_mem : coeffInIdeal (keyEquationRemPoly F a b k t) I₂ := by
    intro d
    by_cases hdn : d < n
    · rw [← hkey_span]
      refine mem_dGroebnerSpan_of_mem m 2 ?_ ?_
      · exact (mem_keyEquationList F a b k t _).mpr ⟨⟨d, hdn⟩, rfl⟩
      · exact totalDegree_coeff_keyEquationRemPoly_le F a b k t d
    · have hzero : (keyEquationRemPoly F a b k t).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          ((degree_keyEquationRemPoly_lt F a b k t).trans_le (Nat.cast_le.mpr (not_lt.mp hdn)))
      rw [hzero]
      exact zero_mem I₂
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  clear hj1
  induction r generalizing u with
  | zero =>
    have hlin := coeff_keyEquationRemPoly_of_add_le F a b htk (by omega : t + k ≤ u)
    have hmem_key : (keyEquationRemPoly F a b k t).coeff u ∈ I₂ := hE1_mem u
    rw [hlin] at hmem_key
    have hneg := neg_mem hmem_key
    rw [neg_neg] at hneg
    simpa [sudanPoly_def] using hneg
  | succ r ih =>
    have hr_le : r + 1 ≤ sudanMaxPower n k t := Nat.le_of_succ_le hjq
    have hr1_deg : t + (k - 1) * (r + 1) < n := by
      have := hq_bound (r + 1) hr_le
      omega
    have hr2_deg : t + (k - 1) * (r + 1 + 1) < n := by
      have := hq_bound (r + 1 + 1) hjq
      omega
    let E_r := (Lam * P ^ (r + 1) - Lam * R_M ^ (r + 1)) %ₘ G_M
    let d₀ := t + (k - 1) * (r + 1)
    have hEr_high : ∀ d, d₀ < d → E_r.coeff d = -(sudanPoly F a b k t (r + 1)).coeff d := by
      intro d hd
      have hRj : (lagrangeInterpPoly a b ^ (r + 1)).map
          (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F) = R_M ^ (r + 1) := by
        simp [R_M, Polynomial.map_pow]
      have hdiff := coeff_sudanPoly_eq_neg_diff F a b hr1_deg (by omega : d₀ + 1 ≤ d)
      rw [hRj] at hdiff
      exact hdiff
    have hEr_high_mem : coeffInIdeal (polyHighPart d₀ E_r) I₂ := by
      intro d
      rw [coeff_polyHighPart]
      split_ifs with hd
      · rw [hEr_high d hd]
        by_cases hdn : d ≤ n - 1
        · exact neg_mem (ih hdn hr_le (by omega))
        · have hzero : (sudanPoly F a b k t (r + 1)).coeff d = 0 := by
            refine Polynomial.coeff_eq_zero_of_degree_lt ?_
            have hdeg_s : (sudanPoly F a b k t (r + 1)).degree < n := by
              calc
                (sudanPoly F a b k t (r + 1)).degree < G_M.degree :=
                  Polynomial.degree_modByMonic_lt _ hG
                _ = Fintype.card (Fin n) := by
                  rw [(monic_supportVanishingPoly a).degree_map _,
                    degree_supportVanishingPoly]
                _ = n := by simp
            exact hdeg_s.trans_le (Nat.cast_le.mpr (by omega))
          rw [hzero, neg_zero]
          exact zero_mem I₂
      · exact zero_mem I₂
    have hEr_high_deg : coeffTotalDegreeLE 1 (polyHighPart d₀ E_r) := by
      intro d
      rw [coeff_polyHighPart]
      split_ifs with hd
      · rw [hEr_high d hd]
        have hneg_deg : (-(sudanPoly F a b k t (r + 1)).coeff d).totalDegree =
            ((sudanPoly F a b k t (r + 1)).coeff d).totalDegree := by
          simp only [MvPolynomial.totalDegree, MvPolynomial.support_neg]
        rw [hneg_deg]
        exact coeffTotalDegreeLE_sudanPoly F a b k t (r + 1) d
      · simp
    have hP_deg : coeffTotalDegreeLE 1 P := totalDegree_coeff_messagePoly_le F k t
    have hPEr_high : coeffInIdeal ((P * polyHighPart d₀ E_r) %ₘ G_M) I₂ :=
      (hEr_high_mem.mul_of_coeffTotalDegreeLE_left hm 2 (bilinearSystemList a b k t)
        hEr_high_deg hP_deg le_rfl).modByMonic_map_C (monic_supportVanishingPoly a)
    have hdeg_low : (P * polyLowPart d₀ E_r).degree <
        ((t + (k - 1) * (r + 1 + 1) + 1 : ℕ) : WithBot ℕ) := by
      have h1 : P.degree + (polyLowPart d₀ E_r).degree ≤ P.degree + (d₀ : WithBot ℕ) :=
        add_le_add (le_refl P.degree) (degree_polyLowPart_le d₀ E_r)
      have h2 : P.degree + (d₀ : WithBot ℕ) < (k : WithBot ℕ) + (d₀ : WithBot ℕ) :=
        WithBot.add_lt_add_right (WithBot.coe_ne_bot (a := d₀)) (degree_messagePoly_lt F k t)
      have h3 : ((k + d₀ : ℕ) : WithBot ℕ) ≤
          ((t + (k - 1) * (r + 1 + 1) + 1 : ℕ) : WithBot ℕ) := by
        rw [Nat.cast_le]
        have hmul : (k - 1) * (r + 1 + 1) = (k - 1) * (r + 1) + (k - 1) := by ring
        omega
      refine (Polynomial.degree_mul_le P (polyLowPart d₀ E_r)).trans_lt ?_
      exact (h1.trans_lt h2).trans_le (by exact_mod_cast h3)
    have hPEr_low_coeff : (P * polyLowPart d₀ E_r).coeff u = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (hdeg_low.trans_le (Nat.cast_le.mpr hu1))
    have hRj_E1 : coeffInIdeal ((R_M ^ (r + 1) * keyEquationRemPoly F a b k t) %ₘ G_M) I₂ := by
      have hRj_deg : coeffTotalDegreeLE 0 (R_M ^ (r + 1)) := by
        intro d
        have hmap : R_M ^ (r + 1) = ((lagrangeInterpPoly a b) ^ (r + 1)).map MvPolynomial.C := by
          simp [R_M, Polynomial.map_pow]
        rw [hmap, Polynomial.coeff_map]
        simp
      exact (hE1_mem.mul_of_coeffTotalDegreeLE_left hm 2 (bilinearSystemList a b k t)
        (fun d ↦ totalDegree_coeff_keyEquationRemPoly_le F a b k t d)
        hRj_deg (by omega)).modByMonic_map_C (monic_supportVanishingPoly a)
    have hdecomp : (Lam * P ^ (r + 1 + 1) - Lam * R_M ^ (r + 1 + 1)) %ₘ G_M =
        (P * polyLowPart d₀ E_r) %ₘ G_M +
          (P * polyHighPart d₀ E_r) %ₘ G_M +
          (R_M ^ (r + 1) * keyEquationRemPoly F a b k t) %ₘ G_M := by
      have hidentity : Lam * P ^ (r + 1 + 1) - Lam * R_M ^ (r + 1 + 1) =
          P * (Lam * P ^ (r + 1) - Lam * R_M ^ (r + 1)) +
            R_M ^ (r + 1) * keyEquationPoly F a b k t := by
        rw [keyEquationPoly_def, pow_succ, pow_succ]
        ring
      rw [hidentity,
        Polynomial.add_modByMonic (P * (Lam * P ^ (r + 1) - Lam * R_M ^ (r + 1)))
          (R_M ^ (r + 1) * keyEquationPoly F a b k t),
        ← modByMonic_mul_eq_modByMonic P (Lam * P ^ (r + 1) - Lam * R_M ^ (r + 1)) hG,
        ← modByMonic_mul_eq_modByMonic (R_M ^ (r + 1)) (keyEquationPoly F a b k t) hG]
      change (P * E_r) %ₘ G_M + (R_M ^ (r + 1) * keyEquationRemPoly F a b k t) %ₘ G_M = _
      conv_lhs =>
        rw [← polyLowPart_add_polyHighPart d₀ E_r, mul_add,
          Polynomial.add_modByMonic (P * polyLowPart d₀ E_r) (P * polyHighPart d₀ E_r)]
    have hcoeff_all : ((Lam * P ^ (r + 1 + 1) - Lam * R_M ^ (r + 1 + 1)) %ₘ G_M).coeff u ∈ I₂ := by
      rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_add]
      have hlow_mod : ((P * polyLowPart d₀ E_r) %ₘ G_M).coeff u = 0 := by
        have hmod_self : (P * polyLowPart d₀ E_r) %ₘ G_M = P * polyLowPart d₀ E_r := by
          refine (Polynomial.modByMonic_eq_self_iff hG).mpr ?_
          rw [(monic_supportVanishingPoly a).degree_map _,
            degree_supportVanishingPoly, Fintype.card_fin]
          exact hdeg_low.trans_le (Nat.cast_le.mpr (by omega))
        rw [hmod_self, hPEr_low_coeff]
      rw [hlow_mod, zero_add]
      exact add_mem (hPEr_high u) (hRj_E1 u)
    have hRj2 : (lagrangeInterpPoly a b ^ (r + 1 + 1)).map
        (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F) = R_M ^ (r + 1 + 1) := by
      simp [R_M, Polynomial.map_pow]
    have hdiff2 := coeff_sudanPoly_eq_neg_diff F a b hr2_deg hu1
    rw [hRj2] at hdiff2
    rw [hdiff2] at hcoeff_all
    have hfinal := neg_mem hcoeff_all
    rw [neg_neg] at hfinal
    exact hfinal

end SudanElimination

end Papers.arxiv_2102_02544
