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

public import Papers.arxiv_2102_02544.ErrorEvaluator

/-!
# Symbolic Error Evaluator and Power-Decoding Threshold $q_s$

This module formalizes the symbolic error evaluator polynomial
$\Omega(X) = -(\Lambda(X) R(X) \div G(X))$ (`symbolicErrorEvaluator`), its degree, total-degree,
variable-support, and key-equation properties, and the power-decoding degree parameter $q_s$
(`powerMaxIndex`) from Section 3.2 of Bardet, Mora, and Tillich (`arXiv:2102.02544v3`).

## Main declarations

- **Symbolic error evaluator**:
  `Papers.«arxiv-2102.02544».symbolicErrorEvaluator`,
  `Papers.«arxiv-2102.02544».symbolicErrorEvaluator_def`,
  `Papers.«arxiv-2102.02544».degree_symbolicErrorEvaluator_lt`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_symbolicErrorEvaluator`,
  `Papers.«arxiv-2102.02544».vars_coeff_symbolicErrorEvaluator_subset`,
  `Papers.«arxiv-2102.02544».keyEquation_sub_symbolicErrorEvaluator_eq`,
  `Papers.«arxiv-2102.02544».coeffInIdeal_keyEquation_sub_symbolicErrorEvaluator`,
  `Papers.«arxiv-2102.02544».coeffInIdeal_keyEquation_sub_symbolicErrorEvaluator_span`,
  `Papers.«arxiv-2102.02544».symbolicErrorEvaluator_mul_supportVanishingPoly_of_eval_eq_zero`.
- **Power-decoding threshold $q_s$**:
  `Papers.«arxiv-2102.02544».powerMaxIndex`,
  `Papers.«arxiv-2102.02544».powerMaxIndex_def`,
  `Papers.«arxiv-2102.02544».le_powerMaxIndex_iff`,
  `Papers.«arxiv-2102.02544».powerMaxIndex_add_le_powerMaxIndex_add`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`, Section 3.2):
  - Symbolic error evaluator `\label{eq:definitionOmega}`, degree bound `< t`, total degree `≤ 1`
    in $\lambda_j$, membership $\Lambda P - \Lambda R - \Omega G \in_{\mathrm{coef}}
    \mathcal{I}_2$, and direct key-equation span and evaluation derivations (Item 2):
    `Papers.«arxiv-2102.02544».symbolicErrorEvaluator`,
    `Papers.«arxiv-2102.02544».degree_symbolicErrorEvaluator_lt`,
    `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_symbolicErrorEvaluator`,
    `Papers.«arxiv-2102.02544».vars_coeff_symbolicErrorEvaluator_subset`,
    `Papers.«arxiv-2102.02544».keyEquation_sub_symbolicErrorEvaluator_eq`,
    `Papers.«arxiv-2102.02544».coeffInIdeal_keyEquation_sub_symbolicErrorEvaluator`,
    `Papers.«arxiv-2102.02544».coeffInIdeal_keyEquation_sub_symbolicErrorEvaluator_span`,
    `Papers.«arxiv-2102.02544».symbolicErrorEvaluator_mul_supportVanishingPoly_of_eval_eq_zero`.
  - Power-decoding parameter $q_s = \max\{u : st + u(k - 1) \le sn - 1\}$ and subadditivity:
    `Papers.«arxiv-2102.02544».powerMaxIndex`,
    `Papers.«arxiv-2102.02544».le_powerMaxIndex_iff`,
    `Papers.«arxiv-2102.02544».powerMaxIndex_add_le_powerMaxIndex_add`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators

section SymbolicOmega

/-- Symbolic error evaluator `Ω(X) = - ((Λ(X) * R(X)) /ₘ G(X))` over
`(MvPolynomial (Unknown k t) F)[X]`. -/
def symbolicErrorEvaluator (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  -((errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C) /ₘ
    (supportVanishingPoly a).map MvPolynomial.C)

/-- Defining quotient formula for `symbolicErrorEvaluator`. -/
theorem symbolicErrorEvaluator_def (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    symbolicErrorEvaluator F a b k t =
      -((errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C) /ₘ
        (supportVanishingPoly a).map MvPolynomial.C) :=
  rfl

private lemma degree_le_sub_one_of_lt_se {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (hp : p.degree < n) : p.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  rw [Nat.cast_lt] at hm
  rw [Polynomial.degree_lt_iff_coeff_zero] at hp
  exact hp m (by omega)

/-- Strict degree bound `(symbolicErrorEvaluator F a b k t).degree < t` (so `deg Ω ≤ t - 1`
when `1 ≤ t`, and `Ω = 0` when `t = 0`). -/
theorem degree_symbolicErrorEvaluator_lt (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t : ℕ) :
    (symbolicErrorEvaluator F a b k t).degree < t := by
  let Lam := errorLocatorVarPoly F k t
  let R_M := (lagrangeInterpPoly a b).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hG : G_M.Monic := (monic_supportVanishingPoly a).map _
  rw [symbolicErrorEvaluator_def, Polynomial.degree_neg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hR0 : lagrangeInterpPoly a b = 0 := by
      simp [lagrangeInterpPoly_def, Lagrange.interpolate_apply]
    simp [hR0]
  · by_cases hq : (Lam * R_M) /ₘ G_M = 0
    · rw [hq, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hdiv := Polynomial.modByMonic_add_div (Lam * R_M) G_M
      have hG_deg : G_M.degree = n := by
        rw [(monic_supportVanishingPoly a).degree_map _,
          degree_supportVanishingPoly, Fintype.card_fin]
      have hrem_deg : ((Lam * R_M) %ₘ G_M).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) :=
        degree_le_sub_one_of_lt_se
          ((Polynomial.degree_modByMonic_lt (Lam * R_M) hG).trans_eq hG_deg)
      have hR_deg : R_M.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
        apply degree_le_sub_one_of_lt_se
        refine Polynomial.degree_map_le.trans_lt ?_
        simpa using degree_lagrangeInterpPoly_lt a b
      have hprod_deg : (Lam * R_M).degree ≤ ((t + (n - 1) : ℕ) : WithBot ℕ) := by
        calc
          (Lam * R_M).degree ≤ Lam.degree + R_M.degree := Polynomial.degree_mul_le _ _
          _ ≤ (t : WithBot ℕ) + ((n - 1 : ℕ) : WithBot ℕ) :=
              add_le_add (degree_errorLocatorVarPoly F k t).le hR_deg
          _ = ((t + (n - 1) : ℕ) : WithBot ℕ) := by norm_cast
      have hGq : G_M * ((Lam * R_M) /ₘ G_M) = Lam * R_M - (Lam * R_M) %ₘ G_M :=
        eq_sub_of_add_eq' hdiv
      have hGq_deg : (G_M * ((Lam * R_M) /ₘ G_M)).degree =
          ((n + ((Lam * R_M) /ₘ G_M).natDegree : ℕ) : WithBot ℕ) := by
        rw [mul_comm G_M, hG.degree_mul, hG_deg, Polynomial.degree_eq_natDegree hq, add_comm]
        norm_cast
      have hsub_deg : (Lam * R_M - (Lam * R_M) %ₘ G_M).degree ≤
          ((t + (n - 1) : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_sub_le _ _).trans
          (max_le hprod_deg (hrem_deg.trans (Nat.cast_le.mpr (by omega))))
      rw [← hGq, hGq_deg, Nat.cast_le] at hsub_deg
      rw [Polynomial.degree_eq_natDegree hq, Nat.cast_lt]
      omega

private def restrictVarsSubmoduleSE (F : Type*) [Field F] {σ : Type*} (S : Finset σ) :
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

private lemma coeffTotalDegreeLE_neg_se {σ F : Type*} [CommRing F] {d : ℕ}
    {Q : Polynomial (MvPolynomial σ F)} (hQ : coeffTotalDegreeLE d Q) :
    coeffTotalDegreeLE d (-Q) := by
  intro i
  rw [Polynomial.coeff_neg, ← neg_one_mul, ← MvPolynomial.C_1, ← map_neg]
  exact ((MvPolynomial.totalDegree_mul _ _).trans (by simp)).trans (hQ i)

/-- Every coefficient of `symbolicErrorEvaluator F a b k t` has total degree at most `1`. -/
theorem coeffTotalDegreeLE_symbolicErrorEvaluator (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) (k t : ℕ) :
    coeffTotalDegreeLE 1 (symbolicErrorEvaluator F a b k t) := by
  have hLam : coeffTotalDegreeLE 1 (errorLocatorVarPoly F k t) :=
    totalDegree_coeff_errorLocatorVarPoly_le F k t
  have hR : coeffTotalDegreeLE 0 ((lagrangeInterpPoly a b).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)) := by
    intro d
    rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
  have hprod : coeffTotalDegreeLE 1
      (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C) := by
    intro d
    exact (hLam.mul hR d).trans (by omega)
  exact coeffTotalDegreeLE_neg_se (hprod.divByMonic_map_C (monic_supportVanishingPoly a))

private lemma vars_coeff_mul_map_C_se {σ F : Type*} [CommRing F]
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

/-- Every coefficient of `symbolicErrorEvaluator F a b k t` involves only the error-locator
unknowns `Sum.inr j`. -/
theorem vars_coeff_symbolicErrorEvaluator_subset (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) (k t d : ℕ) :
    ((symbolicErrorEvaluator F a b k t).coeff d).vars ⊆ Finset.image Sum.inr Finset.univ := by
  have hQ : coeffInIdeal (errorLocatorVarPoly F k t *
      (lagrangeInterpPoly a b).map MvPolynomial.C)
      (restrictVarsSubmoduleSE F (Finset.image Sum.inr Finset.univ)) := fun i ↦
    vars_coeff_mul_map_C_se (vars_coeff_errorLocatorVarPoly_subset F k t) i
  rw [symbolicErrorEvaluator_def, Polynomial.coeff_neg]
  exact (MvPolynomial.vars_neg _).subset.trans
    (hQ.divByMonic_map_C (monic_supportVanishingPoly a) d)

/-- When `t + k ≤ n`, `Λ(X) * P(X) - Λ(X) * R(X) - Ω(X) * G(X) = keyEquationRemPoly F a b k t`. -/
theorem keyEquation_sub_symbolicErrorEvaluator_eq (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) {k t : ℕ} (htk : t + k ≤ n) :
    errorLocatorVarPoly F k t * messagePoly F k t -
      errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C -
      symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C =
    keyEquationRemPoly F a b k t := by
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hG : G_M.Monic := (monic_supportVanishingPoly a).map _
  let Q_LR := errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hdiv := Polynomial.modByMonic_add_div Q_LR G_M
  have hmodP : (messagePoly F k t * errorLocatorVarPoly F k t) %ₘ G_M =
      messagePoly F k t * errorLocatorVarPoly F k t := by
    refine (Polynomial.modByMonic_eq_self_iff hG).mpr ?_
    rw [(monic_supportVanishingPoly a).degree_map _,
      degree_supportVanishingPoly, Fintype.card_fin]
    have hdeg_P : (messagePoly F k t * errorLocatorVarPoly F k t).degree < t + k := by
      calc
        (messagePoly F k t * errorLocatorVarPoly F k t).degree
          ≤ (messagePoly F k t).degree + (errorLocatorVarPoly F k t).degree :=
            Polynomial.degree_mul_le _ _
        _ = (messagePoly F k t).degree + t := by rw [degree_errorLocatorVarPoly]
        _ < (k : WithBot ℕ) + t :=
            WithBot.add_lt_add_right WithBot.coe_ne_bot (degree_messagePoly_lt F k t)
        _ = ((t + k : ℕ) : WithBot ℕ) := by norm_cast; ring
    exact hdeg_P.trans_le (Nat.cast_le.mpr htk)
  have hq_eq : G_M * (Q_LR /ₘ G_M) = Q_LR - Q_LR %ₘ G_M := eq_sub_of_add_eq' hdiv
  rw [keyEquationRemPoly_def, keyEquationPoly_def, Polynomial.sub_modByMonic _ _ G_M, hmodP,
    symbolicErrorEvaluator_def]
  have heq : errorLocatorVarPoly F k t * messagePoly F k t -
      errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C -
      -((errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C) /ₘ
          (supportVanishingPoly a).map MvPolynomial.C) *
        (supportVanishingPoly a).map MvPolynomial.C =
      messagePoly F k t * errorLocatorVarPoly F k t - Q_LR %ₘ G_M := by
    calc
      errorLocatorVarPoly F k t * messagePoly F k t -
          errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C -
          -((errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C) /ₘ
              (supportVanishingPoly a).map MvPolynomial.C) *
            (supportVanishingPoly a).map MvPolynomial.C
        = messagePoly F k t * errorLocatorVarPoly F k t - Q_LR + G_M * (Q_LR /ₘ G_M) := by
          dsimp [Q_LR, G_M]
          ring
      _ = messagePoly F k t * errorLocatorVarPoly F k t - Q_LR + (Q_LR - Q_LR %ₘ G_M) := by
          rw [hq_eq]
      _ = messagePoly F k t * errorLocatorVarPoly F k t - Q_LR %ₘ G_M := by ring
  rw [heq, mul_comm ((lagrangeInterpPoly a b).map MvPolynomial.C)]

/-- For `t + k ≤ n` and `2 ≤ D`, every coefficient of `Λ(X) P(X) - Λ(X) R(X) - Ω(X) G(X)` lies
in `dGroebnerSpan m D (bilinearSystemList a b k t)`. -/
theorem coeffInIdeal_keyEquation_sub_symbolicErrorEvaluator {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ} (htk : t + k ≤ n)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m) {D : ℕ} (hD : 2 ≤ D) :
    coeffInIdeal
      (errorLocatorVarPoly F k t * messagePoly F k t -
        errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C -
        symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C)
      (dGroebnerSpan m D (bilinearSystemList a b k t)) := by
  rw [keyEquation_sub_symbolicErrorEvaluator_eq F a b htk]
  intro d
  by_cases hdn : d < n
  · rw [← dGroebnerSpan_keyEquationList_eq ha b k t hm hD]
    exact mem_dGroebnerSpan_of_mem m D
      ((mem_keyEquationList F a b k t _).mpr ⟨⟨d, hdn⟩, rfl⟩)
      ((totalDegree_coeff_keyEquationRemPoly_le F a b k t d).trans hD)
  · have hzero : (keyEquationRemPoly F a b k t).coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((degree_keyEquationRemPoly_lt F a b k t).trans_le (Nat.cast_le.mpr (not_lt.mp hdn)))
    rw [hzero]
    exact zero_mem _

/-- For `t + k ≤ n`, every coefficient of `Λ(X) P(X) - Λ(X) R(X) - Ω(X) G(X)` lies in the
`F`-linear span of `keyEquationList F a b k t`. -/
theorem coeffInIdeal_keyEquation_sub_symbolicErrorEvaluator_span (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) {k t : ℕ} (htk : t + k ≤ n) :
    coeffInIdeal
      (errorLocatorVarPoly F k t * messagePoly F k t -
        errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C -
        symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C)
      (Submodule.span F {f | f ∈ keyEquationList F a b k t}) := by
  rw [keyEquation_sub_symbolicErrorEvaluator_eq F a b htk]
  intro d
  by_cases hdn : d < n
  · exact Submodule.subset_span ((mem_keyEquationList F a b k t _).mpr ⟨⟨d, hdn⟩, rfl⟩)
  · have hzero : (keyEquationRemPoly F a b k t).coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((degree_keyEquationRemPoly_lt F a b k t).trans_le (Nat.cast_le.mpr (not_lt.mp hdn)))
    rw [hzero]
    exact zero_mem _

/-- For `t + k ≤ n`, evaluating `keyEquation_sub_symbolicErrorEvaluator_eq` at any solution
`(pVal, lamVal)` of `keyEquationList F a b k t` directly yields
`(Λ_ground * R) %ₘ G = Λ_ground * P_ground` and `Λ_ground * (P_ground - R) = Ω_ground * G`. -/
theorem symbolicErrorEvaluator_mul_supportVanishingPoly_of_eval_eq_zero {F : Type*} [Field F]
    {n : ℕ} (a b : Fin n → F) {k t : ℕ} (htk : t + k ≤ n)
    {pVal : Fin k → F} {lamVal : Fin t → F}
    (hsol : ∀ f ∈ keyEquationList F a b k t, MvPolynomial.eval (Sum.elim pVal lamVal) f = 0) :
    let P_ground := reconstructedMessagePoly pVal
    let Lam_ground := reconstructedErrorLocator lamVal
    let R := lagrangeInterpPoly a b
    let G := supportVanishingPoly a
    let Omega_ground := -((Lam_ground * R) /ₘ G)
    (Lam_ground * R) %ₘ G = Lam_ground * P_ground ∧
      Lam_ground * (P_ground - R) = Omega_ground * G := by
  intro P_ground Lam_ground R G Omega_ground
  let ev : MvPolynomial (Unknown k t) F →+* F := MvPolynomial.eval (Sum.elim pVal lamVal)
  have hP : (messagePoly F k t).map ev = P_ground := by
    ext d
    rw [Polynomial.coeff_map, coeff_messagePoly, coeff_reconstructedMessagePoly]
    split_ifs with hd
    · simp [ev]
    · simp
  have hLam : (errorLocatorVarPoly F k t).map ev = Lam_ground := by
    ext d
    rw [Polynomial.coeff_map, coeff_errorLocatorVarPoly, coeff_reconstructedErrorLocator]
    split_ifs with hdt hd
    · simp
    · simp [ev]
    · simp
  have hmapC : ∀ Q : F[X],
      (Q.map (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)).map ev = Q := by
    intro Q
    ext d
    simp only [Polynomial.coeff_map, MvPolynomial.eval_C, ev]
  have hrem : (keyEquationRemPoly F a b k t).map ev = 0 := by
    ext d
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hdn : d < n
    · exact hsol _ ((mem_keyEquationList F a b k t _).mpr ⟨⟨d, hdn⟩, rfl⟩)
    · have hzero : (keyEquationRemPoly F a b k t).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          ((degree_keyEquationRemPoly_lt F a b k t).trans_le (Nat.cast_le.mpr (not_lt.mp hdn)))
      rw [hzero, map_zero]
  have hOm : (symbolicErrorEvaluator F a b k t).map ev = Omega_ground := by
    rw [symbolicErrorEvaluator_def, Polynomial.map_neg,
      Polynomial.map_divByMonic ev ((monic_supportVanishingPoly a).map MvPolynomial.C),
      Polynomial.map_mul, hLam, hmapC, hmapC]
  have hkey := congrArg (Polynomial.map ev) (keyEquation_sub_symbolicErrorEvaluator_eq F a b htk)
  rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, hLam, hP, hmapC, hOm, hmapC, hrem] at hkey
  have h2 : Lam_ground * (P_ground - R) = Omega_ground * G := by
    calc
      Lam_ground * (P_ground - R)
        = Lam_ground * P_ground - Lam_ground * R := by ring
      _ = (Lam_ground * P_ground - Lam_ground * R - Omega_ground * G) + Omega_ground * G := by
          ring
      _ = 0 + Omega_ground * G := by rw [hkey]
      _ = Omega_ground * G := zero_add _
  have h1 : (Lam_ground * R) %ₘ G = Lam_ground * P_ground := by
    have hdiv := Polynomial.modByMonic_add_div (Lam_ground * R) G
    apply add_right_cancel (b := G * ((Lam_ground * R) /ₘ G))
    rw [hdiv]
    calc
      Lam_ground * R
        = Lam_ground * P_ground - Lam_ground * (P_ground - R) := by ring
      _ = Lam_ground * P_ground - Omega_ground * G := by rw [h2]
      _ = Lam_ground * P_ground + G * ((Lam_ground * R) /ₘ G) := by
          dsimp [Omega_ground]
          ring
  exact ⟨h1, h2⟩

/-- Maximal power-decoding parameter `q_s = max {u : s * t + u * (k - 1) ≤ s * n - 1}`. -/
def powerMaxIndex (n k t s : ℕ) : ℕ :=
  (s * n - s * t - 1) / (k - 1)

/-- Defining formula for `powerMaxIndex`. -/
theorem powerMaxIndex_def (n k t s : ℕ) :
    powerMaxIndex n k t s = (s * n - s * t - 1) / (k - 1) := rfl

/-- Characterization `u ≤ powerMaxIndex n k t s ↔ s * t + u * (k - 1) ≤ s * n - 1` for `2 ≤ k`
and `s * t + 1 ≤ s * n`. -/
theorem le_powerMaxIndex_iff {n k t s u : ℕ} (hk : 2 ≤ k) (hts : s * t + 1 ≤ s * n) :
    u ≤ powerMaxIndex n k t s ↔ s * t + u * (k - 1) ≤ s * n - 1 := by
  rw [powerMaxIndex_def, Nat.le_div_iff_mul_le (by omega)]
  omega

/-- Subadditivity `u₁ + u₂ ≤ powerMaxIndex n k t (s₁ + s₂)` whenever
`u₁ ≤ powerMaxIndex n k t s₁` and `u₂ ≤ powerMaxIndex n k t s₂` for `2 ≤ k`, `1 ≤ s₁`,
`1 ≤ s₂`, and `t + 1 ≤ n`. -/
theorem powerMaxIndex_add_le_powerMaxIndex_add {n k t s₁ s₂ u₁ u₂ : ℕ} (hk : 2 ≤ k)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (htn : t + 1 ≤ n)
    (hu₁ : u₁ ≤ powerMaxIndex n k t s₁) (hu₂ : u₂ ≤ powerMaxIndex n k t s₂) :
    u₁ + u₂ ≤ powerMaxIndex n k t (s₁ + s₂) := by
  have hts₁ : s₁ * t + 1 ≤ s₁ * n := by nlinarith
  have hts₂ : s₂ * t + 1 ≤ s₂ * n := by nlinarith
  have hts₁₂ : (s₁ + s₂) * t + 1 ≤ (s₁ + s₂) * n := by nlinarith
  have h1 := (le_powerMaxIndex_iff hk hts₁).mp hu₁
  have h2 := (le_powerMaxIndex_iff hk hts₂).mp hu₂
  rw [le_powerMaxIndex_iff hk hts₁₂]
  have hmul_n : (s₁ + s₂) * n = s₁ * n + s₂ * n := by ring
  have hadd : (s₁ + s₂) * t + (u₁ + u₂) * (k - 1) =
      (s₁ * t + u₁ * (k - 1)) + (s₂ * t + u₂ * (k - 1)) := by ring
  omega

end SymbolicOmega

end Papers.arxiv_2102_02544
