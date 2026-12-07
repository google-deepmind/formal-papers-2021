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
# Ground Error Evaluator Polynomial and Nielsen's Power-Decoding Identities

This module formalizes the ground error evaluator polynomial $\Omega(X)$ (`groundErrorEvaluator`),
the divisibility identity $\Lambda_{\mathcal{E}}(P - R) = \Omega G$
(`groundErrorEvaluator_mul_supportVanishingPoly`), the corrected evaluation formula at error
positions (`eval_groundErrorEvaluator_mul_prod`, `eval_groundErrorEvaluator_mem`), and Nielsen's
power-decoding polynomial identities (`nielsen_identity_lt`, `nielsen_identity_mod_ge`) from
Section 3.2 of Bardet, Mora, and Tillich (`arXiv:2102.02544v3`).

## Main declarations

- **Ground error evaluator and key divisibility**:
  `Papers.«arxiv-2102.02544».groundErrorEvaluator`,
  `Papers.«arxiv-2102.02544».groundErrorEvaluator_def`,
  `Papers.«arxiv-2102.02544».degree_groundErrorEvaluator_lt`,
  `Papers.«arxiv-2102.02544».groundErrorEvaluator_mul_supportVanishingPoly`,
  `Papers.«arxiv-2102.02544».eval_groundErrorEvaluator_mul_prod`,
  `Papers.«arxiv-2102.02544».eval_groundErrorEvaluator_mem`.
- **Nielsen's power-decoding identities**:
  `Papers.«arxiv-2102.02544».nielsen_identity_lt`,
  `Papers.«arxiv-2102.02544».nielsen_identity_mod_ge`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`, Section 3.2):
  - Key divisibility `\label{eq:cruciallemma}`:
    `Papers.«arxiv-2102.02544».groundErrorEvaluator`,
    `Papers.«arxiv-2102.02544».degree_groundErrorEvaluator_lt`,
    `Papers.«arxiv-2102.02544».groundErrorEvaluator_mul_supportVanishingPoly`.
  - Corrected error-evaluator interpolation `\label{eq:interpolation}`:
    `Papers.«arxiv-2102.02544».eval_groundErrorEvaluator_mul_prod`,
    `Papers.«arxiv-2102.02544».eval_groundErrorEvaluator_mem`.
  - Nielsen's identities `\label{eq:withoutmod}` and `\label{eq:withmod}`:
    `Papers.«arxiv-2102.02544».nielsen_identity_lt`,
    `Papers.«arxiv-2102.02544».nielsen_identity_mod_ge`.

## Formalization Notes

In Section 3.2 (`\label{eq:interpolation}`), the preprint states $\Omega(a_i) = -e_i$ for
$e_i \neq 0$ alongside $\Lambda(P - R) = \Omega G$ (`\label{eq:cruciallemma}`). Canceling
$\Lambda(X) = \prod_{j \in \mathcal{E}} (X - a_j)$ from $G(X) = \prod_{j=1}^n (X - a_j)$ yields
$P(X) - R(X) = \Omega(X) \prod_{j \notin \mathcal{E}} (X - a_j)$, so the exact evaluation at
$i \in \mathcal{E}$ is $\Omega(a_i) \prod_{j \notin \mathcal{E}} (a_i - a_j) = -e_i$, i.e.,
$\Omega(a_i) = -e_i / \prod_{j \notin \mathcal{E}} (a_i - a_j)$
(`Papers.«arxiv-2102.02544».eval_groundErrorEvaluator_mem`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators

/-! ### 1. Ground error evaluator and key divisibility -/

section GroundErrorEvaluator

/-- Ground error evaluator polynomial `Ω(X) = - ((Λ_E(X) * R(X)) /ₘ G(X))`. -/
def groundErrorEvaluator {F : Type*} [Field F] {n : ℕ} (a b : Fin n → F) (E : Finset (Fin n)) :
    F[X] :=
  -((groundErrorLocator a E * lagrangeInterpPoly a b) /ₘ supportVanishingPoly a)

/-- Defining quotient formula for `groundErrorEvaluator`. -/
theorem groundErrorEvaluator_def {F : Type*} [Field F] {n : ℕ} (a b : Fin n → F)
    (E : Finset (Fin n)) :
    groundErrorEvaluator a b E =
      -((groundErrorLocator a E * lagrangeInterpPoly a b) /ₘ supportVanishingPoly a) :=
  rfl

/-- Degree bound `(groundErrorEvaluator a b E).degree < E.card` (i.e. `deg Ω ≤ |E| - 1`). -/
theorem degree_groundErrorEvaluator_lt {F : Type*} [Field F] {n : ℕ} (a b : Fin n → F)
    (E : Finset (Fin n)) :
    (groundErrorEvaluator a b E).degree < E.card := by
  let Lam := groundErrorLocator a E
  let R := lagrangeInterpPoly a b
  let G := supportVanishingPoly a
  have hG : G.Monic := monic_supportVanishingPoly a
  rw [groundErrorEvaluator_def, Polynomial.degree_neg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hR0 : lagrangeInterpPoly a b = 0 := by
      simp [lagrangeInterpPoly_def, Lagrange.interpolate_apply]
    simp [hR0]
  · by_cases hq : (Lam * R) /ₘ G = 0
    · rw [hq, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hdiv := Polynomial.modByMonic_add_div (Lam * R) G
      have hG_deg : G.degree = n := by
        rw [degree_supportVanishingPoly, Fintype.card_fin]
      have hrem_deg : ((Lam * R) %ₘ G).degree < n :=
        (Polynomial.degree_modByMonic_lt (Lam * R) hG).trans_eq hG_deg
      have hR_deg : R.degree < n := by
        simpa [R] using degree_lagrangeInterpPoly_lt a b
      have hprod_deg : (Lam * R).degree < ((E.card + n : ℕ) : WithBot ℕ) := by
        calc
          (Lam * R).degree ≤ Lam.degree + R.degree := Polynomial.degree_mul_le _ _
          _ = (E.card : WithBot ℕ) + R.degree := by rw [degree_groundErrorLocator]
          _ < (E.card : WithBot ℕ) + n := WithBot.add_lt_add_left WithBot.coe_ne_bot hR_deg
          _ = ((E.card + n : ℕ) : WithBot ℕ) := by norm_cast
      have hGq : G * ((Lam * R) /ₘ G) = Lam * R - (Lam * R) %ₘ G :=
        eq_sub_of_add_eq' hdiv
      have hGq_deg : (G * ((Lam * R) /ₘ G)).degree =
          ((n + ((Lam * R) /ₘ G).natDegree : ℕ) : WithBot ℕ) := by
        rw [mul_comm G, hG.degree_mul, hG_deg, Polynomial.degree_eq_natDegree hq, add_comm]
        norm_cast
      have hrem_lt : ((Lam * R) %ₘ G).degree < ((E.card + n : ℕ) : WithBot ℕ) :=
        hrem_deg.trans_le (Nat.cast_le.mpr (Nat.le_add_left n E.card))
      have hsub_deg : (Lam * R - (Lam * R) %ₘ G).degree < ((E.card + n : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_sub_le _ _).trans_lt (max_lt hprod_deg hrem_lt)
      rw [← hGq, hGq_deg, Nat.cast_lt] at hsub_deg
      rw [Polynomial.degree_eq_natDegree hq, Nat.cast_lt]
      omega

private lemma isCoprime_X_sub_C_field {F : Type*} [Field F] {x y : F} (hxy : x ≠ y) :
    IsCoprime (Polynomial.X - Polynomial.C x) (Polynomial.X - Polynomial.C y) := by
  refine ⟨-Polynomial.C (x - y)⁻¹, Polynomial.C (x - y)⁻¹, ?_⟩
  calc
    -Polynomial.C (x - y)⁻¹ * (Polynomial.X - Polynomial.C x) +
        Polynomial.C (x - y)⁻¹ * (Polynomial.X - Polynomial.C y)
      = Polynomial.C ((x - y)⁻¹ * (x - y)) := by simp [map_mul, map_sub]; ring
    _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hxy), map_one]

/-- When `a : Fin n → F` is injective, `P_ground ∈ Polynomial.degreeLT F k`,
`b l = P_ground.eval (a l)` for all `l ∉ E`, and `E.card + k ≤ n`, we have
`Λ_E(X) * (P_ground(X) - R(X)) = Ω(X) * G(X)`. -/
theorem groundErrorEvaluator_mul_supportVanishingPoly {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k : ℕ}
    {P_ground : F[X]} (hP : P_ground ∈ Polynomial.degreeLT F k)
    {E : Finset (Fin n)} (hEk : E.card + k ≤ n)
    (hb : ∀ l ∉ E, b l = P_ground.eval (a l)) :
    groundErrorLocator a E * (P_ground - lagrangeInterpPoly a b) =
      groundErrorEvaluator a b E * supportVanishingPoly a := by
  have hdvd : supportVanishingPoly a ∣
      groundErrorLocator a E * (P_ground - lagrangeInterpPoly a b) := by
    rw [supportVanishingPoly_def]
    refine Finset.prod_dvd_of_coprime ?_ fun l _ ↦ ?_
    · intro l₁ _ l₂ _ hne
      exact isCoprime_X_sub_C_field (ha.ne hne)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_mul,
        Polynomial.eval_sub, eval_lagrangeInterpPoly ha b l]
      by_cases hl : l ∈ E
      · rw [eval_groundErrorLocator_mem a hl, zero_mul]
      · rw [hb l hl, sub_self, mul_zero]
  obtain ⟨Q, hQ⟩ := hdvd
  have hG : (supportVanishingPoly a).Monic := monic_supportVanishingPoly a
  have hdeg_rem : (groundErrorLocator a E * P_ground).degree < (supportVanishingPoly a).degree := by
    rw [degree_supportVanishingPoly, Fintype.card_fin]
    calc
      (groundErrorLocator a E * P_ground).degree
        ≤ (groundErrorLocator a E).degree + P_ground.degree := Polynomial.degree_mul_le _ _
      _ = (E.card : WithBot ℕ) + P_ground.degree := by rw [degree_groundErrorLocator]
      _ < (E.card : WithBot ℕ) + k :=
          WithBot.add_lt_add_left WithBot.coe_ne_bot (Polynomial.mem_degreeLT.mp hP)
      _ = ((E.card + k : ℕ) : WithBot ℕ) := by norm_cast
      _ ≤ n := Nat.cast_le.mpr hEk
  have hdiv_eq : (groundErrorLocator a E * lagrangeInterpPoly a b) /ₘ supportVanishingPoly a =
      -Q := by
    have hsplit : groundErrorLocator a E * P_ground + supportVanishingPoly a * (-Q) =
        groundErrorLocator a E * lagrangeInterpPoly a b := by
      calc
        groundErrorLocator a E * P_ground + supportVanishingPoly a * (-Q)
          = groundErrorLocator a E * P_ground - supportVanishingPoly a * Q := by ring
        _ = groundErrorLocator a E * P_ground -
              groundErrorLocator a E * (P_ground - lagrangeInterpPoly a b) := by rw [← hQ]
        _ = groundErrorLocator a E * lagrangeInterpPoly a b := by ring
    exact (Polynomial.div_modByMonic_unique (-Q) (groundErrorLocator a E * P_ground) hG
      ⟨hsplit, hdeg_rem⟩).1
  rw [groundErrorEvaluator_def, hdiv_eq, neg_neg, hQ, mul_comm]

/-- Under `Λ_E * (P_ground - R) = Ω * G` and injective `a : Fin n → F`, evaluating `Ω` at `a i`
satisfies `Ω(a_i) * ∏_{j ∉ E} (a_i - a_j) = -(b_i - P_ground(a_i))`. -/
theorem eval_groundErrorEvaluator_mul_prod {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F)
    {P_ground : F[X]} {E : Finset (Fin n)}
    (hkey : groundErrorLocator a E * (P_ground - lagrangeInterpPoly a b) =
      groundErrorEvaluator a b E * supportVanishingPoly a)
    (i : Fin n) :
    (groundErrorEvaluator a b E).eval (a i) *
        (∏ j ∈ Finset.univ \ E, (a i - a j)) =
      -(b i - P_ground.eval (a i)) := by
  have hG_split : supportVanishingPoly a =
      groundErrorLocator a E * ∏ j ∈ Finset.univ \ E, (Polynomial.X - Polynomial.C (a j)) := by
    rw [supportVanishingPoly_def, groundErrorLocator_def]
    exact (Finset.prod_sdiff (f := fun j ↦ Polynomial.X - Polynomial.C (a j))
      (Finset.subset_univ E)).symm.trans (mul_comm _ _)
  have hcancel : P_ground - lagrangeInterpPoly a b =
      groundErrorEvaluator a b E *
        ∏ j ∈ Finset.univ \ E, (Polynomial.X - Polynomial.C (a j)) := by
    apply mul_left_cancel₀ (monic_groundErrorLocator a E).ne_zero
    calc
      groundErrorLocator a E * (P_ground - lagrangeInterpPoly a b)
        = groundErrorEvaluator a b E * supportVanishingPoly a := hkey
      _ = groundErrorLocator a E *
            (groundErrorEvaluator a b E *
              ∏ j ∈ Finset.univ \ E, (Polynomial.X - Polynomial.C (a j))) := by
          rw [hG_split]
          ring
  have hev := congrArg (fun Q : F[X] ↦ Q.eval (a i)) hcancel
  rw [Polynomial.eval_sub, eval_lagrangeInterpPoly ha b i, Polynomial.eval_mul,
    Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
  calc
    (groundErrorEvaluator a b E).eval (a i) * ∏ j ∈ Finset.univ \ E, (a i - a j)
      = P_ground.eval (a i) - b i := hev.symm
    _ = -(b i - P_ground.eval (a i)) := by ring

/-- Under `Λ_E * (P_ground - R) = Ω * G` and injective `a : Fin n → F`, at any error position
`i ∈ E` we have `Ω(a_i) = -(b_i - P_ground(a_i)) / ∏_{j ∉ E} (a_i - a_j)`. -/
theorem eval_groundErrorEvaluator_mem {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F)
    {P_ground : F[X]} {E : Finset (Fin n)}
    (hkey : groundErrorLocator a E * (P_ground - lagrangeInterpPoly a b) =
      groundErrorEvaluator a b E * supportVanishingPoly a)
    {i : Fin n} (hi : i ∈ E) :
    (groundErrorEvaluator a b E).eval (a i) =
      -(b i - P_ground.eval (a i)) / (∏ j ∈ Finset.univ \ E, (a i - a j)) := by
  have hne : (∏ j ∈ Finset.univ \ E, (a i - a j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (ha.ne ?_)
    rintro rfl
    exact (Finset.mem_sdiff.mp hj).2 hi
  exact eq_div_of_mul_eq hne (eval_groundErrorEvaluator_mul_prod ha b hkey i)

end GroundErrorEvaluator

/-! ### 2. Nielsen's power-decoding polynomial identities -/

section NielsenIdentities

private lemma binomial_step_sum_eq {R : Type*} [CommRing R]
    (A₀ B₀ C₀ D₀ : R) (m u : ℕ) :
    (∑ i ∈ Finset.range (m + 1),
        (Nat.choose u i : R) * A₀ ^ (m + 1 - i) * B₀ ^ (u + 1 - i) * C₀ ^ i * D₀ ^ i) +
      (∑ i ∈ Finset.range (m + 1),
        (Nat.choose u i : R) * A₀ ^ (m - i) * B₀ ^ (u - i) * C₀ ^ (i + 1) * D₀ ^ (i + 1)) =
      (∑ i ∈ Finset.range (m + 1),
        (Nat.choose (u + 1) i : R) * A₀ ^ (m + 1 - i) * B₀ ^ (u + 1 - i) * C₀ ^ i * D₀ ^ i) +
        (Nat.choose u m : R) * B₀ ^ (u - m) * C₀ ^ (m + 1) * D₀ ^ (m + 1) := by
  rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
  have htop : (Nat.choose u m : R) * A₀ ^ (m - m) * B₀ ^ (u - m) * C₀ ^ (m + 1) * D₀ ^ (m + 1) =
      (Nat.choose u m : R) * B₀ ^ (u - m) * C₀ ^ (m + 1) * D₀ ^ (m + 1) := by
    rw [Nat.sub_self, pow_zero, mul_one]
  rw [htop]
  have hlow : ((∑ k ∈ Finset.range m, (Nat.choose u (k + 1) : R) * A₀ ^ (m + 1 - (k + 1)) *
        B₀ ^ (u + 1 - (k + 1)) * C₀ ^ (k + 1) * D₀ ^ (k + 1)) +
        (Nat.choose u 0 : R) * A₀ ^ (m + 1 - 0) * B₀ ^ (u + 1 - 0) * C₀ ^ 0 * D₀ ^ 0) +
      (∑ k ∈ Finset.range m, (Nat.choose u k : R) * A₀ ^ (m - k) * B₀ ^ (u - k) *
        C₀ ^ (k + 1) * D₀ ^ (k + 1)) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (u + 1) k : R) * A₀ ^ (m + 1 - k) *
        B₀ ^ (u + 1 - k) * C₀ ^ k * D₀ ^ k := by
    conv_rhs => rw [Finset.sum_range_succ' _ m]
    simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
    rw [add_assoc, add_comm (A₀ ^ (m + 1) * B₀ ^ (u + 1)), ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : m - k = m + 1 - (k + 1) := by omega
    have hk2 : u - k = u + 1 - (k + 1) := by omega
    rw [hk1, hk2, Nat.choose_succ_succ, Nat.cast_add]
    ring
  calc
    _ = (((∑ k ∈ Finset.range m, (Nat.choose u (k + 1) : R) * A₀ ^ (m + 1 - (k + 1)) *
          B₀ ^ (u + 1 - (k + 1)) * C₀ ^ (k + 1) * D₀ ^ (k + 1)) +
          (Nat.choose u 0 : R) * A₀ ^ (m + 1 - 0) * B₀ ^ (u + 1 - 0) * C₀ ^ 0 * D₀ ^ 0) +
        (∑ k ∈ Finset.range m, (Nat.choose u k : R) * A₀ ^ (m - k) * B₀ ^ (u - k) *
          C₀ ^ (k + 1) * D₀ ^ (k + 1))) +
        (Nat.choose u m : R) * B₀ ^ (u - m) * C₀ ^ (m + 1) * D₀ ^ (m + 1) := by ring
    _ = _ := by rw [hlow]

private lemma nielsen_step_sum {R : Type*} [CommRing R]
    (Lam P R_poly Omega G : R[X]) (hrel : Lam * (P - R_poly) = Omega * G)
    {s u : ℕ} (hs : 1 ≤ s) (hsu : s ≤ u) :
    (∑ i ∈ Finset.range s,
      (Lam ^ (s - i) * Omega ^ i) * (Nat.choose u i : R[X]) * R_poly ^ (u - i) * G ^ i) * P =
    (∑ i ∈ Finset.range s,
      (Lam ^ (s - i) * Omega ^ i) * (Nat.choose (u + 1) i : R[X]) *
        R_poly ^ (u + 1 - i) * G ^ i) +
      (Nat.choose u (s - 1) : R[X]) * R_poly ^ (u - (s - 1)) * Omega ^ s * G ^ s := by
  have hLP : Lam * P = Lam * R_poly + Omega * G := by
    calc
      Lam * P = Lam * (P - R_poly) + Lam * R_poly := by ring
      _ = Omega * G + Lam * R_poly := by rw [hrel]
      _ = Lam * R_poly + Omega * G := add_comm _ _
  have hsplit : ∀ i ∈ Finset.range s,
      (Lam ^ (s - i) * Omega ^ i) * (Nat.choose u i : R[X]) * R_poly ^ (u - i) * G ^ i * P =
        (Nat.choose u i : R[X]) * Lam ^ (s - i) * R_poly ^ (u + 1 - i) * Omega ^ i * G ^ i +
        (Nat.choose u i : R[X]) * Lam ^ (s - 1 - i) * R_poly ^ (u - i) *
          Omega ^ (i + 1) * G ^ (i + 1) := by
    intro i hi
    have his : i < s := Finset.mem_range.mp hi
    have hsi : s - i = (s - 1 - i) + 1 := by omega
    have hui : u + 1 - i = (u - i) + 1 := by omega
    calc
      (Lam ^ (s - i) * Omega ^ i) * (Nat.choose u i : R[X]) * R_poly ^ (u - i) * G ^ i * P
        = Lam ^ (s - 1 - i) * (Lam * P) * Omega ^ i * (Nat.choose u i : R[X]) *
            R_poly ^ (u - i) * G ^ i := by
          rw [hsi, pow_succ]
          ring
      _ = Lam ^ (s - 1 - i) * (Lam * R_poly + Omega * G) * Omega ^ i *
            (Nat.choose u i : R[X]) * R_poly ^ (u - i) * G ^ i := by rw [hLP]
      _ = (Nat.choose u i : R[X]) * (Lam ^ (s - 1 - i) * Lam) *
            (R_poly ^ (u - i) * R_poly) * Omega ^ i * G ^ i +
          (Nat.choose u i : R[X]) * Lam ^ (s - 1 - i) * R_poly ^ (u - i) *
            (Omega ^ i * Omega) * (G ^ i * G) := by ring
      _ = (Nat.choose u i : R[X]) * Lam ^ (s - i) * R_poly ^ (u + 1 - i) * Omega ^ i * G ^ i +
          (Nat.choose u i : R[X]) * Lam ^ (s - 1 - i) * R_poly ^ (u - i) *
            Omega ^ (i + 1) * G ^ (i + 1) := by
          rw [← pow_succ, ← hsi, ← pow_succ, ← hui, ← pow_succ, ← pow_succ]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hm1 : m + 1 - 1 = m := by omega
  simp_rw [hm1]
  have hstep := binomial_step_sum_eq Lam R_poly Omega G m u
  have hcomm1 : ∀ i,
      (Nat.choose (u + 1) i : R[X]) * Lam ^ (m + 1 - i) *
        R_poly ^ (u + 1 - i) * Omega ^ i * G ^ i =
      (Lam ^ (m + 1 - i) * Omega ^ i) * (Nat.choose (u + 1) i : R[X]) *
        R_poly ^ (u + 1 - i) * G ^ i := fun i ↦ by ring
  simp_rw [hcomm1] at hstep
  exact hstep

/-- If `Lam * (P - R_poly) = Omega * G` and `u ≤ s`, then
`Λ^s P^u = ∑_{i=0}^u (Λ^{s-i} Ω^i) \binom{u}{i} R^{u-i} G^i`. -/
theorem nielsen_identity_lt {R : Type*} [CommRing R]
    (Lam P R_poly Omega G : R[X]) (hrel : Lam * (P - R_poly) = Omega * G)
    {s u : ℕ} (hus : u ≤ s) :
    Lam ^ s * P ^ u =
      ∑ i ∈ Finset.range (u + 1),
        (Lam ^ (s - i) * Omega ^ i) * (Nat.choose u i : R[X]) * R_poly ^ (u - i) * G ^ i := by
  have hLP : Lam * P = Lam * R_poly + Omega * G := by
    calc
      Lam * P = Lam * (P - R_poly) + Lam * R_poly := by ring
      _ = Omega * G + Lam * R_poly := by rw [hrel]
      _ = Lam * R_poly + Omega * G := add_comm _ _
  have hs_split : s = (s - u) + u := (Nat.sub_add_cancel hus).symm
  calc
    Lam ^ s * P ^ u = Lam ^ (s - u) * (Lam * P) ^ u := by
      conv_lhs => rw [hs_split, pow_add, mul_assoc, ← mul_pow]
    _ = Lam ^ (s - u) * (Lam * R_poly + Omega * G) ^ u := by rw [hLP]
    _ = Lam ^ (s - u) *
          ∑ i ∈ Finset.range (u + 1),
            (Lam * R_poly) ^ i * (Omega * G) ^ (u - i) * (Nat.choose u i : R[X]) := by
        rw [add_pow]
    _ = Lam ^ (s - u) *
          ∑ i ∈ Finset.range (u + 1),
            (Lam * R_poly) ^ (u - i) * (Omega * G) ^ i * (Nat.choose u i : R[X]) := by
        rw [← Finset.sum_range_reflect]
        simp_rw [Nat.add_sub_cancel]
        refine congrArg (Lam ^ (s - u) * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
        have hiu : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.sub_sub_self hiu, Nat.choose_symm hiu]
    _ = ∑ i ∈ Finset.range (u + 1),
          (Lam ^ (s - i) * Omega ^ i) * (Nat.choose u i : R[X]) * R_poly ^ (u - i) * G ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiu : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsi : s - u + (u - i) = s - i := by omega
        calc
          Lam ^ (s - u) * ((Lam * R_poly) ^ (u - i) * (Omega * G) ^ i * (Nat.choose u i : R[X]))
            = (Lam ^ (s - u) * Lam ^ (u - i)) * Omega ^ i * (Nat.choose u i : R[X]) *
                R_poly ^ (u - i) * G ^ i := by
              rw [mul_pow, mul_pow]
              ring
          _ = (Lam ^ (s - i) * Omega ^ i) * (Nat.choose u i : R[X]) * R_poly ^ (u - i) * G ^ i := by
              rw [← pow_add, hsi]

private lemma modByMonic_mul_left_mod {R : Type*} [CommRing R] (A B : R[X]) {H : R[X]}
    (hH : H.Monic) :
    ((A %ₘ H) * B) %ₘ H = (A * B) %ₘ H := by
  have hdiv := Polynomial.modByMonic_add_div A H
  have hmul : A * B = (A %ₘ H) * B + H * ((A /ₘ H) * B) := by
    calc
      A * B = (A %ₘ H + H * (A /ₘ H)) * B := by rw [hdiv]
      _ = (A %ₘ H) * B + H * ((A /ₘ H) * B) := by ring
  rw [hmul, Polynomial.add_modByMonic ((A %ₘ H) * B) (H * ((A /ₘ H) * B)),
    (Polynomial.modByMonic_eq_zero_iff_dvd hH).mpr (dvd_mul_right H _), add_zero]

/-- If `G` is monic, `Lam * (P - R_poly) = Omega * G`, `1 ≤ s`, and `s ≤ u`, then
`(Lam^s * P^u) %ₘ (G^s) = (∑_{i=0}^{s-1} (Lam^{s-i} * Omega^i) * \binom{u}{i} * R_poly^{u-i} *`
`G^i) %ₘ (G^s)`. -/
theorem nielsen_identity_mod_ge {R : Type*} [CommRing R]
    (Lam P R_poly Omega G : R[X]) (hG : G.Monic) (hrel : Lam * (P - R_poly) = Omega * G)
    {s u : ℕ} (hs : 1 ≤ s) (hsu : s ≤ u) :
    (Lam ^ s * P ^ u) %ₘ (G ^ s) =
      (∑ i ∈ Finset.range s,
        (Lam ^ (s - i) * Omega ^ i) * (Nat.choose u i : R[X]) * R_poly ^ (u - i) * G ^ i) %ₘ
        (G ^ s) := by
  have hGs : (G ^ s).Monic := hG.pow s
  induction u, hsu using Nat.le_induction with
  | base =>
    rw [nielsen_identity_lt Lam P R_poly Omega G hrel le_rfl, Finset.sum_range_succ,
      Polynomial.add_modByMonic]
    have hdiv : G ^ s ∣
        (Lam ^ (s - s) * Omega ^ s) * (Nat.choose s s : R[X]) * R_poly ^ (s - s) * G ^ s :=
      dvd_mul_left _ _
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGs).mpr hdiv, add_zero]
  | succ u hsu ih =>
    have hmul_mod : (Lam ^ s * P ^ (u + 1)) %ₘ (G ^ s) =
        ((∑ i ∈ Finset.range s,
          (Lam ^ (s - i) * Omega ^ i) * (Nat.choose u i : R[X]) *
            R_poly ^ (u - i) * G ^ i) * P) %ₘ (G ^ s) := by
      have hpow : Lam ^ s * P ^ (u + 1) = (Lam ^ s * P ^ u) * P := by
        rw [pow_succ]
        ring
      rw [hpow, ← modByMonic_mul_left_mod (Lam ^ s * P ^ u) P hGs, ih,
        modByMonic_mul_left_mod _ P hGs]
    rw [hmul_mod, nielsen_step_sum Lam P R_poly Omega G hrel hs hsu,
      Polynomial.add_modByMonic]
    have hdiv : G ^ s ∣
        (Nat.choose u (s - 1) : R[X]) * R_poly ^ (u - (s - 1)) * Omega ^ s * G ^ s :=
      dvd_mul_left _ _
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGs).mpr hdiv, add_zero]

end NielsenIdentities

end Papers.arxiv_2102_02544
