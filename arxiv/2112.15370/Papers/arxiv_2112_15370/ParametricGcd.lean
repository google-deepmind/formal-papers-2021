module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2112_15370.GcdNonvanishing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# Parametric GCD via Multi-Polynomial Subresultants

This module completes the formalization of the parametric greatest common divisor theorem for
univariate polynomials over an algebraically closed field from Hoon Hong and Jing Yang,
*Subresultant of several univariate polynomials* (`arXiv:2112.15370v4`), under standard Lean
axioms:

- **Vanishing criterion above $\mathrm{icdeg}(F)$**: `lem_part_b` proves that $S_\delta(F) = 0$
  whenever $\mathrm{icdeg}(F) \prec_{\mathrm{glex}} \delta$ and $F_0 \ne 0$.
- **Parametric GCD characterization**: `validSubresTuples`, `maxSubresTuple`,
  `thm_gcd_of_isMax`, and `thm_gcd` identify $\mathrm{icdeg}(F)$ with the
  $\succ_{\mathrm{glex}}$-maximum exponent tuple $\delta$ satisfying $s_\delta(F) \ne 0$, and
  prove $\gcd(F) = S_\delta(F) / s_\delta(F)$.
- **Worked example**: `example_parametric_gcd_deg_two` derives the explicit 6-branch nested-`if`
  parametric GCD formula for $F = (F_0, F_1, F_2)$ with $\deg F_0 = 2$.

## Main declarations

- `Papers.arxiv_2112_15370.lem_part_b`: vanishing of $S_\delta(F)$ for
  $\mathrm{icdeg}(F) \prec_{\mathrm{glex}} \delta$.
- `Papers.arxiv_2112_15370.validSubresTuples`, `Papers.arxiv_2112_15370.maxSubresTuple`,
  `Papers.arxiv_2112_15370.thm_gcd_of_isMax`, `Papers.arxiv_2112_15370.thm_gcd`:
  parametric GCD characterization via the $\succ_{\mathrm{glex}}$-maximum nonvanishing
  principal subresultant.
- `Papers.arxiv_2112_15370.example_parametric_gcd_deg_two`: explicit degree-2 parametric GCD
  formula.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- , : `lem_part_b`.
- : `validSubresTuples`, `maxSubresTuple`, `thm_gcd_of_isMax`, `thm_gcd`, and
  `example_parametric_gcd_deg_two`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Vanishing for tuples glex-greater than `icdeg F` -/

/-- Vanishing of $S_\delta(F)$ whenever $\mathrm{icdeg}(F) \prec_{\mathrm{glex}} \delta$ and
$F_0 \ne 0$. -/
theorem lem_part_b {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hgt : glexLT (icdeg F) δ) :
    subresultantPoly F δ = 0 := by
  by_cases hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree
  · obtain ⟨l, hl⟩ := exists_prefix_sum_gt_of_glexLT hgt
    let θ := icdeg F
    let d₀ := (F 0).natDegree
    let m_θ : ℕ := ∑ j ∈ Finset.univ.filter (· ≤ l), θ j
    let m_δ : ℕ := ∑ j ∈ Finset.univ.filter (· ≤ l), δ j
    have hm_lt : m_θ < m_δ := hl
    have hm_δ_sum : m_δ ≤ ∑ j : Fin t, δ j :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hm_δ_le : m_δ ≤ d₀ := le_trans hm_δ_sum hδ
    have hm_θ_eq : m_θ = d₀ - (incrementalGcd F l.succ).natDegree := by
      have h1 := sum_icdeg_prefix_add_natDegree F hF₀ l.succ
      have hfilt :
          Finset.univ.filter (fun j : Fin t ↦ j.castSucc < l.succ) =
            Finset.univ.filter (· ≤ l) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
          Fin.val_castSucc, Fin.val_succ, Nat.lt_succ_iff]
      rw [hfilt] at h1
      change m_θ + (incrementalGcd F l.succ).natDegree = d₀ at h1
      omega
    let M : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) (MvPolynomial (Fin d₀) K)[X] :=
      deformedNumMatrix F hF₀ δ hδ
    let p : Fin (d₀ + 1) → Prop := fun k ↦ k.1 < m_δ
    have hi_le_of_p : ∀ {row : Fin (d₀ + 1)} {i : Fin t} {r : Fin (δ i)},
        subresNumRowEquiv δ hδ (Sum.inl ⟨i, r⟩) = row → p row → i ≤ l := by
      intro row i r hs hrow
      by_contra hi_gt
      have hlt_i : l < i := not_le.mp hi_gt
      have hsub : Finset.univ.filter (· ≤ l) ⊆ Finset.univ.filter (· < i) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans_lt hlt_i
      have hle_sum : m_δ ≤ ∑ j ∈ Finset.univ.filter (· < i), δ j :=
        Finset.sum_le_sum_of_subset hsub
      have hrow_val : row.1 = (∑ j ∈ Finset.univ.filter (· < i), δ j) + r.1 := by
        rw [← hs, subresNumRowEquiv_inl_val, finSigmaEquiv_val]
      have hp_row : row.1 < m_δ := hrow
      omega
    have hp_vanish : ∀ row, p row → ∀ col, ¬ p col → M row col = 0 := by
      intro row hrow col hcol
      have hcol_ge : m_δ ≤ col.1 := not_lt.mp hcol
      obtain ⟨s, hs⟩ := (subresNumRowEquiv δ hδ).surjective row
      have hrow_symm : (subresNumRowEquiv δ hδ).symm row = s := by
        rw [← hs, Equiv.symm_apply_apply]
      rcases s with ⟨i, r⟩ | r
      · have hi_le : i ≤ l := hi_le_of_p hs hrow
        by_cases hlt_d0 : col.1 < d₀
        · have hcol_eq : col = Fin.castSucc ⟨col.1, hlt_d0⟩ := by ext; rfl
          dsimp only [M]
          rw [hcol_eq, deformedNumMatrix_apply_of_inl_castSucc F hF₀ δ hδ hrow_symm]
          have hge :
              (F 0).natDegree - (incrementalGcd F i.succ).natDegree ≤ col.1 := by
            have hdeg_le :
                (incrementalGcd F l.succ).natDegree ≤ (incrementalGcd F i.succ).natDegree :=
              natDegree_incrementalGcd_antitone F hF₀ (Fin.succ_le_succ_iff.mpr hi_le)
            have hdeg_le0 : (incrementalGcd F i.succ).natDegree ≤ (F 0).natDegree := by
              have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le i.succ)
              dsimp only at h
              rwa [natDegree_incrementalGcd_zero] at h
            dsimp only [d₀] at *
            omega
          rw [deformedTuple_succ_eval_X_eq_zero F i hge, mul_zero, Polynomial.C_0]
        · have hcol_last : col = Fin.last d₀ := by
            ext; have := col.2; rw [Fin.val_last]; omega
          dsimp only [M]
          rw [hcol_last, deformedNumMatrix_apply_of_inl_last F hF₀ δ hδ hrow_symm]
      · have hrow_val : row.1 = (∑ j : Fin t, δ j) + r.1 := by
          rw [← hs, subresNumRowEquiv_inr_val]
        have hp_row : row.1 < m_δ := hrow
        omega
    have hdet_mul := M.twoBlockTriangular_det' p hp_vanish
    have htop_zero : (M.toSquareBlockProp p).det = 0 := by
      let col₀ : Fin (d₀ + 1) := ⟨m_δ - 1, by omega⟩
      have hcol₀_p : p col₀ := by change m_δ - 1 < m_δ; omega
      refine Matrix.det_eq_zero_of_column_eq_zero ⟨col₀, hcol₀_p⟩ fun ⟨row, hrow⟩ ↦ ?_
      rw [Matrix.toSquareBlockProp_def, Matrix.of_apply]
      have hlt_d0 : col₀.1 < d₀ := by change m_δ - 1 < d₀; omega
      have hcol₀_eq : col₀ = Fin.castSucc ⟨col₀.1, hlt_d0⟩ := by ext; rfl
      obtain ⟨s, hs⟩ := (subresNumRowEquiv δ hδ).surjective row
      have hrow_symm : (subresNumRowEquiv δ hδ).symm row = s := by
        rw [← hs, Equiv.symm_apply_apply]
      rcases s with ⟨i, r⟩ | r
      · have hi_le : i ≤ l := hi_le_of_p hs hrow
        have hge :
            (F 0).natDegree - (incrementalGcd F i.succ).natDegree ≤ col₀.1 := by
          have hdeg_le :
              (incrementalGcd F l.succ).natDegree ≤ (incrementalGcd F i.succ).natDegree :=
            natDegree_incrementalGcd_antitone F hF₀ (Fin.succ_le_succ_iff.mpr hi_le)
          have hdeg_le0 : (incrementalGcd F i.succ).natDegree ≤ (F 0).natDegree := by
            have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le i.succ)
            dsimp only at h
            rwa [natDegree_incrementalGcd_zero] at h
          change _ ≤ m_δ - 1
          dsimp only [d₀] at *
          omega
        dsimp only [M]
        rw [hcol₀_eq, deformedNumMatrix_apply_of_inl_castSucc F hF₀ δ hδ hrow_symm,
          deformedTuple_succ_eval_X_eq_zero F i hge, mul_zero, Polynomial.C_0]
      · have hrow_val : row.1 = (∑ j : Fin t, δ j) + r.1 := by
          rw [← hs, subresNumRowEquiv_inr_val]
        have hp_row : row.1 < m_δ := hrow
        omega
    have hM_det : M.det = 0 := by rw [hdet_mul, htop_zero, zero_mul]
    have hmul_det := det_deformedNumMatrix_eq F hF₀ δ hδ
    change M.det = _ at hmul_det
    rw [hM_det] at hmul_det
    have hvand_ne :
        Polynomial.C
          (Matrix.vandermonde
            (MvPolynomial.X : Fin d₀ → MvPolynomial (Fin d₀) K)).det ≠
          (0 : (MvPolynomial (Fin d₀) K)[X]) := by
      rw [Ne, Polynomial.C_eq_zero]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr (fun m n h ↦ (MvPolynomial.X_inj m n).mp h)
    have hquot_B :
        evalToDeformedRing F hF₀
            (subresVandermondeQuot (deformedTuple F) δ
              ((deformedTuple_zero_natDegree F hF₀).symm ▸ hδ)) = 0 :=
      mul_right_cancel₀ hvand_ne (hmul_det.symm.trans (zero_mul _).symm)
    have hquot_K :
        MvPolynomial.eval (fun c ↦ Polynomial.C (coherentRoots F hF₀ c))
            (subresVandermondeQuot F δ hδ) = 0 := by
      rw [← evalToDeformedRing_subresVandermondeQuot_map F hF₀ δ hδ, hquot_B, Polynomial.map_zero]
    rw [subresultantPoly_eq_subresultantPolyOfRoots F δ (coherentRoots F hF₀) hF₀
      (poly_zero_eq_prod_coherentRoots F hF₀), subresultantPolyOfRoots_def, dite_eq_left hδ]
    split_ifs
    · rw [hquot_K, mul_zero]
    · rfl
  · exact subresultantPoly_eq_zero_of_lt_sum F δ (lt_of_not_ge hδ)

/-! ### Parametric GCD characterization -/

/-- The finite set of graded-lexicographic tuples $\gamma \in \mathbb{N}^t$ with $|\gamma| \le
\deg F_0$ whose principal subresultant $s_\gamma(F)$ is nonzero. -/
noncomputable def validSubresTuples {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) : Finset (GlexTuple t) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin t ↦ Finset.range ((F 0).natDegree + 1)).image toGlex).filter
    fun γ ↦ subresultant F (ofGlex γ) ≠ 0

/-- Membership characterization for `validSubresTuples`. -/
theorem mem_validSubresTuples {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (γ : GlexTuple t) :
    γ ∈ validSubresTuples F ↔ subresultant F (ofGlex γ) ≠ 0 := by
  classical
  rw [validSubresTuples, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun hne ↦ ⟨⟨ofGlex γ, ?_, toGlex_ofGlex γ⟩, hne⟩⟩
  have hpoly_ne : subresultantPoly F (ofGlex γ) ≠ 0 := by
    intro h0
    apply hne
    rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def, h0,
      Polynomial.coeff_zero]
  have hsum_le : ∑ i : Fin t, ofGlex γ i ≤ (F 0).natDegree := by
    by_contra hlt
    exact hpoly_ne (subresultantPoly_eq_zero_of_lt_sum F (ofGlex γ) (lt_of_not_ge hlt))
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hi_le : ofGlex γ i ≤ ∑ j : Fin t, ofGlex γ j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The set `validSubresTuples F` is nonempty whenever $F_0 \ne 0$, since it contains `toGlex 0`. -/
theorem validSubresTuples_nonempty {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    (validSubresTuples F).Nonempty :=
  ⟨toGlex 0, (mem_validSubresTuples F (toGlex 0)).mpr
    (by rw [ofGlex_toGlex]; exact subresultant_zero_ne_zero F hF₀)⟩

/-- The $\succ_{\mathrm{glex}}$-maximum exponent tuple $\delta$ with $s_\delta(F) \ne 0$ for
$F_0 \ne 0$. -/
noncomputable def maxSubresTuple {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) : Fin t → ℕ :=
  ofGlex ((validSubresTuples F).max' (validSubresTuples_nonempty F hF₀))

/-- Definitional unfolding of `maxSubresTuple`. -/
theorem maxSubresTuple_def {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    maxSubresTuple F hF₀ =
      ofGlex ((validSubresTuples F).max' (validSubresTuples_nonempty F hF₀)) := by
  rfl

/-- The principal subresultant at `maxSubresTuple F hF₀` is nonzero. -/
theorem subresultant_maxSubresTuple_ne_zero {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    subresultant F (maxSubresTuple F hF₀) ≠ 0 :=
  (mem_validSubresTuples F _).mp (Finset.max'_mem _ _)

/-- Every tuple $\gamma$ with $s_\gamma(F) \ne 0$ satisfies
$\gamma \preceq_{\mathrm{glex}} \mathrm{maxSubresTuple}(F)$. -/
theorem glexLE_maxSubresTuple {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (γ : Fin t → ℕ)
    (hne : subresultant F γ ≠ 0) :
    glexLE γ (maxSubresTuple F hF₀) := by
  rw [← glexLE_iff, maxSubresTuple_def, toGlex_ofGlex]
  exact Finset.le_max' (validSubresTuples F) (toGlex γ)
    ((mem_validSubresTuples F (toGlex γ)).mpr (by rw [ofGlex_toGlex]; exact hne))

/-- Characterization of $\mathrm{icdeg}(F)$ and $\gcd(F)$ for any $\succ_{\mathrm{glex}}$-maximal
exponent tuple $\delta$ satisfying $s_\delta(F) \ne 0$. -/
theorem thm_gcd_of_isMax {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hne : subresultant F δ ≠ 0)
    (hmax : ∀ γ : Fin t → ℕ, subresultant F γ ≠ 0 → glexLE γ δ) :
    icdeg F = δ ∧
      polyTupleGcd F = subresultantPoly F δ / Polynomial.C (subresultant F δ) := by
  have ha := lem_part_a F hF₀
  have hle1 : toGlex (icdeg F) ≤ toGlex δ := (glexLE_iff _ _).mpr (hmax (icdeg F) ha.1)
  have hle2 : toGlex δ ≤ toGlex (icdeg F) := by
    by_contra hlt
    have hgt : glexLT (icdeg F) δ := (glexLT_iff _ _).mp (lt_of_not_ge hlt)
    have hpoly0 := lem_part_b F hF₀ δ hgt
    apply hne
    rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def, hpoly0,
      Polynomial.coeff_zero]
  have heq : icdeg F = δ := toGlex.injective (le_antisymm hle1 hle2)
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact ha.2

/-- **Parametric GCD in terms of subresultants**: for $F_0 \ne 0$ over an algebraically closed
field $K$, if $\delta = \max_{\succ_{\mathrm{glex}}} \{\gamma : s_\gamma(F) \ne 0\}$, then
$\mathrm{icdeg}(F) = \delta$ and $\gcd(F) = S_\delta(F) / s_\delta(F)$. -/
theorem thm_gcd {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    icdeg F = maxSubresTuple F hF₀ ∧
      polyTupleGcd F =
        subresultantPoly F (maxSubresTuple F hF₀) /
          Polynomial.C (subresultant F (maxSubresTuple F hF₀)) :=
  thm_gcd_of_isMax F hF₀ (maxSubresTuple F hF₀) (subresultant_maxSubresTuple_ne_zero F hF₀)
    (glexLE_maxSubresTuple F hF₀)

/-! ### Worked example: degree-2 parametric GCD -/

private lemma glexLT_fin_two {a b : Fin 2 → ℕ}
    (h : a 0 + a 1 < b 0 + b 1 ∨ (a 0 + a 1 = b 0 + b 1 ∧ a 0 < b 0)) :
    glexLT a b := by
  rcases h with hsum | ⟨hsum, h0⟩
  · left; simpa [Fin.sum_univ_two] using hsum
  · right
    refine ⟨by simpa [Fin.sum_univ_two] using hsum, 0, fun j hj ↦ ?_, h0⟩
    exact absurd hj (Fin.not_lt_zero j)

private lemma not_glexLE_of_glexLT {t : ℕ} {a b : Fin t → ℕ} (h : glexLT a b) :
    ¬ glexLE b a := by
  rw [← glexLT_iff] at h
  rw [← glexLE_iff]
  exact not_le_of_gt h

private lemma glexLT_fin_two_false {K : Type*} [Field K] [IsAlgClosed K]
    {F : Fin 3 → K[X]} {a b : Fin 2 → ℕ}
    (hmax : ∀ γ : Fin 2 → ℕ, subresultant F γ ≠ 0 → glexLE γ (icdeg F))
    (h : icdeg F = a) (hb : subresultant F b ≠ 0)
    (hlt : a 0 + a 1 < b 0 + b 1 ∨ (a 0 + a 1 = b 0 + b 1 ∧ a 0 < b 0)) : False :=
  not_glexLE_of_glexLT (glexLT_fin_two hlt) (h ▸ hmax b hb)

/-- Explicit 6-branch nested-`if` parametric GCD formula for a triple $F = (F_0, F_1, F_2)$ with
$F_0 \ne 0$ and $\deg F_0 = 2$ over an algebraically closed field $K$. -/
theorem example_parametric_gcd_deg_two {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (F : Fin 3 → K[X]) (hF₀ : F 0 ≠ 0) (hd₀ : (F 0).natDegree = 2) :
    polyTupleGcd F =
      if subresultant F ![2, 0] ≠ 0 then
        subresultantPoly F ![2, 0] / Polynomial.C (subresultant F ![2, 0])
      else if subresultant F ![1, 1] ≠ 0 then
        subresultantPoly F ![1, 1] / Polynomial.C (subresultant F ![1, 1])
      else if subresultant F ![0, 2] ≠ 0 then
        subresultantPoly F ![0, 2] / Polynomial.C (subresultant F ![0, 2])
      else if subresultant F ![1, 0] ≠ 0 then
        subresultantPoly F ![1, 0] / Polynomial.C (subresultant F ![1, 0])
      else if subresultant F ![0, 1] ≠ 0 then
        subresultantPoly F ![0, 1] / Polynomial.C (subresultant F ![0, 1])
      else
        subresultantPoly F ![0, 0] / Polynomial.C (subresultant F ![0, 0]) := by
  have ha := lem_part_a F hF₀
  have hsum : (icdeg F) 0 + (icdeg F) 1 ≤ 2 := by
    have h := sum_icdeg_le F hF₀
    rw [Fin.sum_univ_two, hd₀] at h
    exact h
  have hic_eq : icdeg F = ![(icdeg F) 0, (icdeg F) 1] := by
    ext i; fin_cases i <;> rfl
  have hmax : ∀ γ : Fin 2 → ℕ, subresultant F γ ≠ 0 → glexLE γ (icdeg F) := by
    intro γ hγ
    by_contra hnot
    rw [← glexLE_iff, not_le, glexLT_iff] at hnot
    apply hγ
    rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def,
      lem_part_b F hF₀ γ hnot, Polynomial.coeff_zero]
  have hcases :
      icdeg F = ![2, 0] ∨ icdeg F = ![1, 1] ∨ icdeg F = ![0, 2] ∨
        icdeg F = ![1, 0] ∨ icdeg F = ![0, 1] ∨ icdeg F = ![0, 0] := by
    have h01 : (icdeg F) 0 ≤ 2 ∧ (icdeg F) 1 ≤ 2 := by omega
    rcases Nat.le_iff_lt_or_eq.mp h01.1 with h0 | h0
    · rcases Nat.le_iff_lt_or_eq.mp h01.2 with h1 | h1
      · interval_cases h0v : (icdeg F) 0 <;> interval_cases h1v : (icdeg F) 1 <;>
          simp_all
      · have h0v : (icdeg F) 0 = 0 := by omega
        right; right; left
        rw [hic_eq, h0v, h1]
    · have h1v : (icdeg F) 1 = 0 := by omega
      left
      rw [hic_eq, h0, h1v]
  split_ifs with h20 h11 h02 h10 h01
  · have heq : icdeg F = ![2, 0] := by
      rcases hcases with h | h | h | h | h | h
      · exact h
      · exfalso; exact glexLT_fin_two_false hmax h h20 (Or.inr ⟨by decide, by decide⟩)
      · exfalso; exact glexLT_fin_two_false hmax h h20 (Or.inr ⟨by decide, by decide⟩)
      · exfalso; exact glexLT_fin_two_false hmax h h20 (Or.inl (by decide))
      · exfalso; exact glexLT_fin_two_false hmax h h20 (Or.inl (by decide))
      · exfalso; exact glexLT_fin_two_false hmax h h20 (Or.inl (by decide))
    rw [ha.2, heq]
  · have heq : icdeg F = ![1, 1] := by
      rcases hcases with h | h | h | h | h | h
      · exact absurd (h ▸ ha.1) h20
      · exact h
      · exfalso; exact glexLT_fin_two_false hmax h h11 (Or.inr ⟨by decide, by decide⟩)
      · exfalso; exact glexLT_fin_two_false hmax h h11 (Or.inl (by decide))
      · exfalso; exact glexLT_fin_two_false hmax h h11 (Or.inl (by decide))
      · exfalso; exact glexLT_fin_two_false hmax h h11 (Or.inl (by decide))
    rw [ha.2, heq]
  · have heq : icdeg F = ![0, 2] := by
      rcases hcases with h | h | h | h | h | h
      · exact absurd (h ▸ ha.1) h20
      · exact absurd (h ▸ ha.1) h11
      · exact h
      · exfalso; exact glexLT_fin_two_false hmax h h02 (Or.inl (by decide))
      · exfalso; exact glexLT_fin_two_false hmax h h02 (Or.inl (by decide))
      · exfalso; exact glexLT_fin_two_false hmax h h02 (Or.inl (by decide))
    rw [ha.2, heq]
  · have heq : icdeg F = ![1, 0] := by
      rcases hcases with h | h | h | h | h | h
      · exact absurd (h ▸ ha.1) h20
      · exact absurd (h ▸ ha.1) h11
      · exact absurd (h ▸ ha.1) h02
      · exact h
      · exfalso; exact glexLT_fin_two_false hmax h h10 (Or.inr ⟨by decide, by decide⟩)
      · exfalso; exact glexLT_fin_two_false hmax h h10 (Or.inl (by decide))
    rw [ha.2, heq]
  · have heq : icdeg F = ![0, 1] := by
      rcases hcases with h | h | h | h | h | h
      · exact absurd (h ▸ ha.1) h20
      · exact absurd (h ▸ ha.1) h11
      · exact absurd (h ▸ ha.1) h02
      · exact absurd (h ▸ ha.1) h10
      · exact h
      · exfalso; exact glexLT_fin_two_false hmax h h01 (Or.inl (by decide))
    rw [ha.2, heq]
  · have heq : icdeg F = ![0, 0] := by
      rcases hcases with h | h | h | h | h | h
      · exact absurd (h ▸ ha.1) h20
      · exact absurd (h ▸ ha.1) h11
      · exact absurd (h ▸ ha.1) h02
      · exact absurd (h ▸ ha.1) h10
      · exact absurd (h ▸ ha.1) h01
      · exact h
    rw [ha.2, heq]

/-- Joint non-vacuity witness for `thm_gcd` and `example_parametric_gcd_deg_two` over
`AlgebraicClosure ℚ` on polynomials with nontrivial greatest common divisor `X - 1`. -/
theorem nonvacuity_thm_gcd_algebraicClosure_rat :
    let K := AlgebraicClosure ℚ
    let F : Fin 3 → K[X] :=
      ![(Polynomial.X - 1) * (Polynomial.X - 2),
        (Polynomial.X - 1) * (Polynomial.X - 3),
        Polynomial.X - 1]
    ∃ hF₀ : F 0 ≠ 0,
      (F 0).natDegree = 2 ∧
      icdeg F = ![1, 0] ∧
      maxSubresTuple F hF₀ = ![1, 0] ∧
      polyTupleGcd F = Polynomial.X - 1 ∧
      polyTupleGcd F =
        subresultantPoly F (maxSubresTuple F hF₀) /
          Polynomial.C (subresultant F (maxSubresTuple F hF₀)) := by
  intro K F
  have hX1 : (Polynomial.X - 1 : K[X]) = Polynomial.X - Polynomial.C 1 := by simp
  have hX2 : (Polynomial.X - 2 : K[X]) = Polynomial.X - Polynomial.C 2 := by rw [Polynomial.C_ofNat]
  have hm1 : (Polynomial.X - 1 : K[X]).Monic := hX1 ▸ Polynomial.monic_X_sub_C 1
  have hm2 : (Polynomial.X - 2 : K[X]).Monic := hX2 ▸ Polynomial.monic_X_sub_C 2
  have hF0 : F 0 = (Polynomial.X - 1) * (Polynomial.X - 2) := rfl
  have hF1 : F 1 = (Polynomial.X - 1) * (Polynomial.X - 3) := rfl
  have hF₀_ne : F 0 ≠ 0 := by rw [hF0]; exact (hm1.mul hm2).ne_zero
  have hd₀ : (F 0).natDegree = 2 := by
    rw [hF0, hm1.natDegree_mul hm2, hX1, hX2, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  have hG0 : incrementalGcd F 0 = F 0 := by
    rw [incrementalGcd_zero_eq, hF0, (hm1.mul hm2).leadingCoeff, inv_one, Polynomial.C_1, mul_one]
  have hG1 : incrementalGcd F 1 = Polynomial.X - 1 := by
    refine incrementalGcd_eq_of_monic F hF₀_ne hm1 ?_ ?_
    · intro j hj
      fin_cases j
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
      · exact absurd hj (by decide)
    · intro D hD
      have h0 := hD 0 (by decide)
      have h1 := hD 1 (by decide)
      have hdiff : F 0 - F 1 = Polynomial.X - 1 := by
        rw [hF0, hF1]
        ring
      rw [← hdiff]
      exact dvd_sub h0 h1
  have hG2 : polyTupleGcd F = Polynomial.X - 1 := by
    rw [polyTupleGcd_def]
    refine incrementalGcd_eq_of_monic F hF₀_ne hm1 ?_ ?_
    · intro j hj
      fin_cases j
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
      · exact dvd_rfl
    · intro D hD
      exact hD 2 le_rfl
  have hC0 : incrementalCofactor F 0 = Polynomial.X - 2 := by
    rw [incrementalCofactor_def]
    change incrementalGcd F 0 / incrementalGcd F 1 = Polynomial.X - 2
    rw [hG0, hG1, hF0, mul_div_cancel_left₀ _ hm1.ne_zero]
  have hC1 : incrementalCofactor F 1 = 1 := by
    rw [incrementalCofactor_def]
    change incrementalGcd F 1 / incrementalGcd F (Fin.last 2) = 1
    rw [hG1, ← polyTupleGcd_def, hG2]
    simpa only [mul_one] using mul_div_cancel_left₀ (1 : K[X]) hm1.ne_zero
  have hic : icdeg F = ![1, 0] := by
    ext i; fin_cases i
    · simp [icdeg_apply, hC0, hX2]
    · simp [icdeg_apply, hC1]
  have hthm := thm_gcd F hF₀_ne
  refine ⟨hF₀_ne, hd₀, hic, ?_, hG2, hthm.2⟩
  rw [← hthm.1, hic]

end Papers.arxiv_2112_15370

end
