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

public import Papers.arxiv_2112_15370.DerivMultiplicity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Parametric Multiplicity via Multi-Polynomial Subresultants

This module completes the formalization of the parametric multiplicity theorem and degree-5
worked formula from Hoon Hong and Jing Yang, *Subresultant of several univariate polynomials*
(`arXiv:2112.15370v4`), under standard Lean axioms:

- **Admissible multiplicity partitions and lexicographic maximum**: `validMultPartitions`,
  `mem_validMultPartitions`, `validMultPartitions_nonempty`, `maxMultPartition`, and its
  sum, antitonicity, nonvanishing, and maximality properties.
- **Parametric multiplicity theorem**: `thm_multiplicity_of_isMax`, `thm_multiplicity`, and
  `multPartition_eq_conjugate`, proving $\mathrm{icdeg}(F) = \delta$ and
  $\mathrm{mult}(H) = \bar{\delta}$ where $\delta$ is the $\succ_{\mathrm{lex}}$-maximum
  nonincreasing partition of $\deg H$ with $s_\delta(F) \ne 0$.
- **Worked degree-5 example**: `example_parametric_multiplicity_deg_five`, deriving the explicit
  7-branch nested-`if` parametric multiplicity formula for $\deg H = 5$.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
-  and :
  `validMultPartitions`, `maxMultPartition`, `thm_multiplicity_of_isMax`, `thm_multiplicity`,
  `multPartition_eq_conjugate`, and `example_parametric_multiplicity_deg_five`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Admissible multiplicity partitions and lexicographic maximum -/

/-- The finite set of nonincreasing $t$-tuples $\lambda \in \mathbb{N}^t$ ($t = \deg H$)
summing to $\deg H$ whose principal subresultant $s_\lambda(H^{(0)}, \dots, H^{(t)})$ is
nonzero, ordered lexicographically. -/
noncomputable def validMultPartitions {K : Type*} [Field K] [IsAlgClosed K]
    (H : K[X]) : Finset (Lex (Fin H.natDegree → ℕ)) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin H.natDegree ↦ Finset.range (H.natDegree + 1)).image
    toLex).filter fun lam ↦
      (∑ i : Fin H.natDegree, ofLex lam i = H.natDegree) ∧
        Antitone (ofLex lam) ∧
          subresultant (derivTuple H) (ofLex lam) ≠ 0

/-- Membership characterization for `validMultPartitions`. -/
theorem mem_validMultPartitions {K : Type*} [Field K] [IsAlgClosed K]
    (H : K[X]) (lam : Lex (Fin H.natDegree → ℕ)) :
    lam ∈ validMultPartitions H ↔
      (∑ i : Fin H.natDegree, ofLex lam i = H.natDegree) ∧
        Antitone (ofLex lam) ∧
          subresultant (derivTuple H) (ofLex lam) ≠ 0 := by
  classical
  rw [validMultPartitions, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ofLex lam, ?_, toLex_ofLex lam⟩, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hi : ofLex lam i ≤ ∑ j : Fin H.natDegree, ofLex lam j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The set `validMultPartitions H` is nonempty whenever $H \ne 0$ in characteristic zero,
since it contains `(1, ..., 1)`. -/
theorem validMultPartitions_nonempty {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    (validMultPartitions H).Nonempty := by
  refine ⟨toLex (fun _ : Fin H.natDegree ↦ 1), (mem_validMultPartitions H _).mpr ?_⟩
  refine ⟨?_, fun _ _ _ ↦ le_rfl, ?_⟩
  · simp
  · exact subresultant_ones_derivTuple_ne_zero H hH

/-- The $\succ_{\mathrm{lex}}$-maximum nonincreasing partition $\delta$ of $\deg H$ satisfying
$s_\delta(H^{(0)}, \dots, H^{(\deg H)}) \ne 0$. -/
noncomputable def maxMultPartition {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) : Fin H.natDegree → ℕ :=
  ofLex ((validMultPartitions H).max' (validMultPartitions_nonempty H hH))

/-- Definitional unfolding of `maxMultPartition`. -/
theorem maxMultPartition_def {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    maxMultPartition H hH =
      ofLex ((validMultPartitions H).max' (validMultPartitions_nonempty H hH)) := by
  rfl

/-- The entries of `maxMultPartition H hH` sum to $\deg H$. -/
theorem sum_maxMultPartition {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    ∑ i : Fin H.natDegree, maxMultPartition H hH i = H.natDegree :=
  ((mem_validMultPartitions H _).mp (Finset.max'_mem _ _)).1

/-- The tuple `maxMultPartition H hH` is antitone. -/
theorem antitone_maxMultPartition {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    Antitone (maxMultPartition H hH) :=
  ((mem_validMultPartitions H _).mp (Finset.max'_mem _ _)).2.1

/-- The principal subresultant at `maxMultPartition H hH` is nonzero. -/
theorem subresultant_maxMultPartition_ne_zero {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    subresultant (derivTuple H) (maxMultPartition H hH) ≠ 0 :=
  ((mem_validMultPartitions H _).mp (Finset.max'_mem _ _)).2.2

/-- Every nonincreasing partition $\gamma$ of $\deg H$ with $s_\gamma(F) \ne 0$ satisfies
$\gamma \preceq_{\mathrm{lex}} \mathrm{maxMultPartition}(H)$. -/
theorem lexLE_maxMultPartition {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) (γ : Fin H.natDegree → ℕ)
    (hsum : ∑ i : Fin H.natDegree, γ i = H.natDegree) (hanti : Antitone γ)
    (hne : subresultant (derivTuple H) γ ≠ 0) :
    lexLE γ (maxMultPartition H hH) := by
  rw [lexLE_def, maxMultPartition_def, toLex_ofLex]
  exact Finset.le_max' (validMultPartitions H) (toLex γ)
    ((mem_validMultPartitions H (toLex γ)).mpr ⟨hsum, hanti, hne⟩)

/-! ### Parametric multiplicity theorem -/

/-- Characterization of $\mathrm{icdeg}(F)$ and $\mathrm{mult}(H)$ for any
$\succ_{\mathrm{lex}}$-maximal nonincreasing partition $\delta$ of $\deg H$ satisfying
$s_\delta(F) \ne 0$. -/
theorem thm_multiplicity_of_isMax {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) (δ : Fin H.natDegree → ℕ)
    (hsum : ∑ i : Fin H.natDegree, δ i = H.natDegree)
    (hne : subresultant (derivTuple H) δ ≠ 0)
    (hmax : ∀ γ : Fin H.natDegree → ℕ,
      (∑ i : Fin H.natDegree, γ i = H.natDegree) → Antitone γ →
        subresultant (derivTuple H) γ ≠ 0 → lexLE γ δ) :
    icdeg (derivTuple H) = δ ∧ multList H = conjugateList δ := by
  have hF₀ : derivTuple H 0 ≠ 0 := by simpa [derivTuple_zero] using hH
  have ha := lem_part_a (derivTuple H) hF₀
  have hanti' : Antitone (icdeg (derivTuple H)) := icdeg_derivTuple_antitone H hH
  have hsum' : ∑ i : Fin H.natDegree, icdeg (derivTuple H) i = H.natDegree :=
    sum_icdeg_derivTuple H hH
  have hle1 : toLex (icdeg (derivTuple H)) ≤ toLex δ :=
    (lexLE_def _ _).mp (hmax (icdeg (derivTuple H)) hsum' hanti' ha.1)
  have hle2 : toLex δ ≤ toLex (icdeg (derivTuple H)) := by
    by_contra hlt
    have hgt_lex : lexLT (icdeg (derivTuple H)) δ := (lexLT_def _ _).mpr (lt_of_not_ge hlt)
    have hgt_glex : glexLT (icdeg (derivTuple H)) δ :=
      (glexLT_iff_lexLT_of_sum_eq (hsum'.trans hsum.symm)).mpr hgt_lex
    have hpoly0 := lem_part_b (derivTuple H) hF₀ δ hgt_glex
    apply hne
    rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def, hpoly0,
      Polynomial.coeff_zero]
  have heq : icdeg (derivTuple H) = δ := toLex.injective (le_antisymm hle1 hle2)
  refine ⟨heq, ?_⟩
  rw [lem_icdeg H hH, heq]

/-- **Parametric multiplicity in terms of subresultants**: for $H \ne 0$ over an algebraically
closed field of characteristic zero, if $\delta = \max_{\succ_{\mathrm{lex}}} \{\lambda :
|\lambda| = \deg H,\ \lambda_1 \ge \dots \ge \lambda_t \ge 0,\ s_\lambda(F) \ne 0\}$, then
$\mathrm{icdeg}(F) = \delta$ and $\mathrm{mult}(H) = \bar{\delta}$. -/
theorem thm_multiplicity {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    icdeg (derivTuple H) = maxMultPartition H hH ∧
      multList H = conjugateList (maxMultPartition H hH) :=
  thm_multiplicity_of_isMax H hH (maxMultPartition H hH) (sum_maxMultPartition H hH)
    (subresultant_maxMultPartition_ne_zero H hH) (lexLE_maxMultPartition H hH)

/-- Identification of the partition `multPartition H hH` with the conjugate of
`partitionOfTuple (maxMultPartition H hH) (sum_maxMultPartition H hH)`. -/
theorem multPartition_eq_conjugate {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    multPartition H hH =
      (partitionOfTuple (maxMultPartition H hH) (sum_maxMultPartition H hH)).conjugate :=
  (partitionOfTuple_conjugate_eq_multPartition H hH (maxMultPartition H hH)
    (sum_maxMultPartition H hH) (thm_multiplicity H hH).2.symm).symm

/-! ### Worked example: degree-5 parametric multiplicity -/

private lemma subresultant_cast_deg {K : Type*} [Field K] [IsAlgClosed K] {t₁ t₂ : ℕ}
    (ht : t₁ = t₂) (F : Fin (t₁ + 1) → K[X]) (γ : Fin t₂ → ℕ) :
    subresultant (F ∘ Fin.cast (congrArg (· + 1) ht.symm)) γ =
      subresultant F (γ ∘ Fin.cast ht) := by
  subst ht
  rfl

private lemma conjugateList_fin5_eval (δ : Fin 5 → ℕ) (m : ℕ) (hm : tupleMax δ = m) :
    conjugateList δ =
      List.ofFn fun i : Fin m ↦
        (Finset.univ.filter fun j : Fin 5 ↦ i.1 + 1 ≤ δ j).card := by
  rw [conjugateList_def, hm]

private lemma conjugateList_50000 :
    conjugateList (![5, 0, 0, 0, 0] : Fin 5 → ℕ) = [1, 1, 1, 1, 1] := by
  have hmax : tupleMax (![5, 0, 0, 0, 0] : Fin 5 → ℕ) = 5 := by
    refine le_antisymm ?_ (by simpa using le_tupleMax (![5, 0, 0, 0, 0] : Fin 5 → ℕ) 0)
    rw [tupleMax_le_iff]; intro j; fin_cases j <;> decide
  rw [conjugateList_fin5_eval _ _ hmax]; decide

private lemma conjugateList_41000 :
    conjugateList (![4, 1, 0, 0, 0] : Fin 5 → ℕ) = [2, 1, 1, 1] := by
  have hmax : tupleMax (![4, 1, 0, 0, 0] : Fin 5 → ℕ) = 4 := by
    refine le_antisymm ?_ (by simpa using le_tupleMax (![4, 1, 0, 0, 0] : Fin 5 → ℕ) 0)
    rw [tupleMax_le_iff]; intro j; fin_cases j <;> decide
  rw [conjugateList_fin5_eval _ _ hmax]; decide

private lemma conjugateList_31100 :
    conjugateList (![3, 1, 1, 0, 0] : Fin 5 → ℕ) = [3, 1, 1] := by
  have hmax : tupleMax (![3, 1, 1, 0, 0] : Fin 5 → ℕ) = 3 := by
    refine le_antisymm ?_ (by simpa using le_tupleMax (![3, 1, 1, 0, 0] : Fin 5 → ℕ) 0)
    rw [tupleMax_le_iff]; intro j; fin_cases j <;> decide
  rw [conjugateList_fin5_eval _ _ hmax]; decide

private lemma conjugateList_22100 : conjugateList (![2, 2, 1, 0, 0] : Fin 5 → ℕ) = [3, 2] := by
  have hmax : tupleMax (![2, 2, 1, 0, 0] : Fin 5 → ℕ) = 2 := by
    refine le_antisymm ?_ (by simpa using le_tupleMax (![2, 2, 1, 0, 0] : Fin 5 → ℕ) 0)
    rw [tupleMax_le_iff]; intro j; fin_cases j <;> decide
  rw [conjugateList_fin5_eval _ _ hmax]; decide

private lemma conjugateList_21110 : conjugateList (![2, 1, 1, 1, 0] : Fin 5 → ℕ) = [4, 1] := by
  have hmax : tupleMax (![2, 1, 1, 1, 0] : Fin 5 → ℕ) = 2 := by
    refine le_antisymm ?_ (by simpa using le_tupleMax (![2, 1, 1, 1, 0] : Fin 5 → ℕ) 0)
    rw [tupleMax_le_iff]; intro j; fin_cases j <;> decide
  rw [conjugateList_fin5_eval _ _ hmax]; decide

private lemma conjugateList_11111 : conjugateList (![1, 1, 1, 1, 1] : Fin 5 → ℕ) = [5] := by
  have hmax : tupleMax (![1, 1, 1, 1, 1] : Fin 5 → ℕ) = 1 := by
    refine le_antisymm ?_ (by simpa using le_tupleMax (![1, 1, 1, 1, 1] : Fin 5 → ℕ) 0)
    rw [tupleMax_le_iff]; intro j; fin_cases j <;> decide
  rw [conjugateList_fin5_eval _ _ hmax]; decide

private lemma antitone_sum_five_cases (δ : Fin 5 → ℕ)
    (hanti : Antitone δ) (hsum : ∑ i : Fin 5, δ i = 5) :
    δ = ![5, 0, 0, 0, 0] ∨ δ = ![4, 1, 0, 0, 0] ∨ δ = ![3, 2, 0, 0, 0] ∨
      δ = ![3, 1, 1, 0, 0] ∨ δ = ![2, 2, 1, 0, 0] ∨ δ = ![2, 1, 1, 1, 0] ∨
        δ = ![1, 1, 1, 1, 1] := by
  have h01 : δ 1 ≤ δ 0 := hanti (by decide : (0 : Fin 5) ≤ 1)
  have h12 : δ 2 ≤ δ 1 := hanti (by decide : (1 : Fin 5) ≤ 2)
  have h23 : δ 3 ≤ δ 2 := hanti (by decide : (2 : Fin 5) ≤ 3)
  have h34 : δ 4 ≤ δ 3 := hanti (by decide : (3 : Fin 5) ≤ 4)
  have hsum' : δ 0 + δ 1 + δ 2 + δ 3 + δ 4 = 5 := by
    simpa [Fin.sum_univ_five, add_assoc] using hsum
  have hδ_eq : δ = ![δ 0, δ 1, δ 2, δ 3, δ 4] := by
    ext i; fin_cases i <;> rfl
  have hb0 : δ 0 ≤ 5 := by omega
  have hb1 : δ 1 ≤ 2 := by omega
  have hb2 : δ 2 ≤ 1 := by omega
  have hb3 : δ 3 ≤ 1 := by omega
  have hb4 : δ 4 ≤ 1 := by omega
  interval_cases h0 : δ 0 <;> interval_cases h1 : δ 1 <;>
    interval_cases h2 : δ 2 <;> interval_cases h3 : δ 3 <;>
    interval_cases h4 : δ 4 <;>
    try omega
  all_goals
    rw [hδ_eq]
    decide

private lemma not_subresultant_of_lexLT_deg_five {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (H : K[X]) (hH : H ≠ 0) (ht : H.natDegree = 5)
    {a b : Fin 5 → ℕ}
    (ha : icdeg (derivTuple H) ∘ Fin.cast ht.symm = a)
    (hsum_b : ∑ i : Fin 5, b i = 5)
    (hlt : lexLT a b)
    (hb : subresultant (derivTuple H ∘ Fin.cast (by rw [ht])) b ≠ 0) :
    False := by
  apply hb
  rw [subresultant_cast_deg ht (derivTuple H) b]
  have hF₀ : derivTuple H 0 ≠ 0 := by simpa [derivTuple_zero] using hH
  have hsum_eq :
      ∑ i : Fin H.natDegree, icdeg (derivTuple H) i =
        ∑ i : Fin H.natDegree, (b ∘ Fin.cast ht) i := by
    calc
      ∑ i : Fin H.natDegree, icdeg (derivTuple H) i = H.natDegree :=
        sum_icdeg_derivTuple H hH
      _ = 5 := ht
      _ = ∑ i : Fin 5, b i := hsum_b.symm
      _ = ∑ i : Fin H.natDegree, (b ∘ Fin.cast ht) i :=
        (Fintype.sum_equiv (finCongr ht) (b ∘ Fin.cast ht) b (fun _ ↦ rfl)).symm
  have hglex : glexLT (icdeg (derivTuple H)) (b ∘ Fin.cast ht) := by
    rw [glexLT_iff_lexLT_of_sum_eq hsum_eq]
    have ha' : icdeg (derivTuple H) = a ∘ Fin.cast ht := by
      ext j
      have := congrFun ha (Fin.cast ht j)
      simpa using this
    rw [ha']
    obtain ⟨i, hprev, hi⟩ := (lexLT_iff a b).mp hlt
    refine (lexLT_iff (a ∘ Fin.cast ht) (b ∘ Fin.cast ht)).mpr ⟨Fin.cast ht.symm i, ?_, ?_⟩
    · intro j hj
      exact hprev (Fin.cast ht j) (by simpa [Fin.lt_def] using hj)
    · simpa using hi
  have hpoly := lem_part_b (derivTuple H) hF₀ (b ∘ Fin.cast ht) hglex
  rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def, hpoly,
    Polynomial.coeff_zero]

/-- Explicit 7-branch nested-`if` parametric multiplicity formula for a nonzero polynomial $H$
of degree $5$ over an algebraically closed field of characteristic zero. -/
theorem example_parametric_multiplicity_deg_five {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [DecidableEq K] (H : K[X]) (hH : H ≠ 0) (ht : H.natDegree = 5) :
    let F : Fin 6 → K[X] := derivTuple H ∘ Fin.cast (by rw [ht])
    multList H =
      if subresultant F ![5, 0, 0, 0, 0] ≠ 0 then [1, 1, 1, 1, 1]
      else if subresultant F ![4, 1, 0, 0, 0] ≠ 0 then [2, 1, 1, 1]
      else if subresultant F ![3, 2, 0, 0, 0] ≠ 0 then [2, 2, 1]
      else if subresultant F ![3, 1, 1, 0, 0] ≠ 0 then [3, 1, 1]
      else if subresultant F ![2, 2, 1, 0, 0] ≠ 0 then [3, 2]
      else if subresultant F ![2, 1, 1, 1, 0] ≠ 0 then [4, 1]
      else [5] := by
  intro F
  have hF₀ : derivTuple H 0 ≠ 0 := by simpa [derivTuple_zero] using hH
  have ha_ne : subresultant F (icdeg (derivTuple H) ∘ Fin.cast ht.symm) ≠ 0 := by
    dsimp only [F]
    rw [subresultant_cast_deg ht (derivTuple H)]
    have hcomp :
        (icdeg (derivTuple H) ∘ Fin.cast ht.symm) ∘ Fin.cast ht = icdeg (derivTuple H) := by
      ext j; simp
    rw [hcomp]
    exact (lem_part_a (derivTuple H) hF₀).1
  let δ : Fin 5 → ℕ := icdeg (derivTuple H) ∘ Fin.cast ht.symm
  have hδ_anti : Antitone δ := fun _ _ hij ↦
    icdeg_derivTuple_antitone H hH hij
  have hδ_sum : ∑ i : Fin 5, δ i = 5 := by
    calc
      ∑ i : Fin 5, δ i = ∑ j : Fin H.natDegree, icdeg (derivTuple H) j :=
        Fintype.sum_equiv (finCongr ht.symm) _ (icdeg (derivTuple H)) (fun _ ↦ rfl)
      _ = 5 := (sum_icdeg_derivTuple H hH).trans ht
  have hmult : multList H = conjugateList δ := by
    rw [lem_icdeg H hH]
    have hmax : tupleMax (icdeg (derivTuple H)) = tupleMax δ := by
      refine le_antisymm ?_ ?_
      · rw [tupleMax_le_iff]; intro j
        simpa [δ] using le_tupleMax δ (Fin.cast ht j)
      · rw [tupleMax_le_iff]; intro i; exact le_tupleMax _ (Fin.cast ht.symm i)
    apply List.ext_getElem
    · simp [conjugateList_length, hmax]
    · intro k hk₁ hk₂
      rw [conjugateList_length] at hk₁ hk₂
      rw [conjugateList_getElem _ hk₁, conjugateList_getElem _ hk₂]
      exact Finset.card_bij (fun j _ ↦ Fin.cast ht j)
        (fun j hj ↦ by simpa [δ] using hj)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi ↦ ⟨Fin.cast ht.symm i, by simpa [δ] using hi, by simp⟩)
  have hcases := antitone_sum_five_cases δ hδ_anti hδ_sum
  have hfalse : ∀ {a b : Fin 5 → ℕ}, δ = a →
      (∑ i : Fin 5, b i = 5) → lexLT a b → subresultant F b ≠ 0 → False :=
    fun ha hsb hlt hb ↦ not_subresultant_of_lexLT_deg_five H hH ht ha hsb hlt hb
  split_ifs with h5 h41 h32 h311 h221 h2111
  · have hδ : δ = ![5, 0, 0, 0, 0] := by
      rcases hcases with h | h | h | h | h | h | h
      · exact h
      all_goals
        exact False.elim (hfalse h (by decide) (by rw [lexLT_iff]; decide) h5)
    rw [hmult, hδ, conjugateList_50000]
  · have hδ : δ = ![4, 1, 0, 0, 0] := by
      rcases hcases with h | h | h | h | h | h | h
      · exact absurd (h ▸ ha_ne) h5
      · exact h
      all_goals
        exact False.elim (hfalse h (by decide) (by rw [lexLT_iff]; decide) h41)
    rw [hmult, hδ, conjugateList_41000]
  · have hδ : δ = ![3, 2, 0, 0, 0] := by
      rcases hcases with h | h | h | h | h | h | h
      · exact absurd (h ▸ ha_ne) h5
      · exact absurd (h ▸ ha_ne) h41
      · exact h
      all_goals
        exact False.elim (hfalse h (by decide) (by rw [lexLT_iff]; decide) h32)
    rw [hmult, hδ, example_conjugateTuple]
  · have hδ : δ = ![3, 1, 1, 0, 0] := by
      rcases hcases with h | h | h | h | h | h | h
      · exact absurd (h ▸ ha_ne) h5
      · exact absurd (h ▸ ha_ne) h41
      · exact absurd (h ▸ ha_ne) h32
      · exact h
      all_goals
        exact False.elim (hfalse h (by decide) (by rw [lexLT_iff]; decide) h311)
    rw [hmult, hδ, conjugateList_31100]
  · have hδ : δ = ![2, 2, 1, 0, 0] := by
      rcases hcases with h | h | h | h | h | h | h
      · exact absurd (h ▸ ha_ne) h5
      · exact absurd (h ▸ ha_ne) h41
      · exact absurd (h ▸ ha_ne) h32
      · exact absurd (h ▸ ha_ne) h311
      · exact h
      all_goals
        exact False.elim (hfalse h (by decide) (by rw [lexLT_iff]; decide) h221)
    rw [hmult, hδ, conjugateList_22100]
  · have hδ : δ = ![2, 1, 1, 1, 0] := by
      rcases hcases with h | h | h | h | h | h | h
      · exact absurd (h ▸ ha_ne) h5
      · exact absurd (h ▸ ha_ne) h41
      · exact absurd (h ▸ ha_ne) h32
      · exact absurd (h ▸ ha_ne) h311
      · exact absurd (h ▸ ha_ne) h221
      · exact h
      · exact False.elim (hfalse h (by decide) (by rw [lexLT_iff]; decide) h2111)
    rw [hmult, hδ, conjugateList_21110]
  · have hδ : δ = ![1, 1, 1, 1, 1] := by
      rcases hcases with h | h | h | h | h | h | h
      · exact absurd (h ▸ ha_ne) h5
      · exact absurd (h ▸ ha_ne) h41
      · exact absurd (h ▸ ha_ne) h32
      · exact absurd (h ▸ ha_ne) h311
      · exact absurd (h ▸ ha_ne) h221
      · exact absurd (h ▸ ha_ne) h2111
      · exact h
    rw [hmult, hδ, conjugateList_11111]

/-- Joint non-vacuity witness for `thm_multiplicity`, `multPartition_eq_conjugate`, and
`example_parametric_multiplicity_deg_five` over `AlgebraicClosure ℚ`. -/
theorem nonvacuity_thm_multiplicity_algebraicClosure_rat :
    let K := AlgebraicClosure ℚ
    let H : K[X] :=
      (Polynomial.X - 1) ^ 2 * (Polynomial.X - 2) ^ 2 * (Polynomial.X - 3)
    ∃ hH : H ≠ 0,
      ∃ ht : H.natDegree = 5,
        multList H = [2, 2, 1] ∧
        icdeg (derivTuple H) = ![3, 2, 0, 0, 0] ∘ Fin.cast ht ∧
        maxMultPartition H hH = ![3, 2, 0, 0, 0] ∘ Fin.cast ht ∧
        multPartition H hH =
          (partitionOfTuple (maxMultPartition H hH) (sum_maxMultPartition H hH)).conjugate := by
  intro K H
  have hC :
      Polynomial.C (1 : K) * (Polynomial.X - Polynomial.C 1) ^ 2 *
          (Polynomial.X - Polynomial.C 2) ^ 2 * (Polynomial.X - Polynomial.C 3) =
        H := by
    dsimp [H]
    simp only [Polynomial.C_1, Polynomial.C_ofNat, one_mul]
  have hex := example_icdeg_particular_case (K := K) 1 1 2 3 one_ne_zero
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hex
  rw [hC] at hex
  rcases hex with ⟨hH, ht, hmult, hic⟩
  have hthm := thm_multiplicity H hH
  have hconj := multPartition_eq_conjugate H hH
  exact ⟨hH, ht, hmult, hic, hthm.1.symm.trans hic, hconj⟩

end Papers.arxiv_2112_15370

end
