module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Charles Johnson, "The
   Complexity of Checking Partial Total Positivity", arXiv:2103.08742 (v2),
   https://arxiv.org/abs/2103.08742. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CoNP
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Papers.arxiv_2103_08742.CoNPHardness
public import Papers.arxiv_2103_08742.Defs
public import Papers.arxiv_2103_08742.MinorVerifier
public import Papers.arxiv_2103_08742.PartialRatMatrix

/-!
# Co-NP-Completeness of Partial SSR, WSR, TP, and TN (Section 3)

Combines `MinorVerifier` ($\mathrm{coNP}$ membership) and `CoNPHardness` (polynomial-time many-one
reduction from **BALANCED BICLIQUE** and **3SAT**) to establish Theorem 1 and Corollary 1 in
Section 3 of Daniel Carter and Charles Johnson, *The Complexity of Checking Partial Total
Positivity* (`arXiv:2103.08742v2`), together with conditional intractability under `¬ PEqNP` and
explicit counterexample corollaries showing the necessity of signature computability, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `partialSSRLanguage_isCoNPComplete`, `partialWSRLanguage_isCoNPComplete`: unconditional
  $\mathrm{coNP}$-completeness of partial $(e_i)$-SSR and partial $(e_i)$-WSR for every
  polynomial-time computable sign signature `e`.
- `partialTPLanguage_isCoNPComplete`, `partialTNLanguage_isCoNPComplete`,
  `partialSSRLanguage_alternating_isCoNPComplete`,
  `partialWSRLanguage_alternating_isCoNPComplete`: unconditional $\mathrm{coNP}$-completeness for
  partial TP, partial TN, and the alternating signature $e_k = (-1)^k$.
- `partialSSRLanguage_not_inP_of_not_pEqNP`, `partialWSRLanguage_not_inP_of_not_pEqNP`,
  `partialTPLanguage_not_inP_of_not_pEqNP`, `partialTNLanguage_not_inP_of_not_pEqNP`,
  `partialSSRLanguage_alternating_not_inP_of_not_pEqNP`,
  `partialWSRLanguage_alternating_not_inP_of_not_pEqNP`: conditional non-membership in
  $\mathrm{P}$ under `¬ PEqNP`.
- `not_forall_isSignSignature_isCoNPComplete_partialSSR`,
  `not_forall_isSignSignature_isCoNPComplete_partialWSR`: explicit refutation of $\mathrm{coNP}$-
  completeness quantified uniformly over uncomputable sign signatures.
-/

public section

namespace Papers.arxiv_2103_08742

open Computability PaperLib.Computability.Complexity

/-- **Theorem 1**: `partialSSRLanguage e` is $\mathrm{coNP}$-complete for poly-time `e`. -/
theorem partialSSRLanguage_isCoNPComplete (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    IsCoNPComplete encodePartialRatMatrix (partialSSRLanguage e) :=
  IsCoNPComplete.of_compl_threeSAT_reducible (partialSSRLanguage_inCoNP e he he_poly)
    (polyTimeManyOneReducible_threeSAT_compl_partialSSRLanguage e he he_poly)

/-- **Theorem 1**: `partialWSRLanguage e` is $\mathrm{coNP}$-complete for poly-time `e`. -/
theorem partialWSRLanguage_isCoNPComplete (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1))) :
    IsCoNPComplete encodePartialRatMatrix (partialWSRLanguage e) :=
  IsCoNPComplete.of_compl_threeSAT_reducible (partialWSRLanguage_inCoNP e he he_poly)
    (polyTimeManyOneReducible_threeSAT_compl_partialWSRLanguage e he he_poly)

/-- **Corollary 1**: `partialTPLanguage` is unconditionally $\mathrm{coNP}$-complete. -/
theorem partialTPLanguage_isCoNPComplete :
    IsCoNPComplete encodePartialRatMatrix partialTPLanguage :=
  ⟨partialTPLanguage_inCoNP, partialTPLanguage_isCoNPHard⟩

/-- **Corollary 1**: `partialTNLanguage` is unconditionally $\mathrm{coNP}$-complete. -/
theorem partialTNLanguage_isCoNPComplete :
    IsCoNPComplete encodePartialRatMatrix partialTNLanguage :=
  ⟨partialTNLanguage_inCoNP, partialTNLanguage_isCoNPHard⟩

/-- Partial SSR with the alternating signature is unconditionally $\mathrm{coNP}$-complete. -/
theorem partialSSRLanguage_alternating_isCoNPComplete :
    IsCoNPComplete encodePartialRatMatrix (partialSSRLanguage alternatingSignature) :=
  partialSSRLanguage_isCoNPComplete alternatingSignature isSignSignature_alternatingSignature
    computableInPolyTime_alternatingSignature

/-- Partial WSR with the alternating signature is unconditionally $\mathrm{coNP}$-complete. -/
theorem partialWSRLanguage_alternating_isCoNPComplete :
    IsCoNPComplete encodePartialRatMatrix (partialWSRLanguage alternatingSignature) :=
  partialWSRLanguage_isCoNPComplete alternatingSignature isSignSignature_alternatingSignature
    computableInPolyTime_alternatingSignature

/-- Assuming `P ≠ NP`, `partialSSRLanguage e` does not belong to `InP`. -/
theorem partialSSRLanguage_not_inP_of_not_pEqNP (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1)))
    (h : ¬ PEqNP) : ¬ InP encodePartialRatMatrix (partialSSRLanguage e) :=
  not_inP_of_compl_threeSAT_reducible h
    (polyTimeManyOneReducible_threeSAT_compl_partialSSRLanguage e he he_poly)

/-- Assuming `P ≠ NP`, `partialWSRLanguage e` does not belong to `InP`. -/
theorem partialWSRLanguage_not_inP_of_not_pEqNP (e : ℕ → ℤ) (he : IsSignSignature e)
    (he_poly : ComputableInPolyTime unaryUnit encodeBool (fun k ↦ decide (e k = 1)))
    (h : ¬ PEqNP) : ¬ InP encodePartialRatMatrix (partialWSRLanguage e) :=
  not_inP_of_compl_threeSAT_reducible h
    (polyTimeManyOneReducible_threeSAT_compl_partialWSRLanguage e he he_poly)

/-- Assuming `P ≠ NP`, `partialTPLanguage` does not belong to `InP`. -/
theorem partialTPLanguage_not_inP_of_not_pEqNP (h : ¬ PEqNP) :
    ¬ InP encodePartialRatMatrix partialTPLanguage := by
  rw [← partialSSRLanguage_allOnes_eq]
  exact partialSSRLanguage_not_inP_of_not_pEqNP allOnesSignature isSignSignature_allOnesSignature
    computableInPolyTime_allOnes h

/-- Assuming `P ≠ NP`, `partialTNLanguage` does not belong to `InP`. -/
theorem partialTNLanguage_not_inP_of_not_pEqNP (h : ¬ PEqNP) :
    ¬ InP encodePartialRatMatrix partialTNLanguage := by
  rw [← partialWSRLanguage_allOnes_eq]
  exact partialWSRLanguage_not_inP_of_not_pEqNP allOnesSignature isSignSignature_allOnesSignature
    computableInPolyTime_allOnes h

/-- Assuming `P ≠ NP`, `partialSSRLanguage alternatingSignature` does not belong to `InP`. -/
theorem partialSSRLanguage_alternating_not_inP_of_not_pEqNP (h : ¬ PEqNP) :
    ¬ InP encodePartialRatMatrix (partialSSRLanguage alternatingSignature) :=
  partialSSRLanguage_not_inP_of_not_pEqNP alternatingSignature
    isSignSignature_alternatingSignature computableInPolyTime_alternatingSignature h

/-- Assuming `P ≠ NP`, `partialWSRLanguage alternatingSignature` does not belong to `InP`. -/
theorem partialWSRLanguage_alternating_not_inP_of_not_pEqNP (h : ¬ PEqNP) :
    ¬ InP encodePartialRatMatrix (partialWSRLanguage alternatingSignature) :=
  partialWSRLanguage_not_inP_of_not_pEqNP alternatingSignature
    isSignSignature_alternatingSignature computableInPolyTime_alternatingSignature h

/-- Partial $(e_i)$-SSR is not $\mathrm{coNP}$-complete uniformly over uncomputable signatures. -/
theorem not_forall_isSignSignature_isCoNPComplete_partialSSR :
    ¬ ∀ e : ℕ → ℤ, IsSignSignature e →
      IsCoNPComplete encodePartialRatMatrix (partialSSRLanguage e) :=
  fun h ↦ not_forall_isSignSignature_inCoNP_partialSSR fun e he ↦ (h e he).1

/-- Partial $(e_i)$-WSR is not $\mathrm{coNP}$-complete uniformly over uncomputable signatures. -/
theorem not_forall_isSignSignature_isCoNPComplete_partialWSR :
    ¬ ∀ e : ℕ → ℤ, IsSignSignature e →
      IsCoNPComplete encodePartialRatMatrix (partialWSRLanguage e) :=
  fun h ↦ not_forall_isSignSignature_inCoNP_partialWSR fun e he ↦ (h e he).1

end Papers.arxiv_2103_08742
