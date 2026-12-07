module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2106_11552.AutomataDefs
public import Papers.arxiv_2106_11552.AutomataTransferCerts
public import Papers.arxiv_2106_11552.CoreAndStallings
public import Papers.arxiv_2106_11552.CoreAutomata
public import Papers.arxiv_2106_11552.CoreNormal
public import Papers.arxiv_2106_11552.ErgodicAndEntropy
public import Papers.arxiv_2106_11552.ErgodicAutomata
public import Papers.arxiv_2106_11552.HatDAutomaton
public import Papers.arxiv_2106_11552.NielsenCogrowth
public import Papers.arxiv_2106_11552.TransferMatrix

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Section 7.1 Concrete Subgroup Examples via the Minimal Automaton $\mathcal{D}_H$

Complete formalization of Section 7.1 of Darbinyan, Grigorchuk, and Shaikh,
*Finitely generated subgroups of free groups as formal languages and their cogrowth*
(`arXiv:2106.11552v2`):

- **Example 1(a) (§7.1, L822–871)**:
  `ex1aSubgroup = ⟨a², b, c, aba⁻¹, aca⁻¹⟩ ≤ F₃` (index `2`, normal, `6`-regular core),
  minimal automaton bijection `CoreDState ex1aSubgroup ≃ Fin 13` with matrix `ex1aMatrix`,
  Formalization Note #7 disproof `erratum_ex1a_printed_matrix_not_isomorphic` showing
  `(ex1aPrintedMatrix ^ 2).trace = 24 ≠ 28` while `ex1aPrintedMatrix_same_cogrowthSeries`
  confirms the printed matrix yields the identical rational cogrowth series
  `(1 + z)(1 - 4z + 5z²) / ((1 - 5z)(1 - 2z + 5z²))`, and `growthRate ex1aSubgroup = 5`.
- **Example 1(b) (§7.1, L872–920)**:
  `ex1bSubgroup = ⟨a³, ab, ab⁻¹, a⁻¹ba⟩ ≤ F₂` (index `3`, non-normal, `4`-regular core),
  exact `13 × 13` matrix `ex1bMatrix`, rational cogrowth series, and `growthRate ex1bSubgroup = 3`.
- **Example 2(a) (§7.1, L924–963)**:
  `ex2aSubgroup = ⟨aba⁻¹, aca⁻¹⟩ ≤ F₃` (infinite index, base degree `1`), exact `7 × 7` matrix
  `ex2aMatrix`, rational cogrowth series `1 + 4z³ / (1 - 3z)`, closed-form counts `4 · 3^(n - 3)`,
  and `growthRate ex2aSubgroup = 3`.
- **Example 2(b) (§7.1, L964–1021)**:
  `ex2bSubgroup = ⟨b², bab⁻¹a⁻¹, a³⟩ ≤ F₂` (infinite index, base degree `4`), exact `15 × 15`
  matrix `ex2bMatrix`, degree-`9` rational cogrowth series, and Perron–Frobenius growth rate bounds
  `1.88233 < growthRate ex2bSubgroup < 1.88234`.

All results are proved under standard Lean axioms (`0` `native_decide`).
-/

public section

namespace Papers.arxiv_2106_11552

open Filter TauCeti
open scoped Matrix Topology

/-! ### 1. Example 1(a): $H = \langle a^2, b, c, aba^{-1}, aca^{-1}\rangle \le F_3$ (§7.1) -/

section Example1a

/-- Subgroup $H = \langle a^2, b, c, aba^{-1}, aca^{-1}\rangle \le F_3$ (§7.1, L822). -/
def ex1aSubgroup : Subgroup (FreeGroup (Fin 3)) :=
  let a := FreeGroup.of (0 : Fin 3)
  let b := FreeGroup.of (1 : Fin 3)
  let c := FreeGroup.of (2 : Fin 3)
  Subgroup.closure {a ^ 2, b, c, a * b * a⁻¹, a * c * a⁻¹}

/-- Definitional formula for `ex1aSubgroup`. -/
theorem ex1aSubgroup_def :
    ex1aSubgroup =
      let a := FreeGroup.of (0 : Fin 3)
      let b := FreeGroup.of (1 : Fin 3)
      let c := FreeGroup.of (2 : Fin 3)
      Subgroup.closure {a ^ 2, b, c, a * b * a⁻¹, a * c * a⁻¹} := by rfl

/-- `ex1aSubgroup` is finitely generated. -/
theorem ex1aSubgroup_fg : ex1aSubgroup.FG :=
  (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩

private def ex1aCore : PartialDFA (Fin 3 × Bool) (Fin 2) where
  start := 0
  accept := {0}
  step u x :=
    match x.1 with
    | 0 => some (if u = 0 then 1 else 0)
    | 1 => some u
    | 2 => some u

private lemma ex1aCore_rev :
    ∀ u v : Fin 2, ∀ x : Fin 3 × Bool,
      ex1aCore.step u x = some v ↔ ex1aCore.step v (x.1, !x.2) = some u := by decide

private def ex1aTree : Fin 2 → List (Fin 3 × Bool)
  | 0 => []
  | 1 => [(0, true)]

private lemma ex1aSubgroup_core_eq :
    ex1aSubgroup = reversibleCoreSubgroup ex1aCore ex1aCore_rev ∧
      ∀ w : List (Fin 3 × Bool),
        w ∈ subgroupLanguage ex1aSubgroup ↔
          FreeGroup.IsReduced w ∧ ex1aCore.evalFrom 0 w = some 0 := by
  refine reversibleCoreSubgroup_eq ex1aCore ex1aCore_rev ex1aTree rfl ?_ ?_
  · intro u v x h
    have hmem : ∃ g ∈ ([FreeGroup.of (0 : Fin 3) ^ 2, FreeGroup.of 1, FreeGroup.of 2,
          FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹,
          FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹, 1] : List (FreeGroup (Fin 3))),
        (FreeGroup.mk (ex1aTree u ++ [x] ++ FreeGroup.invRev (ex1aTree v)) == g) = true ∨
        (FreeGroup.mk (ex1aTree u ++ [x] ++ FreeGroup.invRev (ex1aTree v)) == g⁻¹) = true := by
      revert u v x h; decide
    obtain ⟨g, hg_list, hbeq⟩ := hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_list
    have hgH : g ∈ ex1aSubgroup := by
      rcases hg_list with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact ex1aSubgroup.one_mem
    rcases hbeq with he | he
    · exact (beq_iff_eq.mp he) ▸ hgH
    · exact (beq_iff_eq.mp he) ▸ ex1aSubgroup.inv_mem hgH
  · rw [ex1aSubgroup_def, Subgroup.closure_le]
    intro g hg
    rw [SetLike.mem_coe, mem_reversibleCoreSubgroup_iff]
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `ex1aSubgroup` has index `2` in `F₃`, its extended core is `6`-regular on `2` vertices, and
`ex1aSubgroup` is normal in `F₃` (§7.1, L823). -/
theorem ex1aSubgroup_properties :
    ex1aSubgroup.index = 2 ∧
      ex1aSubgroup.Normal ∧
      Nat.card ex1aSubgroup.subgroupGraph.graph.V = 2 ∧
      ∀ v : ex1aSubgroup.subgroupGraph.graph.V,
        vertexDegree ex1aSubgroup.subgroupGraph.graph v = 6 := by
  have hind : ex1aSubgroup.index = 2 :=
    index_eq_of_total_reversibleCore ex1aCore ex1aCore_rev ex1aSubgroup_core_eq.1
      (by decide) ex1aTree (fun v ↦ FreeGroup.IsReduced.of_reduce_eq (by revert v; decide))
      (by decide)
  have _ : ex1aSubgroup.FiniteIndex := ⟨by omega⟩
  have hnorm : ex1aSubgroup.Normal := by
    refine normal_of_generators_fix_all_vertices ex1aSubgroup_def ex1aCore ex1aCore_rev
      ex1aSubgroup_core_eq.1 (by decide) ?_
    intro g hg u
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> (revert u; decide)
  have hreg := (finiteIndex_iff_subgroupGraph_regular ex1aSubgroup).mp inferInstance
  have hV : Nat.card ex1aSubgroup.subgroupGraph.graph.V = 2 := by
    rw [← index_eq_natCard_subgroupGraph_of_finiteIndex ex1aSubgroup, hind]
  exact ⟨hind, hnorm, hV, fun v ↦ by simpa using hreg.2 v⟩

/-- True `13 × 13` Moore adjacency matrix of $\mathcal{D}_H$ for Example 1(a) under the canonical
state enumeration `0: q*, 1..6: (v₀, a±, b±, c±), 7..12: (v₁, a±, b±, c±)` (§6.2, L802). -/
def ex1aMatrix : Matrix (Fin 13) (Fin 13) ℤ :=
  Matrix.of fun i j ↦
    ([[0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0],
      [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
      [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]].getD i.val []).getD j.val 0

/-- Verbatim `13 × 13` matrix printed in §7.1 Example 1(a) (L825–839), which transposes columns
`2` and `3` (`1`-indexed) in rows `8` and `9` (`1`-indexed). -/
def ex1aPrintedMatrix : Matrix (Fin 13) (Fin 13) ℤ :=
  Matrix.of fun i j ↦
    ([[0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0],
      [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
      [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]].getD i.val []).getD j.val 0

private def ex1aStatePair : Fin 13 → Option (Fin 2 × (Fin 3 × Bool))
  | 0 => none
  | 1 => some (0, (0, true))
  | 2 => some (0, (0, false))
  | 3 => some (0, (1, true))
  | 4 => some (0, (1, false))
  | 5 => some (0, (2, true))
  | 6 => some (0, (2, false))
  | 7 => some (1, (0, true))
  | 8 => some (1, (0, false))
  | 9 => some (1, (1, true))
  | 10 => some (1, (1, false))
  | 11 => some (1, (2, true))
  | 12 => some (1, (2, false))

private def ex1aReach : Fin 13 → List (Fin 3 × Bool)
  | 0 => []
  | 1 => [(0, true), (0, true)]
  | 2 => [(0, false), (0, false)]
  | 3 => [(1, true)]
  | 4 => [(1, false)]
  | 5 => [(2, true)]
  | 6 => [(2, false)]
  | 7 => [(0, true)]
  | 8 => [(0, false)]
  | 9 => [(0, true), (1, true)]
  | 10 => [(0, true), (1, false)]
  | 11 => [(0, true), (2, true)]
  | 12 => [(0, true), (2, false)]

private def ex1aCoReach : Fin 13 → List (Fin 3 × Bool)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => []
  | 7 | 9 | 10 | 11 | 12 => [(0, true)]
  | 8 => [(0, false)]

private def ex1aSep : List (List (Fin 3 × Bool)) :=
  [[], [(1, true)], [(0, true)], [(1, false)], [(0, false)], [(2, true)], [(2, false)],
   [(1, true), (0, true)], [(0, true), (0, true)], [(1, false), (0, true)],
   [(0, false), (0, false)], [(2, true), (0, true)]]

private noncomputable def ex1aIso :=
  PartialDFA.isoOfMinimal (coreDPartialDFA_isMinimalPartialDFA ex1aSubgroup)
    (coreDModel_isMinimal ex1aCore ex1aStatePair ex1aReach ex1aCoReach ex1aSep
      (by decide) (by decide) (by decide))
    (by
      rw [← coreDNFA_def, coreDNFA_accepts_eq]
      exact (coreDModel_accepts_eq ex1aCore ex1aStatePair rfl ex1aSubgroup_core_eq.2
        rfl (by decide)).symm)

private lemma ex1aModel_adj :
    nfaAdjMatrixInt (coreDModel ex1aCore ex1aStatePair).toNFA = ex1aMatrix := by
  apply nfaAdjMatrixInt_partialDFA_eq
  decide

/-- The minimal partial DFA $\mathcal{D}_H$ for `ex1aSubgroup` has adjacency matrix `ex1aMatrix`
with initial state `0` and final states `{0, ..., 6}` (§7.1, Example 1(a)). -/
theorem ex1a_automaton_matrix :
    ∃ e : CoreDState ex1aSubgroup ≃ Fin 13,
      e (CoreDState.mk_start ex1aSubgroup) = 0 ∧
      (∀ q : CoreDState ex1aSubgroup, q ∈ (coreDPartialDFA ex1aSubgroup).accept ↔ (e q).val < 7) ∧
      Matrix.reindex e e (nfaAdjMatrixInt (coreDNFA ex1aSubgroup)) = ex1aMatrix := by
  obtain ⟨e, he0, heacc, hestep⟩ := ex1aIso
  rw [coreDPartialDFA_start] at he0
  refine ⟨e, he0, fun q ↦ ?_, ?_⟩
  · rw [← heacc q, mem_coreDModel_accept_iff]
    generalize e q = r; revert r; decide
  · rw [coreDNFA_def, nfaAdjMatrixInt_reindex_of_iso e hestep, ex1aModel_adj]

/-- **Formalization Note #7 (§7.1, Example 1(a), L833–834)**: No bijection
`CoreDState ex1aSubgroup ≃ Fin 13` conjugates `nfaAdjMatrixInt (coreDNFA ex1aSubgroup)` to
`ex1aPrintedMatrix`, because `tr(M_{\mathcal{D}_H}^2) = 28` whereas
`tr(ex1aPrintedMatrix^2) = 24`. -/
theorem erratum_ex1a_printed_matrix_not_isomorphic :
    (ex1aMatrix ^ 2).trace = 28 ∧
      (ex1aPrintedMatrix ^ 2).trace = 24 ∧
      ¬ ∃ e : CoreDState ex1aSubgroup ≃ Fin 13,
        Matrix.reindex e e (nfaAdjMatrixInt (coreDNFA ex1aSubgroup)) = ex1aPrintedMatrix := by
  have ht1 : (ex1aMatrix ^ 2).trace = 28 := by decide
  have ht2 : (ex1aPrintedMatrix ^ 2).trace = 24 := by decide
  refine ⟨ht1, ht2, ?_⟩
  rintro ⟨e', he'⟩
  obtain ⟨e, _, _, he⟩ := ex1a_automaton_matrix
  let σ : Fin 13 ≃ Fin 13 := e.symm.trans e'
  have hsub : Matrix.submatrix ex1aMatrix σ.symm σ.symm = ex1aPrintedMatrix := by
    rw [← he', ← he]
    ext i j
    simp [σ]
  have hsq : Matrix.submatrix (ex1aMatrix ^ 2) σ.symm σ.symm = ex1aPrintedMatrix ^ 2 := by
    rw [← hsub, sq, sq]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp σ.symm fun k ↦ ex1aMatrix (σ.symm i) k * ex1aMatrix k (σ.symm j)).symm
  have htr : (Matrix.submatrix (ex1aMatrix ^ 2) σ.symm σ.symm).trace = (ex1aMatrix ^ 2).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp σ.symm fun i ↦ (ex1aMatrix ^ 2) i i
  rw [hsq, ht1, ht2] at htr
  omega

private def ex1aWalkCert : Fin 13 → List ℤ
  | 0 => [1, -3, 1, 5]
  | 1 | 2 => [1, -3]
  | 3 | 4 | 5 | 6 => [1, -4, 5]
  | 7 | 8 => [0, 1, 5]
  | 9 | 10 | 11 | 12 => [0, 2]

/-- Rational cogrowth series of Example 1(a) (§7.1, L842):
`H(z) = (1 + z)(1 - 4z + 5z²) / ((1 - 5z)(1 - 2z + 5z²))`. -/
theorem ex1a_cogrowthSeries :
    (((1 - 5 * Polynomial.X) * (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2) : Polynomial ℚ) :
        PowerSeries ℚ) * ratCogrowthSeries ex1aSubgroup =
      (((1 + Polynomial.X) * (1 - 4 * Polynomial.X + 5 * Polynomial.X ^ 2) : Polynomial ℚ) :
        PowerSeries ℚ) := by
  obtain ⟨e, he0, heacc, heM⟩ := ex1a_automaton_matrix
  have htrans := ratCogrowthSeries_eq_walkMatrix_of_coreDIso e he0 heacc heM
  have hcert := walkMatrix_rational_of_cert (by decide : 0 < 13) ex1aMatrix 7 4
    ex1aWalkCert [1, -7, 15, -25] (by decide) (by decide) (by decide) (by decide)
  dsimp only at hcert
  have hQ : listToPoly ℚ [1, -7, 15, -25] =
      (1 - 5 * Polynomial.X) * (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2) := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ (ex1aWalkCert ⟨0, by decide⟩) =
      (1 + Polynomial.X) * (1 - 4 * Polynomial.X + 5 * Polynomial.X ^ 2) := by
    dsimp only [ex1aWalkCert]
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  rw [hQ, hP] at hcert
  rw [htrans]
  exact hcert

/-- Despite the row-`8`/`9` column transposition, `ex1aPrintedMatrix` produces the exact same
cogrowth series as `ex1aMatrix` (§7.1, Example 1(a), L842). -/
theorem ex1aPrintedMatrix_same_cogrowthSeries :
    (((1 - 5 * Polynomial.X) * (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2) : Polynomial ℚ) :
        PowerSeries ℚ) *
      ((Pi.single (0 : Fin 13) 1 : Fin 13 → PowerSeries ℚ) ⬝ᵥ
        (walkMatrix ex1aPrintedMatrix *ᵥ fun i : Fin 13 ↦ if i.val < 7 then 1 else 0)) =
      (((1 + Polynomial.X) * (1 - 4 * Polynomial.X + 5 * Polynomial.X ^ 2) : Polynomial ℚ) :
        PowerSeries ℚ) := by
  have hcert := walkMatrix_rational_of_cert (by decide : 0 < 13) ex1aPrintedMatrix 7 4
    ex1aWalkCert [1, -7, 15, -25] (by decide) (by decide) (by decide) (by decide)
  dsimp only at hcert
  have hQ : listToPoly ℚ [1, -7, 15, -25] =
      (1 - 5 * Polynomial.X) * (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2) := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ (ex1aWalkCert ⟨0, by decide⟩) =
      (1 + Polynomial.X) * (1 - 4 * Polynomial.X + 5 * Polynomial.X ^ 2) := by
    dsimp only [ex1aWalkCert]
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  rw [hQ, hP] at hcert
  exact hcert

/-- Growth rate of `ex1aSubgroup` equals `5` (§7.1, L842). -/
theorem ex1a_growthRate : growthRate ex1aSubgroup = 5 := by
  obtain ⟨e, he0, heacc, hestep⟩ := ex1aIso
  rw [coreDPartialDFA_start] at he0
  obtain ⟨eHat, heHat⟩ := coreDHatEquivOfCoreDIso e he0
  let _ : Fintype (CoreDHatState ex1aSubgroup) := Fintype.ofEquiv (Fin 12) eHat.symm
  have hacc' : ∀ q : CoreDState ex1aSubgroup,
      q ∈ (coreDPartialDFA ex1aSubgroup).accept ↔ (e q).val < 6 + 1 := by
    intro q; rw [← heacc q, mem_coreDModel_accept_iff]; generalize e q = r; revert r; decide
  obtain ⟨hcard, hadj⟩ := hatDNFA_card_and_adj_of_coreDIso (by decide : 6 ≤ 12) e he0 hacc'
    hestep eHat heHat
  have herg : NFAIsErgodic (hatDNFA ex1aSubgroup) := cor_initial_gt_two (by omega)
  obtain ⟨hcr, hncyc⟩ := (thm_ergodicity ex1aSubgroup).mp herg
  have _ : Nontrivial (hatDNFA ex1aSubgroup).start :=
    (isConjugacyReduced_iff_nontrivial_start ex1aSubgroup).mp hcr
  have _ : Nontrivial (CoreDHatState ex1aSubgroup) :=
    ⟨eHat.symm 0, eHat.symm 1, eHat.symm.injective.ne (by decide)⟩
  have hirr : (nfaAdjMatrixReal (hatDNFA ex1aSubgroup)).IsIrreducible :=
    (isErgodic_iff_isIrreducible_adjMatrixReal (hatDNFA ex1aSubgroup)).mp herg
  rw [growthRate_eq_perronRoot hcr hncyc]
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (by norm_num)
    (u := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext q
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
  have hmat : ∀ i j : Fin 13,
      (nfaAdjMatrixNat (coreDModel ex1aCore ex1aStatePair).toNFA i j : ℝ) =
        ((Matrix.of.symm ex1aMatrix i j : ℤ) : ℝ) := by
    intro i j
    have hij : nfaAdjMatrixInt (coreDModel ex1aCore ex1aStatePair).toNFA i j =
        Matrix.of.symm ex1aMatrix i j := by
      rw [ex1aModel_adj]; rfl
    rw [← hij, nfaAdjMatrixInt_apply, Int.cast_natCast]
  simp_rw [mul_one, nfaAdjMatrixReal_apply, hadj q, hmat]
  rw [Equiv.sum_comp eHat
    (fun j : Fin 12 ↦ ((Matrix.of.symm ex1aMatrix (eHat q).succ j.succ : ℤ) : ℝ))]
  have hrow : ∀ i : Fin 12,
      ∑ j : Fin 12, Matrix.of.symm ex1aMatrix i.succ j.succ = 5 := by decide
  exact_mod_cast hrow (eHat q)

end Example1a

/-! ### 2. Example 1(b): $H = \langle a^3, ab, ab^{-1}, a^{-1}ba\rangle \le F_2$ (§7.1, L872–920) -/

section Example1b

/-- Subgroup $H = \langle a^3, ab, ab^{-1}, a^{-1}ba\rangle \le F_2$ (§7.1, Example 1(b), L872). -/
def ex1bSubgroup : Subgroup (FreeGroup (Fin 2)) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  Subgroup.closure {a ^ 3, a * b, a * b⁻¹, a⁻¹ * b * a}

/-- Definitional formula for `ex1bSubgroup`. -/
theorem ex1bSubgroup_def :
    ex1bSubgroup =
      let a := FreeGroup.of (0 : Fin 2)
      let b := FreeGroup.of (1 : Fin 2)
      Subgroup.closure {a ^ 3, a * b, a * b⁻¹, a⁻¹ * b * a} := by rfl

/-- `ex1bSubgroup` is finitely generated. -/
theorem ex1bSubgroup_fg : ex1bSubgroup.FG :=
  (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩

private def ex1bCore : PartialDFA (Fin 2 × Bool) (Fin 3) where
  start := 0
  accept := {0}
  step
    | 0, (0, true) => some 1
    | 1, (0, true) => some 2
    | 2, (0, true) => some 0
    | 1, (0, false) => some 0
    | 2, (0, false) => some 1
    | 0, (0, false) => some 2
    | 0, (1, true) => some 1
    | 1, (1, true) => some 0
    | 2, (1, true) => some 2
    | 1, (1, false) => some 0
    | 0, (1, false) => some 1
    | 2, (1, false) => some 2

private lemma ex1bCore_rev :
    ∀ u v : Fin 3, ∀ x : Fin 2 × Bool,
      ex1bCore.step u x = some v ↔ ex1bCore.step v (x.1, !x.2) = some u := by decide

private def ex1bTree : Fin 3 → List (Fin 2 × Bool)
  | 0 => []
  | 1 => [(0, true)]
  | 2 => [(0, false)]

private lemma ex1bSubgroup_core_eq :
    ex1bSubgroup = reversibleCoreSubgroup ex1bCore ex1bCore_rev ∧
      ∀ w : List (Fin 2 × Bool),
        w ∈ subgroupLanguage ex1bSubgroup ↔
          FreeGroup.IsReduced w ∧ ex1bCore.evalFrom 0 w = some 0 := by
  refine reversibleCoreSubgroup_eq ex1bCore ex1bCore_rev ex1bTree rfl ?_ ?_
  · intro u v x h
    have hmem : ∃ g ∈ ([FreeGroup.of (0 : Fin 2) ^ 3,
          FreeGroup.of 0 * FreeGroup.of 1,
          FreeGroup.of 0 * (FreeGroup.of 1)⁻¹,
          (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0, 1] :
            List (FreeGroup (Fin 2))),
        (FreeGroup.mk (ex1bTree u ++ [x] ++ FreeGroup.invRev (ex1bTree v)) == g) = true ∨
        (FreeGroup.mk (ex1bTree u ++ [x] ++ FreeGroup.invRev (ex1bTree v)) == g⁻¹) = true := by
      revert u v x h; decide
    obtain ⟨g, hg_list, hbeq⟩ := hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_list
    have hgH : g ∈ ex1bSubgroup := by
      rcases hg_list with rfl | rfl | rfl | rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact ex1bSubgroup.one_mem
    rcases hbeq with he | he
    · exact (beq_iff_eq.mp he) ▸ hgH
    · exact (beq_iff_eq.mp he) ▸ ex1bSubgroup.inv_mem hgH
  · rw [ex1bSubgroup_def, Subgroup.closure_le]
    intro g hg
    rw [SetLike.mem_coe, mem_reversibleCoreSubgroup_iff]
    rcases hg with rfl | rfl | rfl | rfl <;> decide

/-- `ex1bSubgroup` has index `3` in `F₂`, its extended core is `4`-regular on `3` vertices, and
`ex1bSubgroup` is not normal in `F₂` (§7.1, L873–874). -/
theorem ex1bSubgroup_properties :
    ex1bSubgroup.index = 3 ∧
      ¬ ex1bSubgroup.Normal ∧
      Nat.card ex1bSubgroup.subgroupGraph.graph.V = 3 ∧
      ∀ v : ex1bSubgroup.subgroupGraph.graph.V,
        vertexDegree ex1bSubgroup.subgroupGraph.graph v = 4 := by
  have hind : ex1bSubgroup.index = 3 :=
    index_eq_of_total_reversibleCore ex1bCore ex1bCore_rev ex1bSubgroup_core_eq.1
      (by decide) ex1bTree (fun v ↦ FreeGroup.IsReduced.of_reduce_eq (by revert v; decide))
      (by decide)
  have _ : ex1bSubgroup.FiniteIndex := ⟨by omega⟩
  have hnot_norm : ¬ ex1bSubgroup.Normal := by
    intro hnorm
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    have hab : a * b ∈ ex1bSubgroup := Subgroup.subset_closure (by simp [a, b])
    have hconj : a * (a * b) * a⁻¹ ∈ ex1bSubgroup := hnorm.conj_mem _ hab a
    rw [ex1bSubgroup_core_eq.1, mem_reversibleCoreSubgroup_iff] at hconj
    exact absurd hconj (by decide)
  have hreg := (finiteIndex_iff_subgroupGraph_regular ex1bSubgroup).mp inferInstance
  have hV : Nat.card ex1bSubgroup.subgroupGraph.graph.V = 3 := by
    rw [← index_eq_natCard_subgroupGraph_of_finiteIndex ex1bSubgroup, hind]
  exact ⟨hind, hnot_norm, hV, fun v ↦ by simpa using hreg.2 v⟩

/-- Verbatim `13 × 13` Moore adjacency matrix of $\mathcal{D}_H$ for Example 1(b) (§7.1, L876). -/
def ex1bMatrix : Matrix (Fin 13) (Fin 13) ℤ :=
  Matrix.of fun i j ↦
    ([[0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0],
      [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0],
      [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0],
      [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
      [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0],
      [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
      [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1],
      [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
      [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]].getD i.val []).getD j.val 0

private def ex1bStatePair : Fin 13 → Option (Fin 3 × (Fin 2 × Bool))
  | 0 => none
  | 1 => some (0, (0, true))
  | 2 => some (0, (0, false))
  | 3 => some (0, (1, true))
  | 4 => some (0, (1, false))
  | 5 => some (1, (0, true))
  | 6 => some (1, (0, false))
  | 7 => some (1, (1, true))
  | 8 => some (1, (1, false))
  | 9 => some (2, (0, true))
  | 10 => some (2, (0, false))
  | 11 => some (2, (1, true))
  | 12 => some (2, (1, false))

private def ex1bReach : Fin 13 → List (Fin 2 × Bool)
  | 0 => []
  | 1 => [(0, true), (0, true), (0, true)]
  | 2 => [(1, true), (0, false)]
  | 3 => [(0, true), (1, true)]
  | 4 => [(0, true), (1, false)]
  | 5 => [(0, true)]
  | 6 => [(0, false), (0, false)]
  | 7 => [(1, true)]
  | 8 => [(1, false)]
  | 9 => [(0, true), (0, true)]
  | 10 => [(0, false)]
  | 11 => [(0, false), (1, true)]
  | 12 => [(0, false), (1, false)]

private def ex1bCoReach : Fin 13 → List (Fin 2 × Bool)
  | 0 | 1 | 2 | 3 | 4 => []
  | 5 => [(1, true)]
  | 6 | 7 | 8 => [(0, false)]
  | 9 | 11 | 12 => [(0, true)]
  | 10 => [(1, true), (0, true)]

private def ex1bSep : List (List (Fin 2 × Bool)) :=
  [[], [(0, true)], [(0, false)], [(0, true), (1, true)], [(1, true)],
   [(1, true), (0, false)], [(0, false), (0, false)], [(1, false), (0, false)],
   [(1, false)], [(1, true), (0, true)], [(0, false), (0, false), (0, false)]]

private noncomputable def ex1bIso :=
  PartialDFA.isoOfMinimal (coreDPartialDFA_isMinimalPartialDFA ex1bSubgroup)
    (coreDModel_isMinimal ex1bCore ex1bStatePair ex1bReach ex1bCoReach ex1bSep
      (by decide) (by decide) (by decide))
    (by
      rw [← coreDNFA_def, coreDNFA_accepts_eq]
      exact (coreDModel_accepts_eq ex1bCore ex1bStatePair rfl ex1bSubgroup_core_eq.2
        rfl (by decide)).symm)

private lemma ex1bModel_adj :
    nfaAdjMatrixInt (coreDModel ex1bCore ex1bStatePair).toNFA = ex1bMatrix := by
  apply nfaAdjMatrixInt_partialDFA_eq
  decide

/-- The minimal partial DFA $\mathcal{D}_H$ for `ex1bSubgroup` has adjacency matrix `ex1bMatrix`
with initial state `0` and final states `{0, ..., 4}` (§7.1, Example 1(b), L876–890). -/
theorem ex1b_automaton_matrix :
    ∃ e : CoreDState ex1bSubgroup ≃ Fin 13,
      e (CoreDState.mk_start ex1bSubgroup) = 0 ∧
      (∀ q : CoreDState ex1bSubgroup, q ∈ (coreDPartialDFA ex1bSubgroup).accept ↔ (e q).val < 5) ∧
      Matrix.reindex e e (nfaAdjMatrixInt (coreDNFA ex1bSubgroup)) = ex1bMatrix := by
  obtain ⟨e, he0, heacc, hestep⟩ := ex1bIso
  rw [coreDPartialDFA_start] at he0
  refine ⟨e, he0, fun q ↦ ?_, ?_⟩
  · rw [← heacc q, mem_coreDModel_accept_iff]
    generalize e q = r; revert r; decide
  · rw [coreDNFA_def, nfaAdjMatrixInt_reindex_of_iso e hestep, ex1bModel_adj]

private def ex1bWalkCert : Fin 13 → List ℤ
  | 0 => [1, -1, 3, -1, 3, 9]
  | 1 => [1, -1, 3, -6]
  | 2 | 3 | 4 => [1, -1, 1]
  | 5 | 7 | 8 => [0, 2, -1, 3, 9]
  | 6 => [0, 3, -3, 3]
  | 9 => [0, 1, 1, 9]
  | 10 => [0, 0, 5, 3, 9]
  | 11 | 12 => [0, 1, 3, 3]

/-- Rational cogrowth series of Example 1(b) (§7.1, L893):
`H(z) = (1 + z)(1 - 2z + 5z² - 6z³ + 9z⁴) / ((1 - 3z)(1 - z + 3z²)(1 + 3z + 3z²))`. -/
theorem ex1b_cogrowthSeries :
    (((1 - 3 * Polynomial.X) * (1 - Polynomial.X + 3 * Polynomial.X ^ 2) *
        (1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2) : Polynomial ℚ) :
        PowerSeries ℚ) * ratCogrowthSeries ex1bSubgroup =
      (((1 + Polynomial.X) *
        (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 3 +
          9 * Polynomial.X ^ 4) : Polynomial ℚ) :
        PowerSeries ℚ) := by
  obtain ⟨e, he0, heacc, heM⟩ := ex1b_automaton_matrix
  have htrans := ratCogrowthSeries_eq_walkMatrix_of_coreDIso e he0 heacc heM
  have hcert := walkMatrix_rational_of_cert (by decide : 0 < 13) ex1bMatrix 5 6
    ex1bWalkCert [1, -1, -3, -3, -9, -27] (by decide) (by decide) (by decide) (by decide)
  dsimp only at hcert
  have hQ : listToPoly ℚ [1, -1, -3, -3, -9, -27] =
      (1 - 3 * Polynomial.X) * (1 - Polynomial.X + 3 * Polynomial.X ^ 2) *
        (1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2) := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ (ex1bWalkCert ⟨0, by decide⟩) =
      (1 + Polynomial.X) *
        (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 3 +
          9 * Polynomial.X ^ 4) := by
    dsimp only [ex1bWalkCert]
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  rw [hQ, hP] at hcert
  rw [htrans]
  exact hcert

/-- Growth rate of `ex1bSubgroup` equals `3` (§7.1, L893). -/
theorem ex1b_growthRate : growthRate ex1bSubgroup = 3 := by
  obtain ⟨e, he0, heacc, hestep⟩ := ex1bIso
  rw [coreDPartialDFA_start] at he0
  obtain ⟨eHat, heHat⟩ := coreDHatEquivOfCoreDIso e he0
  let _ : Fintype (CoreDHatState ex1bSubgroup) := Fintype.ofEquiv (Fin 12) eHat.symm
  have hacc' : ∀ q : CoreDState ex1bSubgroup,
      q ∈ (coreDPartialDFA ex1bSubgroup).accept ↔ (e q).val < 4 + 1 := by
    intro q; rw [← heacc q, mem_coreDModel_accept_iff]; generalize e q = r; revert r; decide
  obtain ⟨hcard, hadj⟩ := hatDNFA_card_and_adj_of_coreDIso (by decide : 4 ≤ 12) e he0 hacc'
    hestep eHat heHat
  have herg : NFAIsErgodic (hatDNFA ex1bSubgroup) := cor_initial_gt_two (by omega)
  obtain ⟨hcr, hncyc⟩ := (thm_ergodicity ex1bSubgroup).mp herg
  have _ : Nontrivial (hatDNFA ex1bSubgroup).start :=
    (isConjugacyReduced_iff_nontrivial_start ex1bSubgroup).mp hcr
  have _ : Nontrivial (CoreDHatState ex1bSubgroup) :=
    ⟨eHat.symm 0, eHat.symm 1, eHat.symm.injective.ne (by decide)⟩
  have hirr : (nfaAdjMatrixReal (hatDNFA ex1bSubgroup)).IsIrreducible :=
    (isErgodic_iff_isIrreducible_adjMatrixReal (hatDNFA ex1bSubgroup)).mp herg
  rw [growthRate_eq_perronRoot hcr hncyc]
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (by norm_num)
    (u := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext q
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
  have hmat : ∀ i j : Fin 13,
      (nfaAdjMatrixNat (coreDModel ex1bCore ex1bStatePair).toNFA i j : ℝ) =
        ((Matrix.of.symm ex1bMatrix i j : ℤ) : ℝ) := by
    intro i j
    have hij : nfaAdjMatrixInt (coreDModel ex1bCore ex1bStatePair).toNFA i j =
        Matrix.of.symm ex1bMatrix i j := by
      rw [ex1bModel_adj]; rfl
    rw [← hij, nfaAdjMatrixInt_apply, Int.cast_natCast]
  simp_rw [mul_one, nfaAdjMatrixReal_apply, hadj q, hmat]
  rw [Equiv.sum_comp eHat
    (fun j : Fin 12 ↦ ((Matrix.of.symm ex1bMatrix (eHat q).succ j.succ : ℤ) : ℝ))]
  have hrow : ∀ i : Fin 12,
      ∑ j : Fin 12, Matrix.of.symm ex1bMatrix i.succ j.succ = 3 := by decide
  exact_mod_cast hrow (eHat q)

end Example1b

/-! ### 3. Example 2(a): $H = \langle aba^{-1}, aca^{-1}\rangle \le F_3$ (§7.1, L924–963) -/

section Example2a

/-- Subgroup $H = \langle aba^{-1}, aca^{-1}\rangle \le F_3$ (§7.1, Example 2(a), L924). -/
def ex2aSubgroup : Subgroup (FreeGroup (Fin 3)) :=
  let a := FreeGroup.of (0 : Fin 3)
  let b := FreeGroup.of (1 : Fin 3)
  let c := FreeGroup.of (2 : Fin 3)
  Subgroup.closure {a * b * a⁻¹, a * c * a⁻¹}

/-- Definitional formula for `ex2aSubgroup`. -/
theorem ex2aSubgroup_def :
    ex2aSubgroup =
      let a := FreeGroup.of (0 : Fin 3)
      let b := FreeGroup.of (1 : Fin 3)
      let c := FreeGroup.of (2 : Fin 3)
      Subgroup.closure {a * b * a⁻¹, a * c * a⁻¹} := by rfl

/-- `ex2aSubgroup` is finitely generated. -/
theorem ex2aSubgroup_fg : ex2aSubgroup.FG :=
  (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩

private def ex2aCore : PartialDFA (Fin 3 × Bool) (Fin 2) where
  start := 0
  accept := {0}
  step
    | 0, (0, true) => some 1
    | 1, (0, false) => some 0
    | 1, (1, _) => some 1
    | 1, (2, _) => some 1
    | _, _ => none

private lemma ex2aCore_rev :
    ∀ u v : Fin 2, ∀ x : Fin 3 × Bool,
      ex2aCore.step u x = some v ↔ ex2aCore.step v (x.1, !x.2) = some u := by decide

private def ex2aTree : Fin 2 → List (Fin 3 × Bool)
  | 0 => []
  | 1 => [(0, true)]

private lemma ex2aSubgroup_core_eq :
    ex2aSubgroup = reversibleCoreSubgroup ex2aCore ex2aCore_rev ∧
      ∀ w : List (Fin 3 × Bool),
        w ∈ subgroupLanguage ex2aSubgroup ↔
          FreeGroup.IsReduced w ∧ ex2aCore.evalFrom 0 w = some 0 := by
  refine reversibleCoreSubgroup_eq ex2aCore ex2aCore_rev ex2aTree rfl ?_ ?_
  · intro u v x h
    have hmem : ∃ g ∈ ([FreeGroup.of (0 : Fin 3) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹,
          FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹, 1] :
            List (FreeGroup (Fin 3))),
        (FreeGroup.mk (ex2aTree u ++ [x] ++ FreeGroup.invRev (ex2aTree v)) == g) = true ∨
        (FreeGroup.mk (ex2aTree u ++ [x] ++ FreeGroup.invRev (ex2aTree v)) == g⁻¹) = true := by
      revert u v x h; decide
    obtain ⟨g, hg_list, hbeq⟩ := hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_list
    have hgH : g ∈ ex2aSubgroup := by
      rcases hg_list with rfl | rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact ex2aSubgroup.one_mem
    rcases hbeq with he | he
    · exact (beq_iff_eq.mp he) ▸ hgH
    · exact (beq_iff_eq.mp he) ▸ ex2aSubgroup.inv_mem hgH
  · rw [ex2aSubgroup_def, Subgroup.closure_le]
    intro g hg
    rw [SetLike.mem_coe, mem_reversibleCoreSubgroup_iff]
    rcases hg with rfl | rfl <;> decide

/-- Verbatim `7 × 7` Moore adjacency matrix of $\mathcal{D}_H$ for Example 2(a) (§7.1, L927–935). -/
def ex2aMatrix : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j ↦
    ([[0, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 1],
      [0, 1, 0, 1, 0, 1, 1],
      [0, 1, 0, 0, 1, 1, 1],
      [0, 1, 0, 1, 1, 1, 0],
      [0, 1, 0, 1, 1, 0, 1]].getD i.val []).getD j.val 0

private def ex2aStatePair : Fin 7 → Option (Fin 2 × (Fin 3 × Bool))
  | 0 => none
  | 1 => some (0, (0, false))
  | 2 => some (1, (0, true))
  | 3 => some (1, (1, true))
  | 4 => some (1, (1, false))
  | 5 => some (1, (2, true))
  | 6 => some (1, (2, false))

private def ex2aReach : Fin 7 → List (Fin 3 × Bool)
  | 0 => []
  | 1 => [(0, true), (1, true), (0, false)]
  | 2 => [(0, true)]
  | 3 => [(0, true), (1, true)]
  | 4 => [(0, true), (1, false)]
  | 5 => [(0, true), (2, true)]
  | 6 => [(0, true), (2, false)]

private def ex2aCoReach : Fin 7 → List (Fin 3 × Bool)
  | 0 | 1 => []
  | 2 => [(1, true), (0, false)]
  | 3 | 4 | 5 | 6 => [(0, false)]

private def ex2aSep : List (List (Fin 3 × Bool)) :=
  [[(0, false)], [(1, true), (0, false)], [(1, false), (0, false)],
   [(2, true), (0, false)], [(0, true), (1, true), (0, false)]]

private noncomputable def ex2aIso :=
  PartialDFA.isoOfMinimal (coreDPartialDFA_isMinimalPartialDFA ex2aSubgroup)
    (coreDModel_isMinimal ex2aCore ex2aStatePair ex2aReach ex2aCoReach ex2aSep
      (by decide) (by decide) (by decide))
    (by
      rw [← coreDNFA_def, coreDNFA_accepts_eq]
      exact (coreDModel_accepts_eq ex2aCore ex2aStatePair rfl ex2aSubgroup_core_eq.2
        rfl (by decide)).symm)

private lemma ex2aModel_adj :
    nfaAdjMatrixInt (coreDModel ex2aCore ex2aStatePair).toNFA = ex2aMatrix := by
  apply nfaAdjMatrixInt_partialDFA_eq
  decide

/-- The minimal partial DFA $\mathcal{D}_H$ for `ex2aSubgroup` has adjacency matrix `ex2aMatrix`
with initial state `0` and final states `{0, 1}` (§7.1, Example 2(a), L927–935). -/
theorem ex2a_automaton_matrix :
    ∃ e : CoreDState ex2aSubgroup ≃ Fin 7,
      e (CoreDState.mk_start ex2aSubgroup) = 0 ∧
      (∀ q : CoreDState ex2aSubgroup, q ∈ (coreDPartialDFA ex2aSubgroup).accept ↔ (e q).val < 2) ∧
      Matrix.reindex e e (nfaAdjMatrixInt (coreDNFA ex2aSubgroup)) = ex2aMatrix := by
  obtain ⟨e, he0, heacc, hestep⟩ := ex2aIso
  rw [coreDPartialDFA_start] at he0
  refine ⟨e, he0, fun q ↦ ?_, ?_⟩
  · rw [← heacc q, mem_coreDModel_accept_iff]
    generalize e q = r; revert r; decide
  · rw [coreDNFA_def, nfaAdjMatrixInt_reindex_of_iso e hestep, ex2aModel_adj]

/-- `ex2aSubgroup` has infinite index in `F₃` (`index = 0`) and base vertex degree `deg(v₀) = 1`
(§7.1, L925). -/
theorem ex2aSubgroup_properties :
    Infinite (FreeGroup (Fin 3) ⧸ ex2aSubgroup) ∧
      ex2aSubgroup.index = 0 ∧
      vertexDegree ex2aSubgroup.subgroupGraph.graph ex2aSubgroup.subgroupGraph.base = 1 := by
  have hcr : FreeGroup.IsCyclicallyReduced ([(1, true)] : List (Fin 3 × Bool)) := by
    rw [FreeGroup.isCyclicallyReduced_iff]
    exact ⟨FreeGroup.IsReduced.of_reduce_eq rfl, by decide⟩
  obtain ⟨hinf, hind⟩ := index_eq_zero_of_cyclicallyReduced_none ex2aCore ex2aCore_rev
    ex2aSubgroup_core_eq.1 hcr rfl
  obtain ⟨e, he0, heacc, hestep⟩ := ex2aIso
  rw [coreDPartialDFA_start] at he0
  obtain ⟨eHat, heHat⟩ := coreDHatEquivOfCoreDIso e he0
  have hacc' : ∀ q : CoreDState ex2aSubgroup,
      q ∈ (coreDPartialDFA ex2aSubgroup).accept ↔ (e q).val < 1 + 1 := by
    intro q; rw [← heacc q, mem_coreDModel_accept_iff]; generalize e q = r; revert r; decide
  obtain ⟨hcard, _⟩ := hatDNFA_card_and_adj_of_coreDIso (by decide : 1 ≤ 6) e he0 hacc'
    hestep eHat heHat
  rw [natCard_hatDNFA_start_eq] at hcard
  exact ⟨hinf, hind, hcard⟩

private def ex2aWalkCert : Fin 7 → List ℤ
  | 0 => [1, -3, 0, 4]
  | 1 => [1, -3]
  | 2 => [0, 0, 4]
  | 3 | 4 | 5 | 6 => [0, 1]

/-- Rational cogrowth series of Example 2(a) (§7.1, L938):
`H(z) = 1 + 4z³ / (1 - 3z)`, i.e. `(1 - 3z) H(z) = 1 - 3z + 4z³` and `(1 - 3z)(H(z) - 1) = 4z³`. -/
theorem ex2a_cogrowthSeries :
    ((1 - 3 * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) * ratCogrowthSeries ex2aSubgroup =
        ((1 - 3 * Polynomial.X + 4 * Polynomial.X ^ 3 : Polynomial ℚ) : PowerSeries ℚ) ∧
      ((1 - 3 * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) *
          (ratCogrowthSeries ex2aSubgroup - 1) =
        ((4 * Polynomial.X ^ 3 : Polynomial ℚ) : PowerSeries ℚ) := by
  obtain ⟨e, he0, heacc, heM⟩ := ex2a_automaton_matrix
  have htrans := ratCogrowthSeries_eq_walkMatrix_of_coreDIso e he0 heacc heM
  have hcert := walkMatrix_rational_of_cert (by decide : 0 < 7) ex2aMatrix 2 4
    ex2aWalkCert [1, -3] (by decide) (by decide) (by decide) (by decide)
  dsimp only at hcert
  have hQ : listToPoly ℚ [1, -3] = 1 - 3 * Polynomial.X := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ (ex2aWalkCert ⟨0, by decide⟩) =
      1 - 3 * Polynomial.X + 4 * Polynomial.X ^ 3 := by
    dsimp only [ex2aWalkCert]
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have h1 : ((1 - 3 * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) *
      ratCogrowthSeries ex2aSubgroup =
        ((1 - 3 * Polynomial.X + 4 * Polynomial.X ^ 3 : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [hQ, hP] at hcert
    rw [htrans]; exact hcert
  refine ⟨h1, ?_⟩
  rw [mul_sub, h1, mul_one]
  let ι : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  change ι (1 - 3 * Polynomial.X + 4 * Polynomial.X ^ 3) - ι (1 - 3 * Polynomial.X) =
    ι (4 * Polynomial.X ^ 3)
  rw [← map_sub]
  congr 1
  ring

/-- Closed-form cogrowth counts of `ex2aSubgroup`: `|H_1| = |H_2| = 0` and
`|H_{n+3}| = 4 * 3^n` for all `n : ℕ`. -/
theorem ex2a_cogrowthCount :
    cogrowthCount ex2aSubgroup 1 = 0 ∧
      cogrowthCount ex2aSubgroup 2 = 0 ∧
      ∀ n : ℕ, cogrowthCount ex2aSubgroup (n + 3) = 4 * 3 ^ n := by
  have h2 := ex2a_cogrowthSeries.2
  let G : PowerSeries ℚ := ratCogrowthSeries ex2aSubgroup - 1
  have hG0 : PowerSeries.coeff 0 G = 0 := by
    dsimp only [G]
    rw [map_sub, coeff_ratCogrowthSeries, cogrowthCount_zero, Nat.cast_one,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one, sub_self]
  have hGs : ∀ m : ℕ, PowerSeries.coeff (m + 1) G = (cogrowthCount ex2aSubgroup (m + 1) : ℚ) := by
    intro m
    dsimp only [G]
    have h1 : (PowerSeries.coeff (m + 1)) (1 : PowerSeries ℚ) = 0 := by
      rw [← Polynomial.coe_one, Polynomial.coeff_coe, Polynomial.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    rw [map_sub, coeff_ratCogrowthSeries, h1, sub_zero]
  have hlhs : ((1 - 3 * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) =
      1 - PowerSeries.C (3 : ℚ) * PowerSeries.X := by
    rw [← map_ofNat Polynomial.C 3]
    ext d; cases d <;> simp [sub_eq_add_neg]
  have hrec : ∀ m : ℕ,
      PowerSeries.coeff (m + 1) G - 3 * PowerSeries.coeff m G =
        if m = 2 then 4 else 0 := by
    intro m
    have hc := congrArg (PowerSeries.coeff (m + 1)) h2
    rw [hlhs, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe] at hc
    have hr : (4 * Polynomial.X ^ 3 : Polynomial ℚ).coeff (m + 1) = if m = 2 then 4 else 0 := by
      rw [← map_ofNat Polynomial.C 4, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h3 h2' <;> [norm_num; omega; omega; norm_num]
    rwa [hr] at hc
  have hc1 : cogrowthCount ex2aSubgroup 1 = 0 := by
    have h := hrec 0; rw [hGs 0, hG0] at h; norm_num at h; exact h
  have hc1_q : (cogrowthCount ex2aSubgroup 1 : ℚ) = 0 := by simp [hc1]
  have hc2 : cogrowthCount ex2aSubgroup 2 = 0 := by
    have h := hrec 1; rw [hGs 1, hGs 0, hc1_q] at h; norm_num at h; exact h
  have hc2_q : (cogrowthCount ex2aSubgroup 2 : ℚ) = 0 := by simp [hc2]
  refine ⟨hc1, hc2, fun n ↦ ?_⟩
  suffices hq : (cogrowthCount ex2aSubgroup (n + 3) : ℚ) = 4 * 3 ^ n by exact_mod_cast hq
  induction n with
  | zero =>
    have h := hrec 2; rw [hGs 2, hGs 1, hc2_q] at h; norm_num at h ⊢; exact h
  | succ n ih =>
    have h := hrec (n + 3)
    rw [hGs (n + 3), hGs (n + 2), ite_eq_right_iff.mpr fun h0 ↦ by omega] at h
    have heq : (cogrowthCount ex2aSubgroup (n + 4) : ℚ) =
        3 * (cogrowthCount ex2aSubgroup (n + 3) : ℚ) := by linarith
    rw [show n + 1 + 3 = n + 4 by omega, heq, ih, pow_succ]
    ring

/-- Growth rate of `ex2aSubgroup` equals `3` (§7.1, L938). -/
theorem ex2a_growthRate : growthRate ex2aSubgroup = 3 := by
  have hne_bot : ex2aSubgroup ≠ ⊥ := by
    intro hbot
    have h3 := ex2a_cogrowthCount.2.2 0
    rw [hbot, cogrowthCount_bot_succ 2] at h3
    omega
  rw [growthRate_eq_exp_langEntropy ex2aSubgroup hne_bot]
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Language.wordCount (subgroupLanguage ex2aSubgroup) n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.log 3)) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ Real.log 4 / (n : ℝ) + (1 - 3 / (n : ℝ)) * Real.log 3)
        Filter.atTop (nhds (0 + (1 - 0) * Real.log 3)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        ((tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const _)
    rw [sub_zero, one_mul, zero_add] at hlim
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
    dsimp only
    have hwc : Language.wordCount (subgroupLanguage ex2aSubgroup) n = 4 * 3 ^ (n - 3) := by
      rw [← cogrowthCount_def, ← ex2a_cogrowthCount.2.2 (n - 3), Nat.sub_add_cancel hn]
    rw [hwc]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := Nat.cast_sub hn
    rw [hsub_cast]
    congr 1
    field_simp [hn_ne]
  rw [langEntropy_def, htend.limsup_eq, Real.exp_log (by norm_num)]

end Example2a

/-! ### 4. Example 2(b): $H = \langle b^2, bab^{-1}a^{-1}, a^3\rangle \le F_2$ (§7.1, L964–1021) -/

section Example2b

/-- Subgroup $H = \langle b^2, bab^{-1}a^{-1}, a^3\rangle \le F_2$ (§7.1, Example 2(b), L964). -/
def ex2bSubgroup : Subgroup (FreeGroup (Fin 2)) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  Subgroup.closure {b ^ 2, b * a * b⁻¹ * a⁻¹, a ^ 3}

/-- Definitional formula for `ex2bSubgroup`. -/
theorem ex2bSubgroup_def :
    ex2bSubgroup =
      let a := FreeGroup.of (0 : Fin 2)
      let b := FreeGroup.of (1 : Fin 2)
      Subgroup.closure {b ^ 2, b * a * b⁻¹ * a⁻¹, a ^ 3} := by rfl

/-- `ex2bSubgroup` is finitely generated. -/
theorem ex2bSubgroup_fg : ex2bSubgroup.FG :=
  (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩

private def ex2bCore : PartialDFA (Fin 2 × Bool) (Fin 5) where
  start := 0
  accept := {0}
  step
    | 0, (0, true) => some 2
    | 2, (0, false) => some 0
    | 0, (1, true) => some 4
    | 4, (1, false) => some 0
    | 1, (0, true) => some 0
    | 0, (0, false) => some 1
    | 2, (0, true) => some 1
    | 1, (0, false) => some 2
    | 2, (1, true) => some 3
    | 3, (1, false) => some 2
    | 4, (0, true) => some 3
    | 3, (0, false) => some 4
    | 4, (1, true) => some 0
    | 0, (1, false) => some 4
    | _, _ => none

private lemma ex2bCore_rev :
    ∀ u v : Fin 5, ∀ x : Fin 2 × Bool,
      ex2bCore.step u x = some v ↔ ex2bCore.step v (x.1, !x.2) = some u := by decide

private def ex2bTree : Fin 5 → List (Fin 2 × Bool)
  | 0 => []
  | 1 => [(0, false)]
  | 2 => [(0, true)]
  | 3 => [(1, true), (0, true)]
  | 4 => [(1, true)]

private lemma ex2bSubgroup_core_eq :
    ex2bSubgroup = reversibleCoreSubgroup ex2bCore ex2bCore_rev ∧
      ∀ w : List (Fin 2 × Bool),
        w ∈ subgroupLanguage ex2bSubgroup ↔
          FreeGroup.IsReduced w ∧ ex2bCore.evalFrom 0 w = some 0 := by
  refine reversibleCoreSubgroup_eq ex2bCore ex2bCore_rev ex2bTree rfl ?_ ?_
  · intro u v x h
    have hmem : ∃ g ∈ ([FreeGroup.of (1 : Fin 2) ^ 2,
          FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹,
          FreeGroup.of 0 ^ 3, 1] : List (FreeGroup (Fin 2))),
        (FreeGroup.mk (ex2bTree u ++ [x] ++ FreeGroup.invRev (ex2bTree v)) == g) = true ∨
        (FreeGroup.mk (ex2bTree u ++ [x] ++ FreeGroup.invRev (ex2bTree v)) == g⁻¹) = true := by
      revert u v x h; decide
    obtain ⟨g, hg_list, hbeq⟩ := hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_list
    have hgH : g ∈ ex2bSubgroup := by
      rcases hg_list with rfl | rfl | rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact ex2bSubgroup.one_mem
    rcases hbeq with he | he
    · exact (beq_iff_eq.mp he) ▸ hgH
    · exact (beq_iff_eq.mp he) ▸ ex2bSubgroup.inv_mem hgH
  · rw [ex2bSubgroup_def, Subgroup.closure_le]
    intro g hg
    rw [SetLike.mem_coe, mem_reversibleCoreSubgroup_iff]
    rcases hg with rfl | rfl | rfl <;> decide

/-- Verbatim `15 × 15` Moore adjacency matrix of $\mathcal{D}_H$ for Example 2(b) (§7.1, L968). -/
def ex2bMatrix : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j ↦
    ([[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0],
      [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1],
      [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]].getD i.val []).getD j.val 0

private def ex2bStatePair : Fin 15 → Option (Fin 5 × (Fin 2 × Bool))
  | 0 => none
  | 1 => some (0, (0, true))
  | 2 => some (0, (0, false))
  | 3 => some (0, (1, true))
  | 4 => some (0, (1, false))
  | 5 => some (1, (0, true))
  | 6 => some (1, (0, false))
  | 7 => some (2, (0, true))
  | 8 => some (2, (0, false))
  | 9 => some (2, (1, false))
  | 10 => some (3, (0, true))
  | 11 => some (3, (1, true))
  | 12 => some (4, (0, false))
  | 13 => some (4, (1, true))
  | 14 => some (4, (1, false))

private def ex2bReach : Fin 15 → List (Fin 2 × Bool)
  | 0 => []
  | 1 => [(0, true), (0, true), (0, true)]
  | 2 => [(0, false), (0, false), (0, false)]
  | 3 => [(1, true), (1, true)]
  | 4 => [(1, false), (1, false)]
  | 5 => [(0, true), (0, true)]
  | 6 => [(0, false)]
  | 7 => [(0, true)]
  | 8 => [(0, false), (0, false)]
  | 9 => [(1, true), (0, true), (1, false)]
  | 10 => [(1, true), (0, true)]
  | 11 => [(0, true), (1, true)]
  | 12 => [(0, true), (1, true), (0, false)]
  | 13 => [(1, true)]
  | 14 => [(1, false)]

private def ex2bCoReach : Fin 15 → List (Fin 2 × Bool)
  | 0 | 1 | 2 | 3 | 4 => []
  | 5 => [(0, true)]
  | 6 => [(0, false), (0, false)]
  | 7 => [(0, true), (0, true)]
  | 8 | 9 => [(0, false)]
  | 10 => [(1, false), (0, false)]
  | 11 => [(0, false), (1, true)]
  | 12 | 13 => [(1, true)]
  | 14 => [(1, false)]

private def ex2bSep : List (List (Fin 2 × Bool)) :=
  [[], [(0, false)], [(1, true)], [(1, false)], [(0, true), (0, true)],
   [(1, true), (1, true)], [(0, true)], [(1, false), (1, false)],
   [(0, false), (0, false)], [(0, true), (0, true), (0, true)],
   [(0, false), (1, true)], [(0, false), (0, false), (0, false)]]

private noncomputable def ex2bIso :=
  PartialDFA.isoOfMinimal (coreDPartialDFA_isMinimalPartialDFA ex2bSubgroup)
    (coreDModel_isMinimal ex2bCore ex2bStatePair ex2bReach ex2bCoReach ex2bSep
      (by decide) (by decide) (by decide))
    (by
      rw [← coreDNFA_def, coreDNFA_accepts_eq]
      exact (coreDModel_accepts_eq ex2bCore ex2bStatePair rfl ex2bSubgroup_core_eq.2
        rfl (by decide)).symm)

private lemma ex2bModel_adj :
    nfaAdjMatrixInt (coreDModel ex2bCore ex2bStatePair).toNFA = ex2bMatrix := by
  apply nfaAdjMatrixInt_partialDFA_eq
  decide

/-- The minimal partial DFA $\mathcal{D}_H$ for `ex2bSubgroup` has adjacency matrix `ex2bMatrix`
with initial state `0` and final states `{0, ..., 4}` (§7.1, Example 2(b), L968–983). -/
theorem ex2b_automaton_matrix :
    ∃ e : CoreDState ex2bSubgroup ≃ Fin 15,
      e (CoreDState.mk_start ex2bSubgroup) = 0 ∧
      (∀ q : CoreDState ex2bSubgroup, q ∈ (coreDPartialDFA ex2bSubgroup).accept ↔ (e q).val < 5) ∧
      Matrix.reindex e e (nfaAdjMatrixInt (coreDNFA ex2bSubgroup)) = ex2bMatrix := by
  obtain ⟨e, he0, heacc, hestep⟩ := ex2bIso
  rw [coreDPartialDFA_start] at he0
  refine ⟨e, he0, fun q ↦ ?_, ?_⟩
  · rw [← heacc q, mem_coreDModel_accept_iff]
    generalize e q = r; revert r; decide
  · rw [coreDNFA_def, nfaAdjMatrixInt_reindex_of_iso e hestep, ex2bModel_adj]

/-- `ex2bSubgroup` has infinite index in `F₂` (`index = 0`) and base vertex degree `deg(v₀) = 4`
(§7.1, L965). -/
theorem ex2bSubgroup_properties :
    Infinite (FreeGroup (Fin 2) ⧸ ex2bSubgroup) ∧
      ex2bSubgroup.index = 0 ∧
      vertexDegree ex2bSubgroup.subgroupGraph.graph ex2bSubgroup.subgroupGraph.base = 4 := by
  have hcr : FreeGroup.IsCyclicallyReduced ([(0, true), (1, false)] : List (Fin 2 × Bool)) := by
    rw [FreeGroup.isCyclicallyReduced_iff]
    exact ⟨FreeGroup.IsReduced.of_reduce_eq rfl, by decide⟩
  obtain ⟨hinf, hind⟩ := index_eq_zero_of_cyclicallyReduced_none ex2bCore ex2bCore_rev
    ex2bSubgroup_core_eq.1 hcr rfl
  obtain ⟨e, he0, heacc, hestep⟩ := ex2bIso
  rw [coreDPartialDFA_start] at he0
  obtain ⟨eHat, heHat⟩ := coreDHatEquivOfCoreDIso e he0
  have hacc' : ∀ q : CoreDState ex2bSubgroup,
      q ∈ (coreDPartialDFA ex2bSubgroup).accept ↔ (e q).val < 4 + 1 := by
    intro q; rw [← heacc q, mem_coreDModel_accept_iff]; generalize e q = r; revert r; decide
  obtain ⟨hcard, _⟩ := hatDNFA_card_and_adj_of_coreDIso (by decide : 4 ≤ 14) e he0 hacc'
    hestep eHat heHat
  rw [natCard_hatDNFA_start_eq] at hcard
  exact ⟨hinf, hind, hcard⟩

private def ex2bWalkCert : Fin 15 → List ℤ
  | 0 => [1, 1, 3, 3, 5, 5, 6, 6, 4, 4]
  | 1 => [1, 1, 3, 2, 4, 0, 2]
  | 2 => [1, 1, 3, 2, 2, 0, 0, -2]
  | 3 | 4 => [1, 1, 2, 2, 2, 1]
  | 5 => [0, 1, 1, 3, 2, 4, 0, 2]
  | 6 => [0, 0, 1, 1, 5, 4, 6, 4, 4]
  | 7 => [0, 0, 1, 3, 5, 6, 8, 4, 4]
  | 8 => [0, 1, 1, 5, 4, 6, 4, 4]
  | 9 => [0, 1, 2, 4, 5, 4, 4]
  | 10 => [0, 0, 1, 2, 4, 5, 4, 4]
  | 11 => [0, 0, 2, 2, 4, 4, 4, 2]
  | 12 => [0, 2, 2, 4, 4, 4, 2]
  | 13 | 14 => [0, 1, 1, 3, 4, 6, 6, 4, 4]

/-- Rational cogrowth series of Example 2(b) (§7.1, L987):
`H(z) = (1 + z + 3z² + 3z³ + 5z⁴ + 5z⁵ + 6z⁶ + 6z⁷ + 4z⁸ + 4z⁹) /
  (1 + z + z² - z³ - 5z⁴ - 13z⁵ - 16z⁶ - 20z⁷ - 12z⁸ - 12z⁹)`. -/
theorem ex2b_cogrowthSeries :
    ((1 + Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 - 5 * Polynomial.X ^ 4 -
        13 * Polynomial.X ^ 5 - 16 * Polynomial.X ^ 6 - 20 * Polynomial.X ^ 7 -
        12 * Polynomial.X ^ 8 - 12 * Polynomial.X ^ 9 : Polynomial ℚ) :
        PowerSeries ℚ) * ratCogrowthSeries ex2bSubgroup =
      ((1 + Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        5 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 +
        6 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 8 + 4 * Polynomial.X ^ 9 : Polynomial ℚ) :
        PowerSeries ℚ) := by
  obtain ⟨e, he0, heacc, heM⟩ := ex2b_automaton_matrix
  have htrans := ratCogrowthSeries_eq_walkMatrix_of_coreDIso e he0 heacc heM
  have hcert := walkMatrix_rational_of_cert (by decide : 0 < 15) ex2bMatrix 5 10
    ex2bWalkCert [1, 1, 1, -1, -5, -13, -16, -20, -12, -12]
    (by decide) (by decide) (by decide) (by decide)
  dsimp only at hcert
  have hQ : listToPoly ℚ [1, 1, 1, -1, -5, -13, -16, -20, -12, -12] =
      1 + Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 - 5 * Polynomial.X ^ 4 -
        13 * Polynomial.X ^ 5 - 16 * Polynomial.X ^ 6 - 20 * Polynomial.X ^ 7 -
        12 * Polynomial.X ^ 8 - 12 * Polynomial.X ^ 9 := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ (ex2bWalkCert ⟨0, by decide⟩) =
      1 + Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        5 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 +
        6 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 8 + 4 * Polynomial.X ^ 9 := by
    dsimp only [ex2bWalkCert]
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  rw [hQ, hP] at hcert
  rw [htrans]
  exact hcert

private def ex2bPerronVec : Fin 14 → ℕ
  | 0 => 10000000
  | 1 => 9249825
  | 2 => 8539534
  | 3 => 8539534
  | 4 => 5312553
  | 5 => 3971031
  | 6 => 5383111
  | 7 => 7474808
  | 8 => 7736340
  | 9 => 4109971
  | 10 => 4820262
  | 11 => 9073345
  | 12 => 6720116
  | 13 => 6720116

/-- Finite state-space instance for $\widehat{\mathcal{D}}_H$ on `ex2bSubgroup`. -/
noncomputable instance instFintypeCoreDHatStateEx2b : Fintype (CoreDHatState ex2bSubgroup) :=
  have _ : Finite (CoreDHatState ex2bSubgroup) := coreDHatState_finite_of_fg ex2bSubgroup_fg
  Fintype.ofFinite _

/-- Exact Perron–Frobenius identity and rigorous five-decimal numerical bounds
`1.88233 < growthRate ex2bSubgroup < 1.88234` for Example 2(b) (§7.1, L989). -/
theorem ex2b_growthRate :
    growthRate ex2bSubgroup = (nfaAdjMatrixReal (hatDNFA ex2bSubgroup)).perronRoot ∧
      (188233 : ℝ) / 100000 < growthRate ex2bSubgroup ∧
      growthRate ex2bSubgroup < (188234 : ℝ) / 100000 := by
  obtain ⟨e, he0, heacc, hestep⟩ := ex2bIso
  rw [coreDPartialDFA_start] at he0
  obtain ⟨eHat, heHat⟩ := coreDHatEquivOfCoreDIso e he0
  have hacc' : ∀ q : CoreDState ex2bSubgroup,
      q ∈ (coreDPartialDFA ex2bSubgroup).accept ↔ (e q).val < 4 + 1 := by
    intro q; rw [← heacc q, mem_coreDModel_accept_iff]; generalize e q = r; revert r; decide
  obtain ⟨hcard, hadj⟩ := hatDNFA_card_and_adj_of_coreDIso (by decide : 4 ≤ 14) e he0 hacc'
    hestep eHat heHat
  have herg : NFAIsErgodic (hatDNFA ex2bSubgroup) := cor_initial_gt_two (by omega)
  obtain ⟨hcr, hncyc⟩ := (thm_ergodicity ex2bSubgroup).mp herg
  have _ : Nontrivial (hatDNFA ex2bSubgroup).start :=
    (isConjugacyReduced_iff_nontrivial_start ex2bSubgroup).mp hcr
  have _ : Nontrivial (CoreDHatState ex2bSubgroup) :=
    ⟨eHat.symm 0, eHat.symm 1, eHat.symm.injective.ne (by decide)⟩
  have hirr : (nfaAdjMatrixReal (hatDNFA ex2bSubgroup)).IsIrreducible :=
    (isErgodic_iff_isIrreducible_adjMatrixReal (hatDNFA ex2bSubgroup)).mp herg
  have hgr : growthRate ex2bSubgroup = (nfaAdjMatrixReal (hatDNFA ex2bSubgroup)).perronRoot :=
    growthRate_eq_perronRoot hcr hncyc
  refine ⟨hgr, ?_⟩
  rw [hgr]
  let u : CoreDHatState ex2bSubgroup → ℝ := fun q ↦ (ex2bPerronVec (eHat q) : ℝ)
  have hu_pos_nat : ∀ i : Fin 14, 0 < ex2bPerronVec i := by decide
  have hcw_int : ∀ i : Fin 14,
      (188233 : ℤ) * (ex2bPerronVec i : ℤ) <
          100000 * ∑ j : Fin 14,
            (nfaAdjMatrixInt (coreDModel ex2bCore ex2bStatePair).toNFA) i.succ j.succ *
              (ex2bPerronVec j : ℤ) ∧
        100000 * ∑ j : Fin 14,
            (nfaAdjMatrixInt (coreDModel ex2bCore ex2bStatePair).toNFA) i.succ j.succ *
              (ex2bPerronVec j : ℤ) <
          (188234 : ℤ) * (ex2bPerronVec i : ℤ) := by
    rw [ex2bModel_adj]; decide
  have hAu_eq : ∀ q : CoreDHatState ex2bSubgroup,
      (nfaAdjMatrixReal (hatDNFA ex2bSubgroup) *ᵥ u) q =
        ((∑ j : Fin 14,
          (nfaAdjMatrixInt (coreDModel ex2bCore ex2bStatePair).toNFA) (eHat q).succ j.succ *
            (ex2bPerronVec j : ℤ) : ℤ) : ℝ) := by
    intro q
    rw [Matrix.mulVec, dotProduct]
    simp_rw [nfaAdjMatrixReal_apply, hadj q, u]
    rw [← Equiv.sum_comp eHat]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nfaAdjMatrixInt_apply, Int.cast_natCast]
  refine perronRoot_mem_Ioo_of_mulVec_bounds
    (nfaAdjMatrixReal_nonneg (hatDNFA ex2bSubgroup)) hirr
    (fun q ↦ Nat.cast_pos.mpr (hu_pos_nat (eHat q)))
    (fun q ↦ ?_) (fun q ↦ ?_)
  · rw [hAu_eq q]
    have h1 : ((188233 : ℝ) * (ex2bPerronVec (eHat q) : ℝ)) <
        100000 * ((∑ j : Fin 14,
          (nfaAdjMatrixInt (coreDModel ex2bCore ex2bStatePair).toNFA) (eHat q).succ j.succ *
            (ex2bPerronVec j : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (hcw_int (eHat q)).1
    linarith
  · rw [hAu_eq q]
    have h2 : 100000 * ((∑ j : Fin 14,
          (nfaAdjMatrixInt (coreDModel ex2bCore ex2bStatePair).toNFA) (eHat q).succ j.succ *
            (ex2bPerronVec j : ℤ) : ℤ) : ℝ) <
        ((188234 : ℝ) * (ex2bPerronVec (eHat q) : ℝ)) := by
      exact_mod_cast (hcw_int (eHat q)).2
    linarith

end Example2b

end Papers.arxiv_2106_11552
