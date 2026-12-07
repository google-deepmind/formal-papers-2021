module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem H. Haemers, "Hoffman's ratio bound",
   arXiv:2102.05529 (v2), https://arxiv.org/abs/2102.05529. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_05529.GodsilNewman
public import Papers.arxiv_2102_05529.HistoryAndSRG
public import Papers.arxiv_2102_05529.HoffmanBound
public import Papers.arxiv_2102_05529.InterlacingApplications
public import Papers.arxiv_2102_05529.WeightedHoffman
import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Vacuity and Sharpness Witnesses for Haemers's Survey

This module provides concrete non-degenerate intended-domain witnesses and division-guard sharpness
checks exercising the main theorems across Sections 2–4 of Willem H. Haemers, *"Hoffman's ratio
bound"* (`arXiv:2102.05529v2`):

1. **Section 2 (`HoffmanBound.lean`)**: `cycleGraph 4` attains Hoffman's bound `α = 2` with
   `hoffmanShiftMatrix (cycleGraph 4) 2` positive semidefinite and vanishing all-ones quadratic
   form on `{0, 2}`; `⊥ : SimpleGraph (Fin 2)` demonstrates the necessity of the `1 ≤ k` division
   guard.
2. **Section 3 (`HistoryAndSRG.lean`)**: `cycleGraph 5` jointly exercises Delsarte's clique–coclique
   inequality, the LP derivation of Hoffman's bound, the SRG eigenvalue identity, and Hoffman's
   chromatic number lower bound.
3. **Section 4 (`InterlacingApplications.lean`)**: the non-regular bipartite graph `K_{2,3}`
   (`completeBipartiteGraph (Fin 2) (Fin 3)`) attains equality in Haemers's non-regular ratio
   bound with an equitable partition `(C, Cᶜ)`; `cycleGraph 4` illustrates regular Hoffman
   neighbor counts, induced-subgraph interlacing, the induced-clique bound, and Godsil–Newman
   regular equality.

## Main declarations

- `Papers.arxiv_2102_05529.cycleGraph_four_hoffman_witness`
- `Papers.arxiv_2102_05529.edgeless_fin_two_hoffman_sharpness`
- `Papers.arxiv_2102_05529.cycleGraph_five_srg_hoffman_witness`
- `Papers.arxiv_2102_05529.completeBipartiteTwoThree_haemers_equality`
- `Papers.arxiv_2102_05529.cycleGraph_four_section4_witness`

## Source correspondence

Concrete witnesses complementing Sections 2–4 of `main.tex`
(`arXiv:2102.05529v2`).

## Formalization Notes

None (see `Papers/arxiv_2102_05529/GodsilNewman.lean` and
`Papers/arxiv_2102_05529/README.md` for the Section 4 Godsil–Newman equality note).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Papers.arxiv_2102_05529

private lemma isSRGWith_cycleGraph_four : (SimpleGraph.cycleGraph 4).IsSRGWith 4 2 0 2 := by
  have hc : ∀ u v : Fin 4, Fintype.card ((SimpleGraph.cycleGraph 4).commonNeighbors u v) =
      ((SimpleGraph.cycleGraph 4).neighborFinset u ∩
        (SimpleGraph.cycleGraph 4).neighborFinset v).card := fun u v ↦ by
    rw [← Set.toFinset_card]; congr 1; ext w
    simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
  exact ⟨Fintype.card_fin 4, fun _ ↦ SimpleGraph.cycleGraph_degree_three_le,
    fun u v huv ↦ by rw [hc]; revert u v huv; decide,
    fun u v hne hna ↦ by rw [hc]; revert u v hne hna; decide⟩

private lemma eigenvalues₀_eq_of_orthonormalBasis {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) : hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := PiLp.ext fun x ↦ by
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    rw [show A.charpoly = T.charpoly by rw [← hT_std, LinearMap.charpoly_toMatrix],
      show T.charpoly = (Matrix.diagonal (lam ∘ e.symm)).charpoly by
        rw [← hT_B', LinearMap.charpoly_toMatrix], Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-! ### 1. Section 2 Witnesses: `cycleGraph 4` and `k = 0` Division Guard -/

section Section2Witnesses

private lemma cycleGraph_four_indepNum : (SimpleGraph.cycleGraph 4).indepNum = 2 := by
  have hG := isSRGWith_cycleGraph_four
  have hC : (SimpleGraph.cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
    fun _ hu _ hv huv hadj ↦
      (by decide : ∀ u ∈ ({0, 2} : Finset (Fin 4)), ∀ v ∈ ({0, 2} : Finset (Fin 4)),
        u ≠ v → ¬ (SimpleGraph.cycleGraph 4).Adj u v) _ hu _ hv huv hadj
  have hle : (SimpleGraph.cycleGraph 4).indepNum ≤ 2 := by
    have hbd := (hoffman_ratio_bound (SimpleGraph.cycleGraph 4) hG.regular (by decide)).2.2
    have hlamN : (SimpleGraph.cycleGraph 4).isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -2 := by
      simpa [SimpleGraph.isHermitian_adjMatrix_real, SimpleGraph.srgEigNeg_two_zero_two] using
        srg_eigenvalues₀_last hG (by decide) (by decide)
    rw [hlamN, Fintype.card_fin] at hbd
    exact_mod_cast (show ((SimpleGraph.cycleGraph 4).indepNum : ℝ) ≤ 2 by linarith)
  exact le_antisymm hle (by simpa using hC.card_le_indepNum)

/-- **Section 2 equality witness on `cycleGraph 4`**: `C = {0, 2}` attains equality in Hoffman's
ratio bound (`α(C₄) = 2`), `hoffmanShiftMatrix (cycleGraph 4) 2` is positive semidefinite, and
the quadratic form of its principal submatrix on `C` vanishes at the all-ones vector `1_C`. -/
theorem cycleGraph_four_hoffman_witness :
    let G := SimpleGraph.cycleGraph 4
    let C : Finset (Fin 4) := {0, 2}
    G.IsRegularOfDegree 2 ∧
      G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨0, by decide⟩ = 2 ∧
      G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨3, by decide⟩ = -2 ∧
      (hoffmanShiftMatrix G 2).PosSemidef ∧
      (fun _ : C ↦ (1 : ℝ)) ⬝ᵥ
          (((hoffmanShiftMatrix G 2).submatrix (Subtype.val : C → Fin 4)
            (Subtype.val : C → Fin 4)) *ᵥ (fun _ : C ↦ (1 : ℝ))) = 0 ∧
      G.IsIndepSet (C : Set (Fin 4)) ∧
      G.indepNum = 2 ∧
      (G.indepNum : ℝ) = (Fintype.card (Fin 4) : ℝ) *
        (-G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨3, by decide⟩ /
          ((2 : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨3, by decide⟩)) := by
  intro G C
  have hG := isSRGWith_cycleGraph_four
  have hlam1 : G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨0, by decide⟩ = 2 :=
    eigenvalues₀_zero_eq_degree_of_regular G hG.regular
  have hlamN : G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨3, by decide⟩ = -2 := by
    simpa [SimpleGraph.isHermitian_adjMatrix_real, SimpleGraph.srgEigNeg_two_zero_two] using
      srg_eigenvalues₀_last hG (by decide) (by decide)
  have hpsd := posSemidef_hoffmanShiftMatrix G hG.regular
  have hC : G.IsIndepSet (C : Set (Fin 4)) := fun _ hu _ hv huv hadj ↦
    (by decide : ∀ u ∈ ({0, 2} : Finset (Fin 4)), ∀ v ∈ ({0, 2} : Finset (Fin 4)),
      u ≠ v → ¬ G.Adj u v) _ hu _ hv huv hadj
  have hquad0 : (fun _ : C ↦ (1 : ℝ)) ⬝ᵥ
      (((hoffmanShiftMatrix G 2).submatrix (Subtype.val : C → Fin 4)
        (Subtype.val : C → Fin 4)) *ᵥ (fun _ : C ↦ (1 : ℝ))) = 0 := by
    rw [dotProduct_submatrix_hoffmanShiftMatrix_allOnes G 2 hC]
    have hlamN' : G.isHermitian_adjMatrix_real.eigenvalues₀
        ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -2 := hlamN
    have hC2 : C.card = 2 := by decide
    rw [hlamN', hC2, Fintype.card_fin]; norm_num
  have hind := cycleGraph_four_indepNum
  refine ⟨hG.regular, hlam1, hlamN, hpsd, hquad0, hC, hind, ?_⟩
  rw [hind, hlamN, Fintype.card_fin]; norm_num

/-- **Sharpness witness for the `1 ≤ k` division guard in Section 2**: on the edgeless graph
`⊥ : SimpleGraph (Fin 2)` (`k = 0`, `λ_n = 0`), the multiplicative Hoffman inequality
`α * (0 - λ_n) ≤ 2 * (-λ_n)` holds, whereas the unguarded divided expression evaluates to
`0 < 2 = α(⊥)`. -/
theorem edgeless_fin_two_hoffman_sharpness :
    let G : SimpleGraph (Fin 2) := ⊥
    G.IsRegularOfDegree 0 ∧
      G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by decide⟩ = 0 ∧
      (G.indepNum : ℝ) *
          ((0 : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by decide⟩) ≤
        (Fintype.card (Fin 2) : ℝ) *
          (-G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by decide⟩) ∧
      -(Fintype.card (Fin 2) : ℝ) *
          G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by decide⟩ /
          ((0 : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by decide⟩) <
        (G.indepNum : ℝ) := by
  intro G
  have hreg : G.IsRegularOfDegree 0 := fun v ↦ by simp [G]
  have hA0 : G.adjMatrix ℝ = 0 := by ext i j; simp [G, SimpleGraph.adjMatrix_apply]
  have hlamN : G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by decide⟩ = 0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    have h1 := congrFun (G.isHermitian_adjMatrix_real.eigenvalues_eq_zero_iff.mpr hA0)
      (e ⟨1, by decide⟩)
    simpa [Matrix.IsHermitian.eigenvalues, e] using h1
  have hmul : (G.indepNum : ℝ) *
        ((0 : ℝ) - G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by decide⟩) ≤
      (Fintype.card (Fin 2) : ℝ) *
        (-G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨1, by decide⟩) := by
    simpa using hoffman_ratio_mul_le G hreg
  have hind : G.indepNum = 2 := by
    have hle : G.indepNum ≤ 2 := by
      obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      rw [← hS.card_eq]
      exact S.card_le_univ.trans_eq (Fintype.card_fin 2)
    have hge : 2 ≤ G.indepNum := by
      have huniv : G.IsIndepSet ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by
        intro u _ v _ _; simp [G]
      simpa using huniv.card_le_indepNum
    exact le_antisymm hle hge
  refine ⟨hreg, hlamN, hmul, ?_⟩
  rw [hlamN, hind, Fintype.card_fin]; norm_num

end Section2Witnesses

/-! ### 2. Section 3 Witness: `cycleGraph 5` -/

section Section3Witness

/-- **Section 3 SRG witness on `cycleGraph 5`**: connects `srg_clique_coclique_mul_le`
(`2 * 2 ≤ 5`), `srg_indepNum_le_of_clique_coclique`, `srg_eigenvalue_identity`, and
`hoffman_chromaticNumber_of_regular` (`√5 ≤ 5 / 2 ≤ 3 = χ(C₅)`). -/
theorem cycleGraph_five_srg_hoffman_witness :
    let G := SimpleGraph.cycleGraph 5
    G.IsSRGWith 5 2 0 1 ∧ G.cliqueNum = 2 ∧ G.indepNum = 2 ∧ G.chromaticNumber = 3 ∧
      G.cliqueNum * G.indepNum ≤ 5 ∧
      (G.indepNum : ℝ) ≤ (5 : ℝ) / (1 - (2 : ℝ) / SimpleGraph.srgEigNeg 2 0 1) ∧
      ((2 : ℝ) - SimpleGraph.srgEigPos 2 0 1) * ((2 : ℝ) - SimpleGraph.srgEigNeg 2 0 1) =
        ((2 : ℝ) + SimpleGraph.srgEigPos 2 0 1 * SimpleGraph.srgEigNeg 2 0 1) * (5 : ℝ) ∧
      1 - (2 : ℝ) / SimpleGraph.srgEigNeg 2 0 1 ≤ (5 : ℝ) / (G.indepNum : ℝ) ∧
      (5 : ℝ) / (G.indepNum : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  intro G
  have hG := SimpleGraph.isSRGWith_cycleGraph_five
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_val : SimpleGraph.srgEigNeg 2 0 1 = (-1 - Real.sqrt 5) / 2 := by
    rw [SimpleGraph.srgEigNeg_def, SimpleGraph.srgDiscriminant_def]; norm_num
  have hdelsarte : 1 - (2 : ℝ) / SimpleGraph.srgEigNeg 2 0 1 = Real.sqrt 5 := by
    rw [hs_val]
    have hmul : (1 - Real.sqrt 5) * ((-1 - Real.sqrt 5) / 2) = 2 := by nlinarith [hsq5]
    linarith [eq_div_of_mul_eq (by linarith [h5_pos] : (-1 - Real.sqrt 5) / 2 ≠ 0) hmul]
  have hclique : G.cliqueNum = 2 := by
    have hle : G.cliqueNum ≤ 2 := by
      have hb := (delsarte_cliqueNum_le_of_isSRGWith hG (by decide) (by decide)).1
      push_cast at hb; rw [hdelsarte] at hb
      have hlt : G.cliqueNum < 3 := by exact_mod_cast hb.trans_lt hsqrt5
      omega
    have hge : 2 ≤ G.cliqueNum := by
      have hC : G.IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := fun _ hu _ hv huv ↦
        (by decide : ∀ u ∈ ({0, 1} : Finset (Fin 5)), ∀ v ∈ ({0, 1} : Finset (Fin 5)),
          u ≠ v → (SimpleGraph.cycleGraph 5).Adj u v) _ hu _ hv huv
      simpa using hC.card_le_cliqueNum
    exact le_antisymm hle hge
  have hind : G.indepNum = 2 := by
    have hle : G.indepNum ≤ 2 := by
      have hb' := srg_indepNum_le_hoffman_via_delsarte hG (by decide) (by decide)
      have hhoff : -(5 : ℝ) * SimpleGraph.srgEigNeg 2 0 1 /
          ((2 : ℝ) - SimpleGraph.srgEigNeg 2 0 1) = Real.sqrt 5 := by
        rw [hs_val]
        have hmul : Real.sqrt 5 * ((2 : ℝ) - (-1 - Real.sqrt 5) / 2) =
            -(5 : ℝ) * ((-1 - Real.sqrt 5) / 2) := by nlinarith [hsq5]
        exact (eq_div_of_mul_eq
          (by linarith [h5_pos] : (2 : ℝ) - (-1 - Real.sqrt 5) / 2 ≠ 0) hmul).symm
      push_cast at hb'; rw [hhoff] at hb'
      have hlt : G.indepNum < 3 := by exact_mod_cast hb'.trans_lt hsqrt5
      omega
    have hge : 2 ≤ G.indepNum := by
      have hC : G.IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) :=
        fun _ hu _ hv huv hadj ↦
          (by decide : ∀ u ∈ ({0, 2} : Finset (Fin 5)), ∀ v ∈ ({0, 2} : Finset (Fin 5)),
            u ≠ v → ¬ (SimpleGraph.cycleGraph 5).Adj u v) _ hu _ hv huv hadj
      simpa using hC.card_le_indepNum
    exact le_antisymm hle hge
  have hchi_le : G.chromaticNumber ≤ 3 := by
    let col : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]
    exact SimpleGraph.Colorable.chromaticNumber_le ⟨col, fun {u v} hadj ↦
      (by decide : ∀ u v : Fin 5, (SimpleGraph.cycleGraph 5).Adj u v → col u ≠ col v) u v hadj⟩
  have hchi_ge : (3 : ℕ∞) ≤ G.chromaticNumber := by
    have hcol := (hoffman_chromaticNumber_of_regular hG.regular (by decide)).2.2
    rw [Fintype.card_fin, hind] at hcol
    have htoNat : 3 ≤ G.chromaticNumber.toNat := by
      exact_mod_cast (show (2 : ℝ) < G.chromaticNumber.toNat by linarith)
    rw [← ENat.natCast_toNat (ne_top_of_le_ne_top (by decide : (3 : ℕ∞) ≠ ⊤) hchi_le)]
    exact_mod_cast htoNat
  have hchi : G.chromaticNumber = 3 := le_antisymm hchi_le hchi_ge
  have hlamN : ((G.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
      ⟨Fintype.card (Fin 5) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ =
      SimpleGraph.srgEigNeg 2 0 1 := srg_eigenvalues₀_last hG (by decide) (by decide)
  obtain ⟨_, hrat, hcol⟩ := hoffman_chromaticNumber_of_regular hG.regular (by decide)
  rw [hlamN, Fintype.card_fin] at hrat; rw [Fintype.card_fin] at hcol
  exact ⟨hG, hclique, hind, hchi, srg_clique_coclique_mul_le hG (by decide) (by decide),
    (srg_indepNum_le_of_clique_coclique hG (by decide) (by decide)).2,
    (srg_eigenvalue_identity hG (by decide) (by decide)).1, hrat, hcol⟩

end Section3Witness

/-! ### 3. Section 4 Witnesses: Non-Regular Equality on `K_{2,3}` and `cycleGraph 4` -/

section Section4Witnesses

/-- File-local decidable adjacency instance for `completeBipartiteGraph (Fin 2) (Fin 3)`. -/
local instance instDecidableRelCompleteBipartiteTwoThreeAdj :
    DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := fun u v ↦
  inferInstanceAs
    (Decidable (u.isLeft = true ∧ v.isRight = true ∨ u.isRight = true ∧ v.isLeft = true))

private lemma inner_toLp_sum_fin_two_three (f g : Fin 2 ⊕ Fin 3 → ℝ) :
    ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫_ℝ =
      f (Sum.inl 0) * g (Sum.inl 0) + f (Sum.inl 1) * g (Sum.inl 1) +
        f (Sum.inr 0) * g (Sum.inr 0) + f (Sum.inr 1) * g (Sum.inr 1) +
        f (Sum.inr 2) * g (Sum.inr 2) := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring

private lemma completeBipartiteTwoThree_mulVec (f : Fin 2 ⊕ Fin 3 → ℝ) (v : Fin 2 ⊕ Fin 3) :
    ((completeBipartiteGraph (Fin 2) (Fin 3)).adjMatrix ℝ *ᵥ f) v =
      match v with
      | Sum.inl _ => f (Sum.inr 0) + f (Sum.inr 1) + f (Sum.inr 2)
      | Sum.inr _ => f (Sum.inl 0) + f (Sum.inl 1) := by
  rcases v with v | v <;> fin_cases v <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_three, SimpleGraph.adjMatrix_apply]

private lemma completeBipartiteTwoThree_eigenvalues :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    hA.eigenvalues₀ ⟨0, by decide⟩ = Real.sqrt 6 ∧
      hA.eigenvalues₀ ⟨4, by decide⟩ = -Real.sqrt 6 := by
  intro G hA
  let s2 : ℝ := Real.sqrt 2
  let s6 : ℝ := Real.sqrt 6
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_ne : s6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let Bfn : Fin 5 → Fin 2 ⊕ Fin 3 → ℝ := fun i v ↦ match i, v with
    | 0, Sum.inl _ => 1 / 2
    | 0, Sum.inr _ => 1 / s6
    | 1, Sum.inl 0 => 1 / s2
    | 1, Sum.inl 1 => -1 / s2
    | 1, Sum.inr _ => 0
    | 2, Sum.inl _ => 0
    | 2, Sum.inr 0 => 1 / s2
    | 2, Sum.inr 1 => -1 / s2
    | 2, Sum.inr 2 => 0
    | 3, Sum.inl _ => 0
    | 3, Sum.inr 0 => 1 / s6
    | 3, Sum.inr 1 => 1 / s6
    | 3, Sum.inr 2 => -2 / s6
    | 4, Sum.inl _ => 1 / 2
    | 4, Sum.inr _ => -1 / s6
  let fc : Fin (Fintype.card (Fin 2 ⊕ Fin 3)) ≃ Fin 5 := finCongr (by simp)
  let Bvec : Fin (Fintype.card (Fin 2 ⊕ Fin 3)) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 3) :=
    fun i ↦ WithLp.toLp 2 (Bfn (fc i))
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp [Bvec]
    rw [inner_toLp_sum_fin_two_three]
    by_cases hij : i = j
    · have hij' : fc i = fc j := congrArg fc hij
      simp only [hij, ↓reduceIte]
      generalize fc i = i' at hij'; generalize fc j = j' at hij'
      subst hij'
      fin_cases i' <;> dsimp [Bfn] <;> field_simp [hs2_ne, hs6_ne] <;> nlinarith [hs2, hs6]
    · have hij' : fc i ≠ fc j := fc.injective.ne hij
      simp only [hij, ↓reduceIte]
      generalize fc i = i' at hij'; generalize fc j = j' at hij'
      fin_cases i' <;> fin_cases j' <;> dsimp [Bfn]
      all_goals first
        | exact absurd rfl hij'
        | (norm_num; done)
        | (norm_num; field_simp [hs2_ne, hs6_ne]; nlinarith [hs2, hs6])
  let B : OrthonormalBasis (Fin (Fintype.card (Fin 2 ⊕ Fin 3))) ℝ
      (EuclideanSpace ℝ (Fin 2 ⊕ Fin 3)) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let lam5 : Fin 5 → ℝ := ![s6, 0, 0, 0, -s6]
  let lam : Fin (Fintype.card (Fin 2 ⊕ Fin 3)) → ℝ := fun i ↦ lam5 (fc i)
  have hlam : Antitone lam := fun i j hij ↦ by
    have hij' : fc i ≤ fc j := hij
    have hs6_nn : 0 ≤ s6 := Real.sqrt_nonneg _
    dsimp [lam]
    generalize fc i = i' at hij'; generalize fc j = j' at hij'
    fin_cases i' <;> fin_cases j' <;> dsimp [lam5] <;>
      first | exact le_rfl | exact absurd hij' (by decide) | linarith
  have hBeig : ∀ i : Fin (Fintype.card (Fin 2 ⊕ Fin 3)),
      G.adjMatrix ℝ *ᵥ ⇑(B i) = lam i • ⇑(B i) := fun i ↦ by
    dsimp [B]; rw [OrthonormalBasis.coe_mk]
    ext v
    change (G.adjMatrix ℝ *ᵥ Bfn (fc i)) v = lam5 (fc i) * Bfn (fc i) v
    rw [completeBipartiteTwoThree_mulVec]
    generalize fc i = i'
    rcases v with v | v <;> fin_cases v <;> fin_cases i' <;>
      dsimp [Bfn, lam5] <;> norm_num <;>
      field_simp [hs2_ne, hs6_ne] <;> nlinarith [hs2, hs6]
  have heig := eigenvalues₀_eq_of_orthonormalBasis hA B lam hlam hBeig
  have hlam0 : lam ⟨0, by decide⟩ = s6 := by simp [lam, lam5, fc]
  have hlam4 : lam ⟨4, by decide⟩ = -s6 := by simp [lam, lam5, fc]
  exact ⟨heig ▸ hlam0, heig ▸ hlam4⟩

/-- **Non-regular equality witness for Haemers's ratio bound (`K_{2,3}`)**:
`completeBipartiteGraph (Fin 2) (Fin 3)` is non-regular (`deg(inl 0) = 3 ≠ 2 = deg(inr 0)`),
has `δ = 2`, `λ₁ = √6`, `λ₅ = -√6`, and its independent set `C = {inr 0, inr 1, inr 2}` attains
Haemers's bound `3 = 5 * 6 / (2^2 + 6)`, forcing `(C, Cᶜ)` to be adjacency-equitable by
`haemers_ratio_bound_eq_equitable`. -/
theorem completeBipartiteTwoThree_haemers_equality :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    let C : Finset (Fin 2 ⊕ Fin 3) := {Sum.inr 0, Sum.inr 1, Sum.inr 2}
    let π : Fin 2 ⊕ Fin 3 → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, by decide⟩
    let lamN := hA.eigenvalues₀ ⟨4, by decide⟩
    G ≠ ⊥ ∧ ¬ (∃ k, G.IsRegularOfDegree k) ∧ G.minDegree = 2 ∧
      lam₁ = Real.sqrt 6 ∧ lamN = -Real.sqrt 6 ∧
      G.IsIndepSet (C : Set (Fin 2 ⊕ Fin 3)) ∧ G.indepNum = 3 ∧
      (C.card : ℝ) = (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) * (-lam₁ * lamN) /
        ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) ∧
      Matrix.IsEquitablePartition π (Matrix.quotientMatrix π (G.adjMatrix ℝ)) (G.adjMatrix ℝ) ∧
      (∀ u ∈ C, (G.neighborFinset u ∩ C).card = 0 ∧
        (G.neighborFinset u ∩ Cᶜ).card = 2 ∧ G.degree u = 2) ∧
      (∀ v ∉ C, (G.neighborFinset v ∩ C).card = 3 ∧ (G.neighborFinset v ∩ Cᶜ).card = 0) := by
  intro G C π hA lam₁ lamN
  have hne : G ≠ ⊥ := fun h0 ↦ by
    have hadj : G.Adj (Sum.inl 0) (Sum.inr 0) := by simp [G]
    rw [h0] at hadj; exact hadj
  have hnot_reg : ¬ ∃ k, G.IsRegularOfDegree k := by
    rintro ⟨k, hk⟩
    have h0 : G.degree (Sum.inl 0) = 3 := by decide
    have h2 : G.degree (Sum.inr 0) = 2 := by decide
    have := hk (Sum.inl 0); have := hk (Sum.inr 0); omega
  have hmin : G.minDegree = 2 :=
    le_antisymm ((G.minDegree_le_degree (Sum.inr 0)).trans (by decide))
      (G.le_minDegree_of_forall_le_degree 2 fun v ↦ by
        rcases v with v | v <;> fin_cases v <;> decide)
  obtain ⟨hlam1, hlamN⟩ := completeBipartiteTwoThree_eigenvalues
  have hC : G.IsIndepSet (C : Set (Fin 2 ⊕ Fin 3)) := fun _ hu _ hv huv hadj ↦
    (by decide : ∀ u ∈ ({Sum.inr 0, Sum.inr 1, Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3)),
      ∀ v ∈ ({Sum.inr 0, Sum.inr 1, Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3)),
      u ≠ v → ¬ G.Adj u v) _ hu _ hv huv hadj
  have hC3 : C.card = 3 := by decide
  have hcard5 : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by simp
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hlam1' : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = Real.sqrt 6 := hlam1
  have hlast : (⟨Fintype.card (Fin 2 ⊕ Fin 3) - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card (Fin 2 ⊕ Fin 3))) =
      ⟨4, by decide⟩ := Fin.ext (by simp)
  have hlamN' : hA.eigenvalues₀
      ⟨Fintype.card (Fin 2 ⊕ Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      -Real.sqrt 6 := by rw [hlast]; exact hlamN
  have heq : (C.card : ℝ) = (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) * (-lam₁ * lamN) /
      ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) := by
    rw [hC3, hcard5, hmin]
    change (3 : ℝ) = 5 * (-hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
      hA.eigenvalues₀ ⟨Fintype.card (Fin 2 ⊕ Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
        ((2 : ℝ) ^ 2 - hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          hA.eigenvalues₀
            ⟨Fintype.card (Fin 2 ⊕ Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    rw [hlam1', hlamN']
    have hprod : -(Real.sqrt 6) * -(Real.sqrt 6) = 6 := by linarith [hsq6]
    have hprod2 : Real.sqrt 6 * -(Real.sqrt 6) = -6 := by linarith [hsq6]
    rw [hprod, hprod2]; norm_num
  have hind : G.indepNum = 3 := le_antisymm (by
    have hbd := (haemers_ratio_bound hne).2.2.2
    have hbd' : (G.indepNum : ℝ) ≤ (C.card : ℝ) := hbd.trans_eq heq.symm
    rw [hC3] at hbd'
    exact_mod_cast hbd') (by simpa [hC3] using hC.card_le_indepNum)
  obtain ⟨_, _, _, _, _, heqPart, _, _⟩ := haemers_ratio_bound_eq_equitable hne hC heq
  have hin : ∀ u ∈ C, (G.neighborFinset u ∩ C).card = 0 ∧
      (G.neighborFinset u ∩ Cᶜ).card = 2 ∧ G.degree u = 2 := by decide
  have hout : ∀ v ∉ C, (G.neighborFinset v ∩ C).card = 3 ∧
      (G.neighborFinset v ∩ Cᶜ).card = 0 := by decide
  exact ⟨hne, hnot_reg, hmin, hlam1, hlamN, hC, hind, heq, heqPart, hin, hout⟩

/-- **Section 4 regular applications witness on `cycleGraph 4`**: exercises
`hoffman_eq_neighbors_of_regular`, `regular_induced_subgraph_interlacing` on an edge `{0, 1}`
(`m = 2`, `ℓ = 1`), `regular_induced_subgraph_clique_bound`, `godsil_newman_regular_eq_hoffman`,
and `godsil_newman_eq_regular_adjEquitable`. -/
theorem cycleGraph_four_section4_witness :
    let G := SimpleGraph.cycleGraph 4
    let C : Finset (Fin 4) := {0, 2}
    let S : Finset (Fin 4) := {0, 1}
    let π : Fin 4 → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₂ := hA.eigenvalues₀ ⟨1, by decide⟩
    let lamN := hA.eigenvalues₀ ⟨3, by decide⟩
    (∀ v ∉ C, ((G.neighborFinset v ∩ C).card : ℝ) = 2 ∧
      ((G.neighborFinset v ∩ Cᶜ).card : ℝ) = 0) ∧
      G.inducedAverageDegree S = 1 ∧
      lamN ≤ ((4 : ℝ) * G.inducedAverageDegree S - (2 : ℝ) * 2) / ((4 : ℝ) - 2) ∧
      ((4 : ℝ) * G.inducedAverageDegree S - (2 : ℝ) * 2) / ((4 : ℝ) - 2) ≤ lam₂ ∧
      G.cliqueNum = 2 ∧
      (G.cliqueNum : ℝ) = (Fintype.card (Fin 4) : ℝ) * (lam₂ + 1) /
        (lam₂ + (Fintype.card (Fin 4) : ℝ) - 2) ∧
      G.maxLapEigenvalue = 4 ∧
      (C.card : ℝ) = (Fintype.card (Fin 4) : ℝ) * (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue) ∧
      Matrix.IsEquitablePartition π (Matrix.quotientMatrix π (G.adjMatrix ℝ))
        (G.adjMatrix ℝ) := by
  intro G C S π hA lam₂ lamN
  have hG := isSRGWith_cycleGraph_four
  have hlam₂ : lam₂ = 0 := by
    simpa [lam₂, hA, SimpleGraph.srgEigPos_two_zero_two] using
      srg_eigenvalues₀_one hG (by decide) (by decide)
  have hlamN : lamN = -2 := by
    simpa [lamN, hA, SimpleGraph.srgEigNeg_two_zero_two] using
      srg_eigenvalues₀_last hG (by decide) (by decide)
  have hlamN_card : hA.eigenvalues₀
      ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -2 := hlamN
  have hC : G.IsIndepSet (C : Set (Fin 4)) := fun _ hu _ hv huv hadj ↦
    (by decide : ∀ u ∈ ({0, 2} : Finset (Fin 4)), ∀ v ∈ ({0, 2} : Finset (Fin 4)),
      u ≠ v → ¬ G.Adj u v) _ hu _ hv huv hadj
  have hC2 : C.card = 2 := by decide
  have heqH : (C.card : ℝ) = -(Fintype.card (Fin 4) : ℝ) * lamN / ((2 : ℝ) - lamN) := by
    rw [hC2, hlamN, Fintype.card_fin]; norm_num
  have hnbr := hoffman_eq_neighbors_of_regular hG.regular (by decide) hC heqH
  dsimp only at hnbr
  rw [hlamN_card] at hnbr
  have hell : G.inducedAverageDegree S = 1 := by
    rw [SimpleGraph.inducedAverageDegree_def]
    have hs : ∑ v ∈ S, (#(S.filter (G.Adj v)) : ℝ) = 2 := by
      rw [show S = ({0, 1} : Finset (Fin 4)) from rfl,
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
      have h0 : #(S.filter (G.Adj 0)) = 1 := by decide
      have h1 : #(S.filter (G.Adj 1)) = 1 := by decide
      rw [h0, h1]; norm_num
    have hS2 : #S = 2 := by decide
    rw [hs, hS2]; norm_num
  obtain ⟨hlo, hup⟩ := regular_induced_subgraph_interlacing hG.regular
    (by decide : S.Nonempty) (by decide : S ≠ Finset.univ)
  have hS2 : S.card = 2 := by decide
  have hn4 : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
  rw [hn4, hS2] at hlo hup
  have hlo' : lamN ≤ ((4 : ℝ) * G.inducedAverageDegree S - (2 : ℝ) * 2) / ((4 : ℝ) - 2) := by
    refine le_trans (le_of_eq rfl) (by simpa [Nat.cast_ofNat] using hlo)
  have hup' : ((4 : ℝ) * G.inducedAverageDegree S - (2 : ℝ) * 2) / ((4 : ℝ) - 2) ≤ lam₂ := by
    refine le_trans (by simpa [Nat.cast_ofNat] using hup) (le_of_eq rfl)
  obtain ⟨_, _, _, hcl_ub, _⟩ :=
    regular_induced_subgraph_clique_bound hG.regular (by decide : 2 + 1 < Fintype.card (Fin 4))
  rw [hn4] at hcl_ub
  have hclique : G.cliqueNum = 2 := by
    have hle : G.cliqueNum ≤ 2 := by
      have h0 : hA.eigenvalues₀ ⟨1, by simp⟩ = 0 := hlam₂
      rw [h0] at hcl_ub
      norm_num at hcl_ub
      exact_mod_cast hcl_ub
    have hge : 2 ≤ G.cliqueNum := by
      have hK : G.IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := fun _ hu _ hv huv ↦
        (by decide : ∀ u ∈ ({0, 1} : Finset (Fin 4)), ∀ v ∈ ({0, 1} : Finset (Fin 4)),
          u ≠ v → G.Adj u v) _ hu _ hv huv
      simpa using hK.card_le_cliqueNum
    exact le_antisymm hle hge
  obtain ⟨_, hφ, hgn_eq⟩ := godsil_newman_regular_eq_hoffman hG.regular (by decide)
  have hφ4 : G.maxLapEigenvalue = 4 := by rw [hφ, hlamN_card]; norm_num
  have heqGN : (C.card : ℝ) = (Fintype.card (Fin 4) : ℝ) *
      (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue) := by
    have hlamN_eq : hA.eigenvalues₀
        ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = lamN := rfl
    rw [hgn_eq, hlamN_eq]; exact heqH
  obtain ⟨heqPart, _⟩ := godsil_newman_eq_regular_adjEquitable hG.regular (by decide) hC heqGN
  refine ⟨fun v hv ↦ ?_, hell, hlo', hup', hclique, ?_, hφ4, heqGN, heqPart⟩
  · simpa [show -(-2 : ℝ) = 2 by norm_num, show (2 : ℝ) + (-2 : ℝ) = 0 by norm_num] using
      hnbr v hv
  · rw [hclique, hn4, hlam₂]; norm_num

end Section4Witnesses

end Papers.arxiv_2102_05529
