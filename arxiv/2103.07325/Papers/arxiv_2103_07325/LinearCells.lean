module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07325.Defs
public import Papers.arxiv_2103_07325.SlicePercolation

import Papers.arxiv_2103_07325.ExplorationDomination

/-!
# Linear-Sized Cells and Neighboring-Cell Properties in `piBoxProd`

Formalization of Section 4.1 (`main.tex` lines 333–403) of
Lyuben Lichev, *The giant component after percolation of product graphs* (`arXiv:2103.07325v3`),
proved under standard Lean axioms: Chernoff lower tails, Lemma 4.3,
Property $P_p$ & Lemma 4.4, and Property $\overline{P}_p$ & Corollary 4.5.
-/

public section

namespace Papers.arxiv_2103_07325

open SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Finset ENNReal unitInterval

/-! ### 1. Independent-Event Chernoff Lower-Tail Helpers and Measure Splitting -/

section ChernoffAndSplitting

private lemma discreteMeasurableSpace_pi_bool (α : Type*) [Finite α] :
    DiscreteMeasurableSpace (α → Bool) :=
  ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩

private lemma bondMeasure_real_splitSet {W : Type*} [Finite W] (H : SimpleGraph W)
    (p : unitInterval) (S : Set H.edgeSet) (Ev : Set (H.edgeSet → Bool)) :
    (H.bondMeasure p).real Ev =
      ∫ η : S → Bool, (bernoulliHomMeasure (Sᶜ : Set H.edgeSet) p).real
        {ω' | (splitSetMeasurableEquiv S).symm (η, ω') ∈ Ev} ∂bernoulliHomMeasure S p := by
  classical
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet; have _ := discreteMeasurableSpace_pi_bool S
  let eqv := splitSetMeasurableEquiv S
  have hmp := (measurePreserving_splitSetMeasurableEquiv (fun _ : H.edgeSet ↦ p) S).symm
  rw [H.bondMeasure_def, bernoulliHomMeasure_def, ← hmp.map_eq,
    map_measureReal_apply eqv.symm.measurable .of_discrete, measureReal_def,
    Measure.prod_apply (eqv.symm.measurable .of_discrete)]
  simp_rw [show ∀ η : S → Bool, (bernoulliProdMeasure fun _ : (Sᶜ : Set H.edgeSet) ↦ p)
      (Prod.mk η ⁻¹' (eqv.symm ⁻¹' Ev)) = ENNReal.ofReal ((bernoulliHomMeasure
        (Sᶜ : Set H.edgeSet) p).real {ω' | eqv.symm (η, ω') ∈ Ev}) from fun η ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), bernoulliHomMeasure_def]; rfl]
  rw [← bernoulliHomMeasure_def S p, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma bondMeasure_real_eq_of_eqOn_splitSet {W : Type*} [Finite W] (H : SimpleGraph W)
    (p : unitInterval) (E : Set H.edgeSet) (Ev : Set (H.edgeSet → Bool))
    (hEv : ∀ ω₁ ω₂, (∀ e ∈ E, ω₁ e = ω₂ e) → (ω₁ ∈ Ev ↔ ω₂ ∈ Ev)) :
    (bernoulliHomMeasure E p).real
        {η : E → Bool | (splitSetMeasurableEquiv E).symm (η, fun _ ↦ false) ∈ Ev} =
      (H.bondMeasure p).real Ev := by
  rw [bondMeasure_real_splitSet H p E Ev]
  let G_E : Set (E → Bool) := {η | (splitSetMeasurableEquiv E).symm (η, fun _ ↦ false) ∈ Ev}
  have _ := discreteMeasurableSpace_pi_bool E
  refine ((integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)).trans
    (integral_indicator_one .of_discrete)).symm
  simp_rw [show ∀ ω' : (Eᶜ : Set H.edgeSet) → Bool,
      (splitSetMeasurableEquiv E).symm (η, ω') ∈ Ev ↔ η ∈ G_E from fun ω' ↦ hEv _ _ fun e he ↦ by
    rw [splitSetMeasurableEquiv_symm_apply_of_mem E (η, ω') he,
      splitSetMeasurableEquiv_symm_apply_of_mem E (η, fun _ ↦ false) he]]
  by_cases hη : η ∈ G_E
  · rw [Set.indicator_of_mem hη]; simp [hη, Set.ofPred_true]
  · rw [Set.indicator_of_notMem hη]; simp [hη, Set.ofPred_false]

private lemma measureReal_preimage_symm_eq_of_subset_compl {W : Type*} [Finite W]
    (H : SimpleGraph W) (p : unitInterval) (E S : Set H.edgeSet) (hSE : S ⊆ Eᶜ)
    (Ev : Set (H.edgeSet → Bool))
    (hEv : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → (ω₁ ∈ Ev ↔ ω₂ ∈ Ev)) (η : E → Bool) :
    (bernoulliHomMeasure (Eᶜ : Set H.edgeSet) p).real
        {ω' | (splitSetMeasurableEquiv E).symm (η, ω') ∈ Ev} = (H.bondMeasure p).real Ev := by
  have hsp := bondMeasure_real_splitSet H p E Ev
  simp_rw [show ∀ η' : E → Bool, {ω' : (Eᶜ : Set H.edgeSet) → Bool |
      (splitSetMeasurableEquiv E).symm (η', ω') ∈ Ev} = {ω' | (splitSetMeasurableEquiv E).symm
        (η, ω') ∈ Ev} from fun η' ↦ Set.ext fun ω' ↦ hEv _ _ fun e he ↦ by
      rw [splitSetMeasurableEquiv_symm_apply_of_notMem E (η', ω') (hSE he),
        splitSetMeasurableEquiv_symm_apply_of_notMem E (η, ω') (hSE he)],
    integral_const, probReal_univ, one_smul] at hsp
  exact hsp.symm

/-- Multiplicative Chernoff lower-tail bound for sums of indicator events with marginal `≥ q`. -/
theorem iIndepFun_measureReal_sum_indicator_le_exp {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {A : ι → Set Ω} (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (h_indep : iIndepFun (fun i ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω) P)
    {q : ℝ} (hA : ∀ i ∈ s, q ≤ P.real (A i)) :
    P.real {ω | ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ≤
        (1 / 2 : ℝ) * (q * (s.card : ℝ))} ≤ Real.exp (-q * (s.card : ℝ) / 8) := by
  have _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hch := h_indep.measureReal_sum_le_one_sub_mul_le_exp (s := s) (δ := 1 / 2)
    (fun i hi ↦ (measurable_const.indicator (hAm i hi)).aemeasurable)
    (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ A i <;> simp [hω])
    (by norm_num)
  have hsum : q * (s.card : ℝ) ≤ ∑ i ∈ s, P[fun ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω] :=
    (by simp [mul_comm] : q * (s.card : ℝ) = ∑ _i ∈ s, q).trans_le ((Finset.sum_le_sum hA).trans_eq
      (Finset.sum_congr rfl fun i hi ↦ (integral_indicator_one (hAm i hi)).symm))
  exact (measureReal_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith only [hω, hsum]).trans
      (hch.trans (Real.exp_le_exp.mpr (by linarith only [hsum])))

/-- Complement form of `iIndepFun_measureReal_sum_indicator_le_exp` at `(1 / 2) * q * |s|`. -/
theorem one_sub_exp_le_measureReal_gt_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {A : ι → Set Ω} (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (h_indep : iIndepFun (fun i ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω) P)
    {q : ℝ} (hA : ∀ i ∈ s, q ≤ P.real (A i)) :
    1 - Real.exp (-q * (s.card : ℝ) / 8) ≤
      P.real {ω | (1 / 2 : ℝ) * (q * (s.card : ℝ)) <
        ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω} := by
  have _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hle := iIndepFun_measureReal_sum_indicator_le_exp s hAm h_indep hA
  rw [show {ω | ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ≤ (1 / 2 : ℝ) * (q * (s.card : ℝ))} =
      ({ω | (1 / 2 : ℝ) * (q * (s.card : ℝ)) <
        ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω})ᶜ from
    Set.ext fun _ ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt],
    measureReal_compl (measurableSet_lt measurable_const (Finset.measurable_sum s fun i hi ↦
      measurable_const.indicator (hAm i hi))), probReal_univ] at hle
  linarith only [hle]

end ChernoffAndSplitting

/-! ### 2. Lemma 4.3: Local Linear-Size Survival -/

section Lemma43

/-- Survival probability constant $c_1(\varepsilon) = \varepsilon / 16$ (`main.tex` line 349). -/
@[nolint defsWithUnderscore]
noncomputable def aksLem1Const (ε : ℝ) : ℝ := ε / 16
theorem aksLem1Const_def (ε : ℝ) : aksLem1Const ε = ε / 16 := by rfl
theorem aksLem1Const_pos {ε : ℝ} (hε : 0 < ε) : 0 < aksLem1Const ε := by
  rw [aksLem1Const_def]; positivity

private lemma averageDegree_piBoxProd_fintype_ge_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) : (Fintype.card ι : ℝ) ≤ (piBoxProd G).averageDegree := by
  have _ : ∀ j, Nonempty (V j) := fun j ↦ (hconn j).nonempty; rw [averageDegree_piBoxProd G]
  exact (by simp : (Fintype.card ι : ℝ) = ∑ _j : ι, (1 : ℝ)).trans_le (Finset.sum_le_sum fun j _ ↦
    one_le_averageDegree_of_connected_of_edgeSet_nonempty (hconn j) (hedge j))

/-- **Fintype-indexed Lemma 4.3**: on `piBoxProd G` over `ι` with
`⌈8 / ε⌉₊ ≤ Fintype.card ι`, connected nonempty-edge factors of max degree `≤ C`, `0 < ε < 1/10`,
`(1 + 7ε/8) / d̄ ≤ p`, and `(1 - ε/4) d̄ ≤ deg(v)`, `v`'s open cluster has size `≥ ε d̄ / (4 C)`
with probability `≥ aksLem1Const ε`. -/
theorem bondMeasure_real_ncard_bondCluster_ge_aksLem1_fintype
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hcard : ⌈8 / ε⌉₊ ≤ Fintype.card ι) (p : unitInterval)
    (hp : (1 + 7 * ε / 8) / (piBoxProd G).averageDegree ≤ (p : ℝ)) (v : ∀ j, V j)
    (hv : (1 - ε / 4) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ)) :
    aksLem1Const ε ≤ ((piBoxProd G).bondMeasure p).real
      {ω | ε * (piBoxProd G).averageDegree / (4 * (C : ℝ)) ≤
        (((piBoxProd G).bondCluster ω v).ncard : ℝ)} := by
  have _ : Nonempty ι :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) hcard)
  have hC1 : 1 ≤ C := (one_le_maxDegree_of_edgeSet_nonempty
    (hedge (Classical.arbitrary ι))).trans (hmax _)
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  set dbar : ℝ := (piBoxProd G).averageDegree
  have hdbar_ge : 8 / ε ≤ dbar := (Nat.le_ceil _).trans ((Nat.cast_le.mpr hcard).trans
    (averageDegree_piBoxProd_fintype_ge_card G hconn hedge))
  have hdbar_pos : 0 < dbar := lt_of_lt_of_le (by positivity) hdbar_ge
  have hεd_ge : 8 ≤ ε * dbar :=
    (show (8 : ℝ) = ε * (8 / ε) by field_simp [hε0.ne']).trans_le
      (mul_le_mul_of_nonneg_left hdbar_ge hε0.le)
  let M : ℕ := ⌈ε * dbar / (4 * (C : ℝ))⌉₊; have hM1 : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_sub : ((M - 1 : ℕ) : ℝ) < ε * dbar / (4 * (C : ℝ)) := by
    rw [Nat.cast_sub hM1, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε * dbar / (4 * (C : ℝ)) by positivity)]
  let D' : ℕ := ⌊(1 - ε / 2) * dbar⌋₊
  have hD'_le : (D' : ℝ) ≤ (1 - ε / 2) * dbar :=
    Nat.floor_le (mul_nonneg (by linarith only [hε1]) hdbar_pos.le)
  have hD'_gt : (1 - 5 * ε / 8) * dbar < (D' : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((1 - ε / 2) * dbar), hεd_ge]
  have hdeg (u : ∀ j, V j) (_ : (piBoxProd G).Reachable v u) (hdu : (piBoxProd G).dist v u < M) :
      D' + (M - 1) ≤ ((piBoxProd G).neighborSet u).ncard := by
    have hvu : ((piBoxProd G).degree v : ℝ) - ((piBoxProd G).degree u : ℝ) ≤
        ((C - 1 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) := (le_abs_self _).trans
      ((abs_degree_piBoxProd_sub_le_sub_one_mul_dist G hconn hedge hmax v u).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega :
          (piBoxProd G).dist v u ≤ M - 1)) (Nat.cast_nonneg _)))
    rw [Nat.cast_sub hC1, Nat.cast_one] at hvu
    have hCM : (C : ℝ) * ((M - 1 : ℕ) : ℝ) < ε * dbar / 4 :=
      (mul_lt_mul_of_pos_left hM_sub hC_pos).trans_eq (by field_simp [hC_pos.ne'])
    have hlt : ((D' + (M - 1) : ℕ) : ℝ) < ((piBoxProd G).degree u : ℝ) := by
      rw [Nat.cast_add]; linarith only [hv, hvu, hD'_le, hCM, Nat.cast_nonneg (α := ℝ) (M - 1)]
    simpa only [← SimpleGraph.ncard_neighborSet] using
      (by exact_mod_cast hlt.le : D' + (M - 1) ≤ (piBoxProd G).degree u)
  have hpD_ge : 1 + ε / 8 ≤ (p : ℝ) * (D' : ℝ) := by
    have h1 := mul_le_mul hp hD'_gt.le (mul_nonneg (by linarith only [hε1]) hdbar_pos.le)
      (unitInterval.nonneg p)
    have h2 : (1 + 7 * ε / 8) / dbar * ((1 - 5 * ε / 8) * dbar) =
        1 + ε / 4 - 35 * ε ^ 2 / 64 := by field_simp [hdbar_pos.ne']; ring
    linarith only [h1, h2, (by nlinarith only [hε0, hε1] : 35 * ε ^ 2 / 64 ≤ ε / 8)]
  classical
  have hsurv := bondMeasure_real_ncard_bondCluster_ge_gwSurvivalProb (piBoxProd G) p
    (fun u hr hd ↦ by simpa only [← SimpleGraph.ncard_neighborSet] using hdeg u hr hd)
    (by linarith only [hε0, hpD_ge])
  have hc1_le : aksLem1Const ε ≤ 1 - ((p : ℝ) * (D' : ℝ))⁻¹ := by
    rw [aksLem1Const_def]
    have hsub : ε / 16 ≤ 1 - (1 + ε / 8)⁻¹ := by
      rw [le_sub_comm, ← one_div, show 1 - ε / 16 = (16 - ε) / 16 by ring,
        div_le_div_iff₀ (by linarith only [hε0]) (by norm_num)]
      nlinarith only [hε0, hε1]
    linarith only [hsub, inv_anti₀ (by linarith only [hε0]) hpD_ge]
  rw [← show {ω : (piBoxProd G).edgeSet → Bool | M ≤ ((piBoxProd G).bondCluster ω v).ncard} =
      {ω | ε * dbar / (4 * (C : ℝ)) ≤ (((piBoxProd G).bondCluster ω v).ncard : ℝ)} from
    Set.ext fun _ ↦ Nat.ceil_le]
  exact hc1_le.trans (hsurv.1.trans hsurv.2)

/-- **Lemma 4.3 (`main.tex` lines 335–337)** over `Fin n`. -/
theorem bondMeasure_real_ncard_bondCluster_ge_aksLem1 (C : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 10) :
    ∃ c₁ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
        (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
        (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
        ∀ (p : unitInterval), (1 + 7 * ε / 8) / (piBoxProd G).averageDegree ≤ (p : ℝ) →
        ∀ (v : ∀ j, V j), (1 - ε / 4) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
          c₁ ≤ ((piBoxProd G).bondMeasure p).real
            {ω | ε * (piBoxProd G).averageDegree / (4 * (C : ℝ)) ≤
              (((piBoxProd G).bondCluster ω v).ncard : ℝ)} :=
  ⟨aksLem1Const ε, aksLem1Const_pos hε0, ⌈8 / ε⌉₊,
    fun _ hn _ _ _ G _ hconn hedge hmax p hp v hv ↦
      bondMeasure_real_ncard_bondCluster_ge_aksLem1_fintype G hconn hedge hmax hε0 hε1
        (by simpa [Fintype.card_fin] using hn) p hp v hv⟩

end Lemma43

/-! ### 3. Property $P_p$, Slice-Range Cells, and Lemma 4.4 -/

section PropertyPpAndLemma44

/-- Property $P_p$ (`main.tex` lines 352–356): `v` has `≥ c₁ ε n / (64 C)` pairwise disjoint
connected cells in `(piBoxProd G).bondOpenGraph ω`, each of order `≥ ε n / (8 C)`. -/
@[nolint defsWithUnderscore]
def HasPropertyPp {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (C : ℕ) (ε c₁ : ℝ) (ω : (piBoxProd G).edgeSet → Bool) (v : ∀ j, V j) : Prop :=
  ∃ k : ℕ, c₁ * ε * (n : ℝ) / (64 * (C : ℝ)) ≤ (k : ℝ) ∧
    ∃ cell : Fin k → Set (∀ j, V j),
      (∀ i, (((piBoxProd G).bondOpenGraph ω).induce (cell i)).Connected) ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint cell ∧
      (∀ i, ∃ u ∈ cell i, (piBoxProd G).Adj v u) ∧
      (∀ i, ε * (n : ℝ) / (8 * (C : ℝ)) ≤ ((cell i).ncard : ℝ))

theorem HasPropertyPp_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (C : ℕ) (ε c₁ : ℝ) (ω : (piBoxProd G).edgeSet → Bool) (v : ∀ j, V j) :
    HasPropertyPp G C ε c₁ ω v = (∃ k : ℕ, c₁ * ε * (n : ℝ) / (64 * (C : ℝ)) ≤ (k : ℝ) ∧
      ∃ cell : Fin k → Set (∀ j, V j),
        (∀ i, (((piBoxProd G).bondOpenGraph ω).induce (cell i)).Connected) ∧
        (Set.univ : Set (Fin k)).PairwiseDisjoint cell ∧
        (∀ i, ∃ u ∈ cell i, (piBoxProd G).Adj v u) ∧
        (∀ i, ε * (n : ℝ) / (8 * (C : ℝ)) ≤ ((cell i).ncard : ℝ))) := by rfl

/-- `HasPropertyPp` is an upper-set event on edge configurations. -/
theorem isUpperSet_hasPropertyPp {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (C : ℕ) (ε c₁ : ℝ) (v : ∀ j, V j) :
    IsUpperSet {ω : (piBoxProd G).edgeSet → Bool | HasPropertyPp G C ε c₁ ω v} := by
  rintro _ _ hle ⟨k, hk, cell, hconn, hdisj, hadj, hcard⟩
  exact ⟨k, hk, cell, fun i ↦ (hconn i).mono fun _ _ hxy ↦
    (piBoxProd G).bondOpenGraph_mono hle hxy, hdisj, hadj, hcard⟩

/-- Monotonicity of `HasPropertyPp` in the cell-count threshold `c₁`. -/
theorem hasPropertyPp_mono_threshold {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (C : ℕ) {ε c₁ c₁' : ℝ} (hε : 0 ≤ ε) (hc : c₁' ≤ c₁) {ω : (piBoxProd G).edgeSet → Bool}
    {v : ∀ j, V j} (h : HasPropertyPp G C ε c₁ ω v) : HasPropertyPp G C ε c₁' ω v := by
  rcases h with ⟨k, hk, cell, hconn, hdisj, hadj, hcard⟩
  exact ⟨k, (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hε) (Nat.cast_nonneg n)) (by positivity)).trans hk,
    cell, hconn, hdisj, hadj, hcard⟩

/-- Rate constant $c_2(\varepsilon, C) = c_1(\varepsilon)\varepsilon / (512 C)$
(`main.tex` line 382). -/
@[nolint defsWithUnderscore]
noncomputable def aksLem2Const (ε : ℝ) (C : ℕ) : ℝ := aksLem1Const ε * ε / (512 * (C : ℝ))
theorem aksLem2Const_def (ε : ℝ) (C : ℕ) :
    aksLem2Const ε C = aksLem1Const ε * ε / (512 * (C : ℝ)) := by rfl
theorem aksLem2Const_pos {ε : ℝ} {C : ℕ} (hε : 0 < ε) (hC : 1 ≤ C) : 0 < aksLem2Const ε C := by
  rw [aksLem2Const_def]; have := aksLem1Const_pos hε
  have : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC; positivity

/-- Edges of `piBoxProd G` in neighbor-seeded slices `i ∈ [Ilo, Ihi)`. -/
@[nolint defsWithUnderscore]
def edgesInSliceRange {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (v : ∀ j, V j) (u : ∀ i : Fin n, V i) (Ilo Ihi : ℕ) : Set (piBoxProd G).edgeSet :=
  ⋃ i : Fin n, if Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi then
    Set.range (edgeLift (sliceNeighborEmbedding G v i (u i))) else ∅

theorem edgesInSliceRange_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (v : ∀ j, V j) (u : ∀ i : Fin n, V i) (Ilo Ihi : ℕ) :
    edgesInSliceRange G v u Ilo Ihi = ⋃ i : Fin n, if Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi then
      Set.range (edgeLift (sliceNeighborEmbedding G v i (u i))) else ∅ := by rfl

/-- Restricts a bond configuration `ω` to `E` by closing edges outside `E`. -/
@[nolint defsWithUnderscore]
noncomputable def restrictBond {W : Type*} {H : SimpleGraph W}
    (E : Set H.edgeSet) (ω : H.edgeSet → Bool) : H.edgeSet → Bool :=
  fun e ↦ @ite Bool (e ∈ E) (Classical.propDecidable _) (ω e) false
theorem restrictBond_def {W : Type*} {H : SimpleGraph W}
    (E : Set H.edgeSet) (ω : H.edgeSet → Bool) :
    restrictBond E ω = fun e ↦ @ite Bool (e ∈ E) (Classical.propDecidable _) (ω e) false := by rfl
@[simp, grind =]
theorem restrictBond_apply_mem {W : Type*} {H : SimpleGraph W}
    (E : Set H.edgeSet) (ω : H.edgeSet → Bool) {e : H.edgeSet} (he : e ∈ E) :
    restrictBond E ω e = ω e := by classical simp [restrictBond_def, he]
@[simp, grind =]
theorem restrictBond_apply_notMem {W : Type*} {H : SimpleGraph W}
    (E : Set H.edgeSet) (ω : H.edgeSet → Bool) {e : H.edgeSet} (he : e ∉ E) :
    restrictBond E ω e = false := by classical simp [restrictBond_def, he]
theorem restrictBond_le {W : Type*} {H : SimpleGraph W}
    (E : Set H.edgeSet) (ω : H.edgeSet → Bool) : restrictBond E ω ≤ ω := fun e ↦ by
  by_cases he : e ∈ E <;> simp [he]
theorem restrictBond_eq_of_eqOn {W : Type*} {H : SimpleGraph W}
    (E : Set H.edgeSet) {ω₁ ω₂ : H.edgeSet → Bool} (h : ∀ e ∈ E, ω₁ e = ω₂ e) :
    restrictBond E ω₁ = restrictBond E ω₂ := by ext e; by_cases he : e ∈ E <;> simp [he, h]

/-- Slice-range restricted `HasPropertyPp`: cells use only `edgesInSliceRange G v u Ilo Ihi`
and lie in single slices `i ∈ [Ilo, Ihi)`. -/
@[nolint defsWithUnderscore]
def HasSliceRangeCells {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (C : ℕ) (ε c₁ : ℝ) (v : ∀ j, V j) (u : ∀ i : Fin n, V i) (Ilo Ihi : ℕ)
    (ω : (piBoxProd G).edgeSet → Bool) : Prop :=
  ∃ k : ℕ, c₁ * ε * (n : ℝ) / (64 * (C : ℝ)) ≤ (k : ℝ) ∧
    ∃ cell : Fin k → Set (∀ j, V j),
      (∀ r, (((piBoxProd G).bondOpenGraph
          (restrictBond (edgesInSliceRange G v u Ilo Ihi) ω)).induce (cell r)).Connected) ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint cell ∧
      (∀ r, ∃ w ∈ cell r, (piBoxProd G).Adj v w) ∧
      (∀ r, ε * (n : ℝ) / (8 * (C : ℝ)) ≤ ((cell r).ncard : ℝ)) ∧
      (∀ r, ∃ i : Fin n, Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi ∧
        cell r ⊆ Set.range (sliceNeighborEmbedding G v i (u i)))

theorem HasSliceRangeCells_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (C : ℕ) (ε c₁ : ℝ) (v : ∀ j, V j) (u : ∀ i : Fin n, V i) (Ilo Ihi : ℕ)
    (ω : (piBoxProd G).edgeSet → Bool) :
    HasSliceRangeCells G C ε c₁ v u Ilo Ihi ω =
      (∃ k : ℕ, c₁ * ε * (n : ℝ) / (64 * (C : ℝ)) ≤ (k : ℝ) ∧
        ∃ cell : Fin k → Set (∀ j, V j),
          (∀ r, (((piBoxProd G).bondOpenGraph (restrictBond (edgesInSliceRange G v u Ilo Ihi) ω)
            ).induce (cell r)).Connected) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint cell ∧
          (∀ r, ∃ w ∈ cell r, (piBoxProd G).Adj v w) ∧
          (∀ r, ε * (n : ℝ) / (8 * (C : ℝ)) ≤ ((cell r).ncard : ℝ)) ∧
          (∀ r, ∃ i : Fin n, Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi ∧
            cell r ⊆ Set.range (sliceNeighborEmbedding G v i (u i)))) := by rfl

theorem hasPropertyPp_of_hasSliceRangeCells {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (C : ℕ) (ε c₁ : ℝ) (v : ∀ j, V j) (u : ∀ i : Fin n, V i)
    (Ilo Ihi : ℕ) {ω : (piBoxProd G).edgeSet → Bool}
    (h : HasSliceRangeCells G C ε c₁ v u Ilo Ihi ω) : HasPropertyPp G C ε c₁ ω v := by
  rcases h with ⟨k, hk, cell, hconn, hdisj, hadj, hcard, _⟩
  exact ⟨k, hk, cell, fun r ↦ (hconn r).mono fun _ _ hxy ↦
    (piBoxProd G).bondOpenGraph_mono (restrictBond_le _ ω) hxy, hdisj, hadj, hcard⟩

theorem hasSliceRangeCells_iff_of_eqOn {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (C : ℕ) (ε c₁ : ℝ) (v : ∀ j, V j) (u : ∀ i : Fin n, V i)
    (Ilo Ihi : ℕ) {ω₁ ω₂ : (piBoxProd G).edgeSet → Bool}
    (h : ∀ e ∈ edgesInSliceRange G v u Ilo Ihi, ω₁ e = ω₂ e) :
    HasSliceRangeCells G C ε c₁ v u Ilo Ihi ω₁ ↔ HasSliceRangeCells G C ε c₁ v u Ilo Ihi ω₂ := by
  simp only [HasSliceRangeCells_def, restrictBond_eq_of_eqOn (edgesInSliceRange G v u Ilo Ihi) h]

private lemma disjoint_range_edgeLift_of_disjoint_range {U₁ U₂ W : Type*}
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} {G : SimpleGraph W}
    {φ₁ : H₁ ↪g G} {φ₂ : H₂ ↪g G} (hdisj : Disjoint (Set.range φ₁) (Set.range φ₂)) :
    Disjoint (Set.range (edgeLift φ₁)) (Set.range (edgeLift φ₂)) := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨e₁, he₁⟩, rfl⟩ ⟨e₂, he₂⟩
  have hval : Sym2.map φ₁ e₁ = Sym2.map φ₂ e₂.1 := by
    rw [← coe_edgeLift φ₁ ⟨e₁, he₁⟩, ← coe_edgeLift φ₂ e₂, he₂]
  refine Sym2.ind (fun u₁ _ _ he₁' ↦ ?_) e₁ he₁ hval
  rcases Sym2.mem_map.mp (by rw [← he₁']; simp [Sym2.map_mk] :
      φ₁ u₁ ∈ Sym2.map φ₂ e₂.1) with ⟨x₂, _, hx₂⟩
  exact Set.disjoint_left.mp hdisj ⟨u₁, rfl⟩ ⟨x₂, hx₂⟩

private lemma disjoint_edgesInSliceRange {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (v : ∀ j, V j) {u : ∀ i : Fin n, V i}
    (hne : ∀ i, u i ≠ v i) {a₁ b₁ a₂ b₂ : ℕ} (hsep : b₁ ≤ a₂) :
    Disjoint (edgesInSliceRange G v u a₁ b₁) (edgesInSliceRange G v u a₂ b₂) := by
  rw [Set.disjoint_left]; rintro e he₁ he₂; rw [edgesInSliceRange_def, Set.mem_iUnion] at he₁ he₂
  rcases he₁ with ⟨i₁, hi₁⟩; rcases he₂ with ⟨i₂, hi₂⟩
  by_cases h1 : a₁ ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) < b₁ <;> [simp only [h1] at hi₁;
    (simp only [h1, ite_false] at hi₁; exact hi₁)]
  by_cases h2 : a₂ ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) < b₂ <;> [simp only [h2] at hi₂;
    (simp only [h2, ite_false] at hi₂; exact hi₂)]
  exact Set.disjoint_left.mp (disjoint_range_edgeLift_of_disjoint_range
    (disjoint_range_sliceNeighborEmbedding G v hne (Fin.ne_of_lt (by omega)))) hi₁ hi₂

private lemma ceil_eight_div_le_sub {ε : ℝ} {n m : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hn32 : 32 / ε ≤ (n : ℝ)) (hm_half : (m : ℝ) ≤ (n : ℝ) / 2) : ⌈8 / ε⌉₊ ≤ n - m := by
  have hm_n : m ≤ n := by exact_mod_cast hm_half.trans (half_le_self (Nat.cast_nonneg n))
  have h1 : (1 : ℝ) < 8 / ε := by rw [lt_div_iff₀ hε0]; linarith only [hε1]
  exact_mod_cast (show (⌈8 / ε⌉₊ : ℝ) < ((n - m : ℕ) : ℝ) by
    rw [Nat.cast_sub hm_n]; linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / ε by positivity),
      h1, hn32, hm_half, show 32 / ε = 4 * (8 / ε) by ring]).le

private lemma slice_conditions_of_degree_ge {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C)
    {ε α β : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hC1 : 1 ≤ C) (hn2 : 2 ≤ n)
    (hαβ : 2 * β + α ≤ 1 / 4) (hβ_nn : 0 ≤ β)
    {γ : ℝ} (hγ_le : γ ≤ (1 / 4 - 2 * β - α) * ε * ((n : ℝ) / 2))
    {Ihi : ℕ} (hIhi_le : (Ihi : ℝ) ≤ β * ε * (n : ℝ) / (C : ℝ))
    (hIhi_half : (Ihi : ℝ) ≤ (n : ℝ) / 2) (hβ_p : 1 + 7 * ε / 8 ≤ (1 + ε) * (1 - β * ε))
    (w : ∀ j, V j)
    (hw : (1 - α * ε) * (piBoxProd G).averageDegree - γ ≤ ((piBoxProd G).degree w : ℝ)) :
    let p := clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree)
    ∀ i : Fin n, (i : ℕ) < Ihi →
      let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
      (1 + 7 * ε / 8) / Hi.averageDegree ≤ (p : ℝ) ∧
      (1 - ε / 4) * Hi.averageDegree ≤ (Hi.degree (sliceTailRoot w i) : ℝ) ∧
      (n : ℝ) / 2 ≤ Hi.averageDegree := by
  intro p i hi; let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hIhi_n : Ihi ≤ n := by exact_mod_cast hIhi_half.trans (half_le_self (Nat.cast_nonneg n))
  have hCi : (C : ℝ) * ((i : ℕ) + 1 : ℝ) ≤ β * ε * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hC_pos.le).trans
      ((mul_le_mul_of_nonneg_left hIhi_le hC_pos.le).trans_eq (by field_simp [hC_pos.ne']))
  have hd_half : (n : ℝ) / 2 ≤ Hi.averageDegree := by
    have h1 := natCast_le_averageDegree_piBoxSlice G hconn hedge (sliceTailCoords n i)
    rw [card_sliceTailCoords i, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
    linarith only [h1, (by exact_mod_cast hi : ((i : ℕ) + 1 : ℝ) ≤ (Ihi : ℝ)).trans hIhi_half]
  have hd_pos : 0 < Hi.averageDegree :=
    lt_of_lt_of_le (by linarith only [(Nat.one_le_cast.mpr (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)])
      hd_half
  have hd_le : Hi.averageDegree ≤ (piBoxProd G).averageDegree := by
    have _ : ∀ j, Nonempty (V j) := fun j ↦ (hconn j).nonempty
    have _ : ∀ j : sliceTailCoords n i, Nonempty (V j.1) := fun j ↦ (hconn j.1).nonempty
    rw [averageDegree_piBoxProd_of_connected G hconn, averageDegree_piBoxSlice G hconn,
      Finset.sum_coe_sort (sliceTailCoords n i) fun j ↦ (G j).averageDegree]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ (G j).averageDegree_nonneg
  have hdbar_ge_n := natCast_le_averageDegree_piBoxProd G hconn hedge
  refine ⟨?_, ?_, hd_half⟩
  · have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hdbar_ge : 1 + ε ≤ (piBoxProd G).averageDegree :=
      (by linarith only [hε1, hn2_r] : 1 + ε ≤ (n : ℝ)).trans hdbar_ge_n
    rw [coe_clampedUnitProb_add_div (piBoxProd G) hε0.le hdbar_ge,
      div_le_div_iff₀ hd_pos (by linarith only [hε0, hdbar_ge])]
    have hHi_ge : (1 - β * ε) * (piBoxProd G).averageDegree ≤ Hi.averageDegree := by
      have hεn := mul_le_mul_of_nonneg_left hdbar_ge_n (mul_nonneg hβ_nn hε0.le)
      linarith only [averageDegree_piBoxProd_le_sliceTail_add G hconn hmax i, hCi, hεn,
        show (1 - β * ε) * (piBoxProd G).averageDegree =
          (piBoxProd G).averageDegree - β * ε * (piBoxProd G).averageDegree by ring]
    nlinarith only [hβ_p, hHi_ge, hε0, hdbar_ge]
  · have h1 := mul_le_mul_of_nonneg_left hd_le (by nlinarith only [hε0, hε1, hαβ, hβ_nn] :
      0 ≤ 1 - α * ε)
    have h2 := (by ring : β * ε * (n : ℝ) = (2 * β * ε) * ((n : ℝ) / 2)).trans_le
      (mul_le_mul_of_nonneg_left hd_half (by positivity))
    have h3 := hγ_le.trans (mul_le_mul_of_nonneg_left hd_half (mul_nonneg (by linarith only [hαβ])
      hε0.le))
    linarith only [degree_sliceTailRoot_ge G hmax w i, hw, hCi, h1, h2, h3,
      show (1 - ε / 4) * Hi.averageDegree = (1 - α * ε) * Hi.averageDegree -
        2 * β * ε * Hi.averageDegree - (1 / 4 - 2 * β - α) * ε * Hi.averageDegree by ring]

/-- **Coordinate-range slice-cell lemma**: on `[Ilo, Ihi)` with `⌈8 / ε⌉₊ ≤ n - Ihi`,
`ε n / (32 C) ≤ Ihi - Ilo`, and Lemma 4.3 hypotheses on each tail slice `H_i`,
`HasSliceRangeCells` holds with probability `≥ 1 - exp (-aksLem1Const ε * (Ihi - Ilo) / 8)`. -/
theorem bondMeasure_real_hasPropertyPp_range {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (v : ∀ j, V j) {Ilo Ihi : ℕ} (hIhi : Ihi ≤ n) (u : ∀ i : Fin n, V i)
    (hu : ∀ i : Fin n, Ilo ≤ (i : ℕ) → (i : ℕ) < Ihi → (G i).Adj (v i) (u i))
    (p : unitInterval) (hcard : ⌈8 / ε⌉₊ ≤ n - Ihi)
    (hlen : ε * (n : ℝ) / (32 * (C : ℝ)) ≤ ((Ihi - Ilo : ℕ) : ℝ))
    (hslice : ∀ i : Fin n, Ilo ≤ (i : ℕ) → (i : ℕ) < Ihi →
      let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
      (1 + 7 * ε / 8) / Hi.averageDegree ≤ (p : ℝ) ∧
      (1 - ε / 4) * Hi.averageDegree ≤ (Hi.degree (sliceTailRoot v i) : ℝ) ∧
      (n : ℝ) / 2 ≤ Hi.averageDegree) :
    1 - Real.exp (-aksLem1Const ε * ((Ihi - Ilo : ℕ) : ℝ) / 8) ≤
      ((piBoxProd G).bondMeasure p).real
        {ω | HasSliceRangeCells G C ε (aksLem1Const ε) v u Ilo Ihi ω} := by
  classical
  have _ := discreteMeasurableSpace_pi_bool (piBoxProd G).edgeSet
  have hC1 : 1 ≤ C := one_le_of_maxDegree_le
    (by have : 1 ≤ ⌈8 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity); omega) hedge hmax
  choose uAlt huAlt using fun i : Fin n ↦
    exists_adj_of_connected_of_edgeSet_nonempty (hconn i) (hedge i) (v i)
  let u' : ∀ i : Fin n, V i := fun i ↦ if Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi then u i else uAlt i
  have hu'_adj (i : Fin n) : (G i).Adj (v i) (u' i) := by
    by_cases h : Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi
    · simpa [u', h] using hu i h.1 h.2
    · simpa [u', h] using huAlt i
  have hu'_ne (i : Fin n) : u' i ≠ v i := fun heq ↦ (G i).loopless.irrefl (v i) (heq ▸ hu'_adj i)
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi
  have hs_card : s.card = Ihi - Ilo := by
    rw [← Nat.card_Ico Ilo Ihi]
    exact Finset.card_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ let ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm; ⟨⟨m, lt_of_lt_of_le hm2 hIhi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hm2⟩, rfl⟩
  let A : Fin n → Set ((piBoxProd G).edgeSet → Bool) := fun i ↦
    let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
    {ω | ε * (n : ℝ) / (8 * (C : ℝ)) ≤ ((Hi.bondCluster
      (bondRestrict (sliceNeighborEmbedding G v i (u' i)) ω) (sliceTailRoot v i)).ncard : ℝ)}
  have h_indep : iIndepFun (fun i ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω)
      ((piBoxProd G).bondMeasure p) :=
    (iIndepFun_bondRestrict_sliceNeighborEmbedding G v hu'_ne p).comp
      (fun i η ↦ {η' | ε * (n : ℝ) / (8 * (C : ℝ)) ≤ (((piBoxProd fun j : sliceTailCoords n i ↦
        G j.1).bondCluster η' (sliceTailRoot v i)).ncard : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) η)
      fun i ↦ by
        have _ := discreteMeasurableSpace_pi_bool
          (piBoxProd fun j : sliceTailCoords n i ↦ G j.1).edgeSet
        exact measurable_const.indicator .of_discrete
  have hA_prob : ∀ i ∈ s, aksLem1Const ε ≤ ((piBoxProd G).bondMeasure p).real (A i) := by
    intro i hi; obtain ⟨hi_lo, hi_hi⟩ := (Finset.mem_filter.mp hi).2
    let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
    obtain ⟨hp_i, hdeg_i, hd_i⟩ := hslice i hi_lo hi_hi
    have _ := discreteMeasurableSpace_pi_bool Hi.edgeSet
    let B' : Set (Hi.edgeSet → Bool) :=
      {η | ε * (n : ℝ) / (8 * (C : ℝ)) ≤ ((Hi.bondCluster η (sliceTailRoot v i)).ncard : ℝ)}
    exact (bondMeasure_real_ncard_bondCluster_ge_aksLem1_fintype
      (fun j : sliceTailCoords n i ↦ G j.1) (fun j ↦ hconn j.1) (fun j ↦ hedge j.1)
      (fun j ↦ hmax j.1) hε0 hε1 (by rw [Fintype.card_coe, card_sliceTailCoords i]; omega)
      p hp_i (sliceTailRoot v i) hdeg_i).trans ((measureReal_mono fun η hη ↦
        (by ring : ε * (n : ℝ) / (8 * (C : ℝ)) = ε * ((n : ℝ) / 2) / (4 * (C : ℝ))).trans_le
          ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_i hε0.le)
            (by positivity)).trans hη)).trans_eq ((measurePreserving_bondRestrict
              (sliceNeighborEmbedding G v i (u' i)) p).measureReal_preimage
                (MeasurableSet.of_discrete (s := B')).nullMeasurableSet).symm)
  have hch := one_sub_exp_le_measureReal_gt_of_iIndepFun s (fun _ _ ↦ .of_discrete) h_indep hA_prob
  rw [hs_card] at hch; refine hch.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω; let hits := s.filter fun i ↦ ω ∈ A i
  rw [show ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω = (hits.card : ℝ) by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : ω ∈ A i <;> simp [hi]] at hω
  have hk_ge : aksLem1Const ε * ε * (n : ℝ) / (64 * (C : ℝ)) ≤ (hits.card : ℝ) :=
    ((by ring : aksLem1Const ε * ε * (n : ℝ) / (64 * (C : ℝ)) = (1 / 2 : ℝ) * (aksLem1Const ε *
      (ε * (n : ℝ) / (32 * (C : ℝ))))).trans_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlen (aksLem1Const_pos hε0).le) (by norm_num))).trans hω.le
  let e := hits.equivFin.symm; let ωE := restrictBond (edgesInSliceRange G v u Ilo Ihi) ω
  have he_mem (r : Fin hits.card) := Finset.mem_filter.mp (e r).2
  have he_rng (r : Fin hits.card) := (Finset.mem_filter.mp (he_mem r).1).2
  have hu_eq (r : Fin hits.card) : u (e r).1 = u' (e r).1 := by simp [u', he_rng r]
  refine ⟨hits.card, hk_ge, fun r ↦ sliceNeighborEmbedding G v (e r).1 (u (e r).1) ''
    ((piBoxProd (fun j : sliceTailCoords n (e r).1 ↦ G j.1)).bondCluster
      (bondRestrict (sliceNeighborEmbedding G v (e r).1 (u (e r).1)) ωE)
      (sliceTailRoot v (e r).1)),
    fun r ↦ connected_induce_image_bondCluster _ ωE _, fun r₁ _ r₂ _ hr ↦
      (disjoint_range_sliceNeighborEmbedding G v hu'_ne
        (fun heq ↦ hr (e.injective (Subtype.ext heq)))).mono
        (by rw [← hu_eq r₁]; exact Set.image_subset_range _ _)
        (by rw [← hu_eq r₂]; exact Set.image_subset_range _ _),
    fun r ↦ ⟨_, Set.mem_image_of_mem _ (self_mem_bondCluster _ _ _),
      adj_sliceNeighborEmbedding_root G v (e r).1 (hu (e r).1 (he_rng r).1 (he_rng r).2)⟩,
    fun r ↦ ?_, fun r ↦ ⟨(e r).1, (he_rng r).1, (he_rng r).2, Set.image_subset_range _ _⟩⟩
  rw [ncard_image_bondCluster, show bondRestrict (sliceNeighborEmbedding G v (e r).1
      (u (e r).1)) ωE = bondRestrict (sliceNeighborEmbedding G v (e r).1 (u' (e r).1)) ω by
    ext e₀; simp only [ωE, bondRestrict_apply, hu_eq r]; refine restrictBond_apply_mem _ ω ?_
    rw [edgesInSliceRange_def, Set.mem_iUnion]; exact ⟨(e r).1, by simp [he_rng r, ← hu_eq r]⟩]
  exact (he_mem r).2

/-- **Lemma 4.4 (`main.tex` lines 358–383)**: for `0 < ε < 1/10`,
`max ⌈64 C / ε⌉₊ ⌈32 / ε⌉₊ ≤ n`, and `(1 - ε / 8) d̄ ≤ deg(v)`, `v` satisfies `HasPropertyPp`
with probability `≥ 1 - exp (-aksLem2Const ε C * n)`. -/
theorem bondMeasure_real_hasPropertyPp_aksLem2 {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hn : max ⌈64 * (C : ℝ) / ε⌉₊ ⌈32 / ε⌉₊ ≤ n) (v : ∀ j, V j)
    (hv : (1 - ε / 8) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ)) :
    1 - Real.exp (-aksLem2Const ε C * (n : ℝ)) ≤
      ((piBoxProd G).bondMeasure
        (clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree))).real
        {ω | HasPropertyPp G C ε (aksLem1Const ε) ω v} := by
  have hn32 : 32 / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hn2 : 2 ≤ n := (by exact_mod_cast (show (1 : ℝ) < 32 / ε by
    rw [lt_div_iff₀ hε0]; linarith only [hε1]).trans_le (Nat.le_ceil _) : 2 ≤ ⌈32 / ε⌉₊).trans
    ((le_max_right _ _).trans hn)
  have hC1 : 1 ≤ C := one_le_of_maxDegree_le (by omega) hedge hmax
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hεn64 : 64 * (C : ℝ) ≤ ε * (n : ℝ) := (div_le_iff₀' hε0).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn)))
  choose u hu using fun i : Fin n ↦
    exists_adj_of_connected_of_edgeSet_nonempty (hconn i) (hedge i) (v i)
  let Ihi : ℕ := ⌊ε * (n : ℝ) / (16 * (C : ℝ))⌋₊
  have hIhi_le_real : (Ihi : ℝ) ≤ ε * (n : ℝ) / (16 * (C : ℝ)) := Nat.floor_le (by positivity)
  have hIhi_le_half : (Ihi : ℝ) ≤ (n : ℝ) / 2 := hIhi_le_real.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε0, hε1, hC1_r, Nat.cast_nonneg (α := ℝ) n])
  have hlen : ε * (n : ℝ) / (32 * (C : ℝ)) ≤ ((Ihi - 0 : ℕ) : ℝ) := by
    rw [Nat.sub_zero, div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (ε * (n : ℝ) /
      (16 * (C : ℝ)))), hεn64]
  have hslice := slice_conditions_of_degree_ge G hconn hedge hmax hε0 hε1 hC1 hn2 (α := 1 / 8)
    (β := 1 / 16) (by norm_num) (by norm_num) (γ := 0) (by positivity)
    (hIhi_le_real.trans_eq (by ring)) hIhi_le_half (by nlinarith only [hε0, hε1, sq_nonneg ε])
    v (le_trans (le_of_eq (by ring)) hv)
  have hrange := bondMeasure_real_hasPropertyPp_range G hconn hedge hmax hε0 hε1 v
    (by exact_mod_cast hIhi_le_half.trans (half_le_self (Nat.cast_nonneg n))) u
    (fun i _ _ ↦ hu i) _ (ceil_eight_div_le_sub hε0 hε1 hn32 hIhi_le_half) hlen
    (fun i _ hi ↦ hslice i hi)
  have hmono_set : ((piBoxProd G).bondMeasure (clampedUnitProb ((1 + ε) /
      (piBoxProd G).averageDegree))).real {ω | HasSliceRangeCells G C ε (aksLem1Const ε)
        v u 0 Ihi ω} ≤ ((piBoxProd G).bondMeasure (clampedUnitProb ((1 + ε) /
      (piBoxProd G).averageDegree))).real {ω | HasPropertyPp G C ε (aksLem1Const ε) ω v} :=
    measureReal_mono fun _ hω ↦ hasPropertyPp_of_hasSliceRangeCells G C ε (aksLem1Const ε) v u
      0 Ihi hω
  have hexp_le : Real.exp (-aksLem1Const ε * ((Ihi - 0 : ℕ) : ℝ) / 8) ≤
      Real.exp (-aksLem2Const ε C * (n : ℝ)) := Real.exp_le_exp.mpr (by
    rw [aksLem2Const_def]
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen
      (aksLem1Const_pos hε0).le) (by norm_num : (0 : ℝ) ≤ 8)
    have h2 : aksLem1Const ε * ε / (512 * (C : ℝ)) * (n : ℝ) ≤
        aksLem1Const ε * (ε * (n : ℝ) / (32 * (C : ℝ))) / 8 := by
      have hpos : 0 ≤ aksLem1Const ε * ε / (512 * (C : ℝ)) * (n : ℝ) := by
        have := (aksLem1Const_pos hε0).le; positivity
      linarith only [hpos, show aksLem1Const ε * (ε * (n : ℝ) / (32 * (C : ℝ))) / 8 =
        2 * (aksLem1Const ε * ε / (512 * (C : ℝ)) * (n : ℝ)) by ring]
    linarith only [h1, h2])
  linarith only [hrange, hmono_set, hexp_le]

end PropertyPpAndLemma44

/-! ### 4. Property $\overline{P}_p$ and Corollary 4.5 -/

section PropertyPpBarAndCorollary45

/-- Property $\overline{P}_p$ (`main.tex` lines 387–389): `v` has `≥ c₁ ε n / (64 C)` pairwise
disjoint connected cells in `(piBoxProd G).bondOpenGraph ω`, each containing `≥ ε n / (17 C)`
vertices satisfying `HasPropertyPp`. -/
@[nolint defsWithUnderscore]
def HasPropertyPpBar {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (C : ℕ) (ε c₁ : ℝ) (ω : (piBoxProd G).edgeSet → Bool) (v : ∀ j, V j) : Prop :=
  ∃ k : ℕ, c₁ * ε * (n : ℝ) / (64 * (C : ℝ)) ≤ (k : ℝ) ∧
    ∃ cell : Fin k → Set (∀ j, V j),
      (∀ i, (((piBoxProd G).bondOpenGraph ω).induce (cell i)).Connected) ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint cell ∧
      (∀ i, ∃ u ∈ cell i, (piBoxProd G).Adj v u) ∧
      (∀ i, ε * (n : ℝ) / (17 * (C : ℝ)) ≤
        (({u ∈ cell i | HasPropertyPp G C ε c₁ ω u}).ncard : ℝ))

theorem HasPropertyPpBar_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (C : ℕ) (ε c₁ : ℝ) (ω : (piBoxProd G).edgeSet → Bool) (v : ∀ j, V j) :
    HasPropertyPpBar G C ε c₁ ω v = (∃ k : ℕ, c₁ * ε * (n : ℝ) / (64 * (C : ℝ)) ≤ (k : ℝ) ∧
      ∃ cell : Fin k → Set (∀ j, V j),
        (∀ i, (((piBoxProd G).bondOpenGraph ω).induce (cell i)).Connected) ∧
        (Set.univ : Set (Fin k)).PairwiseDisjoint cell ∧
        (∀ i, ∃ u ∈ cell i, (piBoxProd G).Adj v u) ∧
        (∀ i, ε * (n : ℝ) / (17 * (C : ℝ)) ≤
          (({u ∈ cell i | HasPropertyPp G C ε c₁ ω u}).ncard : ℝ))) := by rfl

/-- `HasPropertyPpBar` is an upper-set event on edge configurations. -/
theorem isUpperSet_hasPropertyPpBar {n : ℕ} {V : Fin n → Type*} [∀ j, Finite (V j)]
    (G : ∀ j, SimpleGraph (V j)) (C : ℕ) (ε c₁ : ℝ) (v : ∀ j, V j) :
    IsUpperSet {ω : (piBoxProd G).edgeSet → Bool | HasPropertyPpBar G C ε c₁ ω v} := by
  rintro _ _ hle ⟨k, hk, cell, hconn, hdisj, hadj, hcard⟩
  exact ⟨k, hk, cell, fun i ↦ (hconn i).mono fun _ _ hxy ↦
    (piBoxProd G).bondOpenGraph_mono hle hxy, hdisj, hadj, fun i ↦ (hcard i).trans (Nat.cast_le.mpr
      (Set.ncard_le_ncard (fun u ⟨h1, h2⟩ ↦ ⟨h1, isUpperSet_hasPropertyPp G C ε c₁ u hle h2⟩)
        (Set.toFinite _)))⟩

private lemma sliceNeighborEmbedding_eq_of_eq_lt {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) {v w : ∀ j, V j} (u : ∀ i : Fin n, V i)
    {m_low : ℕ} (hvw : ∀ j : Fin n, (j : ℕ) < m_low → w j = v j)
    {k : Fin n} (hk : (k : ℕ) < m_low) :
    sliceNeighborEmbedding G w k (u k) = sliceNeighborEmbedding G v k (u k) := by
  rw [sliceNeighborEmbedding_def, sliceNeighborEmbedding_def]; congr 1
  ext ⟨j, hj⟩
  have hjk : (j : ℕ) ≤ (k : ℕ) := by
    by_contra hlt; exact hj ((mem_sliceTailCoords k j).mpr (by omega))
  by_cases heq : j = k
  · subst heq; simp [sliceTailBase_self]
  · rw [sliceTailBase_of_ne w k (u k) hj heq, sliceTailBase_of_ne v k (u k) hj heq]
    exact hvw j (lt_of_le_of_lt hjk hk)

private lemma edgesInSliceRange_eq_of_eq_lt {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) {v w : ∀ j, V j} (u : ∀ i : Fin n, V i)
    {m_low : ℕ} (hvw : ∀ j : Fin n, (j : ℕ) < m_low → w j = v j) :
    edgesInSliceRange G w u 0 m_low = edgesInSliceRange G v u 0 m_low := by
  rw [edgesInSliceRange_def, edgesInSliceRange_def]
  exact iUnion_congr fun k ↦ by
    by_cases hk : (k : ℕ) < m_low <;> simp [hk, sliceNeighborEmbedding_eq_of_eq_lt G u hvw]

private lemma dist_piBoxProd_le_of_adj_bondOpenGraph_dist {W : Type*} (H : SimpleGraph W)
    {ω : H.edgeSet → Bool} {v u w : W} {M : ℕ} (hvu : H.Adj v u) (hM : 1 ≤ M)
    (hr : (H.bondOpenGraph ω).Reachable u w) (hd : (H.bondOpenGraph ω).dist u w ≤ M - 1) :
    H.dist v w ≤ M := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact (H.dist_le (Walk.cons hvu (p.map (SimpleGraph.Hom.ofLE (H.bondOpenGraph_le ω))))).trans
    (by simp [hp]; omega)

private lemma exp_tail_bound_akmCor2Bar {c₂ : ℝ} (hc₂ : 0 < c₂) {n : ℕ}
    (hn1 : ⌈1 / c₂⌉₊ ≤ n) (hn3 : ⌈4 / c₂ ^ 3⌉₊ ≤ n) :
    Real.exp (-2 * c₂ * (n : ℝ)) + ((n : ℝ) ^ 2) * Real.exp (-(5 / 2 : ℝ) * c₂ * (n : ℝ)) ≤
      Real.exp (-c₂ * (n : ℝ)) := by
  have h1 : 1 / c₂ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) h1
  have hc₂n : 1 ≤ c₂ * (n : ℝ) := (div_le_iff₀' hc₂).mp h1
  have hc₂3n : 4 ≤ c₂ ^ 3 * (n : ℝ) :=
    (div_le_iff₀' (pow_pos hc₂ 3)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn3))
  have hexp1 : Real.exp (-c₂ * (n : ℝ)) ≤ 1 / 2 := by
    rw [show -c₂ * (n : ℝ) = -(c₂ * (n : ℝ)) by ring, Real.exp_neg]
    have hexp_ge := Real.add_one_le_exp (c₂ * (n : ℝ))
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [hc₂n, hexp_ge])).trans_eq
      (by norm_num)
  have hterm1 : Real.exp (-2 * c₂ * (n : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-c₂ * (n : ℝ)) := by
    rw [show -2 * c₂ * (n : ℝ) = -c₂ * (n : ℝ) + (-c₂ * (n : ℝ)) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
  let x : ℝ := (3 / 2 : ℝ) * c₂ * (n : ℝ)
  have hser := Real.pow_div_factorial_le_exp x (by positivity) 3
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at hser
  have hcub : (1 / 2 : ℝ) * c₂ ^ 3 * (n : ℝ) ^ 3 ≤ Real.exp x := by
    have hpos : 0 ≤ c₂ ^ 3 * (n : ℝ) ^ 3 := by positivity
    linarith only [hser, hpos, show x ^ 3 / 6 = (9 / 16 : ℝ) * (c₂ ^ 3 * (n : ℝ) ^ 3) by
      dsimp [x]; ring]
  have hpoly : (n : ℝ) ^ 2 * Real.exp (-x) ≤ 1 / 2 := by
    have hinv : Real.exp (-x) ≤ 2 / (c₂ ^ 3 * (n : ℝ) ^ 3) := by
      rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) hcub).trans_eq
        (by field_simp [(pow_pos hc₂ 3).ne', hn_pos.ne'])
    calc (n : ℝ) ^ 2 * Real.exp (-x) ≤ (n : ℝ) ^ 2 * (2 / (c₂ ^ 3 * (n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      _ = 2 / (c₂ ^ 3 * (n : ℝ)) := by field_simp [hn_pos.ne', (pow_pos hc₂ 3).ne']
      _ ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc₂3n
      _ = 1 / 2 := by norm_num
  have hterm2 : ((n : ℝ) ^ 2) * Real.exp (-(5 / 2 : ℝ) * c₂ * (n : ℝ)) ≤
      (1 / 2 : ℝ) * Real.exp (-c₂ * (n : ℝ)) := by
    rw [show -(5 / 2 : ℝ) * c₂ * (n : ℝ) = -x + (-c₂ * (n : ℝ)) by dsimp [x]; ring, Real.exp_add,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
  linarith only [hterm1, hterm2]

private lemma akmCor2Bar_vertex_compl_bound {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) (hC1 : 1 ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hn2 : 2 ≤ n) (hεn_ge : 192 * (C : ℝ) ≤ ε * (n : ℝ)) (v : ∀ j, V j)
    (hv : (1 - ε / 16) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ))
    (u : ∀ i : Fin n, V i) (hu : ∀ i : Fin n, (G i).Adj (v i) (u i))
    {m_low M : ℕ} (E_high : Set (piBoxProd G).edgeSet)
    (hdisj_E : Disjoint (edgesInSliceRange G v u 0 m_low) E_high)
    (hm_low_le : (m_low : ℝ) ≤ 3 * ε * (n : ℝ) / (64 * (C : ℝ)))
    (hm_low_half : (m_low : ℝ) ≤ (n : ℝ) / 2)
    (hm_low_len : ε * (n : ℝ) / (32 * (C : ℝ)) ≤ ((m_low - 0 : ℕ) : ℝ))
    (hcard_low : ⌈8 / ε⌉₊ ≤ n - m_low) (hM_lt : (M : ℝ) < ε * (n : ℝ) / (17 * (C : ℝ)) + 1)
    (η : E_high → Bool) {w : ∀ j, V j} (hvw : ∀ j : Fin n, (j : ℕ) < m_low → w j = v j)
    (hdist_w : (piBoxProd G).dist v w ≤ M) :
    (bernoulliHomMeasure (E_highᶜ : Set (piBoxProd G).edgeSet)
        (clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree))).real
        {ω' | ¬ HasSliceRangeCells G C ε (aksLem1Const ε) w u 0 m_low
          ((splitSetMeasurableEquiv E_high).symm (η, ω'))} ≤
      Real.exp (-aksLem1Const ε * (m_low : ℝ) / 8) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hw_deg : (1 - 33 * ε / 272) * (piBoxProd G).averageDegree - (C : ℝ) ≤
      ((piBoxProd G).degree w : ℝ) := by
    have h1 := (le_abs_self _).trans ((abs_degree_piBoxProd_sub_le_sub_one_mul_dist G hconn hedge
      hmax v w).trans (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le C 1))
        (Nat.cast_le.mpr hdist_w) (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hCM : (C : ℝ) * (M : ℝ) ≤ ε * (n : ℝ) / 17 + (C : ℝ) :=
      (mul_le_mul_of_nonneg_left hM_lt.le hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
    have hεn_d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (natCast_le_averageDegree_piBoxProd G hconn hedge) hε0.le) (by norm_num : (0 : ℝ) ≤ 17)
    linarith only [hv, h1, hCM, hεn_d, show (1 - 33 * ε / 272) * (piBoxProd G).averageDegree =
      (1 - ε / 16) * (piBoxProd G).averageDegree - ε * (piBoxProd G).averageDegree / 17 by ring]
  have hslice_w := slice_conditions_of_degree_ge G hconn hedge hmax hε0 hε1 hC1 hn2
    (α := 33 / 272) (β := 3 / 64) (by norm_num) (by norm_num) (γ := (C : ℝ))
    (by linarith only [hεn_ge, hC_pos,
      show (1 / 4 - 2 * (3 / 64) - 33 / 272 : ℝ) * ε * ((n : ℝ) / 2) =
        (19 / 1088 : ℝ) * (ε * (n : ℝ)) by ring])
    (hm_low_le.trans_eq (by ring)) hm_low_half
    (by nlinarith only [hε0, hε1, sq_nonneg ε]) w (le_trans (le_of_eq (by ring)) hw_deg)
  have hlow_w := bondMeasure_real_hasPropertyPp_range G hconn hedge hmax hε0 hε1 w
    (by exact_mod_cast hm_low_half.trans (half_le_self (Nat.cast_nonneg n))) u
    (fun k _ hk ↦ hvw k hk ▸ hu k) _ hcard_low hm_low_len (fun k _ hk ↦ hslice_w k hk)
  have _ := discreteMeasurableSpace_pi_bool (piBoxProd G).edgeSet
  refine (measureReal_preimage_symm_eq_of_subset_compl (piBoxProd G) _ E_high
    (edgesInSliceRange G w u 0 m_low)
    ((edgesInSliceRange_eq_of_eq_lt G u hvw).symm ▸ hdisj_E.subset_compl_right)
    {ω | ¬ HasSliceRangeCells G C ε (aksLem1Const ε) w u 0 m_low ω}
    (fun _ _ h ↦ not_congr (hasSliceRangeCells_iff_of_eqOn G C ε (aksLem1Const ε) w u 0 m_low h))
    η).trans_le ?_
  have hcomp := measureReal_compl (μ := (piBoxProd G).bondMeasure
    (clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree)))
    (s := {ω | HasSliceRangeCells G C ε (aksLem1Const ε) w u 0 m_low ω}) .of_discrete
  rw [probReal_univ] at hcomp; rw [Nat.sub_zero] at hlow_w
  change ((piBoxProd G).bondMeasure _).real
    ({ω | HasSliceRangeCells G C ε (aksLem1Const ε) w u 0 m_low ω})ᶜ ≤ _
  linarith only [hcomp, hlow_w]

private lemma akmCor2Bar_goodHigh_pointwise {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) (hC1 : 1 ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hn2 : 2 ≤ n) (hεn_ge : 192 * (C : ℝ) ≤ ε * (n : ℝ)) (v : ∀ j, V j)
    (hv : (1 - ε / 16) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ))
    (u : ∀ i : Fin n, V i) (hu : ∀ i : Fin n, (G i).Adj (v i) (u i)) (hu_ne : ∀ i, u i ≠ v i)
    {m_low m_high M k₀ : ℕ} (hm_low_le : (m_low : ℝ) ≤ 3 * ε * (n : ℝ) / (64 * (C : ℝ)))
    (hm_low_half : (m_low : ℝ) ≤ (n : ℝ) / 2)
    (hm_low_len : ε * (n : ℝ) / (32 * (C : ℝ)) ≤ ((m_low - 0 : ℕ) : ℝ))
    (hcard_low : ⌈8 / ε⌉₊ ≤ n - m_low) (hM_pos : 1 ≤ M)
    (hM_lt : (M : ℝ) < ε * (n : ℝ) / (17 * (C : ℝ)) + 1)
    (hM_le_cell : (M : ℝ) ≤ ε * (n : ℝ) / (8 * (C : ℝ)))
    (hk₀_eq : k₀ = ⌈aksLem1Const ε * ε * (n : ℝ) / (64 * (C : ℝ))⌉₊)
    (hM_eq : M = ⌈ε * (n : ℝ) / (17 * (C : ℝ))⌉₊)
    {η : edgesInSliceRange G v u m_low m_high → Bool}
    (hη : HasSliceRangeCells G C ε (aksLem1Const ε) v u m_low m_high
      ((splitSetMeasurableEquiv (edgesInSliceRange G v u m_low m_high)).symm (η, fun _ ↦ false))) :
    (bernoulliHomMeasure ((edgesInSliceRange G v u m_low m_high)ᶜ : Set (piBoxProd G).edgeSet)
        (clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree))).real
        {ω' | ¬ HasPropertyPpBar G C ε (aksLem1Const ε)
          ((splitSetMeasurableEquiv (edgesInSliceRange G v u m_low m_high)).symm (η, ω')) v} ≤
      ((k₀ * M : ℕ) : ℝ) * Real.exp (-aksLem1Const ε * (m_low : ℝ) / 8) := by
  classical
  let E_high := edgesInSliceRange G v u m_low m_high
  let p := clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree)
  let ω₀ := (splitSetMeasurableEquiv E_high).symm (η, fun _ ↦ false)
  have hω₀_le (ω' : (E_highᶜ : Set (piBoxProd G).edgeSet) → Bool) :
      restrictBond E_high ω₀ ≤ (splitSetMeasurableEquiv E_high).symm (η, ω') := fun e ↦ by
    by_cases he : e ∈ E_high
    · rw [restrictBond_apply_mem _ _ he, splitSetMeasurableEquiv_symm_apply_of_mem _ _ he]
      exact (splitSetMeasurableEquiv_symm_apply_of_mem E_high (η, fun _ ↦ false) he).le
    · simp [he]
  rcases hη with ⟨k, hk, cell, hconn_c, hdisj_c, hadj_c, hcard_c, hslice_c⟩
  let idx : Fin k₀ → Fin k := fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 (hk₀_eq ▸ Nat.ceil_le.mpr hk)⟩
  choose ur hur_mem hur_adj using fun r : Fin k₀ ↦ hadj_c (idx r)
  choose S' hS'_sub hS'_ur hS'_card hS'_conn hS'_dist using fun r : Fin k₀ ↦
    exists_connected_subset_ncard_eq_and_dist_le
      ((piBoxProd G).bondOpenGraph (restrictBond E_high ω₀)) (hconn_c (idx r)) (hur_mem r)
      hM_pos (by exact_mod_cast hM_le_cell.trans (hcard_c (idx r)))
  let Wf := Finset.univ.biUnion fun r : Fin k₀ ↦ (S' r).toFinset
  have hWf_card : Wf.card ≤ k₀ * M := Finset.card_biUnion_le.trans_eq
    ((Finset.sum_congr rfl fun r _ ↦ by rw [← Set.ncard_eq_toFinset_card', hS'_card r]).trans
      (by simp))
  have hBad_sub : {ω' : (E_highᶜ : Set (piBoxProd G).edgeSet) → Bool | ¬ HasPropertyPpBar G C ε
      (aksLem1Const ε) ((splitSetMeasurableEquiv E_high).symm (η, ω')) v} ⊆
      ⋃ w ∈ Wf, {ω' | ¬ HasSliceRangeCells G C ε (aksLem1Const ε) w u 0 m_low
        ((splitSetMeasurableEquiv E_high).symm (η, ω'))} := by
    intro ω' hω'; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra h_all; push Not at h_all; apply hω'
    refine ⟨k₀, hk₀_eq ▸ Nat.le_ceil _, S',
      fun r ↦ (hS'_conn r).mono fun _ _ hxy ↦ (piBoxProd G).bondOpenGraph_mono (hω₀_le ω') hxy,
      fun r₁ _ r₂ _ hr ↦ (hdisj_c (Set.mem_univ _) (Set.mem_univ _)
        (fun h ↦ hr (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)))).mono (hS'_sub r₁) (hS'_sub r₂),
      fun r ↦ ⟨ur r, hS'_ur r, hur_adj r⟩, fun r ↦ ?_⟩
    have hsub : S' r ⊆ {w ∈ S' r | HasPropertyPp G C ε (aksLem1Const ε)
        ((splitSetMeasurableEquiv E_high).symm (η, ω')) w} := fun w hw_r ↦
      ⟨hw_r, hasPropertyPp_of_hasSliceRangeCells G C ε (aksLem1Const ε) w u 0 m_low
        (h_all w (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Set.mem_toFinset.mpr hw_r⟩))⟩
    rw [le_antisymm ((Set.ncard_le_ncard (Set.sep_subset (S' r) _) (Set.toFinite _)).trans
      (hS'_card r).le) ((hS'_card r).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _)))]
    exact hM_eq ▸ Nat.le_ceil _
  have hw_prob : ∀ w ∈ Wf, (bernoulliHomMeasure (E_highᶜ : Set (piBoxProd G).edgeSet) p).real
      {ω' | ¬ HasSliceRangeCells G C ε (aksLem1Const ε) w u 0 m_low
        ((splitSetMeasurableEquiv E_high).symm (η, ω'))} ≤
      Real.exp (-aksLem1Const ε * (m_low : ℝ) / 8) := by
    intro w hw_mem; rcases Finset.mem_biUnion.mp hw_mem with ⟨r, _, hwr⟩
    have hwS : w ∈ S' r := Set.mem_toFinset.mp hwr
    obtain ⟨_, _, _, hi_range⟩ := hslice_c (idx r)
    have hvw : ∀ j : Fin n, (j : ℕ) < m_low → w j = v j := fun j hj ↦ by
      obtain ⟨z, hz⟩ := hi_range (hS'_sub r hwS)
      rw [← hz, sliceNeighborEmbedding_def, piBoxSliceEmbedding_apply_notMem _ _ _ _
        (notMem_sliceTailCoords_of_le (by omega)),
        sliceTailBase_of_ne _ _ _ _ (Fin.ne_of_lt (by omega))]
    obtain ⟨pw⟩ := (hS'_conn r).preconnected ⟨ur r, hS'_ur r⟩ ⟨w, hwS⟩
    exact akmCor2Bar_vertex_compl_bound G hconn hedge hmax hC1 hε0 hε1 hn2 hεn_ge v hv u hu
      E_high (disjoint_edgesInSliceRange G v hu_ne le_rfl) hm_low_le hm_low_half hm_low_len
      hcard_low hM_lt η hvw (dist_piBoxProd_le_of_adj_bondOpenGraph_dist (piBoxProd G) (hur_adj r)
        hM_pos ⟨pw.map (Embedding.induce (S' r)).toHom⟩ (hS'_dist r w hwS))
  have _ := discreteMeasurableSpace_pi_bool (E_highᶜ : Set (piBoxProd G).edgeSet)
  exact ((measureReal_mono hBad_sub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le Wf _)).trans ((Finset.sum_le_sum hw_prob).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hWf_card) (Real.exp_pos _).le))

/-- **Corollary 4.5 (`main.tex` lines 387–403)**: for `0 < ε < 1/10`,
there exists `N₀` such that for all `n ≥ N₀` and every vertex `v` with `(1 - ε / 16) d̄ ≤ deg(v)`,
`HasPropertyPpBar` holds with probability `≥ 1 - exp (-aksLem2Const ε C * n)`. -/
theorem bondMeasure_real_hasPropertyPpBar_akmCor2Bar (C : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 10) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
        (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
        (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
        ∀ (v : ∀ j, V j),
          (1 - ε / 16) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
          1 - Real.exp (-aksLem2Const ε C * (n : ℝ)) ≤
            ((piBoxProd G).bondMeasure
              (clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree))).real
              {ω | HasPropertyPpBar G C ε (aksLem1Const ε) ω v} := by
  classical
  by_cases hC0 : C = 0
  · subst hC0; exact ⟨1, fun n hn _ _ _ G _ _ hedge hmax _ _ ↦
      False.elim (by have := one_le_of_maxDegree_le hn hedge hmax; omega)⟩
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hc₂_pos : 0 < aksLem2Const ε C := aksLem2Const_pos hε0 hC1
  let c₂ : ℝ := aksLem2Const ε C
  refine ⟨max ⌈192 * (C : ℝ) / ε⌉₊ (max ⌈32 / ε⌉₊ (max ⌈1 / c₂⌉₊ ⌈4 / c₂ ^ 3⌉₊)),
    fun n hn V _ _ G _ hconn hedge hmax v hv ↦ ?_⟩
  have hn192 : 192 * (C : ℝ) ≤ ε * (n : ℝ) :=
    (div_le_iff₀' hε0).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn)))
  have hrest := (le_max_right _ _).trans hn
  have hn32 : 32 / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hrest))
  have hn_c₂1 : ⌈1 / c₂⌉₊ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hrest
  have hn_c₂3 : ⌈4 / c₂ ^ 3⌉₊ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hrest
  have hn2 : 2 ≤ n := (by exact_mod_cast (show (1 : ℝ) < 32 / ε by
    rw [lt_div_iff₀ hε0]; linarith only [hε1]).trans_le (Nat.le_ceil _) : 2 ≤ ⌈32 / ε⌉₊).trans
    ((le_max_left _ _).trans hrest)
  have _ := discreteMeasurableSpace_pi_bool (piBoxProd G).edgeSet
  let p := clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree)
  choose u hu using fun i : Fin n ↦
    exists_adj_of_connected_of_edgeSet_nonempty (hconn i) (hedge i) (v i)
  have hu_ne (i : Fin n) : u i ≠ v i := fun heq ↦ (G i).loopless.irrefl (v i) (heq ▸ hu i)
  let m_low : ℕ := ⌊3 * ε * (n : ℝ) / (64 * (C : ℝ))⌋₊
  let m_high : ℕ := ⌊ε * (n : ℝ) / (12 * (C : ℝ))⌋₊
  let M : ℕ := ⌈ε * (n : ℝ) / (17 * (C : ℝ))⌉₊
  let k₀ : ℕ := ⌈aksLem1Const ε * ε * (n : ℝ) / (64 * (C : ℝ))⌉₊
  have hm_low_le : (m_low : ℝ) ≤ 3 * ε * (n : ℝ) / (64 * (C : ℝ)) := Nat.floor_le (by positivity)
  have hfl_low : 3 * ε * (n : ℝ) < ((m_low : ℝ) + 1) * (64 * (C : ℝ)) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hm_low_ge : 5 * ε * (n : ℝ) / (128 * (C : ℝ)) ≤ (m_low : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hfl_low, hn192])
  have hm_low_len : ε * (n : ℝ) / (32 * (C : ℝ)) ≤ ((m_low - 0 : ℕ) : ℝ) := by
    rw [Nat.sub_zero, div_le_iff₀ (by positivity)]; linarith only [hfl_low, hn192]
  have hm_high_le : (m_high : ℝ) ≤ ε * (n : ℝ) / (12 * (C : ℝ)) := Nat.floor_le (by positivity)
  have hm_high_half : (m_high : ℝ) ≤ (n : ℝ) / 2 := hm_high_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε0, hε1, hC1_r, Nat.cast_nonneg (α := ℝ) n])
  have hfl_high : ε * (n : ℝ) < ((m_high : ℝ) + 1) * (12 * (C : ℝ)) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hm_low_mul : (m_low : ℝ) * (64 * (C : ℝ)) ≤ 3 * ε * (n : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hm_low_le
  have hm_low_high : m_low ≤ m_high := by
    exact_mod_cast (le_of_mul_le_mul_right (by linarith only [hm_low_mul, hfl_high, hn192] :
      (m_low : ℝ) * (192 * (C : ℝ)) ≤ (m_high : ℝ) * (192 * (C : ℝ))) (by positivity))
  have hm_low_half : (m_low : ℝ) ≤ (n : ℝ) / 2 := (Nat.cast_le.mpr hm_low_high).trans hm_high_half
  have hm_high_len : ε * (n : ℝ) / (32 * (C : ℝ)) ≤ ((m_high - m_low : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm_low_high, div_le_iff₀ (by positivity)]
    linarith only [hm_low_mul, hfl_high, hn192]
  have hcard_high : ⌈8 / ε⌉₊ ≤ n - m_high := ceil_eight_div_le_sub hε0 hε1 hn32 hm_high_half
  have hM_lt : (M : ℝ) < ε * (n : ℝ) / (17 * (C : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_le_cell : (M : ℝ) ≤ ε * (n : ℝ) / (8 * (C : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (M : ℝ) * (17 * (C : ℝ)) < ε * (n : ℝ) + 17 * (C : ℝ) :=
      (mul_lt_mul_of_pos_right hM_lt (by positivity : 0 < 17 * (C : ℝ))).trans_eq (by field_simp)
    nlinarith [h1, hn192, hC1_r, Nat.cast_nonneg (α := ℝ) M]
  have hk₀_le_n : k₀ ≤ n := Nat.ceil_le.mpr ((by
    have hε2 : ε * ε ≤ 1 := by nlinarith only [hε0, hε1]
    rw [aksLem1Const_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε2, hC1_r, Nat.cast_nonneg (α := ℝ) n] :
    aksLem1Const ε * ε * (n : ℝ) / (64 * (C : ℝ)) ≤ (n : ℝ) / 2).trans
    (half_le_self (Nat.cast_nonneg n)))
  have hM_le_n : M ≤ n := Nat.ceil_le.mpr ((by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε0, hε1, hC1_r, Nat.cast_nonneg (α := ℝ) n] :
    ε * (n : ℝ) / (17 * (C : ℝ)) ≤ (n : ℝ) / 2).trans (half_le_self (Nat.cast_nonneg n)))
  have hslice_high := slice_conditions_of_degree_ge G hconn hedge hmax hε0 hε1 hC1 hn2
    (α := 1 / 16) (β := 1 / 12) (by norm_num) (by norm_num) (γ := 0) (by positivity)
    (hm_high_le.trans_eq (by ring)) hm_high_half (by nlinarith only [hε0, hε1, sq_nonneg ε])
    v (le_trans (le_of_eq (by ring)) hv)
  have hhigh_prob := bondMeasure_real_hasPropertyPp_range G hconn hedge hmax hε0 hε1 v
    (by exact_mod_cast hm_high_half.trans (half_le_self (Nat.cast_nonneg n))) u
    (fun i _ _ ↦ hu i) p hcard_high hm_high_len (fun i _ hi ↦ hslice_high i hi)
  let E_high := edgesInSliceRange G v u m_low m_high
  let GoodHigh : Set ((piBoxProd G).edgeSet → Bool) :=
    {ω | HasSliceRangeCells G C ε (aksLem1Const ε) v u m_low m_high ω}
  let G_high : Set (E_high → Bool) :=
    {η | (splitSetMeasurableEquiv E_high).symm (η, fun _ ↦ false) ∈ GoodHigh}
  have _ := discreteMeasurableSpace_pi_bool E_high
  have hG_high_compl : (bernoulliHomMeasure E_high p).real G_highᶜ ≤
      Real.exp (-aksLem1Const ε * ((m_high - m_low : ℕ) : ℝ) / 8) := by
    rw [measureReal_compl .of_discrete, probReal_univ, bondMeasure_real_eq_of_eqOn_splitSet
      (piBoxProd G) p E_high GoodHigh
      (fun _ _ h ↦ hasSliceRangeCells_iff_of_eqOn _ _ _ _ _ _ _ _ h)]
    linarith only [hhigh_prob]
  let BadAll : Set ((piBoxProd G).edgeSet → Bool) :=
    {ω | ¬ HasPropertyPpBar G C ε (aksLem1Const ε) ω v}
  have hpt_bound : ∀ η : E_high → Bool, (bernoulliHomMeasure (E_highᶜ : Set (piBoxProd G).edgeSet)
      p).real {ω' | (splitSetMeasurableEquiv E_high).symm (η, ω') ∈ BadAll} ≤
      G_highᶜ.indicator (fun _ ↦ (1 : ℝ)) η +
        ((k₀ * M : ℕ) : ℝ) * Real.exp (-aksLem1Const ε * (m_low : ℝ) / 8) := fun η ↦ by
    by_cases hη : η ∈ G_high
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hη), zero_add]
      exact akmCor2Bar_goodHigh_pointwise G hconn hedge hmax hC1 hε0 hε1 hn2 hn192 v hv u hu
        hu_ne hm_low_le hm_low_half hm_low_len (hcard_high.trans (by omega))
        (Nat.ceil_pos.mpr (by positivity)) hM_lt hM_le_cell rfl rfl hη
    · rw [Set.indicator_of_mem hη]
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans
        (le_add_of_nonneg_right (by positivity))
  have hint_bad : ((piBoxProd G).bondMeasure p).real BadAll ≤
      Real.exp (-aksLem1Const ε * ((m_high - m_low : ℕ) : ℝ) / 8) +
        ((k₀ * M : ℕ) : ℝ) * Real.exp (-aksLem1Const ε * (m_low : ℝ) / 8) := by
    rw [bondMeasure_real_splitSet (piBoxProd G) p E_high BadAll]
    have h_int := integral_mono (μ := bernoulliHomMeasure E_high p) Integrable.of_finite
      Integrable.of_finite hpt_bound
    rw [integral_add Integrable.of_finite (integrable_const _),
      show (∫ η : E_high → Bool, G_highᶜ.indicator (fun _ ↦ (1 : ℝ)) η
          ∂bernoulliHomMeasure E_high p) = (bernoulliHomMeasure E_high p).real G_highᶜ from
        integral_indicator_one .of_discrete, integral_const, probReal_univ, one_smul] at h_int
    linarith only [h_int, hG_high_compl]
  have hterm1 : Real.exp (-aksLem1Const ε * ((m_high - m_low : ℕ) : ℝ) / 8) ≤
      Real.exp (-2 * c₂ * (n : ℝ)) := Real.exp_le_exp.mpr (by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_high_len
      (aksLem1Const_pos hε0).le) (by norm_num : (0 : ℝ) ≤ 8)
    have h2 : 2 * c₂ * (n : ℝ) = aksLem1Const ε * (ε * (n : ℝ) / (32 * (C : ℝ))) / 8 := by
      dsimp [c₂]; rw [aksLem2Const_def]; ring
    linarith only [h1, h2])
  have hterm2 : ((k₀ * M : ℕ) : ℝ) * Real.exp (-aksLem1Const ε * (m_low : ℝ) / 8) ≤
      ((n : ℝ) ^ 2) * Real.exp (-(5 / 2 : ℝ) * c₂ * (n : ℝ)) := mul_le_mul (by
    rw [Nat.cast_mul, sq]; exact mul_le_mul (Nat.cast_le.mpr hk₀_le_n) (Nat.cast_le.mpr hM_le_n)
      (by positivity) (by positivity)) (Real.exp_le_exp.mpr (by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_low_ge
      (aksLem1Const_pos hε0).le) (by norm_num : (0 : ℝ) ≤ 8)
    have h2 : (5 / 2 : ℝ) * c₂ * (n : ℝ) =
        aksLem1Const ε * (5 * ε * (n : ℝ) / (128 * (C : ℝ))) / 8 := by
      dsimp [c₂]; rw [aksLem2Const_def]; ring
    linarith only [h1, h2])) (Real.exp_pos _).le (sq_nonneg _)
  have hbad_le := hint_bad.trans ((add_le_add hterm1 hterm2).trans
    (exp_tail_bound_akmCor2Bar hc₂_pos hn_c₂1 hn_c₂3))
  rw [show BadAll = ({ω | HasPropertyPpBar G C ε (aksLem1Const ε) ω v})ᶜ from rfl,
    measureReal_compl .of_discrete, probReal_univ] at hbad_le
  linarith only [hbad_le]

/-- Asymptotic `(c₂ + o(1))` form of Corollary 4.5 (`main.tex` lines 387–403). -/
theorem bondMeasure_real_hasPropertyPpBar_akmCor2Bar_asymptotic (C : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 10) :
    ∃ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
        (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
        (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
        ∀ (v : ∀ j, V j),
          (1 - ε / 16) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
          1 - Real.exp (-(aksLem2Const ε C + r n) * (n : ℝ)) ≤
            ((piBoxProd G).bondMeasure
              (clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree))).real
              {ω | HasPropertyPpBar G C ε (aksLem1Const ε) ω v} := by
  obtain ⟨N₀, hN₀⟩ := bondMeasure_real_hasPropertyPpBar_akmCor2Bar C hε0 hε1
  exact ⟨fun _ ↦ 0, tendsto_const_nhds, N₀, fun n hn _ _ _ G _ hconn hedge hmax v hv ↦ by
    simpa using hN₀ n hn G hconn hedge hmax v hv⟩

end PropertyPpBarAndCorollary45

end Papers.arxiv_2103_07325

end
