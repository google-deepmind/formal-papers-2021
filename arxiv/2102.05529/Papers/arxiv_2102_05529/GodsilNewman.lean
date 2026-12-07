module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem H. Haemers, "Hoffman's ratio bound",
   arXiv:2102.05529 (v2), https://arxiv.org/abs/2102.05529. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.QuotientInterlacing
public import PaperLib.Combinatorics.SpectralGraph.RatioIndependence
public import Papers.arxiv_2102_05529.InterlacingApplications

import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Godsil–Newman Laplacian Ratio Bound, Equality Analysis, and Counterexample

Formalizes the Laplacian quotient-interlacing portion of Section 4 (*Interlacing eigenvalues*) of
Willem H. Haemers, *"Hoffman's ratio bound"* (`arXiv:2102.05529v2`, submitted `2021-02-10`,
`main.tex` lines 228–242) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Quotient matrix of `G.lapMatrix ℝ` on a coclique partition `(C, Cᶜ)`
   (`godsil_newman_quotient_coclique`).
2. Godsil–Newman's Laplacian ratio bound `α(G) ≤ n(1 - δ/φ)` (`godsil_newman_bound_of_isIndepSet`,
   `godsil_newman_bound`) and its regular specialization (`godsil_newman_regular_eq_hoffman`).
3. Sharp repaired equality characterization via Laplacian equitability
   (`godsil_newman_eq_lapEquitable`) and full adjacency equitability in the regular case
   (`godsil_newman_eq_regular_adjEquitable`).
4. Concrete `Fin 6` counterexample `(K₃ ⊔ P₃)ᶜ` (`godsilNewmanCounterexample_spec`) and universal
   disproof (`not_godsil_newman_eq_adjEquitable`) of the source equality remark at
   `main.tex:237`.

## Formalization Notes

Line 237 of `main.tex` states that equality in Godsil–Newman's
bound yields the same conclusion as equality in Eq. (3). While equality forces Laplacian
equitability (`godsil_newman_eq_lapEquitable`), `Cᶜ`-internal degrees need not be constant,
refuted by `godsilNewmanCounterexample_spec` and `not_godsil_newman_eq_adjEquitable`. See
`Papers/arxiv_2102_05529/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Papers.arxiv_2102_05529

/-! ### 1. Private Laplacian and Partition Helpers -/

section PrivateHelpers

private lemma twoPart_surjective {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    Function.Surjective (fun v : V ↦ if v ∈ S then (0 : Fin 2) else 1) := by
  intro b; fin_cases b
  · obtain ⟨u, hu⟩ := hSne; exact ⟨u, by simp [hu]⟩
  · have hcompl : (Sᶜ : Finset V).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hSuniv
    obtain ⟨v, hv⟩ := hcompl; exact ⟨v, by simp [Finset.mem_compl.mp hv]⟩

private lemma filter_twoPart {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (Finset.univ.filter fun v : V ↦ (if v ∈ S then (0 : Fin 2) else 1) = 0) = S ∧
      (Finset.univ.filter fun v : V ↦ (if v ∈ S then (0 : Fin 2) else 1) = 1) = Sᶜ := by
  constructor <;> ext v <;> by_cases hv : v ∈ S <;> simp [hv]

private lemma card_sub_pos_of_ne_univ {V : Type*} [Fintype V] {S : Finset V}
    (hSuniv : S ≠ Finset.univ) : 0 < (Fintype.card V : ℝ) - S.card :=
  sub_pos.mpr (Nat.cast_lt.mpr (by
    rw [← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSuniv)))

private lemma twoPart_quotient_bal {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) {S : Finset V} (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    let π : V → Fin 2 := fun v ↦ if v ∈ S then 0 else 1
    (S.card : ℝ) * Matrix.quotientMatrix π M 0 1 =
      ((Fintype.card V : ℝ) - S.card) * Matrix.quotientMatrix π M 1 0 := by
  intro π; have hfilt := filter_twoPart S; have hnc_pos := card_sub_pos_of_ne_univ hSuniv
  have hc_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  rw [Matrix.quotientMatrix_apply, Matrix.quotientMatrix_apply, hfilt.1, hfilt.2,
    Finset.card_compl, Nat.cast_sub S.card_le_univ, mul_div_cancel₀ _ hc_pos.ne',
    mul_div_cancel₀ _ hnc_pos.ne', Finset.sum_comm (f := fun i j ↦ M i j)]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hM.apply u v

private lemma twoPart_quotient_row_sum {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {S : Finset V} (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) {c : ℝ}
    (hrow : ∀ u : V, (∑ v ∈ S, M u v) + ∑ v ∈ Sᶜ, M u v = c) :
    let π : V → Fin 2 := fun v ↦ if v ∈ S then 0 else 1
    let B := Matrix.quotientMatrix π M
    B 0 0 + B 0 1 = c ∧ B 1 0 + B 1 1 = c := by
  intro π B; have hfilt := filter_twoPart S; have hnc_pos := card_sub_pos_of_ne_univ hSuniv
  have hm_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  constructor <;> dsimp only [B] <;>
    rw [Matrix.quotientMatrix_apply, Matrix.quotientMatrix_apply, hfilt.1, hfilt.2, ← add_div,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_const,
      nsmul_eq_mul]
  · exact mul_div_cancel_left₀ c hm_pos.ne'
  · rw [Finset.card_compl, Nat.cast_sub S.card_le_univ]; exact mul_div_cancel_left₀ c hnc_pos.ne'

private lemma not_univ_of_isIndepSet_of_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) {C : Finset V} (hC : G.IsIndepSet (C : Set V)) : C ≠ Finset.univ := fun hU ↦
  hG (by ext u v; simp only [SimpleGraph.bot_adj, iff_false]
         exact fun huv ↦ hC (by simp [hU]) (by simp [hU]) (G.ne_of_adj huv) huv)

private lemma ne_bot_of_regular_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) : G ≠ ⊥ := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hdeg : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq u]; exact hk
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg
  exact fun h0 ↦ by have hadj := (G.mem_neighborFinset u w).mp hw; rw [h0] at hadj; exact hadj

private lemma sum_adjMatrix_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (T : Finset V) :
    ∑ v ∈ T, G.adjMatrix ℝ u v = ((G.neighborFinset u ∩ T).card : ℝ) := by
  have hterm : ∀ v ∈ T, G.adjMatrix ℝ u v = if v ∈ G.neighborFinset u then (1 : ℝ) else 0 :=
    fun v _ ↦ by simp [SimpleGraph.adjMatrix_apply, G.mem_neighborFinset]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const,
    nsmul_eq_mul, mul_one]

private lemma coclique_neighbor_in_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} (hC : G.IsIndepSet (C : Set V))
    {u : V} (hu : u ∈ C) : (G.neighborFinset u ∩ C).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw; rw [Finset.mem_inter, G.mem_neighborFinset] at hw
  exact hC hu hw.2 (G.ne_of_adj hw.1) hw.1

private lemma minDegree_le_avg_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Finset V} (hCne : C.Nonempty) :
    (G.minDegree : ℝ) ≤ (∑ u ∈ C, (G.degree u : ℝ)) / C.card := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hCne.card_pos)]
  exact_mod_cast (show G.minDegree * C.card ≤ ∑ u ∈ C, G.degree u by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u _ ↦ G.minDegree_le_degree u)

private lemma mul_minDegree_le_sub_one_mul_maxLap {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤
      ((Fintype.card V : ℝ) - 1) * G.maxLapEigenvalue := by
  classical
  have hsum_deg : (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
    exact_mod_cast (show Fintype.card V * G.minDegree ≤ ∑ v : V, G.degree v by
      rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v)
  let hL := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have htr_eig : (G.lapMatrix ℝ).trace = ∑ i : Fin (Fintype.card V), hL.eigenvalues₀ i := by
    rw [← (Fintype.sum_equiv e (fun i ↦ hL.eigenvalues₀ i) (fun v ↦ hL.eigenvalues v)
      (fun i ↦ by simp [Matrix.IsHermitian.eigenvalues, e])).symm]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hL.trace_eq_sum_eigenvalues
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlast0 : hL.eigenvalues₀ last = 0 := by
    rw [show last = Fin.rev ⟨0, Fintype.card_pos⟩ by ext; simp [last, Fin.val_rev]]
    simpa [G.ascLapEigenvalue_apply] using G.ascLapEigenvalue_zero
  have hsum_erase : ∑ i ∈ Finset.univ.erase last, hL.eigenvalues₀ i ≤
      ((Fintype.card V : ℝ) - 1) * G.maxLapEigenvalue := by
    calc ∑ i ∈ Finset.univ.erase last, hL.eigenvalues₀ i
        ≤ ∑ _i ∈ Finset.univ.erase last, G.maxLapEigenvalue := Finset.sum_le_sum fun i _ ↦ by
            rw [G.maxLapEigenvalue_def, dite_eq_left_of_eq_true (eq_true Fintype.card_pos)]
            exact hL.eigenvalues₀_antitone (Nat.zero_le _)
      _ = ((Fintype.card V : ℝ) - 1) * G.maxLapEigenvalue := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last), hlast0, zero_add] at htr_eig
  have htr : (G.lapMatrix ℝ).trace = ∑ v : V, (G.degree v : ℝ) := by
    simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  exact hsum_deg.trans (htr.symm.trans_le (htr_eig.trans_le hsum_erase))

private lemma eigenvalues₀_eq_of_orthonormalBasis {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) : hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)); let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := PiLp.ext fun x ↦ by
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]; exact congr_fun (hBeig (e.symm j)) x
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
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise; simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma maxLapEigenvalue_eq_sub_last_adjMatrix_of_regular {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    G.maxLapEigenvalue = (k : ℝ) - (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B := hA.eigenvectorBasis.reindex (e.symm.trans Fin.revPerm)
  let lam : Fin (Fintype.card V) → ℝ := fun j ↦ (k : ℝ) - hA.eigenvalues₀ j.rev
  have hL_eq : G.lapMatrix ℝ = (k : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
    ext u v; simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, SimpleGraph.degMatrix, Matrix.diagonal_apply, hreg.degree_eq u]
    split_ifs <;> simp
  have hBeig : ∀ j : Fin (Fintype.card V), G.lapMatrix ℝ *ᵥ ⇑(B j) = lam j • ⇑(B j) := fun j ↦ by
    have hev : G.adjMatrix ℝ *ᵥ ⇑(B j) = hA.eigenvalues₀ j.rev • ⇑(B j) := by
      rw [show (⇑(B j) : V → ℝ) = ⇑(hA.eigenvectorBasis (e j.rev)) from
        congrArg WithLp.ofLp (by simp [B])]
      simpa [Matrix.IsHermitian.eigenvalues, e] using hA.mulVec_eigenvectorBasis (e j.rev)
    rw [hL_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hev]
    ext v; simp [lam, sub_mul]
  rw [G.maxLapEigenvalue_def, dite_eq_left_of_eq_true (eq_true Fintype.card_pos),
    eigenvalues₀_eq_of_orthonormalBasis (G.isHermitian_lapMatrix ℝ) B lam (fun _ _ hij ↦
      sub_le_sub_left (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)) _) hBeig]
  simp only [lam]; congr 2

end PrivateHelpers

/-! ### 2. Godsil–Newman Laplacian Interlacing Bound, Equality, and `Fin 6` Counterexample -/

section GodsilNewmanInterlacing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quotient matrix structure for `G.lapMatrix ℝ` partitioned by a nonempty proper coclique
`C : Finset V`. -/
theorem godsil_newman_quotient_coclique (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset V} (hC : G.IsIndepSet (C : Set V))
    (hCne : C.Nonempty) (hCuniv : C ≠ Finset.univ) :
    let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
    let B := Matrix.quotientMatrix π (G.lapMatrix ℝ)
    let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π
      (G.isHermitian_lapMatrix ℝ)
    let c : ℝ := C.card; let n : ℝ := Fintype.card V
    B 0 0 = (∑ u ∈ C, (G.degree u : ℝ)) / c ∧ B 0 1 = -B 0 0 ∧
      B 1 1 = c * B 0 0 / (n - c) ∧ B 1 0 = -B 1 1 ∧ B *ᵥ ![1, 1] = 0 ∧
      hQ.eigenvalues₀ ⟨1, by decide⟩ = 0 ∧
      hQ.eigenvalues₀ ⟨0, by decide⟩ = n * B 0 0 / (n - c) := by
  intro π B hQ c n; have hfilt := filter_twoPart C
  have hc_pos : 0 < c := Nat.cast_pos.mpr hCne.card_pos
  have hnc_pos := card_sub_pos_of_ne_univ hCuniv
  have hB00 : B 0 0 = (∑ u ∈ C, (G.degree u : ℝ)) / c := by
    dsimp only [B, c]; rw [Matrix.quotientMatrix_apply, hfilt.1]; congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [Finset.sum_eq_single u]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
    · intro v hv hvu; have hnadj : ¬ G.Adj u v := hC hu hv hvu.symm
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hvu.symm,
        hnadj]
    · intro huC; exact absurd hu huC
  have hzero_row : ∀ u : V, (∑ v ∈ C, G.lapMatrix ℝ u v) + ∑ v ∈ Cᶜ, G.lapMatrix ℝ u v = 0 :=
    fun u ↦ by
      rw [Finset.sum_add_sum_compl]
      simpa [Matrix.mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) u
  obtain ⟨hB_row0, hB_row1⟩ := twoPart_quotient_row_sum hCne hCuniv hzero_row
  change B 0 0 + B 0 1 = 0 at hB_row0; change B 1 0 + B 1 1 = 0 at hB_row1
  have hB01 : B 0 1 = -B 0 0 := by linarith only [hB_row0]
  have hB10 : B 1 0 = -B 1 1 := by linarith only [hB_row1]
  have hbal := twoPart_quotient_bal (G.isSymm_lapMatrix ℝ) hCne hCuniv
  have hB11 : B 1 1 = c * B 0 0 / (n - c) := by
    change c * B 0 1 = (n - c) * B 1 0 at hbal
    rw [hB01, hB10] at hbal; rw [eq_div_iff hnc_pos.ne', mul_comm]; linarith only [hbal]
  have hB1 : B *ᵥ ![1, 1] = 0 := by
    ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.zero_apply]
    · exact hB_row0
    · exact hB_row1
  obtain ⟨hμ_le, _, htr_eq, hdet_eq⟩ :=
    twoPartQuotient_charpoly_trace_det (twoPart_surjective hCne hCuniv) (G.isHermitian_lapMatrix ℝ)
  have htrB : B.trace = n * B 0 0 / (n - c) := by
    rw [Matrix.trace_fin_two, hB11]; dsimp only [c, n]; field_simp [hnc_pos.ne']; ring
  have hμ_prod0 : hQ.eigenvalues₀ ⟨0, by decide⟩ * hQ.eigenvalues₀ ⟨1, by decide⟩ = 0 := by
    have hdet0 : B.det = 0 := by rw [Matrix.det_fin_two, hB01, hB10]; ring
    rw [← hdet_eq]; exact hdet0
  have hμ₁_eq : hQ.eigenvalues₀ ⟨1, by decide⟩ = 0 := by
    have htr_nn : 0 ≤ B.trace := by
      rw [htrB]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by
        rw [hB00]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hc_pos.le))
        hnc_pos.le
    rcases mul_eq_zero.mp hμ_prod0 with h0 | h1
    · linarith only [hμ_le, h0, show (0 : ℝ) ≤ hQ.eigenvalues₀ ⟨1, by decide⟩ by
        linarith only [htr_eq, htrB, htr_nn, h0]]
    · exact h1
  exact ⟨hB00, hB01, hB11, hB10, hB1, hμ₁_eq, by linarith only [htr_eq, htrB, hμ₁_eq]⟩

omit [DecidableEq V] in
/-- **Godsil–Newman Laplacian ratio bound** for any independent set `C` of `G ≠ ⊥`. -/
theorem godsil_newman_bound_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {C : Finset V} (hC : G.IsIndepSet (C : Set V)) :
    0 < G.maxLapEigenvalue ∧
      (C.card : ℝ) ≤ (Fintype.card V : ℝ) * (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue) := by
  classical
  have hφ_pos := SimpleGraph.maxLapEigenvalue_pos_of_ne_bot hG; refine ⟨hφ_pos, ?_⟩
  have : Nonempty V := SimpleGraph.nonempty_of_ne_bot hG
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_le_φ : (G.minDegree : ℝ) ≤ G.maxLapEigenvalue := by
    nlinarith only [mul_minDegree_le_sub_one_mul_maxLap (G := G),
      SimpleGraph.maxLapEigenvalue_nonneg G, hn_pos]
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hn_pos.le (sub_nonneg.mpr ((div_le_one hφ_pos).mpr hδ_le_φ))
  · have hCuniv := not_univ_of_isIndepSet_of_ne_bot hG hC
    let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1; have hπ := twoPart_surjective hCne hCuniv
    let hL := G.isHermitian_lapMatrix ℝ
    obtain ⟨hB00, _, _, _, _, _, hμ₀_eq⟩ := godsil_newman_quotient_coclique G hC hCne hCuniv
    obtain ⟨hinter, _⟩ := twoPartQuotient_interlacing_and_equitable hπ hL
    have hφ_eq : G.maxLapEigenvalue = hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [G.maxLapEigenvalue_def, dite_eq_left_of_eq_true (eq_true Fintype.card_pos)]
    have hμ₀_le_φ : (Fintype.card V : ℝ) * ((∑ u ∈ C, (G.degree u : ℝ)) / C.card) /
        ((Fintype.card V : ℝ) - C.card) ≤ G.maxLapEigenvalue := by
      rw [← hB00, ← hμ₀_eq, hφ_eq]; exact hinter.2.1
    have hnc_pos := card_sub_pos_of_ne_univ hCuniv
    have h2 := (div_le_iff₀ hnc_pos).mp ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (minDegree_le_avg_degree G hCne) hn_pos.le)
      hnc_pos.le).trans hμ₀_le_φ)
    have h3 := (le_div_iff₀ hφ_pos).mpr (show (C.card : ℝ) * G.maxLapEigenvalue ≤
      (Fintype.card V : ℝ) * (G.maxLapEigenvalue - G.minDegree) by linarith only [h2])
    exact h3.trans_eq (by field_simp [hφ_pos.ne'])

omit [DecidableEq V] in
/-- **Godsil–Newman Laplacian ratio bound** (`α(G) ≤ |V| * (1 - δ / φ)`) for `G ≠ ⊥`. -/
theorem godsil_newman_bound {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    0 < G.maxLapEigenvalue ∧
      (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue) := by
  have : Nonempty V := SimpleGraph.nonempty_of_ne_bot hG
  obtain ⟨C, hC⟩ := G.exists_isNIndepSet_indepNum
  simpa [hC.card_eq] using godsil_newman_bound_of_isIndepSet hG hC.isIndepSet

/-- **Regular reduction of Godsil–Newman's bound**: reduces `|V| * (1 - δ / φ)` to Hoffman. -/
theorem godsil_newman_regular_eq_hoffman [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    G.minDegree = k ∧ G.maxLapEigenvalue = (k : ℝ) - lamN ∧
      (Fintype.card V : ℝ) * (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue) =
        -(Fintype.card V : ℝ) * lamN / ((k : ℝ) - lamN) := by
  intro hA lamN; have hmin := hreg.minDegree_eq
  have hφ := maxLapEigenvalue_eq_sub_last_adjMatrix_of_regular hreg
  have hlamN_lt := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  have hden_ne : (k : ℝ) - lamN ≠ 0 := by
    dsimp only [lamN]; linarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk]
  refine ⟨hmin, hφ, ?_⟩; rw [hmin]; dsimp only [lamN] at hφ hden_ne ⊢; rw [hφ]
  field_simp [hden_ne]; ring

/-- **Sharp repaired equality characterization for Godsil–Newman's bound**. -/
theorem godsil_newman_eq_lapEquitable {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {C : Finset V} (hC : G.IsIndepSet (C : Set V))
    (heq : (C.card : ℝ) = (Fintype.card V : ℝ) * (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue)) :
    let _ := SimpleGraph.nonempty_of_ne_bot hG; let hL := G.isHermitian_lapMatrix ℝ
    let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
    let B := Matrix.quotientMatrix π (G.lapMatrix ℝ)
    let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hL
    C.Nonempty ∧ C ≠ Finset.univ ∧ 0 < G.minDegree ∧
      hQ.eigenvalues₀ ⟨0, by decide⟩ = G.maxLapEigenvalue ∧ hQ.eigenvalues₀ ⟨1, by decide⟩ = 0 ∧
      Matrix.IsEquitablePartition π B (G.lapMatrix ℝ) ∧
      (∀ u ∈ C, (G.neighborFinset u ∩ C).card = 0 ∧
        (G.neighborFinset u ∩ Cᶜ).card = G.minDegree ∧ G.degree u = G.minDegree) ∧
      (∀ v ∉ C, ((G.neighborFinset v ∩ C).card : ℝ) =
        (C.card : ℝ) * (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - (C.card : ℝ))) := by
  have : Nonempty V := SimpleGraph.nonempty_of_ne_bot hG; dsimp only
  have hφ_pos := SimpleGraph.maxLapEigenvalue_pos_of_ne_bot hG
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hCuniv := not_univ_of_isIndepSet_of_ne_bot hG hC
  have hnc_pos := card_sub_pos_of_ne_univ hCuniv
  have hδ_pos : 0 < G.minDegree := by
    by_contra! hδ0; have h0 : G.minDegree = 0 := by omega
    rw [h0, Nat.cast_zero, zero_div, sub_zero, mul_one] at heq; linarith only [heq, hnc_pos]
  have hCne : C.Nonempty := by
    by_contra hCempty; rw [Finset.not_nonempty_iff_eq_empty] at hCempty
    rw [hCempty, Finset.card_empty, Nat.cast_zero] at heq
    have hδ_eq_φ : (G.minDegree : ℝ) = G.maxLapEigenvalue := by
      have h1 : 1 - (G.minDegree : ℝ) / G.maxLapEigenvalue = 0 :=
        (mul_eq_zero.mp heq.symm).resolve_left hn_pos.ne'
      field_simp [hφ_pos.ne'] at h1; linarith only [h1]
    nlinarith only [mul_minDegree_le_sub_one_mul_maxLap (G := G), hδ_eq_φ, hφ_pos]
  let hL := G.isHermitian_lapMatrix ℝ; let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
  have hπ := twoPart_surjective hCne hCuniv; let B := Matrix.quotientMatrix π (G.lapMatrix ℝ)
  let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hL
  obtain ⟨hB00, _, hB11, hB10, _, hμ₁_eq, hμ₀_eq⟩ :=
    godsil_newman_quotient_coclique G hC hCne hCuniv
  obtain ⟨hinter, heq_fn⟩ := twoPartQuotient_interlacing_and_equitable hπ hL
  have hφ_eq : G.maxLapEigenvalue = hL.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [G.maxLapEigenvalue_def, dite_eq_left_of_eq_true (eq_true Fintype.card_pos)]
  have hlast_eq : hL.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
    rw [show (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card V)) = Fin.rev ⟨0, Fintype.card_pos⟩ by ext; simp [Fin.val_rev]]
    simpa [G.ascLapEigenvalue_apply] using G.ascLapEigenvalue_zero
  have hφ_rel : (Fintype.card V : ℝ) * (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - C.card) =
      G.maxLapEigenvalue := by
    rw [div_eq_iff hnc_pos.ne']
    linarith only [show (C.card : ℝ) * G.maxLapEigenvalue =
        (Fintype.card V : ℝ) * (G.maxLapEigenvalue - G.minDegree) by
      rw [heq]; field_simp [hφ_pos.ne']]
  change B 0 0 = _ at hB00; change B 1 0 = -B 1 1 at hB10
  change hQ.eigenvalues₀ ⟨0, by decide⟩ =
    (Fintype.card V : ℝ) * B 0 0 / ((Fintype.card V : ℝ) - C.card) at hμ₀_eq
  change B 1 1 = (C.card : ℝ) * B 0 0 / ((Fintype.card V : ℝ) - C.card) at hB11
  have hμ₀_eq_φ : hQ.eigenvalues₀ ⟨0, by decide⟩ = G.maxLapEigenvalue := by
    refine le_antisymm (hφ_eq ▸ hinter.2.1) ?_; rw [← hφ_rel, hμ₀_eq, hB00]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (minDegree_le_avg_degree G hCne) hn_pos.le) hnc_pos.le
  have hB00_eq_δ : B 0 0 = (G.minDegree : ℝ) := mul_left_cancel₀ hn_pos.ne'
    ((div_left_inj₀ hnc_pos.ne').mp (by rw [← hμ₀_eq, hμ₀_eq_φ, hφ_rel]))
  have hB10_eq : B 1 0 =
      -((C.card : ℝ) * (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - C.card)) := by
    rw [hB10, hB11, hB00_eq_δ]
  obtain ⟨heq_part, _⟩ :=
    heq_fn (Or.inr (Or.inl ⟨hμ₀_eq_φ.trans hφ_eq, hμ₁_eq.trans hlast_eq.symm⟩))
  have hfilt := filter_twoPart C
  refine ⟨hCne, hCuniv, hδ_pos, hμ₀_eq_φ, hμ₁_eq, heq_part, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have h_in_C := coclique_neighbor_in_eq_zero hC hu
    have hrow0 := heq_part u 0; simp only [hu, ↓reduceIte] at hrow0; rw [hfilt.1] at hrow0
    have hsum_L : ∑ w ∈ C, G.lapMatrix ℝ u w = (G.degree u : ℝ) := by
      rw [Finset.sum_eq_single u]
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
      · intro w hw hwu; have hnadj : ¬ G.Adj u w := hC hu hw hwu.symm
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hwu.symm,
          hnadj]
      · intro huC; exact absurd hu huC
    change _ = B 0 0 at hrow0; rw [hsum_L, hB00_eq_δ] at hrow0
    have hdeg_eq : G.degree u = G.minDegree := by exact_mod_cast hrow0
    have h_out_nat : (G.neighborFinset u ∩ Cᶜ).card = G.minDegree := by
      rw [← Finset.sdiff_eq_inter_compl]
      have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset u) C
      rw [G.card_neighborFinset_eq_degree, hdeg_eq, h_in_C, zero_add] at hsplit; exact hsplit
    exact ⟨h_in_C, h_out_nat, hdeg_eq⟩
  · have hrow0 := heq_part v 0; simp only [hv, ↓reduceIte] at hrow0; rw [hfilt.1] at hrow0
    have hterm : ∀ u ∈ C, G.lapMatrix ℝ v u =
        if u ∈ G.neighborFinset v then (-1 : ℝ) else 0 := fun u hu ↦ by
      have hvu : v ≠ u := fun h ↦ hv (h ▸ hu)
      simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, hvu, ↓reduceIte, SimpleGraph.adjMatrix_apply, zero_sub,
        G.mem_neighborFinset]; split_ifs <;> norm_num
    change _ = B 1 0 at hrow0
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const,
      nsmul_eq_mul, mul_neg_one, hB10_eq] at hrow0
    linarith only [hrow0]

/-- Regular specialization of Godsil–Newman equality. -/
theorem godsil_newman_eq_regular_adjEquitable [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    {C : Finset V} (hC : G.IsIndepSet (C : Set V))
    (heq : (C.card : ℝ) = (Fintype.card V : ℝ) * (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue)) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
    Matrix.IsEquitablePartition π (Matrix.quotientMatrix π (G.adjMatrix ℝ)) (G.adjMatrix ℝ) ∧
      ∀ v ∉ C, ((G.neighborFinset v ∩ C).card : ℝ) = -lamN ∧
        ((G.neighborFinset v ∩ Cᶜ).card : ℝ) = (k : ℝ) + lamN := by
  intro hA lamN π
  have heq_hoff : (C.card : ℝ) = -(Fintype.card V : ℝ) * lamN / ((k : ℝ) - lamN) := by
    rw [← (godsil_newman_regular_eq_hoffman hreg hk).2.2]; exact heq
  have heqH : (C.card : ℝ) = (Fintype.card V : ℝ) *
      (-hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * lamN) /
        ((G.minDegree : ℝ) ^ 2 - hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * lamN) := by
    rw [(haemers_ratio_bound_regular_eq_hoffman hreg hk).2.2]; exact heq_hoff
  exact ⟨(haemers_ratio_bound_eq_equitable (ne_bot_of_regular_pos G hreg hk) hC heqH).2.2.2.2.2.1,
    hoffman_eq_neighbors_of_regular hreg hk hC heq_hoff⟩

/-- The 6-vertex connected graph `(K₃ ⊔ P₃)ᶜ`, counterexample to the Godsil–Newman remark. -/
def godsilNewmanCounterexample : SimpleGraph (Fin 6) :=
  (SimpleGraph.fromRel fun i j : Fin 6 ↦ (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4))ᶜ

/-- Decidable adjacency relation on `godsilNewmanCounterexample`. -/
instance instDecidableRelGodsilNewmanCounterexampleAdj :
    DecidableRel godsilNewmanCounterexample.Adj := fun i j ↦ by
  dsimp only [godsilNewmanCounterexample, SimpleGraph.compl_adj, SimpleGraph.fromRel_adj]
  infer_instance

private lemma godsilNewmanCounterexample_maxLapEigenvalue :
    godsilNewmanCounterexample.maxLapEigenvalue = 6 := by
  let G := godsilNewmanCounterexample
  have hn0 : G.neighborFinset 0 = {3, 4, 5} := by decide
  have hn1 : G.neighborFinset 1 = {3, 4, 5} := by decide
  have hn2 : G.neighborFinset 2 = {3, 4, 5} := by decide
  have hn3 : G.neighborFinset 3 = {0, 1, 2, 5} := by decide
  have hn4 : G.neighborFinset 4 = {0, 1, 2} := by decide
  have hn5 : G.neighborFinset 5 = {0, 1, 2, 3} := by decide
  have hge : 6 ≤ G.maxLapEigenvalue := by
    let x : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
    have hLx : G.lapMatrix ℝ *ᵥ x = (6 : ℝ) • x := by
      ext i; fin_cases i <;>
        simp [SimpleGraph.lapMatrix_mulVec_apply', x, hn0, hn1, hn2, hn3, hn4, hn5] <;> norm_num
    have hray := G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue x
    rw [hLx, dotProduct_smul, smul_eq_mul,
      show x ⬝ᵥ x = 6 by simp [x, dotProduct, Fin.sum_univ_six]; norm_num] at hray; linarith
  have hle : G.maxLapEigenvalue ≤ 6 := by
    let hH := G.isHermitian_lapMatrix ℝ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6)))
    let y : Fin 6 → ℝ := ⇑(hH.eigenvectorBasis (e ⟨0, by decide⟩))
    have hyy : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hH.eigenvectorBasis (e ⟨0, by decide⟩)‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 _, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
    have hyLy : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = G.maxLapEigenvalue := by
      rw [hH.mulVec_eigenvectorBasis (e ⟨0, by decide⟩), dotProduct_smul, smul_eq_mul, hyy,
        mul_one, G.maxLapEigenvalue_def]; simp [Matrix.IsHermitian.eigenvalues, e]
    let J6 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of (fun _ _ : Fin 6 ↦ (1 : ℝ))
    let M6 : Matrix (Fin 6) (Fin 6) ℝ := (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - J6
    have hsum_L : G.lapMatrix ℝ + Gᶜ.lapMatrix ℝ = M6 := by
      ext i j; by_cases hij : i = j
      · subst hij; have hdeg : (G.degree i : ℝ) + (Gᶜ.degree i : ℝ) = 5 := by
          exact_mod_cast (show G.degree i + Gᶜ.degree i = 5 by
            rw [G.degree_compl i, Fintype.card_fin]
            have hlt := G.degree_lt_card_verts i; rw [Fintype.card_fin] at hlt; omega)
        simp only [M6, J6, Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
          SimpleGraph.degMatrix, Matrix.diagonal_apply, ↓reduceIte, SimpleGraph.adjMatrix_apply,
          SimpleGraph.irrefl, sub_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one,
          Matrix.of_apply]; linarith
      · have hA : (if G.Adj i j then (1 : ℝ) else 0) + (if Gᶜ.Adj i j then (1 : ℝ) else 0) = 1 :=
          by by_cases hadj : G.Adj i j <;> simp [SimpleGraph.compl_adj, hij, hadj]
        simp only [M6, J6, Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
          SimpleGraph.degMatrix, Matrix.diagonal_apply, hij, ↓reduceIte, zero_sub,
          SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero,
          Matrix.of_apply]; linarith
    have htop_val : y ⬝ᵥ (M6 *ᵥ y) ≤ 6 := by
      rw [show M6 *ᵥ y = (6 : ℝ) • y - J6 *ᵥ y by
          simp [M6, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec],
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hyy, mul_one]
      have hJ_nn : 0 ≤ y ⬝ᵥ (J6 *ᵥ y) := by
        rw [show y ⬝ᵥ (J6 *ᵥ y) = (∑ i : Fin 6, y i) ^ 2 by
          simp only [J6, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
            Finset.mul_sum]; exact Finset.sum_comm]
        exact sq_nonneg _
      linarith
    have hc_nn : 0 ≤ y ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ y) := by
      simpa only [star_trivial] using (Gᶜ.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg y
    linarith [show y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) + y ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ y) = y ⬝ᵥ (M6 *ᵥ y) by
      rw [← hsum_L, Matrix.add_mulVec, dotProduct_add]]
  exact le_antisymm hle hge

/-- **Counterexample to the source Godsil–Newman equality claim** on `(K₃ ⊔ P₃)ᶜ`. -/
theorem godsilNewmanCounterexample_spec :
    let G := godsilNewmanCounterexample; let C : Finset (Fin 6) := {0, 1, 2}
    let π : Fin 6 → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
    G ≠ ⊥ ∧ G.Connected ∧ G.minDegree = 3 ∧ G.maxLapEigenvalue = 6 ∧
      G.IsIndepSet (C : Set (Fin 6)) ∧ G.indepNum = 3 ∧ (C.card : ℝ) =
        (Fintype.card (Fin 6) : ℝ) * (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue) ∧
      Matrix.IsEquitablePartition π (Matrix.quotientMatrix π (G.lapMatrix ℝ))
        (G.lapMatrix ℝ) ∧
      (G.neighborFinset 3 ∩ Cᶜ).card = 1 ∧ (G.neighborFinset 4 ∩ Cᶜ).card = 0 ∧
      ¬ (∃ c : ℕ, ∀ v ∉ C, (G.neighborFinset v ∩ Cᶜ).card = c) ∧
      ¬ Matrix.IsEquitablePartition π (Matrix.quotientMatrix π (G.adjMatrix ℝ))
        (G.adjMatrix ℝ) := by
  intro G C π
  have hne : G ≠ ⊥ := fun h0 ↦ by have h : G.Adj 0 3 := (by decide); rw [h0] at h; exact h
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩; fin_cases u <;> fin_cases v
    all_goals first
      | exact SimpleGraph.Reachable.refl _ | exact (by decide : G.Adj _ _).reachable
      | exact (by decide : G.Adj _ 3).reachable.trans (by decide : G.Adj 3 _).reachable
      | exact (by decide : G.Adj _ 0).reachable.trans (by decide : G.Adj 0 _).reachable
  have hmin : G.minDegree = 3 := le_antisymm ((G.minDegree_le_degree 0).trans (by decide))
    (G.le_minDegree_of_forall_le_degree 3 fun v ↦ by fin_cases v <;> decide)
  have hφ := godsilNewmanCounterexample_maxLapEigenvalue
  have hC : G.IsIndepSet (C : Set (Fin 6)) := fun _ hu _ hv huv hadj ↦
    (by decide : ∀ u ∈ ({0, 1, 2} : Finset (Fin 6)), ∀ v ∈ ({0, 1, 2} : Finset (Fin 6)),
      u ≠ v → ¬ godsilNewmanCounterexample.Adj u v) _ hu _ hv huv hadj
  have hcardC : C.card = 3 := by decide
  have heq : (C.card : ℝ) = (Fintype.card (Fin 6) : ℝ) *
      (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue) := by
    rw [hcardC, Fintype.card_fin, hmin, hφ]; norm_num
  have hind : G.indepNum = 3 := le_antisymm (by
    have hbd := (godsil_newman_bound hne).2; rw [Fintype.card_fin, hmin, hφ] at hbd
    exact_mod_cast (show (G.indepNum : ℝ) ≤ 3 by linarith)) (hcardC ▸ hC.card_le_indepNum)
  obtain ⟨_, _, _, _, _, heqL, _, _⟩ := godsil_newman_eq_lapEquitable hne hC heq
  have h3 : (G.neighborFinset 3 ∩ Cᶜ).card = 1 := by decide
  have h4 : (G.neighborFinset 4 ∩ Cᶜ).card = 0 := by decide
  refine ⟨hne, hconn, hmin, hφ, hC, hind, heq, heqL, h3, h4, fun ⟨c, hc⟩ ↦ ?_, fun heqA ↦ ?_⟩
  · have := hc 3 (by decide); have := hc 4 (by decide); omega
  · have hrow3 := heqA 3 1; have hrow4 := heqA 4 1
    rw [show π 3 = 1 by decide] at hrow3; rw [show π 4 = 1 by decide] at hrow4
    rw [(filter_twoPart C).2, sum_adjMatrix_eq_card_inter G 3 Cᶜ, h3] at hrow3
    rw [(filter_twoPart C).2, sum_adjMatrix_eq_card_inter G 4 Cᶜ, h4] at hrow4
    norm_num at hrow3 hrow4; linarith

/-- **Disproof of the Section 4 Godsil–Newman equality remark (`main.tex:237`)**:
equality `|C| = n(1 - δ / φ)` for a maximum independent set `C` (`|C| = α(G)`) of a connected
non-edgeless finite simple graph `G` does **not** imply that vertices outside `C` have a constant
number of neighbors outside `C` or that `(C, Cᶜ)` is an equitable partition of `G.adjMatrix ℝ`. -/
theorem not_godsil_newman_eq_adjEquitable :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G ≠ ⊥ → G.Connected →
      ∀ C : Finset (Fin n), G.IsIndepSet (C : Set (Fin n)) → C.card = G.indepNum →
        (C.card : ℝ) = (n : ℝ) * (1 - (G.minDegree : ℝ) / G.maxLapEigenvalue) →
        (∃ c : ℕ, ∀ v ∉ C, (G.neighborFinset v ∩ Cᶜ).card = c) ∨
          Matrix.IsEquitablePartition (fun v ↦ if v ∈ C then (0 : Fin 2) else 1)
            (Matrix.quotientMatrix (fun v ↦ if v ∈ C then (0 : Fin 2) else 1) (G.adjMatrix ℝ))
            (G.adjMatrix ℝ)) := by
  intro h
  obtain ⟨hne, hconn, _, _, hC, hind, heq, _, _, _, hnot_const, hnot_eq⟩ :=
    godsilNewmanCounterexample_spec
  rcases h 6 godsilNewmanCounterexample hne hconn {0, 1, 2} hC
      (by simp [hind]) heq with hconst | heqA
  · exact hnot_const hconst
  · exact hnot_eq heqA

end GodsilNewmanInterlacing
end Papers.arxiv_2102_05529
