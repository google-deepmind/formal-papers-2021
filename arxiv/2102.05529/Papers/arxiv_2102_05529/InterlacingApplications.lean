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
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SpectralGraph.RatioIndependence

import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Interlacing Eigenvalues, Haemers's Bound, and Regular Induced Subgraphs

Formalizes the adjacency-matrix portion of Section 4 (*Interlacing eigenvalues*) of Willem H.
Haemers, *"Hoffman's ratio bound"* (`arXiv:2102.05529v2`, submitted `2021-02-10`,
`main.tex` lines 151–226) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Two-block quotient interlacing and equitability (`twoPartQuotient_*`, `twoBlockQuotient*`).
2. Haemers's non-regular coclique ratio bound, regular Hoffman reduction, and equality
   (`haemers_*`, `hoffman_eq_neighbors_of_regular`).
3. Regular induced-subgraph interlacing, `ℓ = 0` Hoffman and `ℓ = m - 1` clique bounds
   (`SimpleGraph.inducedAverageDegree`, `regular_induced_subgraph_*`,
   `second_eigenvalue_adjMatrix_nonneg_of_ne_top`).

Godsil–Newman's Laplacian bound, repaired `L`-equitability, and the `Fin 6` counterexample
`(K₃ ⊔ P₃)ᶜ` live in `Papers/arxiv_2102_05529/GodsilNewman.lean`.

## Source correspondence

Section 4 of `main.tex` (Theorem 2, Eq. (3)).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2102_05529

/-! ### 1. Private Spectral and Partition Helpers -/

section PrivateHelpers

private lemma charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.isValue,
    Fin.reduceEq, not_false_eq_true, map_add, map_sub, map_mul]; ring

private lemma trace_det_of_charpoly_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₀ μ₁ : ℝ}
    (hchar : M.charpoly = (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁)) :
    M.trace = μ₀ + μ₁ ∧ M.det = μ₀ * μ₁ := by
  have hpoly : Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det =
      Polynomial.X ^ 2 - Polynomial.C (μ₀ + μ₁) * Polynomial.X + Polynomial.C (μ₀ * μ₁) := by
    rw [← charpoly_fin_two M, hchar]; simp only [map_add, map_mul]; ring
  have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hpoly
  have h0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hpoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h1 h0; norm_num at h1 h0
  exact ⟨by linarith, h0⟩

private lemma trace_det_eq_of_isHermitian_fin_two {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.IsHermitian) :
    Q.charpoly = (Polynomial.X - Polynomial.C (hQ.eigenvalues₀ ⟨0, by decide⟩)) *
        (Polynomial.X - Polynomial.C (hQ.eigenvalues₀ ⟨1, by decide⟩)) ∧
      Q.trace = hQ.eigenvalues₀ ⟨0, by decide⟩ + hQ.eigenvalues₀ ⟨1, by decide⟩ ∧
      Q.det = hQ.eigenvalues₀ ⟨0, by decide⟩ * hQ.eigenvalues₀ ⟨1, by decide⟩ := by
  have hchar : Q.charpoly = (Polynomial.X - Polynomial.C (hQ.eigenvalues₀ ⟨0, by decide⟩)) *
      (Polynomial.X - Polynomial.C (hQ.eigenvalues₀ ⟨1, by decide⟩)) := by
    rw [hQ.charpoly_eq]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    have hprod := Fintype.prod_equiv e.symm (fun i : Fin 2 ↦ Polynomial.X - Polynomial.C
      (hQ.eigenvalues i)) (fun i : Fin (Fintype.card (Fin 2)) ↦
      Polynomial.X - Polynomial.C (hQ.eigenvalues₀ i)) (fun _ ↦ rfl)
    let fc := finCongr (Fintype.card_fin 2)
    have hfin := Fintype.prod_equiv fc (fun i : Fin (Fintype.card (Fin 2)) ↦
      Polynomial.X - Polynomial.C (hQ.eigenvalues₀ i))
      (fun i : Fin 2 ↦ Polynomial.X - Polynomial.C (hQ.eigenvalues₀ (fc.symm i))) (fun _ ↦ by simp)
    rw [hprod, hfin, Fin.prod_univ_two]; rfl
  exact ⟨hchar, trace_det_of_charpoly_fin_two hchar⟩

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

private lemma eigenvalues₀_rev0_eq_zero_of_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (h0 : M = 0) :
    hM.eigenvalues₀ (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).rev = 0 := by
  have h1 := congrFun (hM.eigenvalues_eq_zero_iff.mpr h0)
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
      (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).rev)
  rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h1; exact h1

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

private lemma abs_le_degree_of_adjMatrix_mulVec {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {x : V → ℝ} (hx : x ≠ 0) {θ : ℝ} (heig : G.adjMatrix ℝ *ᵥ x = θ • x) : |θ| ≤ (k : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ |x v|)
    ⟨v₀, Finset.mem_univ v₀⟩
  have hrow : θ * x u = ∑ w ∈ G.neighborFinset u, x w := by
    simpa [SimpleGraph.adjMatrix_mulVec_apply] using (congrFun heig u).symm
  have hmul : |θ| * |x u| ≤ (k : ℝ) * |x u| := calc
    |θ| * |x u| = |∑ w ∈ G.neighborFinset u, x w| := by rw [← abs_mul, hrow]
    _ ≤ ∑ w ∈ G.neighborFinset u, |x w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ G.neighborFinset u, |x u| := Finset.sum_le_sum fun w _ ↦ hu_max w (Finset.mem_univ w)
    _ = (k : ℝ) * |x u| := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg.degree_eq u, nsmul_eq_mul]
  exact le_of_mul_le_mul_right hmul ((abs_pos.mpr hv₀).trans_le (hu_max v₀ (Finset.mem_univ v₀)))

private lemma eigenvalues₀_zero_adjMatrix_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have heig : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
    ext v; simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hρ : G.adjSpectralRadius = (k : ℝ) :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) heig
  rw [← hρ, SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero, SimpleGraph.adjEigenvalues_def]

private lemma regular_ortho_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d)
    (hn : 2 ≤ Fintype.card V) (ones : EuclideanSpace ℝ V)
    (hones_eq : ones = WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))
    (b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ (ℝ ∙ ones)ᗮ)
    (μ : Fin (Fintype.card V - 1) → ℝ) (hμ : Antitone μ)
    (hb : ∀ j, H.adjMatrix ℝ *ᵥ ⇑(b j : EuclideanSpace ℝ V) = μ j • ⇑(b j : EuclideanSpace ℝ V)) :
    (H.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ =
      fun i : Fin (Fintype.card V) ↦ if i.1 = 0 then (d : ℝ) else μ ⟨i.1 - 1, by omega⟩ := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hones_sq : ⟪ones, ones⟫_ℝ = (Fintype.card V : ℝ) := by rw [hones_eq, PiLp.inner_apply]; simp
  let c : ℝ := 1 / Real.sqrt (Fintype.card V : ℝ)
  let Bvec : Fin (Fintype.card V) → EuclideanSpace ℝ V := fun i ↦
    if i.1 = 0 then c • ones else (b ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ V)
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j; by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have heq : i = j := Fin.ext (by omega); subst heq
      simp only [Bvec, hi, ↓reduceIte, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, hones_sq, c]
      have hne0 : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'; field_simp; rw [Real.sq_sqrt hn_pos.le]
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      have horth : ⟪ones, (b ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨j.1 - 1, by omega⟩).2
      simp [Bvec, hi, hj, hne, inner_smul_left, horth]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨i.1 - 1, by omega⟩).2
      simp [Bvec, hi, hj, hne, inner_smul_right, horth]
    · simp only [Bvec, hi, hj, ↓reduceIte]
      have hij : (⟨i.1 - 1, by omega⟩ : Fin (Fintype.card V - 1)) = ⟨j.1 - 1, by omega⟩ ↔
          i = j := by simp only [Fin.ext_iff]; omega
      simpa [hij] using orthonormal_iff_ite.mp b.orthonormal ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBeig : ∀ i : Fin (Fintype.card V), H.adjMatrix ℝ *ᵥ ⇑(B i) =
      (if i.1 = 0 then (d : ℝ) else μ ⟨i.1 - 1, by omega⟩) • ⇑(B i) := fun i ↦ by
    dsimp [B]; rw [OrthonormalBasis.coe_mk]; by_cases hi : i.1 = 0
    · simp only [Bvec, hi, ↓reduceIte]; ext v
      have hdeg := H.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
      have hvec : (⇑(c • ones) : V → ℝ) = c • Function.const V (1 : ℝ) := by ext w; simp [hones_eq]
      rw [hvec, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, Function.const_apply] at hdeg ⊢; rw [hdeg]; ring
    · simp only [Bvec, hi, ↓reduceIte]; exact hb ⟨i.1 - 1, by omega⟩
  have hanti : Antitone fun i : Fin (Fintype.card V) ↦
      if i.1 = 0 then (d : ℝ) else μ ⟨i.1 - 1, by omega⟩ := fun i j hij ↦ by
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte]
      have hne : (⇑(b ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ V) : V → ℝ) ≠ 0 := fun h0 ↦
        b.orthonormal.ne_zero _ (Subtype.ext (WithLp.ofLp_injective 2 h0))
      exact (le_abs_self _).trans (abs_le_degree_of_adjMatrix_mulVec hreg hne (hb _))
    · exfalso; have : i.1 ≤ j.1 := hij; omega
    · simp only [hi, hj, ↓reduceIte]; exact hμ (by simp only [Fin.le_def]; omega)
  exact eigenvalues₀_eq_of_orthonormalBasis
    (H.isSymm_adjMatrix (α := ℝ)).isHermitian B _ hanti hBeig

private lemma eigenvalues₀_compl_last_eq_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hn : 2 ≤ Fintype.card V) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let hAc := (Gᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian
    hAc.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩ = -hA.eigenvalues₀ ⟨1, hn⟩ - 1 := by
  intro hA hAc; have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let A_op := Matrix.toEuclideanLin (G.adjMatrix ℝ)
  have hA_symm : A_op.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hA_ones : A_op ones = (k : ℝ) • ones := PiLp.ext fun v ↦ by
    simpa [A_op, Matrix.toLpLin_apply, ones] using
      G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hW_inv : ∀ v ∈ W, A_op v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hA_symm v ones, hA_ones, inner_smul_right, hv, mul_zero]
  let hAW_symm := hA_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := hne; have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
  have hm : Module.finrank ℝ W = Fintype.card V - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = Fintype.card V at hadd; omega
  let bW := hAW_symm.eigenvectorBasis hm; let lamW := hAW_symm.eigenvalues hm
  have hbW : ∀ j, G.adjMatrix ℝ *ᵥ ⇑(bW j : EuclideanSpace ℝ V) =
      lamW j • ⇑(bW j : EuclideanSpace ℝ V) := fun j ↦
    congrArg WithLp.ofLp (congrArg Subtype.val (hAW_symm.apply_eigenvectorBasis hm j))
  have heigG := regular_ortho_eigenvalues₀ G hreg hn ones rfl bW lamW
    (hAW_symm.eigenvalues_antitone hm) hbW
  have hAc_eq : Gᶜ.adjMatrix ℝ =
      Matrix.of (fun _ _ : V ↦ (1 : ℝ)) - (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
    ext u v; by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;>
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, huv, hadj]
  have hbWc : ∀ j, Gᶜ.adjMatrix ℝ *ᵥ ⇑(bW.reindex Fin.revPerm j : EuclideanSpace ℝ V) =
      (-lamW (Fin.revPerm j) - 1) • ⇑(bW.reindex Fin.revPerm j : EuclideanSpace ℝ V) := fun j ↦ by
    let w : EuclideanSpace ℝ V := (bW (Fin.revPerm j) : EuclideanSpace ℝ V)
    have hJw : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ ⇑w = 0 := by
      ext v; simpa [Matrix.mulVec, dotProduct, ones, PiLp.inner_apply, w] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW (Fin.revPerm j)).2
    have hres : Gᶜ.adjMatrix ℝ *ᵥ ⇑w = (-lamW (Fin.revPerm j) - 1) • ⇑w := by
      rw [hAc_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, hJw, Matrix.one_mulVec,
        hbW (Fin.revPerm j), zero_sub]
      ext v; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm] using hres
  have hantiC : Antitone fun j ↦ -lamW (Fin.revPerm j) - 1 := fun i j hij ↦ by
    linarith only [hAW_symm.eigenvalues_antitone hm
      (by simpa [Fin.revPerm_apply] using Fin.rev_le_rev.mpr hij : Fin.revPerm j ≤ Fin.revPerm i)]
  have hreg_c : Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - k) := fun v ↦ by
    rw [G.degree_compl v, hreg.degree_eq v]
  have heigC := regular_ortho_eigenvalues₀ Gᶜ hreg_c hn ones rfl (bW.reindex Fin.revPerm)
    (fun j ↦ -lamW (Fin.revPerm j) - 1) hantiC hbWc
  rw [heigG, heigC]; have hn1 : (Fintype.card V - 1 : ℕ) ≠ 0 := by omega
  simp only [Nat.one_ne_zero, ↓reduceIte, hn1]
  rw [show Fin.revPerm ⟨(Fintype.card V - 1) - 1, by omega⟩ = ⟨0, by omega⟩ from by
    ext; simp [Fin.revPerm_apply, Fin.val_rev]; omega]

end PrivateHelpers

/-! ### 2. Two-Block Quotient Interlacing and Equitability -/

section TwoBlockInterlacing

variable {V : Type*} [Fintype V]

/-- Spectral identification of `Matrix.quotientMatrix π A` for surjective `π : V → Fin 2`. -/
theorem twoPartQuotient_charpoly_trace_det {π : V → Fin 2} (hπ : Function.Surjective π)
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    let B := Matrix.quotientMatrix π A
    let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
    let μ₀ := hQ.eigenvalues₀ ⟨0, by decide⟩; let μ₁ := hQ.eigenvalues₀ ⟨1, by decide⟩
    μ₁ ≤ μ₀ ∧ B.charpoly = (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) ∧
      B.trace = μ₀ + μ₁ ∧ B.det = μ₀ * μ₁ := by
  intro B hQ μ₀ μ₁; obtain ⟨hcharQ, _, _⟩ := trace_det_eq_of_isHermitian_fin_two hQ
  have hchar : B.charpoly = (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) :=
    (Matrix.charpoly_symmetrizedEquitableQuotient_quotientMatrix hπ A).symm.trans hcharQ
  exact ⟨hQ.eigenvalues₀_antitone (by decide : (⟨0, by decide⟩ : Fin 2) ≤ ⟨1, by decide⟩),
    hchar, trace_det_of_charpoly_fin_two hchar⟩

/-- **Two-block quotient interlacing and equitability** for any surjective `π : V → Fin 2`. -/
theorem twoPartQuotient_interlacing_and_equitable [DecidableEq V] {π : V → Fin 2}
    (hπ : Function.Surjective π) {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    have hn : 2 ≤ Fintype.card V := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective π hπ
    let B := Matrix.quotientMatrix π A
    let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
    let μ₀ := hQ.eigenvalues₀ ⟨0, by decide⟩; let μ₁ := hQ.eigenvalues₀ ⟨1, by decide⟩
    (hA.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ≤ μ₀ ∧ μ₀ ≤ hA.eigenvalues₀ ⟨0, by omega⟩ ∧
      hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩ ≤ μ₁ ∧
      μ₁ ≤ hA.eigenvalues₀ ⟨1, by omega⟩) ∧
    (((μ₀ = hA.eigenvalues₀ ⟨0, by omega⟩ ∧ μ₁ = hA.eigenvalues₀ ⟨1, by omega⟩) ∨
      (μ₀ = hA.eigenvalues₀ ⟨0, by omega⟩ ∧
        μ₁ = hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩) ∨
      (μ₀ = hA.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ∧
        μ₁ = hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩)) →
      Matrix.IsEquitablePartition π B A ∧
        ∀ (a : Fin 2) (j : V), ∑ i ∈ Finset.univ.filter (fun i ↦ π i = a), A i j = B (π j) a) := by
  intro hn B hQ μ₀ μ₁
  refine ⟨Matrix.interlaces_two_quotientMatrix hπ hA hn, fun hcases ↦ ?_⟩
  have heq := Matrix.isEquitablePartition_fin_two_of_eigenvalues₀_eq hπ hA hn hcases
  exact ⟨heq, fun a j ↦ Matrix.block_col_sum_eq_of_isEquitablePartition heq hA.isSymm a j⟩

/-- The `2 × 2` quotient matrix of a block matrix on `V₁ ⊕ V₂`. -/
noncomputable def twoBlockQuotient {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ)
    (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (∑ u : V₁, ∑ v : V₁, A₁₁ u v) / (Fintype.card V₁ : ℝ)
    | 0, 1 => (∑ u : V₁, ∑ v : V₂, A₁₂ u v) / (Fintype.card V₁ : ℝ)
    | 1, 0 => (∑ u : V₂, ∑ v : V₁, A₂₁ u v) / (Fintype.card V₂ : ℝ)
    | 1, 1 => (∑ u : V₂, ∑ v : V₂, A₂₂ u v) / (Fintype.card V₂ : ℝ)

/-- Definitional unfolding of `twoBlockQuotient`. -/
theorem twoBlockQuotient_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ)
    (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ) :
    twoBlockQuotient A₁₁ A₁₂ A₂₁ A₂₂ =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (∑ u : V₁, ∑ v : V₁, A₁₁ u v) / (Fintype.card V₁ : ℝ)
        | 0, 1 => (∑ u : V₁, ∑ v : V₂, A₁₂ u v) / (Fintype.card V₁ : ℝ)
        | 1, 0 => (∑ u : V₂, ∑ v : V₁, A₂₁ u v) / (Fintype.card V₂ : ℝ)
        | 1, 1 => (∑ u : V₂, ∑ v : V₂, A₂₂ u v) / (Fintype.card V₂ : ℝ) := rfl

private lemma twoBlockQuotient_eq_quotientMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ)
    (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ) :
    Matrix.quotientMatrix (Sum.elim (fun _ : V₁ ↦ (0 : Fin 2)) (fun _ : V₂ ↦ 1))
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) = twoBlockQuotient A₁₁ A₁₂ A₂₁ A₂₂ := by
  let π : V₁ ⊕ V₂ → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have h0 : Finset.univ.filter (fun x : V₁ ⊕ V₂ ↦ π x = 0) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext x; rcases x with u | v <;> simp [π]
  have h1 : Finset.univ.filter (fun x : V₁ ⊕ V₂ ↦ π x = 1) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext x; rcases x with u | v <;> simp [π]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.quotientMatrix_apply, h0, h1, twoBlockQuotient_def, π]

/-- **Two-block matrix interlacing and equitability** on `V₁ ⊕ V₂`. -/
theorem twoBlockQuotient_interlacing_and_equitable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    {A₁₁ : Matrix V₁ V₁ ℝ} {A₁₂ : Matrix V₁ V₂ ℝ}
    {A₂₁ : Matrix V₂ V₁ ℝ} {A₂₂ : Matrix V₂ V₂ ℝ}
    (h11 : A₁₁.IsSymm) (h22 : A₂₂.IsSymm) (h12 : A₁₂ = A₂₁ᵀ) :
    let A := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
    have hAsymm : A.IsSymm :=
      Matrix.isSymm_fromBlocks_iff.mpr ⟨h11, by rw [h12, Matrix.transpose_transpose], h12.symm, h22⟩
    let hA := hAsymm.isHermitian
    let π : V₁ ⊕ V₂ → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    let B := twoBlockQuotient A₁₁ A₁₂ A₂₁ A₂₂
    let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
    let μ₀ := hQ.eigenvalues₀ ⟨0, by decide⟩; let μ₁ := hQ.eigenvalues₀ ⟨1, by decide⟩
    have hn : 2 ≤ Fintype.card (V₁ ⊕ V₂) := by
      rw [Fintype.card_sum]; have := Fintype.card_pos (α := V₁)
      have := Fintype.card_pos (α := V₂); omega
    μ₁ ≤ μ₀ ∧ B.charpoly = (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) ∧
      B.trace = μ₀ + μ₁ ∧ B.det = μ₀ * μ₁ ∧
      (hA.eigenvalues₀ ⟨Fintype.card (V₁ ⊕ V₂) - 2, by omega⟩ ≤ μ₀ ∧
        μ₀ ≤ hA.eigenvalues₀ ⟨0, by omega⟩ ∧
        hA.eigenvalues₀ ⟨Fintype.card (V₁ ⊕ V₂) - 1, by omega⟩ ≤ μ₁ ∧
        μ₁ ≤ hA.eigenvalues₀ ⟨1, by omega⟩) ∧
      (((μ₀ = hA.eigenvalues₀ ⟨0, by omega⟩ ∧ μ₁ = hA.eigenvalues₀ ⟨1, by omega⟩) ∨
        (μ₀ = hA.eigenvalues₀ ⟨0, by omega⟩ ∧
          μ₁ = hA.eigenvalues₀ ⟨Fintype.card (V₁ ⊕ V₂) - 1, by omega⟩) ∨
        (μ₀ = hA.eigenvalues₀ ⟨Fintype.card (V₁ ⊕ V₂) - 2, by omega⟩ ∧
          μ₁ = hA.eigenvalues₀ ⟨Fintype.card (V₁ ⊕ V₂) - 1, by omega⟩)) →
        (∀ u : V₁, ∑ v : V₁, A₁₁ u v = B 0 0) ∧ (∀ u : V₁, ∑ v : V₂, A₁₂ u v = B 0 1) ∧
        (∀ u : V₂, ∑ v : V₁, A₂₁ u v = B 1 0) ∧ (∀ u : V₂, ∑ v : V₂, A₂₂ u v = B 1 1) ∧
        (∀ v : V₁, ∑ u : V₁, A₁₁ u v = B 0 0) ∧ (∀ v : V₂, ∑ u : V₁, A₁₂ u v = B 1 0) ∧
        (∀ v : V₁, ∑ u : V₂, A₂₁ u v = B 0 1) ∧ (∀ v : V₂, ∑ u : V₂, A₂₂ u v = B 1 1)) := by
  intro A hAsymm hA π B hQ μ₀ μ₁ hn
  have hπ : Function.Surjective π := fun b ↦ by
    fin_cases b
    · obtain ⟨u⟩ := ‹Nonempty V₁›; exact ⟨Sum.inl u, rfl⟩
    · obtain ⟨v⟩ := ‹Nonempty V₂›; exact ⟨Sum.inr v, rfl⟩
  have hB_eq := twoBlockQuotient_eq_quotientMatrix A₁₁ A₁₂ A₂₁ A₂₂
  obtain ⟨hμ_le, hchar, htr, hdet⟩ := twoPartQuotient_charpoly_trace_det hπ hA
  obtain ⟨hinter, heq_fn⟩ := twoPartQuotient_interlacing_and_equitable hπ hA
  refine ⟨hμ_le, by dsimp only [B]; rw [← hB_eq]; exact hchar,
    by dsimp only [B]; rw [← hB_eq]; exact htr,
    by dsimp only [B]; rw [← hB_eq]; exact hdet, hinter, fun hcases ↦ ?_⟩
  obtain ⟨heq, hcol⟩ := heq_fn hcases; rw [hB_eq] at heq hcol
  have h0 : Finset.univ.filter (fun x : V₁ ⊕ V₂ ↦ π x = 0) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext x; rcases x with u | v <;> simp [π]
  have h1 : Finset.univ.filter (fun x : V₁ ⊕ V₂ ↦ π x = 1) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext x; rcases x with u | v <;> simp [π]
  exact ⟨fun u ↦ by simpa [A, π, h0] using heq (Sum.inl u) 0,
    fun u ↦ by simpa [A, π, h1] using heq (Sum.inl u) 1,
    fun u ↦ by simpa [A, π, h0] using heq (Sum.inr u) 0,
    fun u ↦ by simpa [A, π, h1] using heq (Sum.inr u) 1,
    fun v ↦ by simpa [A, π, h0] using hcol 0 (Sum.inl v),
    fun v ↦ by simpa [A, π, h0] using hcol 0 (Sum.inr v),
    fun v ↦ by simpa [A, π, h1] using hcol 1 (Sum.inl v),
    fun v ↦ by simpa [A, π, h1] using hcol 1 (Sum.inr v)⟩

end TwoBlockInterlacing

/-! ### 3. Haemers's Non-Regular Ratio Bound and Equality Characterization -/

section HaemersAdjacencyBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quotient matrix entries and determinant for `G.adjMatrix ℝ` on a coclique `C`. -/
theorem haemers_quotient_coclique_det (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset V} (hC : G.IsIndepSet (C : Set V))
    (hCne : C.Nonempty) (hCuniv : C ≠ Finset.univ) :
    let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
    let B := Matrix.quotientMatrix π (G.adjMatrix ℝ)
    let c : ℝ := C.card; let n : ℝ := Fintype.card V
    B 0 0 = 0 ∧ B 0 1 = (∑ u ∈ C, (G.degree u : ℝ)) / c ∧
      c * B 0 1 = (n - c) * B 1 0 ∧ B.det = -c * (B 0 1) ^ 2 / (n - c) := by
  intro π B c n; have hfilt := filter_twoPart C; have hnc_pos := card_sub_pos_of_ne_univ hCuniv
  have hB00 : B 0 0 = 0 := by
    dsimp only [B]; rw [Matrix.quotientMatrix_apply, hfilt.1]
    have hzero : ∑ u ∈ C, ∑ v ∈ C, G.adjMatrix ℝ u v = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
        by_cases huv : u = v <;> simp [SimpleGraph.adjMatrix_apply, huv, hC hu hv]
    rw [hzero, zero_div]
  have hB01 : B 0 1 = (∑ u ∈ C, (G.degree u : ℝ)) / c := by
    dsimp only [B]; rw [Matrix.quotientMatrix_apply, hfilt.1, hfilt.2]; congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hsub : G.neighborFinset u ⊆ Cᶜ := fun v hv ↦ Finset.mem_compl.mpr fun hvC ↦
      have hadj := (G.mem_neighborFinset u v).mp hv; hC hu hvC (G.ne_of_adj hadj) hadj
    rw [sum_adjMatrix_eq_card_inter G u Cᶜ, Finset.inter_eq_left.mpr hsub,
      G.card_neighborFinset_eq_degree]
  have hbal := twoPart_quotient_bal (G.isSymm_adjMatrix (α := ℝ)) hCne hCuniv
  have hdet : B.det = -c * (B 0 1) ^ 2 / (n - c) := by
    rw [Matrix.det_fin_two, hB00, zero_mul, zero_sub,
      show B 1 0 = c * B 0 1 / (n - c) by rw [eq_div_iff hnc_pos.ne', mul_comm]; exact hbal.symm]
    ring
  exact ⟨hB00, hB01, hbal, hdet⟩

private lemma eigenvalues₀_adjMatrix_signs_of_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) :
    let _ := SimpleGraph.nonempty_of_ne_bot hG
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 ∧
      0 < hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have : Nonempty V := SimpleGraph.nonempty_of_ne_bot hG
  have h := G.indepNum_le_haemers_bound_of_ne_bot hG; exact ⟨h.1, h.2.1⟩

/-- Intermediate quotient-interlacing bound for any nonempty coclique `C`. -/
theorem haemers_coclique_avg_degree_bound {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {C : Finset V} (hC : G.IsIndepSet (C : Set V)) (hCne : C.Nonempty) :
    let _ := SimpleGraph.nonempty_of_ne_bot hG
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let b₁₂ := (∑ u ∈ C, (G.degree u : ℝ)) / C.card
    (G.minDegree : ℝ) ≤ b₁₂ ∧ 0 < b₁₂ ^ 2 - lam₁ * lamN ∧
      (C.card : ℝ) ≤ (Fintype.card V : ℝ) * (-lam₁ * lamN) / (b₁₂ ^ 2 - lam₁ * lamN) := by
  have : Nonempty V := SimpleGraph.nonempty_of_ne_bot hG; dsimp only
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let b₁₂ : ℝ := (∑ u ∈ C, (G.degree u : ℝ)) / C.card
  obtain ⟨hlamN_lt, hlam₁_pos⟩ := eigenvalues₀_adjMatrix_signs_of_ne_bot hG
  have hden_pos : 0 < b₁₂ ^ 2 - lam₁ * lamN := by
    nlinarith only [sq_nonneg b₁₂, hlamN_lt, hlam₁_pos]
  have hCuniv := not_univ_of_isIndepSet_of_ne_bot hG hC
  let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1; have hπ := twoPart_surjective hCne hCuniv
  let B := Matrix.quotientMatrix π (G.adjMatrix ℝ)
  let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
  let μ₀ := hQ.eigenvalues₀ ⟨0, by decide⟩; let μ₁ := hQ.eigenvalues₀ ⟨1, by decide⟩
  obtain ⟨_, hB01, _, hBdet⟩ := haemers_quotient_coclique_det G hC hCne hCuniv
  obtain ⟨hμ_le, _, _, hdet_eq⟩ := twoPartQuotient_charpoly_trace_det hπ hA
  obtain ⟨hinter, _⟩ := twoPartQuotient_interlacing_and_equitable hπ hA
  change B 0 1 = b₁₂ at hB01; change B.det = μ₀ * μ₁ at hdet_eq
  change B.det = -(C.card : ℝ) * B 0 1 ^ 2 / ((Fintype.card V : ℝ) - C.card) at hBdet
  have hnc_pos := card_sub_pos_of_ne_univ hCuniv
  have hdet_np : μ₀ * μ₁ ≤ 0 := by
    rw [← hdet_eq, hBdet]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _)) hnc_pos.le
  have hμ₁_np : μ₁ ≤ 0 := by nlinarith only [hμ_le, hdet_np]
  have hneg_det : -(μ₀ * μ₁) ≤ -lam₁ * lamN := by
    linarith only [mul_le_mul hinter.2.1 (neg_le_neg hinter.2.2.1) (neg_nonneg.mpr hμ₁_np)
      hlam₁_pos.le]
  rw [← hdet_eq, hBdet, hB01] at hneg_det
  have hcleared : (C.card : ℝ) * b₁₂ ^ 2 / ((Fintype.card V : ℝ) - C.card) ≤ -lam₁ * lamN := by
    simpa [neg_div, neg_mul, neg_neg] using hneg_det
  exact ⟨minDegree_le_avg_degree G hCne, hden_pos,
    (le_div_iff₀ hden_pos).mpr (by linarith only [(div_le_iff₀ hnc_pos).mp hcleared])⟩

/-- **Haemers's ratio bound** for any independent set `C` of `G ≠ ⊥`. -/
theorem haemers_ratio_bound_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {C : Finset V} (hC : G.IsIndepSet (C : Set V)) :
    let _ := SimpleGraph.nonempty_of_ne_bot hG
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    lamN < 0 ∧ 0 < lam₁ ∧ 0 < (G.minDegree : ℝ) ^ 2 - lam₁ * lamN ∧
      (C.card : ℝ) ≤ (Fintype.card V : ℝ) * (-lam₁ * lamN) /
        ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) := by
  have : Nonempty V := SimpleGraph.nonempty_of_ne_bot hG; dsimp only
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨hlamN_lt, hlam₁_pos⟩ := eigenvalues₀_adjMatrix_signs_of_ne_bot hG
  have hprod_pos : 0 < -lam₁ * lamN := by nlinarith only [hlamN_lt, hlam₁_pos]
  have hdenom_pos : 0 < (G.minDegree : ℝ) ^ 2 - lam₁ * lamN := by
    nlinarith only [sq_nonneg (G.minDegree : ℝ), hprod_pos]
  refine ⟨hlamN_lt, hlam₁_pos, hdenom_pos, ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hprod_pos.le) hdenom_pos.le
  · obtain ⟨hδ_le_b, _, hb_bound⟩ := haemers_coclique_avg_degree_bound hG hC hCne
    exact hb_bound.trans (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hprod_pos.le)
      hdenom_pos (by linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hδ_le_b 2]))

/-- **Haemers's ratio bound** for `G.indepNum` when `G ≠ ⊥`. -/
theorem haemers_ratio_bound {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    let _ := SimpleGraph.nonempty_of_ne_bot hG
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    lamN < 0 ∧ 0 < lam₁ ∧ 0 < (G.minDegree : ℝ) ^ 2 - lam₁ * lamN ∧
      (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * (-lam₁ * lamN) /
        ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) := by
  have : Nonempty V := SimpleGraph.nonempty_of_ne_bot hG
  obtain ⟨C, hC⟩ := G.exists_isNIndepSet_indepNum
  simpa [hC.card_eq] using haemers_ratio_bound_of_isIndepSet hG hC.isIndepSet

/-- **Regular reduction of Haemers's bound**: reduces to `-|V| * λₙ / (k - λₙ)`. -/
theorem haemers_ratio_bound_regular_eq_hoffman [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    G.minDegree = k ∧ lam₁ = (k : ℝ) ∧
      (Fintype.card V : ℝ) * (-lam₁ * lamN) / ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN) =
        -(Fintype.card V : ℝ) * lamN / ((k : ℝ) - lamN) := by
  intro hA lam₁ lamN; have hmin := hreg.minDegree_eq
  have hlam₁ : lam₁ = (k : ℝ) := eigenvalues₀_zero_adjMatrix_of_regular hreg
  have hlamN_lt := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden_ne : (k : ℝ) - lamN ≠ 0 := by linarith
  refine ⟨hmin, hlam₁, ?_⟩; rw [hmin]; dsimp only [lam₁, lamN] at hlam₁ hden_ne ⊢; rw [hlam₁]
  field_simp [hk_pos.ne', hden_ne]

/-- **Equality characterization for Haemers's ratio bound**. -/
theorem haemers_ratio_bound_eq_equitable {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {C : Finset V} (hC : G.IsIndepSet (C : Set V))
    (heq : let _ := SimpleGraph.nonempty_of_ne_bot hG
      let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
      let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
      let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      (C.card : ℝ) = (Fintype.card V : ℝ) * (-lam₁ * lamN) /
        ((G.minDegree : ℝ) ^ 2 - lam₁ * lamN)) :
    let _ := SimpleGraph.nonempty_of_ne_bot hG
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1
    let B := Matrix.quotientMatrix π (G.adjMatrix ℝ)
    let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
    C.Nonempty ∧ C ≠ Finset.univ ∧ 0 < G.minDegree ∧
      hQ.eigenvalues₀ ⟨0, by decide⟩ = lam₁ ∧ hQ.eigenvalues₀ ⟨1, by decide⟩ = lamN ∧
      Matrix.IsEquitablePartition π B (G.adjMatrix ℝ) ∧
      (∀ u ∈ C, (G.neighborFinset u ∩ C).card = 0 ∧
        (G.neighborFinset u ∩ Cᶜ).card = G.minDegree ∧ G.degree u = G.minDegree) ∧
      (∀ v ∉ C, ((G.neighborFinset v ∩ C).card : ℝ) =
        (C.card : ℝ) * (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - (C.card : ℝ)) ∧
        ((G.neighborFinset v ∩ Cᶜ).card : ℝ) = B 1 1) := by
  have : Nonempty V := SimpleGraph.nonempty_of_ne_bot hG; dsimp only
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨hlamN_lt, hlam₁_pos⟩ := eigenvalues₀_adjMatrix_signs_of_ne_bot hG
  have hprod_pos : 0 < -lam₁ * lamN := by nlinarith only [hlamN_lt, hlam₁_pos]
  have hden_pos : 0 < (G.minDegree : ℝ) ^ 2 - lam₁ * lamN := by
    nlinarith only [sq_nonneg (G.minDegree : ℝ), hprod_pos]
  have hC_pos_r : (0 : ℝ) < C.card := by
    rw [heq]; exact div_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hprod_pos) hden_pos
  have hCne : C.Nonempty := Finset.card_pos.mp (by exact_mod_cast hC_pos_r)
  have hCuniv := not_univ_of_isIndepSet_of_ne_bot hG hC
  have hnc_pos := card_sub_pos_of_ne_univ hCuniv
  have hδ_pos : 0 < G.minDegree := by
    by_contra! hδ0; have h0 : G.minDegree = 0 := by omega
    simp only [h0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_sub] at heq
    have heq' : (C.card : ℝ) = Fintype.card V := mul_left_cancel₀ hprod_pos.ne' (by
      linarith only [(eq_div_iff (by linarith only [hprod_pos] : -(lam₁ * lamN) ≠ 0)).mp heq])
    linarith only [heq', hnc_pos]
  let π : V → Fin 2 := fun v ↦ if v ∈ C then 0 else 1; have hπ := twoPart_surjective hCne hCuniv
  let B := Matrix.quotientMatrix π (G.adjMatrix ℝ)
  let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
  let μ₀ := hQ.eigenvalues₀ ⟨0, by decide⟩; let μ₁ := hQ.eigenvalues₀ ⟨1, by decide⟩
  obtain ⟨_, hB01, hbal, hBdet⟩ := haemers_quotient_coclique_det G hC hCne hCuniv
  obtain ⟨hμ_le, _, _, hdet_eq⟩ := twoPartQuotient_charpoly_trace_det hπ hA
  obtain ⟨hinter, heq_fn⟩ := twoPartQuotient_interlacing_and_equitable hπ hA
  obtain ⟨hδ_le_b, _, _⟩ := haemers_coclique_avg_degree_bound hG hC hCne
  let b₁₂ : ℝ := (∑ u ∈ C, (G.degree u : ℝ)) / C.card
  change B 0 1 = b₁₂ at hB01; change B.det = μ₀ * μ₁ at hdet_eq
  change B.det = -(C.card : ℝ) * B 0 1 ^ 2 / ((Fintype.card V : ℝ) - C.card) at hBdet
  change (C.card : ℝ) * B 0 1 = ((Fintype.card V : ℝ) - C.card) * B 1 0 at hbal
  have hcleared_eq : (C.card : ℝ) * (G.minDegree : ℝ) ^ 2 / ((Fintype.card V : ℝ) - C.card) =
      -lam₁ * lamN := by
    rw [div_eq_iff hnc_pos.ne']; linarith only [(eq_div_iff hden_pos.ne').mp heq]
  have hdet_np : μ₀ * μ₁ ≤ 0 := by
    rw [← hdet_eq, hBdet]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _)) hnc_pos.le
  have hμ₁_np : μ₁ ≤ 0 := by nlinarith only [hμ_le, hdet_np]
  have hneg_det_le : -(μ₀ * μ₁) ≤ -lam₁ * lamN := by
    linarith only [mul_le_mul hinter.2.1 (neg_le_neg hinter.2.2.1) (neg_nonneg.mpr hμ₁_np)
      hlam₁_pos.le]
  have hδ_sq_le : (C.card : ℝ) * (G.minDegree : ℝ) ^ 2 / ((Fintype.card V : ℝ) - C.card) ≤
      -(μ₀ * μ₁) := by
    rw [← hdet_eq, hBdet, hB01]
    simpa [neg_div, neg_mul, neg_neg] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hδ_le_b 2)
        hC_pos_r.le) hnc_pos.le
  have hneg_det_eq : -(μ₀ * μ₁) = -lam₁ * lamN := le_antisymm hneg_det_le (hcleared_eq ▸ hδ_sq_le)
  have hμ₀_eq : μ₀ = lam₁ := by
    by_contra hne; have hpos_neg_μ₁ : 0 < -μ₁ := by
      by_contra! hle0; have h0 : μ₁ = 0 := by linarith only [hle0, hμ₁_np]
      rw [h0, mul_zero, neg_zero] at hneg_det_eq; linarith only [hneg_det_eq, hprod_pos]
    linarith only [mul_lt_mul_of_pos_right (lt_of_le_of_ne hinter.2.1 hne) hpos_neg_μ₁,
      mul_le_mul_of_nonneg_left (neg_le_neg hinter.2.2.1) hlam₁_pos.le, hneg_det_eq]
  have hμ₁_eq : μ₁ = lamN := by
    have h1 : lam₁ * (-μ₁) = lam₁ * (-lamN) := by
      calc lam₁ * (-μ₁) = -(μ₀ * μ₁) := by rw [← hμ₀_eq]; ring
        _ = -lam₁ * lamN := hneg_det_eq
        _ = lam₁ * (-lamN) := by ring
    linarith only [mul_left_cancel₀ hlam₁_pos.ne' h1]
  have hB01_eq : B 0 1 = (G.minDegree : ℝ) := by
    have hB' : -(μ₀ * μ₁) = (C.card : ℝ) * b₁₂ ^ 2 / ((Fintype.card V : ℝ) - C.card) := by
      rw [← hdet_eq, hBdet, hB01]; ring
    have h1 : (C.card : ℝ) * b₁₂ ^ 2 = (C.card : ℝ) * (G.minDegree : ℝ) ^ 2 :=
      (div_left_inj₀ hnc_pos.ne').mp (by rw [← hB', hneg_det_eq, ← hcleared_eq])
    have hb_nn : 0 ≤ b₁₂ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hC_pos_r.le
    rw [hB01]; nlinarith only [mul_left_cancel₀ hC_pos_r.ne' h1, hb_nn,
      show (0 : ℝ) ≤ G.minDegree from Nat.cast_nonneg _]
  have hB10_eq : B 1 0 = (C.card : ℝ) * (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - C.card) := by
    rw [eq_div_iff hnc_pos.ne', mul_comm, ← hbal, hB01_eq]
  obtain ⟨heq_part, _⟩ := heq_fn (Or.inr (Or.inl ⟨hμ₀_eq, hμ₁_eq⟩))
  have hfilt := filter_twoPart C
  refine ⟨hCne, hCuniv, hδ_pos, hμ₀_eq, hμ₁_eq, heq_part, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have h_in_C := coclique_neighbor_in_eq_zero hC hu
    have hrow := heq_part u 1; simp only [hu, ↓reduceIte] at hrow
    rw [hfilt.2, sum_adjMatrix_eq_card_inter G u Cᶜ] at hrow
    have h_out_nat : (G.neighborFinset u ∩ Cᶜ).card = G.minDegree := by
      exact_mod_cast hrow.trans hB01_eq
    have hdeg_eq : G.degree u = G.minDegree := by
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_inter_add_card_sdiff
        (G.neighborFinset u) C, Finset.sdiff_eq_inter_compl, h_in_C, zero_add, h_out_nat]
    exact ⟨h_in_C, h_out_nat, hdeg_eq⟩
  · have hrow0 := heq_part v 0; have hrow1 := heq_part v 1
    simp only [hv, ↓reduceIte] at hrow0 hrow1
    rw [hfilt.1, sum_adjMatrix_eq_card_inter G v C] at hrow0
    rw [hfilt.2, sum_adjMatrix_eq_card_inter G v Cᶜ] at hrow1
    exact ⟨hrow0.trans hB10_eq, hrow1⟩

/-- Regular equality specialization: if `G` is `k`-regular (`1 ≤ k`) and `C` attains Hoffman's
bound, every `v ∉ C` has `-λₙ` neighbors in `C` and `k + λₙ` neighbors outside `C`. -/
theorem hoffman_eq_neighbors_of_regular [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) {C : Finset V}
    (hC : G.IsIndepSet (C : Set V))
    (heq : let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
      let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      (C.card : ℝ) = -(Fintype.card V : ℝ) * lamN / ((k : ℝ) - lamN)) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ∀ v ∉ C, ((G.neighborFinset v ∩ C).card : ℝ) = -lamN ∧
      ((G.neighborFinset v ∩ Cᶜ).card : ℝ) = (k : ℝ) + lamN := by
  intro hA lamN v hv; have hne := ne_bot_of_regular_pos G hreg hk
  obtain ⟨hmin, _, hred⟩ := haemers_ratio_bound_regular_eq_hoffman hreg hk
  have heq' : (C.card : ℝ) = (Fintype.card V : ℝ) *
      (-hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * lamN) /
        ((G.minDegree : ℝ) ^ 2 - hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * lamN) := by
    rw [hred]; exact heq
  obtain ⟨_, hCuniv, _, _, _, _, _, hverts⟩ := haemers_ratio_bound_eq_equitable hne hC heq'
  have hlamN_lt := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (k : ℝ) - lamN ≠ 0 := by dsimp only [lamN] at *; linarith
  have hnc_ne := (card_sub_pos_of_ne_univ hCuniv).ne'
  have hin_eq : ((G.neighborFinset v ∩ C).card : ℝ) = -lamN := by
    rw [(hverts v hv).1, hmin]; dsimp only [lamN] at heq hden_ne ⊢; rw [heq]
    field_simp [hk_ne, hden_ne, hnc_ne]; ring
  have hsum_deg : (G.neighborFinset v ∩ C).card + (G.neighborFinset v ∩ Cᶜ).card = k := by
    rw [← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff,
      G.card_neighborFinset_eq_degree, hreg.degree_eq v]
  have hsum_r : ((G.neighborFinset v ∩ C).card : ℝ) + ((G.neighborFinset v ∩ Cᶜ).card : ℝ) =
      (k : ℝ) := by exact_mod_cast hsum_deg
  exact ⟨hin_eq, by linarith⟩

end HaemersAdjacencyBound

/-! ### 4. Induced Subgraphs of Regular Graphs -/

section InducedSubgraphInterlacing

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma inducedAverageDegree_eq_sum_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    G.inducedAverageDegree S = (∑ u ∈ S, ∑ v ∈ S, G.adjMatrix ℝ u v) / (S.card : ℝ) := by
  rw [SimpleGraph.inducedAverageDegree_def]; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hterm : ∀ v ∈ S, G.adjMatrix ℝ u v = if G.Adj u v then (1 : ℝ) else 0 := fun v _ ↦ by
    simp [SimpleGraph.adjMatrix_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

private lemma inducedAverageDegree_eq_sum_neighborFinset_inter (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.inducedAverageDegree S = (∑ u ∈ S, ((G.neighborFinset u ∩ S).card : ℝ)) / (S.card : ℝ) := by
  rw [inducedAverageDegree_eq_sum_adjMatrix]; congr 1
  exact Finset.sum_congr rfl fun u _ ↦ sum_adjMatrix_eq_card_inter G u S

omit [DecidableEq V] in
private lemma inducedAverageDegree_le_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (S : Finset V) : G.inducedAverageDegree S ≤ (k : ℝ) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · rw [inducedAverageDegree_eq_sum_neighborFinset_inter,
      div_le_iff₀ (Nat.cast_pos.mpr hSne.card_pos)]
    have hnat : ∑ u ∈ S, (G.neighborFinset u ∩ S).card ≤ k * S.card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ ↦ by
        have hsub := Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset u)
          (s₂ := S))
        rwa [G.card_neighborFinset_eq_degree, hreg.degree_eq u] at hsub
    exact_mod_cast hnat

/-- **Regular induced-subgraph interlacing bound**. -/
theorem regular_induced_subgraph_interlacing {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {S : Finset V} (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    have hn : 2 ≤ Fintype.card V := by
      have := hSne.card_pos; have : S.card < Fintype.card V := by
        rw [← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSuniv)
      omega
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₂ := hA.eigenvalues₀ ⟨1, hn⟩; let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩
    let m : ℝ := S.card; let n : ℝ := Fintype.card V; let ell : ℝ := G.inducedAverageDegree S
    lamN ≤ (n * ell - m * (k : ℝ)) / (n - m) ∧ (n * ell - m * (k : ℝ)) / (n - m) ≤ lam₂ := by
  intro hn hA lam₂ lamN m n ell
  let π : V → Fin 2 := fun v ↦ if v ∈ S then 0 else 1
  have hπ := twoPart_surjective hSne hSuniv; have hfilt := filter_twoPart S
  have hnm_pos : 0 < n - m := card_sub_pos_of_ne_univ hSuniv
  let B := Matrix.quotientMatrix π (G.adjMatrix ℝ)
  have hB00 : B 0 0 = ell := by
    dsimp only [B, ell, m]
    rw [Matrix.quotientMatrix_apply, hfilt.1, inducedAverageDegree_eq_sum_adjMatrix]
  have hrow_all : ∀ u : V, (∑ v ∈ S, G.adjMatrix ℝ u v) + ∑ v ∈ Sᶜ, G.adjMatrix ℝ u v =
      (k : ℝ) := fun u ↦ by
    rw [Finset.sum_add_sum_compl]; simpa [Matrix.mulVec, dotProduct, mul_one] using
      G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := u)
  obtain ⟨hB_row0, hB_row1⟩ := twoPart_quotient_row_sum hSne hSuniv hrow_all
  change B 0 0 + B 0 1 = k at hB_row0; change B 1 0 + B 1 1 = k at hB_row1
  have hbal := twoPart_quotient_bal (G.isSymm_adjMatrix (α := ℝ)) hSne hSuniv
  change m * B 0 1 = (n - m) * B 1 0 at hbal
  have hB01 : B 0 1 = (k : ℝ) - ell := by linarith only [hB00, hB_row0]
  have hB10 : B 1 0 = m * ((k : ℝ) - ell) / (n - m) := by
    rw [eq_div_iff hnm_pos.ne', mul_comm, ← hbal, hB01]
  have hB11 : B 1 1 = (k : ℝ) - m * ((k : ℝ) - ell) / (n - m) := by linarith only [hB_row1, hB10]
  have htrB : B.trace = (k : ℝ) + (n * ell - m * (k : ℝ)) / (n - m) := by
    rw [Matrix.trace_fin_two, hB00, hB11]; field_simp [hnm_pos.ne']; ring
  have hdetB : B.det = (k : ℝ) * ((n * ell - m * (k : ℝ)) / (n - m)) := by
    rw [Matrix.det_fin_two, hB00, hB01, hB10, hB11]; field_simp [hnm_pos.ne']; ring
  let hQ := Matrix.isHermitian_symmetrizedEquitableQuotient_quotientMatrix π hA
  let μ₀ := hQ.eigenvalues₀ ⟨0, by decide⟩; let μ₁ := hQ.eigenvalues₀ ⟨1, by decide⟩
  obtain ⟨hμ_le, _, htr_eq, hdet_eq⟩ := twoPartQuotient_charpoly_trace_det hπ hA
  obtain ⟨hinter, _⟩ := twoPartQuotient_interlacing_and_equitable hπ hA
  let r : ℝ := (n * ell - m * (k : ℝ)) / (n - m)
  have hsum : μ₀ + μ₁ = (k : ℝ) + r := htr_eq.symm.trans htrB
  have hprod : μ₀ * μ₁ = (k : ℝ) * r := hdet_eq.symm.trans hdetB
  have hprod0 : (μ₀ - (k : ℝ)) * (μ₀ - r) = 0 := by linear_combination μ₀ * hsum - hprod
  have hr_le_k : r ≤ (k : ℝ) := by
    have hell_le := inducedAverageDegree_le_of_regular hreg S
    dsimp only [r]; rw [div_le_iff₀ hnm_pos]
    nlinarith only [hell_le, hnm_pos, show (0 : ℝ) < m from Nat.cast_pos.mpr hSne.card_pos]
  have hμ₁_eq : μ₁ = r := by
    rcases mul_eq_zero.mp hprod0 with h0 | h0
    · have hμ₀_eq : μ₀ = (k : ℝ) := sub_eq_zero.mp h0; linarith only [hsum, hμ₀_eq]
    · have hμ₀_eq : μ₀ = r := sub_eq_zero.mp h0
      have hμ₁_k : μ₁ = (k : ℝ) := by linarith only [hsum, hμ₀_eq]
      linarith only [hμ_le, hμ₀_eq, hμ₁_k, hr_le_k]
  change lamN ≤ r ∧ r ≤ lam₂
  exact ⟨by rw [← hμ₁_eq]; exact hinter.2.2.1, by rw [← hμ₁_eq]; exact hinter.2.2.2⟩

/-- **Special case `ℓ = 0`**: on a `k`-regular graph (`1 ≤ k`), recovers Hoffman's bound. -/
theorem regular_induced_subgraph_indep_hoffman [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (S.card : ℝ) ≤ -(Fintype.card V : ℝ) * lamN / ((k : ℝ) - lamN) := by
  intro hA lamN; have hlamN_lt := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  have hden_pos : 0 < (k : ℝ) - lamN := by linarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by nlinarith only [show (0 : ℝ) ≤ Fintype.card V from Nat.cast_nonneg _,
      hlamN_lt]) hden_pos.le
  · have hSuniv := not_univ_of_isIndepSet_of_ne_bot (ne_bot_of_regular_pos G hreg hk) hS
    have hell0 : G.inducedAverageDegree S = 0 := by
      have hzero : ∑ u ∈ S, ∑ v ∈ S, G.adjMatrix ℝ u v = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
          by_cases huv : u = v <;> simp [SimpleGraph.adjMatrix_apply, huv, hS hu hv]
      rw [inducedAverageDegree_eq_sum_adjMatrix, hzero, zero_div]
    obtain ⟨hlo, _⟩ := regular_induced_subgraph_interlacing hreg hSne hSuniv
    rw [hell0, mul_zero, zero_sub] at hlo
    dsimp only [lamN]; rw [le_div_iff₀ hden_pos]
    linarith only [(le_div_iff₀ (card_sub_pos_of_ne_univ hSuniv)).mp hlo]

/-- **Cauchy interlacing lower bound on `λ₂`**: if `G ≠ ⊤`, then `2 ≤ |V|` and `0 ≤ λ₂(A(G))`. -/
theorem second_eigenvalue_adjMatrix_nonneg_of_ne_top {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊤) :
    ∃ hn : 2 ≤ Fintype.card V,
      0 ≤ (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨1, hn⟩ := by
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hno; push Not at hno
    exact hG (by ext u v; exact ⟨fun hadj ↦ hadj.ne, hno u v⟩)
  obtain ⟨u, v, huv, hnadj⟩ := hex
  have hn : 2 ≤ Fintype.card V := have : Nontrivial V := ⟨⟨u, v, huv⟩⟩; Fintype.one_lt_card
  refine ⟨hn, ?_⟩
  let f : Fin 2 ↪ V := ⟨![u, v], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [huv.symm]⟩
  have h01 : ¬ G.Adj (f 0) (f 1) := hnadj; have h10 : ¬ G.Adj (f 1) (f 0) := fun h ↦ h01 h.symm
  have hA : (G.adjMatrix ℝ).IsHermitian := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  have hsub0 : (G.adjMatrix ℝ).submatrix f f = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, h01, h10]
  have hinter := (Matrix.Interlaces.submatrix hA f).eigenvaluesInc_le ⟨0, by decide⟩
  rw [Matrix.IsHermitian.eigenvaluesInc_def, eigenvalues₀_rev0_eq_zero_of_zero _ hsub0,
    Matrix.IsHermitian.eigenvaluesInc_def] at hinter
  have hidx : (⟨0 + (Fintype.card V - Fintype.card (Fin 2)), by
      simp only [Fintype.card_fin]; omega⟩ : Fin (Fintype.card V)).rev = ⟨1, hn⟩ := by
    ext; simp [Fin.val_rev, Fintype.card_fin]; omega
  rwa [hidx] at hinter

/-- Cleared-denominator clique bound for `k`-regular graphs (`2 ≤ |V|`). -/
theorem regular_induced_subgraph_clique_mul_le {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hn : 2 ≤ Fintype.card V)
    {S : Finset V} (hS : G.IsClique (S : Set V)) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₂ := hA.eigenvalues₀ ⟨1, hn⟩
    (S.card : ℝ) * (lam₂ + (Fintype.card V : ℝ) - (k : ℝ)) ≤
      (Fintype.card V : ℝ) * (lam₂ + 1) := by
  intro hA lam₂; rcases eq_or_ne S Finset.univ with rfl | hSuniv
  · have hG_top : G = ⊤ := by
      ext u v; by_cases huv : u = v <;>
        simp [huv, fun h ↦ hS (Finset.mem_univ u) (Finset.mem_univ v) h]
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hdeg : G.degree v₀ = Fintype.card V - 1 := by
      rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset v₀ = Finset.univ.erase v₀ by
          ext w; simp [G.mem_neighborFinset, hG_top, ne_comm],
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hk_eq : (k : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [(hreg.degree_eq v₀).symm.trans hdeg, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
        Nat.cast_one]
    rw [Finset.card_univ, hk_eq]; linarith
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
      have hlam₂_ge : (-1 : ℝ) ≤ lam₂ := by
        let eV := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
        let f : Fin 2 ↪ V := (Fin.castLEEmb hn).trans eV.toEmbedding
        let M := (G.adjMatrix ℝ).submatrix f f; have hA' : (G.adjMatrix ℝ).IsHermitian := hA
        have hM_eq : M = 0 ∨ M = Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) := by
          by_cases hadj : G.Adj (f 0) (f 1)
          · right; ext i j; fin_cases i <;> fin_cases j <;>
              simp [M, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, hadj, hadj.symm]
          · left; have h10 : ¬ G.Adj (f 1) (f 0) := fun h ↦ hadj h.symm
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [M, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, hadj, h10]
        have hinter := (Matrix.Interlaces.submatrix hA' f).eigenvaluesInc_le ⟨0, by decide⟩
        rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def] at hinter
        have hidx : (⟨0 + (Fintype.card V - Fintype.card (Fin 2)), by
            simp only [Fintype.card_fin]; omega⟩ : Fin (Fintype.card V)).rev = ⟨1, hn⟩ := by
          ext; simp [Fin.val_rev, Fintype.card_fin]; omega
        rw [hidx] at hinter
        rcases hM_eq with h0 | hK2
        · linarith only [eigenvalues₀_rev0_eq_zero_of_zero (hA'.submatrix f) h0, hinter]
        · have htr : M.trace = 0 := by simp [hK2, Matrix.trace_fin_two]
          have hdet : M.det = -1 := by simp [hK2, Matrix.det_fin_two]
          obtain ⟨_, htrQ, hdetQ⟩ := trace_det_eq_of_isHermitian_fin_two (hA'.submatrix f)
          change M.trace = _ at htrQ; change M.det = _ at hdetQ
          let a := (hA'.submatrix f).eigenvalues₀ ⟨0, by decide⟩
          let b := (hA'.submatrix f).eigenvalues₀ ⟨1, by decide⟩
          have hsum : a + b = 0 := by linarith only [htr, htrQ]
          have hprod : a * b = -1 := by linarith only [hdet, hdetQ]
          have hle : b ≤ a := (hA'.submatrix f).eigenvalues₀_antitone
            (by decide : (⟨0, by decide⟩ : Fin 2) ≤ ⟨1, by decide⟩)
          have hb : b = -1 := by nlinarith only [hsum, hprod, hle]
          have hrev0 : (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨1, by decide⟩ :=
            Fin.ext (by simp)
          rw [hrev0] at hinter; change b ≤ lam₂ at hinter; linarith only [hb, hinter]
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [hlam₂_ge])
    · obtain ⟨_, hup⟩ := regular_induced_subgraph_interlacing hreg hSne hSuniv
      have hnm_pos := card_sub_pos_of_ne_univ hSuniv
      have hell : G.inducedAverageDegree S = (S.card : ℝ) - 1 := by
        rw [inducedAverageDegree_eq_sum_adjMatrix]
        have hrow : ∀ u ∈ S, ∑ v ∈ S, G.adjMatrix ℝ u v = (S.card : ℝ) - 1 := fun u hu ↦ by
          have hterm : ∀ v ∈ S, G.adjMatrix ℝ u v = if v ∈ S.erase u then (1 : ℝ) else 0 :=
            fun v hv ↦ by by_cases huv : v = u <;> simp [SimpleGraph.adjMatrix_apply,
              Finset.mem_erase, huv, hv, fun h ↦ hS hu hv (Ne.symm h)]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (Finset.erase_subset u S), Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩),
            Nat.cast_one]
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hSne.card_pos).ne']
      rw [hell] at hup; linarith only [(div_le_iff₀ hnm_pos).mp hup]

/-- **Special case `ℓ = m - 1` (clique bound & complement Hoffman reduction)**. -/
theorem regular_induced_subgraph_clique_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hkn : k + 1 < Fintype.card V) :
    have hn : 2 ≤ Fintype.card V := by omega
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₂ := hA.eigenvalues₀ ⟨1, hn⟩
    let hAc := (Gᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian
    let μc := hAc.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩; let kc := Fintype.card V - 1 - k
    0 ≤ lam₂ ∧ 0 < lam₂ + (Fintype.card V : ℝ) - (k : ℝ) ∧
      (∀ S : Finset V, G.IsClique (S : Set V) →
        (S.card : ℝ) ≤ (Fintype.card V : ℝ) * (lam₂ + 1) /
          (lam₂ + (Fintype.card V : ℝ) - (k : ℝ))) ∧
      (G.cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) * (lam₂ + 1) /
        (lam₂ + (Fintype.card V : ℝ) - (k : ℝ)) ∧
      (Fintype.card V : ℝ) * (lam₂ + 1) / (lam₂ + (Fintype.card V : ℝ) - (k : ℝ)) =
        -(Fintype.card V : ℝ) * μc / ((kc : ℝ) - μc) := by
  have hn : 2 ≤ Fintype.card V := by omega
  dsimp only
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian; let lam₂ := hA.eigenvalues₀ ⟨1, hn⟩
  let hAc := (Gᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian
  let μc := hAc.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩; let kc := Fintype.card V - 1 - k
  have hG_ntop : G ≠ ⊤ := fun htop ↦ by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hdeg : G.degree v₀ = Fintype.card V - 1 := by
      rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset v₀ = Finset.univ.erase v₀ by
          ext w; simp [G.mem_neighborFinset, htop, ne_comm],
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [hreg.degree_eq v₀] at hdeg; omega
  obtain ⟨_, hlam₂_nn⟩ := second_eigenvalue_adjMatrix_nonneg_of_ne_top hG_ntop
  have hlam₂_nn' : 0 ≤ lam₂ := hlam₂_nn
  have hden_pos : 0 < lam₂ + (Fintype.card V : ℝ) - (k : ℝ) := by
    have hlt : (k : ℝ) + 1 < (Fintype.card V : ℝ) := by exact_mod_cast hkn
    linarith only [hlam₂_nn', hlt]
  have hS_bound : ∀ S : Finset V, G.IsClique (S : Set V) → (S.card : ℝ) ≤
      (Fintype.card V : ℝ) * (lam₂ + 1) / (lam₂ + (Fintype.card V : ℝ) - (k : ℝ)) := fun S hS ↦
    (le_div_iff₀ hden_pos).mpr (regular_induced_subgraph_clique_mul_le hreg hn hS)
  have hclique_bound : (G.cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) * (lam₂ + 1) /
      (lam₂ + (Fintype.card V : ℝ) - (k : ℝ)) := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum; simpa [hS.card_eq] using hS_bound S hS.isClique
  have hμc_eq : μc = -lam₂ - 1 := eigenvalues₀_compl_last_eq_of_regular hreg hn
  have hkc_cast : (kc : ℝ) = (Fintype.card V : ℝ) - 1 - (k : ℝ) := by
    dsimp only [kc]; rw [Nat.cast_sub (by omega : k ≤ Fintype.card V - 1),
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  refine ⟨hlam₂_nn', hden_pos, hS_bound, hclique_bound, ?_⟩
  dsimp only [lam₂, μc, kc] at hμc_eq hkc_cast ⊢; rw [hμc_eq, hkc_cast]; ring_nf

end InducedSubgraphInterlacing

end Papers.arxiv_2102_05529
