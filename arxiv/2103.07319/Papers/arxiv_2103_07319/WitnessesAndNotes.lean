module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond John Higham, Henry-Louis de
   Kergorlay, "Epidemics on Hypergraphs: Spectral Thresholds for Extinction", arXiv:2103.07319
   (v1), https://arxiv.org/abs/2103.07319, DOI: https://doi.org/10.1098/rspa.2021.0232. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07319.CollectiveContagion
public import Papers.arxiv_2103_07319.MeanFieldExistence
public import Papers.arxiv_2103_07319.Persistence

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Intended-Domain Witnesses and Formal Source Counterexamples

Provides unconditional non-degenerate joint-hypothesis witness theorems for every major theorem
family in `arXiv:2103.07319v1` (using a `Fin 3` hypergraph with a size-3 hyperedge and the
saturating concave infection function `f(x) = x / (1 + x)`), together with formal counterexamples
under standard Lean axioms documenting each source repair in `README.md` (`## Formalization Notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2103_07319

/-- File-local `Fintype` instance for the finite hyperedge set of a hypergraph on a finite
vertex type. -/
noncomputable local instance instFintypeHypergraphEdgeSetWN {V : Type*} [Finite V]
    (H : Hypergraph V) : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet

private lemma sum_edgeSet_singleton {V : Type*} (H : Hypergraph V) {_ : Fintype H.edgeSet}
    (e : Set V) (he : ∀ h : H.edgeSet, (h : Set V) = e) (mem : e ∈ H.edgeSet)
    (g : H.edgeSet → ℝ) : ∑ h : H.edgeSet, g h = g ⟨e, mem⟩ :=
  Fintype.sum_eq_single ⟨e, mem⟩ fun h hh ↦ absurd (Subtype.ext (he h)) hh

private lemma maxEdgeSize_singleton {V : Type*} [Fintype V] (H : Hypergraph V)
    (e : Set V) (he : ∀ h : H.edgeSet, (h : Set V) = e) (mem : e ∈ H.edgeSet) :
    maxEdgeSize H = e.ncard := by
  rw [maxEdgeSize_def]
  apply le_antisymm
  · refine Finset.sup_le fun h _ ↦ ?_
    rw [he h]
  · refine le_trans le_rfl ?_
    convert Finset.le_sup (f := fun h : H.edgeSet ↦ (h : Set V).ncard)
      (Finset.mem_univ (⟨e, mem⟩ : H.edgeSet))

private lemma sum_edgeSet_pair {V : Type*} (H : Hypergraph V) {_ : Fintype H.edgeSet}
    (e₁ e₂ : Set V) (he : ∀ h : H.edgeSet, (h : Set V) = e₁ ∨ (h : Set V) = e₂)
    (m₁ : e₁ ∈ H.edgeSet) (m₂ : e₂ ∈ H.edgeSet) (hne : e₁ ≠ e₂) (g : H.edgeSet → ℝ) :
    ∑ h : H.edgeSet, g h = g ⟨e₁, m₁⟩ + g ⟨e₂, m₂⟩ := by
  let eEquiv : Fin 2 ≃ H.edgeSet :=
    { toFun := fun k ↦ if k = 0 then ⟨e₁, m₁⟩ else ⟨e₂, m₂⟩
      invFun := fun h ↦ if (h : Set V) = e₁ then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hne.symm]
      right_inv := fun h ↦ by
        rcases he h with h1 | h2
        · dsimp only
          have hval : (if (h : Set V) = e₁ then (0 : Fin 2) else 1) = 0 := by simp [h1]
          rw [hval]
          exact Subtype.ext h1.symm
        · dsimp only
          have hne1 : (h : Set V) ≠ e₁ := fun he1 ↦ hne (he1.symm.trans h2)
          have hval : (if (h : Set V) = e₁ then (0 : Fin 2) else 1) = 1 := by simp [hne1]
          rw [hval]
          exact Subtype.ext h2.symm }
  rw [← Fintype.sum_equiv eEquiv (fun k ↦ g (eEquiv k)) g (fun _ ↦ rfl), Fin.sum_univ_two]
  rfl

/-! ### 1. Non-Degenerate Intended-Domain Witnesses (`Fin 3` Hypergraph & `f(x) = x / (1 + x)`) -/
section Witnesses

/-- Three-vertex hypergraph `{0, 1, 2}` with one hyperedge of size `3`. -/
def triHypergraph : Hypergraph (Fin 3) where
  vertexSet := univ
  edgeSet := {univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := subset_univ _

theorem triHypergraph_def : triHypergraph =
    { vertexSet := univ
      edgeSet := {univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ subset_univ _ } := by rfl

/-- Saturating concave infection rate `f(x) = x / (1 + x)`. -/
noncomputable def satInfection (x : ℝ) : ℝ := x / (1 + x)

theorem satInfection_def (x : ℝ) : satInfection x = x / (1 + x) := by rfl

private lemma satInfection_zero : satInfection 0 = 0 := by simp [satInfection]

private lemma satInfection_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ satInfection x :=
  div_nonneg hx (by linarith)

private lemma satInfection_concave : ConcaveOn ℝ (Ici 0) satInfection := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have h1x : 0 < 1 + x := by linarith
  have h1y : 0 < 1 + y := by linarith
  have hcomb0 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  have h1c : 0 < 1 + (a * x + b * y) := by linarith
  simp only [satInfection, smul_eq_mul]
  have hsum : a * (x / (1 + x)) + b * (y / (1 + y)) =
      (a * x * (1 + y) + (1 + x) * (b * y)) / ((1 + x) * (1 + y)) := by
    field_simp [h1x.ne', h1y.ne']
  rw [hsum, div_le_div_iff₀ (mul_pos h1x h1y) h1c]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  have hid :
      (a * x + (1 - a) * y) * ((1 + x) * (1 + y)) -
        (a * x * (1 + y) + (1 + x) * ((1 - a) * y)) * (1 + (a * x + (1 - a) * y)) =
      a * (1 - a) * (x - y) ^ 2 := by ring
  have hsq : 0 ≤ a * (1 - a) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
  linarith

private lemma satInfection_contDiffAt : ContDiffAt ℝ 1 satInfection 0 := by
  change ContDiffAt ℝ 1 (fun x : ℝ ↦ x / (1 + x)) 0
  exact contDiffAt_id.div (contDiffAt_const.add contDiffAt_id) (by norm_num)

private lemma satInfection_deriv_zero : deriv satInfection 0 = 1 := by
  have hd : HasDerivAt satInfection 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0))
      (by norm_num)
    convert h using 1
    · funext x; rfl
    · norm_num
  exact hd.deriv

private lemma triHypergraph_incidence_one (i : Fin 3) (h : triHypergraph.edgeSet) :
    incidenceMatrix triHypergraph i h = 1 := by
  have hh : (h : Set (Fin 3)) = univ := Set.mem_singleton_iff.mp h.2
  classical simp [incidenceMatrix_apply, hh]

private lemma triHypergraph_cooccurrence_one (i j : Fin 3) :
    cooccurrenceMatrix triHypergraph i j = 1 := by
  rw [cooccurrenceMatrix_apply, sum_edgeSet_singleton triHypergraph Set.univ
    (fun h ↦ Set.mem_singleton_iff.mp h.2) rfl]
  rw [triHypergraph_incidence_one, triHypergraph_incidence_one, mul_one]

private lemma triHypergraph_maxEdgeSize : maxEdgeSize triHypergraph = 3 := by
  rw [maxEdgeSize_singleton triHypergraph Set.univ (fun h ↦ Set.mem_singleton_iff.mp h.2) rfl]
  simp

private lemma triHypergraph_largestEigenvalue :
    largestEigenvalue (cooccurrenceMatrix_isHermitian triHypergraph) = 3 := by
  apply le_antisymm
  · obtain ⟨x, hx1, heig⟩ :=
      exists_unit_eigenvector_largestEigenvalue (cooccurrenceMatrix_isHermitian triHypergraph)
    have hquad : x ⬝ᵥ (cooccurrenceMatrix triHypergraph *ᵥ x) = (∑ i : Fin 3, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, triHypergraph_cooccurrence_one, one_mul,
        ← sum_mul, sq]
    have hcs : (∑ i : Fin 3, x i) ^ 2 ≤ 3 * (x ⬝ᵥ x) := by
      simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 3 ↦ (1 : ℝ)) x
    have h1 : largestEigenvalue (cooccurrenceMatrix_isHermitian triHypergraph) =
        x ⬝ᵥ (cooccurrenceMatrix triHypergraph *ᵥ x) := by
      rw [heig, dotProduct_smul, hx1, smul_eq_mul, mul_one]
    rw [hx1, mul_one] at hcs
    linarith
  · let u : Fin 3 → ℝ := fun _ ↦ 1 / Real.sqrt 3
    have hu1 : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct, Fin.sum_univ_three]
      rw [show (1 / Real.sqrt 3 * (1 / Real.sqrt 3) + 1 / Real.sqrt 3 * (1 / Real.sqrt 3) +
        1 / Real.sqrt 3 * (1 / Real.sqrt 3)) = 3 / (Real.sqrt 3) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have hueig : cooccurrenceMatrix triHypergraph *ᵥ u = (3 : ℝ) • u := by
      ext i
      simp [Matrix.mulVec, dotProduct, triHypergraph_cooccurrence_one, u]
    have hle :=
      dotProduct_mulVec_le_largestEigenvalue (cooccurrenceMatrix_isHermitian triHypergraph) u
    simpa [hueig, dotProduct_smul, hu1] using hle

private lemma algebraicConnectivity_ge_of_sum_zero {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) {c : ℝ}
    (hc : ∀ u : Fin n → ℝ, ∑ i : Fin n, u i = 0 → laplacianMatrix W *ᵥ u = c • u) :
    c ≤ algebraicConnectivity hW (by simpa using hn) := by
  let L := laplacianMatrix W
  have hL : L.IsHermitian := laplacianMatrix_isHermitian hW
  rw [algebraicConnectivity_def, hL.eigenvaluesInc_eq_minMaxFunctional ⟨1, by simp; omega⟩,
    Matrix.minMaxFunctional_def]
  have hne : {r : ℝ | ∃ F : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ F = (⟨1, by simp; omega⟩ : Fin (Fintype.card (Fin n))).1 + 1 ∧
      Matrix.subspaceSupNonZero (Matrix.rayleighQuotient L) F = r}.Nonempty := by
    let v₁ : Fin n → ℝ := fun _ ↦ 1
    let v₂ : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
    have hlin : LinearIndependent ℝ ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 * 1 + g 1 * 1 = 0 := by
        simpa [v₁, v₂] using congrFun hg ⟨0, by omega⟩
      have h1 : g 0 * 1 + g 1 * (-1) = 0 := by
        simpa [v₁, v₂] using congrFun hg ⟨1, by omega⟩
      have hg0 : g 0 = 0 := by linarith
      have hg1 : g 1 = 0 := by linarith
      intro i; fin_cases i <;> assumption
    let F := Submodule.span ℝ (Set.range ![v₁, v₂])
    refine ⟨Matrix.subspaceSupNonZero (Matrix.rayleighQuotient L) F, F, ?_, rfl⟩
    rw [finrank_span_eq_card hlin]; simp
  refine le_csInf hne ?_
  rintro r ⟨F, hF_dim, rfl⟩
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : Fin n, v i
      map_add' := fun u v ↦ Finset.sum_add_distrib
      map_smul' := fun a u ↦ by simp [Finset.mul_sum] }
  let ψ : F →ₗ[ℝ] ℝ := φ.domRestrict F
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ψ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    have hrange : Module.finrank ℝ (LinearMap.range ψ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range ψ)
    have hF2 : Module.finrank ℝ F = 2 := by simpa using hF_dim
    omega
  have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨⟨u, huF⟩, huker, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu_ne : u ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have husum : ∑ i : Fin n, u i = 0 := by simpa [ψ, φ] using huker
  have hLu : L *ᵥ u = c • u := hc u husum
  have hray : Matrix.rayleighQuotient L u = c := by
    have huu : u ⬝ᵥ u ≠ 0 := fun h ↦ hu_ne (funext fun i ↦ mul_self_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp h i (Finset.mem_univ i)))
    rw [Matrix.rayleighQuotient_def, hLu, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ huu]
  rw [Matrix.subspaceSupNonZero_def, ← hray]
  exact le_csSup (hL.bddAbove_rayleighQuotient F) ⟨u, huF, hu_ne, rfl⟩

private lemma triHypergraph_algebraicConnectivity_ge :
    3 ≤ algebraicConnectivity (cooccurrenceMatrix_isHermitian triHypergraph) (by decide) := by
  refine algebraicConnectivity_ge_of_sum_zero (by decide)
    (cooccurrenceMatrix_isHermitian triHypergraph) fun u husum ↦ ?_
  ext i
  simp only [laplacianMatrix_def, degreeMatrix_def, triHypergraph_cooccurrence_one,
    sum_const, card_fin, nsmul_eq_mul, mul_one, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ x : Fin 3, ((if i = x then ((3 : ℕ) : ℝ) else 0) - 1) * u x =
      3 * u i - ∑ x : Fin 3, u x := by
    simp [sub_mul, sum_sub_distrib, ite_mul, Finset.sum_ite_eq, Finset.mem_univ]
  rw [h1, husum, sub_zero, mul_comm]

/-- Non-degenerate joint witness for `local_asymptotic_stability`, `global_asymptotic_stability`,
`existsUnique_meanFieldSolution_hypercube`, `exists_local_meanFieldSolution`,
`exponential_decay_concave`, and `expected_extinctionTime_le_concave` on `triHypergraph` with
`f(x) = x / (1 + x)`, `β = 1 / 6`, `δ = 1`, `i₀ = 1 / 2`. -/
theorem witness_concave_extinction_and_meanField :
    ∃ (P₀ : Fin 3 → ℝ) (P : ℝ → (Fin 3 → ℝ)) (Λ : ℝ),
      (∀ i, P₀ i ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < Λ ∧
      (∀ x, Matrix.departureRate (sisGenerator triHypergraph (1 / 6) 1 satInfection) x ≤ Λ) ∧
      P 0 = P₀ ∧
      IsMeanFieldSolution (meanFieldVectorField triHypergraph (1 / 6) 1 satInfection) P ∧
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) atTop (𝓝 0) ∧
      (∀ t ≥ 0, (sisMeasure (bernoulliProductDist (1 / 2)) Λ).real
          {p | 0 < infectedCount
            (sisProcess (sisGenerator triHypergraph (1 / 6) 1 satInfection) Λ t p)} ≤
          3 * (1 / 2 : ℝ) * Real.exp ((-1 / 2 : ℝ) * t)) ∧
      (∫⁻ p, extinctionTime (sisGenerator triHypergraph (1 / 6) 1 satInfection) Λ p
          ∂sisMeasure (bernoulliProductDist (1 / 2)) Λ).toReal ≤
        (Real.log 3 + 1) / (1 / 2) := by
  let P₀ : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hP₀ : ∀ i, P₀ i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hdiff : DifferentiableAt ℝ satInfection 0 :=
    satInfection_contDiffAt.differentiableAt (by simp)
  have hspec : largestEigenvalue (cooccurrenceMatrix_isHermitian triHypergraph) *
      (deriv satInfection 0 * (1 / 6 : ℝ) / 1) < 1 := by
    rw [triHypergraph_largestEigenvalue, satInfection_deriv_zero]; norm_num
  obtain ⟨P, hP0_eq, hP_sol, _, _⟩ := existsUnique_meanFieldSolution_hypercube triHypergraph
    (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (0 : ℝ) < 1) satInfection_zero
    (fun _ hx ↦ satInfection_nonneg hx) satInfection_concave hdiff hP₀
  have hstab := global_asymptotic_stability triHypergraph (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (0 : ℝ) < 1) satInfection_zero (fun _ hx ↦ satInfection_nonneg hx)
    satInfection_concave hdiff hspec
  have hP_lim : Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) atTop (𝓝 0) :=
    (hstab.2 P hP_sol (fun i ↦ by simp [hP0_eq, P₀]; norm_num)).2.2
  obtain ⟨Λ, hΛ, hbdd⟩ :=
    exists_uniformizationRate (sisGenerator triHypergraph (1 / 6) 1 satInfection)
  have hdec : ∀ t ≥ 0, (sisMeasure (bernoulliProductDist (1 / 2)) Λ).real
      {p | 0 < infectedCount
        (sisProcess (sisGenerator triHypergraph (1 / 6) 1 satInfection) Λ t p)} ≤
      3 * (1 / 2 : ℝ) * Real.exp ((-1 / 2 : ℝ) * t) := fun t ht ↦ by
    have h := exponential_decay_concave triHypergraph (by norm_num : (0 : ℝ) ≤ 1 / 6)
      (by norm_num : (0 : ℝ) < 1) satInfection_concave satInfection_zero
      (fun _ hx ↦ satInfection_nonneg hx) hdiff (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      hΛ hbdd ht
    rw [triHypergraph_largestEigenvalue, satInfection_deriv_zero] at h
    norm_num at h ⊢; exact h
  have hext := expected_extinctionTime_le_concave triHypergraph (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (by norm_num : (0 : ℝ) < 1) satInfection_concave satInfection_zero
    (fun _ hx ↦ satInfection_nonneg hx) hdiff (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    hΛ hbdd (by rw [triHypergraph_largestEigenvalue, satInfection_deriv_zero]; norm_num)
  rw [triHypergraph_largestEigenvalue, satInfection_deriv_zero] at hext
  refine ⟨P₀, P, Λ, hP₀, hΛ, hbdd, hP0_eq, hP_sol, hP_lim, hdec, ?_⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hext
  convert hext.2 using 2
  norm_num

/-- Non-degenerate joint witness for `persistence_extinctionTime_lower_bound_bernoulli`
(`Theorem 8.5`) on `triHypergraph` with `f = id`, `β = 1`, `δ = 1`, `i₀ = 1 / 2`. -/
theorem witness_persistence_lower_bound :
    ∃ Λ : ℝ, 0 < Λ ∧
      (∀ x, Matrix.departureRate (sisGenerator triHypergraph 1 1 id) x ≤ Λ) ∧
      (let m := Fintype.card (Fin 3) / 2
       let M := (maxEdgeSize triHypergraph : ℝ) - 1
       let r := (M * 1) / (id M * 1 * cheegerConstant triHypergraph m)
       0 < r ∧ r < 1 ∧
       (1 - (1 - (1 / 2 : ℝ)) ^ Fintype.card (Fin 3)) * ((1 - r) / Real.exp 1) ≤
         (sisMeasure (bernoulliProductDist (1 / 2)) Λ).real
           {p | ENNReal.ofReal ((Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) / (2 * (m : ℝ) * 1)) <
             extinctionTime (sisGenerator triHypergraph 1 1 id) Λ p}) := by
  have hemax : 2 ≤ maxEdgeSize triHypergraph := by rw [triHypergraph_maxEdgeSize]; decide
  have hspec : (2 * (((maxEdgeSize triHypergraph : ℝ) - 1) /
      id ((maxEdgeSize triHypergraph : ℝ) - 1))) * ((1 : ℝ) / 1) <
      algebraicConnectivity (cooccurrenceMatrix_isHermitian triHypergraph) (by decide) := by
    rw [triHypergraph_maxEdgeSize]; norm_num
    linarith [triHypergraph_algebraicConnectivity_ge]
  obtain ⟨Λ, hΛ, hbdd⟩ := exists_uniformizationRate (sisGenerator triHypergraph 1 1 id)
  obtain ⟨_, hr_pos, hr_lt⟩ := persistence_ratio_lt_one triHypergraph (by decide) hemax
    one_pos one_pos (by rw [triHypergraph_maxEdgeSize]; norm_num) hspec
  have hpers := persistence_extinctionTime_lower_bound_bernoulli triHypergraph (by decide) hemax
    one_pos one_pos rfl (fun _ hx ↦ hx) (concaveOn_id (convex_Ici 0))
    (by rw [triHypergraph_maxEdgeSize]; norm_num) hspec hΛ hbdd
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  exact ⟨Λ, hΛ, hbdd, hr_pos, hr_lt, hpers⟩

/-- Non-degenerate joint witness for `collective_contagion_step_decay` (`Theorem 9.1`) and
`collective_contagion_hinge_decay` (`Theorem 9.2`) on `triHypergraph` with `e_max = 3`, `c = 1 < 2`,
`β = 1 / 6`, `δ = 1`, `i₀ = 1 / 2`. -/
theorem witness_collective_contagion :
    ∃ Λ₁ Λ₂ : ℝ, 0 < Λ₁ ∧ 0 < Λ₂ ∧
      (∀ x, Matrix.departureRate (sisGenerator triHypergraph (1 / 6) 1 (stepContagion 1 1)) x ≤
        Λ₁) ∧
      (∀ x, Matrix.departureRate (sisGenerator triHypergraph (1 / 6) 1 (hingeContagion 1)) x ≤ Λ₂) ∧
      (∀ t ≥ 0, (sisMeasure (bernoulliProductDist (1 / 2)) Λ₁).real
          {p | 0 < infectedCount
            (sisProcess (sisGenerator triHypergraph (1 / 6) 1 (stepContagion 1 1)) Λ₁ t p)} ≤
          3 * (1 / 2 : ℝ) * Real.exp ((-1 / 2 : ℝ) * t)) ∧
      (∀ t ≥ 0, (sisMeasure (bernoulliProductDist (1 / 2)) Λ₂).real
          {p | 0 < infectedCount
            (sisProcess (sisGenerator triHypergraph (1 / 6) 1 (hingeContagion 1)) Λ₂ t p)} ≤
          3 * (1 / 2 : ℝ) * Real.exp ((-3 / 4 : ℝ) * t)) := by
  obtain ⟨Λ₁, hΛ₁, hbdd₁⟩ :=
    exists_uniformizationRate (sisGenerator triHypergraph (1 / 6) 1 (stepContagion 1 1))
  obtain ⟨Λ₂, hΛ₂, hbdd₂⟩ :=
    exists_uniformizationRate (sisGenerator triHypergraph (1 / 6) 1 (hingeContagion 1))
  refine ⟨Λ₁, Λ₂, hΛ₁, hΛ₂, hbdd₁, hbdd₂, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := collective_contagion_step_decay triHypergraph (by norm_num : (0 : ℝ) ≤ 1 / 6)
      one_pos one_pos one_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hΛ₁ hbdd₁ ht
    rw [triHypergraph_largestEigenvalue] at h; norm_num at h ⊢; exact h
  · have hc_lt : (1 : ℝ) < (maxEdgeSize triHypergraph : ℝ) - 1 := by
      rw [triHypergraph_maxEdgeSize]; norm_num
    have h := collective_contagion_hinge_decay triHypergraph (by norm_num : (0 : ℝ) ≤ 1 / 6)
      one_pos one_pos hc_lt (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hΛ₂ hbdd₂ ht
    rw [triHypergraph_largestEigenvalue, triHypergraph_maxEdgeSize] at h
    norm_num at h ⊢; exact h

end Witnesses

/-! ### 2. Formal Source Counterexamples (`README.md ## Formalization Notes`) -/
section SourceCounterexamples

/-- **Counterexample 1 (Lemma 6.3, `main.tex:935`)**: for non-symmetric real matrices `A = B - Λ`
with `Λ ≥ 0` diagonal, the largest real eigenvalue need not satisfy `λ(A) ≤ λ(B)`. Specifically,
`B = !![0, 2; -4, 6]` has real eigenvalues `{2, 4}` (all `≤ 4`), whereas `A = B - diag(3, 0)` has
eigenvalue `5 > 4`. -/
theorem counterexample_lemma_6_3_nonsymmetric :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (Λ : Fin 2 → ℝ),
      (∀ i, 0 ≤ Λ i) ∧
      A = B - Matrix.diagonal Λ ∧
      Module.End.HasEigenvalue (Matrix.toLin' B) 4 ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' B) μ → μ ≤ 4) ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) 5 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; -4, 6]
  let Λ : Fin 2 → ℝ := ![3, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := B - Matrix.diagonal Λ
  refine ⟨A, B, Λ, fun i ↦ by fin_cases i <;> norm_num [Λ], rfl, ?_, fun μ hμ ↦ ?_, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := (![1, 2] : Fin 2 → ℝ)) ⟨?_, fun h ↦ by simpa using congrFun h 0⟩
    simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct] <;> norm_num
  · obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv : B *ᵥ v = μ • v := by simpa [Module.End.mem_eigenspace_iff] using hv_eig
    have h0 : 2 * v 1 = μ * v 0 := by simpa [B, Matrix.mulVec, dotProduct] using congrFun hv 0
    have h1 : -4 * v 0 + 6 * v 1 = μ * v 1 := by
      simpa [B, Matrix.mulVec, dotProduct] using congrFun hv 1
    have hmul : (μ ^ 2 - 6 * μ + 8) * v 0 = 0 := by linear_combination -(μ - 6) * h0 - 2 * h1
    have hmul1 : (μ ^ 2 - 6 * μ + 8) * v 1 = 0 := by linear_combination 4 * h0 - μ * h1
    have hpoly : μ ^ 2 - 6 * μ + 8 = 0 := by
      by_contra hne
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hmul).resolve_left hne
      have hv1 : v 1 = 0 := (mul_eq_zero.mp hmul1).resolve_left hne
      exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
    have hfac : (μ - 2) * (μ - 4) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := (![1, 4] : Fin 2 → ℝ)) ⟨?_, fun h ↦ by simpa using congrFun h 0⟩
    simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext i; fin_cases i <;> simp [A, B, Λ, Matrix.mulVec, dotProduct] <;> norm_num

private def pairHypergraph : Hypergraph (Fin 2) where
  vertexSet := univ
  edgeSet := {univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := subset_univ _

private lemma pairHypergraph_incidence_one (i : Fin 2) (h : pairHypergraph.edgeSet) :
    incidenceMatrix pairHypergraph i h = 1 := by
  have hh : (h : Set (Fin 2)) = univ := Set.mem_singleton_iff.mp h.2
  classical simp [incidenceMatrix_apply, hh]

private lemma pairHypergraph_cooccurrence_one (i j : Fin 2) :
    cooccurrenceMatrix pairHypergraph i j = 1 := by
  rw [cooccurrenceMatrix_apply, sum_edgeSet_singleton pairHypergraph Set.univ
    (fun h ↦ Set.mem_singleton_iff.mp h.2) rfl,
    pairHypergraph_incidence_one, pairHypergraph_incidence_one, mul_one]

private lemma pairHypergraph_maxEdgeSize : maxEdgeSize pairHypergraph = 2 := by
  rw [maxEdgeSize_singleton pairHypergraph Set.univ (fun h ↦ Set.mem_singleton_iff.mp h.2) rfl]
  simp

private lemma pairHypergraph_largestEigenvalue :
    largestEigenvalue (cooccurrenceMatrix_isHermitian pairHypergraph) = 2 := by
  apply le_antisymm
  · obtain ⟨x, hx1, heig⟩ :=
      exists_unit_eigenvector_largestEigenvalue (cooccurrenceMatrix_isHermitian pairHypergraph)
    have hquad : x ⬝ᵥ (cooccurrenceMatrix pairHypergraph *ᵥ x) = (∑ i : Fin 2, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, pairHypergraph_cooccurrence_one, one_mul, ← sum_mul, sq]
    have hcs : (∑ i : Fin 2, x i) ^ 2 ≤ 2 * (x ⬝ᵥ x) := by
      simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 2 ↦ (1 : ℝ)) x
    have h1 : largestEigenvalue (cooccurrenceMatrix_isHermitian pairHypergraph) =
        x ⬝ᵥ (cooccurrenceMatrix pairHypergraph *ᵥ x) := by
      rw [heig, dotProduct_smul, hx1, smul_eq_mul, mul_one]
    rw [hx1, mul_one] at hcs; linarith
  · let u : Fin 2 → ℝ := fun _ ↦ 1 / Real.sqrt 2
    have hu1 : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct, Fin.sum_univ_two]
      rw [show (1 / Real.sqrt 2 * (1 / Real.sqrt 2) + 1 / Real.sqrt 2 * (1 / Real.sqrt 2)) =
        2 / (Real.sqrt 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
      norm_num
    have hueig : cooccurrenceMatrix pairHypergraph *ᵥ u = (2 : ℝ) • u := by
      ext i; simp [Matrix.mulVec, dotProduct, pairHypergraph_cooccurrence_one, u]
    have hle := dotProduct_mulVec_le_largestEigenvalue
      (cooccurrenceMatrix_isHermitian pairHypergraph) u
    simpa [hueig, dotProduct_smul, hu1] using hle

/-- **Counterexample 2 (Theorems 8.3, 9.1, and 9.2, `main.tex:1278,1435,1453`)**: on the
non-degenerate 2-vertex hypergraph with edge `{0, 1}` (`e_max = 2`, `λ(W) = 2`) and subcritical
rates `β = 1/2`, `δ = 2` (`i₀ = 1`), omitting the time factor `t` inside `exp(...)` makes the
literal displayed bounds of Theorems 8.3 (partitioned `f = id`), 9.1 (`stepContagion 1 1`), and
9.2 (`hingeContagion (1/2)`) false at `t = 0` (`ℙ(∑ X_i(0) > 0) = 1` exceeds `2 * exp(-1)` and
`2 * exp(-3/2)`). -/
theorem counterexample_omitted_time_factor :
    ∃ (H : Hypergraph (Fin 2)) (Λ₁ Λ₂ Λ₃ : ℝ),
      2 ≤ maxEdgeSize H ∧
      0 < Λ₁ ∧ (∀ x, Matrix.departureRate
        (partitionedSisGenerator H (fun _ : H.edgeSet ↦ ()) (1 / 2) 2 (fun _ : Unit ↦ id)) x ≤
        Λ₁) ∧
      0 < Λ₂ ∧ (∀ x, Matrix.departureRate (sisGenerator H (1 / 2) 2 (stepContagion 1 1)) x ≤
        Λ₂) ∧
      0 < Λ₃ ∧ (∀ x, Matrix.departureRate
        (sisGenerator H (1 / 2) 2 (hingeContagion (1 / 2))) x ≤ Λ₃) ∧
      (let hWk := weightedCooccurrenceMatrix_isHermitian H (fun _ : H.edgeSet ↦ ())
         (fun _ : Unit ↦ id)
       let hW := cooccurrenceMatrix_isHermitian H
       largestEigenvalue hWk * (1 / 2 : ℝ) / 2 < 1 ∧
       (Fintype.card (Fin 2) : ℝ) * 1 * Real.exp ((1 / 2 : ℝ) * largestEigenvalue hWk - 2) <
         (sisMeasure (bernoulliProductDist 1) Λ₁).real
           {p | 0 < infectedCount (sisProcess
             (partitionedSisGenerator H (fun _ : H.edgeSet ↦ ()) (1 / 2) 2 (fun _ : Unit ↦ id))
             Λ₁ 0 p)} ∧
       largestEigenvalue hW < (1 / 1 : ℝ) * (2 / (1 / 2 : ℝ)) ∧
       (Fintype.card (Fin 2) : ℝ) * 1 *
         Real.exp ((1 / 2 : ℝ) * (1 / 1) * largestEigenvalue hW - 2) <
         (sisMeasure (bernoulliProductDist 1) Λ₂).real
           {p | 0 < infectedCount (sisProcess (sisGenerator H (1 / 2) 2 (stepContagion 1 1))
             Λ₂ 0 p)} ∧
       (1 / 2 : ℝ) < (maxEdgeSize H : ℝ) - 1 ∧
       largestEigenvalue hW <
         (((maxEdgeSize H : ℝ) - 1) / ((maxEdgeSize H : ℝ) - 1 - (1 / 2 : ℝ))) *
           (2 / (1 / 2 : ℝ)) ∧
       (Fintype.card (Fin 2) : ℝ) * 1 *
         Real.exp ((1 / 2 : ℝ) * (((maxEdgeSize H : ℝ) - 1 - (1 / 2 : ℝ)) /
           ((maxEdgeSize H : ℝ) - 1)) * largestEigenvalue hW - 2) <
         (sisMeasure (bernoulliProductDist 1) Λ₃).real
           {p | 0 < infectedCount (sisProcess (sisGenerator H (1 / 2) 2 (hingeContagion (1 / 2)))
             Λ₃ 0 p)}) := by
  let H := pairHypergraph
  have hemax : maxEdgeSize H = 2 := pairHypergraph_maxEdgeSize
  have heig : largestEigenvalue (cooccurrenceMatrix_isHermitian H) = 2 :=
    pairHypergraph_largestEigenvalue
  have hWk_eq : weightedCooccurrenceMatrix H (fun _ : H.edgeSet ↦ ()) (fun _ : Unit ↦ id) =
      cooccurrenceMatrix H := by
    ext i j
    simp only [weightedCooccurrenceMatrix_def, Fintype.sum_unique, Matrix.smul_apply,
      smul_eq_mul, categoryCooccurrenceMatrix_apply, cooccurrenceMatrix_apply]
    rw [show deriv (id : ℝ → ℝ) 0 = 1 from by simp, one_mul]
    refine sum_congr rfl fun h _ ↦ ?_
    classical simp [categoryIncidenceMatrix_apply, incidenceMatrix_apply]
  have heigWk : largestEigenvalue (weightedCooccurrenceMatrix_isHermitian H
      (fun _ : H.edgeSet ↦ ()) (fun _ : Unit ↦ id)) = 2 := by
    rw [largestEigenvalue_congr hWk_eq _ (cooccurrenceMatrix_isHermitian H), heig]
  let Q₁ := partitionedSisGenerator H (fun _ : H.edgeSet ↦ ()) (1 / 2) 2 (fun _ : Unit ↦ id)
  let Q₂ := sisGenerator H (1 / 2) 2 (stepContagion 1 1)
  let Q₃ := sisGenerator H (1 / 2) 2 (hingeContagion (1 / 2))
  obtain ⟨Λ₁, hΛ₁, hbdd₁⟩ := exists_uniformizationRate Q₁
  obtain ⟨Λ₂, hΛ₂, hbdd₂⟩ := exists_uniformizationRate Q₂
  obtain ⟨Λ₃, hΛ₃, hbdd₃⟩ := exists_uniformizationRate Q₃
  have hQ₁ : Q₁.IsMarkovGenerator :=
    isMarkovGenerator_partitionedSisGenerator H _ (by norm_num) (by norm_num) fun _ _ h ↦ h
  have hQ₂ : Q₂.IsMarkovGenerator :=
    isMarkovGenerator_sisGenerator H (by norm_num) (by norm_num) fun _ _ ↦
      stepContagion_nonneg zero_le_one _
  have hQ₃ : Q₃.IsMarkovGenerator :=
    isMarkovGenerator_sisGenerator H (by norm_num) (by norm_num) fun _ _ ↦ by
      simp [hingeContagion_apply]
  let x₁ : Fin 2 → Bool := fun _ ↦ true
  have hx₁_ne : x₁ ≠ zeroState := fun h ↦ by
    simpa [x₁, zeroState_apply] using congrFun h 0
  have hbern : ∀ x₀ : Fin 2 → Bool, bernoulliProductDist 1 x₀ = if x₀ = x₁ then 1 else 0 := by
    intro x₀; split_ifs with h
    · subst h; simp [bernoulliProductDist_apply, x₁]
    · simp only [bernoulliProductDist_apply]
      have hex : ∃ i : Fin 2, x₀ i = false := by
        by_contra hall; push Not at hall
        exact h (funext fun i ↦ Bool.eq_true_of_not_eq_false (hall i))
      obtain ⟨i, hi⟩ := hex
      exact prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hprob_one : ∀ {Q : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ} {Λ : ℝ},
      Q.IsMarkovGenerator → 0 < Λ → (∀ x, Matrix.departureRate Q x ≤ Λ) →
      (sisMeasure (bernoulliProductDist 1) Λ).real
        {p | 0 < infectedCount (sisProcess Q Λ 0 p)} = 1 := by
    intro Q Λ hQ hΛ hbdd
    rw [sisMeasure_real_infectedCount_pos_eq hQ hΛ hbdd
      (isInitialDist_bernoulliProductDist (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) le_rfl]
    simp only [hbern, ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
    rw [Fintype.sum_eq_single x₁ (fun x hx ↦ by
      by_cases h1 : x = zeroState
      · simp [h1]
      · simp [h1, hx.symm])]
    simp [hx₁_ne]
  have hp₁ := hprob_one hQ₁ hΛ₁ hbdd₁
  have hp₂ := hprob_one hQ₂ hΛ₂ hbdd₂
  have hp₃ := hprob_one hQ₃ hΛ₃ hbdd₃
  have h2e1 : (2 : ℝ) * Real.exp (-1 : ℝ) < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg]
    have := mul_lt_mul_of_pos_right h1 (inv_pos.mpr (Real.exp_pos 1))
    rwa [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at this
  have h2e32 : (2 : ℝ) * Real.exp (-(3 / 2 : ℝ)) < 1 := by
    have hlt : Real.exp (-(3 / 2 : ℝ)) < Real.exp (-1 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  refine ⟨H, Λ₁, Λ₂, Λ₃, by rw [hemax], hΛ₁, hbdd₁, hΛ₂, hbdd₂, hΛ₃, hbdd₃, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heigWk]; norm_num
  · rw [hp₁, heigWk]
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one]
    convert h2e1 using 2; norm_num
  · rw [heig]; norm_num
  · rw [hp₂, heig]
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one]
    convert h2e1 using 2; norm_num
  · rw [hemax]; norm_num
  · rw [hemax, heig]; norm_num
  · rw [hp₃, hemax, heig]
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one]
    convert h2e32 using 2; norm_num

/-- **Counterexample 3 (Section 8.2, `main.tex:1309-1317,1356`)**: on a disconnected hypergraph on
`Fin 4` with disjoint edges `{0, 1}` and `{2, 3}`, `cheegerConstant H 2 = 0` and
`algebraicConnectivity = 0`, whereas the Laplacian `Δ = D - W` has smallest nonzero eigenvalue
`2 > 0`, violating `2 η(ℋ, ⌊n/2⌋) ≥ λ_nonzero(Δ)`. -/
theorem counterexample_disconnected_smallest_nonzero_laplacian :
    ∃ H : Hypergraph (Fin 4),
      cheegerConstant H (Fintype.card (Fin 4) / 2) = 0 ∧
      algebraicConnectivity (cooccurrenceMatrix_isHermitian H) (by decide) = 0 ∧
      (∀ μ : ℝ, μ ≠ 0 →
        Module.End.HasEigenvalue (Matrix.toLin' (laplacianMatrix (cooccurrenceMatrix H))) μ →
        μ = 2) ∧
      ∃ v : Fin 4 → ℝ, v ≠ 0 ∧
        laplacianMatrix (cooccurrenceMatrix H) *ᵥ v = (2 : ℝ) • v := by
  let e₁ : Set (Fin 4) := {0, 1}
  let e₂ : Set (Fin 4) := {2, 3}
  let H : Hypergraph (Fin 4) :=
    { vertexSet := univ
      edgeSet := {e₁, e₂}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ subset_univ _ }
  have he12 : e₁ ≠ e₂ := fun h ↦ by
    have : (0 : Fin 4) ∈ e₂ := h ▸ (by simp [e₁])
    simp [e₂] at this
  have hW : ∀ i j : Fin 4, cooccurrenceMatrix H i j =
      if (i ∈ e₁ ∧ j ∈ e₁) ∨ (i ∈ e₂ ∧ j ∈ e₂) then 1 else 0 := by
    intro i j
    rw [cooccurrenceMatrix_apply, sum_edgeSet_pair H e₁ e₂
      (fun h ↦ h.2.elim Or.inl (fun h2 ↦ Or.inr (Set.mem_singleton_iff.mp h2)))
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) he12]
    classical
    simp only [incidenceMatrix_apply]
    by_cases hi1 : i ∈ e₁ <;> by_cases hj1 : j ∈ e₁ <;>
      by_cases hi2 : i ∈ e₂ <;> by_cases hj2 : j ∈ e₂ <;>
      simp_all [e₁, e₂]; omega
  let S : Finset (Fin 4) := {0, 1}
  have hcut0 : boundaryInfectionRate H id S = 0 := by
    rw [boundaryInfectionRate_id_eq_cut]
    refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
    have hiS : i = 0 ∨ i = 1 := by simpa [S] using hi
    have hjS : j ≠ 0 ∧ j ≠ 1 := by simpa [S] using hj
    rw [hW i j]; split_ifs with h
    · rcases h with ⟨_, hj1⟩ | ⟨hi2, _⟩
      · simp [e₁, hjS.1, hjS.2] at hj1
      · simp [e₂] at hi2; omega
    · rfl
  have hcheeger_le : cheegerConstant H (Fintype.card (Fin 4) / 2) ≤ 0 := by
    rw [cheegerConstant_def, cheegerFunctional_def]
    exact csInf_le (cheegerFunctional_bddBelow H 2 fun _ hx ↦ hx)
      ⟨S, by decide, by decide, by rw [hcut0, zero_div]⟩
  have hcheeger_ge : 0 ≤ cheegerConstant H (Fintype.card (Fin 4) / 2) := by
    rw [cheegerConstant_def, cheegerFunctional_def]
    refine le_csInf ⟨0, S, by decide, by decide, by rw [hcut0, zero_div]⟩ ?_
    rintro r ⟨T, -, -, rfl⟩
    exact div_nonneg (boundaryInfectionRate_nonneg H (fun _ hx ↦ hx) T) (Nat.cast_nonneg _)
  have hcheeger0 : cheegerConstant H (Fintype.card (Fin 4) / 2) = 0 :=
    le_antisymm hcheeger_le hcheeger_ge
  have halg_le : algebraicConnectivity (cooccurrenceMatrix_isHermitian H) (by decide) ≤ 0 := by
    have hch := cheeger_inequality H (by decide)
    linarith
  have halg_ge : 0 ≤ algebraicConnectivity (cooccurrenceMatrix_isHermitian H) (by decide) := by
    let L := laplacianMatrix (cooccurrenceMatrix H)
    have hL := laplacianMatrix_isHermitian (cooccurrenceMatrix_isHermitian H)
    rw [algebraicConnectivity_def, hL.eigenvaluesInc_eq_minMaxFunctional ⟨1, by simp⟩,
      Matrix.minMaxFunctional_def]
    have hne : {r : ℝ | ∃ F : Submodule ℝ (Fin 4 → ℝ),
        Module.finrank ℝ F = (⟨1, by simp⟩ : Fin (Fintype.card (Fin 4))).1 + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient L) F = r}.Nonempty := by
      let v₁ : Fin 4 → ℝ := ![1, 0, 0, 0]
      let v₂ : Fin 4 → ℝ := ![0, 1, 0, 0]
      have hlin : LinearIndependent ℝ ![v₁, v₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 : g 0 = 0 := by simpa [v₁, v₂] using congrFun hg 0
        have h1 : g 1 = 0 := by simpa [v₁, v₂] using congrFun hg 1
        intro i; fin_cases i <;> assumption
      let F := Submodule.span ℝ (Set.range ![v₁, v₂])
      refine ⟨Matrix.subspaceSupNonZero (Matrix.rayleighQuotient L) F, F, ?_, rfl⟩
      rw [finrank_span_eq_card hlin]; simp
    refine le_csInf hne ?_
    rintro r ⟨F, hF_dim, rfl⟩
    have hF_ne : F ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank ℝ F = 0 := by rw [hbot, finrank_bot]
      omega
    obtain ⟨u, huF, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF_ne
    have hq : 0 ≤ Matrix.rayleighQuotient L u := by
      rw [Matrix.rayleighQuotient_def]
      exact div_nonneg (laplacianMatrix_quadForm_nonneg (cooccurrenceMatrix_isHermitian H)
        (cooccurrenceMatrix_nonneg H) u) (sum_nonneg fun i _ ↦ mul_self_nonneg (u i))
    rw [Matrix.subspaceSupNonZero_def]
    exact hq.trans (le_csSup (hL.bddAbove_rayleighQuotient F) ⟨u, huF, hu0, rfl⟩)
  have h01 : #{x : Fin 4 | x = 0 ∨ x = 1} = 2 := by decide
  have h23 : #{x : Fin 4 | x = 2 ∨ x = 3} = 2 := by decide
  refine ⟨H, hcheeger0, le_antisymm halg_le halg_ge, fun μ hμ0 hμ ↦ ?_, ![1, -1, 0, 0], ?_, ?_⟩
  · obtain ⟨w, hw_eig, hw_ne⟩ := hμ.exists_hasEigenvector
    have hw : laplacianMatrix (cooccurrenceMatrix H) *ᵥ w = μ • w := by
      simpa [Module.End.mem_eigenspace_iff] using hw_eig
    have h0 := congrFun hw 0
    simp only [laplacianMatrix_def, degreeMatrix_def, Matrix.mulVec, dotProduct, hW, e₁, e₂,
      Fin.sum_univ_four, Matrix.sub_apply, Matrix.diagonal_apply, Pi.smul_apply,
      smul_eq_mul] at h0
    have h1 := congrFun hw 1
    simp only [laplacianMatrix_def, degreeMatrix_def, Matrix.mulVec, dotProduct, hW, e₁, e₂,
      Fin.sum_univ_four, Matrix.sub_apply, Matrix.diagonal_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    have h2 := congrFun hw 2
    simp only [laplacianMatrix_def, degreeMatrix_def, Matrix.mulVec, dotProduct, hW, e₁, e₂,
      Fin.sum_univ_four, Matrix.sub_apply, Matrix.diagonal_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    have h3 := congrFun hw 3
    simp only [laplacianMatrix_def, degreeMatrix_def, Matrix.mulVec, dotProduct, hW, e₁, e₂,
      Fin.sum_univ_four, Matrix.sub_apply, Matrix.diagonal_apply, Pi.smul_apply,
      smul_eq_mul] at h3
    norm_num at h0 h1 h2 h3
    by_contra hμ2
    have hm0 : μ * (w 0 + w 1) = 0 := by linarith
    have hm2 : μ * (w 2 + w 3) = 0 := by linarith
    have hw01 : w 0 + w 1 = 0 := (mul_eq_zero.mp hm0).resolve_left hμ0
    have hw23 : w 2 + w 3 = 0 := (mul_eq_zero.mp hm2).resolve_left hμ0
    have hz0 : (2 - μ) * w 0 = 0 := by linarith
    have hz1 : (2 - μ) * w 1 = 0 := by linarith
    have hz2 : (2 - μ) * w 2 = 0 := by linarith
    have hz3 : (2 - μ) * w 3 = 0 := by linarith
    have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ2)
    have hw0 : w 0 = 0 := (mul_eq_zero.mp hz0).resolve_left h2μ
    have hw1 : w 1 = 0 := (mul_eq_zero.mp hz1).resolve_left h2μ
    have hw2 : w 2 = 0 := (mul_eq_zero.mp hz2).resolve_left h2μ
    have hw3 : w 3 = 0 := (mul_eq_zero.mp hz3).resolve_left h2μ
    exact hw_ne (funext fun i ↦ by fin_cases i <;> assumption)
  · intro h; simpa using congrFun h 0
  · ext i; fin_cases i
    · simp [laplacianMatrix_def, degreeMatrix_def, Matrix.mulVec, dotProduct, hW, e₁, e₂,
        Fin.sum_univ_four, h01]
    · simp [laplacianMatrix_def, degreeMatrix_def, Matrix.mulVec, dotProduct, hW, e₁, e₂,
        Fin.sum_univ_four, h01]; norm_num
    · simp [laplacianMatrix_def, degreeMatrix_def, Matrix.mulVec, dotProduct, hW, e₁, e₂,
        Fin.sum_univ_four, h23]
    · simp [laplacianMatrix_def, degreeMatrix_def, Matrix.mulVec, dotProduct, hW, e₁, e₂,
        Fin.sum_univ_four, h23]

/-- **Counterexample 4 (Theorem 8.5, `main.tex:1346-1354`)**:
With `β = 200`, `δ = 100`, `f = id`, `H` on `Fin 2` with edge `{0, 1}` (`λ_2(Δ) = 2 > 1 =
2 * (e_max - 1) / f(e_max - 1) * (δ / β)` and `r = 1/2`):
(a) Starting at `zeroState` (`i₀ = 0`) makes `ℙ(τ > 1/2) = 0 < (1 - r) / e`;
(b) Omitting `δ` from the denominator of `⌊r^{-(m-1)}⌋ / (2mδ)` gives `T = 1/2`, and even from
a non-zero initial state `x₀ = ![true, false]`, `ℙ(τ > 1/2) ≤ exp(-50/3) < (1 - r) / e`. -/
theorem counterexample_theorem_8_5_omitted_delta_and_x0 :
    ∃ (H : Hypergraph (Fin 2)) (Λ : ℝ),
      0 < Λ ∧ (∀ x, Matrix.departureRate (sisGenerator H 200 100 id) x ≤ Λ) ∧
      (let m := Fintype.card (Fin 2) / 2
       let M := (maxEdgeSize H : ℝ) - 1
       let r := (M * 100) / (id M * 200 * cheegerConstant H m)
       let x₀ : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
       let ν₀ : (Fin 2 → Bool) → ℝ := fun y ↦ if y = x₀ then 1 else 0
       (2 * (M / id M)) * (100 / 200 : ℝ) <
         algebraicConnectivity (cooccurrenceMatrix_isHermitian H) (by decide) ∧
       r = 1 / 2 ∧
       (sisMeasure (fun y : Fin 2 → Bool ↦ if y = zeroState then 1 else 0) Λ).real
         {p | ENNReal.ofReal (1 / 2 : ℝ) <
           extinctionTime (sisGenerator H 200 100 id) Λ p} = 0 ∧
       (sisMeasure ν₀ Λ).real
         {p | ENNReal.ofReal ((Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) / (2 * (m : ℝ))) <
           extinctionTime (sisGenerator H 200 100 id) Λ p} < (1 - r) / Real.exp 1) := by
  let H := pairHypergraph
  have hI : ∀ i : Fin 2, ∀ h : H.edgeSet, incidenceMatrix H i h = 1 := pairHypergraph_incidence_one
  have hW : ∀ i j : Fin 2, cooccurrenceMatrix H i j = 1 := pairHypergraph_cooccurrence_one
  have hemax : maxEdgeSize H = 2 := pairHypergraph_maxEdgeSize
  have hcheeger : cheegerConstant H (Fintype.card (Fin 2) / 2) = 1 := by
    rw [cheegerConstant_def, cheegerFunctional_def]
    have hm : Fintype.card (Fin 2) / 2 = 1 := by decide
    rw [hm]
    have hset : {r : ℝ | ∃ S : Finset (Fin 2), 1 ≤ S.card ∧ S.card ≤ 1 ∧
        r = boundaryInfectionRate H id S / (S.card : ℝ)} = {1} := by
      ext r; simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, hS1, hS1', rfl⟩
        have hScard : S.card = 1 := by omega
        obtain ⟨i, rfl⟩ := card_eq_one.mp hScard
        rw [boundaryInfectionRate_id_eq_cut]
        have hc : ({i} : Finset (Fin 2))ᶜ = {1 - i} := by
          ext j; fin_cases i <;> fin_cases j <;> simp
        simp [hc, hW]
      · rintro rfl
        refine ⟨{0}, by decide, by decide, ?_⟩
        rw [boundaryInfectionRate_id_eq_cut]
        have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by ext j; fin_cases j <;> simp
        simp [hc, hW]
    rw [hset, csInf_singleton]
  have halg_ge :
      (2 : ℝ) ≤ algebraicConnectivity (cooccurrenceMatrix_isHermitian H) (by decide) := by
    refine algebraicConnectivity_ge_of_sum_zero (by decide)
      (cooccurrenceMatrix_isHermitian H) fun u husum ↦ ?_
    ext i
    simp only [laplacianMatrix_def, degreeMatrix_def, hW, sum_const, card_fin, nsmul_eq_mul,
      mul_one, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul]
    have h1 : ∑ x : Fin 2, ((if i = x then ((2 : ℕ) : ℝ) else 0) - 1) * u x =
        2 * u i - ∑ x : Fin 2, u x := by
      simp [sub_mul, sum_sub_distrib, ite_mul, Finset.sum_ite_eq, Finset.mem_univ]
    rw [h1, husum, sub_zero, mul_comm]
  let Q := sisGenerator H 200 100 id
  obtain ⟨Λ₂, hΛ₂, hbdd₂⟩ := exists_uniformizationRate Q
  have hQ₂ : Q.IsMarkovGenerator :=
    isMarkovGenerator_sisGenerator H (by norm_num) (by norm_num) fun _ hx ↦ hx
  have hzero₂ : ∀ y, Q zeroState y = 0 := fun y ↦ by
    dsimp only [Q]; rw [sisGenerator_def]
    exact sisGeneratorOfRates_zero_row 100 (infectionRate_zeroState H 200 rfl) y
  have hν_zero : IsInitialDist (fun y : Fin 2 → Bool ↦ if y = zeroState then 1 else 0) :=
    (isInitialDist_def _).mpr ⟨fun y ↦ by split_ifs <;> norm_num, by simp⟩
  have h0_prob : (sisMeasure (fun y : Fin 2 → Bool ↦ if y = zeroState then 1 else 0) Λ₂).real
      {p | ENNReal.ofReal (1 / 2 : ℝ) < extinctionTime Q Λ₂ p} = 0 := by
    rw [sisMeasure_real_nonExtinction_eq hQ₂ hΛ₂ hbdd₂ hν_zero hzero₂ (by norm_num),
      sisMeasure_real_infectedCount_pos_eq hQ₂ hΛ₂ hbdd₂ hν_zero (by norm_num)]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine sum_eq_zero fun y _ ↦ ?_
    split_ifs with hy
    · have heq0 : ∀ y' ≠ zeroState, NormedSpace.exp ((1 / 2 : ℝ) • Q) zeroState y' = 0 := by
        intro y' hy'
        have hd : ∀ s : ℝ, HasDerivAt
            (fun u ↦ NormedSpace.exp (u • Q) zeroState y') 0 s := fun s ↦ by
          have h := Matrix.hasDerivAt_exp_smul_const_apply Q s zeroState y'
          rw [Matrix.exp_smul_mul_self, Matrix.mul_apply] at h
          simpa [hzero₂] using h
        rw [is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
          (fun s ↦ (hd s).deriv) (1 / 2) 0, zero_smul, NormedSpace.exp_zero, Matrix.one_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hy'.symm]
      exact heq0 y hy
    · rfl
  let x₀ : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  let ν₀ : (Fin 2 → Bool) → ℝ := fun y ↦ if y = x₀ then 1 else 0
  have hν₀ : IsInitialDist ν₀ := (isInitialDist_def ν₀).mpr
    ⟨fun y ↦ by dsimp only [ν₀]; split_ifs <;> norm_num, by simp [ν₀]⟩
  have hspec_lt : (2 * (((maxEdgeSize H : ℝ) - 1) / id ((maxEdgeSize H : ℝ) - 1))) *
      (100 / 200 : ℝ) < algebraicConnectivity (cooccurrenceMatrix_isHermitian H) (by decide) := by
    rw [hemax]; norm_num; linarith
  have hr_eq : ((maxEdgeSize H : ℝ) - 1) * 100 /
      (id ((maxEdgeSize H : ℝ) - 1) * 200 * cheegerConstant H (Fintype.card (Fin 2) / 2)) =
      1 / 2 := by
    rw [hemax, hcheeger]; norm_num
  let w : (Fin 2 → Bool) → ℝ := fun y ↦
    if infectedCount y = 0 then 0 else if infectedCount y = 1 then 1 else 4 / 3
  have hw_ge : ∀ y : Fin 2 → Bool, (if y ≠ zeroState then (1 : ℝ) else 0) ≤ w y := fun y ↦ by
    dsimp only [w]
    by_cases hy : y = zeroState
    · subst hy
      have h0 : infectedCount (zeroState : Fin 2 → Bool) = 0 := by
        simp [infectedCount_def, zeroState_apply]
      simp [h0]
    · have hpos : 0 < infectedCount y := (infectedCount_pos_iff_ne_zeroState y).mpr hy
      simp only [ne_eq, hy, not_false_eq_true, ↓reduceIte]
      split_ifs with hc0 hc1
      · omega
      · exact le_rfl
      · norm_num
  have hQw : ∀ y : Fin 2 → Bool, (Q *ᵥ w) y ≤ -(100 / 3 : ℝ) * w y := by
    intro y
    dsimp only [Q]
    rw [sisGenerator_def, sisGeneratorOfRates_mulVec]
    have hinf (z : Fin 2 → Bool) (i : Fin 2) :
        infectionRate H 200 id z i = 200 * (stateIndicator z 0 + stateIndicator z 1) := by
      rw [infectionRate_apply, sum_edgeSet_singleton H Set.univ
        (fun h ↦ Set.mem_singleton_iff.mp h.2) rfl]
      simp only [hI, one_mul, id_eq, mul_one, Fin.sum_univ_two]
    have hbool : ∀ b : Bool, b = true ∨ b = false := fun b ↦ by cases b <;> simp
    have hy0_cases : y 0 = true ∨ y 0 = false := hbool (y 0)
    have hy1_cases : y 1 = true ∨ y 1 = false := hbool (y 1)
    rcases hy0_cases with h0 | h0 <;> rcases hy1_cases with h1 | h1
    · have hy_eq : y = fun _ ↦ true := funext fun i ↦ by fin_cases i <;> assumption
      subst hy_eq
      simp [Fin.sum_univ_two, w, infectedCount_def, Finset.card_filter, -Finset.sum_boole,
        Function.update]
      norm_num
    · have hy_eq : y = fun i ↦ if i = 0 then true else false :=
        funext fun i ↦ by fin_cases i <;> assumption
      subst hy_eq
      simp [Fin.sum_univ_two, w, infectedCount_def, Finset.card_filter, -Finset.sum_boole,
        hinf, -infectionRate_apply, stateIndicator_apply, Function.update]
      norm_num
    · have hy_eq : y = fun i ↦ if i = 0 then false else true :=
        funext fun i ↦ by fin_cases i <;> assumption
      subst hy_eq
      simp [Fin.sum_univ_two, w, infectedCount_def, Finset.card_filter, -Finset.sum_boole,
        hinf, -infectionRate_apply, stateIndicator_apply, Function.update]
      norm_num
    · have hy_eq : y = zeroState := funext fun i ↦ by
        fin_cases i <;> simp [zeroState_apply, h0, h1]
      subst hy_eq
      simp [Fin.sum_univ_two, w, infectedCount_def, Finset.card_filter, -Finset.sum_boole,
        stateIndicator_apply, zeroState_apply]
  let φ : ℝ → ℝ := fun s ↦ Real.exp ((100 / 3 : ℝ) * s) * (NormedSpace.exp (s • Q) *ᵥ w) x₀
  have hφ_deriv (s : ℝ) : HasDerivAt φ
      (Real.exp ((100 / 3 : ℝ) * s) *
        (NormedSpace.exp (s • Q) *ᵥ (Q *ᵥ w + (100 / 3 : ℝ) • w)) x₀) s := by
    have hvec : HasDerivAt (fun r ↦ (NormedSpace.exp (r • Q) *ᵥ w) x₀)
        ((NormedSpace.exp (s • Q) *ᵥ (Q *ᵥ w)) x₀) s := by
      have hsum : HasDerivAt (fun r ↦ ∑ y, NormedSpace.exp (r • Q) x₀ y * w y)
          (∑ y, (NormedSpace.exp (s • Q) * Q) x₀ y * w y) s :=
        HasDerivAt.fun_sum fun y _ ↦
          (Matrix.hasDerivAt_exp_smul_const_apply Q s x₀ y).mul_const (w y)
      refine hsum.congr_deriv ?_
      simpa [Matrix.mulVec, dotProduct] using
        (congrFun (Matrix.mulVec_mulVec w (NormedSpace.exp (s • Q)) Q) x₀).symm
    have hexp : HasDerivAt (fun r ↦ Real.exp ((100 / 3 : ℝ) * r))
        ((100 / 3 : ℝ) * Real.exp ((100 / 3 : ℝ) * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (100 / 3 : ℝ)).exp
    convert hexp.mul hvec using 1
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hφ_anti : AntitoneOn φ (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hφ_deriv s).deriv]
        simp only [Matrix.mulVec, dotProduct]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sum_nonpos fun y _ ↦
          mul_nonpos_of_nonneg_of_nonpos
            ((Matrix.isStochasticMatrix_exp_smul hQ₂ hs.le).nonneg x₀ y) ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hQw y])
  have hw_x₀ : w x₀ = 1 := by
    simp [w, infectedCount_def, Finset.card_filter, -Finset.sum_boole, x₀, Fin.sum_univ_two]
  have hprob_le : (sisMeasure ν₀ Λ₂).real
      {p | ENNReal.ofReal (1 / 2 : ℝ) < extinctionTime Q Λ₂ p} ≤ Real.exp (-50 / 3) := by
    rw [sisMeasure_real_nonExtinction_eq hQ₂ hΛ₂ hbdd₂ hν₀ hzero₂ (by norm_num),
      sisMeasure_real_infectedCount_pos_eq hQ₂ hΛ₂ hbdd₂ hν₀ (by norm_num)]
    simp only [ν₀, ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_le : ∑ y : Fin 2 → Bool,
        (if y ≠ zeroState then NormedSpace.exp ((1 / 2 : ℝ) • Q) x₀ y else 0) ≤
        (NormedSpace.exp ((1 / 2 : ℝ) • Q) *ᵥ w) x₀ := by
      simp only [Matrix.mulVec, dotProduct]
      refine sum_le_sum fun y _ ↦ ?_
      split_ifs with hy
      · exact le_mul_of_one_le_right
          ((Matrix.isStochasticMatrix_exp_smul hQ₂ (by norm_num)).nonneg x₀ y)
          (by simpa [hy] using hw_ge y)
      · exact mul_nonneg ((Matrix.isStochasticMatrix_exp_smul hQ₂ (by norm_num)).nonneg x₀ y)
          (by have := hw_ge y; split_ifs at this; linarith)
    have hφ_le : φ (1 / 2) ≤ φ 0 := hφ_anti le_rfl (by norm_num) (by norm_num)
    have hφ0 : φ 0 = 1 := by simp [φ, hw_x₀]
    rw [hφ0] at hφ_le
    have hexp_le : (NormedSpace.exp ((1 / 2 : ℝ) • Q) *ᵥ w) x₀ ≤ Real.exp (-50 / 3) := by
      have hmul := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(50 / 3 : ℝ))).le
      have heq1 : Real.exp (-(50 / 3 : ℝ)) * φ (1 / 2) =
          (NormedSpace.exp ((1 / 2 : ℝ) • Q) *ᵥ w) x₀ := by
        dsimp only [φ]
        rw [← mul_assoc, ← Real.exp_add, show -(50 / 3 : ℝ) + 100 / 3 * (1 / 2) = 0 by norm_num,
          Real.exp_zero, one_mul]
      rw [heq1, mul_one] at hmul
      simpa [neg_div] using hmul
    exact hsum_le.trans hexp_le
  have hexp_gap : Real.exp (-50 / 3) < (1 - (1 / 2 : ℝ)) / Real.exp 1 := by
    rw [show (1 - (1 / 2 : ℝ)) / Real.exp 1 = (2 * Real.exp 1)⁻¹ by ring,
      show Real.exp (-50 / 3) = (Real.exp (50 / 3))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
      inv_lt_inv₀ (Real.exp_pos _) (mul_pos two_pos (Real.exp_pos 1))]
    have h2 : (2 : ℝ) < Real.exp (47 / 3) := by
      linarith [Real.add_one_le_exp (47 / 3 : ℝ)]
    have hmul := mul_lt_mul_of_pos_right h2 (Real.exp_pos 1)
    rwa [← Real.exp_add, show (47 / 3 : ℝ) + 1 = 50 / 3 by norm_num] at hmul
  refine ⟨H, Λ₂, hΛ₂, hbdd₂, hspec_lt, hr_eq, h0_prob, ?_⟩
  have hgoal := hprob_le.trans_lt hexp_gap
  have hT : (Nat.floor (((((maxEdgeSize H : ℝ) - 1) * 100 /
      (id ((maxEdgeSize H : ℝ) - 1) * 200 * cheegerConstant H (Fintype.card (Fin 2) / 2))) ^
      (Fintype.card (Fin 2) / 2 - 1))⁻¹) : ℝ) / (2 * ↑(Fintype.card (Fin 2) / 2)) = 1 / 2 := by
    rw [hr_eq]; simp [Fintype.card_fin]
  dsimp only [ν₀, x₀, Q] at hgoal
  rw [hT, hr_eq]
  exact hgoal

/-- **Counterexample 5 (Theorem 9.2, `main.tex:1445-1462`)**: when `c > e_max - 1` (here
`e_max = 2`, `c = 2`, `λ(W) = 2`, `β = 1`, `δ = 1`, `i₀ = 1`, `t = 1`), the negative slope
`(e_max - 1 - c) / (e_max - 1) = -1` produces a displayed upper bound `2 * exp(-3)` that is
strictly smaller than the actual non-extinction probability `ℙ(∑ X_i(1) > 0) ≥ exp(-2)`. -/
theorem counterexample_theorem_9_2_hinge_ge_maxEdgeSize_sub_one :
    ∃ (H : Hypergraph (Fin 2)) (Λ : ℝ),
      0 < Λ ∧
      (∀ x, Matrix.departureRate (sisGenerator H 1 1 (hingeContagion 2)) x ≤ Λ) ∧
      (Fintype.card (Fin 2) : ℝ) * 1 *
        Real.exp ((1 * (((maxEdgeSize H : ℝ) - 1 - 2) / ((maxEdgeSize H : ℝ) - 1)) *
          largestEigenvalue (cooccurrenceMatrix_isHermitian H) - 1) * 1) <
      (sisMeasure (bernoulliProductDist 1) Λ).real
        {p | 0 < infectedCount (sisProcess (sisGenerator H 1 1 (hingeContagion 2)) Λ 1 p)} := by
  let H := pairHypergraph
  have hemax : maxEdgeSize H = 2 := pairHypergraph_maxEdgeSize
  have heig : largestEigenvalue (cooccurrenceMatrix_isHermitian H) = 2 :=
    pairHypergraph_largestEigenvalue
  let Q := sisGenerator H 1 1 (hingeContagion 2)
  obtain ⟨Λ, hΛ, hbdd⟩ := exists_uniformizationRate Q
  have hQ : Q.IsMarkovGenerator :=
    isMarkovGenerator_sisGenerator H zero_le_one zero_le_one fun _ _ ↦ by
      simp [hingeContagion_apply]
  let x₁ : Fin 2 → Bool := fun _ ↦ true
  have hx₁_ne : x₁ ≠ zeroState := fun h ↦ by
    have := congrFun h 0; simp [x₁, zeroState_apply] at this
  have hprob_ge : Real.exp (-2) ≤ (sisMeasure (bernoulliProductDist 1) Λ).real
      {p | 0 < infectedCount (sisProcess Q Λ 1 p)} := by
    rw [sisMeasure_real_infectedCount_pos_eq hQ hΛ hbdd
      (isInitialDist_bernoulliProductDist (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) zero_le_one]
    have hbern : ∀ x₀ : Fin 2 → Bool, bernoulliProductDist 1 x₀ = if x₀ = x₁ then 1 else 0 := by
      intro x₀; split_ifs with h
      · subst h; simp [bernoulliProductDist_apply, x₁]
      · simp only [bernoulliProductDist_apply]
        have hex : ∃ i : Fin 2, x₀ i = false := by
          by_contra hall; push Not at hall
          exact h (funext fun i ↦ Bool.eq_true_of_not_eq_false (hall i))
        obtain ⟨i, hi⟩ := hex
        exact prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp only [hbern, ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsingle := Finset.single_le_sum (f := fun y : Fin 2 → Bool ↦
      if y ≠ zeroState then NormedSpace.exp ((1 : ℝ) • Q) x₁ y else 0)
      (fun y _ ↦ by
        split_ifs
        · exact (Matrix.isStochasticMatrix_exp_smul hQ zero_le_one).nonneg x₁ y
        · exact le_rfl)
      (Finset.mem_univ x₁)
    simp only [ne_eq, hx₁_ne, not_false_eq_true, ↓reduceIte] at hsingle
    have hdiag := Matrix.markovEvolution_diag_ge_exp (Matrix.isLocallyIntegrableGenerator_const hQ)
      (le_rfl : (0 : ℝ) ≤ 0) zero_le_one x₁
    rw [Matrix.markovEvolution_const hQ (le_rfl : (0 : ℝ) ≤ 0) zero_le_one, sub_zero] at hdiag
    have hrow_sum : ∑ j ∈ univ.erase x₁, Q x₁ j = 2 := by
      have hsum0 := (Matrix.isMarkovGenerator_iff.mp hQ).2 x₁
      have hdiag_val : Q x₁ x₁ = -2 := by
        dsimp only [Q]
        rw [sisGenerator_def, sisGeneratorOfRates_apply]
        simp only [↓reduceIte]
        have hsum2 : (∑ i : Fin 2,
            if x₁ i then (1 : ℝ) else infectionRate H 1 (hingeContagion 2) x₁ i) = 2 := by
          rw [Fin.sum_univ_two]; simp [x₁]; norm_num
        rw [hsum2]
      rw [← add_sum_erase _ _ (Finset.mem_univ x₁), hdiag_val] at hsum0
      linarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hrow_sum] at hdiag
    exact hdiag.trans hsingle
  refine ⟨H, Λ, hΛ, hbdd, ?_⟩
  have hexp_gt : 2 * Real.exp (-3 : ℝ) < Real.exp (-2 : ℝ) := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-3 : ℝ))
    rwa [← Real.exp_add, show (1 : ℝ) + -3 = -2 by norm_num] at hmul
  rw [hemax, heig]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  rw [hcard]
  dsimp only [Q] at hprob_ge
  calc (2 : ℝ) * 1 *
        Real.exp ((1 * ((((2 : ℕ) : ℝ) - 1 - 2) / (((2 : ℕ) : ℝ) - 1)) * 2 - 1) * 1)
      = 2 * Real.exp (-3 : ℝ) := by norm_num
    _ < Real.exp (-2 : ℝ) := hexp_gt
    _ ≤ _ := hprob_ge

end SourceCounterexamples

end Papers.arxiv_2103_07319
