module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Camilli, Adriano Festa, "A system of
   of Hamilton-Jacobi equations characterizing geodesic centroidal tessellations",
   arXiv:2106.10663 (v3), https://arxiv.org/abs/2106.10663. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10663.EikonalStability
public import Papers.arxiv_2106_10663.MetricExamples
public import Papers.arxiv_2106_10663.PowerDiagrams
public import Papers.arxiv_2106_10663.ViscosityUniqueness

import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Geodesic Power Diagram HJ Equivalence and Euclidean Realization

Formalization of the $2K$-parameter Hamilton–Jacobi equivalence (`gcpd_hj_equivalence`,
`gcpd_hj_verbatim_shifted_iff`), saddle-point characterizations (`saddle_point_of_gcpd_hj`,
`gcpd_hj_of_saddle_point`, `gcpd_hj_iff_saddle_point`, `gcpd_hj_of_global_saddle_point`,
`euclidean_saddle_point_of_gcpd_hj`), general tie-null geodesic power-diagram optimality
(`optimal_power_diagram_of_partition_cells`, `optimal_power_diagram_of_max_null_ties`,
`capacity_constrained_optimal_power_diagram_of_dual_max`), Euclidean disjoint interiors, null
boundary ties, and capacity-constrained existence for `2 ≤ d`
(`disjoint_interior_euclideanPowerCell`, `euclidean_powerCell_tie_null`,
`exists_euclidean_optimal_power_diagram`), and 1D/2D asymmetric/unshifted/Chebyshev counterexamples
(`geodesicPowerCell_ne_target_of_asymmetric`, `not_disjoint_interior_euclideanPowerCell_dim1`,
`not_exists_euclidean_optimal_power_diagram_dim1`, `gcpd_hj_printed_unshifted_counterexample`,
`not_disjoint_interior_chebyshev_dim2`) from Section 3 of
Camilli–Festa (`arXiv:2106.10663v3`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section MeasureHelpers

private lemma integral_iUnion_fintype {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {R : ι → Set α} {f : α → ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j)) (hmeas : ∀ i : ι, MeasurableSet (R i))
    (hint : IntegrableOn f (⋃ i : ι, R i) μ) :
    ∫ x in (⋃ i : ι, R i), f x ∂μ = ∑ i : ι, ∫ x in R i, f x ∂μ := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), R i) = ⋃ i : ι, R i := by simp
  rw [← huniv, MeasureTheory.integral_biUnion_finset Finset.univ (fun i _ ↦ hmeas i)
    (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hint.mono_set (Set.subset_iUnion R i))]

private lemma setIntegral_eq_of_subset_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hsub : A ⊆ B) (hnull : μ (B \ A) = 0) (f : α → ℝ) :
    ∫ x in B, f x ∂μ = ∫ x in A, f x ∂μ := by
  have hae : A =ᵐ[μ] B := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull)
    change ¬(x ∈ A ↔ x ∈ B) at hx
    by_cases hA : x ∈ A
    · exact False.elim (hx ⟨fun _ ↦ hsub hA, fun _ ↦ hA⟩)
    · by_cases hB' : x ∈ B
      · exact ⟨hB', hA⟩
      · exact False.elim (hx ⟨fun h ↦ False.elim (hA h), fun h ↦ False.elim (hB' h)⟩)
  exact (MeasureTheory.setIntegral_congr_set hae).symm

private lemma isFiniteMeasure_densityMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume) : IsFiniteMeasure (densityMeasure Ω ρ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.setLIntegral_univ]
  exact lt_of_le_of_lt (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (ρ x)) hρ_int.2

private lemma integrableOn_of_continuousOn_isCompact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hΩ : IsCompact Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f Ω) : IntegrableOn f Ω μ := by
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hf
  exact IntegrableOn.of_bound (measure_lt_top μ Ω) (hf.aestronglyMeasurable hΩ.measurableSet) C
    (ae_restrict_of_forall_mem hΩ.measurableSet hC)

private lemma continuous_finset_inf'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      have hcongr :
          (fun x ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
            fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_cons hs (fun i ↦ f i x)
      rw [hcongr]
      exact (hf a (Finset.mem_cons_self a s)).min
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrableOn_finset_inf_dist_sub {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) :
    IntegrableOn
      (fun x ↦
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin K ↦ geodesicDist C (y i) x - w i))
      Ω μ :=
  integrableOn_of_continuousOn_isCompact hΩ_compact
    (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
      (fun i x ↦ geodesicDist C (y i) x - w i) fun i _ ↦
        (lipschitzWith_geodesicDist_right hC (y i)).continuous.sub continuous_const).continuousOn

private lemma setIntegral_geodesicDist_sub_const {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ Ω)
    (z : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    ∫ x in S, (geodesicDist C z x - a) ∂μ = (∫ x in S, geodesicDist C z x ∂μ) - μ.real S * a := by
  have hint_d : IntegrableOn (fun x ↦ geodesicDist C z x) S μ :=
    (integrableOn_of_continuousOn_isCompact hΩ_compact
      (lipschitzWith_geodesicDist_right hC z).continuous.continuousOn).mono_set hS
  rw [integral_sub hint_d (integrableOn_const : IntegrableOn (fun _ ↦ a) S μ),
    MeasureTheory.setIntegral_const, smul_eq_mul]

private lemma setIntegral_geodesicPowerPartition_inf_dist_sub {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) (k : Fin K) :
    ∫ x in geodesicPowerPartition C Ω y w k,
      Finset.univ.inf' Finset.univ_nonempty (fun l : Fin K ↦ geodesicDist C (y l) x - w l) ∂μ =
      ∫ x in geodesicPowerPartition C Ω y w k, (geodesicDist C (y k) x - w k) ∂μ := by
  refine MeasureTheory.setIntegral_congr_fun
    (geodesicPowerPartition_measurableSet hC hΩ_compact.measurableSet y w k) fun x hx ↦ ?_
  have hxk := (mem_geodesicPowerPartition_iff C Ω y w k x).mp hx |>.2
  rw [← hxk]
  exact (ProbabilityTheory.loss_genVoronoiAssign_eq_inf'
    (fun u (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ geodesicDist C p.1 u - p.2)
    (fun j ↦ (y j, w j)) x).symm

private lemma integrableOn_geodesicDist_mono {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} {a b : EuclideanSpace ℝ (Fin d)}
    (ha : IntegrableOn (fun x ↦ geodesicDist C a x) S μ) :
    IntegrableOn (fun x ↦ geodesicDist C b x) S μ := by
  have hbound : Integrable (fun _ ↦ geodesicDist C b a) (μ.restrict S) := integrable_const _
  refine (hbound.add ha).mono'
    (lipschitzWith_geodesicDist_right hC b).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (geodesicDist_nonneg C b x)]
  exact geodesicDist_triangle hC b a x

private lemma setIntegral_neg_add_geodesicDist_le_iff {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (S : Set (EuclideanSpace ℝ (Fin d))) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    ∫ x in S, (-ω + geodesicDist C y₁ x) ∂μ ≤ ∫ x in S, (-ω + geodesicDist C y₂ x) ∂μ ↔
      ∫ x in S, geodesicDist C y₁ x ∂μ ≤ ∫ x in S, geodesicDist C y₂ x ∂μ := by
  have hconst : IntegrableOn (fun _ ↦ -ω) S μ := integrableOn_const
  by_cases h1 : IntegrableOn (fun x ↦ geodesicDist C y₁ x) S μ
  · have h2 : IntegrableOn (fun x ↦ geodesicDist C y₂ x) S μ :=
      integrableOn_geodesicDist_mono hC h1
    rw [integral_add hconst h1, integral_add hconst h2, add_le_add_iff_left]
  · have h2 : ¬ IntegrableOn (fun x ↦ geodesicDist C y₂ x) S μ :=
      fun h ↦ h1 (integrableOn_geodesicDist_mono hC h)
    have h1' : ¬ IntegrableOn (fun x ↦ -ω + geodesicDist C y₁ x) S μ := by
      intro h
      have hsum := (integrableOn_const (C := ω) (s := S) (μ := μ)).add h
      have heq : ((fun _ ↦ ω) + fun x ↦ -ω + geodesicDist C y₁ x) =
          fun x ↦ geodesicDist C y₁ x := by
        ext x; simp
      rw [heq] at hsum
      exact h1 hsum
    have h2' : ¬ IntegrableOn (fun x ↦ -ω + geodesicDist C y₂ x) S μ := by
      intro h
      have hsum := (integrableOn_const (C := ω) (s := S) (μ := μ)).add h
      have heq : ((fun _ ↦ ω) + fun x ↦ -ω + geodesicDist C y₂ x) =
          fun x ↦ geodesicDist C y₂ x := by
        ext x; simp
      rw [heq] at hsum
      exact h2 hsum
    rw [integral_undef h1, integral_undef h2, integral_undef h1', integral_undef h2']

end MeasureHelpers

section PowerDiagramHJ

variable {d K : ℕ}

/-- Forward direction of Section 3 HJ characterization (`\eqref{eq:pw_MFG_CPD}`): a
capacity-constrained geodesic centroidal power diagram `(y, w)` induces a solution
`u_k(x) = -w_k + d_C(y_k, x)` to the $2K$-parameter Hamilton–Jacobi system. -/
theorem gcpd_hj_equivalence_forward
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin K → ℝ) (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ)
    (hcpd : IsGCVTPowerDiagram C Ω ρ y w)
    (hcap : ∀ k : Fin K, (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w k) = c k) :
    IsGCPDHJSolution C Ω ρ c
      (fun k x ↦ -w k + geodesicDist C (y k) x) y w (geodesicPowerCell C Ω y w) := by
  intro k
  refine ⟨isEikonalValueSol_geodesicDist hC (y k) (w k), ?_, hcpd k, hcap k⟩
  ext x
  simp only [mem_geodesicPowerCell_iff, Set.mem_inter_iff,
    ProbabilityTheory.mem_genVoronoiCellSet_iff, ProbabilityTheory.isInGenVoronoiCell_iff, id_eq]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Backward direction of Section 3 HJ characterization (`\eqref{eq:pw_MFG_CPD}`): every solution
`(u, μ, ω, S)` of the $2K$-parameter Hamilton–Jacobi system defines a capacity-constrained geodesic
centroidal power diagram `(μ, ω)` with power cells `V(μ_k, ω_k) = S_k`. -/
theorem gcpd_hj_equivalence_backward
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : Fin K → ℝ} {u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} {ω : Fin K → ℝ}
    {S : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hsol : IsGCPDHJSolution C Ω ρ c u μ ω S) :
    IsGCVTPowerDiagram C Ω ρ μ ω ∧ (∀ k : Fin K, S k = geodesicPowerCell C Ω μ ω k) ∧
      (∀ k : Fin K, (densityMeasure Ω ρ).real (geodesicPowerCell C Ω μ ω k) = c k) := by
  have hcells : ∀ k : Fin K, S k = geodesicPowerCell C Ω μ ω k := fun k ↦ by
    have huk := eikonal_viscosity_unique hC (μ k) (ω k) (hsol k).1
    rw [(hsol k).2.1]
    ext x
    simp only [Set.mem_inter_iff, ProbabilityTheory.mem_genVoronoiCellSet_iff,
      ProbabilityTheory.isInGenVoronoiCell_iff, id_eq, mem_geodesicPowerCell_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    rw [huk, eikonal_viscosity_unique hC (μ j) (ω j) (hsol j).1]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨fun k ↦ hcells k ▸ (hsol k).2.2.1, hcells, fun k ↦ hcells k ▸ (hsol k).2.2.2⟩

/-- Complete equivalence between capacity-constrained geodesic centroidal power diagrams and
solutions of the $2K$-parameter Hamilton–Jacobi system `\eqref{eq:pw_MFG_CPD}` (Section 3). -/
theorem gcpd_hj_equivalence
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin K → ℝ) (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) :
    (IsGCVTPowerDiagram C Ω ρ y w ∧
        ∀ k : Fin K, (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w k) = c k) ↔
      IsGCPDHJSolution C Ω ρ c
        (fun k x ↦ -w k + geodesicDist C (y k) x) y w (geodesicPowerCell C Ω y w) :=
  ⟨fun ⟨h1, h2⟩ ↦ gcpd_hj_equivalence_forward hC Ω ρ c y w h1 h2,
    fun hsol ↦ ⟨(gcpd_hj_equivalence_backward hC hsol).1,
      (gcpd_hj_equivalence_backward hC hsol).2.2⟩⟩

/-- Shifted-boundary verbatim Hamilton–Jacobi characterization of `\eqref{eq:pw_MFG_CPD}`
(Section 3): under `(L, δ)`-admissibility of `C` and integrability of `ρ` on `Ω`,
`IsGCPDHJSolution C Ω ρ c u μ ω S` holds if and only if each `u_k` solves the shifted eikonal
problem `H(x, Du_k) = 1`, `u_k(μ_k) = -ω_k`, `S_k = {x ∈ Ω : u_k(x) = min_j u_j(x)}`, `μ_k ∈ S_k`
minimizes `y ↦ ∫_{S_k} u_y(x) dπ(x)` over all `y ∈ S_k` and viscosity solutions `u_y` of
`H(x, Du) = 1`, `u(y) = -ω_k`, and `π(S_k) = c_k`. -/
theorem gcpd_hj_verbatim_shifted_iff
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (c : Fin K → ℝ) (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (ω : Fin K → ℝ)
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    IsGCPDHJSolution C Ω ρ c u μ ω S ↔
      ∀ k : Fin K,
        IsEikonalValueSol C (μ k) (ω k) (u k) ∧
        S k = Ω ∩ ProbabilityTheory.genVoronoiCellSet (fun x j ↦ u j x) id k ∧
        μ k ∈ S k ∧
        (∀ y ∈ S k, ∀ uy : EuclideanSpace ℝ (Fin d) → ℝ,
          IsEikonalValueSol C y (ω k) uy →
            ∫ x in S k, u k x ∂(densityMeasure Ω ρ) ≤
              ∫ x in S k, uy x ∂(densityMeasure Ω ρ)) ∧
        (densityMeasure Ω ρ).real (S k) = c k := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  rw [isGCPDHJSolution_iff]
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨huk, hSk, ⟨hμS, hcent⟩, hcap⟩
    refine ⟨huk, hSk, hμS, fun y hy uy huy ↦ ?_, hcap⟩
    rw [eikonal_viscosity_unique hC (μ k) (ω k) huk,
      eikonal_viscosity_unique hC y (ω k) huy]
    exact (setIntegral_neg_add_geodesicDist_le_iff hC (S k) (μ k) y (ω k)).mpr (hcent y hy)
  · rintro ⟨huk, hSk, hμS, hmin, hcap⟩
    refine ⟨huk, hSk, ⟨hμS, fun z hz ↦ ?_⟩, hcap⟩
    have hle := hmin z hz (fun x ↦ -ω k + geodesicDist C z x)
      (isEikonalValueSol_geodesicDist hC z (ω k))
    rw [eikonal_viscosity_unique hC (μ k) (ω k) huk] at hle
    exact (setIntegral_neg_add_geodesicDist_le_iff hC (S k) (μ k) z (ω k)).mp hle

/-- Saddle-point property of `\mathcal{G}(y, w)` (`powerSaddleLagrangian`, Section 3): for a
solution `(u, μ, ω, S)` of `\eqref{eq:pw_MFG_CPD}` whose equilibrium power cells `V(μ_i, ω_i)`
have `π`-null boundary ties, `ω` maximizes `\mathcal{G}(μ, ·)` over `ℝ^K`, and at `w = ω`,
`\mathcal{G}(·, ω)` equals the $L^1$ geodesic clustering cost so each `μ_k` is a geodesic centroid
of `S_k`. -/
theorem saddle_point_of_gcpd_hj [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    {c : Fin K → ℝ} {u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} {ω : Fin K → ℝ}
    {S : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hsol : IsGCPDHJSolution C Ω ρ c u μ ω S)
    (hnull_ω : ∀ i : Fin K,
      (densityMeasure Ω ρ) (geodesicPowerCell C Ω μ ω i \ geodesicPowerPartition C Ω μ ω i) = 0) :
    (∀ w' : Fin K → ℝ,
        powerSaddleLagrangian C Ω ρ c w' μ ≤ powerSaddleLagrangian C Ω ρ c ω μ) ∧
      (∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)), z ∈ S k →
        ∫ x in S k, geodesicDist C (μ k) x ∂(densityMeasure Ω ρ) ≤
          ∫ x in S k, geodesicDist C z x ∂(densityMeasure Ω ρ)) := by
  obtain ⟨hcpd, hcells, hcap⟩ := gcpd_hj_equivalence_backward hC hsol
  refine ⟨fun w' ↦ ?_, fun k z hz ↦ ?_⟩
  · rw [powerSaddleLagrangian_def, powerSaddleLagrangian_def]
    have hsg := powerDualFunctional_supergradient hC hΩ_compact hρ_int μ c ω w' hnull_ω
    simp only [hcap, sub_self, zero_mul, Finset.sum_const_zero] at hsg; linarith
  · rw [hcells k] at hz ⊢; exact (hcpd k).2 z hz

/-- Converse of `saddle_point_of_gcpd_hj` (Section 3): if `(μ, ω)` has `π`-null boundary ties,
`ω` maximizes `\mathcal{G}(μ, ·)` on `ℝ^K`, and each `μ_k ∈ V(μ_k, ω_k)` minimizes
`z ↦ ∫_{V(μ_k, ω_k)} d_C(z, x) dπ(x)` on `V(μ_k, ω_k)`, then
`(u_k, μ_k, ω_k, V(μ_k, ω_k))` with `u_k(x) = -ω_k + d_C(μ_k, x)` solves `\eqref{eq:pw_MFG_CPD}`. -/
theorem gcpd_hj_of_saddle_point [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    {c : Fin K → ℝ} {μ : Fin K → EuclideanSpace ℝ (Fin d)} {ω : Fin K → ℝ}
    (hnull_ω : ∀ i : Fin K,
      (densityMeasure Ω ρ) (geodesicPowerCell C Ω μ ω i \ geodesicPowerPartition C Ω μ ω i) = 0)
    (hmax_ω : ∀ w' : Fin K → ℝ,
      powerSaddleLagrangian C Ω ρ c w' μ ≤ powerSaddleLagrangian C Ω ρ c ω μ)
    (hcent : ∀ k : Fin K,
      μ k ∈ geodesicPowerCell C Ω μ ω k ∧
        ∀ z ∈ geodesicPowerCell C Ω μ ω k,
          ∫ x in geodesicPowerCell C Ω μ ω k, geodesicDist C (μ k) x ∂(densityMeasure Ω ρ) ≤
            ∫ x in geodesicPowerCell C Ω μ ω k, geodesicDist C z x ∂(densityMeasure Ω ρ)) :
    IsGCPDHJSolution C Ω ρ c
      (fun k x ↦ -ω k + geodesicDist C (μ k) x) μ ω (geodesicPowerCell C Ω μ ω) :=
  gcpd_hj_equivalence_forward hC Ω ρ c μ ω hcent
    (capacity_constraint_of_powerDualFunctional_max hC hΩ_compact hρ_int μ c ω hmax_ω hnull_ω)

/-- Bidirectional saddle-point characterization of `\eqref{eq:pw_MFG_CPD}` (Section 3): under
`π`-null boundary ties at `(μ, ω)`, `u_k(x) = -ω_k + d_C(μ_k, x)` solves `\eqref{eq:pw_MFG_CPD}`
if and only if `ω` maximizes `\mathcal{G}(μ, ·)` on `ℝ^K` and `(μ, ω)` is a geodesic centroidal
power diagram. -/
theorem gcpd_hj_iff_saddle_point [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (c : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (ω : Fin K → ℝ)
    (hnull_ω : ∀ i : Fin K,
      (densityMeasure Ω ρ) (geodesicPowerCell C Ω μ ω i \ geodesicPowerPartition C Ω μ ω i) = 0) :
    IsGCPDHJSolution C Ω ρ c
        (fun k x ↦ -ω k + geodesicDist C (μ k) x) μ ω (geodesicPowerCell C Ω μ ω) ↔
      (∀ w' : Fin K → ℝ,
          powerSaddleLagrangian C Ω ρ c w' μ ≤ powerSaddleLagrangian C Ω ρ c ω μ) ∧
        (∀ k : Fin K,
          μ k ∈ geodesicPowerCell C Ω μ ω k ∧
            ∀ z ∈ geodesicPowerCell C Ω μ ω k,
              ∫ x in geodesicPowerCell C Ω μ ω k, geodesicDist C (μ k) x ∂(densityMeasure Ω ρ) ≤
                ∫ x in geodesicPowerCell C Ω μ ω k, geodesicDist C z x ∂(densityMeasure Ω ρ)) :=
  ⟨fun hsol ↦ ⟨(saddle_point_of_gcpd_hj hC hΩ_compact hρ_int hsol hnull_ω).1,
      (gcpd_hj_equivalence_backward hC hsol).1⟩,
    fun ⟨hmax_ω, hcent⟩ ↦ gcpd_hj_of_saddle_point hC hΩ_compact hρ_int hnull_ω hmax_ω hcent⟩

/-- Global saddle-point characterization (Section 3, `\eqref{eq:pw_MFG_CPD}`): if `(μ, ω)` is a
global saddle point of `\mathcal{G}(y, w)` with `μ_k ∈ Ω`, `c_k > 0`, and `π`-null power
boundary ties at `(μ, ω)`, then `(u_k, μ_k, ω_k, V(μ_k, ω_k))` with
`u_k(x) = -ω_k + d_C(μ_k, x)` solves `\eqref{eq:pw_MFG_CPD}`. -/
theorem gcpd_hj_of_global_saddle_point [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    {c : Fin K → ℝ} (hc_pos : ∀ k : Fin K, 0 < c k)
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} (hμΩ : ∀ k : Fin K, μ k ∈ Ω)
    {ω : Fin K → ℝ}
    (hnull_ω : ∀ i : Fin K,
      (densityMeasure Ω ρ) (geodesicPowerCell C Ω μ ω i \ geodesicPowerPartition C Ω μ ω i) = 0)
    (hmax_ω : ∀ w' : Fin K → ℝ,
      powerSaddleLagrangian C Ω ρ c w' μ ≤ powerSaddleLagrangian C Ω ρ c ω μ)
    (hmin_μ : ∀ y' : Fin K → EuclideanSpace ℝ (Fin d), (∀ k : Fin K, y' k ∈ Ω) →
      powerSaddleLagrangian C Ω ρ c ω μ ≤ powerSaddleLagrangian C Ω ρ c ω y') :
    IsGCPDHJSolution C Ω ρ c
      (fun k x ↦ -ω k + geodesicDist C (μ k) x) μ ω (geodesicPowerCell C Ω μ ω) := by
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let π := densityMeasure Ω ρ
  have hcap := capacity_constraint_of_powerDualFunctional_max hC hΩ_compact hρ_int μ c ω
    hmax_ω hnull_ω
  refine gcpd_hj_of_saddle_point hC hΩ_compact hρ_int hnull_ω hmax_ω fun k ↦ ?_
  have hcell_ne : (geodesicPowerCell C Ω μ ω k).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : π.real (geodesicPowerCell C Ω μ ω k) = 0 := by simp [hemp]
    linarith [hcap k, hc_pos k]
  refine ⟨mem_geodesicPowerCell_self_of_nonempty hC (hμΩ k) hcell_ne, fun z hz ↦ ?_⟩
  let y' : Fin K → EuclideanSpace ℝ (Fin d) := Function.update μ k z
  have hy'Ω : ∀ j : Fin K, y' j ∈ Ω := fun j ↦ by
    by_cases hjk : j = k <;> simp [y', hjk, hz.1, hμΩ]
  have hsaddle := hmin_μ y' hy'Ω
  rw [powerSaddleLagrangian_def, powerSaddleLagrangian_def,
    powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int μ c ω,
    powerDualFunctional_eq_inf_integral hC hΩ_compact hρ_int y' c ω] at hsaddle
  have hint_le_Ω :
      (∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ geodesicDist C (μ j) x - ω j) ∂π) ≤
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin K ↦ geodesicDist C (y' j) x - ω j) ∂π := by linarith
  have hpart_disj := geodesicPowerPartition_pairwiseDisjoint C Ω μ ω
  have hpart_meas := geodesicPowerPartition_measurableSet hC hΩ_compact.measurableSet μ ω
  have hpart_union := geodesicPowerPartition_iUnion C Ω μ ω
  have hint_part : ∀ v : Fin K → EuclideanSpace ℝ (Fin d),
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty
        (fun l : Fin K ↦ geodesicDist C (v l) x - ω l) ∂π =
      ∑ j : Fin K, ∫ x in geodesicPowerPartition C Ω μ ω j,
        Finset.univ.inf' Finset.univ_nonempty
          (fun l : Fin K ↦ geodesicDist C (v l) x - ω l) ∂π := fun v ↦ by
    conv_lhs => rw [← hpart_union]
    exact integral_iUnion_fintype hpart_disj hpart_meas
      (by rw [hpart_union]; exact integrableOn_finset_inf_dist_sub (μ := π) hC hΩ_compact v ω)
  rw [hint_part μ, hint_part y'] at hint_le_Ω
  have h_rhs_cell : ∀ j : Fin K,
      ∫ x in geodesicPowerPartition C Ω μ ω j, Finset.univ.inf' Finset.univ_nonempty
        (fun l : Fin K ↦ geodesicDist C (y' l) x - ω l) ∂π ≤
      ∫ x in geodesicPowerPartition C Ω μ ω j, (geodesicDist C (y' j) x - ω j) ∂π := fun j ↦
    let hsub_j := (geodesicPowerPartition_subset_cell C Ω μ ω j).trans Set.inter_subset_left
    setIntegral_mono_on ((integrableOn_finset_inf_dist_sub hC hΩ_compact y' ω).mono_set hsub_j)
      ((integrableOn_of_continuousOn_isCompact hΩ_compact
        ((lipschitzWith_geodesicDist_right hC (y' j)).continuous.sub
          continuous_const).continuousOn).mono_set hsub_j)
      (hpart_meas j)
      fun x _ ↦ Finset.inf'_le (fun l : Fin K ↦ geodesicDist C (y' l) x - ω l) (Finset.mem_univ j)
  simp_rw [setIntegral_geodesicPowerPartition_inf_dist_sub hC hΩ_compact μ ω] at hint_le_Ω
  have hsum_le :
      ∑ j : Fin K, ∫ x in geodesicPowerPartition C Ω μ ω j, (geodesicDist C (μ j) x - ω j) ∂π ≤
      ∑ j : Fin K, ∫ x in geodesicPowerPartition C Ω μ ω j, (geodesicDist C (y' j) x - ω j) ∂π :=
    hint_le_Ω.trans (Finset.sum_le_sum fun j _ ↦ h_rhs_cell j)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum_le
  have herase_eq :
      ∑ j ∈ Finset.univ.erase k,
        ∫ x in geodesicPowerPartition C Ω μ ω j, (geodesicDist C (μ j) x - ω j) ∂π =
      ∑ j ∈ Finset.univ.erase k,
        ∫ x in geodesicPowerPartition C Ω μ ω j, (geodesicDist C (y' j) x - ω j) ∂π :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [y', Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hy'k : y' k = z := by simp [y']
  rw [hy'k, herase_eq] at hsum_le
  have hpart_sub_le :
      ∫ x in geodesicPowerPartition C Ω μ ω k, (geodesicDist C (μ k) x - ω k) ∂π ≤
      ∫ x in geodesicPowerPartition C Ω μ ω k, (geodesicDist C z x - ω k) ∂π :=
    le_of_add_le_add_right hsum_le
  have hsub_k : geodesicPowerPartition C Ω μ ω k ⊆ Ω :=
    (geodesicPowerPartition_subset_cell C Ω μ ω k).trans Set.inter_subset_left
  rw [setIntegral_geodesicDist_sub_const hC hΩ_compact hsub_k (μ k) (ω k),
    setIntegral_geodesicDist_sub_const hC hΩ_compact hsub_k z (ω k)] at hpart_sub_le
  have hpart_le :
      ∫ x in geodesicPowerPartition C Ω μ ω k, geodesicDist C (μ k) x ∂π ≤
      ∫ x in geodesicPowerPartition C Ω μ ω k, geodesicDist C z x ∂π := by linarith
  rw [setIntegral_eq_of_subset_ae_eq (geodesicPowerPartition_subset_cell C Ω μ ω k)
      (hnull_ω k) (fun x ↦ geodesicDist C (μ k) x),
    setIntegral_eq_of_subset_ae_eq (geodesicPowerPartition_subset_cell C Ω μ ω k)
      (hnull_ω k) (fun x ↦ geodesicDist C z x)]
  exact hpart_le

end PowerDiagramHJ

section EuclideanPowerDiagrams

private lemma orthogonal_ne_zero_of_two_le {d : ℕ} (hd : 2 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) : ∃ v : (ℝ ∙ u)ᗮ, v ≠ 0 := by
  have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  rw [finrank_euclideanSpace_fin] at horth
  have hspan : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    by_cases hu : u = 0
    · rw [hu, Submodule.span_zero_singleton]; simp
    · exact (finrank_span_singleton hu).le
  have hpos : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ := by omega
  exact Module.finrank_pos_iff_exists_ne_zero.mp hpos

private lemma hasFDerivAt_norm_sub {d : ℕ} {z₀ a : EuclideanSpace ℝ (Fin d)} (hza : z₀ ≠ a) :
    HasFDerivAt (fun z ↦ ‖z - a‖) (‖z₀ - a‖⁻¹ • innerSL ℝ (z₀ - a)) z₀ := by
  have hne : ‖z₀ - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x - a)
      (ContinuousLinearMap.id ℝ _) z₀ :=
    (hasFDerivAt_id z₀).sub_const a
  have hsq : HasFDerivAt (fun z ↦ ‖z - a‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z₀ - a)) z₀ := by
    refine hsub.norm_sq.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hsqrt := (hsq.sqrt (pow_ne_zero 2 hne)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg (z - a))).symm)
  have heq : (1 / (2 * √(‖z₀ - a‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ (z₀ - a)) =
      ‖z₀ - a‖⁻¹ • innerSL ℝ (z₀ - a) := by
    rw [one_div, Real.sqrt_sq (norm_nonneg _), smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (two_ne_zero' ℝ), mul_one]
  exact heq ▸ hsqrt

/-- In dimension `2 ≤ d`, distinct generators have Euclidean geodesic power cells with disjoint
interiors (Section 3, `$V(y_i, w_i)^\circ \cap V(y_j, w_j)^\circ = \emptyset$`). -/
theorem disjoint_interior_euclideanPowerCell {d K : ℕ} (hd : 2 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ)
    {i j : Fin K} (hy : y i ≠ y j) :
    Disjoint
      (interior (geodesicPowerCell euclideanControlField Ω y w i))
      (interior (geodesicPowerCell euclideanControlField Ω y w j)) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) x ⟨hxi, hxj⟩
  have hconst : ∀ z ∈ Metric.ball x r, ‖z - y i‖ - ‖z - y j‖ = w i - w j := fun z hz ↦ by
    have h1 := ((mem_geodesicPowerCell_iff _ _ _ _ _ _).mp (interior_subset (hball hz).1)).2 j
    have h2 := ((mem_geodesicPowerCell_iff _ _ _ _ _ _).mp (interior_subset (hball hz).2)).2 i
    rw [(geodesicDist_euclidean (y i) z).1, (geodesicDist_euclidean (y j) z).1,
      dist_comm (y i) z, dist_comm (y j) z, dist_eq_norm, dist_eq_norm] at h1 h2
    linarith
  let u : EuclideanSpace ℝ (Fin d) := y j - y i
  have hu : u ≠ 0 := sub_ne_zero.mpr hy.symm
  obtain ⟨v, hv_ne⟩ := orthogonal_ne_zero_of_two_le hd u
  have hv_norm : (v : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  let e : EuclideanSpace ℝ (Fin d) := ‖(v : EuclideanSpace ℝ (Fin d))‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_norm)]
  have he_orth : ⟪u, e⟫ = 0 := by
    rw [real_inner_smul_right, v.2 u (Submodule.mem_span_singleton_self u), mul_zero]
  let z₁ : EuclideanSpace ℝ (Fin d) := x + (r / 3) • e
  let z₂ : EuclideanSpace ℝ (Fin d) := x + (2 * r / 3) • e
  have hz₁_ball : z₁ ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, show z₁ - x = (r / 3) • e from by simp only [z₁]; module,
      norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  have hz₂_ball : z₂ ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm,
      show z₂ - x = (2 * r / 3) • e from by simp only [z₂]; module,
      norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  have hnot_both : ¬ ((∃ t₁ : ℝ, z₁ = y i + t₁ • u) ∧ (∃ t₂ : ℝ, z₂ = y i + t₂ • u)) := by
    rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    have hdiff : (r / 3) • e = (t₂ - t₁) • u := by
      have h1 : z₂ - z₁ = (r / 3) • e := by simp only [z₁, z₂]; module
      have h2 : z₂ - z₁ = (t₂ - t₁) • u := by rw [ht₁, ht₂]; module
      exact h1.symm.trans h2
    have hinner := congrArg (fun q ↦ ⟪q, e⟫) hdiff
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one,
      he_orth, mul_zero] at hinner
    linarith
  have hex_off : ∃ z₀ ∈ Metric.ball x r, ∀ t : ℝ, z₀ ≠ y i + t • u := by
    by_cases h1 : ∃ t : ℝ, z₁ = y i + t • u
    · exact ⟨z₂, hz₂_ball, fun t ht ↦ hnot_both ⟨h1, ⟨t, ht⟩⟩⟩
    · exact ⟨z₁, hz₁_ball, fun t ht ↦ h1 ⟨t, ht⟩⟩
  obtain ⟨z₀, hz₀_ball, hz₀_line⟩ := hex_off
  have hzi : z₀ ≠ y i := fun h ↦ hz₀_line 0 (by simpa using h)
  have hzj : z₀ ≠ y j := fun h ↦ hz₀_line 1 (by simpa [u] using h)
  have hf_const : HasFDerivAt (fun z ↦ ‖z - y i‖ - ‖z - y j‖) 0 z₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) (w i - w j) z₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz₀_ball) hconst)
  have hf_diff : HasFDerivAt (fun z ↦ ‖z - y i‖ - ‖z - y j‖)
      (‖z₀ - y i‖⁻¹ • innerSL ℝ (z₀ - y i) - ‖z₀ - y j‖⁻¹ • innerSL ℝ (z₀ - y j)) z₀ :=
    (hasFDerivAt_norm_sub hzi).sub (hasFDerivAt_norm_sub hzj)
  let w₀ : EuclideanSpace ℝ (Fin d) := ‖z₀ - y i‖⁻¹ • (z₀ - y i) - ‖z₀ - y j‖⁻¹ • (z₀ - y j)
  have hw₀_inner : ⟪w₀, w₀⟫ = 0 := by
    have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ T w₀) (hf_diff.unique hf_const)
    change (‖z₀ - y i‖⁻¹ • innerSL ℝ (z₀ - y i)) w₀ -
      (‖z₀ - y j‖⁻¹ • innerSL ℝ (z₀ - y j)) w₀ = 0 at h0
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    exact h0
  have hunit : ‖z₀ - y i‖⁻¹ • (z₀ - y i) = ‖z₀ - y j‖⁻¹ • (z₀ - y j) :=
    sub_eq_zero.mp (inner_self_eq_zero.mp hw₀_inner)
  have ha : 0 < ‖z₀ - y i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzi)
  have hb : 0 < ‖z₀ - y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzj)
  have hscaled : ‖z₀ - y j‖ • (z₀ - y i) = ‖z₀ - y i‖ • (z₀ - y j) := by
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin d) ↦ (‖z₀ - y i‖ * ‖z₀ - y j‖) • q) hunit
    rw [smul_smul, smul_smul] at h1
    have hl : (‖z₀ - y i‖ * ‖z₀ - y j‖) * ‖z₀ - y i‖⁻¹ = ‖z₀ - y j‖ := by field_simp [ha.ne']
    have hr' : (‖z₀ - y i‖ * ‖z₀ - y j‖) * ‖z₀ - y j‖⁻¹ = ‖z₀ - y i‖ := by field_simp [hb.ne']
    rwa [hl, hr'] at h1
  have hrearr : (‖z₀ - y j‖ - ‖z₀ - y i‖) • (z₀ - y i) = (-‖z₀ - y i‖) • u := by
    have hzy : z₀ - y j = (z₀ - y i) - u := by simp only [u]; module
    rw [sub_smul, hscaled, hzy, smul_sub, neg_smul]
    abel
  by_cases hab : ‖z₀ - y j‖ = ‖z₀ - y i‖
  · rw [hab, sub_self, zero_smul] at hrearr
    exact hu ((smul_eq_zero.mp hrearr.symm).resolve_left (neg_ne_zero.mpr ha.ne'))
  · have hne : ‖z₀ - y j‖ - ‖z₀ - y i‖ ≠ 0 := sub_ne_zero.mpr hab
    refine hz₀_line ((-‖z₀ - y i‖) / (‖z₀ - y j‖ - ‖z₀ - y i‖)) ?_
    have := congrArg (fun q : EuclideanSpace ℝ (Fin d) ↦ (‖z₀ - y j‖ - ‖z₀ - y i‖)⁻¹ • q) hrearr
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul, ← div_eq_inv_mul] at this
    exact eq_add_of_sub_eq' this

private lemma strictMono_sqrt_sq_sub_sqrt_sq {p L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    StrictMono (fun t : ℝ ↦ √(p ^ 2 + t ^ 2) - √(p ^ 2 + (t - L) ^ 2)) := by
  have hmono : ∀ u v : ℝ, u < v → u / √(p ^ 2 + u ^ 2) < v / √(p ^ 2 + v ^ 2) := fun u v huv ↦ by
    have hA : 0 < √(p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hB : 0 < √(p ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_div_iff₀ hA hB]
    have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
    by_cases hu : 0 ≤ u
    · have hv : 0 < v := hu.trans_lt huv
      have hsq : (u * √(p ^ 2 + v ^ 2)) ^ 2 < (v * √(p ^ 2 + u ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith [mul_lt_mul_of_pos_right (by nlinarith : u ^ 2 < v ^ 2) hp2]
      nlinarith [mul_nonneg hu hB.le, mul_pos hv hA]
    · by_cases hv : 0 ≤ v
      · exact (mul_neg_of_neg_of_pos (lt_of_not_ge hu) hB).trans_le (mul_nonneg hv hA.le)
      · have hu' : 0 < -u := neg_pos.mpr (lt_of_not_ge hu)
        have hv' : 0 < -v := neg_pos.mpr (lt_of_not_ge hv)
        have hsq : ((-v) * √(p ^ 2 + u ^ 2)) ^ 2 < ((-u) * √(p ^ 2 + v ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          linarith [mul_lt_mul_of_pos_right (by nlinarith : v ^ 2 < u ^ 2) hp2]
        nlinarith [mul_pos hv' hA, mul_pos hu' hB]
  refine strictMono_of_deriv_pos fun t ↦ ?_
  have hd1 : HasDerivAt (fun s ↦ √(p ^ 2 + s ^ 2)) (t / √(p ^ 2 + t ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ p ^ 2 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_const t (p ^ 2)).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    refine (h1.sqrt (by positivity)).congr_deriv ?_
    have hsq : √(p ^ 2 + t ^ 2) ≠ 0 := by positivity
    field_simp
  have hd2 : HasDerivAt (fun s ↦ √(p ^ 2 + (s - L) ^ 2))
      ((t - L) / √(p ^ 2 + (t - L) ^ 2)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - L) 1 t := (hasDerivAt_id t).sub_const L
    have h1 : HasDerivAt (fun s : ℝ ↦ p ^ 2 + (s - L) ^ 2) (2 * (t - L)) t :=
      ((hasDerivAt_const t (p ^ 2)).add (hsub.pow 2)).congr_deriv (by ring)
    refine (h1.sqrt (by positivity)).congr_deriv ?_
    have hsq : √(p ^ 2 + (t - L) ^ 2) ≠ 0 := by positivity
    field_simp
  have hd : HasDerivAt (fun s ↦ √(p ^ 2 + s ^ 2) - √(p ^ 2 + (s - L) ^ 2))
      (t / √(p ^ 2 + t ^ 2) - (t - L) / √(p ^ 2 + (t - L) ^ 2)) t := hd1.sub hd2
  rw [hd.deriv, sub_pos]
  exact hmono (t - L) t (by linarith)

private lemma volume_norm_sub_eq_const_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (a b : EuclideanSpace ℝ (Fin d)) (hab : a ≠ b) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ‖x - a‖ - ‖x - b‖ = c} = 0 := by
  let s₀ : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ - ‖x - (b - a)‖ = c}
  have hs₀ : IsClosed s₀ := isClosed_eq
    (continuous_norm.sub (continuous_norm.comp (continuous_id.sub continuous_const)))
    continuous_const
  have hpre : (fun x ↦ x - a) ⁻¹' s₀ = {x | ‖x - a‖ - ‖x - b‖ = c} := by
    ext x; simp only [s₀, Set.mem_preimage, Set.mem_ofPred_eq, sub_sub_sub_cancel_right]
  rw [← hpre, (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
    a).measure_preimage hs₀.nullMeasurableSet]
  let L : ℝ := ‖b - a‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  let e : EuclideanSpace ℝ (Fin d) := L⁻¹ • (b - a)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
  have he_eq : L • e = b - a := by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  rw [TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero e he_norm hs₀.nullMeasurableSet]
  obtain ⟨v₀, hv₀⟩ := orthogonal_ne_zero_of_two_le hd e
  have : Nontrivial (ℝ ∙ e)ᗮ := nontrivial_iff.mpr ⟨v₀, 0, hv₀⟩
  have hae : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae] with y hy
  have hp : 0 < ‖(y : EuclideanSpace ℝ (Fin d))‖ :=
    norm_pos_iff.mpr fun h ↦ hy (Subtype.ext h)
  have hy_orth : ⟪(y : EuclideanSpace ℝ (Fin d)), e⟫ = 0 := by
    rw [real_inner_comm]; exact y.2 e (Submodule.mem_span_singleton_self e)
  have hnorm1 : ∀ t : ℝ, ‖(y : EuclideanSpace ℝ (Fin d)) + t • e‖ =
      √(‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 + t ^ 2) := fun t ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, real_inner_smul_right, hy_orth,
      mul_zero, mul_zero, add_zero, norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hnorm2 : ∀ t : ℝ, ‖(y : EuclideanSpace ℝ (Fin d)) + t • e - (b - a)‖ =
      √(‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 + (t - L) ^ 2) := fun t ↦ by
    rw [show (y : EuclideanSpace ℝ (Fin d)) + t • e - (b - a) =
        (y : EuclideanSpace ℝ (Fin d)) + (t - L) • e from by rw [← he_eq, sub_smul]; module,
      hnorm1 (t - L)]
  have hslice : {t : ℝ | (y : EuclideanSpace ℝ (Fin d)) + t • e ∈ s₀} =
      {t : ℝ | √(‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 + t ^ 2) -
        √(‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 + (t - L) ^ 2) = c} := by
    ext t; simp only [s₀, Set.mem_ofPred_eq, hnorm1, hnorm2]
  rw [hslice]
  have hsub : ({t : ℝ | √(‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 + t ^ 2) -
      √(‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 + (t - L) ^ 2) = c}).Subsingleton :=
    fun t₁ ht₁ t₂ ht₂ ↦ (strictMono_sqrt_sq_sub_sqrt_sq hp hL).injective (ht₁.trans ht₂.symm)
  exact hsub.countable.measure_zero _

/-- In dimension `2 ≤ d`, for distinct generators `y i ≠ y j`, Euclidean power cell boundary
ties `V(y_i, w_i) \ R_i(y, w)` have `π`-measure zero. -/
theorem euclidean_powerCell_tie_null {d K : ℕ} [NeZero K] (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (hy_inj : Pairwise fun i j ↦ y i ≠ y j)
    (w : Fin K → ℝ) (i : Fin K) :
    (densityMeasure Ω ρ)
      (geodesicPowerCell euclideanControlField Ω y w i \
        geodesicPowerPartition euclideanControlField Ω y w i) = 0 := by
  have hsub : geodesicPowerCell euclideanControlField Ω y w i \
      geodesicPowerPartition euclideanControlField Ω y w i ⊆
      ⋃ j ∈ Finset.univ.erase i, {x | ‖x - y i‖ - ‖x - y j‖ = w i - w j} := by
    rintro x ⟨hxV, hxR⟩
    have hxV' := (mem_geodesicPowerCell_iff _ _ _ _ _ _).mp hxV
    have hna : ¬(ProbabilityTheory.genVoronoiAssign
        (fun u (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦
          geodesicDist euclideanControlField p.1 u - p.2) (fun j ↦ (y j, w j)) x = i) :=
      fun h ↦ hxR ⟨hxV'.1, h⟩
    rw [ProbabilityTheory.genVoronoiAssign_eq_iff,
      ProbabilityTheory.isInGenVoronoiCell_iff] at hna
    have h2 : ¬ ∀ j : Fin K, j < i → geodesicDist euclideanControlField (y i) x - w i <
        geodesicDist euclideanControlField (y j) x - w j := fun h ↦ hna ⟨hxV'.2, h⟩
    push Not at h2; obtain ⟨j, hji, hj⟩ := h2
    have hle := hxV'.2 j
    rw [(geodesicDist_euclidean (y i) x).1, (geodesicDist_euclidean (y j) x).1,
      dist_comm (y i) x, dist_comm (y j) x, dist_eq_norm, dist_eq_norm] at hle hj
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨ne_of_lt hji, Finset.mem_univ j⟩)
      (by dsimp only [Set.mem_ofPred_eq]; linarith)
  have hvol : volume (⋃ j ∈ Finset.univ.erase i,
      {x : EuclideanSpace ℝ (Fin d) | ‖x - y i‖ - ‖x - y j‖ = w i - w j}) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j hj ↦
      volume_norm_sub_eq_const_eq_zero hd (y i) (y j)
        (hy_inj (Finset.mem_erase.mp hj).1.symm) (w i - w j)
  have hnull_vol : (volume.restrict Ω) (geodesicPowerCell euclideanControlField Ω y w i \
      geodesicPowerPartition euclideanControlField Ω y w i) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_mono_null hsub hvol).le)
  rw [densityMeasure_def]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _ hnull_vol

/-- Unconditional saddle-point property of `\mathcal{G}(y, w)` in the Euclidean case for
`2 ≤ d` and distinct generators `μ i ≠ μ j`: every solution `(u, μ, ω, S)` of
`\eqref{eq:pw_MFG_CPD}` satisfies the saddle-point inequality without an explicit `hnull_ω`
assumption. -/
theorem euclidean_saddle_point_of_gcpd_hj {d K : ℕ} [NeZero K] (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    {c : Fin K → ℝ} {u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} (hμ_inj : Pairwise fun i j ↦ μ i ≠ μ j)
    {ω : Fin K → ℝ} {S : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hsol : IsGCPDHJSolution euclideanControlField Ω ρ c u μ ω S) :
    (∀ w' : Fin K → ℝ,
        powerSaddleLagrangian euclideanControlField Ω ρ c w' μ ≤
          powerSaddleLagrangian euclideanControlField Ω ρ c ω μ) ∧
      (∀ (k : Fin K) (z : EuclideanSpace ℝ (Fin d)), z ∈ S k →
        ∫ x in S k, geodesicDist euclideanControlField (μ k) x ∂(densityMeasure Ω ρ) ≤
          ∫ x in S k, geodesicDist euclideanControlField z x ∂(densityMeasure Ω ρ)) :=
  saddle_point_of_gcpd_hj (isAdmissible_euclideanControlField (d := d)).1 hΩ_compact hρ_int hsol
    fun i ↦ euclidean_powerCell_tie_null hd μ hμ_inj ω i

/-- Unconditional capacity-constrained optimal Euclidean power diagram existence for `2 ≤ d`
(Section 3, `\cite[Theorem 1]{levy_et_altri}`): without any `hnull_w` boundary-tie hypothesis, there
exist weights `w` whose Euclidean power cells realize `π(V(y_i, w_i)) = c_i` and minimize total
transport cost among all capacity-constrained measurable partitions of `Ω`. -/
theorem exists_euclidean_optimal_power_diagram {d K : ℕ} [NeZero K] (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (hy_inj : Pairwise fun i j ↦ y i ≠ y j)
    (c : Fin K → ℝ) (hc_pos : ∀ i : Fin K, 0 < c i)
    (hc_sum : ∑ i : Fin K, c i = (densityMeasure Ω ρ).real Ω) :
    ∃ w : Fin K → ℝ,
      (∀ i : Fin K, (densityMeasure Ω ρ).real (geodesicPowerCell euclideanControlField Ω y w i) =
        c i) ∧
      ∀ R : Fin K → Set (EuclideanSpace ℝ (Fin d)),
        (∀ i : Fin K, MeasurableSet (R i)) → (Pairwise fun i j ↦ Disjoint (R i) (R j)) →
        (⋃ i : Fin K, R i = Ω) → (∀ i : Fin K, (densityMeasure Ω ρ).real (R i) = c i) →
        capacityConstrainedCost euclideanControlField Ω ρ y
            (geodesicPowerCell euclideanControlField Ω y w) ≤
          capacityConstrainedCost euclideanControlField Ω ρ y R := by
  have hadm := (isAdmissible_euclideanControlField (d := d)).1
  obtain ⟨w, hw_max⟩ :=
    exists_maximizer_powerDualFunctional hadm hΩ_compact hρ_int y c hc_pos hc_sum
  have hnull_w : ∀ i : Fin K, (densityMeasure Ω ρ)
      (geodesicPowerCell euclideanControlField Ω y w i \
        geodesicPowerPartition euclideanControlField Ω y w i) = 0 :=
    fun i ↦ euclidean_powerCell_tie_null hd y hy_inj w i
  have hcap := capacity_constraint_of_powerDualFunctional_max
    hadm hΩ_compact hρ_int y c w hw_max hnull_w
  exact ⟨w, hcap, capacity_constrained_optimality_of_power_maximizer hadm hΩ_compact hρ_int y c w
    hnull_w hcap⟩

private lemma isCompact_icc_dim1 (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} := by
  have heq : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} =
      (fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' Set.Icc a b := by
    ext x
    refine ⟨fun hx ↦ ⟨x 0, hx, ?_⟩, by rintro ⟨t, ht, rfl⟩; exact ht⟩
    ext i; fin_cases i; rfl
  rw [heq]
  exact isCompact_Icc.image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i; exact continuous_id))

/-- In dimension `d = 1`, additive Euclidean geodesic power cells can overlap on an open
interval even on a bounded compact domain `Ω` with generators inside `Ω` (refuting Section 3 line
348's `V(y_i, w_i)^∘ ∩ V(y_j, w_j)^∘ = \emptyset` without `2 ≤ d`). -/
theorem not_disjoint_interior_euclideanPowerCell_dim1 :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}
    ∃ (y : Fin 2 → EuclideanSpace ℝ (Fin 1)) (w : Fin 2 → ℝ),
      IsCompact Ω ∧ (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧
      ¬ Disjoint
        (interior (geodesicPowerCell euclideanControlField Ω y w 0))
        (interior (geodesicPowerCell euclideanControlField Ω y w 1)) := by
  intro Ω
  let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
  let w : Fin 2 → ℝ := ![1, 0]
  have hyΩ : ∀ k : Fin 2, y k ∈ Ω := fun k ↦ by
    fin_cases k <;> simp [Ω, y]
  refine ⟨y, w, isCompact_icc_dim1 0 2, hyΩ, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    change (0 : ℝ) = 1 at h0; norm_num at h0, fun hdisj ↦ ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (1 : ℝ) 2}
  have hU_open : IsOpen U :=
    isOpen_Ioo.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
  have hU_sub : ∀ k : Fin 2, U ⊆ geodesicPowerCell euclideanControlField Ω y w k :=
    fun k x hx ↦ ⟨⟨by linarith [hx.1], hx.2.le⟩, fun j ↦ by
      have hdist0 : geodesicDist euclideanControlField (y 0) x = x 0 := by
        rw [(geodesicDist_euclidean (y 0) x).1, show y 0 = 0 from rfl, dist_zero_left,
          EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        exact abs_of_pos (zero_lt_one.trans hx.1)
      have hdist1 : geodesicDist euclideanControlField (y 1) x = x 0 - 1 := by
        rw [(geodesicDist_euclidean (y 1) x).1, dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        exact abs_of_pos (sub_pos.mpr hx.1)
      fin_cases k <;> fin_cases j <;>
        simp [w, hdist0, hdist1, show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]⟩
  have hx₀ : (WithLp.toLp 2 ![3 / 2] : EuclideanSpace ℝ (Fin 1)) ∈ U := by
    change (3 / 2 : ℝ) ∈ Set.Ioo 1 2; constructor <;> norm_num
  exact Set.disjoint_left.mp hdisj
    (interior_mono (hU_sub 0) (hU_open.interior_eq.symm ▸ hx₀))
    (interior_mono (hU_sub 1) (hU_open.interior_eq.symm ▸ hx₀))

private lemma volume_icc_dim1 (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} = ENNReal.ofReal (b - a) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc a b}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hpre : WithLp.toLp 2 ⁻¹' S = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc a b) := by
    ext f; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_one]
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage hS_meas.nullMeasurableSet, hpre]
  change (MeasureTheory.Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b) = _
  rw [MeasureTheory.Measure.pi_pi, Fin.prod_univ_one, Real.volume_Icc]

/-- In dimension `d = 1`, capacity realization by an additive Euclidean geodesic power diagram can
fail even for compact `Ω`, smooth positive `ρ ≡ 1`, distinct generators, and `c_i > 0` with
`∑ c_i = π(Ω)` (refuting the unconditional capacity-constrained claim without `2 ≤ d`). -/
theorem not_exists_euclidean_optimal_power_diagram_dim1 :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
    let c : Fin 2 → ℝ := ![1, 1]
    IsCompact Ω ∧ IntegrableOn ρ Ω volume ∧ (Pairwise fun i j ↦ y i ≠ y j) ∧
      (∀ i, 0 < c i) ∧ ∑ i, c i = (densityMeasure Ω ρ).real Ω ∧
      ¬ ∃ w : Fin 2 → ℝ, ∀ i : Fin 2,
        (densityMeasure Ω ρ).real (geodesicPowerCell euclideanControlField Ω y w i) = c i := by
  intro Ω ρ y c
  have hΩ_compact : IsCompact Ω := isCompact_icc_dim1 0 2
  have hρ_int : IntegrableOn ρ Ω volume := integrableOn_const hΩ_compact.measure_lt_top.ne
  have hdens : densityMeasure Ω ρ = volume.restrict Ω := by rw [densityMeasure_def]; simp [ρ]
  have hmeasΩ : (densityMeasure Ω ρ).real Ω = 2 := by
    have hvol : volume Ω = ENNReal.ofReal 2 := by convert volume_icc_dim1 0 2; norm_num
    rw [hdens, Measure.real_def, Measure.restrict_apply hΩ_compact.measurableSet, Set.inter_self,
      hvol, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hΩ_compact, hρ_int, fun i j hij heq ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · change (0 : ℝ) = 1 at h0; norm_num at h0
    · change (1 : ℝ) = 0 at h0; norm_num at h0
    · exact hij rfl
  · fin_cases i <;> norm_num [c]
  · simp [c, hmeasΩ]; norm_num
  · rintro ⟨w, hw⟩
    have h0 := hw 0; rw [show c 0 = 1 from rfl, hdens] at h0
    have hdist0 : ∀ x : EuclideanSpace ℝ (Fin 1),
        geodesicDist euclideanControlField (y 0) x = |x 0| := fun x ↦ by
      rw [(geodesicDist_euclidean (y 0) x).1, show y 0 = 0 from rfl, dist_zero_left,
        EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    have hdist1 : ∀ x : EuclideanSpace ℝ (Fin 1),
        geodesicDist euclideanControlField (y 1) x = |x 0 - 1| := fun x ↦ by
      rw [(geodesicDist_euclidean (y 1) x).1, dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
      simp [y, Real.sqrt_sq_eq_abs]
    by_cases hdw : w 0 - w 1 < 1
    · let t : ℝ := max 0 ((w 0 - w 1 + 1) / 2)
      have ht_ge : 0 ≤ t := le_max_left _ _
      have ht_lt : t < 1 := max_lt zero_lt_one (by linarith)
      have hsub : geodesicPowerCell euclideanControlField Ω y w 0 ⊆
          {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 t} := fun x hx ↦ by
        have hmem := (mem_geodesicPowerCell_iff _ _ _ _ _ _).mp hx
        have h1 := hmem.2 1; rw [hdist0, hdist1] at h1
        have hle1 : x 0 < 1 := by
          by_contra hge; push Not at hge
          rw [abs_of_nonneg hmem.1.1, abs_of_nonneg (sub_nonneg.mpr hge)] at h1; linarith
        rw [abs_of_nonneg hmem.1.1, abs_of_neg (sub_neg.mpr hle1)] at h1
        exact ⟨hmem.1.1, le_trans (by linarith) (le_max_right _ _)⟩
      have htop : (volume.restrict Ω) {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 t} ≠ ⊤ :=
        lt_of_le_of_lt (Measure.restrict_apply_le _ _)
          (by rw [volume_icc_dim1 0 t]; exact ENNReal.ofReal_lt_top) |>.ne
      have hle : (volume.restrict Ω).real (geodesicPowerCell euclideanControlField Ω y w 0) ≤
        t := by
        calc (volume.restrict Ω).real (geodesicPowerCell euclideanControlField Ω y w 0)
            ≤ (volume.restrict Ω).real {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 t} :=
              measureReal_mono hsub htop
          _ ≤ volume.real {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 t} :=
              ENNReal.toReal_mono (by rw [volume_icc_dim1 0 t]; exact ENNReal.ofReal_ne_top)
                (Measure.restrict_apply_le _ _)
          _ = t := by
              rw [Measure.real_def, volume_icc_dim1 0 t, sub_zero, ENNReal.toReal_ofReal ht_ge]
      linarith
    · push Not at hdw
      have heqΩ : geodesicPowerCell euclideanControlField Ω y w 0 = Ω := by
        ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun j ↦ ?_⟩⟩
        fin_cases j
        · exact le_rfl
        · change geodesicDist euclideanControlField (y 0) x - w 0 ≤
              geodesicDist euclideanControlField (y 1) x - w 1
          rw [hdist0, hdist1]
          have habs : |x 0| - |x 0 - 1| ≤ 1 := by
            have := abs_sub_abs_le_abs_sub (x 0) (x 0 - 1); norm_num at this; linarith
          linarith
      rw [heqΩ, ← hdens, hmeasΩ] at h0; norm_num at h0

/-- Counterexample showing why the centroid minimization in `\eqref{eq:pw_MFG_CPD}` (lines
394–395 of `Camilli_Festa_17_5_22.tex`) must compare shifted solutions `u_y(y) = -ω_k` rather than
unshifted `\eqref{eq:gendist_HJ}` solutions `u_y(y) = 0`: on `Ω = [-1, 1]` in `d = 1` with
`K = 1`, `ρ ≡ 1/2`, `c = ![1]`, `μ = ![0]`, and `ω = ![-2]`, `(u_0(x) = 2 + |x|, 0, -2, Ω)`
solves `IsGCPDHJSolution`, yet `0 ∈ S_0` and `u_y(x) = d_C(0, x)` solves unshifted
`IsEikonalValueSol C 0 0` with strictly smaller integral `∫_{S_0} u_y dπ < ∫_{S_0} u_0 dπ`. -/
theorem gcpd_hj_printed_unshifted_counterexample :
    let C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
      euclideanControlField
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 2
    let c : Fin 1 → ℝ := ![1]
    let u : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ 2 + |x 0|
    let μ : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    let ω : Fin 1 → ℝ := ![-2]
    let S : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Ω
    let uy : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ geodesicDist C 0 x
    IsAdmissibleControlField C 1 1 ∧ IsCompact Ω ∧ IntegrableOn ρ Ω volume ∧
      (∀ x ∈ Ω, 0 ≤ ρ x) ∧ (densityMeasure Ω ρ).real Ω = 1 ∧
      IsGCPDHJSolution C Ω ρ c u μ ω S ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ S 0 ∧
      IsEikonalValueSol C 0 0 uy ∧
      ∫ x in S 0, uy x ∂(densityMeasure Ω ρ) < ∫ x in S 0, u 0 x ∂(densityMeasure Ω ρ) := by
  intro C Ω ρ c u μ ω S uy
  have hadm : IsAdmissibleControlField C 1 1 := (isAdmissible_euclideanControlField (d := 1)).1
  have hΩ_compact : IsCompact Ω := isCompact_icc_dim1 (-1) 1
  have hρ_int : IntegrableOn ρ Ω volume := integrableOn_const hΩ_compact.measure_lt_top.ne
  let π := densityMeasure Ω ρ
  have : IsFiniteMeasure π := isFiniteMeasure_densityMeasure hρ_int
  have hπ_eq : π = ENNReal.ofReal (1 / 2) • volume.restrict Ω := by
    rw [show π = densityMeasure Ω ρ from rfl, densityMeasure_def]
    exact MeasureTheory.withDensity_const (ENNReal.ofReal (1 / 2))
  have hmeasΩ : π.real Ω = 1 := by
    have hvol : volume Ω = ENNReal.ofReal 2 := by convert volume_icc_dim1 (-1) 1; norm_num
    rw [hπ_eq, Measure.real_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply hΩ_compact.measurableSet, Set.inter_self, hvol,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hdist_eq : ∀ a x : EuclideanSpace ℝ (Fin 1), geodesicDist C a x = |a 0 - x 0| := fun a x ↦ by
    rw [(geodesicDist_euclidean a x).1, dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  have hu_eq : u 0 = fun x ↦ -ω 0 + geodesicDist C (μ 0) x := by
    ext x; rw [hdist_eq]; simp [u, ω, μ]
  have h0Ω : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := ⟨by norm_num, by norm_num⟩
  have hcent : ∀ z ∈ Ω,
      ∫ x in Ω, geodesicDist C 0 x ∂π ≤ ∫ x in Ω, geodesicDist C z x ∂π := fun z _ ↦ by
    have hmp_vol : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin 1) → _) volume volume :=
      Measure.measurePreserving_neg volume
    have hpreΩ : (Neg.neg : EuclideanSpace ℝ (Fin 1) → _) ⁻¹' Ω = Ω := by
      ext x; simp only [Set.mem_preimage, Ω, Set.mem_ofPred_eq, PiLp.neg_apply, Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hint_vol : ∫ x in Ω, |z 0 - (-x 0)| ∂volume = ∫ x in Ω, |z 0 - x 0| ∂volume := by
      have hsym := hmp_vol.setIntegral_preimage_emb
        (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 1))).measurableEmbedding
        (fun x ↦ |z 0 - x 0|) Ω
      change ∫ x in Neg.neg ⁻¹' Ω, |z 0 - (-x 0)| ∂volume = ∫ x in Ω, |z 0 - x 0| ∂volume at hsym
      rwa [hpreΩ] at hsym
    have hint_neg : ∫ x in Ω, |z 0 - (-x 0)| ∂π = ∫ x in Ω, |z 0 - x 0| ∂π := by
      rw [hπ_eq, Measure.restrict_smul, Measure.restrict_restrict hΩ_compact.measurableSet,
        Set.inter_self, integral_smul_measure, integral_smul_measure, hint_vol]
    have hcont1 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))
    have hi0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) Ω π :=
      integrableOn_of_continuousOn_isCompact hΩ_compact hcont1.abs.continuousOn
    have hi1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ |z 0 - x 0|) Ω π :=
      integrableOn_of_continuousOn_isCompact hΩ_compact
        (continuous_const.sub hcont1).abs.continuousOn
    have hi2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ |z 0 - (-x 0)|) Ω π :=
      integrableOn_of_continuousOn_isCompact hΩ_compact
        (continuous_const.sub hcont1.neg).abs.continuousOn
    have hpt : ∀ x ∈ Ω, 2 * |x 0| ≤ |z 0 - x 0| + |z 0 - (-x 0)| := fun x _ ↦ by
      have htri := abs_sub (z 0 - (-x 0)) (z 0 - x 0)
      have h2x : (z 0 - (-x 0)) - (z 0 - x 0) = 2 * x 0 := by ring
      rw [h2x, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hint_le := setIntegral_mono_on (hi0.const_mul 2) (hi1.add hi2)
      hΩ_compact.measurableSet hpt
    rw [MeasureTheory.integral_const_mul, Pi.add_def, integral_add hi1 hi2, hint_neg] at hint_le
    simp_rw [hdist_eq 0, hdist_eq z]
    have h00 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    simp_rw [h00, zero_sub, abs_neg]
    linarith
  have hsol : IsGCPDHJSolution C Ω ρ c u μ ω S := by
    intro k; fin_cases k
    refine ⟨?_, by ext x; simp [S], ⟨h0Ω, fun z hz ↦ hcent z hz⟩, by simpa [S, c] using hmeasΩ⟩
    rw [hu_eq]; exact isEikonalValueSol_geodesicDist hadm (μ 0) (ω 0)
  have huy_sol : IsEikonalValueSol C 0 0 uy := by
    convert isEikonalValueSol_geodesicDist hadm 0 0 using 1; ext x; simp [uy]
  refine ⟨hadm, hΩ_compact, hρ_int, fun _ _ ↦ by norm_num, hmeasΩ, hsol, h0Ω, huy_sol, ?_⟩
  have huy_int : IntegrableOn uy Ω π :=
    integrableOn_of_continuousOn_isCompact hΩ_compact
      (lipschitzWith_geodesicDist_right hadm 0).continuous.continuousOn
  have hu_split : u 0 = fun x ↦ uy x + 2 := by
    ext x; simp only [u, uy, hdist_eq 0]
    have h00 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    rw [h00, zero_sub, abs_neg, add_comm]
  change ∫ x in Ω, uy x ∂π < ∫ x in Ω, u 0 x ∂π
  rw [hu_split, integral_add huy_int (integrableOn_const : IntegrableOn (fun _ ↦ (2 : ℝ)) Ω π),
    MeasureTheory.setIntegral_const, smul_eq_mul, hmeasΩ]
  linarith

/-- Even in dimension `d = 2` on a compact box `Ω`, a `(1, 1)`-admissible centrally symmetric
control field (`chebyshevBall`, i.e., `L^\infty` velocity control) can produce geodesic power cells
whose interiors overlap for distinct generators `y 0 ≠ y 1`. -/
theorem not_disjoint_interior_chebyshev_dim2 :
    let C : EuclideanSpace ℝ (Fin 2) → ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ chebyshevBall
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 4}
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
    let w : Fin 2 → ℝ := ![0, 0]
    IsAdmissibleControlField C 1 1 ∧ IsCentrallySymmetricControl C ∧ IsCompact Ω ∧
      (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧
      ¬ Disjoint
        (interior (geodesicPowerCell C Ω y w 0))
        (interior (geodesicPowerCell C Ω y w 1)) := by
  intro C Ω y w
  have hadm : IsAdmissibleControlField C 1 1 := by
    refine (isAdmissibleControlField_iff _ _ _).mpr
      ⟨zero_lt_one, zero_lt_one, fun _ ↦ (mem_chebyshevBall_iff 0).mpr fun _ ↦ by norm_num,
        fun _ _ ↦ by simp [C], fun _ q hq ↦ (mem_chebyshevBall_iff q).mpr fun i ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    exact (PiLp.norm_apply_le q i).trans hq
  have hsym : IsCentrallySymmetricControl C := (isCentrallySymmetricControl_iff _).mpr
    fun _ q hq ↦ (mem_chebyshevBall_iff _).mpr fun i ↦ by
      simpa using (mem_chebyshevBall_iff q).mp hq i
  have hΩ_compact : IsCompact Ω := by
    have heq : Ω = (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) ''
        (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 4) := by
      ext x; refine ⟨fun hx ↦ ⟨(x 0, x 1), hx, ?_⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
      ext i; fin_cases i <;> rfl
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
  have hyΩ : ∀ k : Fin 2, y k ∈ Ω := fun k ↦ by fin_cases k <;> simp [Ω, y] <;> norm_num
  have hy_ne : y 0 ≠ y 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change (-1 : ℝ) = 1 at h0; norm_num at h0
  refine ⟨hadm, hsym, hΩ_compact, hyΩ, hy_ne, fun hdisj ↦ ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (2 : ℝ) 3}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).inter
      (isOpen_Ioo.preimage ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))
  have hdist_eq : ∀ (k : Fin 2) {x : EuclideanSpace ℝ (Fin 2)}, x ∈ U →
      geodesicDist C (y k) x = x 1 := fun k x hx ↦ by
    rw [geodesicDist_chebyshev (y k) x]
    have hy00 : (y 0) 0 = -1 := rfl; have hy01 : (y 0) 1 = 0 := rfl
    have hy10 : (y 1) 0 = 1 := rfl; have hy11 : (y 1) 1 = 0 := rfl
    have h0 : ∀ i : Fin 2, |(y k) i - x i| ≤ x 1 := fun i ↦ by
      fin_cases k <;> fin_cases i
      · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hy00, abs_le]
        constructor <;> linarith [hx.1.1, hx.1.2, hx.2.1]
      · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
          show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hy01, abs_le]
        constructor <;> linarith [hx.2.1]
      · rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl,
          show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hy10, abs_le]
        constructor <;> linarith [hx.1.1, hx.1.2, hx.2.1]
      · rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hy11, abs_le]
        constructor <;> linarith [hx.2.1]
    have h1 : |(y k) 1 - x 1| = x 1 := by
      fin_cases k <;> simp [y, abs_of_pos (by linarith [hx.2.1] : 0 < x 1)]
    exact le_antisymm (ciSup_le h0)
      (h1.symm.le.trans (le_ciSup (f := fun i : Fin 2 ↦ |(y k) i - x i|)
        (Finite.bddAbove_range _) 1))
  have hU_sub : ∀ k : Fin 2, U ⊆ geodesicPowerCell C Ω y w k := fun k x hx ↦ by
    refine ⟨⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
        ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩, fun j ↦ ?_⟩
    dsimp only; rw [hdist_eq k hx, hdist_eq j hx]
    fin_cases k <;> fin_cases j <;> simp [w]
  have hx₀ : (WithLp.toLp 2 ![0, 5 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ U :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  exact Set.disjoint_left.mp hdisj
    (interior_mono (hU_sub 0) (hU_open.interior_eq.symm ▸ hx₀))
    (interior_mono (hU_sub 1) (hU_open.interior_eq.symm ▸ hx₀))

end EuclideanPowerDiagrams

section GeneralGeodesicPowerOptimalityAndAsymmetry

/-- For the asymmetric control field `C(x) = [-1, 2]` in `EuclideanSpace ℝ (Fin 1)`, the
source-based geodesic power cell
`V(y_k, w_k) = {x ∈ Ω | ∀ j, d_C(y_k, x) - w_k ≤ d_C(y_j, x) - w_j}` differs from the
target-based cell `{x ∈ Ω | ∀ j, d_C(x, y_k) - w_k ≤ d_C(x, y_j) - w_j}` (Section 3, showing
central symmetry in `geodesicPowerCell_eq_target` cannot be dropped). -/
theorem geodesicPowerCell_ne_target_of_asymmetric :
    let C : EuclideanSpace ℝ (Fin 1) → ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
      asymmetricIntervalControlField
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
    let w : Fin 2 → ℝ := ![0, 3 / 4]
    IsAdmissibleControlField C 1 1 ∧ ¬ IsCentrallySymmetricControl C ∧ IsCompact Ω ∧
      (∀ k : Fin 2, y k ∈ Ω) ∧ y 0 ≠ y 1 ∧ w 0 ≠ w 1 ∧
      geodesicPowerCell C Ω y w 0 ≠
        {x ∈ Ω | ∀ j : Fin 2,
          geodesicDist C x (y 0) - w 0 ≤ geodesicDist C x (y j) - w j} := by
  intro C Ω y w
  obtain ⟨hadm, hasym, h01, h10⟩ := geodesicDist_asymmetric_counterexample
  have hy_ne : y 0 ≠ y 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    change (0 : ℝ) = 1 at h0; norm_num at h0
  refine ⟨hadm, hasym, isCompact_icc_dim1 0 1,
    fun k ↦ by fin_cases k <;> simp [Ω, y], hy_ne, by norm_num [w], fun heq ↦ ?_⟩
  have h00 : geodesicDist C 0 0 = 0 := geodesicDist_self (hadm.2.2.1 0)
  have h0_src : (0 : EuclideanSpace ℝ (Fin 1)) ∈ geodesicPowerCell C Ω y w 0 := by
    refine ⟨by change (0 : ℝ) ∈ Set.Icc 0 1; simp, fun j ↦ ?_⟩
    fin_cases j
    · exact le_rfl
    · change geodesicDist C 0 0 - 0 ≤ geodesicDist C (WithLp.toLp 2 ![1]) 0 - (3 / 4 : ℝ)
      linarith
  have hle_tgt := (heq ▸ h0_src).2 1
  change geodesicDist C 0 0 - 0 ≤ geodesicDist C 0 (WithLp.toLp 2 ![1]) - (3 / 4 : ℝ) at hle_tgt
  linarith

private lemma local_closedBall_subset_of_continuous {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hC_cont : Continuous C)
    (hC_int : ∀ x, (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (C x))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ r > 0, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ r,
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆ (C x : Set _) := by
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior 0 (hC_int x₀)
  let δ : ℝ := ε₀ / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp hC_cont.continuousAt δ hδ
  refine ⟨r, hr, δ, hδ, fun x hx q hq ↦ ?_⟩
  by_contra hq_not
  obtain ⟨f, _, hfq, hfu⟩ :=
    geometric_hahn_banach_point_closed (C x).convex (C x).isClosed hq_not
  let p : EuclideanSpace ℝ (Fin d) :=
    -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  have hp_apply : ∀ z, ⟪p, z⟫ = -f z := fun z ↦ by simp [p, InnerProductSpace.toDual_symm_apply]
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr fun hpz ↦ by
    have h1 := hp_apply 0; have h2 := hp_apply q
    rw [hpz, inner_zero_left] at h1 h2; linarith [hfu 0 (interior_subset (hC_int x))]
  let v : EuclideanSpace ℝ (Fin d) := (2 * δ / ‖p‖) • p
  have hv_mem : v ∈ (C x₀ : Set _) := interior_subset (hball₀ (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul (2 * δ / ‖p‖) p,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp_pos.ne']
    dsimp only [δ]; linarith))
  have hdist_lt : Metric.infDist v (C x : Set _) < δ := by
    have hle : Metric.infDist v (C x : Set _) ≤ dist (C x) (C x₀) := by
      rw [dist_comm, ← ConvexBody.hausdorffDist_coe]
      exact Metric.infDist_le_hausdorffDist_of_mem hv_mem (C x₀).hausdorffEDist_ne_top
    exact hle.trans_lt (hcont (by simpa [Metric.mem_ball] using hx))
  obtain ⟨w, hw, hw_dist⟩ := (C x).isCompact.exists_infDist_eq_dist (C x).nonempty v
  have hvw : ‖v - w‖ < δ := by rwa [← dist_eq_norm, ← hw_dist]
  have hgv : ⟪p, v⟫ = 2 * δ * ‖p‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hp_pos.ne']
  have hgw_gt : δ * ‖p‖ < ⟪p, w⟫ := by
    have hcs := real_inner_le_norm p (v - w)
    have hmul := mul_lt_mul_of_pos_left hvw hp_pos
    rw [inner_sub_right] at hcs; linarith
  have hgq_le : ⟪p, q⟫ ≤ δ * ‖p‖ :=
    (real_inner_le_norm p q).trans ((mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall] using hq) (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [hp_apply] at hgw_gt hgq_le; linarith [hfu w hw]

private lemma geodesicDist_le_on_convex {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : Convex ℝ U) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ z ∈ U, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ ⊆ (C z : Set _))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ T X, T = δ⁻¹ * dist x y ∧ IsControlTraj C x y T X := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨0, fun _ ↦ x, by simp, le_rfl, rfl, rfl, continuousOn_const, ∅, fun _ ↦ 0,
      fun t ht ↦ ?_, ⟨0, (LipschitzWith.const x).lipschitzOnWith⟩⟩
    have ht0 : t = 0 := by simp_all
    subst ht0; exact ⟨hasDerivAt_const 0 x, hball x hx (by simp [hδ.le])⟩
  · have hdist : 0 < dist x y := dist_pos.mpr hxy
    let T : ℝ := δ⁻¹ * dist x y
    let v : EuclideanSpace ℝ (Fin d) := (δ / dist x y) • (y - x)
    let X : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
    have hT : 0 < T := mul_pos (inv_pos.mpr hδ) hdist
    have hv : ‖v‖ = δ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hdist.le), ← dist_eq_norm,
        dist_comm y x, div_mul_cancel₀ _ hdist.ne']
    have hlip : LipschitzWith ⟨δ, hδ.le⟩ X := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      dsimp only [X]; rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv,
        Real.norm_eq_abs, ← Real.dist_eq, mul_comm]; exact le_rfl
    refine ⟨T, X, rfl, hT.le, by simp [X], ?_, hlip.continuous.continuousOn, ∅, fun _ ↦ v,
      fun t ht ↦ ⟨by simpa only [X, id, one_smul] using
        ((hasDerivAt_id t).smul_const v).const_add x,
        hball (X t) ?_ (by simp [Metric.mem_closedBall, hv])⟩,
      ⟨⟨δ, hδ.le⟩, hlip.lipschitzOnWith⟩⟩
    · dsimp only [X, T, v]; rw [smul_smul, show (δ⁻¹ * dist x y) * (δ / dist x y) = 1 from by
        field_simp [hδ.ne', hdist.ne'], one_smul, add_sub_cancel]
    · rw [show X t = (1 - t / T) • x + (t / T) • y from by
        dsimp only [X, v]; rw [smul_smul, show t * (δ / dist x y) = t / T from by
          dsimp only [T]; field_simp [hδ.ne', hdist.ne']]; module]
      exact hU hx hy (sub_nonneg.mpr ((div_le_one hT).mpr ht.1.2))
        (div_nonneg ht.1.1 hT.le) (by ring)

private lemma continuous_geodesicDist_right_of_continuous {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hC_cont : Continuous C)
    (hC_int : ∀ x, (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (C x))
    (z : EuclideanSpace ℝ (Fin d)) :
    Continuous (geodesicDist C z) := by
  have hex : ∀ a b : EuclideanSpace ℝ (Fin d), ∃ T X, IsControlTraj C a b T X := by
    intro a b
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ a + s • (b - a)
    choose r hr δ hδ hball using fun s : ℝ ↦
      local_closedBall_subset_of_continuous hC_cont hC_int (γ s)
    obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (fun s ↦ (Metric.isOpen_ball : IsOpen (Metric.ball (γ s) (r s))).preimage
        (continuous_const.add (continuous_id.smul continuous_const)))
      (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self (hr s)⟩)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    have hstep : ∀ k : ℕ, k ≤ N + 1 →
        ∃ T X, IsControlTraj C (γ 0) (γ ((k : ℝ) / (N + 1 : ℝ))) T X := by
      intro k; induction k with
      | zero =>
        intro _
        obtain ⟨T, X, _, hX⟩ := geodesicDist_le_on_convex (convex_ball (γ 0) (r 0)) (hδ 0)
          (hball 0) (Metric.mem_ball_self (hr 0)) (Metric.mem_ball_self (hr 0))
        exact ⟨T, X, by simpa using hX⟩
      | succ k ih =>
        intro hk
        obtain ⟨T₁, X₁, hX₁⟩ := ih (Nat.le_of_succ_le hk)
        let s : ℝ := (k : ℝ) / (N + 1 : ℝ)
        let s' : ℝ := ((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ)
        obtain ⟨t, ht⟩ := hleb s ⟨by positivity, (div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.le_of_succ_le hk)⟩
        have hs'_ball : s' ∈ Metric.ball s η := by
          rw [Metric.mem_ball, Real.dist_eq,
            show s' - s = 1 / ((N : ℝ) + 1) from by dsimp only [s, s']; push_cast; ring,
            abs_of_pos (by positivity)]
          exact hN
        obtain ⟨T₂, X₂, _, hX₂⟩ := geodesicDist_le_on_convex (convex_ball (γ t) (r t)) (hδ t)
          (hball t) (ht (Metric.mem_ball_self hη)) (ht hs'_ball)
        exact ⟨T₁ + T₂, _, isControlTraj_concat hX₁ hX₂⟩
    obtain ⟨T, X, hX⟩ := hstep (N + 1) le_rfl
    have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
    exact ⟨T, X, by simpa [γ, hne] using hX⟩
  have htri : ∀ a b c : EuclideanSpace ℝ (Fin d),
      geodesicDist C a c ≤ geodesicDist C a b + geodesicDist C b c := fun a b c ↦ by
    obtain ⟨T₁₀, X₁₀, hX₁₀⟩ := hex a b; obtain ⟨T₂₀, X₂₀, hX₂₀⟩ := hex b c
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T₁, ⟨X₁, hX₁⟩, hT₁⟩ := exists_lt_of_csInf_lt
      (⟨T₁₀, X₁₀, hX₁₀⟩ : {T | ∃ X, IsControlTraj C a b T X}.Nonempty)
      (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨T₂, ⟨X₂, hX₂⟩, hT₂⟩ := exists_lt_of_csInf_lt
      (⟨T₂₀, X₂₀, hX₂₀⟩ : {T | ∃ X, IsControlTraj C b c T X}.Nonempty)
      (lt_add_of_pos_right _ (half_pos hε))
    have hle := geodesicDist_le_of_isControlTraj (isControlTraj_concat hX₁ hX₂)
    simp only [geodesicDist_def] at hle ⊢; linarith
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨r, hr, δ, hδ, hball⟩ := local_closedBall_subset_of_continuous hC_cont hC_int x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (δ * ε), lt_min hr (mul_pos hδ hε), fun x hx ↦ ?_⟩
  obtain ⟨T₁, X₁, hT₁, hX₁⟩ := geodesicDist_le_on_convex (convex_ball x₀ r) hδ hball
    (Metric.mem_ball_self hr) (lt_of_lt_of_le hx (min_le_left _ _))
  obtain ⟨T₂, X₂, hT₂, hX₂⟩ := geodesicDist_le_on_convex (convex_ball x₀ r) hδ hball
    (lt_of_lt_of_le hx (min_le_left _ _)) (Metric.mem_ball_self hr)
  have hle1 : geodesicDist C x₀ x ≤ δ⁻¹ * dist x x₀ := by
    rw [dist_comm, ← hT₁]; exact geodesicDist_le_of_isControlTraj hX₁
  have hle2 : geodesicDist C x x₀ ≤ δ⁻¹ * dist x x₀ := by
    rw [← hT₂]; exact geodesicDist_le_of_isControlTraj hX₂
  have hd_lt : δ⁻¹ * dist x x₀ < ε :=
    (mul_lt_mul_of_pos_left (lt_of_lt_of_le hx (min_le_right _ _)) (inv_pos.mpr hδ)).trans_eq
      (by field_simp [hδ.ne'])
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [htri z x₀ x], by linarith [htri z x x₀]⟩

private lemma geodesicPowerPartition_measurableSet_of_continuous {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hC_cont : Continuous C)
    (hC_int : ∀ x, (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (C x))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) (k : Fin K) :
    MeasurableSet (geodesicPowerPartition C Ω y w k) := by
  have heq : geodesicPowerPartition C Ω y w k =
      Ω ∩ ((⋂ j : Fin K, {x | geodesicDist C (y k) x - w k ≤ geodesicDist C (y j) x - w j}) ∩
        (⋂ j : Fin K, ⋂ (_ : j < k),
          {x | geodesicDist C (y k) x - w k < geodesicDist C (y j) x - w j})) := by
    ext x; simp only [mem_geodesicPowerPartition_iff, Set.mem_inter_iff,
      ProbabilityTheory.genVoronoiAssign_eq_iff, ProbabilityTheory.isInGenVoronoiCell_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  have hc : ∀ j, Continuous fun x ↦ geodesicDist C (y j) x - w j := fun j ↦
    (continuous_geodesicDist_right_of_continuous hC_cont hC_int (y j)).sub continuous_const
  exact hΩ.inter ((MeasurableSet.iInter fun j ↦ (isClosed_le (hc k) (hc j)).measurableSet).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (hc k) (hc j)).measurableSet))

/-- Whenever pairwise tie sets `{x ∈ Ω | d_C(y_j, x) - w_j = d_C(y_k, x) - w_k}` (`j ≠ k`) have
`π`-measure zero, any covering family `S` with `S k ⊆ V(y_k, w_k)` satisfies
`π(V(y_k, w_k) \ S k) = 0`. -/
theorem geodesicPowerCell_sdiff_partition_null_of_pairwise_ties {d K : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ)
    (hties : ∀ j k : Fin K, j ≠ k →
      (densityMeasure Ω ρ)
        {x ∈ Ω | geodesicDist C (y j) x - w j = geodesicDist C (y k) x - w k} = 0)
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (hS_union : ⋃ k : Fin K, S k = Ω)
    (hS_sub : ∀ k : Fin K, S k ⊆ geodesicPowerCell C Ω y w k) (k : Fin K) :
    (densityMeasure Ω ρ) (geodesicPowerCell C Ω y w k \ S k) = 0 := by
  have hsub : geodesicPowerCell C Ω y w k \ S k ⊆
      ⋃ j ∈ Finset.univ.erase k,
        {x ∈ Ω | geodesicDist C (y j) x - w j = geodesicDist C (y k) x - w k} := by
    rintro x ⟨hxV, hxS⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hS_union.symm ▸ hxV.1)
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨fun h ↦ hxS (h ▸ hj), Finset.mem_univ j⟩)
      ⟨hxV.1, le_antisymm ((hS_sub j hj).2 k) (hxV.2 j)⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
    fun j hj ↦ hties j k (Finset.mem_erase.mp hj).1)

/-- General geodesic power-diagram optimality for tie-broken partitions (Section 3,
`\eqref{eq:pw_MFG_CPD}`): for any continuous `C` with `0 ∈ interior (C x)`, compact `Ω`,
integrable `ρ`, sites `y`, weights `w`, and any measurable partition `S` of `Ω` with
`S k ⊆ V(y_k, w_k)`, `S` minimizes the weighted transport-minus-weight objective among all
measurable partitions of `Ω` and all measurable assignments `Ω → Fin K`. -/
theorem optimal_power_diagram_of_partition_cells {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hC_cont : Continuous C)
    (hC_int : ∀ x, (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (C x))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ)
    (S : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (hS_meas : ∀ k : Fin K, MeasurableSet (S k))
    (hS_disj : Pairwise fun j k ↦ Disjoint (S j) (S k))
    (hS_union : ⋃ k : Fin K, S k = Ω)
    (hS_sub : ∀ k : Fin K, S k ⊆ geodesicPowerCell C Ω y w k) :
    (∀ R : Fin K → Set (EuclideanSpace ℝ (Fin d)),
      (∀ k : Fin K, MeasurableSet (R k)) →
      (Pairwise fun j k ↦ Disjoint (R j) (R k)) →
      (⋃ k : Fin K, R k = Ω) →
      ∑ k : Fin K,
        ∫ x in S k, (geodesicDist C (y k) x - w k) ∂(densityMeasure Ω ρ) ≤
      ∑ k : Fin K,
        ∫ x in R k, (geodesicDist C (y k) x - w k) ∂(densityMeasure Ω ρ)) ∧
    (∀ a : EuclideanSpace ℝ (Fin d) → Fin K, Measurable a →
      ∑ k : Fin K,
        ∫ x in S k, (geodesicDist C (y k) x - w k) ∂(densityMeasure Ω ρ) ≤
      ∫ x in Ω, (geodesicDist C (y (a x)) x - w (a x)) ∂(densityMeasure Ω ρ)) := by
  classical
  have : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_densityMeasure hρ_int
  let μ := densityMeasure Ω ρ
  let f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ geodesicDist C (y k) x - w k
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ f k x)
  have hcont_k : ∀ k : Fin K, Continuous (f k) := fun k ↦
    (continuous_geodesicDist_right_of_continuous hC_cont hC_int (y k)).sub continuous_const
  have hint_k : ∀ k : Fin K, IntegrableOn (f k) Ω μ := fun k ↦
    integrableOn_of_continuousOn_isCompact hΩ_compact (hcont_k k).continuousOn
  have hint_g : IntegrableOn g Ω μ := integrableOn_of_continuousOn_isCompact hΩ_compact
    (continuous_finset_inf'_real Finset.univ Finset.univ_nonempty f
      fun k _ ↦ hcont_k k).continuousOn
  have hS_eq : ∑ k : Fin K, ∫ x in S k, f k x ∂μ = ∫ x in Ω, g x ∂μ := by
    have h1 := integral_iUnion_fintype (μ := μ) hS_disj hS_meas (by rwa [hS_union])
    rw [hS_union] at h1; rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun (hS_meas k) fun x hx ↦ ?_
    exact (le_antisymm (Finset.inf'_le (fun j : Fin K ↦ f j x) (Finset.mem_univ k))
      (Finset.le_inf' Finset.univ_nonempty (fun j : Fin K ↦ f j x)
        fun j _ ↦ (hS_sub k hx).2 j)).symm
  refine ⟨fun R hR_meas hR_disj hR_union ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hS_eq]
    have h1 := integral_iUnion_fintype (μ := μ) hR_disj hR_meas (by rwa [hR_union])
    rw [hR_union] at h1; rw [h1]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsub : R k ⊆ Ω := hR_union ▸ Set.subset_iUnion R k
    exact setIntegral_mono_on (hint_g.mono_set hsub) ((hint_k k).mono_set hsub) (hR_meas k)
      fun x _ ↦ Finset.inf'_le (fun j : Fin K ↦ f j x) (Finset.mem_univ k)
  · have hint_a : IntegrableOn (fun x ↦ f (a x) x) Ω μ := by
      have heq : (fun x ↦ f (a x) x) =
          fun x ↦ ∑ k : Fin K, (a ⁻¹' {k}).indicator (f k) x := by
        ext x; rw [Finset.sum_eq_single (a x)]
        · simp
        · intro k _ hk; simp [Set.indicator_of_notMem, Ne.symm hk]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [heq]; suffices ∀ s : Finset (Fin K),
          IntegrableOn (fun x ↦ ∑ k ∈ s, (a ⁻¹' {k}).indicator (f k) x) Ω μ from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        simp_rw [Finset.sum_insert hk, ← Pi.add_def]
        exact ((hint_k k).indicator (ha (measurableSet_singleton k))).add ih
    rw [hS_eq]; exact setIntegral_mono_on hint_g hint_a hΩ_compact.measurableSet
      fun x _ ↦ Finset.inf'_le (fun j : Fin K ↦ f j x) (Finset.mem_univ (a x))

/-- General geodesic power-diagram optimality under null pairwise ties (Section 3, Definition 3.1 /
`\eqref{eq:pw_MFG_CPD}`): for any continuous `C` with `0 ∈ interior (C x)`, compact `Ω`,
integrable `ρ`, sites `y`, and weights `w` whose pairwise tie sets
`{x ∈ Ω | d_C(y_j, x) - w_j = d_C(y_k, x) - w_k}` have `π`-measure zero, the geodesic power
cells `V(y_k, w_k)` minimize the weighted transport-minus-weight objective among all measurable
partitions of `Ω` and all measurable assignments `Ω → Fin K`. -/
theorem optimal_power_diagram_of_max_null_ties {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hC_cont : Continuous C)
    (hC_int : ∀ x, (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (C x))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ)
    (hties : ∀ j k : Fin K, j ≠ k →
      (densityMeasure Ω ρ)
        {x ∈ Ω | geodesicDist C (y j) x - w j = geodesicDist C (y k) x - w k} = 0) :
    (∀ R : Fin K → Set (EuclideanSpace ℝ (Fin d)),
      (∀ k : Fin K, MeasurableSet (R k)) →
      (Pairwise fun j k ↦ Disjoint (R j) (R k)) →
      (⋃ k : Fin K, R k = Ω) →
      ∑ k : Fin K,
        ∫ x in geodesicPowerCell C Ω y w k,
          (geodesicDist C (y k) x - w k) ∂(densityMeasure Ω ρ) ≤
      ∑ k : Fin K,
        ∫ x in R k, (geodesicDist C (y k) x - w k) ∂(densityMeasure Ω ρ)) ∧
    (∀ a : EuclideanSpace ℝ (Fin d) → Fin K, Measurable a →
      ∑ k : Fin K,
        ∫ x in geodesicPowerCell C Ω y w k,
          (geodesicDist C (y k) x - w k) ∂(densityMeasure Ω ρ) ≤
      ∫ x in Ω, (geodesicDist C (y (a x)) x - w (a x)) ∂(densityMeasure Ω ρ)) := by
  let S := geodesicPowerPartition C Ω y w
  have hpart := optimal_power_diagram_of_partition_cells hC_cont hC_int hΩ_compact hρ_int y w S
    (geodesicPowerPartition_measurableSet_of_continuous hC_cont hC_int hΩ_compact.measurableSet y w)
    (geodesicPowerPartition_pairwiseDisjoint C Ω y w)
    (geodesicPowerPartition_iUnion C Ω y w)
    (geodesicPowerPartition_subset_cell C Ω y w)
  have hcell_eq : ∑ k : Fin K,
      ∫ x in geodesicPowerCell C Ω y w k, (geodesicDist C (y k) x - w k) ∂(densityMeasure Ω ρ) =
      ∑ k : Fin K, ∫ x in S k, (geodesicDist C (y k) x - w k) ∂(densityMeasure Ω ρ) :=
    Finset.sum_congr rfl fun k _ ↦ setIntegral_eq_of_subset_ae_eq
      (geodesicPowerPartition_subset_cell C Ω y w k)
      (geodesicPowerCell_sdiff_partition_null_of_pairwise_ties Ω ρ y w hties S
        (geodesicPowerPartition_iUnion C Ω y w) (geodesicPowerPartition_subset_cell C Ω y w) k) _
  rw [hcell_eq]; exact hpart

/-- Capacity-constrained optimality at a maximizer `w` of the dual functional `\mathcal{F}`
(`\eqref{eq:pw_reg_func}`) with `π`-null pairwise ties: `V(y_k, w_k)` realizes capacities `c_k`
and minimizes total geodesic transport cost `Q(R)` among all capacity-constrained measurable
partitions `R` of `Ω`. -/
theorem capacity_constrained_optimal_power_diagram_of_dual_max {d K : ℕ} [NeZero K]
    {C : EuclideanSpace ℝ (Fin d) → ConvexBody (EuclideanSpace ℝ (Fin d))}
    {L δ : ℝ} (hC : IsAdmissibleControlField C L δ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : IntegrableOn ρ Ω volume)
    (y : Fin K → EuclideanSpace ℝ (Fin d)) (c w : Fin K → ℝ)
    (hmax : ∀ w' : Fin K → ℝ,
      powerDualFunctional C Ω ρ y c w' ≤ powerDualFunctional C Ω ρ y c w)
    (hties : ∀ j k : Fin K, j ≠ k →
      (densityMeasure Ω ρ)
        {x ∈ Ω | geodesicDist C (y j) x - w j = geodesicDist C (y k) x - w k} = 0) :
    (∀ k : Fin K, (densityMeasure Ω ρ).real (geodesicPowerCell C Ω y w k) = c k) ∧
      ∀ R : Fin K → Set (EuclideanSpace ℝ (Fin d)),
        (∀ k : Fin K, MeasurableSet (R k)) →
        (Pairwise fun j k ↦ Disjoint (R j) (R k)) →
        (⋃ k : Fin K, R k = Ω) →
        (∀ k : Fin K, (densityMeasure Ω ρ).real (R k) = c k) →
        capacityConstrainedCost C Ω ρ y (geodesicPowerCell C Ω y w) ≤
          capacityConstrainedCost C Ω ρ y R := by
  have hnull_w : ∀ k : Fin K, (densityMeasure Ω ρ)
      (geodesicPowerCell C Ω y w k \ geodesicPowerPartition C Ω y w k) = 0 :=
    fun k ↦ geodesicPowerCell_sdiff_partition_null_of_pairwise_ties Ω ρ y w hties
      (geodesicPowerPartition C Ω y w) (geodesicPowerPartition_iUnion C Ω y w)
      (geodesicPowerPartition_subset_cell C Ω y w) k
  have hcap := capacity_constraint_of_powerDualFunctional_max
    hC hΩ_compact hρ_int y c w hmax hnull_w
  exact ⟨hcap, capacity_constrained_optimality_of_power_maximizer
    hC hΩ_compact hρ_int y c w hnull_w hcap⟩

end GeneralGeodesicPowerOptimalityAndAsymmetry

end Papers.arxiv_2106_10663
