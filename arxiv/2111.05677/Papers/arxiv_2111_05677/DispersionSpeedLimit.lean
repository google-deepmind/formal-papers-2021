module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Albeverio, Alexander K. Motovilov,
   "Optimal bounds on the speed of subspace evolution", arXiv:2111.05677v2,
   https://arxiv.org/abs/2111.05677, DOI: https://doi.org/10.1088/1751-8121/ac6bcf.
   Copyright © 2021 Sergio Albeverio, Alexander K. Motovilov (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05677.CommutatorSpeedLimit
public import Papers.arxiv_2111_05677.EnergyDispersion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Energy Dispersion Speed Limits and Spectral-Width Bounds (`arXiv:2111.05677v2`)

This module formalizes the energy-dispersion and spectral-width subspace speed limits of Sergio
Albeverio and Alexander K. Motovilov, *Optimal bounds on the speed of subspace evolution*
(`arXiv:2111.05677v2`), establishing:

1. **Bundled Schrödinger projection evolution equation (`\label{Lmain}`)**, **Remark 3.7**
   (unconditional strict domination `‖P_s - P_t‖ < V_{A, P₀} |t - s|` for `s ≠ t` and
   `V_{A, P₀} > 0`), and **Remark 3.8** (`\label{VPt}` bounded closures
   `\overline{P_tᗮ A P_t}` and `\overline{P_t A P_tᗮ}` with norm equal to `V_{A, P₀}`).
2. **Energy dispersion speed limits (`\label{TTtheta}`, `\label{VHPbf1}`, `\label{VHPbf2}`,
   `\label{TBoundE}`, `\label{TtPb1}`, Footnote `\label{pref2}`, and Remark 3.13)**:
   `V_{A, P₀} ≤ ΔE_{P₀}`, `ϑ(P_s, P_t) ≤ ΔE_{P₀} |t - s|`, `T_θ ≥ θ / ΔE_{P₀}`, the
   single-eigenspace / `T_θ = ∞` characterization when `ΔE_{P₀} = 0`, and the one-dimensional
   reduction to the Mandelstam--Tamm--Fleming speed limits (`\label{Flem}`, `\label{MT}`).
3. **Bounded self-adjoint spectral-width speed limits (`\label{ThFin}`, `\label{FBound}`,
   `\label{TtPbE}`, Footnote 4)**:
   `ϑ(P_s, P_t) ≤ ((E_max(A) - E_min(A)) / 2) |t - s|`,
   `T_θ ≥ 2 θ / (E_max(A) - E_min(A))`, and the scalar-operator stationary case when
   `E_max(A) - E_min(A) = 0`.

All declarations live in `namespace Papers.arxiv_2111_05677`.

## Main declarations

* `schrodinger_projectionPath_evol_eq`,
  `opNorm_sub_projectionPath_lt_of_ne_of_pos`,
  `offDiagSubToOrthClosureCLM`, `offDiagSubToOrthClosureCLM_def`,
  `offDiagSubToOrthClosureCLM_apply_coe`,
  `closure_offDiagSubToOrthAmbientPMap`,
  `opNorm_offDiagSubToOrthClosureCLM`,
  `offDiagOrthToSubClosureCLM`, `offDiagOrthToSubClosureCLM_def`,
  `offDiagOrthToSubClosureCLM_apply_coe`,
  `closure_offDiagOrthToSubAmbientPMap`,
  `opNorm_offDiagOrthToSubClosureCLM`,
  `commutatorNorm_subspacePath`.
* `isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion`,
  `isBoundedCommutator_of_isBoundedEnergyDispersion`,
  `commutatorNorm_le_subspaceEnergyDispersion`,
  `sSup_norm_offDiag_subspace_unit_eq_commutatorNorm_of_dispersion`,
  `maxPrincipalAngle_subspacePath_le_subspaceEnergyDispersion`,
  `opNorm_sub_projectionPath_le_sin_subspaceEnergyDispersion`,
  `div_subspaceEnergyDispersion_le_time_of_le_maxPrincipalAngle`,
  `div_subspaceEnergyDispersion_le_time_of_maxPrincipalAngle_eq`,
  `exists_real_eigenvalue_of_subspaceEnergyDispersion_eq_zero`,
  `subspace_le_domain_and_exists_real_eigenvalue_of_subspaceEnergyDispersion_eq_zero`,
  `isReducing_and_stationary_of_subspaceEnergyDispersion_eq_zero`,
  `not_exists_maxPrincipalAngle_eq_of_subspaceEnergyDispersion_eq_zero`,
  `span_singleton_starProjection_mem_domain`,
  `commutatorNorm_span_singleton_eq_stateEnergyDispersion`,
  `fleming_angle_bound_of_span_singleton`,
  `fleming_time_bound_of_span_singleton`,
  `mandelstam_tamm_orthogonalization_time`.
* `maxPrincipalAngle_subspacePath_le_spectralWidth`,
  `div_spectralWidth_le_time_of_le_maxPrincipalAngle`,
  `div_spectralWidth_le_time_of_maxPrincipalAngle_eq`,
  `eq_smul_id_and_stationary_of_spectralWidth_eq_zero`.

## Source correspondence

Cites `main.tex` (`arXiv:2111.05677v2`):
* `\label{Lmain}`, `\label{Pder}`, `\label{UPSh}` (Theorem 2.1, eqs. (2.20)–(2.21), lines 646–669):
  `schrodinger_projectionPath_evol_eq`.
* `\label{Rem-on-naive}` (Remark 3.7, lines 1071–1075):
  `opNorm_sub_projectionPath_lt_of_ne_of_pos`.
* `\label{RVHPp}`, `\label{VPt}`, `\label{VHP}` (Remark 3.8, eqs. (3.21)–(3.22), lines 1077–1099):
  `offDiagSubToOrthClosureCLM`, `closure_offDiagSubToOrthAmbientPMap`,
  `opNorm_offDiagSubToOrthClosureCLM`, `offDiagOrthToSubClosureCLM`,
  `closure_offDiagOrthToSubAmbientPMap`, `opNorm_offDiagOrthToSubClosureCLM`,
  `commutatorNorm_subspacePath`.
* `\label{TTtheta}`, `\label{Delta}`, `\label{TBoundE}`, `\label{pref2}`, `\label{TtPb1}`,
  `\label{VHPbf1}`, `\label{VHPbf2}` (Theorem 3.12 & Remark 3.13, eqs. (3.32)–(3.39),
  lines 1194–1276):
  `isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion`,
  `sSup_norm_offDiag_subspace_unit_eq_commutatorNorm_of_dispersion`,
  `maxPrincipalAngle_subspacePath_le_subspaceEnergyDispersion`,
  `div_subspaceEnergyDispersion_le_time_of_maxPrincipalAngle_eq`,
  `exists_real_eigenvalue_of_subspaceEnergyDispersion_eq_zero`,
  `subspace_le_domain_and_exists_real_eigenvalue_of_subspaceEnergyDispersion_eq_zero`,
  `isReducing_and_stationary_of_subspaceEnergyDispersion_eq_zero`,
  `not_exists_maxPrincipalAngle_eq_of_subspaceEnergyDispersion_eq_zero`,
  `commutatorNorm_span_singleton_eq_stateEnergyDispersion`,
  `fleming_angle_bound_of_span_singleton`,
  `fleming_time_bound_of_span_singleton`,
  `mandelstam_tamm_orthogonalization_time`.
* `\label{ThFin}`, `\label{Emima}`, `\label{FBound}`, `\label{TtPbE}` (Theorem 3.18,
  eqs. (3.44)–(3.46), lines 1342–1392):
  `maxPrincipalAngle_subspacePath_le_spectralWidth`,
  `div_spectralWidth_le_time_of_le_maxPrincipalAngle`,
  `div_spectralWidth_le_time_of_maxPrincipalAngle_eq`,
  `eq_smul_id_and_stationary_of_spectralWidth_eq_zero`.

-/

@[expose] public section

noncomputable section

open Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace

namespace Papers.arxiv_2111_05677

open LinearPMap

section EvolutionSummaryAndRemarks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 2.1 (`\label{Lmain}`, `\label{Pder}`, `\label{UPSh}`, eqs. (2.20)–(2.21))**:
let `A : H →ₗ.[ℂ] H` be a (possibly unbounded) self-adjoint operator on `H` and `P₀ : Submodule ℂ H`
be a subspace admitting an orthogonal projection such that `A.domain` is invariant under
`P₀.starProjection`. Then for every `t : ℝ`:
1. `projectionPath A hA P₀ t` maps `A.domain` into `A.domain`,
2. for every `f : A.domain`, `t ↦ projectionPath A hA P₀ t f` is strongly differentiable with
   derivative `-I • (A (P_t f) - P_t (A f))`, and
3. `I • deriv (fun s ↦ projectionPath A hA P₀ s f) t = A (P_t f) - P_t (A f)`. -/
theorem schrodinger_projectionPath_evol_eq
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain) :
    (∀ t : ℝ, ∀ f ∈ A.domain, projectionPath A hA P₀ t f ∈ A.domain) ∧
      (∀ (t : ℝ) (f : A.domain),
        HasDerivAt (fun s : ℝ ↦ projectionPath A hA P₀ s (f : H))
          ((-Complex.I) •
            (A ⟨projectionPath A hA P₀ t (f : H),
              projectionPath_mem_domain A hA P₀ hdom t f.2⟩ -
              projectionPath A hA P₀ t (A f)))
          t) ∧
      (∀ (t : ℝ) (f : A.domain),
        Complex.I • deriv (fun s : ℝ ↦ projectionPath A hA P₀ s (f : H)) t =
          A ⟨projectionPath A hA P₀ t (f : H),
            projectionPath_mem_domain A hA P₀ hdom t f.2⟩ -
            projectionPath A hA P₀ t (A f)) :=
  ⟨fun t _ hf ↦ projectionPath_mem_domain A hA P₀ hdom t hf,
   fun t f ↦ hasDerivAt_projectionPath_apply A hA P₀ hdom t f,
   fun t f ↦ I_smul_deriv_projectionPath_apply A hA P₀ hdom t f⟩

/-- **Remark 3.7 (`\label{Rem-on-naive}`, lines 1071–1075)**:
for any `s ≠ t` and `0 < commutatorNorm A hA P₀ hdom`, the projection-gap norm
`‖projectionPath A hA P₀ s - projectionPath A hA P₀ t‖` is strictly less than
`commutatorNorm A hA P₀ hdom * |t - s|`. -/
theorem opNorm_sub_projectionPath_lt_of_ne_of_pos
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hcomm : IsBoundedCommutator A hA P₀ hdom) {s t : ℝ} (hst : s ≠ t)
    (hV : 0 < commutatorNorm A hA P₀ hdom) :
    ‖projectionPath A hA P₀ s - projectionPath A hA P₀ t‖ <
      commutatorNorm A hA P₀ hdom * |t - s| := by
  set V := commutatorNorm A hA P₀ hdom
  have hpos : 0 < V * |t - s| := mul_pos hV (abs_pos.mpr (sub_ne_zero.mpr hst.symm))
  rcases le_or_gt (V * |t - s|) (Real.pi / 2) with hpi | hgt
  · have hsin := opNorm_sub_projectionPath_le_sin A hA P₀ hdom hcomm s t hpi
    have hsin_lt : Real.sin (V * |t - s|) < V * |t - s| :=
      Real.sin_lt hpos
    exact hsin.trans_lt hsin_lt
  · have hle_one : ‖projectionPath A hA P₀ s - projectionPath A hA P₀ t‖ ≤ 1 := by
      rw [← starProjection_subspacePath, ← starProjection_subspacePath,
        ← Submodule.projectionGap_def]
      exact (subspacePath A hA P₀ s).projectionGap_le_one (subspacePath A hA P₀ t)
    have hone_lt : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact hle_one.trans_lt (hone_lt.trans hgt)

section BoundedOffDiagClosures

variable (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
  (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)

include hA in
private lemma denseRange_domain_subtype' : DenseRange (A.domain.subtype : A.domain → H) := by
  rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq]
  exact hA.dense_domain

private lemma norm_offDiagSubToOrthAmbientPMap_apply_le
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) (f : A.domain) :
    ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom t f‖ ≤ commutatorNorm A hA P₀ hdom * ‖(f : H)‖ :=
  (norm_offDiagAmbientPMap_le_norm_pathCommutatorPMap A hA P₀ hdom t f).1.trans
    (norm_pathCommutatorPMap_apply_le A hA P₀ hdom hcomm t f)

private lemma norm_offDiagOrthToSubAmbientPMap_apply_le
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) (f : A.domain) :
    ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom t f‖ ≤ commutatorNorm A hA P₀ hdom * ‖(f : H)‖ :=
  (norm_offDiagAmbientPMap_le_norm_pathCommutatorPMap A hA P₀ hdom t f).2.trans
    (norm_pathCommutatorPMap_apply_le A hA P₀ hdom hcomm t f)

include hA in
private lemma closure_pmap_eq_toPMap_top
    (P : H →ₗ.[ℂ] H) (hdomP : P.domain = A.domain) (T : H →L[ℂ] H)
    (hT_coe : ∀ f : P.domain, T (f : H) = P f) :
    P.closure = ((T : H →ₗ[ℂ] H).toPMap ⊤) := by
  have hTcl : ((T : H →ₗ[ℂ] H).toPMap ⊤).IsClosed := by
    have hgraph : (((T : H →ₗ[ℂ] H).toPMap ⊤).graph : Set (H × H)) =
        {p : H × H | T p.1 = p.2} := by
      ext ⟨x, y⟩
      simp [LinearPMap.mem_graph_iff]
    rw [LinearPMap.IsClosed, hgraph]
    exact isClosed_eq (T.continuous.comp continuous_fst) continuous_snd
  have hLT : P ≤ (T : H →ₗ[ℂ] H).toPMap ⊤ :=
    ⟨fun _ _ ↦ trivial, fun x y hxy ↦ (hT_coe x).symm.trans (congrArg T hxy)⟩
  have hcl_isClosable : P.IsClosable :=
    isClosable_iff_exists_closed_extension.2 ⟨(T : H →ₗ[ℂ] H).toPMap ⊤, hTcl, hLT⟩
  have hle : P.closure ≤ (T : H →ₗ[ℂ] H).toPMap ⊤ := by
    refine le_of_le_graph ?_
    rw [← hcl_isClosable.graph_closure_eq_closure_graph]
    exact P.graph.topologicalClosure_minimal (le_graph_of_le hLT) hTcl
  refine eq_of_le_of_domain_eq hle (le_antisymm (fun _ _ ↦ trivial) fun x _ ↦ ?_)
  let Φ : H → H × H := fun u ↦ (u, T u)
  have hΦ : Continuous Φ := continuous_id.prodMk T.continuous
  have himg : Φ '' (P.domain : Set H) ⊆ (P.graph : Set (H × H)) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨⟨u, hu⟩, rfl, (hT_coe ⟨u, hu⟩).symm⟩
  have hx_mem : (x, T x) ∈ (P.closure.graph : Set (H × H)) := by
    rw [← hcl_isClosable.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    have hdense : Dense (P.domain : Set H) := hdomP ▸ hA.dense_domain
    have hx_cl : Φ x ∈ Φ '' _root_.closure (P.domain : Set H) :=
      ⟨x, hdense.closure_eq.symm ▸ Set.mem_univ x, rfl⟩
    exact closure_mono himg (image_closure_subset_closure_image hΦ hx_cl)
  exact P.closure.mem_domain_of_mem_graph hx_mem

/-- The bounded closure `\overline{P_tᗮ H P_t}` of `offDiagSubToOrthAmbientPMap A hA P₀ hdom t`
on `H` (`\label{RVHPp}`, eq. (3.21)). -/
def offDiagSubToOrthClosureCLM (t : ℝ) : H →L[ℂ] H :=
  (offDiagSubToOrthAmbientPMap A hA P₀ hdom t).toFun.extendOfNorm A.domain.subtype

/-- Definitional expansion of `offDiagSubToOrthClosureCLM`. -/
theorem offDiagSubToOrthClosureCLM_def (t : ℝ) :
    offDiagSubToOrthClosureCLM A hA P₀ hdom t =
      (offDiagSubToOrthAmbientPMap A hA P₀ hdom t).toFun.extendOfNorm A.domain.subtype := rfl

/-- On `A.domain`, `offDiagSubToOrthClosureCLM` agrees with `offDiagSubToOrthAmbientPMap`. -/
@[simp]
theorem offDiagSubToOrthClosureCLM_apply_coe
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) (f : A.domain) :
    offDiagSubToOrthClosureCLM A hA P₀ hdom t (f : H) =
      offDiagSubToOrthAmbientPMap A hA P₀ hdom t f := by
  rw [offDiagSubToOrthClosureCLM_def]
  exact LinearMap.extendOfNorm_eq (denseRange_domain_subtype' A hA)
    ⟨commutatorNorm A hA P₀ hdom, norm_offDiagSubToOrthAmbientPMap_apply_le A hA P₀ hdom hcomm t⟩ f

/-- The operator closure `(offDiagSubToOrthAmbientPMap A hA P₀ hdom t).closure` equals
`(offDiagSubToOrthClosureCLM A hA P₀ hdom t).toPMap ⊤` (`\label{VPt}`). -/
theorem closure_offDiagSubToOrthAmbientPMap
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    (offDiagSubToOrthAmbientPMap A hA P₀ hdom t).closure =
      ((offDiagSubToOrthClosureCLM A hA P₀ hdom t : H →ₗ[ℂ] H).toPMap ⊤) :=
  closure_pmap_eq_toPMap_top A hA (offDiagSubToOrthAmbientPMap A hA P₀ hdom t) rfl
    (offDiagSubToOrthClosureCLM A hA P₀ hdom t)
    (offDiagSubToOrthClosureCLM_apply_coe A hA P₀ hdom hcomm t)

/-- **Equation `\eqref{VPt}` (lower-left closure norm, eq. (3.21))**:
for every `t : ℝ`, `‖\overline{P_tᗮ H P_t}‖ = V_{A, P₀}`. -/
theorem opNorm_offDiagSubToOrthClosureCLM
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    ‖offDiagSubToOrthClosureCLM A hA P₀ hdom t‖ = commutatorNorm A hA P₀ hdom := by
  refine le_antisymm ?_ ?_
  · rw [offDiagSubToOrthClosureCLM_def]
    exact LinearMap.opNorm_extendOfNorm_le (denseRange_domain_subtype' A hA)
      (commutatorNorm_nonneg A hA P₀ hdom)
      (norm_offDiagSubToOrthAmbientPMap_apply_le A hA P₀ hdom hcomm t)
  · rw [← sSup_norm_offDiagSubToOrthAmbientPMap_unit_eq_commutatorNorm A hA P₀ hdom hcomm t]
    by_cases hne : ((fun f : A.domain ↦ ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom t f‖) ''
        {f : A.domain | ‖(f : H)‖ = 1}).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨f, hf1, rfl⟩
      have hf1' : ‖(f : H)‖ = 1 := hf1
      dsimp only
      rw [← offDiagSubToOrthClosureCLM_apply_coe A hA P₀ hdom hcomm t f]
      simpa only [hf1', mul_one] using (offDiagSubToOrthClosureCLM A hA P₀ hdom t).le_opNorm (f : H)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact norm_nonneg _

/-- The bounded closure `\overline{P_t H P_tᗮ}` of `offDiagOrthToSubAmbientPMap A hA P₀ hdom t`
on `H` (`\label{RVHPp}`, eq. (3.21)). -/
def offDiagOrthToSubClosureCLM (t : ℝ) : H →L[ℂ] H :=
  (offDiagOrthToSubAmbientPMap A hA P₀ hdom t).toFun.extendOfNorm A.domain.subtype

/-- Definitional expansion of `offDiagOrthToSubClosureCLM`. -/
theorem offDiagOrthToSubClosureCLM_def (t : ℝ) :
    offDiagOrthToSubClosureCLM A hA P₀ hdom t =
      (offDiagOrthToSubAmbientPMap A hA P₀ hdom t).toFun.extendOfNorm A.domain.subtype := rfl

/-- On `A.domain`, `offDiagOrthToSubClosureCLM` agrees with `offDiagOrthToSubAmbientPMap`. -/
@[simp]
theorem offDiagOrthToSubClosureCLM_apply_coe
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) (f : A.domain) :
    offDiagOrthToSubClosureCLM A hA P₀ hdom t (f : H) =
      offDiagOrthToSubAmbientPMap A hA P₀ hdom t f := by
  rw [offDiagOrthToSubClosureCLM_def]
  exact LinearMap.extendOfNorm_eq (denseRange_domain_subtype' A hA)
    ⟨commutatorNorm A hA P₀ hdom, norm_offDiagOrthToSubAmbientPMap_apply_le A hA P₀ hdom hcomm t⟩ f

/-- The operator closure `(offDiagOrthToSubAmbientPMap A hA P₀ hdom t).closure` equals
`(offDiagOrthToSubClosureCLM A hA P₀ hdom t).toPMap ⊤` (`\label{VPt}`). -/
theorem closure_offDiagOrthToSubAmbientPMap
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    (offDiagOrthToSubAmbientPMap A hA P₀ hdom t).closure =
      ((offDiagOrthToSubClosureCLM A hA P₀ hdom t : H →ₗ[ℂ] H).toPMap ⊤) :=
  closure_pmap_eq_toPMap_top A hA (offDiagOrthToSubAmbientPMap A hA P₀ hdom t) rfl
    (offDiagOrthToSubClosureCLM A hA P₀ hdom t)
    (offDiagOrthToSubClosureCLM_apply_coe A hA P₀ hdom hcomm t)

/-- **Equation `\eqref{VPt}` (upper-right closure norm, eq. (3.21))**:
for every `t : ℝ`, `‖\overline{P_t H P_tᗮ}‖ = V_{A, P₀}`. -/
theorem opNorm_offDiagOrthToSubClosureCLM
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    ‖offDiagOrthToSubClosureCLM A hA P₀ hdom t‖ = commutatorNorm A hA P₀ hdom := by
  refine le_antisymm ?_ ?_
  · rw [offDiagOrthToSubClosureCLM_def]
    exact LinearMap.opNorm_extendOfNorm_le (denseRange_domain_subtype' A hA)
      (commutatorNorm_nonneg A hA P₀ hdom)
      (norm_offDiagOrthToSubAmbientPMap_apply_le A hA P₀ hdom hcomm t)
  · rw [← sSup_norm_offDiagOrthToSubAmbientPMap_unit_eq_commutatorNorm A hA P₀ hdom hcomm t]
    by_cases hne : ((fun f : A.domain ↦ ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom t f‖) ''
        {f : A.domain | ‖(f : H)‖ = 1}).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨f, hf1, rfl⟩
      have hf1' : ‖(f : H)‖ = 1 := hf1
      dsimp only
      rw [← offDiagOrthToSubClosureCLM_apply_coe A hA P₀ hdom hcomm t f]
      simpa only [hf1', mul_one] using (offDiagOrthToSubClosureCLM A hA P₀ hdom t).le_opNorm (f : H)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact norm_nonneg _

/-- **Time-invariance of `V_{H, P_t}` (`\label{VPt}`, eq. (3.21))**:
at any time `t : ℝ`, the commutator norm for the evolved subspace `P_t = subspacePath A hA P₀ t`
equals `commutatorNorm A hA P₀ hdom`. -/
theorem commutatorNorm_subspacePath (t : ℝ) :
    commutatorNorm A hA (subspacePath A hA P₀ t)
        (fun f hf ↦ by
          rw [starProjection_subspacePath]
          exact projectionPath_mem_domain A hA P₀ hdom t hf) =
      commutatorNorm A hA P₀ hdom := by
  have hdom_t : ∀ f ∈ A.domain, (subspacePath A hA P₀ t).starProjection f ∈ A.domain := by
    intro f hf
    rw [starProjection_subspacePath]
    exact projectionPath_mem_domain A hA P₀ hdom t hf
  rw [commutatorNorm_def, ← sSup_norm_pathCommutatorPMap_unit_eq_commutatorNorm A hA P₀ hdom t]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf1, rfl⟩
    refine ⟨f, hf1, ?_⟩
    rw [pathCommutatorPMap_zero_apply, pathCommutatorPMap_apply]
    have hpf : (⟨(subspacePath A hA P₀ t).starProjection (f : H), hdom_t (f : H) f.2⟩ : A.domain) =
        ⟨projectionPath A hA P₀ t (f : H), projectionPath_mem_domain A hA P₀ hdom t f.2⟩ :=
      Subtype.ext (DFunLike.congr_fun (starProjection_subspacePath A hA P₀ t) (f : H))
    rw [hpf, starProjection_subspacePath]
  · rintro ⟨f, hf1, rfl⟩
    refine ⟨f, hf1, ?_⟩
    rw [pathCommutatorPMap_zero_apply, pathCommutatorPMap_apply]
    have hpf : (⟨(subspacePath A hA P₀ t).starProjection (f : H), hdom_t (f : H) f.2⟩ : A.domain) =
        ⟨projectionPath A hA P₀ t (f : H), projectionPath_mem_domain A hA P₀ hdom t f.2⟩ :=
      Subtype.ext (DFunLike.congr_fun (starProjection_subspacePath A hA P₀ t) (f : H))
    rw [hpf, starProjection_subspacePath]

end BoundedOffDiagClosures

end EvolutionSummaryAndRemarks

/-! ### Section 3: Energy dispersion speed limits (Theorem 3.12, Footnote 3, Remark 3.13) -/

section DispersionSpeedLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Equation `\eqref{VHPbf2}` (eq. (3.39))**:
if `A.domain` is invariant under `P₀.starProjection` and `IsBoundedEnergyDispersion A P₀` holds,
then `[A, P₀]` is bounded on `A.domain` (`IsBoundedCommutator A hA P₀ hdom`) and
`commutatorNorm A hA P₀ hdom ≤ subspaceEnergyDispersion A P₀`. -/
theorem isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) :
    IsBoundedCommutator A hA P₀ hdom ∧
      commutatorNorm A hA P₀ hdom ≤ subspaceEnergyDispersion A P₀ :=
  isBoundedCommutator_and_commutatorNorm_le_of_offDiag_subspace_bound A hA P₀ hdom
    (subspaceEnergyDispersion_nonneg A P₀)
    fun _ hfP ↦ norm_starProjection_orthogonal_apply_le_subspaceEnergyDispersion_mul_norm hdisp hfP

/-- Under domain invariance and `IsBoundedEnergyDispersion A P₀`, `IsBoundedCommutator A hA P₀ hdom`
holds (Remark 3.13, lines 1265–1266). -/
theorem isBoundedCommutator_of_isBoundedEnergyDispersion
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) :
    IsBoundedCommutator A hA P₀ hdom :=
  (isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion
    A hA P₀ hdom hdisp).1

/-- **Inequality `\eqref{VHPbf2}` (eq. (3.39))**:
`commutatorNorm A hA P₀ hdom ≤ subspaceEnergyDispersion A P₀`. -/
theorem commutatorNorm_le_subspaceEnergyDispersion
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) :
    commutatorNorm A hA P₀ hdom ≤ subspaceEnergyDispersion A P₀ :=
  (isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion
    A hA P₀ hdom hdisp).2

/-- **Equation `\eqref{VHPbf1}` (eq. (3.38))**:
under domain invariance and `IsBoundedEnergyDispersion A P₀`, the commutator norm `V_{A, P₀}`
equals `sup_{f ∈ P₀ ∩ Dom(A), ‖f‖ = 1} ‖P₀ᗮ A f‖`. -/
theorem sSup_norm_offDiag_subspace_unit_eq_commutatorNorm_of_dispersion
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) :
    sSup ((fun f : A.domain ↦ ‖P₀ᗮ.starProjection (A f)‖) ''
        {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1}) =
      commutatorNorm A hA P₀ hdom :=
  sSup_norm_offDiag_subspace_unit_eq_commutatorNorm A hA P₀ hdom
    (isBoundedCommutator_of_isBoundedEnergyDispersion A hA P₀ hdom hdisp)

/-- **Theorem 3.12 (`\label{TTtheta}`, `\label{TBoundE}`, eq. (3.33))**:
assume `A : H →ₗ.[ℂ] H` is self-adjoint, `P₀ : Submodule ℂ H` admits an orthogonal projection with
`∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain`, and `IsBoundedEnergyDispersion A P₀` holds. Then
for all `s, t : ℝ`,
`ϑ(subspacePath A hA P₀ s, subspacePath A hA P₀ t) ≤ subspaceEnergyDispersion A P₀ * |t - s|`. -/
theorem maxPrincipalAngle_subspacePath_le_subspaceEnergyDispersion
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) (s t : ℝ) :
    (subspacePath A hA P₀ s).maxPrincipalAngle (subspacePath A hA P₀ t) ≤
      subspaceEnergyDispersion A P₀ * |t - s| := by
  have h := isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion A hA P₀ hdom hdisp
  exact (maxPrincipalAngle_subspacePath_le A hA P₀ hdom h.1 s t).trans
    (mul_le_mul_of_nonneg_right h.2 (abs_nonneg (t - s)))

/-- Under `IsBoundedEnergyDispersion A P₀`, whenever
`subspaceEnergyDispersion A P₀ * |t - s| ≤ π / 2`, the projection gap `‖P_s - P_t‖` satisfies
`‖P_s - P_t‖ ≤ Real.sin (subspaceEnergyDispersion A P₀ * |t - s|)`. -/
theorem opNorm_sub_projectionPath_le_sin_subspaceEnergyDispersion
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) (s t : ℝ)
    (hpi : subspaceEnergyDispersion A P₀ * |t - s| ≤ Real.pi / 2) :
    ‖projectionPath A hA P₀ s - projectionPath A hA P₀ t‖ ≤
      Real.sin (subspaceEnergyDispersion A P₀ * |t - s|) := by
  have hnonneg : 0 ≤ subspaceEnergyDispersion A P₀ * |t - s| :=
    mul_nonneg (subspaceEnergyDispersion_nonneg A P₀) (abs_nonneg (t - s))
  rw [← starProjection_subspacePath, ← starProjection_subspacePath, ← Submodule.projectionGap_def,
    ← Submodule.maxPrincipalAngle_le_iff _ _ ⟨by linarith [Real.pi_pos], hpi⟩]
  exact maxPrincipalAngle_subspacePath_le_subspaceEnergyDispersion A hA P₀ hdom hdisp s t

/-- **Theorem 3.12 (`\label{TtPb1}`, eq. (3.34), inequality form)**:
if `0 < θ`, `0 ≤ T_θ`, and `θ ≤ P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ)`, then
`0 < subspaceEnergyDispersion A P₀` and `θ / subspaceEnergyDispersion A P₀ ≤ T_θ`. -/
theorem div_subspaceEnergyDispersion_le_time_of_le_maxPrincipalAngle
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) {θ T_θ : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T_θ)
    (hθ_reach : θ ≤ P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ)) :
    0 < subspaceEnergyDispersion A P₀ ∧ θ / subspaceEnergyDispersion A P₀ ≤ T_θ := by
  have h := isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion A hA P₀ hdom hdisp
  have hV_pos := commutatorNorm_pos_of_le_maxPrincipalAngle A hA P₀ hdom h.1 hθ hT hθ_reach
  have hΔ_pos : 0 < subspaceEnergyDispersion A P₀ := hV_pos.trans_le h.2
  have hdiv_V :=
    div_commutatorNorm_le_time_of_le_maxPrincipalAngle A hA P₀ hdom h.1 hθ hT hθ_reach
  have hdiv_Δ : θ / subspaceEnergyDispersion A P₀ ≤ θ / commutatorNorm A hA P₀ hdom :=
    div_le_div_of_nonneg_left hθ.le hV_pos h.2
  exact ⟨hΔ_pos, hdiv_Δ.trans hdiv_V⟩

/-- **Theorem 3.12 (`\label{TtPb1}`, eq. (3.34), exact-angle form)**:
if `0 < θ`, `0 ≤ T_θ`, and `P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ) = θ`, then
`0 < subspaceEnergyDispersion A P₀` and `θ / subspaceEnergyDispersion A P₀ ≤ T_θ`. -/
theorem div_subspaceEnergyDispersion_le_time_of_maxPrincipalAngle_eq
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) {θ T_θ : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T_θ)
    (hθ_eq : P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ) = θ) :
    0 < subspaceEnergyDispersion A P₀ ∧ θ / subspaceEnergyDispersion A P₀ ≤ T_θ :=
  div_subspaceEnergyDispersion_le_time_of_le_maxPrincipalAngle
    A hA P₀ hdom hdisp hθ hT hθ_eq.ge

omit [CompleteSpace H] in
/-- **Footnote 3 (`\label{pref2}`, lines 1212–1216) symmetric-operator eigenspace lemma**:
if `A : H →ₗ.[ℂ] H` is symmetric (`A.IsFormalAdjoint A`), `IsBoundedEnergyDispersion A P₀`, and
`subspaceEnergyDispersion A P₀ = 0`, then there exists a single real eigenvalue `E : ℝ` such that
`A f = (E : ℂ) • (f : H)` for every `f : A.domain` with `(f : H) ∈ P₀`. -/
theorem exists_real_eigenvalue_of_subspaceEnergyDispersion_eq_zero
    {A : H →ₗ.[ℂ] H} (hsym : A.IsFormalAdjoint A) {P₀ : Submodule ℂ H}
    (hdisp : IsBoundedEnergyDispersion A P₀) (hΔ0 : subspaceEnergyDispersion A P₀ = 0) :
    ∃ E : ℝ, ∀ f : A.domain, (f : H) ∈ P₀ → A f = (E : ℂ) • (f : H) := by
  have hall := (subspaceEnergyDispersion_eq_zero_iff hdisp).1 hΔ0
  have hreal_ev : ∀ f : A.domain, (f : H) ∈ P₀ → ∃ E : ℝ, A f = (E : ℂ) • (f : H) := by
    intro f hfP
    obtain ⟨c, hc⟩ := hall f hfP
    rcases eq_or_ne (f : H) 0 with hf0 | hf_ne
    · refine ⟨0, ?_⟩
      have hf0' : f = 0 := Subtype.ext hf0
      simp [hf0']
    · have hconj : starRingEnd ℂ c = c := by
        have h1 : ⟪A f, (f : H)⟫_ℂ = starRingEnd ℂ c * ⟪(f : H), (f : H)⟫_ℂ := by
          rw [hc, inner_smul_left]
        have h2 : ⟪(f : H), A f⟫_ℂ = c * ⟪(f : H), (f : H)⟫_ℂ := by
          rw [hc, inner_smul_right]
        have hff : ⟪(f : H), (f : H)⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hf_ne
        exact mul_right_cancel₀ hff (h1.symm.trans ((hsym f f).trans h2))
      obtain ⟨E, hE⟩ := Complex.conj_eq_iff_real.1 hconj
      exact ⟨E, hE ▸ hc⟩
  by_cases hne : ∃ f : A.domain, (f : H) ∈ P₀ ∧ (f : H) ≠ 0
  · obtain ⟨f₀, hf₀P, hf₀_ne⟩ := hne
    obtain ⟨E, hE⟩ := hreal_ev f₀ hf₀P
    refine ⟨E, fun f hfP ↦ ?_⟩
    rcases eq_or_ne (f : H) 0 with hf0 | hf_ne
    · have hf0' : f = 0 := Subtype.ext hf0
      simp [hf0']
    · obtain ⟨E₁, hE₁⟩ := hreal_ev f hfP
      by_cases hdep : ∃ α : ℂ, (f : H) = α • (f₀ : H)
      · obtain ⟨α, hα⟩ := hdep
        have hf_eq : f = α • f₀ := Subtype.ext hα
        have hcoe : ((α • f₀ : A.domain) : H) = α • (f₀ : H) := rfl
        rw [hf_eq, A.map_smul, hE, hcoe, smul_comm, ← hα]
      · have hsumP : ((f + f₀ : A.domain) : H) ∈ P₀ := P₀.add_mem hfP hf₀P
        obtain ⟨E₂, hE₂⟩ := hreal_ev (f + f₀) hsumP
        have hlin :
            ((E₁ : ℂ) - (E₂ : ℂ)) • (f : H) + ((E : ℂ) - (E₂ : ℂ)) • (f₀ : H) = 0 := by
          have hadd : A (f + f₀) = A f + A f₀ := A.map_add f f₀
          have hcoe_add : ((f + f₀ : A.domain) : H) = (f : H) + (f₀ : H) := rfl
          rw [hE₂, hE₁, hE, hcoe_add, smul_add] at hadd
          calc ((E₁ : ℂ) - (E₂ : ℂ)) • (f : H) + ((E : ℂ) - (E₂ : ℂ)) • (f₀ : H)
              = ((E₁ : ℂ) • (f : H) + (E : ℂ) • (f₀ : H)) -
                  ((E₂ : ℂ) • (f : H) + (E₂ : ℂ) • (f₀ : H)) := by
                simp only [sub_smul]; abel
            _ = 0 := sub_eq_zero.mpr hadd.symm
        have hE₁₂ : (E₁ : ℂ) - (E₂ : ℂ) = 0 := by
          by_contra hne12
          refine hdep ⟨-((E₁ : ℂ) - (E₂ : ℂ))⁻¹ * ((E : ℂ) - (E₂ : ℂ)), ?_⟩
          have h1 : ((E₁ : ℂ) - (E₂ : ℂ)) • (f : H) = -(((E : ℂ) - (E₂ : ℂ)) • (f₀ : H)) :=
            eq_neg_of_add_eq_zero_left hlin
          calc (f : H)
              = ((E₁ : ℂ) - (E₂ : ℂ))⁻¹ • (((E₁ : ℂ) - (E₂ : ℂ)) • (f : H)) := by
                rw [inv_smul_smul₀ hne12]
            _ = ((E₁ : ℂ) - (E₂ : ℂ))⁻¹ • (-(((E : ℂ) - (E₂ : ℂ)) • (f₀ : H))) := by rw [h1]
            _ = (-((E₁ : ℂ) - (E₂ : ℂ))⁻¹ * ((E : ℂ) - (E₂ : ℂ))) • (f₀ : H) := by
                simp only [smul_neg, smul_smul, neg_smul, neg_mul]
        have hEE₂ : (E : ℂ) - (E₂ : ℂ) = 0 := by
          rw [hE₁₂, zero_smul, zero_add] at hlin
          exact (smul_eq_zero.1 hlin).resolve_right hf₀_ne
        have hE_eq : (E₁ : ℂ) = (E : ℂ) := by
          rw [sub_eq_zero.1 hE₁₂, sub_eq_zero.1 hEE₂]
        rw [hE₁, hE_eq]
  · push Not at hne
    refine ⟨0, fun f hfP ↦ ?_⟩
    have hf0 : f = 0 := Subtype.ext (hne f hfP)
    simp [hf0]

/-- **Theorem 3.12 Footnote 3 (`\label{pref2}`, lines 1212–1216) full self-adjoint eigenspace
characterization**:
under the hypotheses of Theorem 3.12 (`A` self-adjoint, `P₀` closed with orthogonal projection,
`A.domain` invariant under `P₀.starProjection`, `IsBoundedEnergyDispersion A P₀`) and
`subspaceEnergyDispersion A P₀ = 0`, the entire closed subspace `P₀` lies in `A.domain`
(`P₀ ≤ A.domain`) and is contained in a single real eigenspace of `A`: there exists `E : ℝ`
such that `A ⟨x, hle hx⟩ = (E : ℂ) • x` for every `x ∈ P₀`. (When `P₀ ≠ ⊥`, every nonzero
`x ∈ P₀` witnesses that `E` is a genuine eigenvalue of `A`.) -/
theorem subspace_le_domain_and_exists_real_eigenvalue_of_subspaceEnergyDispersion_eq_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) (hΔ0 : subspaceEnergyDispersion A P₀ = 0) :
    ∃ (hle : P₀ ≤ A.domain) (E : ℝ), ∀ (x : H) (hx : x ∈ P₀), A ⟨x, hle hx⟩ = (E : ℂ) • x := by
  obtain ⟨E, hE⟩ := exists_real_eigenvalue_of_subspaceEnergyDispersion_eq_zero
    hA.isFormalAdjoint hdisp hΔ0
  have hgraph : ∀ x ∈ P₀, (x, (E : ℂ) • x) ∈ (A.graph : Set (H × H)) := by
    intro x hx
    have hx_cl : x ∈ _root_.closure ((P₀ ⊓ A.domain : Submodule ℂ H) : Set H) := by
      have hcl := topologicalClosure_inf_domain_eq hA P₀ hdom
      change x ∈ (P₀ ⊓ A.domain).topologicalClosure
      rwa [hcl]
    let Φ : H → H × H := fun v ↦ (v, (E : ℂ) • v)
    have hΦ : Continuous Φ := continuous_id.prodMk (continuous_const.smul continuous_id)
    have himg : Φ '' ((P₀ ⊓ A.domain : Submodule ℂ H) : Set H) ⊆ (A.graph : Set (H × H)) := by
      rintro _ ⟨v, ⟨hvP, hvD⟩, rfl⟩
      exact (LinearPMap.mem_graph_iff A).2 ⟨⟨v, hvD⟩, rfl, hE ⟨v, hvD⟩ hvP⟩
    have hmem_cl : Φ x ∈ _root_.closure (A.graph : Set (H × H)) :=
      closure_mono himg (image_closure_subset_closure_image hΦ ⟨x, hx_cl, rfl⟩)
    exact hA.isClosed.closure_eq ▸ hmem_cl
  have hle : P₀ ≤ A.domain := fun x hx ↦ A.mem_domain_of_mem_graph (hgraph x hx)
  refine ⟨hle, E, fun x hx ↦ ?_⟩
  rcases (LinearPMap.mem_graph_iff A).1 (hgraph x hx) with ⟨y, hy1, hy2⟩
  have hy : y = ⟨x, hle hx⟩ := Subtype.ext hy1
  rw [← hy, hy2]

/-- **Footnote 3 (`\label{pref2}`) stationarity**:
when `IsBoundedEnergyDispersion A P₀` and `subspaceEnergyDispersion A P₀ = 0`, we have
`commutatorNorm A hA P₀ hdom = 0`, `A.IsReducing P₀`, and `subspacePath A hA P₀ t = P₀`
for all `t`. -/
theorem isReducing_and_stationary_of_subspaceEnergyDispersion_eq_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) (hΔ0 : subspaceEnergyDispersion A P₀ = 0) :
    commutatorNorm A hA P₀ hdom = 0 ∧
      A.IsReducing P₀ ∧
      (∀ t : ℝ, subspacePath A hA P₀ t = P₀) := by
  have h := isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion A hA P₀ hdom hdisp
  have hV0 : commutatorNorm A hA P₀ hdom = 0 :=
    le_antisymm (h.2.trans_eq hΔ0) (commutatorNorm_nonneg A hA P₀ hdom)
  have h0 : ∀ f : A.domain, pathCommutatorPMap A hA P₀ hdom 0 f = 0 :=
    (commutatorNorm_eq_zero_iff_pathCommutatorPMap_zero A hA P₀ hdom h.1).1 hV0
  have hred : A.IsReducing P₀ :=
    (pathCommutatorPMap_zero_eq_zero_iff_isReducing A hA P₀ hdom).1 h0
  exact ⟨hV0, hred, subspacePath_eq_self_of_isReducing A hA P₀ hdom hred⟩

/-- **Footnote 3 (`\label{pref2}`) infinite-time convention `T_θ = ∞`**:
when `IsBoundedEnergyDispersion A P₀` and `subspaceEnergyDispersion A P₀ = 0`, no finite time `T_θ`
can reach any positive angle `0 < θ`. -/
theorem not_exists_maxPrincipalAngle_eq_of_subspaceEnergyDispersion_eq_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
    (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)
    (hdisp : IsBoundedEnergyDispersion A P₀) (hΔ0 : subspaceEnergyDispersion A P₀ = 0)
    {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ T_θ : ℝ, P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ) = θ := by
  have h := isBoundedCommutator_and_commutatorNorm_le_subspaceEnergyDispersion A hA P₀ hdom hdisp
  have hV0 : commutatorNorm A hA P₀ hdom = 0 :=
    le_antisymm (h.2.trans_eq hΔ0) (commutatorNorm_nonneg A hA P₀ hdom)
  exact not_exists_maxPrincipalAngle_eq_of_commutatorNorm_eq_zero A hA P₀ hdom h.1 hV0 hθ

omit [CompleteSpace H] in
/-- For any `ψ₀ : A.domain`, `A.domain` is automatically invariant under the orthogonal projection
onto the one-dimensional subspace `Submodule.span ℂ {(ψ₀ : H)}`. -/
theorem span_singleton_starProjection_mem_domain
    (A : H →ₗ.[ℂ] H) (ψ₀ : A.domain) :
    ∀ f ∈ A.domain, (Submodule.span ℂ {(ψ₀ : H)}).starProjection f ∈ A.domain := by
  intro f _
  rw [Submodule.starProjection_singleton]
  exact A.domain.smul_mem _ ψ₀.2

omit [CompleteSpace H] in
private lemma maxPrincipalAngle_congr {Q₁ Q₂ R₁ R₂ : Submodule ℂ H}
    [Q₁.HasOrthogonalProjection] [Q₂.HasOrthogonalProjection]
    [R₁.HasOrthogonalProjection] [R₂.HasOrthogonalProjection]
    (hQ : Q₁ = Q₂) (hR : R₁ = R₂) :
    Q₁.maxPrincipalAngle R₁ = Q₂.maxPrincipalAngle R₂ := by
  subst hQ hR; rfl

/-- **Remark 3.13 one-dimensional equality in `\eqref{VHPbf2}` (lines 1270–1272)**:
for a one-dimensional subspace `P₀ = Submodule.span ℂ {(ψ₀ : H)}` generated by a unit vector
`ψ₀ : A.domain` (`‖(ψ₀ : H)‖ = 1`),
`commutatorNorm A hA (Submodule.span ℂ {(ψ₀ : H)}) hdom = stateEnergyDispersion A ψ₀`. -/
theorem commutatorNorm_span_singleton_eq_stateEnergyDispersion
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {ψ₀ : A.domain} (hψ₀ : ‖(ψ₀ : H)‖ = 1)
    (hdom : ∀ f ∈ A.domain, (Submodule.span ℂ {(ψ₀ : H)}).starProjection f ∈ A.domain) :
    commutatorNorm A hA (Submodule.span ℂ {(ψ₀ : H)}) hdom = stateEnergyDispersion A ψ₀ := by
  have hdisp := isBoundedEnergyDispersion_span_singleton A hψ₀
  have hV_eq := sSup_norm_offDiag_subspace_unit_eq_commutatorNorm_of_dispersion
    A hA (Submodule.span ℂ {(ψ₀ : H)}) hdom hdisp
  have himg :
      (fun f : A.domain ↦ ‖(Submodule.span ℂ {(ψ₀ : H)})ᗮ.starProjection (A f)‖) ''
        {f : A.domain | (f : H) ∈ Submodule.span ℂ {(ψ₀ : H)} ∧ ‖(f : H)‖ = 1} =
      {stateEnergyDispersion A ψ₀} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, ⟨hfP, hf1⟩, rfl⟩
      exact (norm_starProjection_orthogonal_span_singleton_eq_stateEnergyDispersion
        hψ₀ hfP hf1).1.trans
        (norm_starProjection_orthogonal_span_singleton_eq_stateEnergyDispersion hψ₀ hfP hf1).2
    · rintro rfl
      refine ⟨ψ₀, ⟨Submodule.mem_span_singleton_self (ψ₀ : H), hψ₀⟩, ?_⟩
      exact (norm_starProjection_orthogonal_span_singleton_eq_stateEnergyDispersion
        hψ₀ (Submodule.mem_span_singleton_self (ψ₀ : H)) hψ₀).1
  rw [← hV_eq, himg, csSup_singleton]

/-- **Remark 3.13 pure-state angle evolution bound (`\label{Flem}`)**:
for any self-adjoint operator `A : H →ₗ.[ℂ] H`, any unit vector `ψ₀ : A.domain`
(`‖(ψ₀ : H)‖ = 1`), and any `t : ℝ`,
`Real.arccos ‖⟪(ψ₀ : H), schrodingerUnitary A hA t (ψ₀ : H)⟫_ℂ‖ ≤
  stateEnergyDispersion A ψ₀ * |t|`. -/
theorem fleming_angle_bound_of_span_singleton
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {ψ₀ : A.domain} (hψ₀ : ‖(ψ₀ : H)‖ = 1) (t : ℝ) :
    Real.arccos ‖⟪(ψ₀ : H), schrodingerUnitary A hA t (ψ₀ : H)⟫_ℂ‖ ≤
      stateEnergyDispersion A ψ₀ * |t| := by
  let P₀ : Submodule ℂ H := Submodule.span ℂ {(ψ₀ : H)}
  have hdom := span_singleton_starProjection_mem_domain A ψ₀
  have hdisp := isBoundedEnergyDispersion_span_singleton A hψ₀
  have hangle := maxPrincipalAngle_subspacePath_le_subspaceEnergyDispersion
    A hA P₀ hdom hdisp 0 t
  have hψt : subspacePath A hA P₀ t =
      Submodule.span ℂ {schrodingerUnitary A hA t (ψ₀ : H)} := by
    rw [subspacePath_def]
    dsimp only [P₀]
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hnorm_t : ‖schrodingerUnitary A hA t (ψ₀ : H)‖ = 1 := by
    rw [norm_schrodingerUnitary_apply, hψ₀]
  rw [maxPrincipalAngle_congr (subspacePath_zero A hA P₀) hψt,
    maxPrincipalAngle_span_singleton_eq_arccos hψ₀ hnorm_t,
    subspaceEnergyDispersion_span_singleton A hψ₀, sub_zero] at hangle
  exact hangle

/-- **Fleming quantum speed limit (`\label{Flem}`, eq. (1.7), Remark 3.13)**:
for any unit vector `ψ₀ : A.domain` (`‖(ψ₀ : H)‖ = 1`), if at time `T_θ ≥ 0` the acute angle
`arccos ‖⟪ψ₀, U(T_θ) ψ₀⟫‖` reaches `θ > 0`, then `0 < stateEnergyDispersion A ψ₀` and
`θ / stateEnergyDispersion A ψ₀ ≤ T_θ`. -/
theorem fleming_time_bound_of_span_singleton
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {ψ₀ : A.domain} (hψ₀ : ‖(ψ₀ : H)‖ = 1)
    {θ T_θ : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T_θ)
    (hθ_eq : Real.arccos ‖⟪(ψ₀ : H), schrodingerUnitary A hA T_θ (ψ₀ : H)⟫_ℂ‖ = θ) :
    0 < stateEnergyDispersion A ψ₀ ∧ θ / stateEnergyDispersion A ψ₀ ≤ T_θ := by
  let P₀ : Submodule ℂ H := Submodule.span ℂ {(ψ₀ : H)}
  have hdom := span_singleton_starProjection_mem_domain A ψ₀
  have hdisp := isBoundedEnergyDispersion_span_singleton A hψ₀
  have hψt : subspacePath A hA P₀ T_θ =
      Submodule.span ℂ {schrodingerUnitary A hA T_θ (ψ₀ : H)} := by
    rw [subspacePath_def]
    dsimp only [P₀]
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hnorm_t : ‖schrodingerUnitary A hA T_θ (ψ₀ : H)‖ = 1 := by
    rw [norm_schrodingerUnitary_apply, hψ₀]
  have hang_eq : P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ) = θ := by
    rw [maxPrincipalAngle_congr rfl hψt,
      maxPrincipalAngle_span_singleton_eq_arccos hψ₀ hnorm_t, hθ_eq]
  have hres := div_subspaceEnergyDispersion_le_time_of_maxPrincipalAngle_eq
    A hA P₀ hdom hdisp hθ hT hang_eq
  rwa [subspaceEnergyDispersion_span_singleton A hψ₀] at hres

/-- **Mandelstam--Tamm orthogonalization time inequality (`\label{MT}`, eq. (1.3))**:
if `ψ₀ : A.domain` is a unit vector (`‖(ψ₀ : H)‖ = 1`) and `T_perp ≥ 0` satisfies
`⟪(ψ₀ : H), schrodingerUnitary A hA T_perp (ψ₀ : H)⟫_ℂ = 0`, then
`0 < stateEnergyDispersion A ψ₀` and `(Real.pi / 2) / stateEnergyDispersion A ψ₀ ≤ T_perp`. -/
theorem mandelstam_tamm_orthogonalization_time
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {ψ₀ : A.domain} (hψ₀ : ‖(ψ₀ : H)‖ = 1)
    {T_perp : ℝ} (hT : 0 ≤ T_perp)
    (horth : ⟪(ψ₀ : H), schrodingerUnitary A hA T_perp (ψ₀ : H)⟫_ℂ = 0) :
    0 < stateEnergyDispersion A ψ₀ ∧
      (Real.pi / 2) / stateEnergyDispersion A ψ₀ ≤ T_perp := by
  have harccos : Real.arccos ‖⟪(ψ₀ : H), schrodingerUnitary A hA T_perp (ψ₀ : H)⟫_ℂ‖ =
      Real.pi / 2 := by
    rw [horth, norm_zero, Real.arccos_zero]
  exact fleming_time_bound_of_span_singleton A hA hψ₀
    (by linarith [Real.pi_pos]) hT harccos

end DispersionSpeedLimit

/-! ### Section 3: Bounded self-adjoint spectral-width speed limits (Theorem 3.18) -/

section SpectralWidthSpeedLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 3.18 (`\label{ThFin}`, `\label{FBound}`, eq. (3.45))**:
for any bounded self-adjoint operator `T : H →L[ℂ] H` and any subspace `P₀ : Submodule ℂ H`
admitting an orthogonal projection, the maximal angle along the subspace evolution generated by
`T` satisfies
`ϑ(subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ s,
   subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ t) ≤
  ((spectrumMax T - spectrumMin T) / 2) * |t - s|`
for all `s, t : ℝ`. -/
theorem maxPrincipalAngle_subspacePath_le_spectralWidth
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T) (P₀ : Submodule ℂ H)
    [P₀.HasOrthogonalProjection] (s t : ℝ) :
    (subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ s).maxPrincipalAngle
        (subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ t) ≤
      ((spectrumMax T - spectrumMin T) / 2) * |t - s| := by
  have hdom : ∀ f ∈ (T.toLinearMap.toPMap ⊤).domain,
      P₀.starProjection f ∈ (T.toLinearMap.toPMap ⊤).domain := fun _ _ ↦ trivial
  have hdisp := isBoundedEnergyDispersion_toPMap_top hT P₀
  have hE := subspaceEnergyDispersion_toPMap_top_le hT P₀
  exact (maxPrincipalAngle_subspacePath_le_subspaceEnergyDispersion
    (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ hdom hdisp s t).trans
    (mul_le_mul_of_nonneg_right hE (abs_nonneg (t - s)))

/-- **Theorem 3.18 (`\label{TtPbE}`, eq. (3.46), inequality form)**:
for any bounded self-adjoint operator `T : H →L[ℂ] H` and any subspace `P₀ : Submodule ℂ H`
admitting an orthogonal projection, if `0 < θ`, `0 ≤ T_θ`, and
`θ ≤ P₀.maxPrincipalAngle
  (subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ T_θ)`,
then `0 < spectrumMax T - spectrumMin T` and
`(2 * θ) / (spectrumMax T - spectrumMin T) ≤ T_θ`. -/
theorem div_spectralWidth_le_time_of_le_maxPrincipalAngle
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T) (P₀ : Submodule ℂ H)
    [P₀.HasOrthogonalProjection] {θ T_θ : ℝ} (hθ : 0 < θ) (hT_nonneg : 0 ≤ T_θ)
    (hθ_reach : θ ≤ P₀.maxPrincipalAngle
      (subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ T_θ)) :
    0 < spectrumMax T - spectrumMin T ∧ (2 * θ) / (spectrumMax T - spectrumMin T) ≤ T_θ := by
  have hdom : ∀ f ∈ (T.toLinearMap.toPMap ⊤).domain,
      P₀.starProjection f ∈ (T.toLinearMap.toPMap ⊤).domain := fun _ _ ↦ trivial
  have hdisp := isBoundedEnergyDispersion_toPMap_top hT P₀
  obtain ⟨hΔ_pos, hdiv_Δ⟩ := div_subspaceEnergyDispersion_le_time_of_le_maxPrincipalAngle
    (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ hdom hdisp hθ hT_nonneg hθ_reach
  have hE := subspaceEnergyDispersion_toPMap_top_le hT P₀
  have hhalf_pos : 0 < (spectrumMax T - spectrumMin T) / 2 := hΔ_pos.trans_le hE
  have hwidth_pos : 0 < spectrumMax T - spectrumMin T := by linarith
  have hdiv_w : (2 * θ) / (spectrumMax T - spectrumMin T) ≤
      θ / subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ := by
    have heq : (2 * θ) / (spectrumMax T - spectrumMin T) =
        θ / ((spectrumMax T - spectrumMin T) / 2) := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left hθ.le hΔ_pos hE
  exact ⟨hwidth_pos, hdiv_w.trans hdiv_Δ⟩

/-- **Theorem 3.18 (`\label{TtPbE}`, eq. (3.46), exact-angle form)**:
if `0 < θ`, `0 ≤ T_θ`, and
`P₀.maxPrincipalAngle
  (subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ T_θ) = θ`,
then `0 < spectrumMax T - spectrumMin T` and
`(2 * θ) / (spectrumMax T - spectrumMin T) ≤ T_θ`. -/
theorem div_spectralWidth_le_time_of_maxPrincipalAngle_eq
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T) (P₀ : Submodule ℂ H)
    [P₀.HasOrthogonalProjection] {θ T_θ : ℝ} (hθ : 0 < θ) (hT_nonneg : 0 ≤ T_θ)
    (hθ_eq : P₀.maxPrincipalAngle
      (subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ T_θ) = θ) :
    0 < spectrumMax T - spectrumMin T ∧ (2 * θ) / (spectrumMax T - spectrumMin T) ≤ T_θ :=
  div_spectralWidth_le_time_of_le_maxPrincipalAngle hT P₀ hθ hT_nonneg hθ_eq.ge

/-- **Theorem 3.18 Footnote 4 (`T_θ = ∞` when `E_max(T) - E_min(T) = 0`)**:
on a complete Hilbert space `H`, if `spectrumMax T - spectrumMin T = 0`, then `T` is the
real scalar operator `(spectrumMin T : ℂ) • ContinuousLinearMap.id ℂ H`, the subspace evolution
path `subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ t` is stationary
(`= P₀` for all `t : ℝ`), and no finite time `T_θ` reaches any positive angle `0 < θ`. -/
theorem eq_smul_id_and_stationary_of_spectralWidth_eq_zero
    {T : H →L[ℂ] H} (hT : _root_.IsSelfAdjoint T)
    (hwidth : spectrumMax T - spectrumMin T = 0)
    (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection] :
    T = (spectrumMin T : ℂ) • ContinuousLinearMap.id ℂ H ∧
      (∀ t : ℝ, subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ t = P₀) ∧
      (∀ {θ : ℝ}, 0 < θ →
        ¬ ∃ T_θ : ℝ, P₀.maxPrincipalAngle
          (subspacePath (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ T_θ) = θ) := by
  have hnorm := norm_sub_algebraMap_spectrumMin_add_spectrumMax_div_two hT
  rw [hwidth, zero_div, norm_eq_zero, sub_eq_zero] at hnorm
  have hmid : (spectrumMin T + spectrumMax T) / 2 = spectrumMin T := by linarith
  have hT_eq : T = (spectrumMin T : ℂ) • ContinuousLinearMap.id ℂ H := by
    calc T = algebraMap ℝ (H →L[ℂ] H) ((spectrumMin T + spectrumMax T) / 2) := hnorm
      _ = algebraMap ℝ (H →L[ℂ] H) (spectrumMin T) := by rw [hmid]
      _ = (spectrumMin T : ℂ) • ContinuousLinearMap.id ℂ H := algebraMap_real_eq_smul_id _
  have hdom : ∀ f ∈ (T.toLinearMap.toPMap ⊤).domain,
      P₀.starProjection f ∈ (T.toLinearMap.toPMap ⊤).domain := fun _ _ ↦ trivial
  have hdisp := isBoundedEnergyDispersion_toPMap_top hT P₀
  have hΔ0 : subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ = 0 := by
    refine le_antisymm ?_ (subspaceEnergyDispersion_nonneg _ _)
    simpa [hwidth] using subspaceEnergyDispersion_toPMap_top_le hT P₀
  have hstat := isReducing_and_stationary_of_subspaceEnergyDispersion_eq_zero
    (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ hdom hdisp hΔ0
  refine ⟨hT_eq, hstat.2.2, fun hθ ↦ ?_⟩
  exact not_exists_maxPrincipalAngle_eq_of_subspaceEnergyDispersion_eq_zero
    (T.toLinearMap.toPMap ⊤) (isSelfAdjoint_toPMap_top hT) P₀ hdom hdisp hΔ0 hθ

end SpectralWidthSpeedLimit

end Papers.arxiv_2111_05677

end
