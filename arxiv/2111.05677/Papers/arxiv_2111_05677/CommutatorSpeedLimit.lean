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

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_05677.MaximalAngle
public import Papers.arxiv_2111_05677.ProjectionPath
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Commutator Speed Limits and Reducing Subspaces for Subspace Evolution

Given a (possibly unbounded) self-adjoint operator `A : H →ₗ.[ℂ] H` on a complex Hilbert space `H`
and a closed subspace `P₀ : Submodule ℂ H` admitting an orthogonal projection such that `A.domain`
is invariant under `P₀.starProjection`, this module formalizes the commutator-norm speed bounds
and off-diagonal / reducing-subspace characterizations from Section 3 of Sergio Albeverio and
Alexander K. Motovilov, *Optimal bounds on the speed of subspace evolution* (`arXiv:2111.05677v2`):

1. **Bounded commutator norm `V_{A, P₀}` and bounded closure `\overline{[A, P_t]}`**:
   when `[A, P₀]` is bounded on `A.domain` (`IsBoundedCommutator`), the closure of `[A, P_t]` at
   any time `t : ℝ` is an everywhere-defined bounded linear operator `pathCommutatorClosureCLM`
   on `H` with operator norm equal to `commutatorNorm A hA P₀ hdom`.
2. **Projection-gap speed limit**:
   `‖P_t - P_s‖ ≤ V_{A, P₀} |t - s|` for all `s, t : ℝ`, together with the dense-domain unit-sphere
   supremum identity and Bochner interval-integral representation of `P_t f - P_s f`.
3. **Maximal-angle speed limit via time-subdivision and Brown's triangle inequality**:
   `ϑ(P_s, P_t) ≤ V_{A, P₀} |t - s|` for all `s, t : ℝ`, and the strict improvement
   `‖P_s - P_t‖ ≤ sin (V_{A, P₀} |t - s|) < V_{A, P₀} |t - s|` over the projection-gap bound.
4. **Off-diagonal block norm equalities and reducing-subspace stationarity**:
   `V_{A, P_t} = ‖P_t A P_tᗮ‖ = ‖P_tᗮ A P_t‖ = V_{A, P₀}`, equivalence between `V_{A, P₀} = 0`,
   vanishing off-diagonal part, `A.IsReducing P₀`, and time-stationarity `P_t = P₀` for all
   `t : ℝ`, and stationarity of every spectral subspace `(A.realSpectralPVM hA).proj σ hσ`.
5. **Lower bound on the evolution time `T_θ`**:
   if `ϑ(P₀, P_{T_θ}) = θ` (or `≥ θ`) for `0 < θ ≤ π / 2` and `0 ≤ T_θ`, then `0 < V_{A, P₀}` and
   `θ / V_{A, P₀} ≤ T_θ`.

All declarations live in `namespace Papers.arxiv_2111_05677`.

## Main declarations

* `IsBoundedCommutator`, `isBoundedCommutator_def`,
  `isBoundedCommutator_iff_exists_bound`, `commutatorNorm`,
  `commutatorNorm_def`, `commutatorNorm_nonneg`,
  `norm_pathCommutatorPMap_zero_apply_le`,
  `norm_pathCommutatorPMap_apply_le`,
  `sSup_norm_pathCommutatorPMap_unit_eq_commutatorNorm`.
* `pathCommutatorClosureCLM`, `pathCommutatorClosureCLM_apply_coe`,
  `isClosable_pathCommutatorPMap`, `closure_pathCommutatorPMap`,
  `pathCommutatorClosureCLM_eq_unitary_conj`,
  `opNorm_pathCommutatorClosureCLM`.
* `opNorm_sub_projectionPath_eq_sSup_unit`,
  `opNorm_sub_projectionPath_eq_sSup_domain_unit`,
  `intervalIntegrable_deriv_projectionPath_apply`,
  `intervalIntegral_deriv_projectionPath_apply`,
  `norm_sub_projectionPath_apply_le`,
  `opNorm_sub_projectionPath_le`,
  `projectionGap_subspacePath_le`.
* `subdivisionTime`, `subdivisionTime_zero`,
  `subdivisionTime_self`, `abs_subdivisionTime_sub`,
  `maxPrincipalAngle_subspacePath_le_sum_subdivision`,
  `maxPrincipalAngle_subspacePath_le_mul_arcsin`,
  `maxPrincipalAngle_subspacePath_le`,
  `opNorm_sub_projectionPath_le_sin`,
  `projectionGap_subspacePath_lt_commutatorNorm_mul_abs_sub`.
* `offDiagSubToOrthAmbientPMap`, `offDiagOrthToSubAmbientPMap`,
  `offDiagSubToOrthAmbientPMap_zero_apply`,
  `offDiagOrthToSubAmbientPMap_zero_apply`,
  `pathCommutatorPMap_zero_eq_offDiag`,
  `pathCommutatorPMap_zero_apply_of_mem`,
  `pathCommutatorPMap_zero_apply_of_mem_orthogonal`,
  `norm_pathCommutatorPMap_sq_eq_add_offDiag_sq`,
  `sSup_norm_offDiagSubToOrthAmbientPMap_unit_eq_commutatorNorm`,
  `sSup_norm_offDiagOrthToSubAmbientPMap_unit_eq_commutatorNorm`,
  `sSup_norm_offDiag_subspace_unit_eq_commutatorNorm`,
  `commutatorNorm_eq_zero_iff_pathCommutatorPMap_zero`,
  `pathCommutatorPMap_zero_eq_zero_iff_isReducing`,
  `isReducing_iff_offDiagPartPMap_eq_zero`,
  `projectionPath_eq_starProjection_of_isReducing`,
  `subspacePath_eq_self_of_isReducing`,
  `isReducing_iff_forall_projectionPath_eq`,
  `isReducing_iff_forall_subspacePath_eq`,
  `instHasOrthogonalProjectionRangeRealSpectralPVMProj`,
  `starProjection_range_realSpectralPVM_proj`,
  `projectionPath_range_realSpectralPVM_proj`,
  `subspacePath_range_realSpectralPVM_proj`.
* `maxPrincipalAngle_subspacePath_zero_left`,
  `commutatorNorm_mul_time_ge_of_le_maxPrincipalAngle`,
  `commutatorNorm_pos_of_le_maxPrincipalAngle`,
  `div_commutatorNorm_le_time_of_le_maxPrincipalAngle`,
  `div_commutatorNorm_le_time_of_maxPrincipalAngle_eq`,
  `not_exists_maxPrincipalAngle_eq_of_commutatorNorm_eq_zero`.

## Source correspondence

Cites `main.tex` (`\label{SBounds}`, `arXiv:2111.05677v2`):
* `\label{Lnaive}`, `\label{VHPdef}`, `\label{HPV}`, `\label{MBound}`, `\label{PPnorm}`,
  `\label{PPnorm1}`, `\label{PPnorm2}` (Lemma 3.1, eqs. (3.2)–(3.7), lines 842–909):
  `IsBoundedCommutator`, `commutatorNorm`,
  `pathCommutatorClosureCLM`, `closure_pathCommutatorPMap`,
  `opNorm_pathCommutatorClosureCLM`,
  `opNorm_sub_projectionPath_eq_sSup_domain_unit`,
  `intervalIntegral_deriv_projectionPath_apply`,
  `norm_sub_projectionPath_apply_le`,
  `opNorm_sub_projectionPath_le`, `projectionGap_subspacePath_le`.
* `\label{Th2}`, `\label{TBound}`, `\label{tauj}`, `\label{tQbound}`, `\label{taun}`,
  `\label{tQbound2}` (Theorem 3.6, eqs. (3.16)–(3.20), lines 1024–1069):
  `subdivisionTime`, `abs_subdivisionTime_sub`,
  `maxPrincipalAngle_subspacePath_le_sum_subdivision`,
  `maxPrincipalAngle_subspacePath_le_mul_arcsin`,
  `maxPrincipalAngle_subspacePath_le`.
* `\label{Rem-on-naive}` (Remark 3.7, lines 1071–1075):
  `opNorm_sub_projectionPath_le_sin`,
  `projectionGap_subspacePath_lt_commutatorNorm_mul_abs_sub`.
* `\label{RVHPp}`, `\label{VPt}`, `\label{VHP}` (Remark 3.8, eqs. (3.21)–(3.22), lines 1077–1099):
  `sSup_norm_offDiagSubToOrthAmbientPMap_unit_eq_commutatorNorm`,
  `sSup_norm_offDiagOrthToSubAmbientPMap_unit_eq_commutatorNorm`,
  `sSup_norm_offDiag_subspace_unit_eq_commutatorNorm`,
  `commutatorNorm_eq_zero_iff_pathCommutatorPMap_zero`,
  `pathCommutatorPMap_zero_eq_zero_iff_isReducing`,
  `isReducing_iff_offDiagPartPMap_eq_zero`,
  `subspacePath_eq_self_of_isReducing`,
  `isReducing_iff_forall_subspacePath_eq`,
  `subspacePath_range_realSpectralPVM_proj`.
* `\label{Cor1}`, `\label{TtP}`, `\label{TtPb}`, `\label{pref1}` (Corollary 3.9, eqs. (3.23)–(3.24),
  lines 1102–1118):
  `commutatorNorm_mul_time_ge_of_le_maxPrincipalAngle`,
  `commutatorNorm_pos_of_le_maxPrincipalAngle`,
  `div_commutatorNorm_le_time_of_le_maxPrincipalAngle`,
  `div_commutatorNorm_le_time_of_maxPrincipalAngle_eq`,
  `not_exists_maxPrincipalAngle_eq_of_commutatorNorm_eq_zero`.

-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace Papers.arxiv_2111_05677

open LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Bounded commutator norm $V_{H, P_0}$ and dense-domain unit spheres -/

section CommutatorNorm

variable (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
  (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)

include hA hdom in
/-- If `P₀ ≠ ⊥` and `A` is self-adjoint with domain invariant under `P₀.starProjection`, then
`P₀ ⊓ A.domain` contains a unit vector. -/
theorem exists_mem_inf_domain_norm_eq_one (hP₀ : P₀ ≠ ⊥) :
    ∃ f : A.domain, (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1 := by
  have hne : P₀ ⊓ A.domain ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₀
    have hcl := congrArg SetLike.coe (topologicalClosure_inf_domain_eq hA P₀ hdom)
    rw [hbot, Submodule.topologicalClosure_coe, Submodule.bot_coe, closure_singleton] at hcl
    have hx_mem : x ∈ ({0} : Set H) := hcl.symm ▸ hxP
    exact hx0 (Set.mem_singleton_iff.1 hx_mem)
  obtain ⟨v, ⟨hvP, hvD⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨⟨(‖v‖⁻¹ : ℂ) • v, A.domain.smul_mem _ hvD⟩, P₀.smul_mem _ hvP, ?_⟩
  exact norm_smul_inv_norm hv0

include hA in
/-- In a nontrivial Hilbert space `H`, the domain of a self-adjoint operator `A` contains a unit
vector. -/
theorem exists_mem_domain_norm_eq_one [Nontrivial H] :
    ∃ f : A.domain, ‖(f : H)‖ = 1 := by
  have hne : A.domain ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hcl := hA.dense_domain.closure_eq
    rw [hbot, Submodule.bot_coe, closure_singleton] at hcl
    have hx0 : x ∈ ({0} : Set H) := hcl ▸ Set.mem_univ x
    exact hx (Set.mem_singleton_iff.1 hx0)
  obtain ⟨v, hvD, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨⟨(‖v‖⁻¹ : ℂ) • v, A.domain.smul_mem _ hvD⟩, norm_smul_inv_norm hv0⟩

/-- The commutator `[A, P₀]` on `A.domain` is bounded if the set of norms `‖[A, P₀] f‖` over unit
vectors `f ∈ A.domain` is bounded above. -/
def IsBoundedCommutator : Prop :=
  BddAbove ((fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom 0 f‖) ''
    {f : A.domain | ‖(f : H)‖ = 1})

theorem isBoundedCommutator_def :
    IsBoundedCommutator A hA P₀ hdom ↔
      BddAbove ((fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom 0 f‖) ''
        {f : A.domain | ‖(f : H)‖ = 1}) := Iff.rfl

/-- The commutator norm `V_{A, P₀} = sup_{f ∈ A.domain, ‖f‖ = 1} ‖A P₀ f - P₀ A f‖`. -/
def commutatorNorm : ℝ :=
  sSup ((fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom 0 f‖) ''
    {f : A.domain | ‖(f : H)‖ = 1})

theorem commutatorNorm_def :
    commutatorNorm A hA P₀ hdom =
      sSup ((fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom 0 f‖) ''
        {f : A.domain | ‖(f : H)‖ = 1}) := rfl

/-- The commutator norm `V_{A, P₀}` is nonnegative. -/
theorem commutatorNorm_nonneg : 0 ≤ commutatorNorm A hA P₀ hdom := by
  rw [commutatorNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨f, -, rfl⟩
  exact norm_nonneg _

/-- For any unit vector `f ∈ A.domain` (`‖(f : H)‖ = 1`), if `[A, P₀]` is bounded, then
`‖[A, P₀] f‖ ≤ commutatorNorm A hA P₀ hdom`. -/
theorem norm_pathCommutatorPMap_zero_le_of_norm_eq_one
    (hcomm : IsBoundedCommutator A hA P₀ hdom) {f : A.domain} (hf : ‖(f : H)‖ = 1) :
    ‖pathCommutatorPMap A hA P₀ hdom 0 f‖ ≤ commutatorNorm A hA P₀ hdom :=
  le_csSup hcomm ⟨f, hf, rfl⟩

/-- Pointwise bound `‖[A, P₀] f‖ ≤ commutatorNorm A hA P₀ hdom * ‖f‖` for every `f ∈ A.domain`. -/
theorem norm_pathCommutatorPMap_zero_apply_le
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (f : A.domain) :
    ‖pathCommutatorPMap A hA P₀ hdom 0 f‖ ≤ commutatorNorm A hA P₀ hdom * ‖(f : H)‖ := by
  rcases eq_or_ne (f : H) 0 with h0 | hne
  · have hmap0 : pathCommutatorPMap A hA P₀ hdom 0 f = 0 := by
      have hf0 : (f : (pathCommutatorPMap A hA P₀ hdom 0).domain) = 0 := Subtype.ext h0
      rw [hf0]
      exact (pathCommutatorPMap A hA P₀ hdom 0).map_zero
    rw [hmap0, h0, norm_zero, mul_zero]
  · have hpos : 0 < ‖(f : H)‖ := norm_pos_iff.mpr hne
    let u : A.domain := ⟨(‖(f : H)‖⁻¹ : ℂ) • (f : H), A.domain.smul_mem _ f.2⟩
    have hu1 : ‖(u : H)‖ = 1 := norm_smul_inv_norm hne
    have hmap : ‖pathCommutatorPMap A hA P₀ hdom 0 u‖ =
        ‖(f : H)‖⁻¹ * ‖pathCommutatorPMap A hA P₀ hdom 0 f‖ := by
      have h1 : pathCommutatorPMap A hA P₀ hdom 0 u =
          (‖(f : H)‖⁻¹ : ℂ) • pathCommutatorPMap A hA P₀ hdom 0 f :=
        (pathCommutatorPMap A hA P₀ hdom 0).toFun.map_smul (‖(f : H)‖⁻¹ : ℂ) f
      rw [h1, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hle := norm_pathCommutatorPMap_zero_le_of_norm_eq_one A hA P₀ hdom hcomm hu1
    rw [hmap, inv_mul_le_iff₀ hpos, mul_comm] at hle
    exact hle

/-- If `‖[A, P₀] f‖ ≤ C * ‖f‖` for all `f ∈ A.domain` with `0 ≤ C`, then `[A, P₀]` is bounded and
`commutatorNorm A hA P₀ hdom ≤ C`. -/
theorem isBoundedCommutator_and_commutatorNorm_le_of_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : A.domain, ‖pathCommutatorPMap A hA P₀ hdom 0 f‖ ≤ C * ‖(f : H)‖) :
    IsBoundedCommutator A hA P₀ hdom ∧ commutatorNorm A hA P₀ hdom ≤ C := by
  have hbdd : IsBoundedCommutator A hA P₀ hdom := by
    refine ⟨C, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖(f : H)‖ = 1 := hf
    simpa only [hf1, mul_one] using h f
  refine ⟨hbdd, ?_⟩
  rw [commutatorNorm_def]
  by_cases hne : ((fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom 0 f‖) ''
      {f : A.domain | ‖(f : H)‖ = 1}).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖(f : H)‖ = 1 := hf
    simpa only [hf1, mul_one] using h f
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact hC

/-- Characterization of `IsBoundedCommutator` by existence of a uniform linear norm bound on
`A.domain`. -/
theorem isBoundedCommutator_iff_exists_bound :
    IsBoundedCommutator A hA P₀ hdom ↔
      ∃ C ≥ 0, ∀ f : A.domain, ‖pathCommutatorPMap A hA P₀ hdom 0 f‖ ≤ C * ‖(f : H)‖ := by
  refine ⟨fun hcomm ↦ ⟨commutatorNorm A hA P₀ hdom, commutatorNorm_nonneg A hA P₀ hdom,
    norm_pathCommutatorPMap_zero_apply_le A hA P₀ hdom hcomm⟩, ?_⟩
  rintro ⟨C, hC, h⟩
  exact (isBoundedCommutator_and_commutatorNorm_le_of_bound A hA P₀ hdom hC h).1

/-- Pointwise bound `‖[A, P_t] f‖ ≤ commutatorNorm A hA P₀ hdom * ‖f‖` at any time `t : ℝ` and for
every `f ∈ A.domain`. -/
theorem norm_pathCommutatorPMap_apply_le
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) (f : A.domain) :
    ‖pathCommutatorPMap A hA P₀ hdom t f‖ ≤ commutatorNorm A hA P₀ hdom * ‖(f : H)‖ := by
  rw [pathCommutatorPMap_apply_eq_unitary_conj A hA P₀ hdom t f,
    norm_schrodingerUnitary_apply]
  have hle := norm_pathCommutatorPMap_zero_apply_le A hA P₀ hdom hcomm
    ⟨schrodingerUnitary A hA (-t) (f : H),
      (schrodingerUnitary_mem_domain_iff A hA (-t) (f : H)).2 f.2⟩
  simpa only [norm_schrodingerUnitary_apply] using hle

/-- At every time `t : ℝ`, the unit-sphere image of `‖[A, P_t] f‖` on `A.domain` coincides with its
value at `t = 0`. -/
theorem image_norm_pathCommutatorPMap_unit_eq (t : ℝ) :
    (fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom t f‖) ''
      {f : A.domain | ‖(f : H)‖ = 1} =
    (fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom 0 f‖) ''
      {f : A.domain | ‖(f : H)‖ = 1} := by
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf1, rfl⟩
    refine ⟨⟨schrodingerUnitary A hA (-t) (f : H),
      (schrodingerUnitary_mem_domain_iff A hA (-t) (f : H)).2 f.2⟩, ?_, ?_⟩
    · rw [norm_schrodingerUnitary_apply]; exact hf1
    · rw [pathCommutatorPMap_apply_eq_unitary_conj A hA P₀ hdom t f,
        norm_schrodingerUnitary_apply]
  · rintro ⟨g, hg1, rfl⟩
    refine ⟨⟨schrodingerUnitary A hA t (g : H),
      (schrodingerUnitary_mem_domain_iff A hA t (g : H)).2 g.2⟩, ?_, ?_⟩
    · rw [norm_schrodingerUnitary_apply]; exact hg1
    · rw [pathCommutatorPMap_apply_eq_unitary_conj A hA P₀ hdom t,
        norm_schrodingerUnitary_apply]
      congr 2
      exact Subtype.ext (schrodingerUnitary_neg_apply_apply A hA t (g : H))

/-- At every time `t : ℝ`, the supremum of `‖[A, P_t] f‖` over unit vectors `f ∈ A.domain` equals
`commutatorNorm A hA P₀ hdom`. -/
theorem sSup_norm_pathCommutatorPMap_unit_eq_commutatorNorm (t : ℝ) :
    sSup ((fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom t f‖) ''
      {f : A.domain | ‖(f : H)‖ = 1}) = commutatorNorm A hA P₀ hdom := by
  rw [image_norm_pathCommutatorPMap_unit_eq, commutatorNorm_def]

end CommutatorNorm

/-! ### Bounded closure $\overline{[H, P_t]}$ on the whole Hilbert space -/

section CommutatorClosure

variable (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
  (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)

/-- The bounded continuous linear operator on the whole Hilbert space `H` obtained as the
continuous extension of `[A, P_t]` from the dense domain `A.domain`. -/
def pathCommutatorClosureCLM (t : ℝ) : H →L[ℂ] H :=
  (pathCommutatorPMap A hA P₀ hdom t).toFun.extendOfNorm A.domain.subtype

theorem pathCommutatorClosureCLM_def (t : ℝ) :
    pathCommutatorClosureCLM A hA P₀ hdom t =
      (pathCommutatorPMap A hA P₀ hdom t).toFun.extendOfNorm A.domain.subtype := rfl

include hA in
private lemma denseRange_domain_subtype : DenseRange (A.domain.subtype : A.domain → H) := by
  rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq]
  exact hA.dense_domain

/-- On `A.domain`, `pathCommutatorClosureCLM` agrees with `pathCommutatorPMap`. -/
@[simp]
theorem pathCommutatorClosureCLM_apply_coe
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) (f : A.domain) :
    pathCommutatorClosureCLM A hA P₀ hdom t (f : H) = pathCommutatorPMap A hA P₀ hdom t f := by
  rw [pathCommutatorClosureCLM_def]
  exact LinearMap.extendOfNorm_eq (denseRange_domain_subtype A hA)
    ⟨commutatorNorm A hA P₀ hdom, norm_pathCommutatorPMap_apply_le A hA P₀ hdom hcomm t⟩ f

/-- When `[A, P₀]` is bounded on `A.domain`, the commutator `[A, P_t]` is closable at every time
`t : ℝ`. -/
theorem isClosable_pathCommutatorPMap
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    (pathCommutatorPMap A hA P₀ hdom t).IsClosable := by
  set T := pathCommutatorClosureCLM A hA P₀ hdom t
  refine isClosable_iff_exists_closed_extension.2 ⟨(T : H →ₗ[ℂ] H).toPMap ⊤, ?_, ?_⟩
  · have hgraph : (((T : H →ₗ[ℂ] H).toPMap ⊤).graph : Set (H × H)) =
        {p : H × H | T p.1 = p.2} := by
      ext ⟨x, y⟩
      simp [LinearPMap.mem_graph_iff]
    rw [LinearPMap.IsClosed, hgraph]
    exact isClosed_eq (T.continuous.comp continuous_fst) continuous_snd
  · refine ⟨fun _ _ ↦ trivial, fun x y hxy ↦ ?_⟩
    exact (pathCommutatorClosureCLM_apply_coe A hA P₀ hdom hcomm t x).symm.trans (congrArg T hxy)

/-- The operator closure `(pathCommutatorPMap A hA P₀ hdom t).closure` of `[A, P_t]` is the
everywhere-defined bounded operator `(pathCommutatorClosureCLM A hA P₀ hdom t).toPMap ⊤`. -/
theorem closure_pathCommutatorPMap
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    (pathCommutatorPMap A hA P₀ hdom t).closure =
      ((pathCommutatorClosureCLM A hA P₀ hdom t : H →ₗ[ℂ] H).toPMap ⊤) := by
  set L := pathCommutatorPMap A hA P₀ hdom t
  set T := pathCommutatorClosureCLM A hA P₀ hdom t
  have hTcl : ((T : H →ₗ[ℂ] H).toPMap ⊤).IsClosed := by
    have hgraph : (((T : H →ₗ[ℂ] H).toPMap ⊤).graph : Set (H × H)) =
        {p : H × H | T p.1 = p.2} := by
      ext ⟨x, y⟩
      simp [LinearPMap.mem_graph_iff]
    rw [LinearPMap.IsClosed, hgraph]
    exact isClosed_eq (T.continuous.comp continuous_fst) continuous_snd
  have hLT : L ≤ (T : H →ₗ[ℂ] H).toPMap ⊤ :=
    ⟨fun _ _ ↦ trivial, fun x y hxy ↦
      (pathCommutatorClosureCLM_apply_coe A hA P₀ hdom hcomm t x).symm.trans (congrArg T hxy)⟩
  have hcl_isClosable := isClosable_pathCommutatorPMap A hA P₀ hdom hcomm t
  have hle : L.closure ≤ (T : H →ₗ[ℂ] H).toPMap ⊤ := by
    refine le_of_le_graph ?_
    rw [← hcl_isClosable.graph_closure_eq_closure_graph]
    exact L.graph.topologicalClosure_minimal (le_graph_of_le hLT) hTcl
  refine eq_of_le_of_domain_eq hle (le_antisymm (fun _ _ ↦ trivial) fun x _ ↦ ?_)
  let Φ : H → H × H := fun u ↦ (u, T u)
  have hΦ : Continuous Φ := continuous_id.prodMk T.continuous
  have himg : Φ '' (A.domain : Set H) ⊆ (L.graph : Set (H × H)) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨⟨u, hu⟩, rfl, (pathCommutatorClosureCLM_apply_coe A hA P₀ hdom hcomm t ⟨u, hu⟩).symm⟩
  have hx_mem : (x, T x) ∈ (L.closure.graph : Set (H × H)) := by
    rw [← hcl_isClosable.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    have hx_cl : Φ x ∈ Φ '' _root_.closure (A.domain : Set H) :=
      ⟨x, hA.dense_domain.closure_eq.symm ▸ Set.mem_univ x, rfl⟩
    exact closure_mono himg (image_closure_subset_closure_image hΦ hx_cl)
  exact L.closure.mem_domain_of_mem_graph hx_mem

/-- At every time `t : ℝ`, the bounded closure `\overline{[A, P_t]}` is unitarily conjugate to
`\overline{[A, P₀]}` via `schrodingerUnitary A hA t`. -/
theorem pathCommutatorClosureCLM_eq_unitary_conj
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    pathCommutatorClosureCLM A hA P₀ hdom t =
      (schrodingerUnitary A hA t).comp
        ((pathCommutatorClosureCLM A hA P₀ hdom 0).comp (schrodingerUnitary A hA (-t))) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine (denseRange_domain_subtype A hA).induction
    (fun y ⟨f, hf⟩ ↦ ?_)
    (isClosed_eq (pathCommutatorClosureCLM A hA P₀ hdom t).continuous
      ((schrodingerUnitary A hA t).comp
        ((pathCommutatorClosureCLM A hA P₀ hdom 0).comp (schrodingerUnitary A hA (-t)))).continuous)
    x
  subst hf
  change pathCommutatorClosureCLM A hA P₀ hdom t (f : H) =
    schrodingerUnitary A hA t
      (pathCommutatorClosureCLM A hA P₀ hdom 0 (schrodingerUnitary A hA (-t) (f : H)))
  rw [pathCommutatorClosureCLM_apply_coe A hA P₀ hdom hcomm t f,
    pathCommutatorPMap_apply_eq_unitary_conj A hA P₀ hdom t f]
  congr 1
  exact (pathCommutatorClosureCLM_apply_coe A hA P₀ hdom hcomm 0
    ⟨schrodingerUnitary A hA (-t) (f : H),
      (schrodingerUnitary_mem_domain_iff A hA (-t) (f : H)).2 f.2⟩).symm

/-- For every `t : ℝ`, the operator norm of the bounded closure `\overline{[A, P_t]}` equals
`commutatorNorm A hA P₀ hdom` (`V_{A, P₀}`). -/
theorem opNorm_pathCommutatorClosureCLM
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    ‖pathCommutatorClosureCLM A hA P₀ hdom t‖ = commutatorNorm A hA P₀ hdom := by
  refine le_antisymm ?_ ?_
  · rw [pathCommutatorClosureCLM_def]
    exact LinearMap.opNorm_extendOfNorm_le (denseRange_domain_subtype A hA)
      (commutatorNorm_nonneg A hA P₀ hdom)
      (norm_pathCommutatorPMap_apply_le A hA P₀ hdom hcomm t)
  · rw [← sSup_norm_pathCommutatorPMap_unit_eq_commutatorNorm A hA P₀ hdom t]
    by_cases hne : ((fun f : A.domain ↦ ‖pathCommutatorPMap A hA P₀ hdom t f‖) ''
        {f : A.domain | ‖(f : H)‖ = 1}).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨f, hf1, rfl⟩
      have hf1' : ‖(f : H)‖ = 1 := hf1
      dsimp only
      rw [← pathCommutatorClosureCLM_apply_coe A hA P₀ hdom hcomm t f]
      simpa only [hf1', mul_one] using (pathCommutatorClosureCLM A hA P₀ hdom t).le_opNorm (f : H)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact norm_nonneg _

end CommutatorClosure

/-! ### Projection-gap speed limit (Lemma 3.1) -/

section NaiveSpeedLimit

variable (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]

include hA in
/-- For any bounded linear operator `T : H →L[ℂ] H` on a nontrivial Hilbert space `H` and a
self-adjoint operator `A : H →ₗ.[ℂ] H` (whose domain is dense in `H`), the operator norm `‖T‖`
equals the supremum of `‖T f‖` over unit vectors in `H` and over unit vectors in `A.domain`. -/
theorem opNorm_eq_sSup_unit_and_domain_unit [Nontrivial H] (T : H →L[ℂ] H) :
    ‖T‖ = sSup ((fun f : H ↦ ‖T f‖) '' {f : H | ‖f‖ = 1}) ∧
      ‖T‖ = sSup ((fun f : A.domain ↦ ‖T (f : H)‖) '' {f : A.domain | ‖(f : H)‖ = 1}) := by
  obtain ⟨f₀, hf₀⟩ := exists_mem_domain_norm_eq_one A hA
  have hS_ne : ({f : H | ‖f‖ = 1}).Nonempty := ⟨(f₀ : H), hf₀⟩
  have hD_ne : ({f : A.domain | ‖(f : H)‖ = 1}).Nonempty := ⟨f₀, hf₀⟩
  have hS_bdd : BddAbove ((fun f : H ↦ ‖T f‖) '' {f : H | ‖f‖ = 1}) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨f, hf1, rfl⟩
    have hf1' : ‖f‖ = 1 := hf1
    simpa only [hf1', mul_one] using T.le_opNorm f
  have hD_bdd : BddAbove ((fun f : A.domain ↦ ‖T (f : H)‖) '' {f : A.domain | ‖(f : H)‖ = 1}) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨f, hf1, rfl⟩
    have hf1' : ‖(f : H)‖ = 1 := hf1
    simpa only [hf1', mul_one] using T.le_opNorm (f : H)
  have hD_le_S :
      sSup ((fun f : A.domain ↦ ‖T (f : H)‖) '' {f : A.domain | ‖(f : H)‖ = 1}) ≤
        sSup ((fun f : H ↦ ‖T f‖) '' {f : H | ‖f‖ = 1}) := by
    refine csSup_le (hD_ne.image _) ?_
    rintro _ ⟨f, hf1, rfl⟩
    exact le_csSup hS_bdd ⟨(f : H), hf1, rfl⟩
  have hS_le_T : sSup ((fun f : H ↦ ‖T f‖) '' {f : H | ‖f‖ = 1}) ≤ ‖T‖ := by
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨f, hf1, rfl⟩
    have hf1' : ‖f‖ = 1 := hf1
    simpa only [hf1', mul_one] using T.le_opNorm f
  have hT_le_D : ‖T‖ ≤
      sSup ((fun f : A.domain ↦ ‖T (f : H)‖) '' {f : A.domain | ‖(f : H)‖ = 1}) := by
    set M := sSup ((fun f : A.domain ↦ ‖T (f : H)‖) '' {f : A.domain | ‖(f : H)‖ = 1})
    have hM_nonneg : 0 ≤ M :=
      (norm_nonneg (T (f₀ : H))).trans (le_csSup hD_bdd ⟨f₀, hf₀, rfl⟩)
    have hdom_bound : ∀ f : A.domain, ‖T (f : H)‖ ≤ M * ‖(f : H)‖ := fun f ↦ by
      rcases eq_or_ne (f : H) 0 with h0 | hne
      · simp [h0]
      · have hpos : 0 < ‖(f : H)‖ := norm_pos_iff.mpr hne
        let u : A.domain := ⟨(‖(f : H)‖⁻¹ : ℂ) • (f : H), A.domain.smul_mem _ f.2⟩
        have hu1 : ‖(u : H)‖ = 1 := norm_smul_inv_norm hne
        have hle : ‖T (u : H)‖ ≤ M := le_csSup hD_bdd ⟨u, hu1, rfl⟩
        have hTu : ‖T (u : H)‖ = ‖(f : H)‖⁻¹ * ‖T (f : H)‖ := by
          simp only [u, ContinuousLinearMap.map_smul, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hpos.le]
        rw [hTu, inv_mul_le_iff₀ hpos, mul_comm] at hle
        exact hle
    refine T.opNorm_le_bound hM_nonneg fun x ↦ ?_
    exact (denseRange_domain_subtype A hA).induction
      (fun y ⟨f, hf⟩ ↦ by subst hf; exact hdom_bound f)
      (isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm)) x
  exact ⟨le_antisymm (hT_le_D.trans hD_le_S) hS_le_T,
    le_antisymm hT_le_D (hD_le_S.trans hS_le_T)⟩

/-- The operator norm `‖P_t - P_s‖` equals the supremum of `‖P_t f - P_s f‖` over unit vectors in
`H`. -/
theorem opNorm_sub_projectionPath_eq_sSup_unit [Nontrivial H] (t s : ℝ) :
    ‖projectionPath A hA P₀ t - projectionPath A hA P₀ s‖ =
      sSup ((fun f : H ↦ ‖projectionPath A hA P₀ t f - projectionPath A hA P₀ s f‖) ''
        {f : H | ‖f‖ = 1}) :=
  (opNorm_eq_sSup_unit_and_domain_unit A hA
    (projectionPath A hA P₀ t - projectionPath A hA P₀ s)).1

/-- By density of `A.domain` in `H`, `‖P_t - P_s‖` equals the supremum of `‖P_t f - P_s f‖` over
unit vectors `f ∈ A.domain`. -/
theorem opNorm_sub_projectionPath_eq_sSup_domain_unit [Nontrivial H] (t s : ℝ) :
    ‖projectionPath A hA P₀ t - projectionPath A hA P₀ s‖ =
      sSup ((fun f : A.domain ↦
        ‖projectionPath A hA P₀ t (f : H) - projectionPath A hA P₀ s (f : H)‖) ''
        {f : A.domain | ‖(f : H)‖ = 1}) :=
  (opNorm_eq_sSup_unit_and_domain_unit A hA
    (projectionPath A hA P₀ t - projectionPath A hA P₀ s)).2

variable (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)

include hdom in
/-- For every `f ∈ A.domain`, the strong derivative `τ ↦ deriv (fun u ↦ P_u f) τ` is continuous on
`ℝ`. -/
@[fun_prop]
theorem continuous_deriv_projectionPath_apply (f : A.domain) :
    Continuous fun τ : ℝ ↦ deriv (fun u : ℝ ↦ projectionPath A hA P₀ u (f : H)) τ := by
  have hfun : (fun τ : ℝ ↦ deriv (fun u : ℝ ↦ projectionPath A hA P₀ u (f : H)) τ) =
      fun τ : ℝ ↦ (-Complex.I) • pathCommutatorPMap A hA P₀ hdom τ f := by
    funext τ
    exact deriv_projectionPath_apply A hA P₀ hdom τ f
  rw [hfun]
  exact continuous_const.smul (continuous_pathCommutatorPMap_apply A hA P₀ hdom f)

include hdom in
/-- For every `f ∈ A.domain` and `s, t : ℝ`, the strong derivative `τ ↦ deriv (fun u ↦ P_u f) τ` is
Bochner interval-integrable on `s..t`. -/
theorem intervalIntegrable_deriv_projectionPath_apply (f : A.domain) (s t : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ deriv (fun u : ℝ ↦ projectionPath A hA P₀ u (f : H)) τ)
      volume s t :=
  (continuous_deriv_projectionPath_apply A hA P₀ hdom f).intervalIntegrable s t

include hdom in
/-- Fundamental theorem of calculus for the projection path on `A.domain`:
`∫ τ in s..t, (d/dτ)(P_τ f) = P_t f - P_s f`. -/
theorem intervalIntegral_deriv_projectionPath_apply (f : A.domain) (s t : ℝ) :
    (∫ τ in s..t, deriv (fun u : ℝ ↦ projectionPath A hA P₀ u (f : H)) τ) =
      projectionPath A hA P₀ t (f : H) - projectionPath A hA P₀ s (f : H) :=
  intervalIntegral.integral_deriv_eq_sub
    (fun τ _ ↦ (hasDerivAt_projectionPath_apply A hA P₀ hdom τ f).differentiableAt)
    (intervalIntegrable_deriv_projectionPath_apply A hA P₀ hdom f s t)

/-- At every time `τ : ℝ` and for every `f ∈ A.domain`, the norm of the strong derivative
`‖(d/dτ)(P_τ f)‖` equals `‖[A, P_τ] f‖`. -/
theorem norm_deriv_projectionPath_apply (τ : ℝ) (f : A.domain) :
    ‖deriv (fun u : ℝ ↦ projectionPath A hA P₀ u (f : H)) τ‖ =
      ‖pathCommutatorPMap A hA P₀ hdom τ f‖ := by
  rw [deriv_projectionPath_apply A hA P₀ hdom τ f, norm_smul, norm_neg, Complex.norm_I, one_mul]

/-- Pointwise Lipschitz bound on `A.domain`: for any `f ∈ A.domain` and `t, s : ℝ`,
`‖P_t f - P_s f‖ ≤ commutatorNorm A hA P₀ hdom * |t - s| * ‖f‖`. -/
theorem norm_sub_projectionPath_apply_le
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t s : ℝ) (f : A.domain) :
    ‖projectionPath A hA P₀ t (f : H) - projectionPath A hA P₀ s (f : H)‖ ≤
      commutatorNorm A hA P₀ hdom * |t - s| * ‖(f : H)‖ := by
  have hbound : ∀ τ : ℝ,
      ‖deriv (fun u : ℝ ↦ projectionPath A hA P₀ u (f : H)) τ‖ ≤
        (commutatorNorm A hA P₀ hdom * ‖(f : H)‖) := fun τ ↦ by
    rw [norm_deriv_projectionPath_apply A hA P₀ hdom τ f]
    exact norm_pathCommutatorPMap_apply_le A hA P₀ hdom hcomm τ f
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun τ _ ↦ (hasDerivAt_projectionPath_apply A hA P₀ hdom τ f).hasDerivWithinAt)
    (fun τ _ ↦ by
      rw [← deriv_projectionPath_apply A hA P₀ hdom τ f]
      exact hbound τ)
    convex_univ (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs, mul_right_comm (commutatorNorm A hA P₀ hdom) ‖(f : H)‖ |t - s|]
    using hmvt

/-- Operator-norm speed bound for the projection path: for all `t, s : ℝ`,
`‖P_t - P_s‖ ≤ commutatorNorm A hA P₀ hdom * |t - s|`. -/
theorem opNorm_sub_projectionPath_le
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t s : ℝ) :
    ‖projectionPath A hA P₀ t - projectionPath A hA P₀ s‖ ≤
      commutatorNorm A hA P₀ hdom * |t - s| := by
  refine (projectionPath A hA P₀ t - projectionPath A hA P₀ s).opNorm_le_bound
    (mul_nonneg (commutatorNorm_nonneg A hA P₀ hdom) (abs_nonneg _)) fun x ↦ ?_
  exact (denseRange_domain_subtype A hA).induction
    (fun y ⟨f, hf⟩ ↦ by
      subst hf
      exact norm_sub_projectionPath_apply_le A hA P₀ hdom hcomm t s f)
    (isClosed_le ((projectionPath A hA P₀ t - projectionPath A hA P₀ s).continuous.norm)
      (continuous_const.mul continuous_norm)) x

/-- Projection-gap speed bound for the evolving subspace path: for all `t, s : ℝ`,
`(subspacePath A hA P₀ t).projectionGap (subspacePath A hA P₀ s) ≤
  commutatorNorm A hA P₀ hdom * |t - s|`. -/
theorem projectionGap_subspacePath_le
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t s : ℝ) :
    (subspacePath A hA P₀ t).projectionGap (subspacePath A hA P₀ s) ≤
      commutatorNorm A hA P₀ hdom * |t - s| := by
  rw [Submodule.projectionGap_def, starProjection_subspacePath, starProjection_subspacePath]
  exact opNorm_sub_projectionPath_le A hA P₀ hdom hcomm t s

end NaiveSpeedLimit

/-! ### Maximal-angle speed limit via time-subdivision (Theorem 3.6 and Remark 3.7) -/

section MaximalAngleSpeedLimit

variable (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
  (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)

/-- The `j`-th uniform subdivision point `τ_j = s + j * (t - s) / n` of `[s, t]` into `n` equal
steps. -/
def subdivisionTime (s t : ℝ) (n j : ℕ) : ℝ :=
  s + (j : ℝ) * ((t - s) / (n : ℝ))

theorem subdivisionTime_def (s t : ℝ) (n j : ℕ) :
    subdivisionTime s t n j = s + (j : ℝ) * ((t - s) / (n : ℝ)) := rfl

@[simp]
theorem subdivisionTime_zero (s t : ℝ) (n : ℕ) :
    subdivisionTime s t n 0 = s := by
  simp [subdivisionTime_def]

@[simp]
theorem subdivisionTime_self (s t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    subdivisionTime s t n n = t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [subdivisionTime_def, mul_div_cancel₀ _ hn', add_sub_cancel]

/-- Step-size identity `|τ_{j + 1} - τ_j| = |t - s| / n` for uniform time-subdivision. -/
theorem abs_subdivisionTime_sub (s t : ℝ) (n j : ℕ) :
    |subdivisionTime s t n (j + 1) - subdivisionTime s t n j| = |t - s| / (n : ℝ) := by
  have hdiff : subdivisionTime s t n (j + 1) - subdivisionTime s t n j = (t - s) / (n : ℝ) := by
    simp only [subdivisionTime_def, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, abs_div, Nat.abs_cast]

/-- Finite-subdivision bound for the maximal angle along the subspace evolution path:
`ϑ(P_s, P_t) ≤ ∑_{j=0}^{n-1} arcsin ‖P_{τ_{j+1}} - P_{τ_j}‖` for `n ≥ 1`. -/
theorem maxPrincipalAngle_subspacePath_le_sum_subdivision (s t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (subspacePath A hA P₀ s).maxPrincipalAngle (subspacePath A hA P₀ t) ≤
      ∑ j ∈ Finset.range n,
        Real.arcsin ‖projectionPath A hA P₀ (subdivisionTime s t n (j + 1)) -
          projectionPath A hA P₀ (subdivisionTime s t n j)‖ := by
  let Q : ℕ → Submodule ℂ H := fun j ↦ subspacePath A hA P₀ (subdivisionTime s t n j)
  have hstart : (subspacePath A hA P₀ s).maxPrincipalAngle (subspacePath A hA P₀ t) =
      (Q 0).maxPrincipalAngle (Q n) := by
    simp only [Q, Submodule.maxPrincipalAngle_def, Submodule.projectionGap_def,
      starProjection_subspacePath, subdivisionTime_zero, subdivisionTime_self s t hn]
  rw [hstart]
  refine (maxPrincipalAngle_le_sum_range Q n).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.maxPrincipalAngle_def, Submodule.projectionGap_comm, Submodule.projectionGap_def,
    starProjection_subspacePath, starProjection_subspacePath]

/-- For every `n ≥ 1`, `ϑ(P_s, P_t) ≤ n * arcsin (commutatorNorm A hA P₀ hdom * |t - s| / n)`. -/
theorem maxPrincipalAngle_subspacePath_le_mul_arcsin
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (s t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (subspacePath A hA P₀ s).maxPrincipalAngle (subspacePath A hA P₀ t) ≤
      (n : ℝ) * Real.arcsin (commutatorNorm A hA P₀ hdom * |t - s| / (n : ℝ)) := by
  refine (maxPrincipalAngle_subspacePath_le_sum_subdivision A hA P₀ s t hn).trans ?_
  have hterm : ∀ j ∈ Finset.range n,
      Real.arcsin ‖projectionPath A hA P₀ (subdivisionTime s t n (j + 1)) -
        projectionPath A hA P₀ (subdivisionTime s t n j)‖ ≤
      Real.arcsin (commutatorNorm A hA P₀ hdom * |t - s| / (n : ℝ)) := fun j _ ↦ by
    refine Real.arcsin_le_arcsin ?_
    have hle := opNorm_sub_projectionPath_le A hA P₀ hdom hcomm
      (subdivisionTime s t n (j + 1)) (subdivisionTime s t n j)
    rwa [abs_subdivisionTime_sub, ← mul_div_assoc] at hle
  calc ∑ j ∈ Finset.range n,
        Real.arcsin ‖projectionPath A hA P₀ (subdivisionTime s t n (j + 1)) -
          projectionPath A hA P₀ (subdivisionTime s t n j)‖
      ≤ ∑ _j ∈ Finset.range n,
          Real.arcsin (commutatorNorm A hA P₀ hdom * |t - s| / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.arcsin (commutatorNorm A hA P₀ hdom * |t - s| / (n : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma tendsto_nat_mul_arcsin_div (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.arcsin (c / (n : ℝ))) atTop (𝓝 c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hd : HasDerivAt Real.arcsin 1 0 := by
      simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * Real.arcsin x) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope_def_field, Real.arcsin_zero] using hasDerivAt_iff_tendsto_slope_zero.1 hd
    have hdiv_zero : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiv_nhds : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hdiv_zero, ?_⟩
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact div_ne_zero hc (Nat.cast_ne_zero.mpr hn)
    have hcomp := (tendsto_const_nhds (x := c)).mul (hslope.comp hdiv_nhds)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [inv_div, ← mul_assoc, mul_div_cancel₀ _ hc]

/-- **Maximal-angle quantum speed limit for subspace evolution**:
for any self-adjoint operator `A` and subspace `P₀` with `A.domain` invariant under
`P₀.starProjection` and bounded commutator `[A, P₀]`,
`ϑ(P_s, P_t) ≤ commutatorNorm A hA P₀ hdom * |t - s|` for all `s, t : ℝ`. -/
theorem maxPrincipalAngle_subspacePath_le
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (s t : ℝ) :
    (subspacePath A hA P₀ s).maxPrincipalAngle (subspacePath A hA P₀ t) ≤
      commutatorNorm A hA P₀ hdom * |t - s| := by
  refine ge_of_tendsto (tendsto_nat_mul_arcsin_div (commutatorNorm A hA P₀ hdom * |t - s|)) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact maxPrincipalAngle_subspacePath_le_mul_arcsin A hA P₀ hdom hcomm s t hn

/-- Whenever `commutatorNorm A hA P₀ hdom * |t - s| ≤ π / 2`, the projection gap `‖P_s - P_t‖` is
bounded above by `sin (commutatorNorm A hA P₀ hdom * |t - s|)`. -/
theorem opNorm_sub_projectionPath_le_sin
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (s t : ℝ)
    (hpi : commutatorNorm A hA P₀ hdom * |t - s| ≤ Real.pi / 2) :
    ‖projectionPath A hA P₀ s - projectionPath A hA P₀ t‖ ≤
      Real.sin (commutatorNorm A hA P₀ hdom * |t - s|) := by
  have hnonneg : 0 ≤ commutatorNorm A hA P₀ hdom * |t - s| :=
    mul_nonneg (commutatorNorm_nonneg A hA P₀ hdom) (abs_nonneg (t - s))
  rw [← starProjection_subspacePath, ← starProjection_subspacePath, ← Submodule.projectionGap_def,
    ← Submodule.maxPrincipalAngle_le_iff _ _
      ⟨by linarith [Real.pi_pos], hpi⟩]
  exact maxPrincipalAngle_subspacePath_le A hA P₀ hdom hcomm s t

/-- When `subspacePath A hA P₀ s ≠ subspacePath A hA P₀ t`, the maximal-angle bound implies a strict
inequality `(subspacePath A hA P₀ s).projectionGap (subspacePath A hA P₀ t) <
  commutatorNorm A hA P₀ hdom * |t - s|`, improving strictly upon the projection-gap bound. -/
theorem projectionGap_subspacePath_lt_commutatorNorm_mul_abs_sub
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (s t : ℝ)
    (hne : subspacePath A hA P₀ s ≠ subspacePath A hA P₀ t) :
    (subspacePath A hA P₀ s).projectionGap (subspacePath A hA P₀ t) <
      commutatorNorm A hA P₀ hdom * |t - s| :=
  (projectionGap_lt_maxPrincipalAngle_of_ne _ _ hne).trans_le
    (maxPrincipalAngle_subspacePath_le A hA P₀ hdom hcomm s t)

end MaximalAngleSpeedLimit

/-! ### Off-diagonal block norms and reducing subspaces (Remark 3.8) -/

section OffDiagAndReducing

variable (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
  (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)

/-- The ambient lower-left off-diagonal operator `P_tᗮ A P_t` on `A.domain` at time `t : ℝ`. -/
def offDiagSubToOrthAmbientPMap (t : ℝ) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := (subspacePath A hA P₀ t)ᗮ.starProjection.toLinearMap.comp
    (A.toFun.comp (((projectionPath A hA P₀ t).toLinearMap.comp A.domain.subtype).codRestrict
      A.domain fun x ↦ projectionPath_mem_domain A hA P₀ hdom t x.2))

@[simp]
theorem offDiagSubToOrthAmbientPMap_domain (t : ℝ) :
    (offDiagSubToOrthAmbientPMap A hA P₀ hdom t).domain = A.domain := rfl

@[simp]
theorem offDiagSubToOrthAmbientPMap_apply (t : ℝ) (f : A.domain) :
    offDiagSubToOrthAmbientPMap A hA P₀ hdom t f =
      (subspacePath A hA P₀ t)ᗮ.starProjection
        (A ⟨projectionPath A hA P₀ t (f : H), projectionPath_mem_domain A hA P₀ hdom t f.2⟩) := rfl

/-- At time `t = 0`, `offDiagSubToOrthAmbientPMap` evaluates to `P₀ᗮ A P₀`. -/
theorem offDiagSubToOrthAmbientPMap_zero_apply (f : A.domain) :
    offDiagSubToOrthAmbientPMap A hA P₀ hdom 0 f =
      P₀ᗮ.starProjection (A ⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩) := by
  rw [offDiagSubToOrthAmbientPMap_apply, starProjection_subspacePath_orthogonal,
    projectionPath_zero]
  congr 2
  exact Subtype.ext (DFunLike.congr_fun (projectionPath_zero A hA P₀) (f : H))

/-- The ambient upper-right off-diagonal operator `P_t A P_tᗮ` on `A.domain` at time `t : ℝ`. -/
def offDiagOrthToSubAmbientPMap (t : ℝ) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := (projectionPath A hA P₀ t).toLinearMap.comp
    (A.toFun.comp ((((subspacePath A hA P₀ t)ᗮ.starProjection).toLinearMap.comp
      A.domain.subtype).codRestrict A.domain fun x ↦
        projectionPath_orthogonal_mem_domain A hA P₀ hdom t x.2))

@[simp]
theorem offDiagOrthToSubAmbientPMap_domain (t : ℝ) :
    (offDiagOrthToSubAmbientPMap A hA P₀ hdom t).domain = A.domain := rfl

@[simp]
theorem offDiagOrthToSubAmbientPMap_apply (t : ℝ) (f : A.domain) :
    offDiagOrthToSubAmbientPMap A hA P₀ hdom t f =
      projectionPath A hA P₀ t
        (A ⟨(subspacePath A hA P₀ t)ᗮ.starProjection (f : H),
          projectionPath_orthogonal_mem_domain A hA P₀ hdom t f.2⟩) := rfl

/-- At time `t = 0`, `offDiagOrthToSubAmbientPMap` evaluates to `P₀ A P₀ᗮ`. -/
theorem offDiagOrthToSubAmbientPMap_zero_apply (f : A.domain) :
    offDiagOrthToSubAmbientPMap A hA P₀ hdom 0 f =
      P₀.starProjection (A ⟨P₀ᗮ.starProjection (f : H),
        (starProjection_mem_domain_iff_orthogonal A P₀).1 hdom (f : H) f.2⟩) := by
  rw [offDiagOrthToSubAmbientPMap_apply, projectionPath_zero]
  congr 2
  exact Subtype.ext (DFunLike.congr_fun
    ((starProjection_subspacePath_orthogonal A hA P₀ 0).trans (projectionPath_zero A hA P₀ᗮ))
    (f : H))

/-- Off-diagonal decomposition of `[A, P₀] = P₀ᗮ A P₀ - P₀ A P₀ᗮ` at time `t = 0`. -/
theorem pathCommutatorPMap_zero_eq_offDiag (f : A.domain) :
    pathCommutatorPMap A hA P₀ hdom 0 f =
      P₀ᗮ.starProjection (A ⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩) -
        P₀.starProjection (A ⟨P₀ᗮ.starProjection (f : H),
          (starProjection_mem_domain_iff_orthogonal A P₀).1 hdom (f : H) f.2⟩) := by
  rw [pathCommutatorPMap_eq_offDiag A hA P₀ hdom 0 f,
    ← offDiagSubToOrthAmbientPMap_apply A hA P₀ hdom 0 f,
    ← offDiagOrthToSubAmbientPMap_apply A hA P₀ hdom 0 f,
    offDiagSubToOrthAmbientPMap_zero_apply A hA P₀ hdom f,
    offDiagOrthToSubAmbientPMap_zero_apply A hA P₀ hdom f]

/-- For `f ∈ P₀ ⊓ A.domain`, `[A, P₀] f = P₀ᗮ A f`. -/
theorem pathCommutatorPMap_zero_apply_of_mem (f : A.domain) (hf : (f : H) ∈ P₀) :
    pathCommutatorPMap A hA P₀ hdom 0 f = P₀ᗮ.starProjection (A f) := by
  rw [pathCommutatorPMap_apply_of_mem_subspacePath A hA P₀ hdom 0 f (by simpa using hf),
    starProjection_subspacePath_orthogonal, projectionPath_zero]

/-- For `f ∈ P₀ᗮ ⊓ A.domain`, `[A, P₀] f = -P₀ A f`. -/
theorem pathCommutatorPMap_zero_apply_of_mem_orthogonal (f : A.domain) (hf : (f : H) ∈ P₀ᗮ) :
    pathCommutatorPMap A hA P₀ hdom 0 f = -P₀.starProjection (A f) := by
  rw [pathCommutatorPMap_apply_of_mem_subspacePath_orthogonal A hA P₀ hdom 0 f
      (by simpa [subspacePath_orthogonal] using hf),
    projectionPath_zero]

/-- Pythagorean decomposition of the commutator norm at time `t : ℝ`:
`‖[A, P_t] f‖ ^ 2 = ‖P_tᗮ A P_t f‖ ^ 2 + ‖P_t A P_tᗮ f‖ ^ 2` for every `f ∈ A.domain`. -/
theorem norm_pathCommutatorPMap_sq_eq_add_offDiag_sq (t : ℝ) (f : A.domain) :
    ‖pathCommutatorPMap A hA P₀ hdom t f‖ ^ 2 =
      ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom t f‖ ^ 2 +
        ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom t f‖ ^ 2 := by
  rw [pathCommutatorPMap_eq_offDiag A hA P₀ hdom t f,
    ← offDiagSubToOrthAmbientPMap_apply A hA P₀ hdom t f,
    ← offDiagOrthToSubAmbientPMap_apply A hA P₀ hdom t f]
  set u := offDiagSubToOrthAmbientPMap A hA P₀ hdom t f
  set v := offDiagOrthToSubAmbientPMap A hA P₀ hdom t f
  have hu : u ∈ (subspacePath A hA P₀ t)ᗮ := Submodule.starProjection_apply_mem _ _
  have hv : v ∈ subspacePath A hA P₀ t := projectionPath_apply_mem_subspacePath A hA P₀ t _
  have horth : ⟪u, -v⟫_ℂ = 0 := by
    rw [inner_neg_right, inner_eq_zero_symm.1 ((Submodule.mem_orthogonal _ _).1 hu v hv), neg_zero]
  rw [sub_eq_add_neg, sq, sq, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (-v) horth, norm_neg]

/-- For every `f ∈ A.domain` and `t : ℝ`, `‖P_tᗮ A P_t f‖ ≤ ‖[A, P_t] f‖` and
`‖P_t A P_tᗮ f‖ ≤ ‖[A, P_t] f‖`. -/
theorem norm_offDiagAmbientPMap_le_norm_pathCommutatorPMap (t : ℝ) (f : A.domain) :
    ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom t f‖ ≤ ‖pathCommutatorPMap A hA P₀ hdom t f‖ ∧
      ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom t f‖ ≤ ‖pathCommutatorPMap A hA P₀ hdom t f‖ := by
  have hpyth := norm_pathCommutatorPMap_sq_eq_add_offDiag_sq A hA P₀ hdom t f
  have h1 := sq_nonneg ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom t f‖
  have h2 := sq_nonneg ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom t f‖
  refine ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith),
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)⟩

/-- If `‖P₀ᗮ A f‖ ≤ C * ‖f‖` for every `f ∈ P₀ ⊓ A.domain` with `0 ≤ C`, then `[A, P₀]` is bounded
on `A.domain` and `‖[A, P₀] f‖ ≤ C * ‖f‖` for all `f ∈ A.domain` (so `commutatorNorm ≤ C`). -/
theorem isBoundedCommutator_and_commutatorNorm_le_of_offDiag_subspace_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : A.domain, (f : H) ∈ P₀ → ‖P₀ᗮ.starProjection (A f)‖ ≤ C * ‖(f : H)‖) :
    IsBoundedCommutator A hA P₀ hdom ∧ commutatorNorm A hA P₀ hdom ≤ C := by
  have hC_amb : ∀ f : A.domain,
      ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom 0 f‖ ≤ C * ‖P₀.starProjection (f : H)‖ := fun f ↦ by
    rw [offDiagSubToOrthAmbientPMap_zero_apply]
    exact h ⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩ (P₀.starProjection_apply_mem _)
  have hB_amb : ∀ f : A.domain,
      ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom 0 f‖ ≤
        C * ‖P₀ᗮ.starProjection (f : H)‖ := fun f ↦ by
    rw [offDiagOrthToSubAmbientPMap_zero_apply]
    set qf : A.domain := ⟨P₀ᗮ.starProjection (f : H),
      (starProjection_mem_domain_iff_orthogonal A P₀).1 hdom (f : H) f.2⟩
    set z : H := P₀.starProjection (A qf)
    rcases eq_or_ne z 0 with hz0 | hz_ne
    · change ‖z‖ ≤ C * ‖(qf : H)‖
      rw [hz0, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have hinner_dom : ∀ x : A.domain,
          ‖⟪(x : H), z⟫_ℂ‖ ≤ C * ‖(x : H)‖ * ‖(qf : H)‖ := fun x ↦ by
        set px : A.domain := ⟨P₀.starProjection (x : H), hdom (x : H) x.2⟩
        have heq : ⟪(x : H), z⟫_ℂ = ⟪P₀ᗮ.starProjection (A px), (qf : H)⟫_ℂ := by
          calc ⟪(x : H), z⟫_ℂ = ⟪(x : H), P₀.starProjection z⟫_ℂ := by
                rw [Submodule.starProjection_eq_self_iff.2 (P₀.starProjection_apply_mem (A qf))]
            _ = ⟪P₀.starProjection (x : H), P₀.starProjection (A qf)⟫_ℂ :=
                (P₀.inner_starProjection_left_eq_right (x : H) z).symm
            _ = ⟪P₀.starProjection (P₀.starProjection (x : H)), A qf⟫_ℂ :=
                (P₀.inner_starProjection_left_eq_right (P₀.starProjection (x : H)) (A qf)).symm
            _ = ⟪(px : H), A qf⟫_ℂ := by
                rw [Submodule.starProjection_eq_self_iff.2 (P₀.starProjection_apply_mem _)]
            _ = ⟪A px, (qf : H)⟫_ℂ := (hA.isFormalAdjoint px qf).symm
            _ = ⟪A px, P₀ᗮ.starProjection (qf : H)⟫_ℂ := by
                rw [Submodule.starProjection_eq_self_iff.2 (P₀ᗮ.starProjection_apply_mem _)]
            _ = ⟪P₀ᗮ.starProjection (A px), (qf : H)⟫_ℂ :=
                (P₀ᗮ.inner_starProjection_left_eq_right (A px) (qf : H)).symm
        rw [heq]
        calc ‖⟪P₀ᗮ.starProjection (A px), (qf : H)⟫_ℂ‖
            ≤ ‖P₀ᗮ.starProjection (A px)‖ * ‖(qf : H)‖ := norm_inner_le_norm _ _
          _ ≤ (C * ‖(px : H)‖) * ‖(qf : H)‖ :=
              mul_le_mul_of_nonneg_right (h px (P₀.starProjection_apply_mem _)) (norm_nonneg _)
          _ ≤ (C * ‖(x : H)‖) * ‖(qf : H)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (P₀.norm_starProjection_apply_le (x : H)) hC)
                (norm_nonneg _)
          _ = C * ‖(x : H)‖ * ‖(qf : H)‖ := by ring
      have hinner_all : ∀ u : H, ‖⟪u, z⟫_ℂ‖ ≤ C * ‖u‖ * ‖(qf : H)‖ := fun u ↦
        (denseRange_domain_subtype A hA).induction
          (fun y ⟨x, hx⟩ ↦ by subst hx; exact hinner_dom x)
          (isClosed_le ((continuous_id.inner continuous_const).norm)
            ((continuous_const.mul continuous_norm).mul continuous_const)) u
      have hz_sq := hinner_all z
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq,
        mul_comm (C * ‖z‖) ‖(qf : H)‖, ← mul_assoc] at hz_sq
      rw [mul_comm C ‖(qf : H)‖]
      exact le_of_mul_le_mul_right hz_sq hz_pos
  refine isBoundedCommutator_and_commutatorNorm_le_of_bound A hA P₀ hdom hC fun f ↦ ?_
  have hpyth := norm_pathCommutatorPMap_sq_eq_add_offDiag_sq A hA P₀ hdom 0 f
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC_amb f) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB_amb f) 2
  have h3 := Submodule.norm_sq_eq_add_norm_sq_starProjection (f : H) P₀
  have hsq : ‖pathCommutatorPMap A hA P₀ hdom 0 f‖ ^ 2 ≤ (C * ‖(f : H)‖) ^ 2 := by
    calc ‖pathCommutatorPMap A hA P₀ hdom 0 f‖ ^ 2
        = ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom 0 f‖ ^ 2 +
            ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom 0 f‖ ^ 2 := hpyth
      _ ≤ (C * ‖P₀.starProjection (f : H)‖) ^ 2 + (C * ‖P₀ᗮ.starProjection (f : H)‖) ^ 2 :=
          add_le_add h1 h2
      _ = C ^ 2 * (‖P₀.starProjection (f : H)‖ ^ 2 + ‖P₀ᗮ.starProjection (f : H)‖ ^ 2) := by ring
      _ = C ^ 2 * ‖(f : H)‖ ^ 2 := by rw [← h3]
      _ = (C * ‖(f : H)‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- The supremum of `‖P₀ᗮ A f‖` over unit vectors `f ∈ P₀ ⊓ A.domain` equals
`commutatorNorm A hA P₀ hdom` (`V_{A, P₀} = sup_{f ∈ P₀ ∩ Dom(A), ‖f‖ = 1} ‖P₀ᗮ A f‖`). -/
theorem sSup_norm_offDiag_subspace_unit_eq_commutatorNorm
    (hcomm : IsBoundedCommutator A hA P₀ hdom) :
    sSup ((fun f : A.domain ↦ ‖P₀ᗮ.starProjection (A f)‖) ''
      {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1}) = commutatorNorm A hA P₀ hdom := by
  set S_sub := (fun f : A.domain ↦ ‖P₀ᗮ.starProjection (A f)‖) ''
    {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1}
  have hbdd : BddAbove S_sub := by
    refine ⟨commutatorNorm A hA P₀ hdom, ?_⟩
    rintro _ ⟨f, ⟨hfP, hf1⟩, rfl⟩
    dsimp only
    rw [← pathCommutatorPMap_zero_apply_of_mem A hA P₀ hdom f hfP]
    exact norm_pathCommutatorPMap_zero_le_of_norm_eq_one A hA P₀ hdom hcomm hf1
  refine le_antisymm ?_ ?_
  · by_cases hne : S_sub.Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨f, ⟨hfP, hf1⟩, rfl⟩
      dsimp only
      rw [← pathCommutatorPMap_zero_apply_of_mem A hA P₀ hdom f hfP]
      exact norm_pathCommutatorPMap_zero_le_of_norm_eq_one A hA P₀ hdom hcomm hf1
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact commutatorNorm_nonneg A hA P₀ hdom
  · set M := sSup S_sub
    have hM_nonneg : 0 ≤ M := by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨f, -, rfl⟩
      exact norm_nonneg _
    refine (isBoundedCommutator_and_commutatorNorm_le_of_offDiag_subspace_bound A hA P₀ hdom
      hM_nonneg fun f hfP ↦ ?_).2
    rcases eq_or_ne (f : H) 0 with hf0 | hf_ne
    · have hfz : f = 0 := Subtype.ext hf0
      simp [hfz]
    · have hpos : 0 < ‖(f : H)‖ := norm_pos_iff.mpr hf_ne
      let u : A.domain := ⟨(‖(f : H)‖⁻¹ : ℂ) • (f : H), A.domain.smul_mem _ f.2⟩
      have hu_mem : u ∈ {g : A.domain | (g : H) ∈ P₀ ∧ ‖(g : H)‖ = 1} :=
        ⟨P₀.smul_mem _ hfP, norm_smul_inv_norm hf_ne⟩
      have hle : ‖P₀ᗮ.starProjection (A u)‖ ≤ M := le_csSup hbdd ⟨u, hu_mem, rfl⟩
      have hAu : A u = (‖(f : H)‖⁻¹ : ℂ) • A f := A.toFun.map_smul _ f
      rw [hAu, ContinuousLinearMap.map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_comm] at hle
      exact hle

/-- Under `IsBoundedCommutator A hA P₀ hdom`, for every `t : ℝ`, the off-diagonal norm
`sup_{f ∈ A.domain, ‖f‖ = 1} ‖P_tᗮ A P_t f‖` equals `commutatorNorm A hA P₀ hdom`. -/
theorem sSup_norm_offDiagSubToOrthAmbientPMap_unit_eq_commutatorNorm
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    sSup ((fun f : A.domain ↦ ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom t f‖) ''
      {f : A.domain | ‖(f : H)‖ = 1}) = commutatorNorm A hA P₀ hdom := by
  have himg_eq :
      (fun f : A.domain ↦ ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom t f‖) ''
        {f : A.domain | ‖(f : H)‖ = 1} =
      (fun f : A.domain ↦ ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom 0 f‖) ''
        {f : A.domain | ‖(f : H)‖ = 1} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hconj : ∀ f : A.domain,
        ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom t f‖ =
          ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom 0
            (⟨schrodingerUnitary A hA (-t) (f : H),
              (schrodingerUnitary_mem_domain_iff A hA (-t) (f : H)).2 f.2⟩ :
              A.domain)‖ := fun f ↦ by
      set u : A.domain := ⟨schrodingerUnitary A hA (-t) (f : H),
        (schrodingerUnitary_mem_domain_iff A hA (-t) (f : H)).2 f.2⟩
      set pu : A.domain := ⟨P₀.starProjection (u : H), hdom (u : H) u.2⟩
      rw [offDiagSubToOrthAmbientPMap_apply A hA P₀ hdom t f,
        offDiagSubToOrthAmbientPMap_zero_apply A hA P₀ hdom u,
        starProjection_subspacePath_orthogonal, projectionPath_apply]
      have h1 : A ⟨projectionPath A hA P₀ t (f : H),
          projectionPath_mem_domain A hA P₀ hdom t f.2⟩ = schrodingerUnitary A hA t (A pu) :=
        apply_schrodingerUnitary A hA t pu
      rw [h1, schrodingerUnitary_neg_apply_apply, norm_schrodingerUnitary_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf1, rfl⟩
      refine ⟨⟨schrodingerUnitary A hA (-t) (f : H),
        (schrodingerUnitary_mem_domain_iff A hA (-t) (f : H)).2 f.2⟩, ?_, (hconj f).symm⟩
      rw [norm_schrodingerUnitary_apply]; exact hf1
    · rintro ⟨g, hg1, rfl⟩
      refine ⟨⟨schrodingerUnitary A hA t (g : H),
        (schrodingerUnitary_mem_domain_iff A hA t (g : H)).2 g.2⟩, ?_, ?_⟩
      · rw [norm_schrodingerUnitary_apply]; exact hg1
      · rw [hconj]; congr 2; exact Subtype.ext (schrodingerUnitary_neg_apply_apply A hA t (g : H))
  rw [himg_eq]
  set S₀ := (fun f : A.domain ↦ ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom 0 f‖) ''
    {f : A.domain | ‖(f : H)‖ = 1}
  set S_sub := (fun f : A.domain ↦ ‖P₀ᗮ.starProjection (A f)‖) ''
    {f : A.domain | (f : H) ∈ P₀ ∧ ‖(f : H)‖ = 1}
  have hsub_le_S₀ : S_sub ⊆ S₀ := by
    rintro _ ⟨f, ⟨hfP, hf1⟩, rfl⟩
    refine ⟨f, hf1, ?_⟩
    dsimp only
    rw [offDiagSubToOrthAmbientPMap_zero_apply]
    have hpf : (⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩ : A.domain) = f :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.2 hfP)
    rw [hpf]
  have hbdd₀ : BddAbove S₀ := by
    refine ⟨commutatorNorm A hA P₀ hdom, ?_⟩
    rintro _ ⟨f, hf1, rfl⟩
    exact (norm_offDiagAmbientPMap_le_norm_pathCommutatorPMap A hA P₀ hdom 0 f).1.trans
      (norm_pathCommutatorPMap_zero_le_of_norm_eq_one A hA P₀ hdom hcomm hf1)
  refine le_antisymm ?_ ?_
  · by_cases hne : S₀.Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨f, hf1, rfl⟩
      exact (norm_offDiagAmbientPMap_le_norm_pathCommutatorPMap A hA P₀ hdom 0 f).1.trans
        (norm_pathCommutatorPMap_zero_le_of_norm_eq_one A hA P₀ hdom hcomm hf1)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact commutatorNorm_nonneg A hA P₀ hdom
  · rw [← sSup_norm_offDiag_subspace_unit_eq_commutatorNorm A hA P₀ hdom hcomm]
    change sSup S_sub ≤ sSup S₀
    by_cases hne : S_sub.Nonempty
    · exact csSup_le_csSup hbdd₀ hne hsub_le_S₀
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      refine Real.sSup_nonneg ?_
      rintro _ ⟨f, -, rfl⟩
      exact norm_nonneg _

/-- Symmetrically, under `IsBoundedCommutator A hA P₀ hdom`, for every `t : ℝ`, the off-diagonal
norm `sup_{f ∈ A.domain, ‖f‖ = 1} ‖P_t A P_tᗮ f‖` equals `commutatorNorm A hA P₀ hdom`. -/
theorem sSup_norm_offDiagOrthToSubAmbientPMap_unit_eq_commutatorNorm
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (t : ℝ) :
    sSup ((fun f : A.domain ↦ ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom t f‖) ''
      {f : A.domain | ‖(f : H)‖ = 1}) = commutatorNorm A hA P₀ hdom := by
  have hdom_orth : ∀ f ∈ A.domain, P₀ᗮ.starProjection f ∈ A.domain :=
    (starProjection_mem_domain_iff_orthogonal A P₀).1 hdom
  have hcomm_eq : ∀ s : ℝ, ∀ f : A.domain,
      ‖pathCommutatorPMap A hA P₀ᗮ hdom_orth s f‖ =
        ‖pathCommutatorPMap A hA P₀ hdom s f‖ := fun s f ↦ by
    have hneg : pathCommutatorPMap A hA P₀ᗮ hdom_orth s f =
        -pathCommutatorPMap A hA P₀ hdom s f := by
      rw [pathCommutatorPMap_apply, pathCommutatorPMap_apply]
      have h1 : (⟨projectionPath A hA P₀ᗮ s (f : H),
          projectionPath_mem_domain A hA P₀ᗮ hdom_orth s f.2⟩ : A.domain) =
          f - ⟨projectionPath A hA P₀ s (f : H),
            projectionPath_mem_domain A hA P₀ hdom s f.2⟩ :=
        Subtype.ext (projectionPath_orthogonal_apply A hA P₀ s (f : H))
      rw [h1, A.map_sub, projectionPath_orthogonal_apply A hA P₀ s (A f)]
      abel
    rw [hneg, norm_neg]
  have hnorm_orth : commutatorNorm A hA P₀ᗮ hdom_orth = commutatorNorm A hA P₀ hdom := by
    simp only [commutatorNorm_def, hcomm_eq 0]
  have hcomm_orth : IsBoundedCommutator A hA P₀ᗮ hdom_orth := by
    simpa only [IsBoundedCommutator, hcomm_eq 0] using hcomm
  have hoff_eq : ∀ f : A.domain,
      ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom t f‖ =
        ‖offDiagSubToOrthAmbientPMap A hA P₀ᗮ hdom_orth t f‖ := fun f ↦ by
    simp only [offDiagOrthToSubAmbientPMap_apply, offDiagSubToOrthAmbientPMap_apply]
    have hsub_orth : (subspacePath A hA P₀ᗮ t)ᗮ.starProjection = projectionPath A hA P₀ t := by
      rw [Submodule.starProjection_orthogonal, starProjection_subspacePath,
        projectionPath_orthogonal, sub_sub_cancel]
    have harg : (⟨(subspacePath A hA P₀ t)ᗮ.starProjection (f : H),
        projectionPath_orthogonal_mem_domain A hA P₀ hdom t f.2⟩ : A.domain) =
        ⟨projectionPath A hA P₀ᗮ t (f : H),
          projectionPath_mem_domain A hA P₀ᗮ hdom_orth t f.2⟩ :=
      Subtype.ext (DFunLike.congr_fun (starProjection_subspacePath_orthogonal A hA P₀ t) (f : H))
    rw [hsub_orth, harg]
  simp_rw [hoff_eq]
  rw [sSup_norm_offDiagSubToOrthAmbientPMap_unit_eq_commutatorNorm A hA P₀ᗮ hdom_orth hcomm_orth t,
    hnorm_orth]

/-- When `[A, P₀]` is bounded, `commutatorNorm A hA P₀ hdom = 0` if and only if
`pathCommutatorPMap A hA P₀ hdom 0 = 0` (i.e. `[A, P₀] f = 0` for all `f ∈ A.domain`). -/
theorem commutatorNorm_eq_zero_iff_pathCommutatorPMap_zero
    (hcomm : IsBoundedCommutator A hA P₀ hdom) :
    commutatorNorm A hA P₀ hdom = 0 ↔ ∀ f : A.domain, pathCommutatorPMap A hA P₀ hdom 0 f = 0 := by
  refine ⟨fun h0 f ↦ ?_, fun h0 ↦ ?_⟩
  · have hle := norm_pathCommutatorPMap_zero_apply_le A hA P₀ hdom hcomm f
    rw [h0, zero_mul, norm_le_zero_iff] at hle
    exact hle
  · refine le_antisymm ?_ (commutatorNorm_nonneg A hA P₀ hdom)
    exact (isBoundedCommutator_and_commutatorNorm_le_of_bound A hA P₀ hdom le_rfl
      fun f ↦ by simp [h0 f]).2

/-- The commutator `[A, P₀]` vanishes on `A.domain` if and only if `P₀` is a reducing subspace for
`A` (`A.IsReducing P₀`). -/
theorem pathCommutatorPMap_zero_eq_zero_iff_isReducing :
    (∀ f : A.domain, pathCommutatorPMap A hA P₀ hdom 0 f = 0) ↔ A.IsReducing P₀ := by
  refine ⟨fun h0 ↦ ⟨fun {x} hx ↦ hdom x hx, isInvariant_iff.2 fun x hx ↦ ?_,
    isInvariant_iff.2 fun x hx ↦ ?_⟩, fun hred f ↦ ?_⟩
  · have hcomm := h0 x
    rw [pathCommutatorPMap_zero_apply_of_mem A hA P₀ hdom x hx,
      Submodule.starProjection_orthogonal_val, sub_eq_zero] at hcomm
    rw [hcomm]
    exact P₀.starProjection_apply_mem (A x)
  · have hcomm := h0 x
    rw [pathCommutatorPMap_zero_apply_of_mem_orthogonal A hA P₀ hdom x hx,
      neg_eq_zero, Submodule.starProjection_apply_eq_zero_iff] at hcomm
    exact hcomm
  · rw [pathCommutatorPMap_zero_eq_offDiag A hA P₀ hdom f]
    set pf : A.domain := ⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩
    set qf : A.domain := ⟨P₀ᗮ.starProjection (f : H),
      (starProjection_mem_domain_iff_orthogonal A P₀).1 hdom (f : H) f.2⟩
    have h1 : P₀ᗮ.starProjection (A pf) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff P₀ᗮ).2
        (P₀.le_orthogonal_orthogonal
          (hred.isInvariant.apply_mem pf (P₀.starProjection_apply_mem _)))
    have h2 : P₀.starProjection (A qf) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff P₀).2
        (hred.isInvariant_orthogonal.apply_mem qf (P₀ᗮ.starProjection_apply_mem _))
    rw [h1, h2, sub_zero]

include hA in
/-- A subspace `P₀` (with `A.domain` invariant under `P₀.starProjection`) reduces `A` if and only if
the off-diagonal part `offDiagPartPMap A P₀ hdom` vanishes on `A.domain` (equivalently, `A` is
block-diagonal: `A = diagPartPMap A P₀ hdom`). -/
theorem isReducing_iff_offDiagPartPMap_eq_zero :
    A.IsReducing P₀ ↔ ∀ f : A.domain, offDiagPartPMap A P₀ hdom f = 0 := by
  rw [← pathCommutatorPMap_zero_eq_zero_iff_isReducing A hA P₀ hdom]
  refine ⟨fun h0 f ↦ ?_, fun h0 f ↦ ?_⟩
  · have hpyth := norm_pathCommutatorPMap_sq_eq_add_offDiag_sq A hA P₀ hdom 0 f
    rw [h0 f, norm_zero, zero_pow two_ne_zero] at hpyth
    have h_sub_nonneg := sq_nonneg ‖offDiagSubToOrthAmbientPMap A hA P₀ hdom 0 f‖
    have h_orth_nonneg := sq_nonneg ‖offDiagOrthToSubAmbientPMap A hA P₀ hdom 0 f‖
    have h1 : offDiagSubToOrthAmbientPMap A hA P₀ hdom 0 f = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    have h2 : offDiagOrthToSubAmbientPMap A hA P₀ hdom 0 f = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    rw [offDiagSubToOrthAmbientPMap_zero_apply] at h1
    rw [offDiagOrthToSubAmbientPMap_zero_apply] at h2
    rw [offDiagPartPMap_apply, h2, h1, add_zero]
  · have h := h0 f
    rw [offDiagPartPMap_apply] at h
    set u := P₀.starProjection (A ⟨P₀ᗮ.starProjection (f : H),
      (starProjection_mem_domain_iff_orthogonal A P₀).1 hdom (f : H) f.2⟩)
    set v := P₀ᗮ.starProjection (A ⟨P₀.starProjection (f : H), hdom (f : H) f.2⟩)
    have horth : ⟪u, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal P₀ v).1 (P₀ᗮ.starProjection_apply_mem _) u
        (P₀.starProjection_apply_mem _)
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v horth
    rw [h, norm_zero, mul_zero] at hnorm
    have hu_nonneg := mul_self_nonneg ‖u‖
    have hv_nonneg := mul_self_nonneg ‖v‖
    have hu0 : u = 0 := norm_eq_zero.1 (mul_self_eq_zero.1 (by linarith))
    have hv0 : v = 0 := norm_eq_zero.1 (mul_self_eq_zero.1 (by linarith))
    rw [pathCommutatorPMap_zero_eq_offDiag A hA P₀ hdom f]
    change v - u = 0
    rw [hu0, hv0, sub_zero]

/-- If `P₀` reduces `A`, then `[A, P₀]` is bounded with `commutatorNorm A hA P₀ hdom = 0`. -/
theorem isBoundedCommutator_and_commutatorNorm_eq_zero_of_isReducing (hred : A.IsReducing P₀) :
    IsBoundedCommutator A hA P₀ hdom ∧ commutatorNorm A hA P₀ hdom = 0 := by
  have h0 := (pathCommutatorPMap_zero_eq_zero_iff_isReducing A hA P₀ hdom).2 hred
  have hbound := isBoundedCommutator_and_commutatorNorm_le_of_bound A hA P₀ hdom le_rfl
    fun f ↦ by simp [h0 f]
  exact ⟨hbound.1, le_antisymm hbound.2 (commutatorNorm_nonneg A hA P₀ hdom)⟩

include hdom in
/-- If `P₀` reduces `A`, then the orthogonal projection path is stationary:
`projectionPath A hA P₀ t = P₀.starProjection` for every `t : ℝ`. -/
theorem projectionPath_eq_starProjection_of_isReducing (hred : A.IsReducing P₀) (t : ℝ) :
    projectionPath A hA P₀ t = P₀.starProjection := by
  obtain ⟨hcomm, h0⟩ :=
    isBoundedCommutator_and_commutatorNorm_eq_zero_of_isReducing A hA P₀ hdom hred
  have hnorm := opNorm_sub_projectionPath_le A hA P₀ hdom hcomm t 0
  rw [h0, zero_mul, projectionPath_zero, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

include hdom in
/-- If `P₀` reduces `A`, then the subspace evolution path is stationary:
`subspacePath A hA P₀ t = P₀` for every `t : ℝ`. -/
theorem subspacePath_eq_self_of_isReducing (hred : A.IsReducing P₀) (t : ℝ) :
    subspacePath A hA P₀ t = P₀ := by
  have hproj := projectionPath_eq_starProjection_of_isReducing A hA P₀ hdom hred t
  rw [← range_projectionPath A hA P₀ t, hproj, Submodule.range_starProjection]

include hdom in
/-- The subspace `P₀` reduces `A` if and only if the projection path `projectionPath A hA P₀ t` is
stationary (`projectionPath A hA P₀ t = P₀.starProjection` for all `t : ℝ`). -/
theorem isReducing_iff_forall_projectionPath_eq :
    A.IsReducing P₀ ↔ ∀ t : ℝ, projectionPath A hA P₀ t = P₀.starProjection := by
  refine ⟨projectionPath_eq_starProjection_of_isReducing A hA P₀ hdom, fun hstat ↦ ?_⟩
  rw [← pathCommutatorPMap_zero_eq_zero_iff_isReducing A hA P₀ hdom]
  intro f
  have hconst : (fun s : ℝ ↦ projectionPath A hA P₀ s (f : H)) =
      fun _ : ℝ ↦ P₀.starProjection (f : H) := by
    funext s; rw [hstat s]
  have hd := I_smul_deriv_projectionPath_apply_eq_pathCommutatorPMap A hA P₀ hdom 0 f
  rw [hconst, deriv_const, smul_zero] at hd
  exact hd.symm

include hdom in
/-- The subspace `P₀` reduces `A` if and only if the subspace path `subspacePath A hA P₀ t` is
stationary (`subspacePath A hA P₀ t = P₀` for all `t : ℝ`). -/
theorem isReducing_iff_forall_subspacePath_eq :
    A.IsReducing P₀ ↔ ∀ t : ℝ, subspacePath A hA P₀ t = P₀ := by
  rw [isReducing_iff_forall_projectionPath_eq A hA P₀ hdom]
  refine ⟨fun h t ↦ by rw [← range_projectionPath A hA P₀ t, h t, Submodule.range_starProjection],
    fun h t ↦ ?_⟩
  ext x
  have hmem := projectionPath_apply_mem_subspacePath A hA P₀ t x
  have horth := sub_projectionPath_apply_mem_orthogonal A hA P₀ t x
  rw [h t] at hmem horth
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem horth).symm

/-- Every spectral projection `(A.realSpectralPVM hA).proj σ hσ` of a self-adjoint operator `A`
commutes with `schrodingerUnitary A hA t` at every time `t : ℝ`. -/
theorem commute_realSpectralPVM_proj_schrodingerUnitary {σ : Set ℝ} (hσ : MeasurableSet σ)
    (t : ℝ) :
    Commute ((A.realSpectralPVM hA).proj σ hσ) (schrodingerUnitary A hA t) := by
  rw [schrodingerUnitary_def]
  exact ((A.realSpectralPVM hA).forall_commute_integral_iff ((A.realSpectralPVM hA).proj σ hσ)).2
    (fun B hB ↦ (A.realSpectralPVM hA).proj_mul_comm σ B hσ hB)
    (TauCeti.ProjValMeasure.expISymbol (-t))

/-- For any Borel measurable set `σ ⊆ ℝ`, the spectral subspace
`LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap` admits an orthogonal projection. -/
scoped instance instHasOrthogonalProjectionRangeRealSpectralPVMProj {σ : Set ℝ}
    (hσ : MeasurableSet σ) :
    (LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap).HasOrthogonalProjection := by
  refine ⟨fun v ↦ ⟨(A.realSpectralPVM hA).proj σ hσ v, ⟨v, rfl⟩, ?_⟩⟩
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨w, rfl⟩
  have hsym : ⟪(A.realSpectralPVM hA).proj σ hσ w,
      v - (A.realSpectralPVM hA).proj σ hσ v⟫_ℂ =
      ⟪w, (A.realSpectralPVM hA).proj σ hσ (v - (A.realSpectralPVM hA).proj σ hσ v)⟫_ℂ :=
    ((A.realSpectralPVM hA).isSelfAdjoint_proj σ hσ).isSymmetric w
      (v - (A.realSpectralPVM hA).proj σ hσ v)
  change ⟪(A.realSpectralPVM hA).proj σ hσ w, v - (A.realSpectralPVM hA).proj σ hσ v⟫_ℂ = 0
  rw [hsym, ContinuousLinearMap.map_sub, (A.realSpectralPVM hA).proj_apply_proj, sub_self,
    inner_zero_right]

/-- For any Borel measurable set `σ ⊆ ℝ`, the orthogonal projection onto the spectral subspace
`LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap` is
`(A.realSpectralPVM hA).proj σ hσ`. -/
@[scoped simp]
theorem starProjection_range_realSpectralPVM_proj {σ : Set ℝ} (hσ : MeasurableSet σ) :
    (LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap).starProjection =
      (A.realSpectralPVM hA).proj σ hσ := by
  ext v
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨v, rfl⟩ ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨w, rfl⟩
  have hsym : ⟪(A.realSpectralPVM hA).proj σ hσ w,
      v - (A.realSpectralPVM hA).proj σ hσ v⟫_ℂ =
      ⟪w, (A.realSpectralPVM hA).proj σ hσ (v - (A.realSpectralPVM hA).proj σ hσ v)⟫_ℂ :=
    ((A.realSpectralPVM hA).isSelfAdjoint_proj σ hσ).isSymmetric w
      (v - (A.realSpectralPVM hA).proj σ hσ v)
  change ⟪(A.realSpectralPVM hA).proj σ hσ w, v - (A.realSpectralPVM hA).proj σ hσ v⟫_ℂ = 0
  rw [hsym, ContinuousLinearMap.map_sub, (A.realSpectralPVM hA).proj_apply_proj, sub_self,
    inner_zero_right]

/-- None of the spectral subspaces of `A` evolves in time: for any Borel measurable set `σ ⊆ ℝ` and
`t : ℝ`, `projectionPath` of `LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap`
remains equal to `(A.realSpectralPVM hA).proj σ hσ`. -/
theorem projectionPath_range_realSpectralPVM_proj {σ : Set ℝ} (hσ : MeasurableSet σ) (t : ℝ) :
    projectionPath A hA (LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap) t =
      (A.realSpectralPVM hA).proj σ hσ := by
  rw [projectionPath_def, starProjection_range_realSpectralPVM_proj A hA hσ]
  have hcomm : (schrodingerUnitary A hA t).comp ((A.realSpectralPVM hA).proj σ hσ) =
      ((A.realSpectralPVM hA).proj σ hσ).comp (schrodingerUnitary A hA t) :=
    (commute_realSpectralPVM_proj_schrodingerUnitary A hA hσ t).symm.eq
  rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc,
    schrodingerUnitary_comp_neg, ContinuousLinearMap.comp_id]

/-- None of the spectral subspaces of `A` evolves in time: for any Borel measurable set `σ ⊆ ℝ` and
`t : ℝ`, `subspacePath A hA (LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap) t`
equals `LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap`. -/
theorem subspacePath_range_realSpectralPVM_proj {σ : Set ℝ} (hσ : MeasurableSet σ) (t : ℝ) :
    subspacePath A hA (LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap) t =
      LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap := by
  rw [← range_projectionPath A hA
    (LinearMap.range ((A.realSpectralPVM hA).proj σ hσ).toLinearMap) t,
    projectionPath_range_realSpectralPVM_proj A hA hσ t]

end OffDiagAndReducing

/-! ### Lower bound on the evolution time $T_\theta$ (Corollary 3.9) -/

section EvolutionTimeLowerBound

variable (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P₀ : Submodule ℂ H) [P₀.HasOrthogonalProjection]
  (hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain)

/-- The maximal angle between `subspacePath A hA P₀ 0` and `subspacePath A hA P₀ t` equals
`P₀.maxPrincipalAngle (subspacePath A hA P₀ t)`. -/
theorem maxPrincipalAngle_subspacePath_zero_left (t : ℝ) :
    (subspacePath A hA P₀ 0).maxPrincipalAngle (subspacePath A hA P₀ t) =
      P₀.maxPrincipalAngle (subspacePath A hA P₀ t) := by
  simp only [Submodule.maxPrincipalAngle_def, Submodule.projectionGap_def,
    starProjection_subspacePath, projectionPath_zero]

/-- If at time `T_θ ≥ 0` the maximal angle `ϑ(P₀, P_{T_θ})` reaches at least `θ`, then
`θ ≤ commutatorNorm A hA P₀ hdom * T_θ`. -/
theorem commutatorNorm_mul_time_ge_of_le_maxPrincipalAngle
    (hcomm : IsBoundedCommutator A hA P₀ hdom) {θ T_θ : ℝ} (hT : 0 ≤ T_θ)
    (hθ_reach : θ ≤ P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ)) :
    θ ≤ commutatorNorm A hA P₀ hdom * T_θ := by
  have hbound := maxPrincipalAngle_subspacePath_le A hA P₀ hdom hcomm 0 T_θ
  rw [maxPrincipalAngle_subspacePath_zero_left, sub_zero, abs_of_nonneg hT] at hbound
  exact hθ_reach.trans hbound

/-- If `0 < θ`, `0 ≤ T_θ`, and `θ ≤ ϑ(P₀, P_{T_θ})`, then `0 < commutatorNorm A hA P₀ hdom` (and
`0 < T_θ`). -/
theorem commutatorNorm_pos_of_le_maxPrincipalAngle
    (hcomm : IsBoundedCommutator A hA P₀ hdom) {θ T_θ : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T_θ)
    (hθ_reach : θ ≤ P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ)) :
    0 < commutatorNorm A hA P₀ hdom := by
  have hprod : 0 < commutatorNorm A hA P₀ hdom * T_θ :=
    hθ.trans_le (commutatorNorm_mul_time_ge_of_le_maxPrincipalAngle A hA P₀ hdom hcomm hT hθ_reach)
  by_contra hnot
  have hle : commutatorNorm A hA P₀ hdom ≤ 0 := not_lt.1 hnot
  have h0 : commutatorNorm A hA P₀ hdom = 0 :=
    le_antisymm hle (commutatorNorm_nonneg A hA P₀ hdom)
  rw [h0, zero_mul] at hprod
  exact lt_irrefl 0 hprod

/-- **Quantum speed limit lower bound for `T_θ` in terms of `V_{A, P₀}`** (inequality version):
if `0 < θ ≤ π / 2`, `0 ≤ T_θ`, and `θ ≤ ϑ(P₀, P_{T_θ})`, then
`θ / commutatorNorm A hA P₀ hdom ≤ T_θ`. -/
theorem div_commutatorNorm_le_time_of_le_maxPrincipalAngle
    (hcomm : IsBoundedCommutator A hA P₀ hdom) {θ T_θ : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T_θ)
    (hθ_reach : θ ≤ P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ)) :
    θ / commutatorNorm A hA P₀ hdom ≤ T_θ := by
  have hV_pos := commutatorNorm_pos_of_le_maxPrincipalAngle A hA P₀ hdom hcomm hθ hT hθ_reach
  rw [div_le_iff₀ hV_pos, mul_comm]
  exact commutatorNorm_mul_time_ge_of_le_maxPrincipalAngle A hA P₀ hdom hcomm hT hθ_reach

/-- **Quantum speed limit lower bound for `T_θ` in terms of `V_{A, P₀}`** (exact-angle version):
if `0 < θ ≤ π / 2`, `0 ≤ T_θ`, and `ϑ(P₀, P_{T_θ}) = θ` (`\label{TtP}`), then
`0 < commutatorNorm A hA P₀ hdom` and `θ / commutatorNorm A hA P₀ hdom ≤ T_θ` (`\label{TtPb}`). -/
theorem div_commutatorNorm_le_time_of_maxPrincipalAngle_eq
    (hcomm : IsBoundedCommutator A hA P₀ hdom) {θ T_θ : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T_θ)
    (hθ_eq : P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ) = θ) :
    0 < commutatorNorm A hA P₀ hdom ∧ θ / commutatorNorm A hA P₀ hdom ≤ T_θ :=
  ⟨commutatorNorm_pos_of_le_maxPrincipalAngle A hA P₀ hdom hcomm hθ hT hθ_eq.ge,
    div_commutatorNorm_le_time_of_le_maxPrincipalAngle A hA P₀ hdom hcomm hθ hT hθ_eq.ge⟩

/-- When `commutatorNorm A hA P₀ hdom = 0` (so `P₀` is a reducing subspace of `A`), the maximal
angle `ϑ(P₀, P_t)` is identically `0` for all `t : ℝ`, so no finite time `T_θ` can reach any
positive angle `0 < θ` (corresponding to the convention `T_θ = ∞` in Footnote 2). -/
theorem not_exists_maxPrincipalAngle_eq_of_commutatorNorm_eq_zero
    (hcomm : IsBoundedCommutator A hA P₀ hdom) (hV0 : commutatorNorm A hA P₀ hdom = 0)
    {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ T_θ : ℝ, P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ) = θ := by
  rintro ⟨T_θ, hθ_eq⟩
  have hbound := maxPrincipalAngle_subspacePath_le A hA P₀ hdom hcomm 0 T_θ
  rw [maxPrincipalAngle_subspacePath_zero_left, hV0, zero_mul, hθ_eq] at hbound
  exact not_lt_of_ge hbound hθ

end EvolutionTimeLowerBound

end Papers.arxiv_2111_05677

end
