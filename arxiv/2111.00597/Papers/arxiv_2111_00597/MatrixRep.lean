module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2111_00597.ReducedTrajectories

/-!
# Reduced Basis Matrix-Vector Representation and Offline-Online Decomposition

Matrix-vector representation of the reduced basis (RB) first-order optimality system,
change-of-basis initial projection from the finite element (FE) space, and offline-online affine
decompositions of system matrices, observation vectors, and the quadratic cost functional from
Section 2.1.1 of Saskia Dietze and Martin A. Grepl, *"Reduced Order Model Predictive Control for
Parametrized Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`, updated
`2022-10-25`, compiled source `rb_mpc_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2111_00597.rbExpand`: basis expansion $\sum_{i=1}^N c_i \zeta_i$ in $Y$.
- `Papers.arxiv_2111_00597.ParabolicOcp.rbMassMatrix`, `rbObsMatrix`, `rbStiffnessMatrix`,
  `rbStepMatrix`, `rbControlMatrix`, `rbDesiredObsVec`, `rbDesiredObsGram`: RB matrices and data.
- `Papers.arxiv_2111_00597.ParabolicOcp.rbMassMatrix_mulVec_eq_iff_forall_mass`: equivalence of
  $M_N \underline{y}_N^0 = Z^T M \underline{y}_0$ with the Galerkin initial projection.
- `Papers.arxiv_2111_00597.ParabolicOcp.isReducedOptimalityTriple_rbExpand_iff`,
  `Papers.arxiv_2111_00597.ParabolicOcp.isReducedOptimalityTriple_rbExpand_pi_iff`:
  equivalence of `IsReducedOptimalityTriple` with `eq:RB_MVRepresentation`.
- `Papers.arxiv_2111_00597.ParabolicOcp.rbStiffnessMatrix_eq_sum_smul`,
  `rbDesiredObsVec_eq_sum_smul`, `obsInner_self_eq_dotProduct_rbDesiredObsGram`,
  `costFunctional_rbExpand_eq`, `costFunctional_rbExpand_affine_eq`: offline-online decompositions.

## Source correspondence

- `rb_mpc_arxiv.tex`: Section 2.1.1
  (`sec:Complexity_OffOnProcedure`, `eq:RB_MVRepresentation`, L591–654).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2111_00597

/-! ### 1. Reduced Basis Expansion and Span Characterization -/

section BasisExpansion

variable {Y : Type*} {N : ℕ}

section AddCommMonoid

variable [AddCommMonoid Y] [Module ℝ Y]

/-- Expansion of a coordinate vector `c : Fin N → ℝ` in `ζ : Fin N → Y` as `∑ i, c i • ζ i`. -/
def rbExpand (ζ : Fin N → Y) (c : Fin N → ℝ) : Y := ∑ i : Fin N, c i • ζ i

theorem rbExpand_def (ζ : Fin N → Y) (c : Fin N → ℝ) :
    rbExpand ζ c = ∑ i : Fin N, c i • ζ i := by rfl

@[simp, grind =]
theorem rbExpand_zero (ζ : Fin N → Y) : rbExpand ζ 0 = 0 := by simp [rbExpand_def]

theorem rbExpand_add (ζ : Fin N → Y) (c₁ c₂ : Fin N → ℝ) :
    rbExpand ζ (c₁ + c₂) = rbExpand ζ c₁ + rbExpand ζ c₂ := by
  simp only [rbExpand_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem rbExpand_smul (ζ : Fin N → Y) (r : ℝ) (c : Fin N → ℝ) :
    rbExpand ζ (r • c) = r • rbExpand ζ c := by
  simp only [rbExpand_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

@[simp, grind =] theorem rbExpand_single (ζ : Fin N → Y) (i : Fin N) (r : ℝ) :
    rbExpand ζ (Pi.single i r) = r • ζ i := by
  rw [rbExpand_def, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

theorem rbExpand_single_one (ζ : Fin N → Y) (i : Fin N) :
    rbExpand ζ (Pi.single i (1 : ℝ)) = ζ i := by simp

theorem rbExpand_mem_span (ζ : Fin N → Y) (c : Fin N → ℝ) :
    rbExpand ζ c ∈ Submodule.span ℝ (Set.range ζ) := by
  rw [rbExpand_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Membership in `Submodule.span ℝ (Set.range ζ)` is equivalent to representability by
`rbExpand ζ`. -/
theorem mem_span_iff_exists_rbExpand (ζ : Fin N → Y) {y : Y} :
    y ∈ Submodule.span ℝ (Set.range ζ) ↔ ∃ c : Fin N → ℝ, y = rbExpand ζ c := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup Y] [Module ℝ Y]

theorem rbExpand_neg (ζ : Fin N → Y) (c : Fin N → ℝ) : rbExpand ζ (-c) = -rbExpand ζ c := by
  simp only [rbExpand_def, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem rbExpand_sub (ζ : Fin N → Y) (c₁ c₂ : Fin N → ℝ) :
    rbExpand ζ (c₁ - c₂) = rbExpand ζ c₁ - rbExpand ζ c₂ := by
  simp only [rbExpand_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- When `ζ` is linearly independent, `rbExpand ζ` is injective. -/
theorem rbExpand_injective {ζ : Fin N → Y} (hli : LinearIndependent ℝ ζ) :
    Function.Injective (rbExpand ζ) := by
  intro c₁ c₂ h
  have h0 : ∑ i : Fin N, (c₁ i - c₂ i) • ζ i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact h
  exact funext fun i ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 i)

theorem rbExpand_inj {ζ : Fin N → Y} (hli : LinearIndependent ℝ ζ) {c₁ c₂ : Fin N → ℝ} :
    rbExpand ζ c₁ = rbExpand ζ c₂ ↔ c₁ = c₂ := (rbExpand_injective hli).eq_iff

/-- Every vector in `Submodule.span ℝ (Set.range ζ)` has a unique coordinate vector when `ζ` is
linearly independent. -/
theorem existsUnique_rbExpand_of_mem_span {ζ : Fin N → Y} (hli : LinearIndependent ℝ ζ)
    {y : Y} (hy : y ∈ Submodule.span ℝ (Set.range ζ)) : ∃! c : Fin N → ℝ, y = rbExpand ζ c := by
  obtain ⟨c, hc⟩ := (mem_span_iff_exists_rbExpand ζ).mp hy
  exact ⟨c, hc, fun c' hc' ↦ rbExpand_injective hli (hc'.symm.trans hc)⟩

private lemma forall_mem_span_eq_of_linearMap (ζ : Fin N → Y) (f g : Y →ₗ[ℝ] ℝ) :
    (∀ φ ∈ Submodule.span ℝ (Set.range ζ), f φ = g φ) ↔ ∀ i : Fin N, f (ζ i) = g (ζ i) := by
  refine ⟨fun h i ↦ h (ζ i) (Submodule.subset_span ⟨i, rfl⟩), fun h φ hφ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (mem_span_iff_exists_rbExpand ζ).mp hφ
  simp only [rbExpand_def, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (h i)

end AddCommGroup

end BasisExpansion

namespace ParabolicOcp

variable {Y H H_D : Type*} {m K N : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ParabolicOcp Y H H_D m)

/-! ### 2. Reduced Basis System Matrices and Observation Vectors -/

section SystemMatrices

/-- Reduced basis mass matrix `M_N ∈ ℝ^{N × N}` with entries `(M_N)_{ij} = m(ζ_j, ζ_i)`. -/
def rbMassMatrix (ζ : Fin N → Y) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gramMass S.embed.toLinearMap ζ

theorem rbMassMatrix_def (ζ : Fin N → Y) :
    S.rbMassMatrix ζ = Matrix.gramMass S.embed.toLinearMap ζ := by rfl

@[simp, grind =] theorem rbMassMatrix_apply (ζ : Fin N → Y) (i j : Fin N) :
    S.rbMassMatrix ζ i j = S.mass (ζ j) (ζ i) := by
  rw [rbMassMatrix_def, mass_def]; rfl

theorem isSymm_rbMassMatrix (ζ : Fin N → Y) : (S.rbMassMatrix ζ).IsSymm :=
  Matrix.isSymm_gramMass S.embed.toLinearMap ζ

theorem mulVec_rbMassMatrix_apply (ζ : Fin N → Y) (c : Fin N → ℝ) (i : Fin N) :
    (S.rbMassMatrix ζ *ᵥ c) i = S.mass (rbExpand ζ c) (ζ i) := by
  simp only [Matrix.mulVec, dotProduct, rbMassMatrix_apply, rbExpand_def, mass_def, map_sum,
    map_smul, sum_inner, real_inner_smul_left]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem dotProduct_mulVec_rbMassMatrix (ζ : Fin N → Y) (c d : Fin N → ℝ) :
    dotProduct c (S.rbMassMatrix ζ *ᵥ d) = S.mass (rbExpand ζ d) (rbExpand ζ c) := by
  rw [rbMassMatrix_def, Matrix.dotProduct_mulVec_gramMass, rbExpand_def, rbExpand_def, mass_def]
  rfl

theorem posSemidef_rbMassMatrix (ζ : Fin N → Y) : (S.rbMassMatrix ζ).PosSemidef :=
  Matrix.posSemidef_gramMass S.embed.toLinearMap ζ

/-- `M_N` is symmetric positive definite when `ζ` is linearly independent and `S.embed` is
injective on `Submodule.span ℝ (Set.range ζ)`. -/
theorem posDef_rbMassMatrix {ζ : Fin N → Y} (hli : LinearIndependent ℝ ζ)
    (hinj : Function.Injective (S.embed.toLinearMap.domRestrict (Submodule.span ℝ (Set.range ζ)))) :
    (S.rbMassMatrix ζ).PosDef := Matrix.posDef_gramMass hli hinj

theorem isUnit_rbMassMatrix {ζ : Fin N → Y} (hli : LinearIndependent ℝ ζ)
    (hinj : Function.Injective (S.embed.toLinearMap.domRestrict (Submodule.span ℝ (Set.range ζ)))) :
    IsUnit (S.rbMassMatrix ζ) := (S.posDef_rbMassMatrix hli hinj).isUnit

/-- Reduced basis observation matrix `D_N ∈ ℝ^{N × N}` with entries `(D_N)_{ij} = (ζ_j, ζ_i)_D`. -/
def rbObsMatrix (ζ : Fin N → Y) : Matrix (Fin N) (Fin N) ℝ := Matrix.gramMass S.obs.toLinearMap ζ

theorem rbObsMatrix_def (ζ : Fin N → Y) :
    S.rbObsMatrix ζ = Matrix.gramMass S.obs.toLinearMap ζ := by rfl

@[simp, grind =] theorem rbObsMatrix_apply (ζ : Fin N → Y) (i j : Fin N) :
    S.rbObsMatrix ζ i j = S.obsInner (ζ j) (ζ i) := by
  rw [rbObsMatrix_def, obsInner_def]; rfl

theorem isSymm_rbObsMatrix (ζ : Fin N → Y) : (S.rbObsMatrix ζ).IsSymm :=
  Matrix.isSymm_gramMass S.obs.toLinearMap ζ

theorem mulVec_rbObsMatrix_apply (ζ : Fin N → Y) (c : Fin N → ℝ) (i : Fin N) :
    (S.rbObsMatrix ζ *ᵥ c) i = S.obsInner (rbExpand ζ c) (ζ i) := by
  simp only [Matrix.mulVec, dotProduct, rbObsMatrix_apply, rbExpand_def, obsInner_def, map_sum,
    map_smul, sum_inner, real_inner_smul_left]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem dotProduct_mulVec_rbObsMatrix (ζ : Fin N → Y) (c d : Fin N → ℝ) :
    dotProduct c (S.rbObsMatrix ζ *ᵥ d) = S.obsInner (rbExpand ζ d) (rbExpand ζ c) := by
  rw [rbObsMatrix_def, Matrix.dotProduct_mulVec_gramMass, rbExpand_def, rbExpand_def, obsInner_def]
  rfl

theorem posSemidef_rbObsMatrix (ζ : Fin N → Y) : (S.rbObsMatrix ζ).PosSemidef :=
  Matrix.posSemidef_gramMass S.obs.toLinearMap ζ

/-- Reduced basis stiffness matrix `A_N ∈ ℝ^{N × N}` with entries `(A_N)_{ij} = a(ζ_j, ζ_i)`. -/
def rbStiffnessMatrix (ζ : Fin N → Y) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.galerkinStiffness S.a.toLinearMap₁₂ ζ

theorem rbStiffnessMatrix_def (ζ : Fin N → Y) :
    S.rbStiffnessMatrix ζ = Matrix.galerkinStiffness S.a.toLinearMap₁₂ ζ := by rfl

@[simp, grind =] theorem rbStiffnessMatrix_apply (ζ : Fin N → Y) (i j : Fin N) :
    S.rbStiffnessMatrix ζ i j = S.a (ζ j) (ζ i) := by rfl

theorem mulVec_rbStiffnessMatrix_apply (ζ : Fin N → Y) (c : Fin N → ℝ) (i : Fin N) :
    (S.rbStiffnessMatrix ζ *ᵥ c) i = S.a (rbExpand ζ c) (ζ i) :=
  Matrix.mulVec_galerkinStiffness_apply S.a.toLinearMap₁₂ ζ c i

theorem dotProduct_mulVec_rbStiffnessMatrix (ζ : Fin N → Y) (c d : Fin N → ℝ) :
    dotProduct c (S.rbStiffnessMatrix ζ *ᵥ d) = S.a (rbExpand ζ d) (rbExpand ζ c) :=
  Matrix.dotProduct_mulVec_galerkinStiffness S.a.toLinearMap₁₂ ζ c d

/-- Transpose matrix-vector action `(A_Nᵀ *ᵥ c)_i = a(ζ_i, rbExpand ζ c)`. -/
theorem transpose_mulVec_rbStiffnessMatrix_apply (ζ : Fin N → Y) (c : Fin N → ℝ) (i : Fin N) :
    ((S.rbStiffnessMatrix ζ)ᵀ *ᵥ c) i = S.a (ζ i) (rbExpand ζ c) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rbStiffnessMatrix_apply,
    rbExpand_def, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem dotProduct_mulVec_transpose_rbStiffnessMatrix (ζ : Fin N → Y) (c d : Fin N → ℝ) :
    dotProduct c ((S.rbStiffnessMatrix ζ)ᵀ *ᵥ d) = S.a (rbExpand ζ c) (rbExpand ζ d) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
    S.dotProduct_mulVec_rbStiffnessMatrix]

/-- Reduced basis implicit Euler step matrix `M_N + τ A_N` formed from `S.stepForm`. -/
def rbStepMatrix (ζ : Fin N → Y) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.galerkinStiffness S.stepForm.toLinearMap₁₂ ζ

theorem rbStepMatrix_def (ζ : Fin N → Y) :
    S.rbStepMatrix ζ = Matrix.galerkinStiffness S.stepForm.toLinearMap₁₂ ζ := by rfl

@[simp, grind =] theorem rbStepMatrix_apply (ζ : Fin N → Y) (i j : Fin N) :
    S.rbStepMatrix ζ i j = S.stepForm (ζ j) (ζ i) := by rfl

theorem rbStepMatrix_eq_add (ζ : Fin N → Y) :
    S.rbStepMatrix ζ = S.rbMassMatrix ζ + S.τ • S.rbStiffnessMatrix ζ := by
  ext i j; simp [stepForm_apply]

theorem transpose_rbStepMatrix_eq_add (ζ : Fin N → Y) :
    (S.rbStepMatrix ζ)ᵀ = S.rbMassMatrix ζ + S.τ • (S.rbStiffnessMatrix ζ)ᵀ := by
  rw [rbStepMatrix_eq_add, Matrix.transpose_add, Matrix.transpose_smul,
    (S.isSymm_rbMassMatrix ζ).eq]

theorem mulVec_rbStepMatrix_apply (ζ : Fin N → Y) (c : Fin N → ℝ) (i : Fin N) :
    (S.rbStepMatrix ζ *ᵥ c) i = S.mass (rbExpand ζ c) (ζ i) + S.τ * S.a (rbExpand ζ c) (ζ i) := by
  rw [rbStepMatrix_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, S.mulVec_rbMassMatrix_apply, S.mulVec_rbStiffnessMatrix_apply]

theorem transpose_mulVec_rbStepMatrix_apply (ζ : Fin N → Y) (c : Fin N → ℝ) (i : Fin N) :
    ((S.rbStepMatrix ζ)ᵀ *ᵥ c) i =
      S.mass (ζ i) (rbExpand ζ c) + S.τ * S.a (ζ i) (rbExpand ζ c) := by
  rw [transpose_rbStepMatrix_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, S.mulVec_rbMassMatrix_apply, S.mass_comm,
    S.transpose_mulVec_rbStiffnessMatrix_apply]

/-- Nonsingularity (`IsUnit`) of `M_N + τ A_N` whenever `ζ` is linearly independent. -/
theorem isUnit_rbStepMatrix {ζ : Fin N → Y} (hli : LinearIndependent ℝ ζ) :
    IsUnit (S.rbStepMatrix ζ) := by
  obtain ⟨α, hα, hcoer⟩ := S.isCoercive_stepForm; rw [rbStepMatrix_def]
  exact Matrix.isUnit_galerkinStiffness hli hα fun w _ ↦ by
    simpa only [sq, mul_assoc, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using hcoer w

/-- Nonsingularity (`IsUnit`) of `M_N + τ A_Nᵀ` whenever `ζ` is linearly independent. -/
theorem isUnit_rbStepMatrix_transpose {ζ : Fin N → Y} (hli : LinearIndependent ℝ ζ) :
    IsUnit (S.rbStepMatrix ζ)ᵀ := by
  obtain ⟨α, hα, hcoer⟩ := S.isCoercive_stepForm.flip
  have hmat : (S.rbStepMatrix ζ)ᵀ = Matrix.galerkinStiffness S.stepForm.flip.toLinearMap₁₂ ζ := by
    ext i j; simp [rbStepMatrix_apply]
  rw [hmat]; exact Matrix.isUnit_galerkinStiffness hli hα fun w _ ↦ by
    simpa only [sq, mul_assoc, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using hcoer w

/-- Reduced basis control matrix `B_N ∈ ℝ^{N × m}` with entries `(B_N)_{ij} = b_j(ζ_i)`. -/
def rbControlMatrix (ζ : Fin N → Y) : Matrix (Fin N) (Fin m) ℝ := Matrix.of fun i j ↦ S.b j (ζ i)

theorem rbControlMatrix_def (ζ : Fin N → Y) :
    S.rbControlMatrix ζ = Matrix.of fun i j ↦ S.b j (ζ i) := by rfl

@[simp, grind =] theorem rbControlMatrix_apply (ζ : Fin N → Y) (i : Fin N) (j : Fin m) :
    S.rbControlMatrix ζ i j = S.b j (ζ i) := by rfl

theorem mulVec_rbControlMatrix_apply (ζ : Fin N → Y) (u : EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    (S.rbControlMatrix ζ *ᵥ ⇑u) i = S.controlForm u (ζ i) := by
  simp only [Matrix.mulVec, dotProduct, rbControlMatrix_apply, controlForm_def]

theorem transpose_mulVec_rbControlMatrix (ζ : Fin N → Y) (c : Fin N → ℝ) (j : Fin m) :
    ((S.rbControlMatrix ζ)ᵀ *ᵥ c) j = S.controlAdjointVec (rbExpand ζ c) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rbControlMatrix_apply,
    controlAdjointVec_apply, rbExpand_def, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem toLp_transpose_mulVec_rbControlMatrix (ζ : Fin N → Y) (c : Fin N → ℝ) :
    WithLp.toLp 2 ((S.rbControlMatrix ζ)ᵀ *ᵥ c) = S.controlAdjointVec (rbExpand ζ c) := by
  ext j; exact S.transpose_mulVec_rbControlMatrix ζ c j

/-- Reduced basis desired-state observation vector `(Y_{d,N})_i = (y_d, ζ_i)_D`. -/
def rbDesiredObsVec (ζ : Fin N → Y) (y_d : Y) : Fin N → ℝ := fun i ↦ S.obsInner y_d (ζ i)

theorem rbDesiredObsVec_def (ζ : Fin N → Y) (y_d : Y) :
    S.rbDesiredObsVec ζ y_d = fun i ↦ S.obsInner y_d (ζ i) := by rfl

@[simp, grind =] theorem rbDesiredObsVec_apply (ζ : Fin N → Y) (y_d : Y) (i : Fin N) :
    S.rbDesiredObsVec ζ y_d i = S.obsInner y_d (ζ i) := by rfl

theorem rbDesiredObsVec_add (ζ : Fin N → Y) (y₁ y₂ : Y) :
    S.rbDesiredObsVec ζ (y₁ + y₂) = S.rbDesiredObsVec ζ y₁ + S.rbDesiredObsVec ζ y₂ := by
  ext i; exact S.obsInner_add_left y₁ y₂ (ζ i)

theorem rbDesiredObsVec_smul (ζ : Fin N → Y) (c : ℝ) (y_d : Y) :
    S.rbDesiredObsVec ζ (c • y_d) = c • S.rbDesiredObsVec ζ y_d := by
  ext i; simp [obsInner_def, real_inner_smul_left]

theorem rbDesiredObsVec_sum {ι : Type*} (s : Finset ι) (ζ : Fin N → Y) (f : ι → Y) :
    S.rbDesiredObsVec ζ (∑ q ∈ s, f q) = ∑ q ∈ s, S.rbDesiredObsVec ζ (f q) := by
  ext i; simp [obsInner_def, sum_inner]

theorem rbDesiredObsVec_sub_mulVec_rbObsMatrix_apply (ζ : Fin N → Y) (y_d : Y)
    (y_vec : Fin N → ℝ) (i : Fin N) :
    (S.rbDesiredObsVec ζ y_d - S.rbObsMatrix ζ *ᵥ y_vec) i =
      S.obsInner (y_d - rbExpand ζ y_vec) (ζ i) := by
  rw [Pi.sub_apply, rbDesiredObsVec_apply, mulVec_rbObsMatrix_apply, S.obsInner_sub_left]

/-- Offline Gram matrix `Y_{d,d} ∈ ℝ^{Q_{y_d} × Q_{y_d}}` with entries
`(Y_{d,d})_{pq} = (y_d^p, y_d^q)_D`. -/
def rbDesiredObsGram {Q_yd : ℕ} (y_d_q : Fin Q_yd → Y) : Matrix (Fin Q_yd) (Fin Q_yd) ℝ :=
  Matrix.of fun p q ↦ S.obsInner (y_d_q p) (y_d_q q)

theorem rbDesiredObsGram_def {Q_yd : ℕ} (y_d_q : Fin Q_yd → Y) :
    S.rbDesiredObsGram y_d_q = Matrix.of fun p q ↦ S.obsInner (y_d_q p) (y_d_q q) := by rfl

@[simp, grind =] theorem rbDesiredObsGram_apply {Q_yd : ℕ} (y_d_q : Fin Q_yd → Y) (p q : Fin Q_yd) :
    S.rbDesiredObsGram y_d_q p q = S.obsInner (y_d_q p) (y_d_q q) := by rfl

theorem rbDesiredObsGram_eq_rbObsMatrix {Q_yd : ℕ} (y_d_q : Fin Q_yd → Y) :
    S.rbDesiredObsGram y_d_q = S.rbObsMatrix y_d_q := by
  ext p q
  rw [rbDesiredObsGram_apply, rbObsMatrix_apply]
  exact S.obsInner_comm (y_d_q p) (y_d_q q)

theorem isSymm_rbDesiredObsGram {Q_yd : ℕ} (y_d_q : Fin Q_yd → Y) :
    (S.rbDesiredObsGram y_d_q).IsSymm := by
  rw [rbDesiredObsGram_eq_rbObsMatrix]; exact S.isSymm_rbObsMatrix y_d_q

theorem posSemidef_rbDesiredObsGram {Q_yd : ℕ} (y_d_q : Fin Q_yd → Y) :
    (S.rbDesiredObsGram y_d_q).PosSemidef := by
  rw [rbDesiredObsGram_eq_rbObsMatrix]; exact S.posSemidef_rbObsMatrix y_d_q

end SystemMatrices

/-! ### 3. Matrix-Vector Equivalence for the Reduced Optimality System -/

section MatrixVectorEquivalence

/-- Change-of-basis mass matrix identity `M_N = Z^T M Z` when `ζ_i = ∑ r, Z_{ri} ξ_r`. -/
theorem rbMassMatrix_eq_transpose_mul_fe {N_FE : ℕ} (ξ : Fin N_FE → Y) (ζ : Fin N → Y)
    (Z : Matrix (Fin N_FE) (Fin N) ℝ) (hZ : ∀ i, ζ i = ∑ r, Z r i • ξ r) :
    S.rbMassMatrix ζ = Zᵀ * Matrix.gramMass S.embed.toLinearMap ξ * Z := by
  ext i j
  simp only [rbMassMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.gramMass_apply,
    ContinuousLinearMap.coe_coe]
  rw [hZ j, hZ i, mass_def, map_sum, map_sum, sum_inner]
  simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Rowwise change-of-basis formula `(Z^T *ᵥ (M *ᵥ y₀_vec))_i = m(y₀, ζ_i)`. -/
theorem transpose_mulVec_feGramMass_mulVec {N_FE : ℕ} (ξ : Fin N_FE → Y) (ζ : Fin N → Y)
    (Z : Matrix (Fin N_FE) (Fin N) ℝ) (hZ : ∀ i, ζ i = ∑ r, Z r i • ξ r)
    (y₀_vec : Fin N_FE → ℝ) (y₀ : Y) (hy₀ : y₀ = ∑ r, y₀_vec r • ξ r) (i : Fin N) :
    (Zᵀ *ᵥ (Matrix.gramMass S.embed.toLinearMap ξ *ᵥ y₀_vec)) i = S.mass y₀ (ζ i) := by
  have hM : ∀ r, (Matrix.gramMass S.embed.toLinearMap ξ *ᵥ y₀_vec) r = S.mass y₀ (ξ r) := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.gramMass_apply, ContinuousLinearMap.coe_coe]
    rw [hy₀, mass_def, map_sum, sum_inner]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, real_inner_smul_left, mul_comm]
  have hrow : (Zᵀ *ᵥ (Matrix.gramMass S.embed.toLinearMap ξ *ᵥ y₀_vec)) i =
      ∑ r, Z r i * S.mass y₀ (ξ r) := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.transpose_apply, hM r]
  rw [hrow, hZ i, mass_def, map_sum, inner_sum]
  simp only [map_smul, real_inner_smul_right, mass_def]

/-- Direct matrix-vector equivalence for the variational initial condition without an FE basis. -/
theorem rbMassMatrix_mulVec_eq_mass_iff (ζ : Fin N → Y) (y₀ : Y) (c : Fin N → ℝ) :
    S.rbMassMatrix ζ *ᵥ c = (fun i ↦ S.mass y₀ (ζ i)) ↔
      ∀ φ ∈ Submodule.span ℝ (Set.range ζ), S.mass (rbExpand ζ c) φ = S.mass y₀ φ := by
  rw [funext_iff]; simp only [S.mulVec_rbMassMatrix_apply]
  simpa only [ContinuousLinearMap.coe_coe, massBilin_apply] using
    (forall_mem_span_eq_of_linearMap ζ (S.massBilin (rbExpand ζ c)).toLinearMap
      (S.massBilin y₀).toLinearMap).symm

/-- Equivalence between `M_N *ᵥ c = Zᵀ *ᵥ (M *ᵥ y₀_vec)` and the Galerkin initial projection
`∀ φ ∈ span(ζ), m(rbExpand ζ c, φ) = m(y₀, φ)`. -/
theorem rbMassMatrix_mulVec_eq_iff_forall_mass {N_FE : ℕ} (ξ : Fin N_FE → Y) (ζ : Fin N → Y)
    (Z : Matrix (Fin N_FE) (Fin N) ℝ) (hZ : ∀ i, ζ i = ∑ r, Z r i • ξ r)
    (y₀_vec : Fin N_FE → ℝ) (y₀ : Y) (hy₀ : y₀ = ∑ r, y₀_vec r • ξ r) (c : Fin N → ℝ) :
    S.rbMassMatrix ζ *ᵥ c = Zᵀ *ᵥ (Matrix.gramMass S.embed.toLinearMap ξ *ᵥ y₀_vec) ↔
      ∀ φ ∈ Submodule.span ℝ (Set.range ζ), S.mass (rbExpand ζ c) φ = S.mass y₀ φ := by
  rw [funext (S.transpose_mulVec_feGramMass_mulVec ξ ζ Z hZ y₀_vec y₀ hy₀),
    S.rbMassMatrix_mulVec_eq_mass_iff]

/-- Matrix-vector equivalence for the reduced basis discrete state equation. -/
theorem isReducedStateSolution_rbExpand_iff (ζ : Fin N → Y) (y₀ : Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (y_vec : Fin (K + 1) → Fin N → ℝ) :
    S.IsReducedStateSolution (Submodule.span ℝ (Set.range ζ)) y₀ u_N
        (fun k ↦ rbExpand ζ (y_vec k)) ↔
      (S.rbMassMatrix ζ *ᵥ y_vec 0 = fun i ↦ S.mass y₀ (ζ i)) ∧
        (∀ k : Fin K, (S.rbMassMatrix ζ + S.τ • S.rbStiffnessMatrix ζ) *ᵥ y_vec k.succ =
          S.rbMassMatrix ζ *ᵥ y_vec k.castSucc + S.τ • (S.rbControlMatrix ζ *ᵥ ⇑(u_N k))) := by
  rw [isReducedStateSolution_iff]
  have hinit := (S.rbMassMatrix_mulVec_eq_mass_iff ζ y₀ (y_vec 0)).symm
  have hstep : (∀ (k : Fin K) (φ : Y), φ ∈ Submodule.span ℝ (Set.range ζ) →
      S.mass (rbExpand ζ (y_vec k.succ) - rbExpand ζ (y_vec k.castSucc)) φ +
        S.τ * S.a (rbExpand ζ (y_vec k.succ)) φ = S.τ * S.controlForm (u_N k) φ) ↔
      ∀ k : Fin K, (S.rbMassMatrix ζ + S.τ • S.rbStiffnessMatrix ζ) *ᵥ y_vec k.succ =
        S.rbMassMatrix ζ *ᵥ y_vec k.castSucc + S.τ • (S.rbControlMatrix ζ *ᵥ ⇑(u_N k)) := by
    refine forall_congr' fun k ↦ ?_
    have hlin := forall_mem_span_eq_of_linearMap ζ
      (S.massBilin (rbExpand ζ (y_vec k.succ) - rbExpand ζ (y_vec k.castSucc)) +
        S.τ • S.a (rbExpand ζ (y_vec k.succ))).toLinearMap
      (S.τ • S.controlDual (u_N k)).toLinearMap
    simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, smul_eq_mul, massBilin_apply,
      controlDual_apply] at hlin
    rw [hlin, funext_iff]; refine forall_congr' fun i ↦ ?_
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      S.mulVec_rbMassMatrix_apply, S.mulVec_rbStiffnessMatrix_apply, S.mulVec_rbControlMatrix_apply,
      S.mass_sub_left]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨fun ⟨_, hi, hs⟩ ↦ ⟨hinit.mp hi, hstep.mp hs⟩,
    fun ⟨hi, hs⟩ ↦ ⟨fun k ↦ rbExpand_mem_span ζ (y_vec k), hinit.mpr hi, hstep.mpr hs⟩⟩

/-- Matrix-vector equivalence for the reduced basis discrete state equation
(`eq:RB_MVRepresentation` first and second equations), using the FE change-of-basis `Z`. -/
theorem isReducedStateSolution_rbExpand_fe_iff {N_FE : ℕ} (ξ : Fin N_FE → Y) (ζ : Fin N → Y)
    (Z : Matrix (Fin N_FE) (Fin N) ℝ) (hZ : ∀ i, ζ i = ∑ r, Z r i • ξ r)
    (y₀_vec : Fin N_FE → ℝ) (y₀ : Y) (hy₀ : y₀ = ∑ r, y₀_vec r • ξ r)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (y_vec : Fin (K + 1) → Fin N → ℝ) :
    S.IsReducedStateSolution (Submodule.span ℝ (Set.range ζ)) y₀ u_N
        (fun k ↦ rbExpand ζ (y_vec k)) ↔
      (S.rbMassMatrix ζ *ᵥ y_vec 0 = Zᵀ *ᵥ (Matrix.gramMass S.embed.toLinearMap ξ *ᵥ y₀_vec)) ∧
        (∀ k : Fin K, (S.rbMassMatrix ζ + S.τ • S.rbStiffnessMatrix ζ) *ᵥ y_vec k.succ =
          S.rbMassMatrix ζ *ᵥ y_vec k.castSucc + S.τ • (S.rbControlMatrix ζ *ᵥ ⇑(u_N k))) := by
  rw [S.isReducedStateSolution_rbExpand_iff, S.rbMassMatrix_mulVec_eq_mass_iff,
    S.rbMassMatrix_mulVec_eq_iff_forall_mass ξ ζ Z hZ y₀_vec y₀ hy₀]

private lemma adjoint_step_span_iff (ζ : Fin N → Y) (p_curr_vec p_next_vec y_curr_vec : Fin N → ℝ)
    (y_d_k : Y) (coeff : ℝ) :
    (∀ φ ∈ Submodule.span ℝ (Set.range ζ),
      S.mass φ (rbExpand ζ p_curr_vec - rbExpand ζ p_next_vec) +
        S.τ * S.a φ (rbExpand ζ p_curr_vec) =
          coeff * S.obsInner (y_d_k - rbExpand ζ y_curr_vec) φ) ↔
      (S.rbMassMatrix ζ + S.τ • (S.rbStiffnessMatrix ζ)ᵀ) *ᵥ p_curr_vec =
        S.rbMassMatrix ζ *ᵥ p_next_vec +
          coeff • (S.rbDesiredObsVec ζ y_d_k - S.rbObsMatrix ζ *ᵥ y_curr_vec) := by
  have hlin := forall_mem_span_eq_of_linearMap ζ
    (S.massBilin (rbExpand ζ p_curr_vec - rbExpand ζ p_next_vec) +
      S.τ • S.a.flip (rbExpand ζ p_curr_vec)).toLinearMap
    (coeff • S.obsDual (y_d_k - rbExpand ζ y_curr_vec)).toLinearMap
  have hcomm : ∀ x, S.mass (rbExpand ζ p_curr_vec - rbExpand ζ p_next_vec) x =
      S.mass x (rbExpand ζ p_curr_vec - rbExpand ζ p_next_vec) := fun x ↦ S.mass_comm _ x
  simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, smul_eq_mul, massBilin_apply,
    hcomm, ContinuousLinearMap.flip_apply, obsDual_apply] at hlin
  rw [hlin, funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    S.mulVec_rbMassMatrix_apply, S.transpose_mulVec_rbStiffnessMatrix_apply,
    S.rbDesiredObsVec_sub_mulVec_rbObsMatrix_apply, S.mass_sub_right, S.mass_comm (ζ i)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Matrix-vector equivalence for the reduced basis discrete adjoint equation
(`eq:RB_MVRepresentation` third and fourth equations), featuring `A_Nᵀ`. -/
theorem isReducedAdjointSolution_rbExpand_iff (ζ : Fin N → Y) (hK : 0 < K) (y_d : Fin K → Y)
    (y_vec : Fin (K + 1) → Fin N → ℝ) (p_vec : Fin K → Fin N → ℝ) :
    S.IsReducedAdjointSolution (Submodule.span ℝ (Set.range ζ)) hK y_d
        (fun k ↦ rbExpand ζ (y_vec k)) (fun k ↦ rbExpand ζ (p_vec k)) ↔
      (∀ (k : Fin K) (hk : k.val + 1 < K),
        (S.rbMassMatrix ζ + S.τ • (S.rbStiffnessMatrix ζ)ᵀ) *ᵥ p_vec k =
          S.rbMassMatrix ζ *ᵥ p_vec ⟨k.val + 1, hk⟩ +
            (S.τ * S.σ₁) • (S.rbDesiredObsVec ζ (y_d k) - S.rbObsMatrix ζ *ᵥ y_vec k.succ)) ∧
        ((S.rbMassMatrix ζ + S.τ • (S.rbStiffnessMatrix ζ)ᵀ) *ᵥ p_vec (lastStep hK) =
          (S.τ * S.σ₁ + S.σ₂) • (S.rbDesiredObsVec ζ (y_d (lastStep hK)) -
            S.rbObsMatrix ζ *ᵥ y_vec (Fin.last K))) := by
  rw [isReducedAdjointSolution_iff]
  have hlt := forall_congr' fun k : Fin K ↦ forall_congr' fun hk : k.val + 1 < K ↦
    S.adjoint_step_span_iff ζ (p_vec k) (p_vec ⟨k.val + 1, hk⟩) (y_vec k.succ) (y_d k)
      (S.τ * S.σ₁)
  have hlast := S.adjoint_step_span_iff ζ (p_vec (lastStep hK)) 0 (y_vec (Fin.last K))
    (y_d (lastStep hK)) (S.τ * S.σ₁ + S.σ₂)
  simp only [rbExpand_zero, sub_zero, Matrix.mulVec_zero, zero_add] at hlast
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hlt.mp h1, hlast.mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ rbExpand_mem_span ζ (p_vec k), hlt.mpr h1, hlast.mpr h2⟩⟩

private lemma inner_control_vi_term (ζ : Fin N → Y)
    (u_N_k u_d_k ψ_k : EuclideanSpace ℝ (Fin m)) (p_vec_k : Fin N → ℝ) :
    ⟪S.lam • (u_N_k - u_d_k) - S.controlAdjointVec (rbExpand ζ p_vec_k), ψ_k - u_N_k⟫_ℝ =
      dotProduct (S.lam • (⇑u_N_k - ⇑u_d_k) - (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec_k)
        (⇑ψ_k - ⇑u_N_k) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply,
    Pi.smul_apply, S.controlAdjointVec_apply, S.transpose_mulVec_rbControlMatrix]
  exact mul_comm _ _

/-- Matrix-vector equivalence for the control variational inequality over a general admissible
control set `U_ad`. -/
theorem isControlOptimal_rbExpand_iff (ζ : Fin N → Y)
    (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (p_vec : Fin K → Fin N → ℝ)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsControlOptimal U_ad u_d (fun k ↦ rbExpand ζ (p_vec k)) u_N ↔
      u_N ∈ U_ad ∧ ∀ ψ ∈ U_ad, 0 ≤ ∑ k : Fin K,
        dotProduct (S.lam • (⇑(u_N k) - ⇑(u_d k)) - (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec k)
          (⇑(ψ k) - ⇑(u_N k)) := by
  rw [isControlOptimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ψ _ ↦ ?_
  rw [controlInner_def, show ∑ k : Fin K, ⟪(S.lam • (u_N - u_d) -
        S.controlAdjoint (fun k ↦ rbExpand ζ (p_vec k))) k, (ψ - u_N) k⟫_ℝ =
      ∑ k : Fin K, dotProduct (S.lam • (⇑(u_N k) - ⇑(u_d k)) -
        (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec k) (⇑(ψ k) - ⇑(u_N k)) from
    Finset.sum_congr rfl fun k _ ↦ by simpa only [Pi.sub_apply, Pi.smul_apply,
      controlAdjoint_def] using S.inner_control_vi_term ζ (u_N k) (u_d k) (ψ k) (p_vec k)]
  exact mul_nonneg_iff_of_pos_left S.hτ_pos

/-- Pointwise-in-time matrix-vector equivalence for the control variational inequality
(`eq:RB_MVRepresentation` fifth equation) when `U_ad` factors across time steps as
`{u | ∀ k : Fin K, u k ∈ U_k k}`. -/
theorem isControlOptimal_rbExpand_pi_iff (ζ : Fin N → Y)
    (U_k : Fin K → Set (EuclideanSpace ℝ (Fin m)))
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (p_vec : Fin K → Fin N → ℝ)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsControlOptimal {u | ∀ k : Fin K, u k ∈ U_k k} u_d (fun k ↦ rbExpand ζ (p_vec k)) u_N ↔
      ∀ k : Fin K, u_N k ∈ U_k k ∧ ∀ ψ_k ∈ U_k k,
        0 ≤ dotProduct (S.lam • (⇑(u_N k) - ⇑(u_d k)) - (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec k)
          (⇑ψ_k - ⇑(u_N k)) := by
  rw [S.isControlOptimal_rbExpand_iff]; constructor
  · rintro ⟨hu_mem, hvi⟩ k; refine ⟨hu_mem k, fun ψ_k hψ_k ↦ ?_⟩
    have hupd : Function.update u_N k ψ_k ∈ {u | ∀ j : Fin K, u j ∈ U_k j} := fun j ↦ by
      rw [Function.update_apply]; split_ifs with hj; exacts [hj ▸ hψ_k, hu_mem j]
    have hsingle : ∑ j : Fin K,
          dotProduct (S.lam • (⇑(u_N j) - ⇑(u_d j)) - (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec j)
            (⇑(Function.update u_N k ψ_k j) - ⇑(u_N j)) =
        dotProduct (S.lam • (⇑(u_N k) - ⇑(u_d k)) - (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec k)
          (⇑ψ_k - ⇑(u_N k)) := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Function.update_of_ne hj]) (by simp)]
      simp
    simpa only [hsingle] using hvi (Function.update u_N k ψ_k) hupd
  · intro h; exact ⟨fun k ↦ (h k).1, fun ψ hψ ↦ Finset.sum_nonneg fun k _ ↦ (h k).2 (ψ k) (hψ k)⟩

/-- Specialization of `isControlOptimal_rbExpand_pi_iff` to box constraints
`admissibleSet u_a u_b`. -/
theorem isControlOptimal_rbExpand_admissibleSet_iff (ζ : Fin N → Y)
    (u_a u_b u_d : Fin K → EuclideanSpace ℝ (Fin m)) (p_vec : Fin K → Fin N → ℝ)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsControlOptimal (admissibleSet u_a u_b) u_d (fun k ↦ rbExpand ζ (p_vec k)) u_N ↔
      ∀ k : Fin K, (∀ j : Fin m, u_a k j ≤ u_N k j ∧ u_N k j ≤ u_b k j) ∧
        ∀ ψ_k : EuclideanSpace ℝ (Fin m), (∀ j : Fin m, u_a k j ≤ ψ_k j ∧ ψ_k j ≤ u_b k j) →
          0 ≤ dotProduct (S.lam • (⇑(u_N k) - ⇑(u_d k)) - (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec k)
            (⇑ψ_k - ⇑(u_N k)) := by
  have hset : admissibleSet u_a u_b = {u | ∀ k : Fin K, u k ∈ {z : EuclideanSpace ℝ (Fin m) |
      ∀ j : Fin m, u_a k j ≤ z j ∧ z j ≤ u_b k j}} := by ext u; simp [mem_admissibleSet_iff]
  rw [hset]; exact S.isControlOptimal_rbExpand_pi_iff ζ _ u_d p_vec u_N

/-- Full matrix-vector equivalence for the reduced basis first-order optimality triple
(`eq:RB_MVRepresentation`) over a general admissible set `U_ad` and FE change-of-basis `Z`. -/
theorem isReducedOptimalityTriple_rbExpand_iff {N_FE : ℕ} (ξ : Fin N_FE → Y) (ζ : Fin N → Y)
    (Z : Matrix (Fin N_FE) (Fin N) ℝ) (hZ : ∀ i, ζ i = ∑ r, Z r i • ξ r) (hK : 0 < K)
    (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))) (y₀_vec : Fin N_FE → ℝ) (y₀ : Y)
    (hy₀ : y₀ = ∑ r, y₀_vec r • ξ r) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_vec : Fin (K + 1) → Fin N → ℝ) (p_vec : Fin K → Fin N → ℝ)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsReducedOptimalityTriple (Submodule.span ℝ (Set.range ζ)) hK U_ad y₀ y_d u_d
        (fun k ↦ rbExpand ζ (y_vec k)) (fun k ↦ rbExpand ζ (p_vec k)) u_N ↔
      (S.rbMassMatrix ζ *ᵥ y_vec 0 = Zᵀ *ᵥ (Matrix.gramMass S.embed.toLinearMap ξ *ᵥ y₀_vec)) ∧
        (∀ k : Fin K, (S.rbMassMatrix ζ + S.τ • S.rbStiffnessMatrix ζ) *ᵥ y_vec k.succ =
          S.rbMassMatrix ζ *ᵥ y_vec k.castSucc + S.τ • (S.rbControlMatrix ζ *ᵥ ⇑(u_N k))) ∧
        (∀ (k : Fin K) (hk : k.val + 1 < K),
          (S.rbMassMatrix ζ + S.τ • (S.rbStiffnessMatrix ζ)ᵀ) *ᵥ p_vec k =
            S.rbMassMatrix ζ *ᵥ p_vec ⟨k.val + 1, hk⟩ + (S.τ * S.σ₁) •
              (S.rbDesiredObsVec ζ (y_d k) - S.rbObsMatrix ζ *ᵥ y_vec k.succ)) ∧
        ((S.rbMassMatrix ζ + S.τ • (S.rbStiffnessMatrix ζ)ᵀ) *ᵥ p_vec (lastStep hK) =
          (S.τ * S.σ₁ + S.σ₂) • (S.rbDesiredObsVec ζ (y_d (lastStep hK)) -
            S.rbObsMatrix ζ *ᵥ y_vec (Fin.last K))) ∧
        u_N ∈ U_ad ∧ (∀ ψ ∈ U_ad, 0 ≤ ∑ k : Fin K,
          dotProduct (S.lam • (⇑(u_N k) - ⇑(u_d k)) - (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec k)
            (⇑(ψ k) - ⇑(u_N k))) := by
  rw [isReducedOptimalityTriple_iff,
    S.isReducedStateSolution_rbExpand_fe_iff ξ ζ Z hZ y₀_vec y₀ hy₀,
    S.isReducedAdjointSolution_rbExpand_iff, S.isControlOptimal_rbExpand_iff]; tauto

/-- Full matrix-vector equivalence for `IsReducedOptimalityTriple` (`eq:RB_MVRepresentation`)
with time-step-decomposed admissible control sets `U_k : Fin K → Set (EuclideanSpace ℝ (Fin m))`. -/
theorem isReducedOptimalityTriple_rbExpand_pi_iff {N_FE : ℕ} (ξ : Fin N_FE → Y) (ζ : Fin N → Y)
    (Z : Matrix (Fin N_FE) (Fin N) ℝ) (hZ : ∀ i, ζ i = ∑ r, Z r i • ξ r) (hK : 0 < K)
    (U_k : Fin K → Set (EuclideanSpace ℝ (Fin m))) (y₀_vec : Fin N_FE → ℝ) (y₀ : Y)
    (hy₀ : y₀ = ∑ r, y₀_vec r • ξ r) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_vec : Fin (K + 1) → Fin N → ℝ) (p_vec : Fin K → Fin N → ℝ)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsReducedOptimalityTriple (Submodule.span ℝ (Set.range ζ)) hK
        {u | ∀ k : Fin K, u k ∈ U_k k} y₀ y_d u_d
        (fun k ↦ rbExpand ζ (y_vec k)) (fun k ↦ rbExpand ζ (p_vec k)) u_N ↔
      (S.rbMassMatrix ζ *ᵥ y_vec 0 = Zᵀ *ᵥ (Matrix.gramMass S.embed.toLinearMap ξ *ᵥ y₀_vec)) ∧
        (∀ k : Fin K, (S.rbMassMatrix ζ + S.τ • S.rbStiffnessMatrix ζ) *ᵥ y_vec k.succ =
          S.rbMassMatrix ζ *ᵥ y_vec k.castSucc + S.τ • (S.rbControlMatrix ζ *ᵥ ⇑(u_N k))) ∧
        (∀ (k : Fin K) (hk : k.val + 1 < K),
          (S.rbMassMatrix ζ + S.τ • (S.rbStiffnessMatrix ζ)ᵀ) *ᵥ p_vec k =
            S.rbMassMatrix ζ *ᵥ p_vec ⟨k.val + 1, hk⟩ + (S.τ * S.σ₁) •
              (S.rbDesiredObsVec ζ (y_d k) - S.rbObsMatrix ζ *ᵥ y_vec k.succ)) ∧
        ((S.rbMassMatrix ζ + S.τ • (S.rbStiffnessMatrix ζ)ᵀ) *ᵥ p_vec (lastStep hK) =
          (S.τ * S.σ₁ + S.σ₂) • (S.rbDesiredObsVec ζ (y_d (lastStep hK)) -
            S.rbObsMatrix ζ *ᵥ y_vec (Fin.last K))) ∧
        (∀ k : Fin K, u_N k ∈ U_k k ∧ ∀ ψ_k ∈ U_k k,
          0 ≤ dotProduct (S.lam • (⇑(u_N k) - ⇑(u_d k)) - (S.rbControlMatrix ζ)ᵀ *ᵥ p_vec k)
            (⇑ψ_k - ⇑(u_N k))) := by
  rw [isReducedOptimalityTriple_iff,
    S.isReducedStateSolution_rbExpand_fe_iff ξ ζ Z hZ y₀_vec y₀ hy₀,
    S.isReducedAdjointSolution_rbExpand_iff, S.isControlOptimal_rbExpand_pi_iff]; tauto

end MatrixVectorEquivalence

/-! ### 4. Offline-Online Affine Decompositions and Quadratic Cost Functional -/

section OfflineOnlineDecomposition

/-- Affine parameter decomposition of `rbStiffnessMatrix`: if `S.a = ∑ q, Θ_a q • a_q q`,
then `A_N = ∑ q, Θ_a q • A_N^q`. -/
theorem rbStiffnessMatrix_eq_sum_smul {Q_a : ℕ} (ζ : Fin N → Y) (Θ_a : Fin Q_a → ℝ)
    (a_q : Fin Q_a → (Y →L[ℝ] Y →L[ℝ] ℝ)) (ha : S.a = ∑ q, Θ_a q • a_q q) :
    S.rbStiffnessMatrix ζ =
      ∑ q : Fin Q_a, Θ_a q • Matrix.galerkinStiffness (a_q q).toLinearMap₁₂ ζ := by
  ext i j
  simp only [rbStiffnessMatrix_apply, ha, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.galerkinStiffness_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- Pointwise affine decomposition of `rbStiffnessMatrix` from bilinear forms `a_q`. -/
theorem rbStiffnessMatrix_eq_sum_smul_of_apply {Q_a : ℕ} (ζ : Fin N → Y) (Θ_a : Fin Q_a → ℝ)
    (a_q : Fin Q_a → (Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ)) (ha : ∀ w v, S.a w v = ∑ q, Θ_a q * a_q q w v) :
    S.rbStiffnessMatrix ζ = ∑ q : Fin Q_a, Θ_a q • Matrix.galerkinStiffness (a_q q) ζ := by
  ext i j; simp only [rbStiffnessMatrix_apply, ha, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.galerkinStiffness_apply]

/-- Affine decomposition of the implicit Euler step matrix `M_N + τ A_N`. -/
theorem rbStepMatrix_eq_affine {Q_a : ℕ} (ζ : Fin N → Y) (Θ_a : Fin Q_a → ℝ)
    (a_q : Fin Q_a → (Y →L[ℝ] Y →L[ℝ] ℝ)) (ha : S.a = ∑ q, Θ_a q • a_q q) :
    S.rbStepMatrix ζ = S.rbMassMatrix ζ +
      S.τ • ∑ q : Fin Q_a, Θ_a q • Matrix.galerkinStiffness (a_q q).toLinearMap₁₂ ζ := by
  rw [S.rbStepMatrix_eq_add, S.rbStiffnessMatrix_eq_sum_smul ζ Θ_a a_q ha]

/-- Affine decomposition of `rbDesiredObsVec` when `y_d_val = ∑ q, Θ_yd q • y_d_q q`. -/
theorem rbDesiredObsVec_eq_sum_smul {Q_yd : ℕ} (ζ : Fin N → Y) (Θ_yd : Fin Q_yd → ℝ)
    (y_d_q : Fin Q_yd → Y) (y_d_val : Y) (hy_d : y_d_val = ∑ q, Θ_yd q • y_d_q q) :
    S.rbDesiredObsVec ζ y_d_val = ∑ q : Fin Q_yd, Θ_yd q • S.rbDesiredObsVec ζ (y_d_q q) := by
  rw [hy_d, S.rbDesiredObsVec_sum]
  exact Finset.sum_congr rfl fun q _ ↦ S.rbDesiredObsVec_smul ζ (Θ_yd q) (y_d_q q)

/-- Offline-online quadratic form identity `obsInner y_d_val y_d_val = Θ_yd ⬝ᵥ (Y_{d,d} *ᵥ Θ_yd)`
when `y_d_val = ∑ q, Θ_yd q • y_d_q q`. -/
theorem obsInner_self_eq_dotProduct_rbDesiredObsGram {Q_yd : ℕ} (Θ_yd : Fin Q_yd → ℝ)
    (y_d_q : Fin Q_yd → Y) (y_d_val : Y) (hy_d : y_d_val = ∑ q, Θ_yd q • y_d_q q) :
    S.obsInner y_d_val y_d_val = dotProduct Θ_yd (S.rbDesiredObsGram y_d_q *ᵥ Θ_yd) := by
  rw [hy_d, obsInner_def, map_sum, sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [map_smul, real_inner_smul_left, inner_sum, real_inner_smul_right, Matrix.mulVec,
    dotProduct, rbDesiredObsGram_apply, obsInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

theorem dotProduct_rbDesiredObsGram_eq_sum {Q_yd : ℕ} (Θ_yd : Fin Q_yd → ℝ)
    (y_d_q : Fin Q_yd → Y) :
    dotProduct Θ_yd (S.rbDesiredObsGram y_d_q *ᵥ Θ_yd) =
      ∑ p : Fin Q_yd, ∑ q : Fin Q_yd, Θ_yd p * Θ_yd q * S.rbDesiredObsGram y_d_q p q := by
  simp only [dotProduct, Matrix.mulVec, rbDesiredObsGram_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Single-step quadratic expansion of the observation error `|rbExpand ζ c - y_d_k|_D²`. -/
theorem obsInner_rbExpand_sub_self (ζ : Fin N → Y) (y_d_k : Y) (c : Fin N → ℝ) :
    S.obsInner (rbExpand ζ c - y_d_k) (rbExpand ζ c - y_d_k) =
      dotProduct c (S.rbObsMatrix ζ *ᵥ c) - 2 * dotProduct (S.rbDesiredObsVec ζ y_d_k) c +
        S.obsInner y_d_k y_d_k := by
  have hcross : S.obsInner y_d_k (rbExpand ζ c) = dotProduct (S.rbDesiredObsVec ζ y_d_k) c := by
    simp only [obsInner_def, rbExpand_def, map_sum, map_smul, inner_sum, real_inner_smul_right,
      dotProduct, rbDesiredObsVec_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [obsInner_def, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (S.obs y_d_k) (S.obs (rbExpand ζ c))]
  simp only [← obsInner_def, ← S.dotProduct_mulVec_rbObsMatrix ζ c c, hcross]; ring

/-- Quadratic matrix-vector evaluation of the finite-horizon cost functional `J(y_N, u_N; μ)`. -/
theorem costFunctional_rbExpand_eq (hK : 0 < K) (ζ : Fin N → Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_vec : Fin (K + 1) → Fin N → ℝ)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.costFunctional hK y_d u_d (fun j ↦ rbExpand ζ (y_vec j)) u_N =
      (S.σ₁ / 2) * S.τ * ∑ k : Fin K,
          (dotProduct (y_vec k.succ) (S.rbObsMatrix ζ *ᵥ y_vec k.succ) -
            2 * dotProduct (S.rbDesiredObsVec ζ (y_d k)) (y_vec k.succ) +
            S.obsInner (y_d k) (y_d k)) +
        (S.σ₂ / 2) * (dotProduct (y_vec (Fin.last K)) (S.rbObsMatrix ζ *ᵥ y_vec (Fin.last K)) -
          2 * dotProduct (S.rbDesiredObsVec ζ (y_d (lastStep hK))) (y_vec (Fin.last K)) +
          S.obsInner (y_d (lastStep hK)) (y_d (lastStep hK))) +
        (S.lam / 2) * controlNormSq S.τ (u_N - u_d) := by
  rw [costFunctional_def]; simp only [S.obsInner_rbExpand_sub_self]

/-- Full offline-online affine-decomposed quadratic evaluation of the reduced basis cost
functional (`rb_mpc_arxiv.tex`, L640–650) when `y_d k = ∑ q, Θ_yd k q • y_d_q q`. -/
theorem costFunctional_rbExpand_affine_eq (hK : 0 < K) {Q_yd : ℕ} (ζ : Fin N → Y)
    (y_d : Fin K → Y) (Θ_yd : Fin K → Fin Q_yd → ℝ) (y_d_q : Fin Q_yd → Y)
    (hy_d : ∀ k, y_d k = ∑ q, Θ_yd k q • y_d_q q)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_vec : Fin (K + 1) → Fin N → ℝ)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.costFunctional hK y_d u_d (fun j ↦ rbExpand ζ (y_vec j)) u_N =
      (S.σ₁ / 2) * S.τ * ∑ k : Fin K,
          (dotProduct (y_vec k.succ) (S.rbObsMatrix ζ *ᵥ y_vec k.succ) -
            2 * dotProduct (∑ q : Fin Q_yd, Θ_yd k q • S.rbDesiredObsVec ζ (y_d_q q))
              (y_vec k.succ) + dotProduct (Θ_yd k) (S.rbDesiredObsGram y_d_q *ᵥ Θ_yd k)) +
        (S.σ₂ / 2) * (dotProduct (y_vec (Fin.last K)) (S.rbObsMatrix ζ *ᵥ y_vec (Fin.last K)) -
          2 * dotProduct (∑ q : Fin Q_yd,
              Θ_yd (lastStep hK) q • S.rbDesiredObsVec ζ (y_d_q q)) (y_vec (Fin.last K)) +
          dotProduct (Θ_yd (lastStep hK)) (S.rbDesiredObsGram y_d_q *ᵥ Θ_yd (lastStep hK))) +
        (S.lam / 2) * controlNormSq S.τ (u_N - u_d) := by
  rw [S.costFunctional_rbExpand_eq]
  simp only [fun k ↦ S.rbDesiredObsVec_eq_sum_smul ζ (Θ_yd k) y_d_q (y_d k) (hy_d k),
    fun k ↦ S.obsInner_self_eq_dotProduct_rbDesiredObsGram (Θ_yd k) y_d_q (y_d k) (hy_d k)]

end OfflineOnlineDecomposition

end ParabolicOcp

end Papers.arxiv_2111_00597
