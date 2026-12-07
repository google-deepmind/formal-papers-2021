module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Miao, Gong Cheng, Jr-Shin Li, "On
   Uniform Ensemble Controllability of Diagonalizable Linear Ensemble Systems",
   arXiv:2112.14301, https://arxiv.org/abs/2112.14301. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.LinearAlgebra.Matrix.RealJordan
public import PaperLib.Optimization.Control.Controllability.PiecewiseConstant
public import PaperLib.Topology.ContinuousMap.ModuleStoneWeierstrass

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Definitions and Spectral Fiber Constructions for Diagonalizable Linear Ensembles

This module formalizes the core definitions, spectral preimage fibers, subensemble systems, and
ensemble controllability matrices of Wei Miao, Gong Cheng, and Jr-Shin Li, *On Uniform Ensemble
Controllability of Diagonalizable Linear Ensemble Systems* (`arXiv:2112.14301`, Sections 2–3):

1. **Real Jordan ensemble systems and adjoint drift**: the parameter-varying drift matrix
   `realJordanDrift` $A(\beta) = \mathrm{diag}(\lambda_1(\beta), \dots, \lambda_r(\beta),
   G_1(\beta), \dots, G_l(\beta))$, its block-transposed adjoint drift `realJordanAdjointDrift`
   $A^*(\beta) = A(\beta)^\top$, and left-multiplication invariance
   `IsAdjointInvariantReachableSpan` of the ensemble Krylov span $\mathcal{L}$.
2. **Complex spectrum union and spectral preimage fibers**: the ensemble spectrum
   `complexSpectrumUnion` $\mathcal{K} \subset \mathbb{C}$, the fiber `eigenvalueFiber`
   $\gamma^{-1}(\eta) \subseteq K$, finite-to-one eigenvalue conditions
   `IsFiniteToOneEigenvalues`, fiber cardinality $\kappa(\eta)$, and exact agreement with
   pointwise complex matrix spectra.
3. **Subensemble systems and ensemble controllability matrices**: the induced finite-dimensional
   subsystem `(ensembleSubDrift, ensembleSubInput)` on $\mathbb{R}^{n\kappa(\eta)}$, the ensemble
   controllability matrix `ensembleControllabilityMatrix` $G(\eta)$, the scalar $s$-separation
   matrix `scalarSeparationMatrix` $D(s)$, and the diagonal RR-ensemble induced system.
4. **Module Stone–Weierstrass bridges**: direct specialization of `ContinuousMap.EquivMod`,
   `ContinuousMap.IsSubalgebraModule`, `ContinuousMap.IsLocalizableBy`, and the real/complex
   Nachbin–Prolla Stone–Weierstrass theorems to compact parameter ensembles.

## Main declarations

* `Papers.arxiv_2112_14301.realJordanDrift`, `Papers.arxiv_2112_14301.realJordanAdjointDrift`,
  `Papers.arxiv_2112_14301.IsAdjointInvariantReachableSpan`.
* `Papers.arxiv_2112_14301.complexSpectrumUnion`, `Papers.arxiv_2112_14301.eigenvalueFiber`,
  `Papers.arxiv_2112_14301.IsFiniteToOneEigenvalues`,
  `Papers.arxiv_2112_14301.eigenvalueFiberCard`.
* `Papers.arxiv_2112_14301.ensembleSubDrift`, `Papers.arxiv_2112_14301.ensembleSubInput`,
  `Papers.arxiv_2112_14301.ensembleControllabilityMatrix`,
  `Papers.arxiv_2112_14301.isControllable_subensemble_iff_rank_eq`.
* `Papers.arxiv_2112_14301.scalarSeparationMatrix`,
  `Papers.arxiv_2112_14301.diagonalInducedDrift`,
  `Papers.arxiv_2112_14301.diagonalInducedInput`.

## Source correspondence

Corresponds to `SICON_UEC_complex_eigenvalues.tex`
(`arXiv:2112.14301`):
* Section 2, Definition 2.1 & Eq. (2.1):
  `Dynamics.IsUniformlyEnsembleControllable`,
  `Dynamics.isUniformlyEnsembleControllable_iff_linearEquiv_norm`.
* Section 2, Eqs. (2.2)–(2.3):
  `Papers.arxiv_2112_14301.scalarSeparationMatrix`.
* Section 2, Eq. (2.4):
  `Papers.arxiv_2112_14301.diagonalInducedDrift`,
  `Papers.arxiv_2112_14301.diagonalInducedInput`.
* Section 3, Definitions 3.1–3.3, Theorem 3.4, Remark 3.5, Lemma 3.6, Corollary 3.7:
  `Papers.arxiv_2112_14301.module_stoneWeierstrass_real`,
  `Papers.arxiv_2112_14301.complex_module_iff_realPart`,
  `Papers.arxiv_2112_14301.module_stoneWeierstrass_complex`.
* Section 3, Eqs. (3.1)–(3.2):
  `Papers.arxiv_2112_14301.realJordanDrift`, `Papers.arxiv_2112_14301.realJordanAdjointDrift`,
  `Papers.arxiv_2112_14301.IsAdjointInvariantReachableSpan`.
* Section 3, Eq. (3.3) & ensemble controllability matrix $G(\eta)$:
  `Papers.arxiv_2112_14301.complexSpectrumUnion`, `Papers.arxiv_2112_14301.eigenvalueFiber`,
  `Papers.arxiv_2112_14301.ensembleSubDrift`, `Papers.arxiv_2112_14301.ensembleSubInput`,
  `Papers.arxiv_2112_14301.ensembleControllabilityMatrix`,
  `Papers.arxiv_2112_14301.isControllable_subensemble_iff_rank_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14301

open ContinuousMap Dynamics Matrix Set Topology

/-! ### 1. Real Jordan ensemble drift, adjoint operator, and Krylov invariance -/

section RealJordanEnsemble

variable {K : Type*} [TopologicalSpace K] {r l : ℕ}

/-- Continuous parameter-varying drift matrix in real Jordan canonical form
$A(\beta) = \mathrm{diag}(\lambda_1(\beta), \dots, \lambda_r(\beta),
G_1(\beta), \dots, G_l(\beta)) \in M_{r + 2l}(\mathbb{R})$. -/
@[expose] def realJordanDrift (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) :
    C(K, Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) ℝ) where
  toFun β := Matrix.realJordanFin (fun i ↦ lam i β) (fun j ↦ α j β) (fun j ↦ ω j β)
  continuous_toFun := by
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    simp only [Matrix.realJordanFin_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.realJordanSum_def]
    rcases (Matrix.realJordanIndexEquiv r l).symm p with i₁ | ⟨j₁, k₁⟩ <;>
      rcases (Matrix.realJordanIndexEquiv r l).symm q with i₂ | ⟨j₂, k₂⟩
    · by_cases hi : i₁ = i₂
      · subst hi; simpa using (lam i₁).continuous
      · simp [hi, continuous_const]
    · simp [continuous_const]
    · simp [continuous_const]
    · by_cases hj : j₁ = j₂
      · subst hj
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [(α j₁).continuous, (ω j₁).continuous]
      · simp [Matrix.blockDiagonal_apply, hj, continuous_const]

/-- Definitional evaluation of `realJordanDrift`. -/
theorem realJordanDrift_def (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) (β : K) :
    realJordanDrift lam α ω β =
      Matrix.realJordanFin (fun i ↦ lam i β) (fun j ↦ α j β) (fun j ↦ ω j β) := rfl

@[simp, grind =]
lemma realJordanDrift_apply (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) (β : K) :
    realJordanDrift lam α ω β =
      Matrix.realJordanFin (fun i ↦ lam i β) (fun j ↦ α j β) (fun j ↦ ω j β) := rfl

/-- Adjoint real Jordan drift matrix
$A^*(\beta) = \mathrm{diag}(\lambda_1(\beta), \dots, \lambda_r(\beta),
G_1^*(\beta), \dots, G_l^*(\beta))$, obtained by negating the frequencies $\omega_j$. -/
@[expose] def realJordanAdjointDrift (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) :
    C(K, Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) ℝ) :=
  realJordanDrift lam α (fun j ↦ -ω j)

/-- Definitional expansion of `realJordanAdjointDrift`. -/
theorem realJordanAdjointDrift_def (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) :
    realJordanAdjointDrift lam α ω = realJordanDrift lam α (fun j ↦ -ω j) := rfl

/-- At every parameter $\beta \in K$, `realJordanAdjointDrift lam α ω β` equals the transpose of
`realJordanDrift lam α ω β`. -/
@[simp, grind =]
theorem realJordanAdjointDrift_apply_eq_transpose (lam : Fin r → C(K, ℝ))
    (α ω : Fin l → C(K, ℝ)) (β : K) :
    realJordanAdjointDrift lam α ω β = (realJordanDrift lam α ω β)ᵀ := by
  simp [realJordanAdjointDrift_def, Matrix.transpose_realJordanFin, Pi.neg_def]

/-- Pointwise left multiplication of a continuous ensemble state $f \in C(K, \mathbb{R}^n)$ by
the transpose drift $A(\beta)^\top$. -/
@[expose] def transposeDriftMul {n : Type*} [Fintype n] (A : C(K, Matrix n n ℝ))
    (f : C(K, n → ℝ)) : C(K, n → ℝ) where
  toFun β := (A β)ᵀ *ᵥ f β
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun β ↦ ∑ j : n, A β j i * f β j
    fun_prop

/-- Definitional evaluation of `transposeDriftMul`. -/
theorem transposeDriftMul_def {n : Type*} [Fintype n] (A : C(K, Matrix n n ℝ))
    (f : C(K, n → ℝ)) (β : K) :
    transposeDriftMul A f β = (A β)ᵀ *ᵥ f β := rfl

@[simp, grind =]
lemma transposeDriftMul_apply {n : Type*} [Fintype n] (A : C(K, Matrix n n ℝ))
    (f : C(K, n → ℝ)) (β : K) :
    transposeDriftMul A f β = (A β)ᵀ *ᵥ f β := rfl

/-- Predicate asserting that the ensemble Krylov reachable span
$\mathcal{L} = \mathrm{span}_{\mathbb{R}}\{A^k b_j : k \in \mathbb{N}, j \in [1:m]\}$
is closed under left multiplication by $A^*(\cdot) = A(\cdot)^\top$. -/
@[expose] def IsAdjointInvariantReachableSpan {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) : Prop :=
  ∀ f ∈ ensembleReachableSpan A B, transposeDriftMul A f ∈ ensembleReachableSpan A B

/-- Definitional unfolding of `IsAdjointInvariantReachableSpan`. -/
theorem isAdjointInvariantReachableSpan_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) :
    IsAdjointInvariantReachableSpan A B =
      (∀ f ∈ ensembleReachableSpan A B, transposeDriftMul A f ∈ ensembleReachableSpan A B) := rfl

/-- `IsAdjointInvariantReachableSpan A B` holds if and only if every Krylov generator
$A^k B e_j$ is mapped back into `ensembleReachableSpan A B` by $A^\top$. -/
theorem isAdjointInvariantReachableSpan_iff_generators {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) :
    IsAdjointInvariantReachableSpan A B ↔
      ∀ (k : ℕ) (j : m),
        transposeDriftMul A (ensembleKrylovGen A B k (Pi.single j 1)) ∈
          ensembleReachableSpan A B := by
  refine ⟨fun h k j ↦ h _ (ensembleKrylovGen_mem_ensembleReachableSpan A B k _), fun hgen f hf ↦ ?_⟩
  let T : C(K, n → ℝ) →ₗ[ℝ] C(K, n → ℝ) :=
    { toFun := transposeDriftMul A
      map_add' := fun g₁ g₂ ↦ by ext β; simp [Matrix.mulVec_add]
      map_smul' := fun c g ↦ by ext β; simp [Matrix.mulVec_smul] }
  change T f ∈ ensembleReachableSpan A B
  refine Submodule.span_induction (p := fun g _ ↦ T g ∈ ensembleReachableSpan A B)
    (fun _ hg ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ hg ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hg) hf
  rcases hg with ⟨k, v, rfl⟩
  have hv_decomp : ensembleKrylovGen A B k v =
      ∑ j : m, v j • ensembleKrylovGen A B k (Pi.single j 1) := by
    ext β i
    have hv : v = ∑ j : m, v j • Pi.single j (1 : ℝ) := by ext s; simp [Pi.single_apply]
    simp only [ensembleKrylovGen_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hv, Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul]
  rw [hv_decomp, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ (v j) (hgen k j)

end RealJordanEnsemble

/-! ### 2. Complex spectrum union and spectral preimage fibers -/

section SpectralFibers

variable {K : Type*} [TopologicalSpace K] {r l : ℕ}

/-- The ensemble complex spectrum union
$\mathcal{K} = \bigcup_{j=1}^r \lambda_j(K) \cup \bigcup_{j=1}^l (\alpha_j + i\omega_j)(K)
\cup \bigcup_{j=1}^l (\alpha_j - i\omega_j)(K) \subset \mathbb{C}$. -/
@[expose] def complexSpectrumUnion (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) : Set ℂ :=
  (⋃ j : Fin r, Set.range fun β : K ↦ (lam j β : ℂ)) ∪
    (⋃ j : Fin l, Set.range fun β : K ↦ (α j β : ℂ) + Complex.I * ω j β) ∪
    (⋃ j : Fin l, Set.range fun β : K ↦ (α j β : ℂ) - Complex.I * ω j β)

/-- Definitional expansion of `complexSpectrumUnion`. -/
theorem complexSpectrumUnion_def (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) :
    complexSpectrumUnion lam α ω =
      (⋃ j : Fin r, Set.range fun β : K ↦ (lam j β : ℂ)) ∪
        (⋃ j : Fin l, Set.range fun β : K ↦ (α j β : ℂ) + Complex.I * ω j β) ∪
        (⋃ j : Fin l, Set.range fun β : K ↦ (α j β : ℂ) - Complex.I * ω j β) := rfl

/-- Membership characterization for `complexSpectrumUnion`. -/
@[simp, grind =]
theorem mem_complexSpectrumUnion_iff {lam : Fin r → C(K, ℝ)} {α ω : Fin l → C(K, ℝ)} {η : ℂ} :
    η ∈ complexSpectrumUnion lam α ω ↔
      (∃ (j : Fin r) (β : K), (lam j β : ℂ) = η) ∨
        (∃ (j : Fin l) (β : K), (α j β : ℂ) + Complex.I * ω j β = η) ∨
        (∃ (j : Fin l) (β : K), (α j β : ℂ) - Complex.I * ω j β = η) := by
  simp only [complexSpectrumUnion_def, Set.mem_union, Set.mem_iUnion, Set.mem_range, or_assoc]

/-- `complexSpectrumUnion lam α ω` coincides with the union over $\beta \in K$ of the complex
spectra of $A(\beta)$. -/
theorem complexSpectrumUnion_eq_iUnion_spectrum (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) :
    complexSpectrumUnion lam α ω =
      ⋃ β : K, spectrum ℂ ((realJordanDrift lam α ω β).map Complex.ofReal) := by
  ext η
  simp only [mem_complexSpectrumUnion_iff, Set.mem_iUnion, realJordanDrift_apply,
    Matrix.spectrum_map_ofReal_realJordanFin, Set.mem_union, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (⟨j, β, h⟩ | ⟨j, β, h⟩ | ⟨j, β, h⟩)
    · exact ⟨β, Or.inl (Or.inl ⟨j, h⟩)⟩
    · exact ⟨β, Or.inl (Or.inr ⟨j, h⟩)⟩
    · exact ⟨β, Or.inr ⟨j, h⟩⟩
  · rintro ⟨β, (⟨j, h⟩ | ⟨j, h⟩) | ⟨j, h⟩⟩
    · exact Or.inl ⟨j, β, h⟩
    · exact Or.inr (Or.inl ⟨j, β, h⟩)
    · exact Or.inr (Or.inr ⟨j, β, h⟩)

/-- The spectral preimage fiber
$\gamma^{-1}(\eta) = \{\beta \in K : \eta \in \sigma_{\mathbb{C}}(A(\beta))\}$. -/
@[expose] def eigenvalueFiber (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) (η : ℂ) : Set K :=
  {β : K |
    (∃ j : Fin r, (lam j β : ℂ) = η) ∨
      (∃ j : Fin l, (α j β : ℂ) + Complex.I * ω j β = η) ∨
      (∃ j : Fin l, (α j β : ℂ) - Complex.I * ω j β = η)}

/-- Definitional expansion of `eigenvalueFiber`. -/
theorem eigenvalueFiber_def (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) (η : ℂ) :
    eigenvalueFiber lam α ω η =
      {β : K |
        (∃ j : Fin r, (lam j β : ℂ) = η) ∨
          (∃ j : Fin l, (α j β : ℂ) + Complex.I * ω j β = η) ∨
          (∃ j : Fin l, (α j β : ℂ) - Complex.I * ω j β = η)} := rfl

/-- Membership characterization for `eigenvalueFiber`. -/
@[simp, grind =]
theorem mem_eigenvalueFiber_iff {lam : Fin r → C(K, ℝ)} {α ω : Fin l → C(K, ℝ)}
    {η : ℂ} {β : K} :
    β ∈ eigenvalueFiber lam α ω η ↔
      (∃ j : Fin r, (lam j β : ℂ) = η) ∨
        (∃ j : Fin l, (α j β : ℂ) + Complex.I * ω j β = η) ∨
        (∃ j : Fin l, (α j β : ℂ) - Complex.I * ω j β = η) := Iff.rfl

/-- A parameter $\beta \in K$ lies in `eigenvalueFiber lam α ω η` iff $\eta$ belongs to the
complex spectrum of $A(\beta)$. -/
theorem mem_eigenvalueFiber_iff_mem_spectrum {lam : Fin r → C(K, ℝ)} {α ω : Fin l → C(K, ℝ)}
    {η : ℂ} {β : K} :
    β ∈ eigenvalueFiber lam α ω η ↔
      η ∈ spectrum ℂ ((realJordanDrift lam α ω β).map Complex.ofReal) := by
  simp only [mem_eigenvalueFiber_iff, realJordanDrift_apply,
    Matrix.spectrum_map_ofReal_realJordanFin, Set.mem_union, Set.mem_range, or_assoc]

/-- `eigenvalueFiber lam α ω η` is nonempty if and only if $\eta \in \mathcal{K}$. -/
theorem nonempty_eigenvalueFiber_iff {lam : Fin r → C(K, ℝ)} {α ω : Fin l → C(K, ℝ)} {η : ℂ} :
    (eigenvalueFiber lam α ω η).Nonempty ↔ η ∈ complexSpectrumUnion lam α ω := by
  simp only [Set.Nonempty, mem_eigenvalueFiber_iff, mem_complexSpectrumUnion_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨β, (⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩)⟩
    · exact Or.inl ⟨j, β, h⟩
    · exact Or.inr (Or.inl ⟨j, β, h⟩)
    · exact Or.inr (Or.inr ⟨j, β, h⟩)
  · rintro (⟨j, β, h⟩ | ⟨j, β, h⟩ | ⟨j, β, h⟩)
    · exact ⟨β, Or.inl ⟨j, h⟩⟩
    · exact ⟨β, Or.inr (Or.inl ⟨j, h⟩)⟩
    · exact ⟨β, Or.inr (Or.inr ⟨j, h⟩)⟩

/-- Standing finite-to-one assumption on the eigenvalue branches of $A(\cdot)$: every spectral
preimage fiber $\gamma^{-1}(\eta)$ is finite. -/
@[expose] def IsFiniteToOneEigenvalues (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) : Prop :=
  ∀ η : ℂ, (eigenvalueFiber lam α ω η).Finite

/-- Definitional unfolding of `IsFiniteToOneEigenvalues`. -/
theorem isFiniteToOneEigenvalues_def (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) :
    IsFiniteToOneEigenvalues lam α ω = ∀ η : ℂ, (eigenvalueFiber lam α ω η).Finite := rfl

/-- Branchwise finite-to-one criterion for `IsFiniteToOneEigenvalues`. -/
theorem isFiniteToOneEigenvalues_of_branch_finite {lam : Fin r → C(K, ℝ)} {α ω : Fin l → C(K, ℝ)}
    (hlam : ∀ (j : Fin r) (η : ℂ), {β : K | (lam j β : ℂ) = η}.Finite)
    (hplus : ∀ (j : Fin l) (η : ℂ), {β : K | (α j β : ℂ) + Complex.I * ω j β = η}.Finite)
    (hminus : ∀ (j : Fin l) (η : ℂ), {β : K | (α j β : ℂ) - Complex.I * ω j β = η}.Finite) :
    IsFiniteToOneEigenvalues lam α ω := by
  intro η
  have heq : eigenvalueFiber lam α ω η =
      (⋃ j : Fin r, {β : K | (lam j β : ℂ) = η}) ∪
        (⋃ j : Fin l, {β : K | (α j β : ℂ) + Complex.I * ω j β = η}) ∪
        (⋃ j : Fin l, {β : K | (α j β : ℂ) - Complex.I * ω j β = η}) := by
    ext β
    simp only [mem_eigenvalueFiber_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, or_assoc]
  rw [heq]
  exact ((Set.finite_iUnion fun j ↦ hlam j η).union (Set.finite_iUnion fun j ↦ hplus j η)).union
    (Set.finite_iUnion fun j ↦ hminus j η)

/-- `Fintype` instance on `eigenvalueFiber lam α ω η` under `IsFiniteToOneEigenvalues`. -/
@[instance_reducible]
noncomputable def eigenvalueFiberFintype {lam : Fin r → C(K, ℝ)} {α ω : Fin l → C(K, ℝ)}
    (hfin : IsFiniteToOneEigenvalues lam α ω) (η : ℂ) :
    Fintype (eigenvalueFiber lam α ω η) :=
  (hfin η).fintype

/-- Cardinality $\kappa(\eta) = |\gamma^{-1}(\eta)|$ of the spectral preimage fiber. -/
@[expose] noncomputable def eigenvalueFiberCard (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ))
    (η : ℂ) : ℕ :=
  Nat.card (eigenvalueFiber lam α ω η)

/-- Definitional expansion of `eigenvalueFiberCard`. -/
theorem eigenvalueFiberCard_def (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ)) (η : ℂ) :
    eigenvalueFiberCard lam α ω η = Nat.card (eigenvalueFiber lam α ω η) := rfl

/-- Under `IsFiniteToOneEigenvalues`, `eigenvalueFiberCard` equals `Fintype.card`. -/
theorem eigenvalueFiberCard_eq_fintype_card {lam : Fin r → C(K, ℝ)} {α ω : Fin l → C(K, ℝ)}
    (η : ℂ) [Fintype (eigenvalueFiber lam α ω η)] :
    eigenvalueFiberCard lam α ω η = Fintype.card (eigenvalueFiber lam α ω η) :=
  Nat.card_eq_fintype_card

/-- For every $\eta \in \mathcal{K}$ under `IsFiniteToOneEigenvalues`, $\kappa(\eta) > 0$. -/
theorem eigenvalueFiberCard_pos {lam : Fin r → C(K, ℝ)} {α ω : Fin l → C(K, ℝ)}
    (hfin : IsFiniteToOneEigenvalues lam α ω) {η : ℂ} (hη : η ∈ complexSpectrumUnion lam α ω) :
    0 < eigenvalueFiberCard lam α ω η := by
  let _ : Fintype (eigenvalueFiber lam α ω η) := eigenvalueFiberFintype hfin η
  rw [eigenvalueFiberCard_eq_fintype_card]
  have hne : Nonempty (eigenvalueFiber lam α ω η) :=
    Set.nonempty_coe_sort.mpr ((nonempty_eigenvalueFiber_iff).mpr hη)
  exact Fintype.card_pos

end SpectralFibers

/-! ### 3. Subensemble systems, ensemble controllability matrix, and separation matrices -/

section SubensembleAndMatrices

variable {K : Type*} [TopologicalSpace K] {r l : ℕ}

/-- Block-diagonal subensemble drift matrix $\mathcal{D}_A(\gamma^{-1}(\eta))$ indexed by
$\gamma^{-1}(\eta) \times \mathrm{Fin}(r + 2l)$. -/
@[expose] def ensembleSubDrift [DecidableEq K] (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ))
    (η : ℂ) :
    Matrix (eigenvalueFiber lam α ω η × Fin (r + 2 * l))
      (eigenvalueFiber lam α ω η × Fin (r + 2 * l)) ℝ :=
  ensembleBlockDiagDrift (realJordanDrift lam α ω) Subtype.val

/-- Definitional expansion of `ensembleSubDrift`. -/
theorem ensembleSubDrift_def [DecidableEq K] (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ))
    (η : ℂ) :
    ensembleSubDrift lam α ω η =
      ensembleBlockDiagDrift (realJordanDrift lam α ω) Subtype.val := rfl

/-- Vertically stacked subensemble input matrix $\mathcal{V}_B(\gamma^{-1}(\eta))$ indexed by
$(\gamma^{-1}(\eta) \times \mathrm{Fin}(r + 2l)) \times m$. -/
@[expose] def ensembleSubInput {m : Type*} (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ))
    (B : C(K, Matrix (Fin (r + 2 * l)) m ℝ)) (η : ℂ) :
    Matrix (eigenvalueFiber lam α ω η × Fin (r + 2 * l)) m ℝ :=
  ensembleStackedInput B Subtype.val

/-- Definitional expansion of `ensembleSubInput`. -/
theorem ensembleSubInput_def {m : Type*} (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ))
    (B : C(K, Matrix (Fin (r + 2 * l)) m ℝ)) (η : ℂ) :
    ensembleSubInput lam α ω B η = ensembleStackedInput B Subtype.val := rfl

/-- The **ensemble controllability matrix**
$G(\eta) = [\mathcal{V}_B(\gamma^{-1}(\eta)), \mathcal{D}_A(\gamma^{-1}(\eta))
\mathcal{V}_B(\gamma^{-1}(\eta)), \dots,
\mathcal{D}_A^{n\kappa(\eta)-1}(\gamma^{-1}(\eta)) \mathcal{V}_B(\gamma^{-1}(\eta))]$
in $\mathbb{R}^{n\kappa(\eta) \times m n\kappa(\eta)}$. -/
noncomputable def ensembleControllabilityMatrix [DecidableEq K] {m : Type*}
    (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ))
    (B : C(K, Matrix (Fin (r + 2 * l)) m ℝ))
    (η : ℂ) [Fintype (eigenvalueFiber lam α ω η)] :
    Matrix (eigenvalueFiber lam α ω η × Fin (r + 2 * l))
      (Fin (eigenvalueFiberCard lam α ω η * (r + 2 * l)) × m) ℝ :=
  (Matrix.controllabilityMatrix (ensembleSubDrift lam α ω η)
    (ensembleSubInput lam α ω B η)).submatrix id
    (Equiv.prodCongr (finCongr (by
      rw [eigenvalueFiberCard_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]))
      (Equiv.refl m))

private lemma rank_submatrix_equiv {α α' β β' R : Type*}
    [Fintype β] [Fintype β'] [Field R] (M : Matrix α β R) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (M.submatrix e₁ e₂).rank = M.rank := by
  have heq : M.submatrix e₁ e₂ = Matrix.reindex e₁.symm e₂.symm M := by
    ext i j; simp [Matrix.reindex_apply]
  rw [heq, Matrix.rank_reindex]

/-- The finite-dimensional subensemble $(\mathcal{D}_A(\gamma^{-1}(\eta)),
\mathcal{V}_B(\gamma^{-1}(\eta)))$ is controllable on $\mathbb{R}^{n\kappa(\eta)}$ if and
only if the ensemble controllability matrix $G(\eta)$ has full row rank $n\kappa(\eta)$. -/
theorem isControllable_subensemble_iff_rank_eq [DecidableEq K] {m : Type*} [Fintype m]
    (lam : Fin r → C(K, ℝ)) (α ω : Fin l → C(K, ℝ))
    (B : C(K, Matrix (Fin (r + 2 * l)) m ℝ))
    (η : ℂ) [Fintype (eigenvalueFiber lam α ω η)] :
    Matrix.IsControllable (ensembleSubDrift lam α ω η) (ensembleSubInput lam α ω B η) ↔
      (ensembleControllabilityMatrix lam α ω B η).rank =
        eigenvalueFiberCard lam α ω η * (r + 2 * l) := by
  have hrank_sub : (ensembleControllabilityMatrix lam α ω B η).rank =
      (Matrix.controllabilityMatrix (ensembleSubDrift lam α ω η)
        (ensembleSubInput lam α ω B η)).rank :=
    rank_submatrix_equiv _ (Equiv.refl _) _
  have hcard : Fintype.card (eigenvalueFiber lam α ω η × Fin (r + 2 * l)) =
      eigenvalueFiberCard lam α ω η * (r + 2 * l) := by
    rw [eigenvalueFiberCard_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  rw [hrank_sub, ← hcard, ← Matrix.controllabilityRank_eq_rank, Matrix.controllabilityRank_def,
    Matrix.controllabilitySubspace_def]
  have hrange : LinearMap.range
      (Matrix.controllabilityMatrix (ensembleSubDrift lam α ω η)
        (ensembleSubInput lam α ω B η)).mulVecLin =
      Matrix.reachableSubmodule (ensembleSubDrift lam α ω η) (ensembleSubInput lam α ω B η) := by
    classical
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have heq : (Matrix.controllabilityMatrix (ensembleSubDrift lam α ω η)
          (ensembleSubInput lam α ω B η)).mulVecLin u =
          ∑ p : Fin (Fintype.card (eigenvalueFiber lam α ω η × Fin (r + 2 * l))) × m,
            u p • (((ensembleSubDrift lam α ω η) ^ (p.1 : ℕ) *
              ensembleSubInput lam α ω B η) *ᵥ Pi.single p.2 1) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.controllabilityMatrix_apply, mul_comm]
      rw [heq]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (u p)
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ (p.1 : ℕ) _)
    · rw [Matrix.reachableSubmodule_def]
      refine iSup_le fun k ↦ ?_
      have hle_up : ((ensembleSubDrift lam α ω η) ^ k *
          ensembleSubInput lam α ω B η).mulVecLin.range ≤
          Matrix.reachableSubmoduleUpTo (ensembleSubDrift lam α ω η)
            (ensembleSubInput lam α ω B η)
            (Fintype.card (eigenvalueFiber lam α ω η × Fin (r + 2 * l))) := by
        rintro _ ⟨v, rfl⟩
        change ((ensembleSubDrift lam α ω η) ^ k * ensembleSubInput lam α ω B η) *ᵥ v ∈ _
        rw [Matrix.reachableSubmoduleUpTo_card]
        exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ k v
      refine hle_up.trans ?_
      rw [Matrix.reachableSubmoduleUpTo_def]
      refine iSup₂_le fun j hj ↦ ?_
      rintro _ ⟨w, rfl⟩
      refine ⟨fun p ↦ if p.1 = ⟨j, Finset.mem_range.mp hj⟩ then w p.2 else 0, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.controllabilityMatrix_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ⟨j, Finset.mem_range.mp hj⟩
        (fun t _ ht ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ht])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [mul_comm]
  rw [hrange, Matrix.isControllable_iff]
  refine ⟨fun htop ↦ ?_, fun hfinrank ↦ ?_⟩
  · rw [htop, finrank_top, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  · refine Submodule.eq_top_of_finrank_eq ?_
    rw [hfinrank, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]

/-- Scalar $s$-separation matrix $D(s) \in \mathbb{R}^{\kappa(s) \times m}$ of a 1-dimensional
RR-ensemble $\dot{x}(t, \beta) = a(\beta) x(t, \beta) + b(\beta)^\top u(t)$, whose rows are
$b(\beta)^\top$ as $\beta$ ranges over the preimage $a^{-1}(s)$. -/
@[expose] def scalarSeparationMatrix {m : Type*} (a : C(K, ℝ)) (b : C(K, m → ℝ)) (s : ℝ) :
    Matrix {β : K // a β = s} m ℝ :=
  Matrix.of fun β j ↦ b β.1 j

/-- Definitional expansion of `scalarSeparationMatrix`. -/
theorem scalarSeparationMatrix_def {m : Type*} (a : C(K, ℝ)) (b : C(K, m → ℝ)) (s : ℝ) :
    scalarSeparationMatrix a b s = Matrix.of fun β j ↦ b β.1 j := rfl

/-- Block-diagonal state matrix $\mathrm{diag}(s_1 I_{\kappa_1(s_1)}, \dots,
s_n I_{\kappa_n(s_n)})$ of the Li–Qi induced finite-dimensional system for an $n$-dimensional
diagonal RR-ensemble. -/
@[expose] def diagonalInducedDrift [DecidableEq K] {n : ℕ} (lam : Fin n → C(K, ℝ))
    (s : Fin n → ℝ) :
    Matrix (Σ j : Fin n, {β : K // lam j β = s j})
      (Σ j : Fin n, {β : K // lam j β = s j}) ℝ :=
  Matrix.diagonal fun p ↦ s p.1

/-- Vertically stacked $s_j$-separation input matrix $[D_1(s_1); \dots; D_n(s_n)]$ of the
Li–Qi induced finite-dimensional system for an $n$-dimensional diagonal RR-ensemble. -/
@[expose] def diagonalInducedInput {n : ℕ} {m : Type*} (lam : Fin n → C(K, ℝ))
    (b : Fin n → C(K, m → ℝ)) (s : Fin n → ℝ) :
    Matrix (Σ j : Fin n, {β : K // lam j β = s j}) m ℝ :=
  Matrix.of fun p k ↦ scalarSeparationMatrix (lam p.1) (b p.1) (s p.1) p.2 k

end SubensembleAndMatrices

/-! ### 4. Direct module Stone–Weierstrass specializations -/

section ModuleStoneWeierstrassSpecializations

/-- **Nachbin–Prolla Stone–Weierstrass theorem for real-valued modules** (`Theorem 3.4` in
`arXiv:2112.14301`): for a compact space $X$, a locally convex $\mathbb{R}$-vector space $V$, a
subalgebra $\mathcal{A} \subseteq C(X, \mathbb{R})$, and an $\mathcal{A}$-module
$W \subseteq C(X, V)$, $f \in \overline{W}$ iff $f$ is localizable by $W$ under $\mathcal{A}$. -/
theorem module_stoneWeierstrass_real {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module ℝ V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {A : Subalgebra ℝ C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℝ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsLocalizableBy (A : Set C(X, ℝ)) (W : Set C(X, V)) f :=
  mem_closure_iff_isLocalizableBy hAW f

/-- **Complex-to-real module reduction** (`Lemma 3.6` in `arXiv:2112.14301`): for a
conjugation-invariant $\mathbb{C}$-subalgebra $\mathcal{A} \subseteq C(X, \mathbb{C})$ and a
$\mathbb{C}$-subspace $W \subseteq C(X, V)$, $W$ is an $\mathcal{A}$-module iff $W$ is a
$\{\Re(a) : a \in \mathcal{A}\}$-module. -/
theorem complex_module_iff_realPart {X V : Type*} [TopologicalSpace X]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module ℂ V] [ContinuousSMul ℂ V] [ContinuousSMul ℝ V]
    {A : Subalgebra ℂ C(X, ℂ)} (hA : ∀ a ∈ A, star a ∈ A) (W : Submodule ℂ C(X, V)) :
    IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V)) ↔
      IsSubalgebraModule (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) :=
  isSubalgebraModule_iff_realPartSet_of_star_mem hA

/-- **Stone–Weierstrass theorem for complex-valued modules** (`Corollary 3.7` in
`arXiv:2112.14301`): for a compact space $X$, a locally convex $\mathbb{C}$-vector space $V$, a
self-adjoint subalgebra $\mathcal{A} \subseteq C(X, \mathbb{C})$, and an $\mathcal{A}$-module
$W \subseteq C(X, V)$, $f \in \overline{W}$ iff $f$ is localizable by $W$ under
$\mathcal{B} = \{\Re(a) : a \in \mathcal{A}\}$. -/
theorem module_stoneWeierstrass_complex {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module ℂ V] [ContinuousSMul ℂ V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {A : Subalgebra ℝ C(X, ℂ)} (hA : ∀ a ∈ A, star a ∈ A) {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsLocalizableBy (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) f :=
  mem_closure_iff_isLocalizableBy_realPartSet_of_star_mem hA hAW f

end ModuleStoneWeierstrassSpecializations

end Papers.arxiv_2112_14301
