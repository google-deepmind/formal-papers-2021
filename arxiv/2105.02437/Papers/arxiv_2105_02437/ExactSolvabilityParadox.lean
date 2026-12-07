/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Links, "The Yang-Baxter paradox",
   arXiv:2105.02437 (v2), https://arxiv.org/abs/2105.02437, DOI:
   https://doi.org/10.1088/1751-8121/abfe48. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02437.ClusterIntegrability
public import Papers.arxiv_2105_02437.ParadoxModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 4: Paradoxical Statements on Exact-Solvability

This module formalizes Axioms 1 (``), Proposition 3 (``), Corollary 3,
Axioms 2 (``), Corollary 4 (``), and Corollary 5 from Section 4 of Jon
Links, *The Yang-Baxter paradox* (`arXiv:2105.02437v2`), strictly inside
`namespace Papers.arxiv_2105_02437` under standard Lean axioms, together with concrete
non-vacuity models and positive-definite Hermitian instances:

* `HasMultiplicityFreeSpectrum`, `hasMultiplicityFreeSpectrum_add_real_smul_id`.
* `ExactSolvabilityAxioms1` (``), `ExactSolvabilityAxioms2` (``), and
  `ExactSolvabilityAxioms2.toAxioms1`.
* **Proposition 3 (``)**: `not_isSolved_paradoxHam`.
* **Corollary 3**: `not_exists_exactSolvabilityAxioms1_of_yangBaxterIntegrable_imp`.
* **Corollary 4 (``)**: `isCompletelyIntegrable_paradoxHam_of_pos_eigs` and
  `not_isSolved_paradoxHam_of_ax2`.
* **Corollary 5**: `not_exists_exactSolvabilityAxioms2_of_completelyIntegrable_imp`.
* Concrete non-vacuity models (`concreteExactSolvabilityPred`,
  `concreteExactSolvabilityPred_unitary_invariant`, `concreteExactSolvabilityAx1`,
  `concreteExactSolvabilityAx2`) and a $2 \times 2$ positive-definite Hermitian instance.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2105_02437

/-! ### Multiplicity-free spectrum and Exact-Solvability Axioms 1 & 2 -/

section Axioms

/-- An endomorphism $T : V \to V$ on a complex inner product space has *multiplicity-free
spectrum* if every eigenspace $\ker(T - \mu I)$ has complex dimension $\le 1$. -/
def HasMultiplicityFreeSpectrum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V) : Prop :=
  ∀ μ : ℂ, Module.finrank ℂ (Module.End.eigenspace T μ) ≤ 1

/-- Definitional iff for `HasMultiplicityFreeSpectrum`. -/
theorem hasMultiplicityFreeSpectrum_def {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (T : V →ₗ[ℂ] V) :
    HasMultiplicityFreeSpectrum T ↔ ∀ μ : ℂ, Module.finrank ℂ (Module.End.eigenspace T μ) ≤ 1 := by
  rfl

/-- Real scalar shifts $T + r I$ preserve `HasMultiplicityFreeSpectrum`. -/
theorem hasMultiplicityFreeSpectrum_add_real_smul_id {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (T : V →ₗ[ℂ] V) (r : ℝ) :
    HasMultiplicityFreeSpectrum (T + (r : ℂ) • LinearMap.id) ↔ HasMultiplicityFreeSpectrum T := by
  have heig : ∀ μ : ℂ,
      Module.End.eigenspace (T + (r : ℂ) • LinearMap.id) μ =
        Module.End.eigenspace T (μ - (r : ℂ)) := fun μ ↦ by
    ext v
    simp only [Module.End.mem_eigenspace_iff, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_smul]
    exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ add_eq_of_eq_sub h⟩
  refine ⟨fun h μ ↦ ?_, fun h μ ↦ by rw [heig]; exact h _⟩
  have h1 := h (μ + (r : ℂ))
  rwa [heig, add_sub_cancel_right] at h1

/-- Unitary equivalence $e \circ T \circ e^{-1}$ preserves `HasMultiplicityFreeSpectrum`. -/
theorem hasMultiplicityFreeSpectrum_conj {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (e : V ≃ₗᵢ[ℂ] W) (T : V →ₗ[ℂ] V) :
    HasMultiplicityFreeSpectrum (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) ↔
      HasMultiplicityFreeSpectrum T := by
  have heig : ∀ μ : ℂ,
      Module.End.eigenspace (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) μ =
        Submodule.map e.toLinearEquiv.toLinearMap (Module.End.eigenspace T μ) := fun μ ↦ by
    ext w
    simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      apply e.injective
      simpa [map_smul] using hw
    · rintro ⟨v, hv, rfl⟩
      rw [e.symm_apply_apply, hv, map_smul]
  refine ⟨fun h μ ↦ ?_, fun h μ ↦ ?_⟩
  · have h1 := h μ
    rw [heig, LinearEquiv.finrank_map_eq] at h1
    exact h1
  · rw [heig, LinearEquiv.finrank_map_eq]
    exact h μ

/-- **Axioms 1 (``, `main.tex` L408–415)**: minimal axioms on a predicate `isSolved`
for self-adjoint linear operators on complex inner product spaces in universe `u`. -/
structure ExactSolvabilityAxioms1.{u} where
  /-- Exact-solvability predicate for linear operators on complex inner product spaces. -/
  isSolved : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V], (V →ₗ[ℂ] V) → Prop
  /-- Axiom 1(i): some self-adjoint operator on a finite-dimensional space is not solved. -/
  exists_finiteDim_not_solved :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : FiniteDimensional ℂ V) (T : V →ₗ[ℂ] V), T.IsSymmetric ∧ ¬ isSolved T
  /-- Axiom 1(ii): if $Z$ is not solved, then $Y \oplus Z$ is not solved. -/
  not_solved_opDirectSum :
    ∀ {V₁ V₂ : Type u} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
      [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
      (Y : V₁ →ₗ[ℂ] V₁) (Z : V₂ →ₗ[ℂ] V₂),
      Y.IsSymmetric → Z.IsSymmetric → ¬ isSolved Z → ¬ isSolved (opDirectSum Y Z)

/-- **Axioms 2 (``, `main.tex` L501–509)**: strengthens Axioms 1 by requiring the
finite-dimensional unsolved witness to have multiplicity-free spectrum (i), keeping direct-sum
closure (ii), and adding shift invariance $Z \mapsto Z + \lambda I$ for $\lambda \in \mathbb{R}$
(iii). -/
structure ExactSolvabilityAxioms2.{u} where
  /-- Exact-solvability predicate for linear operators on complex inner product spaces. -/
  isSolved : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V], (V →ₗ[ℂ] V) → Prop
  /-- Axiom 2(i): some finite-dimensional self-adjoint operator with multiplicity-free spectrum is
  not solved. -/
  exists_finiteDim_multFree_not_solved :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : FiniteDimensional ℂ V) (T : V →ₗ[ℂ] V),
      T.IsSymmetric ∧ HasMultiplicityFreeSpectrum T ∧ ¬ isSolved T
  /-- Axiom 2(ii): if $Z$ is not solved, then $Y \oplus Z$ is not solved. -/
  not_solved_opDirectSum :
    ∀ {V₁ V₂ : Type u} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
      [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
      (Y : V₁ →ₗ[ℂ] V₁) (Z : V₂ →ₗ[ℂ] V₂),
      Y.IsSymmetric → Z.IsSymmetric → ¬ isSolved Z → ¬ isSolved (opDirectSum Y Z)
  /-- Axiom 2(iii): if $Z$ is not solved, then $Z + \lambda I$ ($\lambda \in \mathbb{R}$) is not
  solved. -/
  not_solved_add_real_smul_id :
    ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (Z : V →ₗ[ℂ] V) (r : ℝ),
      Z.IsSymmetric → ¬ isSolved Z → ¬ isSolved (Z + (r : ℂ) • LinearMap.id)

universe u

/-- Forgetful projection from `ExactSolvabilityAxioms2` to `ExactSolvabilityAxioms1`. -/
def ExactSolvabilityAxioms2.toAxioms1 (ax : ExactSolvabilityAxioms2.{u}) :
    ExactSolvabilityAxioms1.{u} where
  isSolved := ax.isSolved
  exists_finiteDim_not_solved := by
    obtain ⟨V, instN, instI, instF, T, hsym, _, hns⟩ := ax.exists_finiteDim_multFree_not_solved
    exact ⟨V, instN, instI, instF, T, hsym, hns⟩
  not_solved_opDirectSum := ax.not_solved_opDirectSum

/-- Definitional equality for `ExactSolvabilityAxioms2.toAxioms1.isSolved`. -/
theorem exactSolvabilityAxioms2_toAxioms1_isSolved (ax : ExactSolvabilityAxioms2.{u})
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : V →ₗ[ℂ] V) :
    ax.toAxioms1.isSolved T ↔ ax.isSolved T := by rfl

end Axioms

universe u

/-! ### Proposition 3, Corollary 3, Corollary 4, and Corollary 5 -/

section ParadoxResults

private noncomputable def swapLpEquiv {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] :
    WithLp 2 (V₁ × V₂) ≃ₗᵢ[ℂ] WithLp 2 (V₂ × V₁) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℂ (V₁ × V₂)).trans <|
      (LinearEquiv.prodComm ℂ V₁ V₂).trans (WithLp.linearEquiv 2 ℂ (V₂ × V₁)).symm
  norm_map' x := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    exact add_comm _ _

private lemma swapLpEquiv_conj_opDirectSum {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (Y : V₁ →ₗ[ℂ] V₁) (Z : V₂ →ₗ[ℂ] V₂) :
    (swapLpEquiv (V₁ := V₁) (V₂ := V₂)).toLinearMap ∘ₗ opDirectSum Y Z ∘ₗ
        (swapLpEquiv (V₁ := V₁) (V₂ := V₂)).symm.toLinearMap =
      opDirectSum Z Y := by
  ext x; obtain ⟨⟨u, v⟩, rfl⟩ : ∃ uv, WithLp.toLp 2 uv = x := ⟨WithLp.ofLp x, rfl⟩
  apply WithLp.ofLp_injective
  simp [swapLpEquiv]

/-- **Proposition 3 (``, `main.tex` L459–486)**: Under any predicate satisfying
Axioms 1 and unitary invariance `hU_inv`, if `Matrix.toEuclideanLin A` is not exactly-solvable,
then `WeylAlgebra.fockRep (ι ⊕ ι) (paradoxHam A U)` is not exactly-solvable for any $U \in
\mathbb{R}$. -/
theorem not_isSolved_paradoxHam (ax : ExactSolvabilityAxioms1.{u})
    (hU_inv :
      ∀ {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [NormedAddCommGroup W] [InnerProductSpace ℂ W] (e : V ≃ₗᵢ[ℂ] W) {T : V →ₗ[ℂ] V},
        T.IsSymmetric →
        (ax.isSolved (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) ↔ ax.isSolved T))
    {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : ℝ)
    (hns : ¬ ax.isSolved (Matrix.toEuclideanLin A)) :
    ¬ ax.isSolved (WeylAlgebra.fockRep (ι ⊕ ι) (paradoxHam A U)) := by
  have hA_sym : (Matrix.toEuclideanLin A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hnegA_sym : (-Matrix.toEuclideanLin A).IsSymmetric := fun x y ↦ by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hA_sym x y]
  have hsum_neg_A : ¬ ax.isSolved
      (opDirectSum (-Matrix.toEuclideanLin A) (Matrix.toEuclideanLin A)) :=
    ax.not_solved_opDirectSum (-Matrix.toEuclideanLin A) (Matrix.toEuclideanLin A)
      hnegA_sym hA_sym hns
  have hsum_A_neg : ¬ ax.isSolved
      (opDirectSum (Matrix.toEuclideanLin A) (-Matrix.toEuclideanLin A)) := by
    have hinv := hU_inv
      (swapLpEquiv (V₁ := EuclideanSpace ℂ ι) (V₂ := EuclideanSpace ℂ ι))
      (isSymmetric_opDirectSum hA_sym hnegA_sym)
    rw [swapLpEquiv_conj_opDirectSum] at hinv
    exact fun h ↦ hsum_neg_A (hinv.mpr h)
  obtain ⟨Φ, hΦ⟩ := fockRepSector_one_paradoxHam_equiv hA U
  have hN := conservesTotalNumber_paradoxHam A U
  have hinv_sec := fockRep_preserves_particleSector_and_orthogonal hN 1
  have hsa := isSelfAdjoint_paradoxHam hA U
  have hsec_sym : (WeylAlgebra.fockRepSector (ι ⊕ ι) 1 (paradoxHam A U) hinv_sec.1).IsSymmetric :=
    WeylAlgebra.isSymmetric_fockRepSector 1 (paradoxHam A U) hinv_sec.1 hsa
  have hcomp_sym :
      (WeylAlgebra.fockRepComplement (ι ⊕ ι) 1 (paradoxHam A U) hinv_sec.2).IsSymmetric :=
    WeylAlgebra.isSymmetric_fockRepComplement 1 (paradoxHam A U) hinv_sec.2 hsa
  have hsec_ns :
      ¬ ax.isSolved (WeylAlgebra.fockRepSector (ι ⊕ ι) 1 (paradoxHam A U) hinv_sec.1) := by
    have hinv := hU_inv Φ hsec_sym
    have hΦ' : Φ.toLinearMap ∘ₗ
        WeylAlgebra.fockRepSector (ι ⊕ ι) 1 (paradoxHam A U) hinv_sec.1 ∘ₗ
        Φ.symm.toLinearMap = opDirectSum (Matrix.toEuclideanLin A) (-Matrix.toEuclideanLin A) :=
      hΦ
    rw [hΦ'] at hinv
    exact fun h ↦ hsum_A_neg (hinv.mpr h)
  have hblock_ns : ¬ ax.isSolved (opDirectSum
      (WeylAlgebra.fockRepComplement (ι ⊕ ι) 1 (paradoxHam A U) hinv_sec.2)
      (WeylAlgebra.fockRepSector (ι ⊕ ι) 1 (paradoxHam A U) hinv_sec.1)) :=
    ax.not_solved_opDirectSum _ _ hcomp_sym hsec_sym hsec_ns
  have hfock_sym : (WeylAlgebra.fockRep (ι ⊕ ι) (paradoxHam A U)).IsSymmetric :=
    (WeylAlgebra.isSelfAdjoint_iff_isSymmetric_fockRep _).mp hsa
  have hinv_fock := hU_inv (particleSectorBlockDecomposition (ι ⊕ ι) 1) hfock_sym
  have hblock_eq : (particleSectorBlockDecomposition (ι ⊕ ι) 1).toLinearMap ∘ₗ
      WeylAlgebra.fockRep (ι ⊕ ι) (paradoxHam A U) ∘ₗ
      (particleSectorBlockDecomposition (ι ⊕ ι) 1).symm.toLinearMap =
      opDirectSum
        (WeylAlgebra.fockRepComplement (ι ⊕ ι) 1 (paradoxHam A U) hinv_sec.2)
        (WeylAlgebra.fockRepSector (ι ⊕ ι) 1 (paradoxHam A U) hinv_sec.1) :=
    fockRep_conj_particleSectorBlockDecomposition hN 1
  rw [hblock_eq] at hinv_fock
  exact fun h ↦ hblock_ns (hinv_fock.mpr h)

private lemma linearMap_toMatrix_orthonormalBasis_isHermitian {V : Type*} {n : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric)
    (b : OrthonormalBasis (ULift.{u} (Fin n)) ℂ V) :
    (T.toMatrix b.toBasis b.toBasis).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    b.repr_apply_apply, b.repr_apply_apply, Complex.star_def, inner_conj_symm, hT (b i) (b j)]

private lemma linearMap_toMatrix_conj {V : Type u} {n : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : V →ₗ[ℂ] V)
    (b : OrthonormalBasis (ULift.{u} (Fin n)) ℂ V) :
    b.repr.toLinearMap ∘ₗ T ∘ₗ b.repr.symm.toLinearMap =
      Matrix.toEuclideanLin (T.toMatrix b.toBasis b.toBasis) := by
  apply (EuclideanSpace.basisFun (ULift.{u} (Fin n)) ℂ).toBasis.ext; intro i
  apply WithLp.ofLp_injective 2; ext j
  change (b.repr (T (b.repr.symm (EuclideanSpace.basisFun (ULift.{u} (Fin n)) ℂ i)))).ofLp j =
    ((Matrix.toEuclideanLin (T.toMatrix b.toBasis b.toBasis))
      (EuclideanSpace.basisFun (ULift.{u} (Fin n)) ℂ i)).ofLp j
  rw [EuclideanSpace.basisFun_apply, b.repr_symm_single]
  have hL : (b.repr (T (b i))).ofLp j = (T.toMatrix b.toBasis b.toBasis) j i := by
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]
  have hR : ((Matrix.toEuclideanLin (T.toMatrix b.toBasis b.toBasis))
      (EuclideanSpace.single i (1 : ℂ))).ofLp j = (T.toMatrix b.toBasis b.toBasis) j i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_single]
  exact hL.trans hR.symm

/-- **Corollary 3 (`main.tex` L488–496)**: The definition *"A bosonic Hamiltonian is
exactly-solvable if it is Yang–Baxter integrable"* is inconsistent with Axioms 1. -/
theorem not_exists_exactSolvabilityAxioms1_of_yangBaxterIntegrable_imp
    (ax : ExactSolvabilityAxioms1.{u})
    (hU_inv :
      ∀ {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [NormedAddCommGroup W] [InnerProductSpace ℂ W] (e : V ≃ₗᵢ[ℂ] W) {T : V →ₗ[ℂ] V},
        T.IsSymmetric →
        (ax.isSolved (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) ↔ ax.isSolved T))
    (hYBI : ∀ {σ : Type u} [Fintype σ] (H : WeylAlgebra ℂ σ),
      IsBosonicHamiltonian H → IsYangBaxterIntegrable H →
        ax.isSolved (WeylAlgebra.fockRep σ H)) :
    False := by
  obtain ⟨V₀, _, _, _, T₀, hT₀_sym, hT₀_ns⟩ := ax.exists_finiteDim_not_solved
  let E₁ := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let V := WithLp 2 (E₁ × V₀)
  let T : V →ₗ[ℂ] V := opDirectSum (0 : E₁ →ₗ[ℂ] E₁) T₀
  have h0_sym : (0 : E₁ →ₗ[ℂ] E₁).IsSymmetric := fun _ _ ↦ by simp
  have hT_sym : T.IsSymmetric := isSymmetric_opDirectSum h0_sym hT₀_sym
  have hT_ns : ¬ ax.isSolved T := ax.not_solved_opDirectSum 0 T₀ h0_sym hT₀_sym hT₀_ns
  let n := Module.finrank ℂ V
  have hn_pos : 0 < n := by
    have hfin₁ : Module.finrank ℂ E₁ = 1 := by simp [E₁]
    have hfinV : n = Module.finrank ℂ E₁ + Module.finrank ℂ V₀ := by
      dsimp [n, V]
      rw [(WithLp.linearEquiv 2 ℂ (E₁ × V₀)).finrank_eq, Module.finrank_prod]
    omega
  let ι := ULift.{u} (Fin n)
  have : Nonempty ι := ⟨ULift.up ⟨0, hn_pos⟩⟩
  let e_dim : Fin n ≃ ι := Equiv.ulift.symm
  let b₀ : OrthonormalBasis (Fin n) ℂ V := stdOrthonormalBasis ℂ V
  let b : OrthonormalBasis ι ℂ V := b₀.reindex e_dim
  let A := T.toMatrix b.toBasis b.toBasis
  have hA : A.IsHermitian := linearMap_toMatrix_orthonormalBasis_isHermitian hT_sym b
  have hA_ns : ¬ ax.isSolved (Matrix.toEuclideanLin A) := by
    have hinv := hU_inv b.repr hT_sym
    rw [linearMap_toMatrix_conj T b] at hinv
    exact fun h ↦ hT_ns (hinv.mp h)
  have hH_bos : IsBosonicHamiltonian (paradoxHam A 1) :=
    isBosonicHamiltonian_paradoxHam hA 1 (Or.inl one_ne_zero)
  have hH_ybi : IsYangBaxterIntegrable (paradoxHam A 1) :=
    isYangBaxterIntegrable_paradoxHam hA 1 (Or.inl one_ne_zero)
  exact not_isSolved_paradoxHam ax hU_inv hA 1 hA_ns (hYBI (paradoxHam A 1) hH_bos hH_ybi)

private lemma injective_eigenvalues_of_hasMultiplicityFreeSpectrum {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hmf : HasMultiplicityFreeSpectrum (Matrix.toEuclideanLin A)) :
    Function.Injective hA.eigenvalues := by
  intro i j hij
  by_contra hne
  let μ : ℂ := (hA.eigenvalues i : ℂ)
  let T := Matrix.toEuclideanLin A
  let b := hA.eigenvectorBasis
  have hv_mem : b i ∈ Module.End.eigenspace T μ := by
    rw [Module.End.mem_eigenspace_iff]
    change WithLp.toLp 2 (A *ᵥ ⇑(b i)) = μ • b i
    rw [hA.mulVec_eigenvectorBasis i]
    apply WithLp.ofLp_injective; ext k
    simp [μ, b]
  have hw_mem : b j ∈ Module.End.eigenspace T μ := by
    rw [Module.End.mem_eigenspace_iff]
    change WithLp.toLp 2 (A *ᵥ ⇑(b j)) = μ • b j
    rw [hA.mulVec_eigenvectorBasis j, ← hij]
    apply WithLp.ofLp_injective; ext k
    simp [μ, b]
  have hle : Module.finrank ℂ (Module.End.eigenspace T μ) ≤ 1 := hmf μ
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hle
  obtain ⟨c₁, hc₁⟩ := hu ⟨b i, hv_mem⟩
  obtain ⟨c₂, hc₂⟩ := hu ⟨b j, hw_mem⟩
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0; subst h0
    have hzero : b j = 0 := by simpa using congrArg Subtype.val hc₂.symm
    have hnorm := b.orthonormal.1 j
    simp [hzero] at hnorm
  have hv_eq : b i = (c₁ / c₂) • b j := by
    have h1 := congrArg Subtype.val hc₁
    have h2 := congrArg Subtype.val hc₂
    change c₁ • u.1 = b i at h1
    change c₂ • u.1 = b j at h2
    rw [← h1, ← h2, smul_smul, div_mul_cancel₀ _ hc₂_ne]
  have hortho : ⟪b j, b i⟫_ℂ = 0 := b.orthonormal.2 (Ne.symm hne)
  have hii : ⟪b i, b i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
  have hzero : ⟪b i, b i⟫_ℂ = 0 := by
    calc ⟪b i, b i⟫_ℂ = ⟪(c₁ / c₂) • b j, b i⟫_ℂ := by rw [← hv_eq]
      _ = starRingEnd ℂ (c₁ / c₂) * ⟪b j, b i⟫_ℂ := inner_smul_left _ _ _
      _ = 0 := by rw [hortho, mul_zero]
  exact one_ne_zero (hii.symm.trans hzero)

/-- **Corollary 4a (``, `main.tex` L515–516)**: If
$A : \mathrm{Matrix}\,\iota\,\iota\,\mathbb{C}$ is Hermitian with multiplicity-free spectrum
and strictly positive eigenvalues, then `paradoxHam A U` is completely integrable
(`IsCompletelyIntegrable`) for every $U \in \mathbb{R}$. -/
theorem isCompletelyIntegrable_paradoxHam_of_pos_eigs {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hmf : HasMultiplicityFreeSpectrum (Matrix.toEuclideanLin A))
    (hpos : ∀ i : ι, 0 < hA.eigenvalues i) (U : ℝ) :
    IsCompletelyIntegrable (paradoxHam A U) := by
  let L := Fintype.card ι
  have hL : 1 ≤ L := Fintype.card_pos
  let e : Fin L ≃ ι := (Fintype.equivFin ι).symm
  let ε : Fin L → ℝ := fun j ↦ hA.eigenvalues (e j)
  have hε_ne0 : ∀ j : Fin L, ε j ≠ 0 := fun j ↦ ne_of_gt (hpos (e j))
  have hinj := injective_eigenvalues_of_hasMultiplicityFreeSpectrum hA hmf
  have hε_inj : Function.Injective ε := fun j k hij ↦ e.injective (hinj hij)
  have hci_links : IsCompletelyIntegrable (linksHam (fun _ : Fin L ↦ 1) U ε) :=
    isCompletelyIntegrable_linksHam hL (fun _ ↦ 1) (fun _ ↦ rfl) U ε hε_ne0 hε_inj
  let eMode : ModeIndex (fun _ : Fin L ↦ 1) ≃ ι := (modeIndexUnitEquiv L).trans e
  let eSum := Equiv.sumCongr eMode eMode
  have hci_ren : IsCompletelyIntegrable
      (weylRenameEquiv eSum (linksHam (fun _ : Fin L ↦ 1) U ε)) :=
    (isCompletelyIntegrable_weylRenameEquiv eSum).mpr hci_links
  have hdof : HasDegreesOfFreedom (paradoxHam A U + (U : ℂ) • (1 : WeylAlgebra ℂ (ι ⊕ ι))) :=
    (hasDegreesOfFreedom_add_smul_one (U : ℂ)).mpr
      (hasDegreesOfFreedom_paradoxHam_of_eigenvalues_ne_zero hA U (fun i ↦ ne_of_gt (hpos i)))
  rw [paradoxHam_add_U_eq_weylUnitaryAlgEquiv hA U e] at hdof
  rw [← isCompletelyIntegrable_add_real_smul_one U,
    paradoxHam_add_U_eq_weylUnitaryAlgEquiv hA U e]
  exact isCompletelyIntegrable_of_weylUnitaryAlgEquiv (paradoxDiagUnitary hA)
    (paradoxDiagUnitary_conjTranspose_mul_self hA)
    (paradoxDiagUnitary_mul_conjTranspose_self hA) rfl hci_ren hdof

/-- **Corollary 4b (``, `main.tex` L516–518)**: Under Axioms 2 and unitary
invariance `hU_inv`, if `Matrix.toEuclideanLin A_tilde` is not solved and $\lambda \in \mathbb{R}$,
then `WeylAlgebra.fockRep (ι ⊕ ι) (paradoxHam (A_tilde + (lam : ℂ) • 1) U)` is not solved. -/
theorem not_isSolved_paradoxHam_of_ax2 (ax : ExactSolvabilityAxioms2.{u})
    (hU_inv :
      ∀ {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [NormedAddCommGroup W] [InnerProductSpace ℂ W] (e : V ≃ₗᵢ[ℂ] W) {T : V →ₗ[ℂ] V},
        T.IsSymmetric →
        (ax.isSolved (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) ↔ ax.isSolved T))
    {ι : Type u} [Fintype ι] [DecidableEq ι] {A_tilde : Matrix ι ι ℂ}
    (hAtilde : A_tilde.IsHermitian) (lam U : ℝ)
    (hns : ¬ ax.isSolved (Matrix.toEuclideanLin A_tilde)) :
    ¬ ax.isSolved (WeylAlgebra.fockRep (ι ⊕ ι) (paradoxHam (A_tilde + (lam : ℂ) • 1) U)) := by
  have hAtilde_sym : (Matrix.toEuclideanLin A_tilde).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hAtilde
  have hshift_ns : ¬ ax.isSolved (Matrix.toEuclideanLin (A_tilde + (lam : ℂ) • 1)) := by
    have hlin : Matrix.toEuclideanLin (A_tilde + (lam : ℂ) • 1) =
        Matrix.toEuclideanLin A_tilde + (lam : ℂ) • LinearMap.id := by
      ext x i
      simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]
    rw [hlin]
    exact ax.not_solved_add_real_smul_id _ lam hAtilde_sym hns
  have hA_herm : (A_tilde + (lam : ℂ) • 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hAtilde.eq]
  exact not_isSolved_paradoxHam ax.toAxioms1 hU_inv hA_herm U hshift_ns

private lemma matrix_eigenvalue_shift_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A_tilde : Matrix ι ι ℂ} (hAtilde : A_tilde.IsHermitian) (lam : ℝ)
    (i : ι) :
    let A := A_tilde + (lam : ℂ) • 1
    have hA : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hAtilde.eq]
    ∃ j : ι, hA.eigenvalues i - lam = hAtilde.eigenvalues j := by
  intro A hA
  let μ : ℝ := hA.eigenvalues i - lam
  have hmem : μ ∈ spectrum ℝ A_tilde := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    let B := (hunit.unit⁻¹ : Matrix ι ι ℂ)
    have hBA : B * (μ • (1 : Matrix ι ι ℂ) - A_tilde) = 1 := by
      simpa [B, hunit.unit_spec] using hunit.unit.inv_mul
    have hA_eig := hA.mulVec_eigenvectorBasis i
    let v : ι → ℂ := ⇑(hA.eigenvectorBasis i)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := hA.eigenvectorBasis.orthonormal.1 i
      have hv0 : hA.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      simp [hv0] at h1
    have hsub_mul : (μ • (1 : Matrix ι ι ℂ) - A_tilde) *ᵥ v = 0 := by
      have hA_mul : (A_tilde + (lam : ℂ) • 1) *ᵥ v = (hA.eigenvalues i : ℂ) • v := by
        simpa [A, RCLike.real_smul_eq_coe_smul] using hA_eig
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hA_mul
      have hμv : μ • v = (μ : ℂ) • v := funext fun _ ↦ Complex.real_smul
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hμv]
      have hμ_eq : (μ : ℂ) = (hA.eigenvalues i : ℂ) - (lam : ℂ) := by
        dsimp [μ]; push_cast; rfl
      rw [hμ_eq, sub_smul]
      have hAt_eq : A_tilde *ᵥ v = (hA.eigenvalues i : ℂ) • v - (lam : ℂ) • v :=
        eq_sub_of_add_eq hA_mul
      rw [hAt_eq, sub_self]
    have hv0 : v = 0 := by
      calc v = (1 : Matrix ι ι ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (B * (μ • (1 : Matrix ι ι ℂ) - A_tilde)) *ᵥ v := by rw [hBA]
        _ = B *ᵥ ((μ • (1 : Matrix ι ι ℂ) - A_tilde) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsub_mul, Matrix.mulVec_zero]
    exact hv_ne hv0
  rw [hAtilde.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨j, hj⟩ := hmem
  exact ⟨j, hj.symm⟩

/-- **Corollary 5 (`main.tex` L520–528)**: The definition *"A bosonic Hamiltonian is
exactly-solvable if it is completely integrable"* is inconsistent with Axioms 2. -/
theorem not_exists_exactSolvabilityAxioms2_of_completelyIntegrable_imp
    (ax : ExactSolvabilityAxioms2.{u})
    (hU_inv :
      ∀ {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [NormedAddCommGroup W] [InnerProductSpace ℂ W] (e : V ≃ₗᵢ[ℂ] W) {T : V →ₗ[ℂ] V},
        T.IsSymmetric →
        (ax.isSolved (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) ↔ ax.isSolved T))
    (hCI : ∀ {σ : Type u} [Fintype σ] (H : WeylAlgebra ℂ σ),
      IsBosonicHamiltonian H → IsCompletelyIntegrable H →
        ax.isSolved (WeylAlgebra.fockRep σ H)) :
    False := by
  obtain ⟨V₀, _, _, _, T₀, hT₀_sym, hT₀_mf, hT₀_ns⟩ := ax.exists_finiteDim_multFree_not_solved
  let E₁ := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let V := WithLp 2 (E₁ × V₀)
  let T : V →ₗ[ℂ] V := opDirectSum (0 : E₁ →ₗ[ℂ] E₁) T₀
  have h0_sym : (0 : E₁ →ₗ[ℂ] E₁).IsSymmetric := fun _ _ ↦ by simp
  have hT_sym : T.IsSymmetric := isSymmetric_opDirectSum h0_sym hT₀_sym
  have hT_ns : ¬ ax.isSolved T := ax.not_solved_opDirectSum 0 T₀ h0_sym hT₀_sym hT₀_ns
  let n₀ := Module.finrank ℂ V₀
  by_cases hn₀ : n₀ = 0
  · have hfinV : Module.finrank ℂ V = 1 := by
      dsimp [V, E₁]
      rw [(WithLp.linearEquiv 2 ℂ (E₁ × V₀)).finrank_eq, Module.finrank_prod]
      simp [n₀] at hn₀
      simp [E₁, hn₀]
    have hT_mf : HasMultiplicityFreeSpectrum T := fun μ ↦
      (Submodule.finrank_le (Module.End.eigenspace T μ)).trans hfinV.le
    let ι := ULift.{u} (Fin 1)
    have : Nonempty ι := ⟨ULift.up 0⟩
    let b : OrthonormalBasis ι ℂ V :=
      (stdOrthonormalBasis ℂ V).reindex ((finCongr hfinV).trans Equiv.ulift.symm)
    let A_tilde := T.toMatrix b.toBasis b.toBasis
    have hAtilde : A_tilde.IsHermitian := linearMap_toMatrix_orthonormalBasis_isHermitian hT_sym b
    have hAtilde_ns : ¬ ax.isSolved (Matrix.toEuclideanLin A_tilde) := by
      have hinv := hU_inv b.repr hT_sym
      rw [linearMap_toMatrix_conj T b] at hinv
      exact fun h ↦ hT_ns (hinv.mp h)
    have hAtilde_mf : HasMultiplicityFreeSpectrum (Matrix.toEuclideanLin A_tilde) := by
      rw [← linearMap_toMatrix_conj T b, hasMultiplicityFreeSpectrum_conj]
      exact hT_mf
    let lam : ℝ := 1 + ∑ i : ι, |hAtilde.eigenvalues i|
    let A := A_tilde + (lam : ℂ) • 1
    have hA : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hAtilde.eq]
    have hA_mf : HasMultiplicityFreeSpectrum (Matrix.toEuclideanLin A) := by
      have hlin :
          Matrix.toEuclideanLin A =
            Matrix.toEuclideanLin A_tilde + (lam : ℂ) • LinearMap.id := by
        ext x i; simp [A, Matrix.toLpLin_apply, Matrix.smul_mulVec]
      rw [hlin, hasMultiplicityFreeSpectrum_add_real_smul_id]
      exact hAtilde_mf
    have hpos : ∀ i : ι, 0 < hA.eigenvalues i := fun i ↦ by
      obtain ⟨j, hj⟩ := matrix_eigenvalue_shift_mem_spectrum hAtilde lam i
      have hle : |hAtilde.eigenvalues j| ≤ ∑ k : ι, |hAtilde.eigenvalues k| :=
        Finset.single_le_sum (f := fun k : ι ↦ |hAtilde.eigenvalues k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hneg := neg_abs_le (hAtilde.eigenvalues j)
      have hlam : lam = 1 + ∑ k : ι, |hAtilde.eigenvalues k| := rfl
      linarith
    have hci : IsCompletelyIntegrable (paradoxHam A 1) :=
      isCompletelyIntegrable_paradoxHam_of_pos_eigs hA hA_mf hpos 1
    have hbos : IsBosonicHamiltonian (paradoxHam A 1) := (isCompletelyIntegrable_def.mp hci).1
    exact not_isSolved_paradoxHam_of_ax2 ax hU_inv hAtilde lam 1 hAtilde_ns
      (hCI (paradoxHam A 1) hbos hci)
  · have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero hn₀
    let ι := ULift.{u} (Fin n₀)
    have : Nonempty ι := ⟨ULift.up ⟨0, hn₀_pos⟩⟩
    let b : OrthonormalBasis ι ℂ V₀ :=
      (stdOrthonormalBasis ℂ V₀).reindex Equiv.ulift.symm
    let A_tilde := T₀.toMatrix b.toBasis b.toBasis
    have hAtilde : A_tilde.IsHermitian := linearMap_toMatrix_orthonormalBasis_isHermitian hT₀_sym b
    have hAtilde_ns : ¬ ax.isSolved (Matrix.toEuclideanLin A_tilde) := by
      have hinv := hU_inv b.repr hT₀_sym
      rw [linearMap_toMatrix_conj T₀ b] at hinv
      exact fun h ↦ hT₀_ns (hinv.mp h)
    have hAtilde_mf : HasMultiplicityFreeSpectrum (Matrix.toEuclideanLin A_tilde) := by
      rw [← linearMap_toMatrix_conj T₀ b, hasMultiplicityFreeSpectrum_conj]
      exact hT₀_mf
    let lam : ℝ := 1 + ∑ i : ι, |hAtilde.eigenvalues i|
    let A := A_tilde + (lam : ℂ) • 1
    have hA : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hAtilde.eq]
    have hA_mf : HasMultiplicityFreeSpectrum (Matrix.toEuclideanLin A) := by
      have hlin :
          Matrix.toEuclideanLin A =
            Matrix.toEuclideanLin A_tilde + (lam : ℂ) • LinearMap.id := by
        ext x i; simp [A, Matrix.toLpLin_apply, Matrix.smul_mulVec]
      rw [hlin, hasMultiplicityFreeSpectrum_add_real_smul_id]
      exact hAtilde_mf
    have hpos : ∀ i : ι, 0 < hA.eigenvalues i := fun i ↦ by
      obtain ⟨j, hj⟩ := matrix_eigenvalue_shift_mem_spectrum hAtilde lam i
      have hle : |hAtilde.eigenvalues j| ≤ ∑ k : ι, |hAtilde.eigenvalues k| :=
        Finset.single_le_sum (f := fun k : ι ↦ |hAtilde.eigenvalues k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hneg := neg_abs_le (hAtilde.eigenvalues j)
      have hlam : lam = 1 + ∑ k : ι, |hAtilde.eigenvalues k| := rfl
      linarith
    have hci : IsCompletelyIntegrable (paradoxHam A 1) :=
      isCompletelyIntegrable_paradoxHam_of_pos_eigs hA hA_mf hpos 1
    have hbos : IsBosonicHamiltonian (paradoxHam A 1) := (isCompletelyIntegrable_def.mp hci).1
    exact not_isSolved_paradoxHam_of_ax2 ax hU_inv hAtilde lam 1 hAtilde_ns
      (hCI (paradoxHam A 1) hbos hci)

end ParadoxResults

/-! ### Non-vacuity models and concrete $2 \times 2$ Hermitian witness -/

section ConcreteWitnesses

/-- Concrete exact-solvability predicate for Axioms 1 & 2: an operator is "solved" if it does
not admit 5 pairwise distinct real eigenvalues with nonzero eigenvectors (generalizing classical
Abel–Ruffini insolvability by radicals beyond degree 4). -/
def concreteExactSolvabilityPred {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (T : V →ₗ[ℂ] V) : Prop :=
  ¬ ∃ s : Fin 5 → ℝ, Function.Injective s ∧
    ∀ i : Fin 5, ∃ v : V, v ≠ 0 ∧ T v = (s i : ℂ) • v

/-- Definitional iff for `concreteExactSolvabilityPred`. -/
theorem concreteExactSolvabilityPred_def {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (T : V →ₗ[ℂ] V) :
    concreteExactSolvabilityPred T ↔
      ¬ ∃ s : Fin 5 → ℝ, Function.Injective s ∧
        ∀ i : Fin 5, ∃ v : V, v ≠ 0 ∧ T v = (s i : ℂ) • v := by rfl

/-- `concreteExactSolvabilityPred` is invariant under unitary equivalence. -/
theorem concreteExactSolvabilityPred_unitary_invariant
    {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (e : V ≃ₗᵢ[ℂ] W) {T : V →ₗ[ℂ] V}
    (_hT : T.IsSymmetric) :
    concreteExactSolvabilityPred (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) ↔
      concreteExactSolvabilityPred T := by
  simp only [concreteExactSolvabilityPred_def, not_iff_not]
  constructor
  · rintro ⟨s, hs, hv⟩
    refine ⟨s, hs, fun i ↦ ?_⟩
    obtain ⟨w, hw_ne, hw_eq⟩ := hv i
    refine ⟨e.symm w, fun h0 ↦ hw_ne (by simpa using congrArg e h0), ?_⟩
    apply e.injective
    rw [map_smul, e.apply_symm_apply]
    exact hw_eq
  · rintro ⟨s, hs, hv⟩
    refine ⟨s, hs, fun i ↦ ?_⟩
    obtain ⟨v, hv_ne, hv_eq⟩ := hv i
    refine ⟨e v, fun h0 ↦ hv_ne (by simpa using congrArg e.symm h0), ?_⟩
    change e (T (e.symm (e v))) = (s i : ℂ) • e v
    rw [e.symm_apply_apply, ← map_smul]
    exact congrArg e hv_eq

/-- `concreteExactSolvabilityPred` satisfies `ExactSolvabilityAxioms2.{u}`. -/
noncomputable def concreteExactSolvabilityAx2 : ExactSolvabilityAxioms2.{u} where
  isSolved := concreteExactSolvabilityPred
  exists_finiteDim_multFree_not_solved := by
    let ι := ULift.{u} (Fin 5)
    let V := EuclideanSpace ℂ ι
    let d : ι → ℂ := fun k ↦ ((k.down : ℕ) : ℂ)
    let A : Matrix ι ι ℂ := Matrix.diagonal d
    let T := Matrix.toEuclideanLin A
    have hA : A.IsHermitian := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [A, d]
      · simp [A, d, hij, Ne.symm hij]
    have hsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have hmf : HasMultiplicityFreeSpectrum T := fun μ ↦ by
      by_cases hμ : ∃ k₀ : ι, d k₀ = μ
      · obtain ⟨k₀, rfl⟩ := hμ
        let f : Module.End.eigenspace T (d k₀) →ₗ[ℂ] ℂ :=
          { toFun := fun x ↦ (x.1 : V).ofLp k₀
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hf_inj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro x hx; apply Subtype.ext; apply WithLp.ofLp_injective; ext k
          rcases eq_or_ne k k₀ with rfl | hk
          · exact hx
          · have hx_eig : T x.1 = d k₀ • x.1 := Module.End.mem_eigenspace_iff.mp x.2
            have hk_eq := congrArg (fun z : V ↦ z.ofLp k) hx_eig
            simp [T, A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] at hk_eq
            have hd_ne : d k - d k₀ ≠ 0 := by
              intro heq; apply hk; apply ULift.ext; apply Fin.ext
              have := sub_eq_zero.mp heq
              simpa [d, Nat.cast_inj] using this
            exact hk_eq.resolve_left fun h ↦ hd_ne (sub_eq_zero.mpr h)
        exact (f.finrank_le_finrank_of_injective hf_inj).trans (by simp)
      · have hbot : Module.End.eigenspace T μ = ⊥ := by
          rw [eq_bot_iff]; intro v hv
          rw [Module.End.mem_eigenspace_iff] at hv
          apply WithLp.ofLp_injective; ext k
          have hk_eq := congrArg (fun z : V ↦ z.ofLp k) hv
          simp only [T, A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hk_eq
          have hd_ne : d k - μ ≠ 0 := fun heq ↦ hμ ⟨k, sub_eq_zero.mp heq⟩
          have h0 : (d k - μ) * v.ofLp k = 0 := by rw [sub_mul, hk_eq, sub_self]
          exact (mul_eq_zero.mp h0).resolve_left hd_ne
        rw [hbot, finrank_bot]; norm_num
    have hns : ¬ concreteExactSolvabilityPred T := by
      rw [concreteExactSolvabilityPred_def, not_not]
      refine ⟨fun i ↦ (i : ℝ), fun i j hij ↦ Fin.ext (Nat.cast_injective hij), fun i ↦ ?_⟩
      refine ⟨EuclideanSpace.basisFun ι ℂ (ULift.up i), ?_, ?_⟩
      · exact (EuclideanSpace.basisFun ι ℂ).orthonormal.ne_zero (ULift.up i)
      · apply WithLp.ofLp_injective; ext k
        simp [T, A, d, Matrix.toLpLin_apply]
    exact ⟨V, inferInstance, inferInstance, inferInstance, T, hsym, hmf, hns⟩
  not_solved_opDirectSum := fun {V₁ V₂} _ _ _ _ Y Z _ _ hZns ↦ by
    rw [concreteExactSolvabilityPred_def, not_not] at hZns ⊢
    obtain ⟨s, hs, hv⟩ := hZns
    refine ⟨s, hs, fun i ↦ ?_⟩
    obtain ⟨v, hv_ne, hv_eq⟩ := hv i
    refine ⟨WithLp.toLp 2 (0, v), fun h0 ↦ hv_ne (by simpa using congrArg Prod.snd (congrArg
      WithLp.ofLp h0)), ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext <;> simp [opDirectSum_apply, hv_eq]
  not_solved_add_real_smul_id := fun {V} _ _ Z r _ hZns ↦ by
    rw [concreteExactSolvabilityPred_def, not_not] at hZns ⊢
    obtain ⟨s, hs, hv⟩ := hZns
    refine ⟨fun i ↦ s i + r, fun i j hij ↦ hs (add_right_cancel hij), fun i ↦ ?_⟩
    obtain ⟨v, hv_ne, hv_eq⟩ := hv i
    refine ⟨v, hv_ne, ?_⟩
    simp [hv_eq, Complex.ofReal_add, add_smul]

/-- `concreteExactSolvabilityPred` satisfies `ExactSolvabilityAxioms1.{u}`. -/
noncomputable def concreteExactSolvabilityAx1 : ExactSolvabilityAxioms1.{u} :=
  concreteExactSolvabilityAx2.toAxioms1

/-- Concrete solved operator in dimension 2: the zero operator on `EuclideanSpace ℂ (Fin 2)`
satisfies `concreteExactSolvabilityPred`. -/
theorem concreteExactSolvabilityPred_solved_dim_two :
    concreteExactSolvabilityPred
      (0 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rintro ⟨s, hs, hv⟩
  have hval : ∀ i : Fin 5, s i = 0 := fun i ↦ by
    obtain ⟨v, hv_ne, hv_eq⟩ := hv i
    simp only [LinearMap.zero_apply] at hv_eq
    have hsc : (s i : ℂ) = 0 := (smul_eq_zero.mp hv_eq.symm).resolve_right hv_ne
    exact Complex.ofReal_eq_zero.mp hsc
  have h01 : (0 : Fin 5) = 1 := hs (by rw [hval 0, hval 1])
  exact absurd h01 (by decide)

/-- Non-zero solved operator in dimension 2: the identity operator on `EuclideanSpace ℂ (Fin 2)`
satisfies `concreteExactSolvabilityPred`. -/
theorem concreteExactSolvabilityPred_id_solved_dim_two :
    concreteExactSolvabilityPred
      (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rintro ⟨s, hs, hv⟩
  have hval : ∀ i : Fin 5, s i = 1 := fun i ↦ by
    obtain ⟨v, hv_ne, hv_eq⟩ := hv i
    simp only [LinearMap.id_apply] at hv_eq
    have hzero : ((1 - (s i : ℂ)) • v) = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hv_eq
    have hsc : (1 : ℂ) - (s i : ℂ) = 0 := (smul_eq_zero.mp hzero).resolve_right hv_ne
    exact Complex.ofReal_eq_one.mp (sub_eq_zero.mp hsc).symm
  have h01 : (0 : Fin 5) = 1 := hs (by rw [hval 0, hval 1])
  exact absurd h01 (by decide)

/-- Concrete unsolved multiplicity-free operator in dimension 5: `diag(0, 1, 2, 3, 4)` on
`EuclideanSpace ℂ (Fin 5)` is symmetric, multiplicity-free, and fails
`concreteExactSolvabilityPred`. -/
theorem concreteExactSolvabilityPred_not_solved_dim_five :
    let T : EuclideanSpace ℂ (Fin 5) →ₗ[ℂ] EuclideanSpace ℂ (Fin 5) :=
      Matrix.toEuclideanLin (Matrix.diagonal fun k : Fin 5 ↦ (k : ℂ))
    T.IsSymmetric ∧ HasMultiplicityFreeSpectrum T ∧ ¬ concreteExactSolvabilityPred T := by
  intro T
  let d : Fin 5 → ℂ := fun k ↦ (k : ℂ)
  let A : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal d
  have hA : A.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [A, d]
    · simp [A, d, hij, Ne.symm hij]
  have hsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hmf : HasMultiplicityFreeSpectrum T := fun μ ↦ by
    by_cases hμ : ∃ k₀ : Fin 5, d k₀ = μ
    · obtain ⟨k₀, rfl⟩ := hμ
      let f : Module.End.eigenspace T (d k₀) →ₗ[ℂ] ℂ :=
        { toFun := fun x ↦ (x.1 : EuclideanSpace ℂ (Fin 5)).ofLp k₀
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx; apply Subtype.ext; apply WithLp.ofLp_injective; ext k
        rcases eq_or_ne k k₀ with rfl | hk
        · exact hx
        · have hx_eig : T x.1 = d k₀ • x.1 := Module.End.mem_eigenspace_iff.mp x.2
          have hk_eq := congrArg (fun z : EuclideanSpace ℂ (Fin 5) ↦ z.ofLp k) hx_eig
          simp only [T, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hk_eq
          have hd_ne : d k - d k₀ ≠ 0 := fun heq ↦ hk (Fin.ext (by
            simpa [d, Nat.cast_inj] using sub_eq_zero.mp heq))
          have h0 : (d k - d k₀) * (x.1 : EuclideanSpace ℂ (Fin 5)).ofLp k = 0 := by
            rw [sub_mul, hk_eq, sub_self]
          exact (mul_eq_zero.mp h0).resolve_left hd_ne
      exact (f.finrank_le_finrank_of_injective hf_inj).trans (by simp)
    · have hbot : Module.End.eigenspace T μ = ⊥ := by
        rw [eq_bot_iff]; intro v hv
        rw [Module.End.mem_eigenspace_iff] at hv
        apply WithLp.ofLp_injective; ext k
        have hk_eq := congrArg (fun z : EuclideanSpace ℂ (Fin 5) ↦ z.ofLp k) hv
        simp only [T, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hk_eq
        have hd_ne : d k - μ ≠ 0 := fun heq ↦ hμ ⟨k, sub_eq_zero.mp heq⟩
        have h0 : (d k - μ) * v.ofLp k = 0 := by rw [sub_mul, hk_eq, sub_self]
        exact (mul_eq_zero.mp h0).resolve_left hd_ne
      rw [hbot, finrank_bot]; norm_num
  have hns : ¬ concreteExactSolvabilityPred T := by
    rw [concreteExactSolvabilityPred_def, not_not]
    refine ⟨fun i ↦ (i : ℝ), fun i j hij ↦ Fin.ext (Nat.cast_injective hij),
      fun i ↦ ?_⟩
    refine ⟨EuclideanSpace.basisFun (Fin 5) ℂ i,
      (EuclideanSpace.basisFun (Fin 5) ℂ).orthonormal.ne_zero i, ?_⟩
    apply WithLp.ofLp_injective; ext k
    simp [T, Matrix.toLpLin_apply]
  exact ⟨hsym, hmf, hns⟩

/-- Concrete non-diagonal $2 \times 2$ positive-definite Hermitian matrix witness
`A₀ = !![3, 1; 1, 3]` (eigenvalues $2, 4 > 0$) with $U = 1$: `paradoxHam A₀ 1` is jointly a
bosonic Hamiltonian, Yang–Baxter integrable, and completely integrable. -/
theorem concrete_two_by_two_paradoxHam_integrable :
    let A₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(3 : ℂ), 1; 1, 3]
    IsBosonicHamiltonian (paradoxHam A₀ 1) ∧
      IsYangBaxterIntegrable (paradoxHam A₀ 1) ∧
      IsCompletelyIntegrable (paradoxHam A₀ 1) := by
  intro A₀
  have hA₀ : A₀.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hA₀00 : A₀ 0 0 = 3 := rfl
  have hA₀01 : A₀ 0 1 = 1 := rfl
  have hA₀10 : A₀ 1 0 = 1 := rfl
  have hA₀11 : A₀ 1 1 = 3 := rfl
  have hmf₀ : HasMultiplicityFreeSpectrum (Matrix.toEuclideanLin A₀) := fun μ ↦ by
    let f : Module.End.eigenspace (Matrix.toEuclideanLin A₀) μ →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ (x.1 : EuclideanSpace ℂ (Fin 2)).ofLp 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx_eig := Module.End.mem_eigenspace_iff.mp x.2
      have hrow0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 0) hx_eig
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        hA₀00, hA₀01, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hrow0
      have h0 : (x.1 : EuclideanSpace ℂ (Fin 2)).ofLp 0 = 0 := hx
      rw [h0, mul_zero, zero_add, one_mul] at hrow0
      apply Subtype.ext; apply WithLp.ofLp_injective; ext k
      fin_cases k
      · exact h0
      · simpa using hrow0
    exact (f.finrank_le_finrank_of_injective hf_inj).trans (by simp)
  have hpos₀ : ∀ i : Fin 2, 0 < hA₀.eigenvalues i := fun i ↦ by
    let v := hA₀.eigenvectorBasis i
    have hnorm : ‖v‖ = 1 := hA₀.eigenvectorBasis.orthonormal.1 i
    have hnorm_sq : ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at h
      exact h
    have hv_eig := hA₀.mulVec_eigenvectorBasis i
    have hinner : ⟪v, WithLp.toLp 2 (A₀ *ᵥ v.ofLp)⟫_ℂ = (hA₀.eigenvalues i : ℂ) := by
      have hv_eig' : A₀ *ᵥ v.ofLp = (hA₀.eigenvalues i : ℂ) • v.ofLp := by
        rw [hv_eig]; ext k; exact Complex.real_smul
      rw [hv_eig', WithLp.toLp_smul, inner_smul_right,
        show ⟪v, v⟫_ℂ = (‖v‖ : ℂ) ^ 2 from inner_self_eq_norm_sq_to_K v, hnorm]
      simp
    have hre : (hA₀.eigenvalues i) =
        3 * ‖v.ofLp 0‖ ^ 2 + 3 * ‖v.ofLp 1‖ ^ 2 +
          2 * (star (v.ofLp 0) * v.ofLp 1).re := by
      have h1 := congrArg Complex.re hinner
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        WithLp.ofLp_toLp] at h1
      simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA₀00, hA₀01, hA₀10, hA₀11,
        Pi.star_apply] at h1
      have hsum_eq :
          (3 * v.ofLp 0 + 1 * v.ofLp 1) * star (v.ofLp 0) +
            (1 * v.ofLp 0 + 3 * v.ofLp 1) * star (v.ofLp 1) =
          (3 : ℂ) * (v.ofLp 0 * star (v.ofLp 0)) +
            (3 : ℂ) * (v.ofLp 1 * star (v.ofLp 1)) +
            (v.ofLp 0 * star (v.ofLp 1) + v.ofLp 1 * star (v.ofLp 0)) := by ring
      have hre_add : ∀ a b : ℂ, (a + b).re = a.re + b.re := fun _ _ ↦ rfl
      have hre_three : ∀ z : ℂ, ((3 : ℂ) * z).re = (3 : ℝ) * z.re := fun z ↦ by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      rw [hsum_eq, hre_add, hre_add, hre_add, hre_three, hre_three, Complex.ofReal_re] at h1
      have h0sq : (v.ofLp 0 * star (v.ofLp 0)).re = ‖v.ofLp 0‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h1sq : (v.ofLp 1 * star (v.ofLp 1)).re = ‖v.ofLp 1‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hcross : (v.ofLp 0 * star (v.ofLp 1)).re = (star (v.ofLp 0) * v.ofLp 1).re := by
        rw [← Complex.conj_re (v.ofLp 0 * star (v.ofLp 1)), map_mul, Complex.star_def,
          Complex.conj_conj]
      rw [h0sq, h1sq, hcross, mul_comm (v.ofLp 1) (star (v.ofLp 0))] at h1
      linarith
    have hbound : |(star (v.ofLp 0) * v.ofLp 1).re| ≤ ‖v.ofLp 0‖ * ‖v.ofLp 1‖ := by
      calc |(star (v.ofLp 0) * v.ofLp 1).re|
          ≤ ‖star (v.ofLp 0) * v.ofLp 1‖ := Complex.abs_re_le_norm _
        _ = ‖v.ofLp 0‖ * ‖v.ofLp 1‖ := by rw [norm_mul, norm_star]
    have hsq_nonneg : 0 ≤ (‖v.ofLp 0‖ - ‖v.ofLp 1‖) ^ 2 := sq_nonneg _
    have hneg_re : -(2 * (‖v.ofLp 0‖ * ‖v.ofLp 1‖)) ≤ 2 * (star (v.ofLp 0) * v.ofLp 1).re := by
      linarith [(abs_le.mp hbound).1]
    linarith
  have hci := isCompletelyIntegrable_paradoxHam_of_pos_eigs hA₀ hmf₀ hpos₀ 1
  exact ⟨(isCompletelyIntegrable_def.mp hci).1,
    isYangBaxterIntegrable_paradoxHam hA₀ 1 (Or.inl one_ne_zero), hci⟩

end ConcreteWitnesses

end Papers.arxiv_2105_02437
