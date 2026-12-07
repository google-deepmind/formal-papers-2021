module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bendokat, Ralf Zimmermann,
   "Efficient Quasi-Geodesics on the Stiefel Manifold", arXiv:2105.07017,
   https://arxiv.org/abs/2105.07017, DOI: https://doi.org/10.1007/978-3-030-80209-7_82. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2105_07017.Defs
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Economy-Size Quasi-Geodesics on the Stiefel Manifold

Formalizes Section 3.1 (Proposition 1, Algorithm 1, and Proposition 2) of Thomas Bendokat and
Ralf Zimmermann, *Efficient Quasi-Geodesics on the Stiefel Manifold* (`arXiv:2105.07017`,
`quasigeodesics_arxiv.tex`), using standard Lean axioms.

## Main definitions and results

* `IsStiefelRetraction`, `simpleRetraction`, `isStiefelRetraction_simpleRetraction`: intrinsic
  retraction $R_U^{\mathrm{s}}(\Delta)$ on $\mathrm{St}(n, p)$.
* `simpleQuasiGeodesicSVD`, `simpleQuasiGeodesicBlock`, `simpleQuasiGeodesicPerp`: compact-SVD
  and block-exponential representations and their equivalence (`simpleRetraction_smul_eq_block`,
  `simpleQuasiGeodesicSVD_eq_block`).
* `proposition_1`: Proposition 1 (properties (1)–(6), orthonormal completion, quasi-geodesic
  property, and geodesic iff $B A = 0$).
* `posSemidef_eq_of_mul_self_eq`, `principalRealMatrixLog_mem_skewAdjoint_and_exp_eq`: PSD
  square-root uniqueness and skew-symmetric principal logarithm on $O(p)$ without eigenvalue $-1$.
* `algSimpleQuasiGeodesic`, `proposition_2`, `proposition_2_of_isUnit_add_one`: Algorithm 1 and
  repaired Proposition 2.
* `prop2_counterexample_stiefel_2_1`, `prop2_counterexample_stiefel_3_2`,
  `proposition_1_nonvacuous_witness`, `proposition_2_nonvacuous_witness`: Proposition 2
  counterexamples and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2105_07017

open Matrix PaperLib
open scoped Matrix.Norms.L2Operator

/-! ### 1. Retraction and Three Representations -/

/-- A smooth retraction on $\mathrm{St}(n, p)$: $R$ is jointly smooth in $(U, \Delta)$, and for
every $U \in \mathrm{St}(n, p)$, $R_U$ maps $T_U \mathrm{St}(n, p)$ into $\mathrm{St}(n, p)$,
fixes $U$ at $0$, and has directional derivative $\Delta$ at $0$ along every
$\Delta \in T_U \mathrm{St}(n, p)$. -/
def IsStiefelRetraction {n p : ℕ}
    (R : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry R) ∧
  ∀ U ∈ Stiefel n p,
    (∀ Δ ∈ StiefelTangent U, R U Δ ∈ Stiefel n p) ∧
    R U 0 = U ∧
    (∀ Δ ∈ StiefelTangent U, HasDerivAt (fun t : ℝ ↦ R U (t • Δ)) Δ 0)

/-- Definitional expansion of `IsStiefelRetraction`. -/
theorem isStiefelRetraction_def {n p : ℕ}
    (R : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ) :
    IsStiefelRetraction R ↔
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry R) ∧
      ∀ U ∈ Stiefel n p,
        (∀ Δ ∈ StiefelTangent U, R U Δ ∈ Stiefel n p) ∧
        R U 0 = U ∧ (∀ Δ ∈ StiefelTangent U, HasDerivAt (fun t : ℝ ↦ R U (t • Δ)) Δ 0) :=
  Iff.rfl

/-- Intrinsic economy-size retraction $R_U^{\mathrm{s}}(\Delta)$ on $\mathrm{St}(n, p)$. -/
noncomputable def simpleRetraction {n p : ℕ}
    (U Δ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  NormedSpace.exp ((1 - U * Uᵀ) * Δ * Uᵀ - U * Δᵀ * (1 - U * Uᵀ)) * U *
    NormedSpace.exp (Uᵀ * Δ)

/-- Definitional expansion of `simpleRetraction`. -/
theorem simpleRetraction_def {n p : ℕ} (U Δ : Matrix (Fin n) (Fin p) ℝ) :
    simpleRetraction U Δ =
      NormedSpace.exp ((1 - U * Uᵀ) * Δ * Uᵀ - U * Δᵀ * (1 - U * Uᵀ)) * U *
        NormedSpace.exp (Uᵀ * Δ) := by rfl

/-- Compact-SVD representation of the economy-size quasi-geodesic (eq. (3)). -/
noncomputable def simpleQuasiGeodesicSVD {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ) (σ : Fin p → ℝ)
    (V A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  (U * V * Matrix.diagonal (fun i ↦ Real.cos (t * σ i)) +
    Q * Matrix.diagonal (fun i ↦ Real.sin (t * σ i))) * Vᵀ * NormedSpace.exp (t • A)

/-- Definitional expansion of `simpleQuasiGeodesicSVD`. -/
theorem simpleQuasiGeodesicSVD_def {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ) (σ : Fin p → ℝ)
    (V A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    simpleQuasiGeodesicSVD U Q σ V A t =
      (U * V * Matrix.diagonal (fun i ↦ Real.cos (t * σ i)) +
        Q * Matrix.diagonal (fun i ↦ Real.sin (t * σ i))) * Vᵀ * NormedSpace.exp (t • A) := by rfl

/-- Block-exponential representation of the economy-size quasi-geodesic. -/
noncomputable def simpleQuasiGeodesicBlock {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  hcatMat U U_perp * NormedSpace.exp (t • Matrix.fromBlocks 0 (-Bᵀ) B 0) *
    vcatMat (NormedSpace.exp (t • A)) (0 : Matrix (Fin q) (Fin p) ℝ)

/-- Definitional expansion of `simpleQuasiGeodesicBlock`. -/
theorem simpleQuasiGeodesicBlock_def {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    simpleQuasiGeodesicBlock U U_perp A B t =
      hcatMat U U_perp * NormedSpace.exp (t • Matrix.fromBlocks 0 (-Bᵀ) B 0) *
        vcatMat (NormedSpace.exp (t • A)) (0 : Matrix (Fin q) (Fin p) ℝ) := by rfl

/-- Orthonormal completion $\gamma_\perp(t)$ of `simpleQuasiGeodesicBlock` (Proposition 1). -/
noncomputable def simpleQuasiGeodesicPerp {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) : Matrix (Fin n) (Fin q) ℝ :=
  hcatMat U U_perp * NormedSpace.exp (t • Matrix.fromBlocks 0 (-Bᵀ) B 0) *
    vcatMat (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)

/-- Definitional expansion of `simpleQuasiGeodesicPerp`. -/
theorem simpleQuasiGeodesicPerp_def {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    simpleQuasiGeodesicPerp U U_perp B t =
      hcatMat U U_perp * NormedSpace.exp (t • Matrix.fromBlocks 0 (-Bᵀ) B 0) *
        vcatMat (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) := by rfl

/-! ### 2. Calculus Helpers, Retraction Verification, and Equivalence -/

private lemma hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun u ↦ f u i j) (f' i j) t := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  constructor
  · intro hf i j
    let L : Matrix m n ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    exact L.hasFDerivAt.comp_hasDerivAt t hf
  · intro h
    have hsum : ∀ M : Matrix m n ℝ,
        M = ∑ i : m, ∑ j : n, M i j • Matrix.single i j (1 : ℝ) := fun M ↦ by
      ext a b
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hf : f = fun u ↦ ∑ i : m, ∑ j : n, f u i j • Matrix.single i j (1 : ℝ) :=
      funext fun u ↦ hsum (f u)
    rw [hf, hsum f']
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

private lemma hasDerivAt_matMul {m k l : Type*} [Finite m] [Fintype k] [Finite l]
    {f : ℝ → Matrix m k ℝ} {g : ℝ → Matrix k l ℝ} {f' : Matrix m k ℝ} {g' : Matrix k l ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ f u * g u) (f' * g t + f t * g') t :=
  hasDerivAt_matrix_iff.2 fun i j ↦ by
    simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun r _ ↦
        (hasDerivAt_matrix_iff.1 hf i r).mul (hasDerivAt_matrix_iff.1 hg r j)

private lemma contDiff_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k l : ℕ} {f : E → Matrix (Fin m) (Fin k) ℝ} {h : E → Matrix (Fin k) (Fin l) ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ f x * h x) := by
  let B : Matrix (Fin m) (Fin k) ℝ →L[ℝ] Matrix (Fin k) (Fin l) ℝ →L[ℝ]
      Matrix (Fin m) (Fin l) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap
          { toFun := fun N ↦ M * N
            map_add' := fun N₁ N₂ ↦ Matrix.mul_add M N₁ N₂
            map_smul' := fun r N ↦ Matrix.mul_smul M r N }
        map_add' := fun M₁ M₂ ↦ by ext N i j; simp [Matrix.add_mul]
        map_smul' := fun r M ↦ by ext N i j; simp [Matrix.smul_mul] }
  exact B.isBoundedBilinearMap.contDiff.comp (hf.prodMk hh)

private lemma contDiff_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} {f : E → Matrix (Fin m) (Fin k) ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (f x)ᵀ) := by
  let T : Matrix (Fin m) (Fin k) ℝ →L[ℝ] Matrix (Fin k) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun _ _ ↦ Matrix.transpose_add _ _
        map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ }
  exact T.contDiff.comp hf

theorem simpleRetraction_zero {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) :
    simpleRetraction U 0 = U := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  simp [simpleRetraction_def]

theorem simpleRetraction_mem_stiefel {n p : ℕ} {U Δ : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) (hΔ : Δ ∈ StiefelTangent U) :
    simpleRetraction U Δ ∈ Stiefel n p := by
  rw [mem_stiefel_iff, simpleRetraction_def]
  let K : Matrix (Fin n) (Fin n) ℝ := (1 - U * Uᵀ) * Δ * Uᵀ - U * Δᵀ * (1 - U * Uᵀ)
  have hK : K ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) := by
    rw [mem_skewAdjoint_real_iff]
    simp only [K, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.mul_assoc, neg_sub]
  have h1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (exp_skewAdjoint_mem_orthogonalGroup hK)
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1
    (exp_skewAdjoint_mem_orthogonalGroup (mem_skewAdjoint_real_iff.2 (mem_stiefelTangent_iff.1 hΔ)))
  calc
    (NormedSpace.exp K * U * NormedSpace.exp (Uᵀ * Δ))ᵀ *
      (NormedSpace.exp K * U * NormedSpace.exp (Uᵀ * Δ))
        = (NormedSpace.exp (Uᵀ * Δ))ᵀ * (Uᵀ * ((NormedSpace.exp K)ᵀ * NormedSpace.exp K) * U) *
            NormedSpace.exp (Uᵀ * Δ) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, mem_stiefel_iff.1 hU, Matrix.mul_one, h2]

/-- `simpleRetraction` is jointly smooth (`ContDiff ℝ ⊤`) in `(U, Δ)`. -/
theorem contDiff_uncurry_simpleRetraction {n p : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (simpleRetraction (n := n) (p := p))) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hU : ContDiff ℝ (⊤ : ℕ∞)
      (fun P : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦ P.1) := contDiff_fst
  have hΔ : ContDiff ℝ (⊤ : ℕ∞)
      (fun P : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦ P.2) := contDiff_snd
  have hUt := contDiff_transpose hU
  have hΔt := contDiff_transpose hΔ
  have hP : ContDiff ℝ (⊤ : ℕ∞)
      (fun P : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦ 1 - P.1 * P.1ᵀ) :=
    contDiff_const.sub (contDiff_matMul hU hUt)
  have hK : ContDiff ℝ (⊤ : ℕ∞)
      (fun P : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦
        (1 - P.1 * P.1ᵀ) * P.2 * P.1ᵀ - P.1 * P.2ᵀ * (1 - P.1 * P.1ᵀ)) :=
    (contDiff_matMul (contDiff_matMul hP hΔ) hUt).sub
      (contDiff_matMul (contDiff_matMul hU hΔt) hP)
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun P : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦
        NormedSpace.exp
          ((1 - P.1 * P.1ᵀ) * P.2 * P.1ᵀ - P.1 * P.2ᵀ * (1 - P.1 * P.1ᵀ)) * P.1) :=
    contDiff_matMul ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp hK) hU
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun P : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦
        NormedSpace.exp (P.1ᵀ * P.2)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_matMul hUt hΔ)
  exact contDiff_matMul h1 h2

theorem contDiff_simpleRetraction {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (simpleRetraction U) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hU : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Matrix (Fin n) (Fin p) ℝ ↦ U) := contDiff_const
  have hΔ : ContDiff ℝ (⊤ : ℕ∞) (fun Δ : Matrix (Fin n) (Fin p) ℝ ↦ Δ) := contDiff_id
  have hUt := contDiff_transpose hU
  have hΔt := contDiff_transpose hΔ
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Matrix (Fin n) (Fin p) ℝ ↦ 1 - U * Uᵀ) :=
    contDiff_const.sub (contDiff_matMul hU hUt)
  have hK := (contDiff_matMul (contDiff_matMul hP hΔ) hUt).sub
    (contDiff_matMul (contDiff_matMul hU hΔt) hP)
  have h1 := contDiff_matMul ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp hK) hU
  have h2 := (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_matMul hUt hΔ)
  exact contDiff_matMul h1 h2

theorem hasDerivAt_simpleRetraction_smul_zero {n p : ℕ} {U Δ : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) :
    HasDerivAt (fun t : ℝ ↦ simpleRetraction U (t • Δ)) Δ 0 := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  let K : Matrix (Fin n) (Fin n) ℝ := (1 - U * Uᵀ) * Δ * Uᵀ - U * Δᵀ * (1 - U * Uᵀ)
  have hfun : (fun t : ℝ ↦ simpleRetraction U (t • Δ)) =
      fun t : ℝ ↦ (NormedSpace.exp (t • K) * U) * NormedSpace.exp (t • (Uᵀ * Δ)) := by
    funext t; rw [simpleRetraction_def]
    simp only [K, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have h1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • K) * U)
      ((NormedSpace.exp ((0 : ℝ) • K) * K) * U) 0 := by
    simpa using hasDerivAt_matMul (hasDerivAt_exp_smul_mat K 0) (hasDerivAt_const 0 U)
  have hprod := hasDerivAt_matMul h1 (hasDerivAt_exp_smul_mat (Uᵀ * Δ) 0)
  have hUtU : Uᵀ * U = 1 := mem_stiefel_iff.1 hU
  have hKU : K * U = (1 - U * Uᵀ) * Δ := by
    have hp : (1 - U * Uᵀ) * U = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one, sub_self]
    simp only [K, Matrix.sub_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one, hp, Matrix.mul_zero,
      sub_zero]
  have hval : (NormedSpace.exp ((0 : ℝ) • K) * K * U) * NormedSpace.exp ((0 : ℝ) • (Uᵀ * Δ)) +
      (NormedSpace.exp ((0 : ℝ) • K) * U) * (NormedSpace.exp ((0 : ℝ) • (Uᵀ * Δ)) * (Uᵀ * Δ)) =
      Δ := by
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, hKU,
      Matrix.sub_mul, Matrix.mul_assoc, sub_add_cancel]
  rw [hfun]; rwa [hval] at hprod

/-- `simpleRetraction` is a smooth retraction on $\mathrm{St}(n, p)$. -/
theorem isStiefelRetraction_simpleRetraction {n p : ℕ} :
    IsStiefelRetraction (simpleRetraction (n := n) (p := p)) :=
  ⟨contDiff_uncurry_simpleRetraction, fun _ hU ↦
    ⟨fun _ hΔ ↦ simpleRetraction_mem_stiefel hU hΔ,
     simpleRetraction_zero _, fun _ _ ↦ hasDerivAt_simpleRetraction_smul_zero hU⟩⟩

/-- Equivalence of $t \mapsto R_U^{\mathrm{s}}(t\Delta)$ and `simpleQuasiGeodesicBlock`. -/
theorem simpleRetraction_smul_eq_block {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    simpleRetraction U (t • (U * A + U_perp * B)) =
      simpleQuasiGeodesicBlock U U_perp A B t := by
  let Δ : Matrix (Fin n) (Fin p) ℝ := U * A + U_perp * B
  have hUtΔ : Uᵀ * Δ = A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hcomp.transpose_mul_self_left, Matrix.one_mul,
      ← Matrix.mul_assoc, hcomp.transpose_mul_perp, Matrix.zero_mul, add_zero]
  have hPΔ : (1 - U * Uᵀ) * Δ = U_perp * B := by
    rw [← hcomp.perp_mul_perp_transpose, Matrix.mul_add, Matrix.mul_assoc U_perp,
      ← Matrix.mul_assoc U_perpᵀ, hcomp.perp_transpose_mul, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, Matrix.mul_assoc U_perp, ← Matrix.mul_assoc U_perpᵀ,
      hcomp.transpose_mul_self_right, Matrix.one_mul]
  let K : Matrix (Fin n) (Fin n) ℝ := (1 - U * Uᵀ) * Δ * Uᵀ - U * Δᵀ * (1 - U * Uᵀ)
  have hKeq : K = U_perp * B * Uᵀ - U * Bᵀ * U_perpᵀ := by
    have hPΔt : Δᵀ * (1 - U * Uᵀ) = Bᵀ * U_perpᵀ := by
      simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose] using congr_arg Matrix.transpose hPΔ
    simp only [K, hPΔ, Matrix.mul_assoc, hPΔt]
  let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 0 (-Bᵀ) B 0
  have hKW : K * hcatMat U U_perp = hcatMat U U_perp * M := by
    rw [mul_hcatMat, hcatMat_mul_fromBlocks]
    have hKU : K * U = U_perp * B := by
      simp only [hKeq, Matrix.sub_mul, Matrix.mul_assoc, hcomp.transpose_mul_self_left,
        hcomp.perp_transpose_mul, Matrix.mul_one, Matrix.mul_zero, sub_zero]
    have hKUp : K * U_perp = -(U * Bᵀ) := by
      simp only [hKeq, Matrix.sub_mul, Matrix.mul_assoc, hcomp.transpose_mul_perp,
        hcomp.transpose_mul_self_right, Matrix.mul_zero, Matrix.mul_one, zero_sub]
    simp [hKU, hKUp, Matrix.mul_neg]
  rw [simpleRetraction_def, simpleQuasiGeodesicBlock_def]
  have hKsmul : (1 - U * Uᵀ) * (t • Δ) * Uᵀ - U * (t • Δ)ᵀ * (1 - U * Uᵀ) = t • K := by
    simp only [K, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [hKsmul, Matrix.mul_smul, hUtΔ]
  calc
    NormedSpace.exp (t • K) * U * NormedSpace.exp (t • A)
        = NormedSpace.exp (t • K) * (hcatMat U U_perp *
            vcatMat (NormedSpace.exp (t • A)) (0 : Matrix (Fin q) (Fin p) ℝ)) := by
          rw [hcatMat_mul_vcatMat, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    _ = hcatMat U U_perp * NormedSpace.exp (t • M) *
          vcatMat (NormedSpace.exp (t • A)) (0 : Matrix (Fin q) (Fin p) ℝ) := by
          rw [← Matrix.mul_assoc, exp_smul_mul_eq_mul_exp_smul hKW t]

private lemma hasDerivAt_mul_diagonal_mul {m p k : ℕ}
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin k) ℝ)
    (f f' : ℝ → Fin p → ℝ) (t : ℝ)
    (hf : ∀ i : Fin p, HasDerivAt (fun u ↦ f u i) (f' t i) t) :
    HasDerivAt (fun u ↦ P * Matrix.diagonal (f u) * Q)
      (P * Matrix.diagonal (f' t) * Q) t :=
  hasDerivAt_matrix_iff.2 fun a b ↦ by
    have h : ∀ d : Fin p → ℝ, (P * Matrix.diagonal d * Q) a b = ∑ i : Fin p, P a i * d i * Q i b :=
      fun d ↦ by rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
    simp_rw [h]
    exact HasDerivAt.fun_sum fun i _ ↦ ((hf i).const_mul (P a i)).mul_const (Q i b)

private lemma hasDerivAt_vcatMat {m₁ m₂ k : ℕ}
    {f : ℝ → Matrix (Fin m₁) (Fin k) ℝ} {g : ℝ → Matrix (Fin m₂) (Fin k) ℝ}
    {f' : Matrix (Fin m₁) (Fin k) ℝ} {g' : Matrix (Fin m₂) (Fin k) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ vcatMat (f u) (g u)) (vcatMat f' g') t :=
  hasDerivAt_matrix_iff.2 fun i j ↦ by
    cases i with
    | inl a => simpa using hasDerivAt_matrix_iff.1 hf a j
    | inr b => simpa using hasDerivAt_matrix_iff.1 hg b j

/-- Equivalence of `simpleQuasiGeodesicSVD` and `simpleQuasiGeodesicBlock` (valid even when
singular values vanish). -/
theorem simpleQuasiGeodesicSVD_eq_block {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ)
    (D : Matrix.CompactSVD n p p) (hD : D.IsCompactSVD (U_perp * B)) (t : ℝ) :
    simpleQuasiGeodesicSVD U D.U D.s D.V A t =
      simpleQuasiGeodesicBlock U U_perp A B t := by
  let _ : NormedAlgebra ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
  rcases (Matrix.CompactSVD.isCompactSVD_iff D (U_perp * B)).1 hD with ⟨hQtQ, hVtV, _, heval⟩
  rw [Matrix.CompactSVD.eval_def] at heval
  have hVVt : D.V * D.Vᵀ = 1 := mul_eq_one_comm.1 hVtV
  let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 0 (-Bᵀ) B 0
  let g : ℝ → Matrix (Fin p ⊕ Fin q) (Fin p) ℝ := fun u ↦
    vcatMat (D.V * Matrix.diagonal (fun i ↦ Real.cos (u * D.s i)) * D.Vᵀ)
      (U_perpᵀ * D.U * Matrix.diagonal (fun i ↦ Real.sin (u * D.s i)) * D.Vᵀ)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (M * g u) u := fun u ↦ by
    have h1 := hasDerivAt_mul_diagonal_mul D.V D.Vᵀ
      (fun x i ↦ Real.cos (x * D.s i)) (fun x i ↦ -(D.s i * Real.sin (x * D.s i))) u fun i ↦ by
        simpa [mul_comm] using ((hasDerivAt_id u).mul_const (D.s i)).cos
    have h2 := hasDerivAt_mul_diagonal_mul (U_perpᵀ * D.U) D.Vᵀ
      (fun x i ↦ Real.sin (x * D.s i)) (fun x i ↦ D.s i * Real.cos (x * D.s i)) u fun i ↦ by
        simpa [mul_comm] using ((hasDerivAt_id u).mul_const (D.s i)).sin
    have hBtU : Bᵀ * U_perpᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
        congr_arg Matrix.transpose heval
    have htop : -Bᵀ * (U_perpᵀ * D.U * Matrix.diagonal (fun i ↦ Real.sin (u * D.s i)) * D.Vᵀ) =
        D.V * Matrix.diagonal (fun i ↦ -(D.s i * Real.sin (u * D.s i))) * D.Vᵀ := by
      rw [Matrix.neg_mul, ← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Bᵀ,
        hBtU]
      simp only [Matrix.mul_assoc, hQtQ, Matrix.one_mul]
      rw [← Matrix.mul_assoc (Matrix.diagonal D.s), Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_neg, Matrix.neg_mul, Matrix.mul_neg]
    have hB : B = U_perpᵀ * D.U * Matrix.diagonal D.s * D.Vᵀ := by
      rw [← Matrix.one_mul B, ← hcomp.transpose_mul_self_right, Matrix.mul_assoc, heval]
      simp only [Matrix.mul_assoc]
    have hbot : B * (D.V * Matrix.diagonal (fun i ↦ Real.cos (u * D.s i)) * D.Vᵀ) =
        U_perpᵀ * D.U * Matrix.diagonal (fun i ↦ D.s i * Real.cos (u * D.s i)) * D.Vᵀ := by
      rw [hB]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D.Vᵀ, hVtV, Matrix.one_mul]
      rw [← Matrix.mul_assoc (Matrix.diagonal D.s), Matrix.diagonal_mul_diagonal]
    have hMg : M * g u = vcatMat
        (D.V * Matrix.diagonal (fun i ↦ -(D.s i * Real.sin (u * D.s i))) * D.Vᵀ)
        (U_perpᵀ * D.U * Matrix.diagonal (fun i ↦ D.s i * Real.cos (u * D.s i)) * D.Vᵀ) := by
      simp only [M, g, fromBlocks_mul_vcatMat, Matrix.zero_mul, zero_add, add_zero, htop, hbot]
    rw [hMg]; exact hasDerivAt_vcatMat h1 h2
  let F : ℝ → Matrix (Fin p ⊕ Fin q) (Fin p) ℝ := fun u ↦ NormedSpace.exp (u • (-M)) * g u
  have hF_deriv : ∀ u : ℝ, HasDerivAt F 0 u := fun u ↦ by
    have hprod := hasDerivAt_matMul (hasDerivAt_exp_smul_mat (-M) u) (hg_deriv u)
    have hz : NormedSpace.exp (u • (-M)) * (-M) * g u + NormedSpace.exp (u • (-M)) * (M * g u) =
        0 := by simp [Matrix.mul_assoc]
    rwa [hz] at hprod
  have hF_const := is_const_of_deriv_eq_zero (fun u ↦ (hF_deriv u).differentiableAt)
    (fun u ↦ (hF_deriv u).deriv) t 0
  let e₁ : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
    vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ)
  have hgt : g t = NormedSpace.exp (t • M) * e₁ := by
    have hc : Commute (t • M) (t • (-M)) := ((Commute.neg_right rfl).smul_left t).smul_right t
    have hF0 : F 0 = e₁ := by simp [F, g, e₁, hVVt]
    calc
      g t = (NormedSpace.exp (t • M) * NormedSpace.exp (t • (-M))) * g t := by
            rw [← NormedSpace.exp_add_of_commute hc]; simp [smul_neg]
      _ = NormedSpace.exp (t • M) * e₁ := by rw [Matrix.mul_assoc, ← hF0, ← hF_const]
  have hUtQsin : Uᵀ * D.U * Matrix.diagonal (fun i ↦ Real.sin (t * D.s i)) = 0 := by
    have hUtQs : Uᵀ * D.U * Matrix.diagonal D.s = 0 := by
      calc
        Uᵀ * D.U * Matrix.diagonal D.s = Uᵀ * (U_perp * B) * D.V := by
          rw [heval]; simp only [Matrix.mul_assoc, hVtV, Matrix.mul_one]
        _ = 0 := by
          rw [← Matrix.mul_assoc Uᵀ, hcomp.transpose_mul_perp, Matrix.zero_mul, Matrix.zero_mul]
    ext i j; simp only [Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hs : D.s j = 0
    · simp [hs]
    · have hij := congr_fun (congr_fun hUtQs i) j
      simp only [Matrix.mul_diagonal, Matrix.zero_apply] at hij
      simp [(mul_eq_zero.1 hij).resolve_right hs]
  have hUpQsin : U_perp * U_perpᵀ * D.U * Matrix.diagonal (fun i ↦ Real.sin (t * D.s i)) =
      D.U * Matrix.diagonal (fun i ↦ Real.sin (t * D.s i)) := by
    rw [hcomp.perp_mul_perp_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
      Matrix.mul_assoc U, Matrix.mul_assoc U, hUtQsin, Matrix.mul_zero, sub_zero]
  rw [simpleQuasiGeodesicSVD_def, simpleQuasiGeodesicBlock_def]
  have hWgt : hcatMat U U_perp * g t =
      (U * D.V * Matrix.diagonal (fun i ↦ Real.cos (t * D.s i)) +
        D.U * Matrix.diagonal (fun i ↦ Real.sin (t * D.s i))) * D.Vᵀ := by
    rw [hcatMat_mul_vcatMat, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc U_perp, ← Matrix.mul_assoc (U_perp * U_perpᵀ),
      ← Matrix.mul_assoc (U_perp * U_perpᵀ * D.U), hUpQsin, Matrix.mul_assoc]
  have he₁ : e₁ * NormedSpace.exp (t • A) =
      vcatMat (NormedSpace.exp (t • A)) (0 : Matrix (Fin q) (Fin p) ℝ) := by simp [e₁]
  rw [← hWgt, hgt, ← Matrix.mul_assoc (hcatMat U U_perp),
    Matrix.mul_assoc (hcatMat U U_perp * NormedSpace.exp (t • M)), he₁]

/-- Equivalence of `simpleQuasiGeodesicSVD` and the intrinsic retraction curve. -/
theorem simpleQuasiGeodesicSVD_eq_simpleRetraction {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ)
    (D : Matrix.CompactSVD n p p) (hD : D.IsCompactSVD (U_perp * B)) (t : ℝ) :
    simpleQuasiGeodesicSVD U D.U D.s D.V A t =
      simpleRetraction U (t • (U * A + U_perp * B)) := by
  rw [simpleQuasiGeodesicSVD_eq_block hcomp A B D hD t,
    simpleRetraction_smul_eq_block hcomp A B t]

/-! ### 3. Proposition 1: Geometry of Economy-Size Quasi-Geodesics -/

/-- `simpleQuasiGeodesicPerp` is an orthonormal completion of `simpleQuasiGeodesicBlock`. -/
theorem simpleQuasiGeodesic_isOrthonormalCompletion {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    IsOrthonormalCompletion
      (simpleQuasiGeodesicBlock U U_perp A B t) (simpleQuasiGeodesicPerp U U_perp B t) := by
  let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 0 (-Bᵀ) B 0
  have hM : t • M ∈ skewAdjoint (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) := by
    rw [mem_skewAdjoint_real_iff, Matrix.transpose_smul, ← smul_neg]
    congr 1; ext i j; cases i <;> cases j <;> simp [M]
  have htA : t • A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) := by
    rw [mem_skewAdjoint_real_iff, Matrix.transpose_smul, mem_skewAdjoint_real_iff.1 hA, smul_neg]
  have hE1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 (exp_skewAdjoint_mem_orthogonalGroup hM)
  have hE2 := (Matrix.mem_orthogonalGroup_iff _ ℝ).1 (exp_skewAdjoint_mem_orthogonalGroup hM)
  have hEA1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 (exp_skewAdjoint_mem_orthogonalGroup htA)
  have hEA2 := (Matrix.mem_orthogonalGroup_iff _ ℝ).1 (exp_skewAdjoint_mem_orthogonalGroup htA)
  let D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
    Matrix.fromBlocks (NormedSpace.exp (t • A)) 0 0 1
  have hD1 : Dᵀ * D = 1 := by
    simp [D, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hEA1, Matrix.fromBlocks_one]
  have hD2 : D * Dᵀ = 1 := by
    simp [D, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hEA2, Matrix.fromBlocks_one]
  let Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ := hcatMat U U_perp * NormedSpace.exp (t • M) * D
  have hZeq : hcatMat (simpleQuasiGeodesicBlock U U_perp A B t)
      (simpleQuasiGeodesicPerp U U_perp B t) = Z := by
    rw [simpleQuasiGeodesicBlock_def, simpleQuasiGeodesicPerp_def]
    have hDv : D = hcatMat (vcatMat (NormedSpace.exp (t • A)) (0 : Matrix (Fin q) (Fin p) ℝ))
        (vcatMat (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)) := by
      ext i j; cases i <;> cases j <;> simp [D]
    rw [show Z = hcatMat U U_perp * NormedSpace.exp (t • M) * D from rfl, hDv, mul_hcatMat]
  have hZtZ : Zᵀ * Z = 1 := by
    calc
      Zᵀ * Z = Dᵀ * ((NormedSpace.exp (t • M))ᵀ *
          (((hcatMat U U_perp)ᵀ * hcatMat U U_perp) * NormedSpace.exp (t • M))) * D := by
            simp only [Z, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hcomp.hcatMat_transpose_mul, Matrix.one_mul, hE1, Matrix.mul_one, hD1]
  have hZZt : Z * Zᵀ = 1 := by
    calc
      Z * Zᵀ = hcatMat U U_perp * (NormedSpace.exp (t • M) *
          ((D * Dᵀ) * (NormedSpace.exp (t • M))ᵀ)) * (hcatMat U U_perp)ᵀ := by
            simp only [Z, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hD2, Matrix.one_mul, hE2, Matrix.mul_one, hcomp.hcatMat_mul_transpose]
  rw [← hZeq, transpose_hcatMat, vcatMat_mul_hcatMat, ← Matrix.fromBlocks_one] at hZtZ
  rw [← hZeq, transpose_hcatMat, hcatMat_mul_vcatMat] at hZZt
  exact (isOrthonormalCompletion_def _ _).2
    ⟨by ext i j; simpa using congr_fun (congr_fun hZtZ (Sum.inl i)) (Sum.inl j),
     by ext i j; simpa using congr_fun (congr_fun hZtZ (Sum.inr i)) (Sum.inr j),
     by ext i j; simpa using congr_fun (congr_fun hZtZ (Sum.inl i)) (Sum.inr j), hZZt⟩

theorem simpleQuasiGeodesicBlock_zero {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) :
    simpleQuasiGeodesicBlock U U_perp A B 0 = U := by
  let _ : NormedAlgebra ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  simp [simpleQuasiGeodesicBlock_def]

theorem hasDerivAt_simpleQuasiGeodesicBlock {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    HasDerivAt (simpleQuasiGeodesicBlock U U_perp A B)
      (simpleQuasiGeodesicBlock U U_perp A B t * A +
        simpleQuasiGeodesicPerp U U_perp B t * B * NormedSpace.exp (t • A)) t := by
  let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 0 (-Bᵀ) B 0
  let W : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ := hcatMat U U_perp
  let e₁ : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
    vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ)
  let e₂ : Matrix (Fin p ⊕ Fin q) (Fin q) ℝ :=
    vcatMat (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)
  have hfun : (fun u ↦ (W * NormedSpace.exp (u • M) * e₁) * NormedSpace.exp (u • A)) =
      simpleQuasiGeodesicBlock U U_perp A B := by
    funext u; simp [simpleQuasiGeodesicBlock_def, W, M, e₁, Matrix.mul_assoc]
  have hL : HasDerivAt (fun u ↦ W * NormedSpace.exp (u • M) * e₁)
      (W * (NormedSpace.exp (t • M) * M) * e₁) t := by
    simpa using hasDerivAt_matMul
      (hasDerivAt_matMul (hasDerivAt_const t W) (hasDerivAt_exp_smul_mat M t))
      (hasDerivAt_const t e₁)
  have hprod := hasDerivAt_matMul hL (hasDerivAt_exp_smul_mat A t)
  have hMv : M * e₁ = e₂ * B := by simp [M, e₁, e₂]
  have hval : W * (NormedSpace.exp (t • M) * M) * e₁ * NormedSpace.exp (t • A) +
      W * NormedSpace.exp (t • M) * e₁ * (NormedSpace.exp (t • A) * A) =
      simpleQuasiGeodesicBlock U U_perp A B t * A +
        simpleQuasiGeodesicPerp U U_perp B t * B * NormedSpace.exp (t • A) := by
    rw [add_comm]
    congr 1
    · simp [simpleQuasiGeodesicBlock_def, W, M, e₁, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc W, Matrix.mul_assoc (W * NormedSpace.exp (t • M)), hMv]
      simp [simpleQuasiGeodesicPerp_def, W, M, e₂, Matrix.mul_assoc]
  rwa [hfun, hval] at hprod

theorem deriv_simpleQuasiGeodesicBlock {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    deriv (simpleQuasiGeodesicBlock U U_perp A B) t =
      simpleQuasiGeodesicBlock U U_perp A B t * A +
        simpleQuasiGeodesicPerp U U_perp B t * B * NormedSpace.exp (t • A) :=
  (hasDerivAt_simpleQuasiGeodesicBlock U U_perp A B t).deriv

private lemma exp_smul_comm_self {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) :=
  exp_smul_mul_eq_mul_exp_smul (rfl : A * A = A * A) t

private lemma exp_smul_transpose_mul_self {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ)) (t : ℝ) :
    NormedSpace.exp (t • Aᵀ) * NormedSpace.exp (t • A) = 1 ∧
      NormedSpace.exp (t • A) * NormedSpace.exp (t • Aᵀ) = 1 := by
  have htA : t • A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) := by
    rw [mem_skewAdjoint_real_iff, Matrix.transpose_smul, mem_skewAdjoint_real_iff.1 hA, smul_neg]
  have hEA := exp_skewAdjoint_mem_orthogonalGroup htA
  have htr : (NormedSpace.exp (t • A))ᵀ = NormedSpace.exp (t • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [← htr]
  exact ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).1 hEA, (Matrix.mem_orthogonalGroup_iff _ ℝ).1 hEA⟩

private lemma trace_mul_exp_smul_cancel {q p : ℕ} (X : Matrix (Fin q) (Fin p) ℝ)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ)) (t : ℝ) :
    ((X * NormedSpace.exp (t • A))ᵀ * (X * NormedSpace.exp (t • A))).trace = (Xᵀ * X).trace := by
  have htr : (NormedSpace.exp (t • A))ᵀ = NormedSpace.exp (t • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [Matrix.transpose_mul, htr, Matrix.mul_assoc,
    Matrix.trace_mul_comm (NormedSpace.exp (t • Aᵀ))]
  simp only [Matrix.mul_assoc, (exp_smul_transpose_mul_self hA t).2, Matrix.mul_one]

theorem canonicalNormSq_deriv_simpleQuasiGeodesicBlock {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    canonicalNormSq (simpleQuasiGeodesicBlock U U_perp A B t)
      (deriv (simpleQuasiGeodesicBlock U U_perp A B) t) =
      (1 / 2 : ℝ) * (Aᵀ * A).trace + (Bᵀ * B).trace := by
  have hc := simpleQuasiGeodesic_isOrthonormalCompletion hcomp hA B t
  rw [deriv_simpleQuasiGeodesicBlock, Matrix.mul_assoc (simpleQuasiGeodesicPerp U U_perp B t),
    canonicalNormSq_decomp hc.transpose_mul_self_left hc.transpose_mul_self_right
      hc.transpose_mul_perp A (B * NormedSpace.exp (t • A)),
    trace_mul_exp_smul_cancel B hA t]

theorem hasDerivAt_deriv_simpleQuasiGeodesicBlock {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    HasDerivAt (deriv (simpleQuasiGeodesicBlock U U_perp A B))
      (simpleQuasiGeodesicBlock U U_perp A B t *
          (A ^ 2 - NormedSpace.exp (t • Aᵀ) * Bᵀ * B * NormedSpace.exp (t • A)) +
        (2 : ℝ) • (simpleQuasiGeodesicPerp U U_perp B t * B * A * NormedSpace.exp (t • A))) t := by
  have hfun : deriv (simpleQuasiGeodesicBlock U U_perp A B) =
      fun u ↦ simpleQuasiGeodesicBlock U U_perp A B u * A +
        simpleQuasiGeodesicPerp U U_perp B u * (B * NormedSpace.exp (u • A)) := by
    funext u; rw [deriv_simpleQuasiGeodesicBlock, Matrix.mul_assoc]
  rw [hfun]
  have hterm1 : HasDerivAt (fun u ↦ simpleQuasiGeodesicBlock U U_perp A B u * A)
      ((simpleQuasiGeodesicBlock U U_perp A B t * A +
        simpleQuasiGeodesicPerp U U_perp B t * B * NormedSpace.exp (t • A)) * A) t := by
    simpa using hasDerivAt_matMul (hasDerivAt_simpleQuasiGeodesicBlock U U_perp A B t)
      (hasDerivAt_const t A)
  let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 0 (-Bᵀ) B 0
  let W : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ := hcatMat U U_perp
  let e₁ : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
    vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ)
  let e₂ : Matrix (Fin p ⊕ Fin q) (Fin q) ℝ :=
    vcatMat (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)
  have hperp' : HasDerivAt (simpleQuasiGeodesicPerp U U_perp B)
      (-(simpleQuasiGeodesicBlock U U_perp A B t * NormedSpace.exp (t • Aᵀ) * Bᵀ)) t := by
    have h2 : HasDerivAt (fun u ↦ W * NormedSpace.exp (u • M) * e₂)
        (W * (NormedSpace.exp (t • M) * M) * e₂) t := by
      simpa using hasDerivAt_matMul
        (hasDerivAt_matMul (hasDerivAt_const t W) (hasDerivAt_exp_smul_mat M t))
        (hasDerivAt_const t e₂)
    have hMv : M * e₂ = e₁ * (-Bᵀ) := by ext i j; cases i <;> simp [M, e₁, e₂]
    have hval : W * (NormedSpace.exp (t • M) * M) * e₂ =
        -(simpleQuasiGeodesicBlock U U_perp A B t * NormedSpace.exp (t • Aᵀ) * Bᵀ) := by
      calc
        W * (NormedSpace.exp (t • M) * M) * e₂
            = -(W * NormedSpace.exp (t • M) * e₁ * Bᵀ) := by
              rw [Matrix.mul_assoc W, Matrix.mul_assoc (NormedSpace.exp (t • M)), hMv]
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(W * NormedSpace.exp (t • M) *
              (e₁ * (NormedSpace.exp (t • A) * NormedSpace.exp (t • Aᵀ))) * Bᵀ) := by
              rw [(exp_smul_transpose_mul_self hA t).2, Matrix.mul_one]
        _ = -(simpleQuasiGeodesicBlock U U_perp A B t * NormedSpace.exp (t • Aᵀ) * Bᵀ) := by
              have hv : e₁ * NormedSpace.exp (t • A) =
                  vcatMat (NormedSpace.exp (t • A)) (0 : Matrix (Fin q) (Fin p) ℝ) := by simp [e₁]
              simp only [← Matrix.mul_assoc e₁, hv, simpleQuasiGeodesicBlock_def, W, M,
                Matrix.mul_assoc]
    have hpfun : (fun u ↦ W * NormedSpace.exp (u • M) * e₂) =
        simpleQuasiGeodesicPerp U U_perp B := by funext u; rfl
    rwa [hpfun, hval] at h2
  have hBEA' : HasDerivAt (fun u ↦ B * NormedSpace.exp (u • A))
      (B * (NormedSpace.exp (t • A) * A)) t := by
    simpa using hasDerivAt_matMul (hasDerivAt_const t B) (hasDerivAt_exp_smul_mat A t)
  have hsum := hterm1.add (hasDerivAt_matMul hperp' hBEA')
  have heq :
      (simpleQuasiGeodesicBlock U U_perp A B t * A +
          simpleQuasiGeodesicPerp U U_perp B t * B * NormedSpace.exp (t • A)) * A +
        (-(simpleQuasiGeodesicBlock U U_perp A B t * NormedSpace.exp (t • Aᵀ) * Bᵀ) *
            (B * NormedSpace.exp (t • A)) +
          simpleQuasiGeodesicPerp U U_perp B t * (B * (NormedSpace.exp (t • A) * A))) =
      simpleQuasiGeodesicBlock U U_perp A B t *
          (A ^ 2 - NormedSpace.exp (t • Aᵀ) * Bᵀ * B * NormedSpace.exp (t • A)) +
        (2 : ℝ) • (simpleQuasiGeodesicPerp U U_perp B t * B * A * NormedSpace.exp (t • A)) := by
    rw [Matrix.add_mul, Matrix.mul_sub, sq, Matrix.neg_mul, two_smul]
    simp only [Matrix.mul_assoc, exp_smul_comm_self A t]
    abel
  rwa [heq] at hsum

theorem deriv_deriv_simpleQuasiGeodesicBlock {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    deriv (deriv (simpleQuasiGeodesicBlock U U_perp A B)) t =
      simpleQuasiGeodesicBlock U U_perp A B t *
          (A ^ 2 - NormedSpace.exp (t • Aᵀ) * Bᵀ * B * NormedSpace.exp (t • A)) +
        (2 : ℝ) • (simpleQuasiGeodesicPerp U U_perp B t * B * A * NormedSpace.exp (t • A)) :=
  (hasDerivAt_deriv_simpleQuasiGeodesicBlock hA B t).deriv

theorem covariantAccel_simpleQuasiGeodesicBlock {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    covariantAccel (simpleQuasiGeodesicBlock U U_perp A B) t =
      simpleQuasiGeodesicPerp U U_perp B t * B * A * NormedSpace.exp (t • A) := by
  set γt := simpleQuasiGeodesicBlock U U_perp A B t
  set γpt := simpleQuasiGeodesicPerp U U_perp B t
  set EA := NormedSpace.exp (t • A)
  set C := B * EA
  have hc : IsOrthonormalCompletion γt γpt :=
    simpleQuasiGeodesic_isOrthonormalCompletion hcomp hA B t
  have hAt : Aᵀ = -A := mem_skewAdjoint_real_iff.1 hA
  have hEAt : EAᵀ = NormedSpace.exp (t • Aᵀ) := by
    simp only [EA, ← Matrix.exp_transpose, Matrix.transpose_smul]
  have hγ' : deriv (simpleQuasiGeodesicBlock U U_perp A B) t = γt * A + γpt * C := by
    rw [deriv_simpleQuasiGeodesicBlock, Matrix.mul_assoc]
  have hγ'' : deriv (deriv (simpleQuasiGeodesicBlock U U_perp A B)) t =
      γt * (A ^ 2 - EAᵀ * Bᵀ * B * EA) + (2 : ℝ) • (γpt * B * A * EA) := by
    rw [deriv_deriv_simpleQuasiGeodesicBlock hA B t, hEAt]
  have ht1 : (γt * A + γpt * C)ᵀ * γt = -A := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_assoc,
      hc.transpose_mul_self_left, hc.perp_transpose_mul, Matrix.mul_one, Matrix.mul_zero,
      add_zero, hAt]
  have ht2 : γtᵀ * (γt * A + γpt * C) = A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hc.transpose_mul_self_left, Matrix.one_mul,
      ← Matrix.mul_assoc, hc.transpose_mul_perp, Matrix.zero_mul, add_zero]
  have ht3 : (γt * A + γpt * C)ᵀ * (γt * A + γpt * C) = -(A ^ 2) + Cᵀ * C := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h1 : Aᵀ * γtᵀ * (γt * A) = -(A ^ 2) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc γtᵀ, hc.transpose_mul_self_left, Matrix.one_mul,
        hAt, Matrix.neg_mul, sq]
    have h2 : Aᵀ * γtᵀ * (γpt * C) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc γtᵀ, hc.transpose_mul_perp, Matrix.zero_mul,
        Matrix.mul_zero]
    have h3 : Cᵀ * γptᵀ * (γt * A) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc γptᵀ, hc.perp_transpose_mul, Matrix.zero_mul,
        Matrix.mul_zero]
    have h4 : Cᵀ * γptᵀ * (γpt * C) = Cᵀ * C := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc γptᵀ, hc.transpose_mul_self_right, Matrix.one_mul]
    rw [h1, h2, h3, h4, add_zero, zero_add]
  rw [covariantAccel_def, hγ'', hγ', Matrix.mul_assoc (γt * A + γpt * C), ht1, ht2, ht3]
  have hCtC : Cᵀ * C = EAᵀ * Bᵀ * B * EA := by simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hCtC, add_neg_cancel_left, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_sub, two_smul]
  have hcomm : EA * A = A * EA := exp_smul_comm_self A t
  simp only [C, Matrix.mul_assoc, hcomm, sq]
  abel

theorem canonicalNormSq_covariantAccel_simpleQuasiGeodesicBlock {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    canonicalNormSq (simpleQuasiGeodesicBlock U U_perp A B t)
      (covariantAccel (simpleQuasiGeodesicBlock U U_perp A B) t) =
      frobeniusNormSq (B * A) := by
  have hc := simpleQuasiGeodesic_isOrthonormalCompletion hcomp hA B t
  rw [covariantAccel_simpleQuasiGeodesicBlock hcomp hA B t,
    show simpleQuasiGeodesicPerp U U_perp B t * B * A * NormedSpace.exp (t • A) =
      simpleQuasiGeodesicPerp U U_perp B t * ((B * A) * NormedSpace.exp (t • A)) by
        simp only [Matrix.mul_assoc],
    canonicalNormSq_horiz hc.transpose_mul_self_left hc.transpose_mul_self_right
      hc.transpose_mul_perp, frobeniusNormSq_def, frobeniusNormSq_def,
    trace_mul_exp_smul_cancel (B * A) hA t]

private lemma contDiff_simpleQuasiGeodesicBlock {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (simpleQuasiGeodesicBlock U U_perp A B) := by
  let L₁ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun E ↦ hcatMat U U_perp * E *
          vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ)
        map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun t ↦ L₁ (NormedSpace.exp (t • Matrix.fromBlocks 0 (-Bᵀ) B 0))) :=
    L₁.contDiff.comp (contDiff_exp_smul (Matrix.fromBlocks 0 (-Bᵀ) B 0))
  have hprod := contDiff_matMul h1 (contDiff_exp_smul A)
  have heq : (fun t ↦ L₁ (NormedSpace.exp (t • Matrix.fromBlocks 0 (-Bᵀ) B 0)) *
      NormedSpace.exp (t • A)) = simpleQuasiGeodesicBlock U U_perp A B := by
    funext t; simp [simpleQuasiGeodesicBlock_def, L₁, Matrix.mul_assoc]
  rwa [heq] at hprod

theorem simpleQuasiGeodesicBlock_isQuasiGeodesic {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ) :
    IsQuasiGeodesic (simpleQuasiGeodesicBlock U U_perp A B) :=
  (isQuasiGeodesic_def _).2
    ⟨fun t ↦ (simpleQuasiGeodesic_isOrthonormalCompletion hcomp hA B t).mem_stiefel,
     (contDiff_simpleQuasiGeodesicBlock U U_perp A B).of_le (by simp),
     ⟨_, fun t ↦ canonicalNormSq_deriv_simpleQuasiGeodesicBlock hcomp hA B t⟩,
     ⟨_, fun t ↦ canonicalNormSq_covariantAccel_simpleQuasiGeodesicBlock hcomp hA B t⟩⟩

theorem simpleQuasiGeodesicBlock_isGeodesic_iff {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ) :
    IsGeodesic (simpleQuasiGeodesicBlock U U_perp A B) ↔ B * A = 0 := by
  constructor
  · intro hgeo
    have h0 := ((isGeodesic_def _).1 hgeo).2.2 0
    rw [covariantAccel_simpleQuasiGeodesicBlock hcomp hA B 0] at h0
    let _ : NormedAlgebra ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
      Matrix.l2OpNormedAlgebraReal
    let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
    have hperp0 : simpleQuasiGeodesicPerp U U_perp B 0 = U_perp := by
      simp [simpleQuasiGeodesicPerp_def]
    rw [hperp0, zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at h0
    rw [← Matrix.one_mul (B * A), ← hcomp.transpose_mul_self_right, Matrix.mul_assoc,
      ← Matrix.mul_assoc U_perp, h0, Matrix.mul_zero]
  · intro hBA
    refine (isGeodesic_def _).2
      ⟨fun t ↦ (simpleQuasiGeodesic_isOrthonormalCompletion hcomp hA B t).mem_stiefel,
       (contDiff_simpleQuasiGeodesicBlock U U_perp A B).of_le (by simp), fun t ↦ ?_⟩
    rw [covariantAccel_simpleQuasiGeodesicBlock hcomp hA B t, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, Matrix.zero_mul, Matrix.mul_zero]

/-- **Proposition 1** (`prop:simple_retraction`): For $U \in \mathrm{St}(n, p)$, an orthonormal
completion $U_\perp$, $A \in \mathfrak{so}(p)$, $B \in \mathbb{R}^{q \times p}$, and a compact
SVD $U_\perp B = Q \Sigma V^T$, the curve $\gamma(t) = (U V \cos(t\Sigma) + Q \sin(t\Sigma)) V^T
\exp_m(t A)$ equals $R_U^{\mathrm{s}}(t\Delta)$, admits the orthonormal completion
$\gamma_\perp(t)$, satisfies properties (1)–(6), is a quasi-geodesic, and is a geodesic iff
$B A = 0$. -/
theorem proposition_1 {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (B : Matrix (Fin q) (Fin p) ℝ)
    (D : Matrix.CompactSVD n p p) (hD : D.IsCompactSVD (U_perp * B)) :
    let γ := simpleQuasiGeodesicSVD U D.U D.s D.V A
    let γ_perp := simpleQuasiGeodesicPerp U U_perp B
    IsStiefelRetraction (simpleRetraction (n := n) (p := p)) ∧
    (∀ t, γ t = simpleRetraction U (t • (U * A + U_perp * B))) ∧
    (∀ t, IsOrthonormalCompletion (γ t) (γ_perp t)) ∧
    γ 0 = U ∧
    (∀ t, deriv γ t = γ t * A + γ_perp t * B * NormedSpace.exp (t • A)) ∧
    (∀ t, canonicalNormSq (γ t) (deriv γ t) = (1 / 2 : ℝ) * (Aᵀ * A).trace + (Bᵀ * B).trace) ∧
    (∀ t, deriv (deriv γ) t =
      γ t * (A ^ 2 - NormedSpace.exp (t • Aᵀ) * Bᵀ * B * NormedSpace.exp (t • A)) +
        (2 : ℝ) • (γ_perp t * B * A * NormedSpace.exp (t • A))) ∧
    (∀ t, covariantAccel γ t = γ_perp t * B * A * NormedSpace.exp (t • A)) ∧
    (∀ t, canonicalNormSq (γ t) (covariantAccel γ t) = frobeniusNormSq (B * A)) ∧
    IsQuasiGeodesic γ ∧
    (IsGeodesic γ ↔ B * A = 0) := by
  have heq : simpleQuasiGeodesicSVD U D.U D.s D.V A =
      simpleQuasiGeodesicBlock U U_perp A B :=
    funext fun t ↦ simpleQuasiGeodesicSVD_eq_block hcomp A B D hD t
  refine ⟨isStiefelRetraction_simpleRetraction,
    fun t ↦ simpleQuasiGeodesicSVD_eq_simpleRetraction hcomp A B D hD t,
    fun t ↦ by rw [heq]; exact simpleQuasiGeodesic_isOrthonormalCompletion hcomp hA B t,
    by rw [heq]; exact simpleQuasiGeodesicBlock_zero U U_perp A B,
    fun t ↦ by rw [heq]; exact deriv_simpleQuasiGeodesicBlock U U_perp A B t,
    fun t ↦ by rw [heq]; exact canonicalNormSq_deriv_simpleQuasiGeodesicBlock hcomp hA B t,
    fun t ↦ by rw [heq]; exact deriv_deriv_simpleQuasiGeodesicBlock hA B t,
    fun t ↦ by rw [heq]; exact covariantAccel_simpleQuasiGeodesicBlock hcomp hA B t,
    fun t ↦ by rw [heq]; exact canonicalNormSq_covariantAccel_simpleQuasiGeodesicBlock hcomp hA B t,
    by rw [heq]; exact simpleQuasiGeodesicBlock_isQuasiGeodesic hcomp hA B,
    by rw [heq]; exact simpleQuasiGeodesicBlock_isGeodesic_iff hcomp hA B⟩

/-! ### 4. Matrix Analysis Lemmas for Algorithm 1 and Proposition 2 -/

/-- Uniqueness of the positive semidefinite square root of a real symmetric PSD matrix: if
$X, Y \succeq 0$ satisfy $X^2 = Y^2$, then $X = Y$. -/
theorem posSemidef_eq_of_mul_self_eq {p : ℕ} {X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hsq : X * X = Y * Y) : X = Y := by
  have hYsymm : Yᵀ = Y := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hY.1
  have hdot0 : ∀ u : Fin p → ℝ, dotProduct u u = 0 → u = 0 := fun u hu ↦ by
    ext j
    have hsum : ∑ k : Fin p, u k ^ 2 = 0 := by simpa [dotProduct, sq] using hu
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).1 hsum j
      (Finset.mem_univ j))
  have hvec : ∀ i : Fin p, X *ᵥ (hX.1.eigenvectorBasis i).ofLp =
      Y *ᵥ (hX.1.eigenvectorBasis i).ofLp := fun i ↦ by
    set v : Fin p → ℝ := (hX.1.eigenvectorBasis i).ofLp
    set μ : ℝ := hX.1.eigenvalues i
    have hXv : X *ᵥ v = μ • v := hX.1.mulVec_eigenvectorBasis i
    have hμ : 0 ≤ μ := hX.eigenvalues_nonneg i
    have hYYv : Y *ᵥ (Y *ᵥ v) = μ • (μ • v) := by
      rw [Matrix.mulVec_mulVec, ← hsq, ← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_smul, hXv]
    rcases eq_or_lt_of_le hμ with hμ0 | hμpos
    · have h0 : Y *ᵥ (Y *ᵥ v) = 0 := by rw [hYYv, ← hμ0, zero_smul]
      have hYv0 : Y *ᵥ v = 0 := hdot0 _ <| by
        calc
          dotProduct (Y *ᵥ v) (Y *ᵥ v) = dotProduct (v ᵥ* Yᵀ) (Y *ᵥ v) := by
            rw [Matrix.vecMul_transpose]
          _ = dotProduct v (Yᵀ *ᵥ (Y *ᵥ v)) := (Matrix.dotProduct_mulVec v Yᵀ (Y *ᵥ v)).symm
          _ = 0 := by rw [hYsymm, h0, dotProduct_zero]
      rw [hXv, ← hμ0, zero_smul, hYv0]
    · set w : Fin p → ℝ := Y *ᵥ v - μ • v
      have hYw : Y *ᵥ w = -(μ • w) := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hYYv, smul_sub]; abel
      have hnn : 0 ≤ dotProduct w (Y *ᵥ w) := by simpa using hY.dotProduct_mulVec_nonneg w
      have hneg : dotProduct w (Y *ᵥ w) = -μ * dotProduct w w := by
        rw [hYw, dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_mul]
      have hww_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (w k)
      rw [hXv]; exact (sub_eq_zero.1 (hdot0 _ (by nlinarith))).symm
  exact Matrix.toEuclideanLin.injective <|
    hX.1.eigenvectorBasis.toBasis.ext fun i ↦ by ext j; exact congr_fun (hvec i) j

private lemma exp_map_ofReal {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin p) (Fin p) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin p) (Fin p) ℝ)
  let _ : NormedAlgebra ℚ (Matrix (Fin p) (Fin p) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin p) (Fin p) ℂ)
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp }
  exact NormedSpace.map_exp Complex.ofRealHom.mapMatrix L.continuous_of_finiteDimensional A

private lemma exp_map_conj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    (NormedSpace.exp A).map (starRingEnd ℂ) = NormedSpace.exp (A.map (starRingEnd ℂ)) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin p) (Fin p) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin p) (Fin p) ℂ)
  let L : Matrix (Fin p) (Fin p) ℂ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℂ :=
    { toFun := fun M ↦ M.map (starRingEnd ℂ)
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp [Complex.real_smul] }
  exact NormedSpace.map_exp (starRingEnd ℂ).mapMatrix L.continuous_of_finiteDimensional A

/-- If $R \in O(p)$ has no eigenvalue $-1$ (i.e., $R + I_p$ is invertible), then
`LieAlgebra.principalRealMatrixLog R` is skew-symmetric and exponentiates to $R$. -/
theorem principalRealMatrixLog_mem_skewAdjoint_and_exp_eq {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hunit : IsUnit (R + 1)) :
    LieAlgebra.principalRealMatrixLog R ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) ∧
      NormedSpace.exp (LieAlgebra.principalRealMatrixLog R) = R := by
  let φR := Complex.ofRealHom.mapMatrix (m := Fin p)
  let φC := (starRingEnd ℂ).mapMatrix (m := Fin p)
  let Rc : Matrix (Fin p) (Fin p) ℂ := φR R
  have hRc_eq_map : Rc = R.map Complex.ofReal := rfl
  have hRc_unitary : Rc ∈ Matrix.unitaryGroup (Fin p) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hct : star Rc = φR Rᵀ := by ext i j; simp [Rc, φR]
    rw [hct, ← φR.map_mul, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 hR, φR.map_one]
  have _ : IsStarNormal Rc := isStarNormal_of_mem_unitary hRc_unitary
  obtain ⟨W, hW, d, hWdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal Rc
  have hW1 : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').1 hW
  have hW2 : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).1 hW
  have hRc_eq : Rc = W * Matrix.diagonal d * Wᴴ := by
    calc
      Rc = (W * Wᴴ) * Rc * (W * Wᴴ) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᴴ * Rc * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal d * Wᴴ := by rw [← Matrix.star_eq_conjTranspose, hWdiag]
  have hd_norm : ∀ i : Fin p, ‖d i‖ = 1 := by
    have hdu : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
      have hRc1 : Rcᴴ * Rc = 1 := (Matrix.mem_unitaryGroup_iff').1 hRc_unitary
      rw [← hWdiag, Matrix.star_eq_conjTranspose]
      calc
        (Wᴴ * Rc * W)ᴴ * (Wᴴ * Rc * W) = Wᴴ * (Rcᴴ * ((W * Wᴴ) * Rc)) * W := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hW2, Matrix.one_mul, hRc1, Matrix.mul_one, hW1]
    intro i
    have hi := congr_arg Complex.re (congr_fun (congr_fun hdu i) i)
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.one_re] at hi
    have hsq : ‖d i‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im] using hi
    nlinarith [norm_nonneg (d i)]
  have hd_arg : ∀ i : Fin p, -Real.pi < (d i).arg ∧ (d i).arg < Real.pi := by
    have hRc1_unit : IsUnit (Rc + 1) := by
      have hu := hunit.map φR
      rwa [φR.map_add, φR.map_one] at hu
    have hdet_ne : (Rc + 1).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hRc1_unit).ne_zero
    have hconj : Wᴴ * (Rc + 1) * W = Matrix.diagonal (fun j ↦ d j + 1) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hW1, ← Matrix.star_eq_conjTranspose,
        hWdiag]
      ext a b; by_cases hab : a = b <;> simp [hab]
    have hne : ∀ i : Fin p, d i ≠ -1 := fun i hdi ↦ by
      have hdet0 : (Wᴴ * (Rc + 1) * W).det = 0 := by
        rw [hconj, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hdi])
      have hdet_eq : (Wᴴ * (Rc + 1) * W).det = (Rc + 1).det := by
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hW1,
          Matrix.det_one, one_mul]
      exact hdet_ne (hdet_eq.symm.trans hdet0)
    intro i
    refine ⟨Complex.neg_pi_lt_arg (d i), lt_of_le_of_ne (Complex.arg_le_pi (d i)) fun hpi ↦ ?_⟩
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.1 hpi
    have hsq : ‖d i‖ ^ 2 = (d i).re ^ 2 + (d i).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hd_norm i, him] at hsq
    exact hne i (Complex.ext (by simp; nlinarith) (by simp [him]))
  let Wunit : (Matrix (Fin p) (Fin p) ℂ)ˣ := ⟨W, Wᴴ, hW2, hW1⟩
  let X : Matrix (Fin p) (Fin p) ℂ := W * Matrix.diagonal (fun i ↦ Complex.log (d i)) * Wᴴ
  have hexpX : NormedSpace.exp X = Rc := by
    let _ : NormedAlgebra ℚ (Matrix (Fin p) (Fin p) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin p) (Fin p) ℂ)
    have hXunit : X = (Wunit : Matrix (Fin p) (Fin p) ℂ) *
        Matrix.diagonal (fun i ↦ Complex.log (d i)) *
        ((Wunit⁻¹ : (Matrix (Fin p) (Fin p) ℂ)ˣ) : Matrix (Fin p) (Fin p) ℂ) := rfl
    rw [hXunit, NormedSpace.exp_units_conj, Matrix.exp_diagonal]
    have hexp_diag : NormedSpace.exp (fun i ↦ Complex.log (d i)) = d := funext fun i ↦ by
      rw [Pi.exp_def]; dsimp only
      rw [← Complex.exp_eq_exp_ℂ,
        Complex.exp_log (fun h0 ↦ by have := hd_norm i; simp [h0] at this)]
    rw [hexp_diag]
    exact hRc_eq.symm
  have heig_conj : ∀ (U : Matrix (Fin p) (Fin p) ℂ) (f : Fin p → ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLinAlgEquiv' (U * Matrix.diagonal f * Uᴴ) : Module.End ℂ (Fin p → ℂ)) μ →
        ∃ i : Fin p, μ = f i := fun U f hU1 hU2 μ hμ ↦ by
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv : (U * Matrix.diagonal f * Uᴴ) *ᵥ v = μ • v :=
      Module.End.mem_eigenspace_iff.1 hv_mem
    have hw_ne : Uᴴ *ᵥ v ≠ 0 := fun hw0 ↦ hv_ne <| by
      rw [← Matrix.one_mulVec v, ← hU2, ← Matrix.mulVec_mulVec, hw0, Matrix.mulVec_zero]
    have hdiagw : Matrix.diagonal f *ᵥ (Uᴴ *ᵥ v) = μ • (Uᴴ *ᵥ v) := by
      calc
        Matrix.diagonal f *ᵥ (Uᴴ *ᵥ v) = (Uᴴ * (U * Matrix.diagonal f * Uᴴ)) *ᵥ v := by
          simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Uᴴ, hU1, Matrix.one_mul]
        _ = μ • (Uᴴ *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw_ne
    have hwi := congr_fun hdiagw i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hwi
    exact ⟨i, (mul_right_cancel₀ hi hwi).symm⟩
  have hlog_eq_X : LieAlgebra.principalMatrixLog Rc = X := by
    rw [← hexpX]
    refine LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im fun μ hμ ↦ ?_
    obtain ⟨i, rfl⟩ := heig_conj W _ hW1 hW2 μ hμ
    rw [Complex.log_im]; exact ⟨(hd_arg i).1, le_of_lt (hd_arg i).2⟩
  let X' : Matrix (Fin p) (Fin p) ℂ := φC X
  have hWct : (φC W)ᴴ = φC Wᴴ := by ext i j; simp [φC, Matrix.conjTranspose_apply]
  have hWconj1 : (φC W)ᴴ * φC W = 1 := by rw [hWct, ← φC.map_mul, hW1, φC.map_one]
  have hWconj2 : φC W * (φC W)ᴴ = 1 := by rw [hWct, ← φC.map_mul, hW2, φC.map_one]
  have hX'_eq : X' = φC W * Matrix.diagonal (fun i ↦ star (Complex.log (d i))) * (φC W)ᴴ := by
    have hdiag : φC (Matrix.diagonal (fun i ↦ Complex.log (d i))) =
        Matrix.diagonal (fun i ↦ star (Complex.log (d i))) := by
      ext i j; by_cases hij : i = j <;> simp [φC, hij]
    simp only [X', X, φC.map_mul, hWct, hdiag]
  have hexpX' : NormedSpace.exp X' = Rc := by
    change NormedSpace.exp (X.map (starRingEnd ℂ)) = Rc
    rw [← exp_map_conj, hexpX]; ext i j; simp [Rc, φR]
  have hlog_eq_X' : LieAlgebra.principalMatrixLog Rc = X' := by
    rw [← hexpX']
    refine LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im fun μ hμ ↦ ?_
    rw [hX'_eq] at hμ
    obtain ⟨i, rfl⟩ := heig_conj (φC W) _ hWconj1 hWconj2 μ hμ
    simp only [Complex.star_def, Complex.conj_im, Complex.log_im]
    exact ⟨by linarith [(hd_arg i).2], by linarith [(hd_arg i).1]⟩
  have hX_real : ∀ i j : Fin p, (X i j).im = 0 := fun i j ↦ by
    have him := congr_arg Complex.im (congr_fun (congr_fun (hlog_eq_X.symm.trans hlog_eq_X') i) j)
    simp only [X', φC, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.conj_im] at him
    linarith
  have hX_ct : Xᴴ = -X := by
    have hds : Matrix.diagonal (star fun i ↦ Complex.log (d i)) =
        -Matrix.diagonal (fun i ↦ Complex.log (d i)) := by
      ext i j; by_cases hij : i = j
      · subst hij; exact Complex.ext (by simp [Complex.log_re, hd_norm i]) (by simp)
      · simp [hij]
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc, hds, Matrix.neg_mul, Matrix.mul_neg]
  have hA_map : (LieAlgebra.principalRealMatrixLog R).map Complex.ofReal = X := by
    rw [LieAlgebra.principalRealMatrixLog_def, ← hRc_eq_map, hlog_eq_X]
    ext i j; exact Complex.ext (by simp) (by simp [hX_real i j])
  refine ⟨?_, ?_⟩
  · rw [mem_skewAdjoint_real_iff]; ext i j
    have hre := congr_arg Complex.re (congr_fun (congr_fun hX_ct i) j)
    rw [LieAlgebra.principalRealMatrixLog_def, ← hRc_eq_map, hlog_eq_X]
    simpa [Matrix.conjTranspose_apply] using hre
  · have hexp_map : (NormedSpace.exp (LieAlgebra.principalRealMatrixLog R)).map Complex.ofReal =
        R.map Complex.ofReal := by rw [exp_map_ofReal, hA_map, hexpX, hRc_eq_map]
    ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun hexp_map i) j)

/-! ### 5. Algorithm 1 and Proposition 2 -/

/-- Curve returned by **Algorithm 1** (`alg:simple_quasigeodesic`): sets
$\sigma_i = \arcsin((D_2)_i)$ and returns
$\gamma(t) = (U V \cos(t \Sigma) + Q \sin(t \Sigma)) V^T \exp_m(t A)$. -/
noncomputable def algSimpleQuasiGeodesic {n p : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (D₂ : Matrix.CompactSVD n p p) (t : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  simpleQuasiGeodesicSVD U D₂.U (fun i ↦ Real.arcsin (D₂.s i)) D₂.V A t

/-- Definitional expansion of `algSimpleQuasiGeodesic`. -/
theorem algSimpleQuasiGeodesic_def {n p : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (D₂ : Matrix.CompactSVD n p p) (t : ℝ) :
    algSimpleQuasiGeodesic U A D₂ t =
      simpleQuasiGeodesicSVD U D₂.U (fun i ↦ Real.arcsin (D₂.s i)) D₂.V A t := by rfl

private lemma fullSVD_square_sigmaMatrix_eq_diagonal {p : ℕ} (D : Matrix.FullSVD p p) :
    D.sigmaMatrix = Matrix.diagonal (fun i : Fin p ↦ D.s (Fin.cast (min_self p).symm i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.FullSVD.sigmaMatrix_apply]; rfl
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [Matrix.FullSVD.sigmaMatrix_apply, hij, hne]

private lemma posSemidef_orth_mul_diagonal_mul_transpose {p : ℕ}
    (V : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (V * Matrix.diagonal d * Vᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_diagonal_iff.2 hd).mul_mul_conjTranspose_same V

/-- **Repaired Proposition 2** (`prop:QG`): Given $U, \tilde{U} \in \mathrm{St}(n, p)$, an SVD
$D_1$ of $\tilde{U}^T U$ with $R = \tilde{Q}\tilde{R}^T$, $A \in \mathfrak{so}(p)$ with
$\exp_m(A) = R^T$, and a compact SVD $D_2$ of $(I_n - U U^T)\tilde{U} R$, Algorithm 1 yields a
quasi-geodesic connecting $U$ and $\tilde{U}$ with initial velocity
$U A + Q \Sigma V^T \in T_U \mathrm{St}(n, p)$ and length
$\bigl(\tfrac{1}{2}\mathrm{tr}(A^T A) + \mathrm{tr}(\Sigma^2)\bigr)^{1/2}$. -/
theorem proposition_2 {n p : ℕ}
    {U U_tilde : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) (hU_tilde : U_tilde ∈ Stiefel n p)
    (D₁ : Matrix.FullSVD p p) (hD₁ : D₁.IsFullSVD (U_tildeᵀ * U))
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (hexpA : NormedSpace.exp A = (D₁.U * D₁.Vᵀ)ᵀ)
    (D₂ : Matrix.CompactSVD n p p)
    (hD₂ : D₂.IsCompactSVD ((1 - U * Uᵀ) * (U_tilde * (D₁.U * D₁.Vᵀ)))) :
    let σ : Fin p → ℝ := fun i ↦ Real.arcsin (D₂.s i)
    let γ := algSimpleQuasiGeodesic U A D₂
    IsQuasiGeodesic γ ∧ γ 0 = U ∧ γ 1 = U_tilde ∧
    deriv γ 0 = U * A + D₂.U * Matrix.diagonal σ * D₂.Vᵀ ∧
    deriv γ 0 ∈ StiefelTangent U ∧
    curveLength γ =
      Real.sqrt ((1 / 2 : ℝ) * (Aᵀ * A).trace + (Matrix.diagonal σ ^ 2).trace) := by
  let R : Matrix (Fin p) (Fin p) ℝ := D₁.U * D₁.Vᵀ
  let U_star : Matrix (Fin n) (Fin p) ℝ := U_tilde * R
  let σ : Fin p → ℝ := fun i ↦ Real.arcsin (D₂.s i)
  have hUtU : Uᵀ * U = 1 := mem_stiefel_iff.1 hU
  have hUttUt : U_tildeᵀ * U_tilde = 1 := mem_stiefel_iff.1 hU_tilde
  rcases (Matrix.FullSVD.isFullSVD_iff D₁ (U_tildeᵀ * U)).1 hD₁ with
    ⟨hD₁U, hD₁V, hs₁_nn, _, heval₁⟩
  rw [Matrix.FullSVD.eval_def, fullSVD_square_sigmaMatrix_eq_diagonal] at heval₁
  have hD₁U1 : D₁.Uᵀ * D₁.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 hD₁U
  have hD₁V2 : D₁.V * D₁.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ ℝ).1 hD₁V
  have hRtR : Rᵀ * R = 1 := by
    simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc D₁.Uᵀ, hD₁U1, Matrix.one_mul, hD₁V2]
  have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.1 hRtR
  have hUs_stiefel : U_starᵀ * U_star = 1 := by
    simp only [U_star, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_tildeᵀ,
      hUttUt, Matrix.one_mul, hRtR]
  have hUs_t_U : U_starᵀ * U =
      D₁.V * Matrix.diagonal (fun i : Fin p ↦ D₁.s (Fin.cast (min_self p).symm i)) * D₁.Vᵀ := by
    simp only [U_star, Matrix.transpose_mul, Matrix.mul_assoc, heval₁, R,
      Matrix.transpose_transpose, ← Matrix.mul_assoc D₁.Uᵀ, hD₁U1, Matrix.one_mul]
  have hUtUs_psd : (Uᵀ * U_star).PosSemidef := by
    have hsym : Uᵀ * U_star = U_starᵀ * U := by
      have h1 := congr_arg Matrix.transpose hUs_t_U
      have h2 : (D₁.V * Matrix.diagonal (fun i : Fin p ↦ D₁.s (Fin.cast (min_self p).symm i)) *
          D₁.Vᵀ)ᵀ =
          D₁.V * Matrix.diagonal (fun i : Fin p ↦ D₁.s (Fin.cast (min_self p).symm i)) * D₁.Vᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, h2] at h1
      exact h1.trans hUs_t_U.symm
    rw [hsym, hUs_t_U]
    exact posSemidef_orth_mul_diagonal_mul_transpose D₁.V _ fun i ↦ hs₁_nn _
  rcases (Matrix.CompactSVD.isCompactSVD_iff D₂ ((1 - U * Uᵀ) * U_star)).1 hD₂ with
    ⟨hQtQ, hVtV, hs₂_nn, heval₂⟩
  rw [Matrix.CompactSVD.eval_def] at heval₂
  have hVVt : D₂.V * D₂.Vᵀ = 1 := mul_eq_one_comm.1 hVtV
  have hUtUs_sym : (Uᵀ * U_star)ᵀ = Uᵀ * U_star := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hUtUs_psd.1
  have hproj_sq : ((1 - U * Uᵀ) * U_star)ᵀ * ((1 - U * Uᵀ) * U_star) =
      1 - (Uᵀ * U_star) * (Uᵀ * U_star) := by
    have hP2 : (1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU, sub_self, sub_zero]
    have hst : U_starᵀ * U = Uᵀ * U_star := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hUtUs_sym
    calc
      ((1 - U * Uᵀ) * U_star)ᵀ * ((1 - U * Uᵀ) * U_star)
          = U_starᵀ * ((1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)) * U_star := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 - (Uᵀ * U_star) * (Uᵀ * U_star) := by
            rw [hP2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUs_stiefel]
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_starᵀ, hst]
  have hsvd_sq : ((1 - U * Uᵀ) * U_star)ᵀ * ((1 - U * Uᵀ) * U_star) =
      D₂.V * Matrix.diagonal (fun i ↦ D₂.s i ^ 2) * D₂.Vᵀ := by
    rw [heval₂]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc D₂.Uᵀ, hQtQ, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.diagonal D₂.s), Matrix.diagonal_mul_diagonal]
    simp only [sq]
  have hs₂_le_one : ∀ i : Fin p, D₂.s i ≤ 1 := fun i ↦ by
    have hrel : D₂.V * Matrix.diagonal (fun j ↦ D₂.s j ^ 2) * D₂.Vᵀ +
        (Uᵀ * U_star) * (Uᵀ * U_star) = 1 := by rw [← hsvd_sq, hproj_sq, sub_add_cancel]
    let vi : Fin p → ℝ := fun j ↦ D₂.V j i
    have hvi_norm : dotProduct vi vi = 1 := by
      rw [dotProduct]; simpa [vi, Matrix.mul_apply] using congr_fun (congr_fun hVtV i) i
    have hvi_V : D₂.Vᵀ *ᵥ vi = Pi.single i (1 : ℝ) := by
      ext k; have hk := congr_fun (congr_fun hVtV k) i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vi, Matrix.mul_apply,
        Matrix.one_apply, Pi.single_apply] at hk ⊢
      simpa [eq_comm] using hk
    have hquad1 : dotProduct vi ((D₂.V * Matrix.diagonal (fun j ↦ D₂.s j ^ 2) * D₂.Vᵀ) *ᵥ vi) =
        D₂.s i ^ 2 := by
      rw [Matrix.mul_assoc D₂.V, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hvi_V, ← Matrix.mulVec_mulVec, hvi_V]
      simp [dotProduct, Pi.single_apply]
    have hquad2 : 0 ≤ dotProduct vi (((Uᵀ * U_star) * (Uᵀ * U_star)) *ᵥ vi) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUtUs_sym]
      exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have hquad_sum : D₂.s i ^ 2 + dotProduct vi (((Uᵀ * U_star) * (Uᵀ * U_star)) *ᵥ vi) = 1 := by
      rw [← hquad1, ← dotProduct_add, ← Matrix.add_mulVec, hrel, Matrix.one_mulVec, hvi_norm]
    nlinarith [hs₂_nn i]
  have hsin_σ : ∀ i : Fin p, Real.sin (σ i) = D₂.s i := fun i ↦
    Real.sin_arcsin (by linarith [hs₂_nn i]) (hs₂_le_one i)
  have hcos_σ_nn : ∀ i : Fin p, 0 ≤ Real.cos (σ i) := fun i ↦ by
    rw [Real.cos_arcsin]; exact Real.sqrt_nonneg _
  have hcos_σ_sq : ∀ i : Fin p, Real.cos (σ i) ^ 2 = 1 - D₂.s i ^ 2 := fun i ↦ by
    rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith [hs₂_nn i, hs₂_le_one i])]
  have hUtUs_eq : Uᵀ * U_star = D₂.V * Matrix.diagonal (fun i ↦ Real.cos (σ i)) * D₂.Vᵀ := by
    refine posSemidef_eq_of_mul_self_eq hUtUs_psd
      (posSemidef_orth_mul_diagonal_mul_transpose D₂.V _ hcos_σ_nn) ?_
    have h1 : (Uᵀ * U_star) * (Uᵀ * U_star) =
        1 - D₂.V * Matrix.diagonal (fun i ↦ D₂.s i ^ 2) * D₂.Vᵀ := by
      rw [← hsvd_sq, hproj_sq, sub_sub_cancel]
    have h2 : (D₂.V * Matrix.diagonal (fun i ↦ Real.cos (σ i)) * D₂.Vᵀ) *
        (D₂.V * Matrix.diagonal (fun i ↦ Real.cos (σ i)) * D₂.Vᵀ) =
        D₂.V * Matrix.diagonal (fun i ↦ 1 - D₂.s i ^ 2) * D₂.Vᵀ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D₂.Vᵀ, hVtV, Matrix.one_mul]
      rw [← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.cos (σ i))),
        Matrix.diagonal_mul_diagonal]
      simp only [← sq, hcos_σ_sq]
    have hdiag_sub : Matrix.diagonal (fun i ↦ 1 - D₂.s i ^ 2) =
        (1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.diagonal (fun i ↦ D₂.s i ^ 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1, h2, hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVVt]
  obtain ⟨U_perp, hcomp⟩ := exists_orthonormalCompletion hU
  let B : Matrix (Fin (n - p)) (Fin p) ℝ := U_perpᵀ * (D₂.U * Matrix.diagonal σ * D₂.Vᵀ)
  have hUtQσ : Uᵀ * D₂.U * Matrix.diagonal σ = 0 := by
    have hUtQs : Uᵀ * D₂.U * Matrix.diagonal D₂.s = 0 := by
      have hUtP : Uᵀ * (1 - U * Uᵀ) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, sub_self]
      calc
        Uᵀ * D₂.U * Matrix.diagonal D₂.s = Uᵀ * ((1 - U * Uᵀ) * U_star) * D₂.V := by
          rw [heval₂]; simp only [Matrix.mul_assoc, hVtV, Matrix.mul_one]
        _ = 0 := by rw [← Matrix.mul_assoc Uᵀ, hUtP, Matrix.zero_mul, Matrix.zero_mul]
    ext i j; simp only [Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hs : D₂.s j = 0
    · simp [σ, hs]
    · have hij := congr_fun (congr_fun hUtQs i) j
      simp only [Matrix.mul_diagonal, Matrix.zero_apply] at hij
      simp [(mul_eq_zero.1 hij).resolve_right hs]
  have hUpB : U_perp * B = D₂.U * Matrix.diagonal σ * D₂.Vᵀ := by
    rw [show U_perp * B = (U_perp * U_perpᵀ) * (D₂.U * Matrix.diagonal σ * D₂.Vᵀ) by
        simp only [B, Matrix.mul_assoc],
      hcomp.perp_mul_perp_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U,
      ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hUtQσ, Matrix.zero_mul, Matrix.mul_zero,
      sub_zero]
  let Dσ : Matrix.CompactSVD n p p := ⟨D₂.U, σ, D₂.V⟩
  have hDσ : Dσ.IsCompactSVD (U_perp * B) :=
    (Matrix.CompactSVD.isCompactSVD_iff _ _).2 ⟨hQtQ, hVtV, fun i ↦ Real.arcsin_nonneg.2 (hs₂_nn i),
      hUpB⟩
  have hP1 := proposition_1 hcomp hA B Dσ hDσ
  have hγ1 : algSimpleQuasiGeodesic U A D₂ 1 = U_tilde := by
    rw [algSimpleQuasiGeodesic_def, simpleQuasiGeodesicSVD_def]
    change (U * D₂.V * Matrix.diagonal (fun i ↦ Real.cos (1 * σ i)) +
      D₂.U * Matrix.diagonal (fun i ↦ Real.sin (1 * σ i))) * D₂.Vᵀ *
        NormedSpace.exp ((1 : ℝ) • A) = U_tilde
    simp only [one_mul, one_smul, hsin_σ, hexpA]
    calc
      (U * D₂.V * Matrix.diagonal (fun i ↦ Real.cos (σ i)) + D₂.U * Matrix.diagonal D₂.s) *
          D₂.Vᵀ * Rᵀ
          = (U * (Uᵀ * U_star) + (1 - U * Uᵀ) * U_star) * Rᵀ := by
            rw [Matrix.add_mul]; simp only [Matrix.mul_assoc, ← hUtUs_eq, ← heval₂]
      _ = U_tilde := by
            rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc U, add_sub_cancel,
              Matrix.mul_assoc, hRRt, Matrix.mul_one]
  have hderiv0 : deriv (algSimpleQuasiGeodesic U A D₂) 0 =
      U * A + D₂.U * Matrix.diagonal σ * D₂.Vᵀ := by
    let _ : NormedAlgebra ℝ (Matrix (Fin p ⊕ Fin (n - p)) (Fin p ⊕ Fin (n - p)) ℝ) :=
      Matrix.l2OpNormedAlgebraReal
    let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
    have hperp0 : simpleQuasiGeodesicPerp U U_perp B 0 = U_perp := by
      simp [simpleQuasiGeodesicPerp_def]
    change deriv (simpleQuasiGeodesicSVD U Dσ.U Dσ.s Dσ.V A) 0 = _
    rw [hP1.2.2.2.2.1 0, hP1.2.2.2.1, hperp0, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
      hUpB]
  have htrB : (Bᵀ * B).trace = (Matrix.diagonal σ ^ 2).trace := by
    have hBtB : Bᵀ * B = D₂.V * (Matrix.diagonal σ ^ 2) * D₂.Vᵀ := by
      calc
        Bᵀ * B = (U_perp * B)ᵀ * (U_perp * B) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_perpᵀ,
            hcomp.transpose_mul_self_right, Matrix.one_mul]
        _ = D₂.V * (Matrix.diagonal σ ^ 2) * D₂.Vᵀ := by
          rw [hUpB, sq]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc, ← Matrix.mul_assoc D₂.Uᵀ, hQtQ, Matrix.one_mul]
    rw [hBtB, Matrix.trace_mul_comm (D₂.V * Matrix.diagonal σ ^ 2),
      ← Matrix.mul_assoc D₂.Vᵀ, hVtV, Matrix.one_mul]
  exact ⟨hP1.2.2.2.2.2.2.2.2.2.1, hP1.2.2.2.1, hγ1, hderiv0,
    by rw [hderiv0, ← hUpB]; exact (mem_stiefelTangent_iff_exists_decomp hcomp).2 ⟨A, B, hA, rfl⟩,
    by change curveLength (simpleQuasiGeodesicSVD U Dσ.U Dσ.s Dσ.V A) = _
       rw [curveLength_of_const_speed hP1.2.2.2.2.2.1, htrB]⟩

/-- Principal-logarithm specialization of Proposition 2: whenever $R^T + I_p$ is invertible,
$A = \mathrm{principalRealMatrixLog}(R^T)$ automatically satisfies $A \in \mathfrak{so}(p)$ and
$\exp_m(A) = R^T$. -/
theorem proposition_2_of_isUnit_add_one {n p : ℕ}
    {U U_tilde : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) (hU_tilde : U_tilde ∈ Stiefel n p)
    (D₁ : Matrix.FullSVD p p) (hD₁ : D₁.IsFullSVD (U_tildeᵀ * U))
    (hunit : IsUnit ((D₁.U * D₁.Vᵀ)ᵀ + 1))
    (D₂ : Matrix.CompactSVD n p p)
    (hD₂ : D₂.IsCompactSVD ((1 - U * Uᵀ) * (U_tilde * (D₁.U * D₁.Vᵀ)))) :
    let A := LieAlgebra.principalRealMatrixLog (D₁.U * D₁.Vᵀ)ᵀ
    let σ : Fin p → ℝ := fun i ↦ Real.arcsin (D₂.s i)
    let γ := algSimpleQuasiGeodesic U A D₂
    IsQuasiGeodesic γ ∧ γ 0 = U ∧ γ 1 = U_tilde ∧
    deriv γ 0 = U * A + D₂.U * Matrix.diagonal σ * D₂.Vᵀ ∧
    deriv γ 0 ∈ StiefelTangent U ∧
    curveLength γ =
      Real.sqrt ((1 / 2 : ℝ) * (Aᵀ * A).trace + (Matrix.diagonal σ ^ 2).trace) := by
  rcases (Matrix.FullSVD.isFullSVD_iff D₁ (U_tildeᵀ * U)).1 hD₁ with ⟨hD₁U, hD₁V, _, _, _⟩
  have hRt_orth : (D₁.U * D₁.Vᵀ)ᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc D₁.Uᵀ, (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 hD₁U, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff _ ℝ).1 hD₁V]
  obtain ⟨hA, hexpA⟩ := principalRealMatrixLog_mem_skewAdjoint_and_exp_eq hRt_orth hunit
  exact proposition_2 hU hU_tilde D₁ hD₁ hA hexpA D₂ hD₂

/-! ### 6. Proposition 2 Counterexamples and Non-Vacuity Witnesses -/

private lemma fullSVD_neg_det_forces_R_det_neg_one {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hdet : M.det = -1) (D : Matrix.FullSVD p p) (hD : D.IsFullSVD M) :
    (D.U * D.Vᵀ).det = -1 ∧
      ¬ ∃ A : Matrix (Fin p) (Fin p) ℝ, NormedSpace.exp A = (D.U * D.Vᵀ)ᵀ := by
  rcases (Matrix.FullSVD.isFullSVD_iff D M).1 hD with ⟨hDU, hDV, hs_nn, _, heval⟩
  rw [Matrix.FullSVD.eval_def, fullSVD_square_sigmaMatrix_eq_diagonal] at heval
  have hR_orth : D.U * D.Vᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc D.Vᵀ, (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 hDV, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff _ ℝ).1 hDU]
  have hRsq : (D.U * D.Vᵀ).det ^ 2 = 1 := by
    have h := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 hR_orth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith [sq (D.U * D.Vᵀ).det]
  have hprod : (D.U * D.Vᵀ).det * ∏ i : Fin p, D.s (Fin.cast (min_self p).symm i) = -1 := by
    have h1 := congr_arg Matrix.det heval
    rw [hdet, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
    rw [Matrix.det_mul]; linarith
  have hprod_nn : 0 ≤ ∏ i : Fin p, D.s (Fin.cast (min_self p).symm i) :=
    Finset.prod_nonneg fun i _ ↦ hs_nn _
  have hRdet : (D.U * D.Vᵀ).det = -1 := by
    rcases sq_eq_one_iff.1 hRsq with hpos | hneg
    · rw [hpos, one_mul] at hprod; linarith
    · exact hneg
  refine ⟨hRdet, fun ⟨A, hA⟩ ↦ ?_⟩
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hexp_pos : 0 < (NormedSpace.exp A).det := by
    rw [Matrix.det_exp, ← Real.exp_eq_exp_ℝ]; exact Real.exp_pos A.trace
  rw [hA, Matrix.det_transpose, hRdet] at hexp_pos; linarith

/-- **Proposition 2 Counterexample on $\mathrm{St}(2, 1)$**: antipodal points yield
$\det(R) = -1$ for every SVD $D_1$, preventing a real matrix logarithm $\log_m(R^T)$. -/
theorem prop2_counterexample_stiefel_2_1 :
    let U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let U_tilde : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 0]
    U ∈ Stiefel 2 1 ∧ U_tilde ∈ Stiefel 2 1 ∧
    ∀ D₁ : Matrix.FullSVD 1 1, D₁.IsFullSVD (U_tildeᵀ * U) →
      (D₁.U * D₁.Vᵀ).det = -1 ∧
      ¬ ∃ A : Matrix (Fin 1) (Fin 1) ℝ, NormedSpace.exp A = (D₁.U * D₁.Vᵀ)ᵀ := by
  intro U U_tilde
  refine ⟨by rw [mem_stiefel_iff]; ext i j; fin_cases i; fin_cases j
             simp [U, Matrix.mul_apply, Fin.sum_univ_two],
    by rw [mem_stiefel_iff]; ext i j; fin_cases i; fin_cases j
       simp [U_tilde, Matrix.mul_apply, Fin.sum_univ_two],
    fun D₁ hD₁ ↦ fullSVD_neg_det_forces_R_det_neg_one
      (by simp [U, U_tilde, Matrix.mul_apply, Fin.sum_univ_two]) D₁ hD₁⟩

/-- **Proposition 2 Counterexample on $\mathrm{St}(3, 2)$**: reflected frames yield
$\det(R) = -1$ for every SVD $D_1$, preventing a real matrix logarithm $\log_m(R^T)$. -/
theorem prop2_counterexample_stiefel_3_2 :
    let U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let U_tilde : Matrix (Fin 3) (Fin 2) ℝ := !![-1, 0; 0, 1; 0, 0]
    U ∈ Stiefel 3 2 ∧ U_tilde ∈ Stiefel 3 2 ∧
    ∀ D₁ : Matrix.FullSVD 2 2, D₁.IsFullSVD (U_tildeᵀ * U) →
      (D₁.U * D₁.Vᵀ).det = -1 ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, NormedSpace.exp A = (D₁.U * D₁.Vᵀ)ᵀ := by
  intro U U_tilde
  refine ⟨by rw [mem_stiefel_iff]; ext i j; fin_cases i <;> fin_cases j <;>
               simp [U, Matrix.mul_apply, Fin.sum_univ_three],
    by rw [mem_stiefel_iff]; ext i j; fin_cases i <;> fin_cases j <;>
         simp [U_tilde, Matrix.mul_apply, Fin.sum_univ_three],
    fun D₁ hD₁ ↦ fullSVD_neg_det_forces_R_det_neg_one
      (by simp [U, U_tilde, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]) D₁ hD₁⟩

/-- Non-vacuity witness for Proposition 1 on $\mathrm{St}(3, 2)$: genuine non-geodesic
quasi-geodesic with nonzero $A \in \mathfrak{so}(2)$, nonzero $B$, and $B A \ne 0$. -/
theorem proposition_1_nonvacuous_witness :
    ∃ (U : Matrix (Fin 3) (Fin 2) ℝ) (U_perp : Matrix (Fin 3) (Fin 1) ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      IsOrthonormalCompletion U U_perp ∧ A ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ∧
      A ≠ 0 ∧ B ≠ 0 ∧ B * A ≠ 0 ∧
      IsQuasiGeodesic (simpleQuasiGeodesicBlock U U_perp A B) ∧
      ¬ IsGeodesic (simpleQuasiGeodesicBlock U U_perp A B) := by
  let U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let U_perp : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let B : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  have hcomp : IsOrthonormalCompletion U U_perp := (isOrthonormalCompletion_def _ _).2
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three],
     by ext i j; fin_cases i; fin_cases j; simp [U_perp, Matrix.mul_apply, Fin.sum_univ_three],
     by ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, U_perp, Matrix.mul_apply, Fin.sum_univ_three],
     by ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [U, U_perp, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
           Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one]; norm_num)⟩
  have hA : A ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [mem_skewAdjoint_real_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hBAne : B * A ≠ 0 := fun h ↦ by
    have := congr_fun (congr_fun h 0) 1; simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at this
  exact ⟨U, U_perp, A, B, hcomp, hA,
    fun h ↦ by have := congr_fun (congr_fun h 1) 0; simp [A] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [B] at this, hBAne,
    simpleQuasiGeodesicBlock_isQuasiGeodesic hcomp hA B,
    fun hg ↦ hBAne ((simpleQuasiGeodesicBlock_isGeodesic_iff hcomp hA B).1 hg)⟩

/-- Non-vacuity witness for Proposition 2 on $\mathrm{St}(3, 2)$ with rational-entry frames,
invertible $R^T + I_2$, nonzero $A = \log_m(R^T)$, and nonzero $(I_3 - U U^T)\tilde{U}_*$. -/
theorem proposition_2_nonvacuous_witness :
    ∃ (U U_tilde : Matrix (Fin 3) (Fin 2) ℝ) (D₁ : Matrix.FullSVD 2 2)
      (D₂ : Matrix.CompactSVD 3 2 2),
      U ∈ Stiefel 3 2 ∧ U_tilde ∈ Stiefel 3 2 ∧ D₁.IsFullSVD (U_tildeᵀ * U) ∧
      IsUnit ((D₁.U * D₁.Vᵀ)ᵀ + 1) ∧
      LieAlgebra.principalRealMatrixLog (D₁.U * D₁.Vᵀ)ᵀ ≠ 0 ∧
      D₂.IsCompactSVD ((1 - U * Uᵀ) * (U_tilde * (D₁.U * D₁.Vᵀ))) ∧
      (1 - U * Uᵀ) * (U_tilde * (D₁.U * D₁.Vᵀ)) ≠ 0 ∧
      let γ := algSimpleQuasiGeodesic U (LieAlgebra.principalRealMatrixLog (D₁.U * D₁.Vᵀ)ᵀ) D₂
      IsQuasiGeodesic γ ∧ γ 0 = U ∧ γ 1 = U_tilde := by
  let U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let U_tilde : Matrix (Fin 3) (Fin 2) ℝ := !![0, -(3 / 5 : ℝ); 1, 0; 0, -(4 / 5 : ℝ)]
  let D₁ : Matrix.FullSVD 2 2 := ⟨!![1, 0; 0, -1], ![1, (3 / 5 : ℝ)], !![0, 1; 1, 0]⟩
  have hU : U ∈ Stiefel 3 2 := by
    rw [mem_stiefel_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hUt : U_tilde ∈ Stiefel 3 2 := by
    rw [mem_stiefel_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_tilde, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hR_eq : D₁.U * D₁.Vᵀ = !![0, 1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hD₁ : D₁.IsFullSVD (U_tildeᵀ * U) := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨by rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
                 simp [D₁, Matrix.mul_apply, Fin.sum_univ_two],
      by rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
           simp [D₁, Matrix.mul_apply, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num [D₁],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D₁]; norm_num, ?_⟩
    rw [Matrix.FullSVD.eval_def, fullSVD_square_sigmaMatrix_eq_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, U_tilde, D₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two]
  have hunit : IsUnit ((D₁.U * D₁.Vᵀ)ᵀ + 1) := by
    rw [hR_eq, Matrix.isUnit_iff_isUnit_det]
    have hdet : ((!![(0 : ℝ), 1; -1, 0])ᵀ + 1).det = 2 := by simp [Matrix.det_fin_two]; norm_num
    rw [hdet]; exact isUnit_iff_ne_zero.2 (by norm_num)
  have hRt_orth : (D₁.U * D₁.Vᵀ)ᵀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [hR_eq, Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAne : LieAlgebra.principalRealMatrixLog (D₁.U * D₁.Vᵀ)ᵀ ≠ 0 := fun h0 ↦ by
    have hexp := (principalRealMatrixLog_mem_skewAdjoint_and_exp_eq hRt_orth hunit).2
    let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.l2OpNormedAlgebraReal
    rw [h0, NormedSpace.exp_zero, hR_eq] at hexp
    have h00 := congr_fun (congr_fun hexp 0) 0; simp at h00
  have hproj_ne : (1 - U * Uᵀ) * (U_tilde * (D₁.U * D₁.Vᵀ)) ≠ 0 := fun h0 ↦ by
    have hUstar : U_tilde * (D₁.U * D₁.Vᵀ) = !![(3 / 5 : ℝ), 0; 0, 1; (4 / 5 : ℝ), 0] := by
      rw [hR_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U_tilde, Matrix.mul_apply, Fin.sum_univ_two]
    have hP : (1 - U * Uᵀ : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [U, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
           Fin.sum_univ_two]; norm_num)
    rw [hUstar, hP] at h0
    have h20 := congr_fun (congr_fun h0 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h20
  obtain ⟨D₂', hD₂'⟩ := Matrix.exists_orderedThinSVD ((1 - U * Uᵀ) * (U_tilde * (D₁.U * D₁.Vᵀ)))
  let D₂ : Matrix.CompactSVD 3 2 2 := D₂'.castRank (by norm_num : min 3 2 = 2)
  have hD₂ := hD₂'.1.castRank (by norm_num : min 3 2 = 2)
  have hP2 := proposition_2_of_isUnit_add_one hU hUt D₁ hD₁ hunit D₂ hD₂
  exact ⟨U, U_tilde, D₁, D₂, hU, hUt, hD₁, hunit, hAne, hD₂, hproj_ne,
    hP2.1, hP2.2.1, hP2.2.2.1⟩

end Papers.arxiv_2105_07017
