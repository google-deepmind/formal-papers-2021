module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05616.HLanczos

import Papers.arxiv_2111_05616.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Widlund's Oblique-Projection Krylov Solver, Lanczos Reduction, and Real Chebyshev Bounds

Formalizes Section 5.1 (lines 722--749) and the Widlund rows of Table 1 (lines 879 and 884) of
Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld, *On Non-Hermitian Positive
(Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs*
(`arXiv:2111.05616v3`):

1. **General `[RCLike 𝕜]` Petrov--Galerkin Widlund iterate and Lanczos tridiagonal formula**:
   `widlundIterate`, Krylov membership $x_k^W \in \mathcal{K}_k(K, \hat{b})$, residual
   orthogonality $b - (H + S) x_k^W \perp \mathcal{K}_k(K, \hat{b})$ (and $H$-orthogonality of
   $\hat{b} - (I + K) x_k^W$), Petrov--Galerkin uniqueness, Lanczos reduction
   $(I_k + T_{k,k}) y_k = \|\hat{b}\|_H e_1$ with $x_k^W = V_k y_k$, and finite termination at
   Krylov breakdown under standard Lean axioms.
2. **Real Widlund optimality and Chebyshev convergence bounds (`[Wid78]`, `[Eise83]`,
   `[SzyWid93, Thm. 4.2]`)**:
   Over $\mathbb{R}$ ($H > 0$, $S = -S^T$), exact Conjugate Gradient bridge
   $x_{2k}^W = (I - K) H^{-1/2} y_k^{\mathrm{CG}}$ on $(I - J^2) y = H^{1/2} \hat{b}$, odd
   shift identity $x_{2k+1}^W = x_1^W + x_{2k}^W(b - (H + S) x_1^W)$ with $x_1^W = \hat{b}$,
   even and odd $H$-energy minimization over $(I - K)\mathcal{K}_{2k}(K, \hat{b})$ and its odd
   translate, complexified spectral-bound equivalence $\sigma(K) \subseteq i[-\lambda, \lambda]
   \iff \|H^{-1/2} S H^{-1/2}\|_2 \le \lambda$, and the even and odd Chebyshev error bounds
   (5.3).
3. **Real non-vacuity witness and complex `Fin 3` counterexample**:
   `exists_real_widlund_witness_fin_two` and `exists_complex_widlund_counterexample_fin_three`.

## Main declarations

- **General `[RCLike 𝕜]` Petrov--Galerkin theory**: `widlundIterate`, `widlundIterate_def`,
  `widlundIterate_zero`, `widlundIterate_zero_rhs`, `widlundIterate_mem_krylovSubspace`,
  `widlundIterate_orthog`, `weightedInner_widlundIterate_orthog`, `eq_widlundIterate_iff`,
  `existsUnique_widlundIterate_orthog`, `IsHLanczosDecomp.widlundIterate_eq`,
  `widlundIterate_eq_of_krylovBreakdownIdx_le`, `widlundIterate_eq_of_card_le`.
- **Real optimality and Chebyshev bounds**: `posDef_one_sub_sq_symmetrizedSkew`,
  `widlundIterate_two_mul_eq_cgIterate`, `widlundIterate_one`, `widlundIterate_two_mul_add_one`,
  `isLeast_energyNorm_widlundIterate_two_mul`,
  `isLeast_energyNorm_widlundIterate_two_mul_add_one`,
  `spectrum_complexify_precondSkew_mem_iff`,
  `energyNorm_widlundIterate_two_mul_le_chebyshev`,
  `energyNorm_widlundIterate_two_mul_add_one_le_chebyshev`.
- **Witnesses and counterexample**: `exists_real_widlund_witness_fin_two`,
  `exists_complex_widlund_counterexample_fin_three`.

## Source correspondence

- `glms.tex`:
  - Section 5.1, lines 722--737 (oblique projection characterization and Lanczos tridiagonal
    system $(I_k + T_{k,k}) y_k = \|\hat{b}\|_H e_1$).
  - Section 5.1, lines 739--749 (even/odd $H$-energy optimality and Chebyshev convergence bound
    (5.3)).
  - Table 1, lines 879 and 884 (Widlund mathematical characterization and minimization property).

## Formalization Notes

Section 5 works in $\mathbb{C}^{n,n}$ (`H = H^* > 0`, `S = -S^*`), whereas lines 739--749 and
Table 1 line 884 state Widlund's even/odd $H$-energy minimization property and the Chebyshev
bound (5.3) (originally proved for real matrices in `[Wid78]`, `[HagLukYou80]`,
`[Eise83]`, and `[SzyWid93, Thm. 4.2]`) without restricting to real data
$H, S \in \mathbb{R}^{n,n}$ and $b \in \mathbb{R}^n$. Over $\mathbb{C}$, skew-Hermitian matrices
can have nonzero pure-imaginary diagonal entries in the Lanczos tridiagonal matrix $T_{k,k}$,
coupling the even and odd Krylov components; `exists_complex_widlund_counterexample_fin_three`
exhibits a diagonal $3 \times 3$ complex system with $H = I_3$, $S = -S^*$, and
$\sigma(K) \subseteq i[-10, 10]$ for which both the minimization formula and
(5.3) fail at $2k = 2$. Both statements hold in full generality over
$\mathbb{R}$, as proved in Section 2 below.
-/

public section

open Matrix Polynomial
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_05616

/-! ### 1. General `[RCLike 𝕜]` Petrov--Galerkin Widlund iterate and Lanczos reduction -/

section GeneralWidlund
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inv_toEuclideanLin_cancel {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧
      M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hd : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul M hd, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv M hd, toLpLin_one, LinearMap.id_apply]⟩

private lemma toEuclideanLin_one_apply (v : EuclideanSpace 𝕜 I) :
    (1 : Matrix I I 𝕜).toEuclideanLin v = v := by simp [toEuclideanLin]

private lemma isUnit_cfcSqrt_of_posDef {H : Matrix I I 𝕜} (hH : H.PosDef) :
    IsUnit (CFC.sqrt H) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hH.posSemidef.det_sqrt,
    RCLike.sqrt_of_nonneg hH.posSemidef.det_nonneg]
  exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hH.det_pos).1).ne'

private lemma map_krylovSubspace_conj_eq {P M : Matrix I I 𝕜} (hP : IsUnit P)
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    (Module.End.krylovSubspace M.toEuclideanLin v k).map P.toEuclideanLin =
      Module.End.krylovSubspace (P * M * P⁻¹).toEuclideanLin (P.toEuclideanLin v) k := by
  have hd : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hinter : ∀ w : EuclideanSpace 𝕜 I, P.toEuclideanLin (M.toEuclideanLin w) =
      (P * M * P⁻¹).toEuclideanLin (P.toEuclideanLin w) := fun w ↦ by
    have hid : P * M * P⁻¹ * P = P * M := by
      rw [Matrix.mul_assoc, nonsing_inv_mul P hd, Matrix.mul_one]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hid]
  have hpow : ∀ j : ℕ, P.toEuclideanLin ((M.toEuclideanLin ^ j) v) =
      ((P * M * P⁻¹).toEuclideanLin ^ j) (P.toEuclideanLin v) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, ← ih, hinter]
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hy⟩ ↦ ⟨j, hj, (hpow j).symm.trans hy⟩,
    fun ⟨j, hj, hy⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, (hpow j).trans hy⟩⟩

private lemma map_inv_cfcSqrt_krylovSubspace {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (v : EuclideanSpace 𝕜 I) (m : ℕ) :
    (Module.End.krylovSubspace (symmetrizedSkew H S).toEuclideanLin
        ((CFC.sqrt H).toEuclideanLin v) m).map (CFC.sqrt H)⁻¹.toEuclideanLin =
      Module.End.krylovSubspace (precondSkew H S).toEuclideanLin v m := by
  have hR := isUnit_cfcSqrt_of_posDef hH
  have h1 := map_krylovSubspace_conj_eq (M := precondSkew H S) hR v m
  rw [cfcSqrt_mul_precondSkew_mul_inv hH S] at h1
  rw [← h1, ← Submodule.map_comp]
  have hid : (CFC.sqrt H)⁻¹.toEuclideanLin.comp (CFC.sqrt H).toEuclideanLin = LinearMap.id :=
    LinearMap.ext fun x ↦ (inv_toEuclideanLin_cancel hR x).1
  rw [hid, Submodule.map_id]

private lemma cfcSqrt_mem_krylovSubspace_symmetrizedSkew {H S : Matrix I I 𝕜} (hH : H.PosDef)
    {v w : EuclideanSpace 𝕜 I} {m : ℕ}
    (hw : w ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin v m) :
    (CFC.sqrt H).toEuclideanLin w ∈
      Module.End.krylovSubspace (symmetrizedSkew H S).toEuclideanLin
        ((CFC.sqrt H).toEuclideanLin v) m := by
  have h1 := map_krylovSubspace_conj_eq (M := precondSkew H S) (isUnit_cfcSqrt_of_posDef hH) v m
  rw [cfcSqrt_mul_precondSkew_mul_inv hH S] at h1
  rw [← h1]; exact Submodule.mem_map_of_mem hw

private lemma inner_cfcSqrt_right {H : Matrix I I 𝕜} (u v : EuclideanSpace 𝕜 I) :
    ⟪u, (CFC.sqrt H).toEuclideanLin v⟫_𝕜 = ⟪(CFC.sqrt H).toEuclideanLin u, v⟫_𝕜 := by
  have hRh : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  conv_lhs => rw [← hRh.eq]
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma re_inner_skew_eq_zero {J : Matrix I I 𝕜} (hJh : Jᴴ = -J)
    (u : EuclideanSpace 𝕜 I) : RCLike.re ⟪u, J.toEuclideanLin u⟫_𝕜 = 0 := by
  have hJ : J = -Jᴴ := by rw [hJh, neg_neg]
  have h1 : RCLike.re ⟪u, J.toEuclideanLin u⟫_𝕜 = -RCLike.re ⟪u, J.toEuclideanLin u⟫_𝕜 := by
    conv_lhs => rw [hJ]
    rw [map_neg, LinearMap.neg_apply, inner_neg_right, map_neg,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← RCLike.conj_re, inner_conj_symm]
  linarith

/-- The $k$-th Widlund oblique-projection iterate $x_k^W \in \mathcal{K}_k(K, \hat{b})$ for
$(H + S) x = b$ ($K = H^{-1} S$, $\hat{b} = H^{-1} b$). -/
noncomputable def widlundIterate (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    EuclideanSpace 𝕜 I :=
  let R := CFC.sqrt H
  let J := symmetrizedSkew H S
  let q := R.toEuclideanLin (precondRhs H b)
  let P := (Module.End.krylovSubspace J.toEuclideanLin q k).starProjection.toLinearMap
  let T : Module.End 𝕜 (EuclideanSpace 𝕜 I) :=
    P.comp ((1 + J).toEuclideanLin.comp P) + (LinearMap.id - P)
  @dite _ (Function.Injective T) (Classical.propDecidable _)
    (fun hT ↦ R⁻¹.toEuclideanLin ((LinearEquiv.ofInjectiveEndo T hT).symm (P q)))
    (fun _ ↦ 0)

/-- Definitional formula for `widlundIterate`. -/
theorem widlundIterate_def (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    widlundIterate H S b k =
      let R := CFC.sqrt H
      let J := symmetrizedSkew H S
      let q := R.toEuclideanLin (precondRhs H b)
      let P := (Module.End.krylovSubspace J.toEuclideanLin q k).starProjection.toLinearMap
      let T : Module.End 𝕜 (EuclideanSpace 𝕜 I) :=
        P.comp ((1 + J).toEuclideanLin.comp P) + (LinearMap.id - P)
      @dite _ (Function.Injective T) (Classical.propDecidable _)
        (fun hT ↦ R⁻¹.toEuclideanLin ((LinearEquiv.ofInjectiveEndo T hT).symm (P q)))
        (fun _ ↦ 0) := by rfl

/-- At `k = 0`, `widlundIterate H S b 0 = 0`. -/
@[simp, grind =] theorem widlundIterate_zero (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) :
    widlundIterate H S b 0 = 0 := by simp [widlundIterate_def]

/-- For zero right-hand side `b = 0`, `widlundIterate H S 0 k = 0`. -/
@[simp, grind =] theorem widlundIterate_zero_rhs (H S : Matrix I I 𝕜) (k : ℕ) :
    widlundIterate H S 0 k = 0 := by simp [widlundIterate_def]

private lemma widlundProjOp_injective {J : Matrix I I 𝕜} (hJh : Jᴴ = -J)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 I)) :
    let P := U.starProjection.toLinearMap
    let T : Module.End 𝕜 (EuclideanSpace 𝕜 I) :=
      P.comp ((1 + J).toEuclideanLin.comp P) + (LinearMap.id - P)
    Function.Injective T := by
  intro P T v₁ v₂ hv
  have hTv : T (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  set v := v₁ - v₂
  have hPP : ∀ x : EuclideanSpace 𝕜 I, P (P x) = P x := fun x ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U x)
  have hPTv : P (T v) = P ((1 + J).toEuclideanLin (P v)) := by
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_add, map_sub, hPP, sub_self, add_zero]
  rw [hTv, map_zero] at hPTv
  have hv_eq : v = P v := by
    have h0 : P ((1 + J).toEuclideanLin (P v)) + (v - P v) = 0 := hTv
    rw [← hPTv, zero_add] at h0; exact sub_eq_zero.mp h0
  have horth := Submodule.starProjection_inner_eq_zero ((1 + J).toEuclideanLin (P v)) (P v)
    (Submodule.starProjection_apply_mem U v)
  change ⟪(1 + J).toEuclideanLin (P v) - P ((1 + J).toEuclideanLin (P v)), P v⟫_𝕜 = 0 at horth
  rw [← hPTv, sub_zero] at horth
  have hinner0 : ⟪P v, (1 + J).toEuclideanLin (P v)⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hre := congr_arg RCLike.re hinner0
  rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply, inner_add_right,
    map_add, re_inner_skew_eq_zero hJh (P v), add_zero, RCLike.zero_re,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
  exact sub_eq_zero.mp (hv_eq.trans (norm_eq_zero.mp (sq_eq_zero_iff.mp hre)))

private lemma widlund_symm_mem_and_orthog {H S : Matrix I I 𝕜} (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    let R := CFC.sqrt H
    let J := symmetrizedSkew H S
    let q := R.toEuclideanLin (precondRhs H b)
    let U := Module.End.krylovSubspace J.toEuclideanLin q k
    ∃ u ∈ U, widlundIterate H S b k = R⁻¹.toEuclideanLin u ∧
      ∀ z ∈ U, ⟪z, q - (1 + J).toEuclideanLin u⟫_𝕜 = 0 := by
  classical
  intro R J q U
  let P := U.starProjection.toLinearMap
  let T : Module.End 𝕜 (EuclideanSpace 𝕜 I) :=
    P.comp ((1 + J).toEuclideanLin.comp P) + (LinearMap.id - P)
  have hT : Function.Injective T := widlundProjOp_injective (conjTranspose_symmetrizedSkew H hS) U
  let u : EuclideanSpace 𝕜 I := (LinearEquiv.ofInjectiveEndo T hT).symm (P q)
  have hTu : T u = P q := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjectiveEndo T hT) (P q)
  have hPP : ∀ x : EuclideanSpace 𝕜 I, P (P x) = P x := fun x ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U x)
  have hPTu : P (T u) = P ((1 + J).toEuclideanLin (P u)) := by
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_add, map_sub, hPP, sub_self, add_zero]
  have hP_eq : P ((1 + J).toEuclideanLin (P u)) = P q := by rw [← hPTu, hTu, hPP]
  have hu_eq : u = P u := by
    have h1 : P ((1 + J).toEuclideanLin (P u)) + (u - P u) = P q := hTu
    rw [hP_eq] at h1
    exact sub_eq_zero.mp (add_left_cancel (h1.trans (add_zero (P q)).symm))
  have hwid : widlundIterate H S b k = R⁻¹.toEuclideanLin u := by
    rw [widlundIterate_def]; dsimp only
    split_ifs with hT'
    · rfl
    · exact (hT' hT).elim
  refine ⟨u, hu_eq.symm ▸ Submodule.starProjection_apply_mem U u, hwid, fun z hz ↦ ?_⟩
  have hPq : P (q - (1 + J).toEuclideanLin u) = 0 := by rw [map_sub, hu_eq, hP_eq, sub_self]
  have horth := Submodule.starProjection_inner_eq_zero (q - (1 + J).toEuclideanLin u) z hz
  change ⟪(q - (1 + J).toEuclideanLin u) - P (q - (1 + J).toEuclideanLin u), z⟫_𝕜 = 0 at horth
  rw [hPq, sub_zero] at horth
  rw [← inner_conj_symm, horth, map_zero]

private lemma cfcSqrt_residual_eq {H : Matrix I I 𝕜} (hH : H.PosDef) (S : Matrix I I 𝕜)
    (b x : EuclideanSpace 𝕜 I) :
    (CFC.sqrt H).toEuclideanLin
        ((CFC.sqrt H).toEuclideanLin (precondRhs H b) -
          (1 + symmetrizedSkew H S).toEuclideanLin ((CFC.sqrt H).toEuclideanLin x)) =
      b - (H + S).toEuclideanLin x := by
  let R := CFC.sqrt H
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hH)
  have hRR : R * R = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hRq : R.toEuclideanLin (R.toEuclideanLin (precondRhs H b)) = b := by
    have hmul : R * R * H⁻¹ = 1 := by
      rw [hRR, mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit)]
    rw [precondRhs_def]
    simp only [R, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
      hmul, toLpLin_one, LinearMap.id_apply]
  have hRJR : R * (1 + symmetrizedSkew H S) * R = H + S := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR, symmetrizedSkew_def]; congr 1
    calc R * (R⁻¹ * S * R⁻¹) * R = (R * R⁻¹) * S * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [mul_nonsing_inv R hdetR, nonsing_inv_mul R hdetR, Matrix.one_mul,
          Matrix.mul_one]
  change R.toEuclideanLin (R.toEuclideanLin (precondRhs H b) -
      (1 + symmetrizedSkew H S).toEuclideanLin (R.toEuclideanLin x)) = _
  rw [map_sub, hRq]; congr 1
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc, hRJR]

/-- When `H > 0` and `S = -Sᴴ`, `widlundIterate H S b k` lies in
$\mathcal{K}_k(K, \hat{b})$ ($K = H^{-1} S$, $\hat{b} = H^{-1} b$). -/
theorem widlundIterate_mem_krylovSubspace {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    widlundIterate H S b k ∈
      Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k := by
  obtain ⟨u, hu_mem, hwid, -⟩ := widlund_symm_mem_and_orthog (H := H) hS b k
  rw [hwid, ← map_inv_cfcSqrt_krylovSubspace hH (precondRhs H b) k]
  exact Submodule.mem_map_of_mem hu_mem

/-- Petrov--Galerkin residual orthogonality
$b - (H + S) x_k^W \perp \mathcal{K}_k(K, \hat{b})$. -/
theorem widlundIterate_orthog {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k) :
    ⟪w, b - (H + S).toEuclideanLin (widlundIterate H S b k)⟫_𝕜 = 0 := by
  obtain ⟨u, _, hwid, horth⟩ := widlund_symm_mem_and_orthog (H := H) hS b k
  have hRu : (CFC.sqrt H).toEuclideanLin (widlundIterate H S b k) = u := by
    rw [hwid]; exact (inv_toEuclideanLin_cancel (isUnit_cfcSqrt_of_posDef hH) u).2
  rw [← cfcSqrt_residual_eq hH S b (widlundIterate H S b k), hRu, inner_cfcSqrt_right]
  exact horth _ (cfcSqrt_mem_krylovSubspace_symmetrizedSkew hH hw)

/-- Equivalent $H$-weighted residual orthogonality
$\langle w, \hat{b} - (I + K) x_k^W \rangle_H = 0$ on $\mathcal{K}_k(K, \hat{b})$. -/
theorem weightedInner_widlundIterate_orthog {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k) :
    H.weightedInner w
      (precondRhs H b - (1 + precondSkew H S).toEuclideanLin (widlundIterate H S b k)) = 0 := by
  rw [Matrix.weightedInner_def, map_sub, precondRhs_def,
    (inv_toEuclideanLin_cancel hH.isUnit b).2]
  have hmul : H.toEuclideanLin ((1 + precondSkew H S).toEuclideanLin (widlundIterate H S b k)) =
      (H + S).toEuclideanLin (widlundIterate H S b k) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_one_add_precondSkew hH.isUnit S]
  rw [hmul]
  exact widlundIterate_orthog hH hS b k hw

/-- Petrov--Galerkin characterization of `widlundIterate H S b k`: a vector `z` equals
`widlundIterate H S b k` if and only if $z \in \mathcal{K}_k(K, \hat{b})$ and
$b - (H + S) z \perp \mathcal{K}_k(K, \hat{b})$. -/
theorem eq_widlundIterate_iff {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {z : EuclideanSpace 𝕜 I} :
    z = widlundIterate H S b k ↔
      z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k ∧
        ∀ w ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
          ⟪w, b - (H + S).toEuclideanLin z⟫_𝕜 = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨widlundIterate_mem_krylovSubspace hH hS b k,
    fun _ hw ↦ widlundIterate_orthog hH hS b k hw⟩, fun ⟨hz_mem, hz_orth⟩ ↦ ?_⟩
  let d := z - widlundIterate H S b k
  have hd_mem :
      d ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k :=
    Submodule.sub_mem _ hz_mem (widlundIterate_mem_krylovSubspace hH hS b k)
  have hdiff := sub_eq_zero.mpr
    ((widlundIterate_orthog hH hS b k hd_mem).trans (hz_orth d hd_mem).symm)
  rw [← inner_sub_right, show b - (H + S).toEuclideanLin (widlundIterate H S b k) -
      (b - (H + S).toEuclideanLin z) = (H + S).toEuclideanLin d by
      simp only [d, map_sub]; abel] at hdiff
  have hre := congr_arg RCLike.re hdiff
  rw [re_inner_toEuclideanLin_eq_hermPart, hermPart_add_of_isHermitian_of_skew hH.isHermitian hS,
    RCLike.zero_re] at hre
  have hnorm0 : H.energyNorm d = 0 := by rw [Matrix.energyNorm_def, hre, Real.sqrt_zero]
  exact sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hH).mp hnorm0)

/-- Existence and uniqueness of the Petrov--Galerkin Widlund iterate in
$\mathcal{K}_k(K, \hat{b})$. -/
theorem existsUnique_widlundIterate_orthog {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    ∃! z : EuclideanSpace 𝕜 I,
      z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k ∧
        ∀ w ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
          ⟪w, b - (H + S).toEuclideanLin z⟫_𝕜 = 0 :=
  ⟨widlundIterate H S b k,
    ⟨widlundIterate_mem_krylovSubspace hH hS b k, fun _ hw ↦ widlundIterate_orthog hH hS b k hw⟩,
    fun _ hz ↦ (eq_widlundIterate_iff hH hS b k).mpr hz⟩

/-- **Lanczos tridiagonal formula for Widlund's iterate**: given any $H$-orthonormal Lanczos
decomposition `IsHLanczosDecomp H S (precondRhs H b) k V_next T_ext`, the reduced tridiagonal
solution $y_k = (I_k + T_{k,k})^{-1} V_k^* b$ satisfies
$(I_k + T_{k,k}) y_k = V_k^* b = \|\hat{b}\|_H e_0$ (for $k > 0$) and $x_k^W = V_k y_k$. -/
theorem IsHLanczosDecomp.widlundIterate_eq {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    {b : EuclideanSpace 𝕜 I} {k : ℕ} {V_next : Matrix I (Fin (k + 1)) 𝕜}
    {T_ext : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (hL : IsHLanczosDecomp H S (precondRhs H b) k V_next T_ext) :
    let y_k := (1 + Matrix.topSquare T_ext)⁻¹.toEuclideanLin
      ((Matrix.firstCols V_next)ᴴ.toEuclideanLin b)
    (1 + Matrix.topSquare T_ext).toEuclideanLin y_k =
        (Matrix.firstCols V_next)ᴴ.toEuclideanLin b ∧
      (Matrix.firstCols V_next)ᴴ.toEuclideanLin b =
        (if hk : 0 < k then
          (H.energyNorm (precondRhs H b) : 𝕜) • EuclideanSpace.single ⟨0, hk⟩ 1
        else 0) ∧
      widlundIterate H S b k = (Matrix.firstCols V_next).toEuclideanLin y_k := by
  intro y_k
  have hy_eq : (1 + Matrix.topSquare T_ext).toEuclideanLin y_k =
      (Matrix.firstCols V_next)ᴴ.toEuclideanLin b :=
    (inv_toEuclideanLin_cancel (hL.isUnit_one_add_topSquare hH.isUnit hS) _).2
  have hrhs_eq : (Matrix.firstCols V_next)ᴴ.toEuclideanLin b =
      if hk : 0 < k then
        (H.energyNorm (precondRhs H b) : 𝕜) • EuclideanSpace.single ⟨0, hk⟩ 1
      else 0 := by
    conv_lhs => rw [← (inv_toEuclideanLin_cancel hH.isUnit b).2, ← precondRhs_def]
    exact hL.conjTranspose_firstCols_toEuclideanLin_mul_rhs
  refine ⟨hy_eq, hrhs_eq, ((eq_widlundIterate_iff hH hS b k).mpr ⟨?_, ?_⟩).symm⟩
  · rw [← hL.range_firstCols]; exact ⟨y_k, rfl⟩
  · intro w hw
    rw [← hL.range_firstCols] at hw; rcases hw with ⟨c, rfl⟩
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, map_sub]
    have hcomp : (Matrix.firstCols V_next)ᴴ.toEuclideanLin
        ((H + S).toEuclideanLin ((Matrix.firstCols V_next).toEuclideanLin y_k)) =
        (1 + Matrix.topSquare T_ext).toEuclideanLin y_k := by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
        hL.conjTranspose_firstCols_add_mul_eq hH.isUnit]
    rw [hcomp, hy_eq, sub_self, inner_zero_right]

/-- **Finite termination at Krylov breakdown**: when
$k \ge \mathrm{krylovBreakdownIdx}(K, \hat{b})$, Widlund's iterate equals the exact solution
$(H + S)^{-1} b$. -/
theorem widlundIterate_eq_of_krylovBreakdownIdx_le {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (hS : S = -Sᴴ) (b : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : (precondSkew H S).krylovBreakdownIdx (precondRhs H b) ≤ k) :
    widlundIterate H S b k = (H + S)⁻¹.toEuclideanLin b := by
  let x_star := (H + S)⁻¹.toEuclideanLin b
  have hx_sol : (H + S).toEuclideanLin x_star = b :=
    (inv_toEuclideanLin_cancel (isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS) b).2
  have hx_pre : (1 + precondSkew H S).toEuclideanLin x_star = precondRhs H b :=
    (toEuclideanLin_add_eq_iff_one_add_precondSkew hH.isUnit S x_star b).mp hx_sol
  have h1K_unit : IsUnit ((1 + precondSkew H S).toEuclideanLin :
      Module.End 𝕜 (EuclideanSpace 𝕜 I)) := by
    have hM := isUnit_one_add_precondSkew hH hS
    exact isUnit_iff_exists.mpr ⟨(1 + precondSkew H S)⁻¹.toEuclideanLin,
      LinearMap.ext fun v ↦ (inv_toEuclideanLin_cancel hM v).2,
      LinearMap.ext fun v ↦ (inv_toEuclideanLin_cancel hM v).1⟩
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    Module.End.exists_apply_eq_self_mem_krylovSubspace_finrank h1K_unit (precondRhs H b)
  have hu_star : u = x_star := by
    have h1 := congr_arg (1 + precondSkew H S)⁻¹.toEuclideanLin (hu_eq.trans hx_pre.symm)
    simpa only [(inv_toEuclideanLin_cancel (isUnit_one_add_precondSkew hH hS) _).1] using h1
  rw [krylovSubspace_one_add_eq] at hu_mem
  have hx_mem : x_star ∈
      Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k := by
    rw [(precondSkew H S).krylovSubspace_eq_krylovSubmodule_of_le (precondRhs H b) hk, ← hu_star,
      ← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]
    exact Submodule.mem_iSup_of_mem _ hu_mem
  exact ((eq_widlundIterate_iff hH hS b k).mpr
    ⟨hx_mem, fun _ _ ↦ by rw [hx_sol, sub_self, inner_zero_right]⟩).symm

/-- Finite termination in at most $|I|$ steps: for $|I| \le k$,
`widlundIterate H S b k = (H + S)⁻¹.toEuclideanLin b`. -/
theorem widlundIterate_eq_of_card_le {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    widlundIterate H S b k = (H + S)⁻¹.toEuclideanLin b :=
  widlundIterate_eq_of_krylovBreakdownIdx_le hH hS b
    (((precondSkew H S).krylovBreakdownIdx_le_card (precondRhs H b)).trans hk)

end GeneralWidlund

/-! ### 2. Real Widlund optimality and Chebyshev convergence bounds -/

section RealWidlund
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma real_conjTranspose_eq_transpose {m n : Type*} (M : Matrix m n ℝ) : Mᴴ = Mᵀ := by
  ext i j; simp

private lemma one_add_mul_one_sub (M : Matrix I I ℝ) : (1 + M) * (1 - M) = 1 - M ^ 2 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, sq]; abel

private noncomputable def evenKrylovSpan (J : Matrix I I ℝ) (q : EuclideanSpace ℝ I) :
    Submodule ℝ (EuclideanSpace ℝ I) :=
  Submodule.span ℝ (Set.range fun l : ℕ ↦ (J.toEuclideanLin ^ (2 * l)) q)

private noncomputable def oddKrylovSpan (J : Matrix I I ℝ) (q : EuclideanSpace ℝ I) :
    Submodule ℝ (EuclideanSpace ℝ I) :=
  Submodule.span ℝ (Set.range fun j : ℕ ↦ (J.toEuclideanLin ^ (2 * j + 1)) q)

private lemma self_mem_evenKrylovSpan (J : Matrix I I ℝ) (q : EuclideanSpace ℝ I) :
    q ∈ evenKrylovSpan J q := by
  have h0 : (J.toEuclideanLin ^ (2 * 0)) q ∈
      Set.range (fun l : ℕ ↦ (J.toEuclideanLin ^ (2 * l)) q) := ⟨0, rfl⟩
  simpa [evenKrylovSpan] using Submodule.subset_span h0

private lemma apply_mem_oddKrylovSpan (J : Matrix I I ℝ) (q : EuclideanSpace ℝ I) :
    J.toEuclideanLin q ∈ oddKrylovSpan J q := by
  have h0 : (J.toEuclideanLin ^ (2 * 0 + 1)) q ∈
      Set.range (fun j : ℕ ↦ (J.toEuclideanLin ^ (2 * j + 1)) q) := ⟨0, rfl⟩
  simpa [oddKrylovSpan] using Submodule.subset_span h0

private lemma matrix_toEuclideanLin_pow (M : Matrix I I ℝ) (m : ℕ) :
    (M.toEuclideanLin ^ m : Module.End ℝ (EuclideanSpace ℝ I)) = (M ^ m).toEuclideanLin := by
  induction m with
  | zero => ext v; simp [toEuclideanLin]
  | succ m ih =>
    ext v; rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, pow_succ',
      toEuclideanLin, toLpLin_mul_same]; rfl

private lemma transpose_pow_of_skew {J : Matrix I I ℝ} (hJ : Jᵀ = -J) (m : ℕ) :
    (J ^ m)ᵀ = (-1 : ℝ) ^ m • J ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.transpose_mul, ih, hJ, pow_succ', Matrix.smul_mul, Matrix.mul_neg,
      smul_neg, neg_one_mul, neg_smul, (Commute.pow_left (Commute.refl J) m).eq]

private lemma real_inner_skew_self {A : Matrix I I ℝ} (hA : Aᵀ = -A) (v : EuclideanSpace ℝ I) :
    ⟪v, A.toEuclideanLin v⟫_ℝ = 0 := by
  have hAh : Aᴴ = -A := by rwa [real_conjTranspose_eq_transpose]
  simpa using re_inner_skew_eq_zero hAh v

private lemma odd_even_krylov_orthog {J : Matrix I I ℝ} (hJ : Jᵀ = -J) (q : EuclideanSpace ℝ I)
    {u v : EuclideanSpace ℝ I} (hu : u ∈ oddKrylovSpan J q) (hv : v ∈ evenKrylovSpan J q) :
    ⟪u, v⟫_ℝ = 0 := by
  refine Submodule.span_induction (p := fun x _ ↦ ⟪x, v⟫_ℝ = 0) ?_ (by simp)
    (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
    (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨j, rfl⟩
  refine Submodule.span_induction (p := fun y _ ↦
      ⟪(J.toEuclideanLin ^ (2 * j + 1)) q, y⟫_ℝ = 0) ?_ (by simp)
    (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
    (fun c y _ hy ↦ by rw [real_inner_smul_right, hy, mul_zero]) hv
  rintro _ ⟨l, rfl⟩; dsimp only
  rw [matrix_toEuclideanLin_pow, matrix_toEuclideanLin_pow,
    ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    real_conjTranspose_eq_transpose, transpose_pow_of_skew hJ (2 * j + 1),
    show (-1 : ℝ) ^ (2 * j + 1) = -1 by simp [pow_add, pow_mul],
    neg_one_smul, map_neg, LinearMap.neg_apply, inner_neg_right]
  have hmul : (J ^ (2 * j + 1)).toEuclideanLin ((J ^ (2 * l)).toEuclideanLin q) =
      (J ^ (2 * (j + l) + 1)).toEuclideanLin q := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← pow_add]
    rw [show 2 * j + 1 + 2 * l = 2 * (j + l) + 1 by omega]
  rw [hmul, real_inner_skew_self _ q, neg_zero]
  rw [transpose_pow_of_skew hJ (2 * (j + l) + 1),
    show (-1 : ℝ) ^ (2 * (j + l) + 1) = -1 by simp [pow_add, pow_mul], neg_one_smul]

private lemma sq_toEuclideanLin_pow_apply (J : Matrix I I ℝ) (q : EuclideanSpace ℝ I) (l : ℕ) :
    ((J ^ 2).toEuclideanLin ^ l) q = (J.toEuclideanLin ^ (2 * l)) q := by
  rw [matrix_toEuclideanLin_pow, matrix_toEuclideanLin_pow, ← pow_mul]

private lemma krylovSubspace_one_sub_sq_eq (J : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (k : ℕ) :
    Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin v k =
      Module.End.krylovSubspace (J ^ 2).toEuclideanLin v k := by
  rw [show (1 - J ^ 2 : Matrix I I ℝ) = (1 : ℝ) • 1 + (-1 : ℝ) • J ^ 2 by simp [sub_eq_add_neg]]
  exact krylovSubspace_smul_one_add_smul_eq (J ^ 2) 1 (neg_ne_zero.mpr one_ne_zero) v k

private lemma krylovSubspace_sq_le_evenKrylovSpan (J : Matrix I I ℝ) (q : EuclideanSpace ℝ I)
    (k : ℕ) :
    Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q k ≤ evenKrylovSpan J q := by
  rw [krylovSubspace_one_sub_sq_eq, Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨l, _, rfl⟩; dsimp only
  rw [sq_toEuclideanLin_pow_apply]
  exact Submodule.subset_span ⟨l, rfl⟩

private lemma one_sub_sq_mem_evenKrylovSpan {J : Matrix I I ℝ} {q u : EuclideanSpace ℝ I}
    (hu : u ∈ evenKrylovSpan J q) :
    (1 - J ^ 2).toEuclideanLin u ∈ evenKrylovSpan J q := by
  refine Submodule.span_induction (p := fun x _ ↦
      (1 - J ^ 2).toEuclideanLin x ∈ evenKrylovSpan J q) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
  rintro _ ⟨l, rfl⟩; dsimp only
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
  refine Submodule.sub_mem _ (Submodule.subset_span ⟨l, rfl⟩) ?_
  have hpow : (J ^ 2).toEuclideanLin ((J.toEuclideanLin ^ (2 * l)) q) =
      (J.toEuclideanLin ^ (2 * (l + 1))) q := by
    rw [← matrix_toEuclideanLin_pow J 2, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← pow_add, show 2 + 2 * l = 2 * (l + 1) by omega]
  rw [hpow]; exact Submodule.subset_span ⟨l + 1, rfl⟩

private lemma one_sub_sq_mem_oddKrylovSpan {J : Matrix I I ℝ} {q u : EuclideanSpace ℝ I}
    (hu : u ∈ oddKrylovSpan J q) :
    (1 - J ^ 2).toEuclideanLin u ∈ oddKrylovSpan J q := by
  refine Submodule.span_induction (p := fun x _ ↦
      (1 - J ^ 2).toEuclideanLin x ∈ oddKrylovSpan J q) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
  rintro _ ⟨l, rfl⟩; dsimp only
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
  refine Submodule.sub_mem _ (Submodule.subset_span ⟨l, rfl⟩) ?_
  have hpow : (J ^ 2).toEuclideanLin ((J.toEuclideanLin ^ (2 * l + 1)) q) =
      (J.toEuclideanLin ^ (2 * (l + 1) + 1)) q := by
    rw [← matrix_toEuclideanLin_pow J 2, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← pow_add, show 2 + (2 * l + 1) = 2 * (l + 1) + 1 by omega]
  rw [hpow]; exact Submodule.subset_span ⟨l + 1, rfl⟩

private lemma krylovSubspace_sq_le_two_mul (J : Matrix I I ℝ) (q : EuclideanSpace ℝ I) (k : ℕ) :
    Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q k ≤
      Module.End.krylovSubspace J.toEuclideanLin q (2 * k) := by
  rw [krylovSubspace_one_sub_sq_eq, Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩; dsimp only at hl ⊢
  rw [sq_toEuclideanLin_pow_apply]
  exact Module.End.pow_apply_mem_krylovSubspace J.toEuclideanLin q (by simp at hl; omega)

private lemma map_one_sub_mem_krylovSubspace_two_mul {J : Matrix I I ℝ} {q y : EuclideanSpace ℝ I}
    {k : ℕ} (hy : y ∈ Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q k) :
    (1 - J).toEuclideanLin y ∈ Module.End.krylovSubspace J.toEuclideanLin q (2 * k) := by
  rw [krylovSubspace_one_sub_sq_eq, Module.End.krylovSubspace_def] at hy
  refine Submodule.span_induction (p := fun x _ ↦
      (1 - J).toEuclideanLin x ∈ Module.End.krylovSubspace J.toEuclideanLin q (2 * k))
    ?_ (by simp)
    (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hy
  rintro _ ⟨l, hl, rfl⟩; dsimp only at hl ⊢
  rw [sq_toEuclideanLin_pow_apply, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
  have hJpow : J.toEuclideanLin ((J.toEuclideanLin ^ (2 * l)) q) =
      (J.toEuclideanLin ^ (2 * l + 1)) q := by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [hJpow]
  exact Submodule.sub_mem _
    (Module.End.pow_apply_mem_krylovSubspace J.toEuclideanLin q (by simp at hl; omega))
    (Module.End.pow_apply_mem_krylovSubspace J.toEuclideanLin q (by simp at hl; omega))

private lemma exists_even_odd_split_krylov_two_mul (J : Matrix I I ℝ) (q : EuclideanSpace ℝ I)
    (k : ℕ) {v : EuclideanSpace ℝ I}
    (hv : v ∈ Module.End.krylovSubspace J.toEuclideanLin q (2 * k)) :
    ∃ v_even ∈ Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q k,
      ∃ v_odd ∈ oddKrylovSpan J q, v = v_even + v_odd := by
  rw [Module.End.krylovSubspace_def] at hv
  refine Submodule.span_induction (p := fun x _ ↦
      ∃ xe ∈ Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q k,
        ∃ xo ∈ oddKrylovSpan J q, x = xe + xo) ?_
    ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
    (fun x y _ _ ⟨xe, hxe, xo, hxo, hx⟩ ⟨ye, hye, yo, hyo, hy⟩ ↦
      ⟨xe + ye, Submodule.add_mem _ hxe hye, xo + yo, Submodule.add_mem _ hxo hyo,
        by rw [hx, hy]; abel⟩)
    (fun c x _ ⟨xe, hxe, xo, hxo, hx⟩ ↦
      ⟨c • xe, Submodule.smul_mem _ c hxe, c • xo, Submodule.smul_mem _ c hxo,
        by rw [hx, smul_add]⟩) hv
  rintro _ ⟨r, hr, rfl⟩; dsimp only at hr ⊢; simp only [Set.mem_Iio] at hr
  rcases Nat.even_or_odd' r with ⟨l, rfl | rfl⟩
  · refine ⟨(J.toEuclideanLin ^ (2 * l)) q, ?_, 0, Submodule.zero_mem _, (add_zero _).symm⟩
    rw [krylovSubspace_one_sub_sq_eq, ← sq_toEuclideanLin_pow_apply]
    exact Module.End.pow_apply_mem_krylovSubspace (J ^ 2).toEuclideanLin q (by omega)
  · exact ⟨0, Submodule.zero_mem _, (J.toEuclideanLin ^ (2 * l + 1)) q,
      Submodule.subset_span ⟨l, rfl⟩, (zero_add _).symm⟩

private lemma one_sub_sq_gram_symmetrizedSkew (H : Matrix I I ℝ) {S : Matrix I I ℝ}
    (hS : S = -Sᵀ) :
    1 - symmetrizedSkew H S ^ 2 =
      (1 - symmetrizedSkew H S)ᴴ * (1 - symmetrizedSkew H S) := by
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hJt : (symmetrizedSkew H S)ᵀ = -symmetrizedSkew H S := by
    rw [← real_conjTranspose_eq_transpose]; exact conjTranspose_symmetrizedSkew H hS'
  rw [real_conjTranspose_eq_transpose, Matrix.transpose_sub, Matrix.transpose_one, hJt,
    sub_neg_eq_add, one_add_mul_one_sub]

/-- For real $S = -S^T$, the normal-like matrix $I - (H^{-1/2} S H^{-1/2})^2 = I + J^T J$ is
symmetric positive definite. -/
theorem posDef_one_sub_sq_symmetrizedSkew (H : Matrix I I ℝ) {S : Matrix I I ℝ}
    (hS : S = -Sᵀ) : (1 - symmetrizedSkew H S ^ 2).PosDef := by
  let J := symmetrizedSkew H S
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hJt : Jᵀ = -J := by
    rw [← real_conjTranspose_eq_transpose]; exact conjTranspose_symmetrizedSkew H hS'
  rw [show (1 - J ^ 2 : Matrix I I ℝ) = 1 + Jᴴ * J by
    rw [real_conjTranspose_eq_transpose, hJt, Matrix.neg_mul, sq, sub_eq_add_neg]]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self J)

/-- **Exact Conjugate Gradient bridge for even Widlund iterates**: over $\mathbb{R}$, when
$H > 0$ and $S = -S^T$, the $2k$-th Widlund iterate equals
$(I - K) H^{-1/2} y_k^{\mathrm{CG}}$, where $y_k^{\mathrm{CG}}$ is the $k$-th Conjugate Gradient
iterate on $(I - J^2) y = H^{1/2} \hat{b}$ ($J = H^{-1/2} S H^{-1/2}$). -/
theorem widlundIterate_two_mul_eq_cgIterate {H S : Matrix I I ℝ} (hH : H.PosDef) (hS : S = -Sᵀ)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    let R := CFC.sqrt H
    let J := symmetrizedSkew H S
    let q := R.toEuclideanLin (precondRhs H b)
    widlundIterate H S b (2 * k) =
      (1 - precondSkew H S).toEuclideanLin
        (R⁻¹.toEuclideanLin ((1 - J ^ 2).cgIterate q 0 k)) := by
  intro R J q
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hJt : Jᵀ = -J := by
    rw [← real_conjTranspose_eq_transpose]; exact conjTranspose_symmetrizedSkew H hS'
  have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hH
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR_unit
  have hA : (1 - J ^ 2).PosDef := posDef_one_sub_sq_symmetrizedSkew H hS
  let y_cg := (1 - J ^ 2).cgIterate q 0 k
  let z := (1 - J).toEuclideanLin y_cg
  have hinter : (1 - precondSkew H S) * R⁻¹ = R⁻¹ * (1 - J) := by
    rw [precondSkew_eq_inv_cfcSqrt_mul_symmetrizedSkew_mul hH S, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]; congr 1
    calc R⁻¹ * J * R * R⁻¹ = R⁻¹ * J * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * J := by rw [mul_nonsing_inv R hdetR, Matrix.mul_one]
  have hrhs_eq : (1 - precondSkew H S).toEuclideanLin (R⁻¹.toEuclideanLin y_cg) =
      R⁻¹.toEuclideanLin z := by
    simp only [z, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hinter]
  rw [hrhs_eq]
  have hy_mem : y_cg ∈ Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q k := by
    have hm := (1 - J ^ 2).cgIterate_sub_mem_krylovSubspace hA q 0 k
    rwa [sub_zero, map_zero, sub_zero] at hm
  refine ((eq_widlundIterate_iff hH hS' b (2 * k)).mpr ⟨?_, ?_⟩).symm
  · rw [← map_inv_cfcSqrt_krylovSubspace hH (precondRhs H b) (2 * k)]
    exact Submodule.mem_map_of_mem (map_one_sub_mem_krylovSubspace_two_mul hy_mem)
  · intro w hw
    have hRz : (CFC.sqrt H).toEuclideanLin (R⁻¹.toEuclideanLin z) = z :=
      (inv_toEuclideanLin_cancel hR_unit z).2
    rw [← cfcSqrt_residual_eq hH S b (R⁻¹.toEuclideanLin z), hRz, inner_cfcSqrt_right]
    have h1J : (1 + symmetrizedSkew H S).toEuclideanLin z = (1 - J ^ 2).toEuclideanLin y_cg := by
      simp only [z, J, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        one_add_mul_one_sub]
    obtain ⟨ve, hve, vo, hvo, hv_eq⟩ :=
      exists_even_odd_split_krylov_two_mul J q k
        (cfcSqrt_mem_krylovSubspace_symmetrizedSkew hH hw)
    have hR_eq : (CFC.sqrt H).toEuclideanLin w = ve + vo := hv_eq
    have hq_def : (CFC.sqrt H).toEuclideanLin (precondRhs H b) = q := rfl
    rw [h1J, hR_eq, hq_def, inner_add_left]
    have heven0 : ⟪ve, q - (1 - J ^ 2).toEuclideanLin y_cg⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (1 - J ^ 2).cgIterate_orthog hA q 0 k (by rwa [map_zero, sub_zero])
    have hres_even : q - (1 - J ^ 2).toEuclideanLin y_cg ∈ evenKrylovSpan J q :=
      Submodule.sub_mem _ (self_mem_evenKrylovSpan J q)
        (one_sub_sq_mem_evenKrylovSpan (krylovSubspace_sq_le_evenKrylovSpan J q k hy_mem))
    rw [heven0, odd_even_krylov_orthog hJt q hvo hres_even, add_zero]

/-- Over $\mathbb{R}$, when $H > 0$ and $S = -S^T$, the first Widlund iterate equals the
preconditioned right-hand side: $x_1^W = \hat{b} = H^{-1} b$. -/
theorem widlundIterate_one {H S : Matrix I I ℝ} (hH : H.PosDef) (hS : S = -Sᵀ)
    (b : EuclideanSpace ℝ I) :
    widlundIterate H S b 1 = precondRhs H b := by
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hSt : Sᵀ = -S := by
    conv_lhs => rw [hS]
    rw [Matrix.transpose_neg, Matrix.transpose_transpose]
  refine ((eq_widlundIterate_iff hH hS' b 1).mpr ⟨?_, ?_⟩).symm
  · exact Module.End.mem_krylovSubspace_self le_rfl
  · intro w hw
    rw [Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    have hres : b - (H + S).toEuclideanLin (precondRhs H b) =
        -S.toEuclideanLin (precondRhs H b) := by
      rw [map_add, LinearMap.add_apply, precondRhs_def, (inv_toEuclideanLin_cancel hH.isUnit b).2]
      abel
    rw [hres, real_inner_smul_left, inner_neg_right, real_inner_skew_self hSt (precondRhs H b),
      neg_zero, mul_zero]

/-- **Odd-subsequence shift identity**: over $\mathbb{R}$ ($H > 0$, $S = -S^T$),
$x_{2k+1}^W(b) = x_1^W(b) + x_{2k}^W(b - (H + S) x_1^W(b))$. -/
theorem widlundIterate_two_mul_add_one {H S : Matrix I I ℝ} (hH : H.PosDef) (hS : S = -Sᵀ)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    widlundIterate H S b (2 * k + 1) =
      widlundIterate H S b 1 +
        widlundIterate H S (b - (H + S).toEuclideanLin (widlundIterate H S b 1)) (2 * k) := by
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  let x₁ := widlundIterate H S b 1
  let r₁ := b - (H + S).toEuclideanLin x₁
  let z₂ := widlundIterate H S r₁ (2 * k)
  let K := precondSkew H S
  let b_hat := precondRhs H b
  have hx₁ : x₁ = b_hat := widlundIterate_one hH hS b
  have hr₁_hat : precondRhs H r₁ = -K.toEuclideanLin b_hat := by
    change precondRhs H (b - (H + S).toEuclideanLin x₁) = -K.toEuclideanLin b_hat
    rw [hx₁, precondRhs_def, map_sub]
    have hmul :
        H⁻¹.toEuclideanLin ((H + S).toEuclideanLin b_hat) = (1 + K).toEuclideanLin b_hat := by
      dsimp only [K]; rw [← inv_mul_add_eq_one_add_precondSkew hH.isUnit S]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, map_add, LinearMap.add_apply, toEuclideanLin_one_apply, ← precondRhs_def]; abel
  have hsub_kry : Module.End.krylovSubspace K.toEuclideanLin (precondRhs H r₁) (2 * k) ≤
      Module.End.krylovSubspace K.toEuclideanLin b_hat (2 * k + 1) := by
    rw [hr₁_hat, Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩; dsimp only at hj ⊢; simp only [Set.mem_Iio] at hj
    rw [map_neg, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ]
    exact Submodule.neg_mem _ (Module.End.pow_apply_mem_krylovSubspace K.toEuclideanLin b_hat
      (Nat.add_lt_add_right hj 1))
  refine ((eq_widlundIterate_iff hH hS' b (2 * k + 1)).mpr ⟨?_, ?_⟩).symm
  · have hx₁_mem : x₁ ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat (2 * k + 1) := by
      rw [hx₁]; exact Module.End.mem_krylovSubspace_self (Nat.le_add_left 1 (2 * k))
    exact Submodule.add_mem _ hx₁_mem
      (hsub_kry (widlundIterate_mem_krylovSubspace hH hS' r₁ (2 * k)))
  · rw [show b - (H + S).toEuclideanLin (x₁ + z₂) = r₁ - (H + S).toEuclideanLin z₂ by
      dsimp only [r₁]; rw [map_add]; abel]
    intro w hw; rw [Module.End.krylovSubspace_def] at hw
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, r₁ - (H + S).toEuclideanLin z₂⟫_ℝ = 0)
      ?_ (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun c y _ hy ↦ by rw [real_inner_smul_left, hy, mul_zero]) hw
    rintro _ ⟨m, hm, rfl⟩; dsimp only at hm ⊢; simp only [Set.mem_Iio] at hm
    rcases m with _ | j
    · simp only [pow_zero, one_apply_eq_self]
      let R := CFC.sqrt H
      let J := symmetrizedSkew H S
      let q := R.toEuclideanLin b_hat
      let q₁ := R.toEuclideanLin (precondRhs H r₁)
      have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hH)
      have hJt : Jᵀ = -J := by
        rw [← real_conjTranspose_eq_transpose]; exact conjTranspose_symmetrizedSkew H hS'
      have hA : (1 - J ^ 2).PosDef := posDef_one_sub_sq_symmetrizedSkew H hS
      let y_cg := (1 - J ^ 2).cgIterate q₁ 0 k
      have hz₂_eq : (CFC.sqrt H).toEuclideanLin z₂ = (1 - J).toEuclideanLin y_cg := by
        dsimp only [z₂, q₁, y_cg, R, J]; rw [widlundIterate_two_mul_eq_cgIterate hH hS r₁ k]
        have hinter : CFC.sqrt H * (1 - precondSkew H S) * (CFC.sqrt H)⁻¹ =
            1 - symmetrizedSkew H S := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv R hdetR,
            cfcSqrt_mul_precondSkew_mul_inv hH S]
        simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
          ← Matrix.mul_assoc, hinter]
      rw [← cfcSqrt_residual_eq hH S r₁ z₂, hz₂_eq, inner_cfcSqrt_right]
      have h1J : (1 + symmetrizedSkew H S).toEuclideanLin ((1 - J).toEuclideanLin y_cg) =
          (1 - J ^ 2).toEuclideanLin y_cg := by
        simp only [J, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
          one_add_mul_one_sub]
      have hq_def : (CFC.sqrt H).toEuclideanLin (precondRhs H b) = q := rfl
      have hq₁_def : (CFC.sqrt H).toEuclideanLin (precondRhs H r₁) = q₁ := rfl
      rw [h1J, hq_def, hq₁_def]
      have hq₁_eq : q₁ = -J.toEuclideanLin q := by
        dsimp only [q₁, q]; rw [hr₁_hat, map_neg]; congr 1
        have hRK : R * K = J * R := by
          dsimp only [K, J]; rw [← cfcSqrt_mul_precondSkew_mul_inv hH S, Matrix.mul_assoc,
            nonsing_inv_mul R hdetR, Matrix.mul_one]
        simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hRK]
      have hq₁_odd_span : Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q₁ k ≤
          oddKrylovSpan J q := by
        rw [krylovSubspace_one_sub_sq_eq, hq₁_eq, Module.End.krylovSubspace_def,
          Submodule.span_le]
        rintro _ ⟨l, _, rfl⟩; dsimp only
        have hpow : ((J ^ 2).toEuclideanLin ^ l) (-J.toEuclideanLin q) =
            -(J.toEuclideanLin ^ (2 * l + 1)) q := by
          rw [map_neg, matrix_toEuclideanLin_pow, matrix_toEuclideanLin_pow]; congr 1
          simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← pow_mul,
            ← pow_succ]
        rw [hpow]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨l, rfl⟩)
      have hy_mem : y_cg ∈ Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q₁ k := by
        have hm0 := (1 - J ^ 2).cgIterate_sub_mem_krylovSubspace hA q₁ 0 k
        rwa [sub_zero, map_zero, sub_zero] at hm0
      have hq₁_odd : q₁ ∈ oddKrylovSpan J q := by
        rw [hq₁_eq]; exact Submodule.neg_mem _ (apply_mem_oddKrylovSpan J q)
      rw [real_inner_comm]
      exact odd_even_krylov_orthog hJt q
        (Submodule.sub_mem _ hq₁_odd (one_sub_sq_mem_oddKrylovSpan (hq₁_odd_span hy_mem)))
        (self_mem_evenKrylovSpan J q)
    · have hpow : (K.toEuclideanLin ^ (j + 1)) b_hat =
          -(K.toEuclideanLin ^ j) (precondRhs H r₁) := by
        rw [hr₁_hat, map_neg, neg_neg, pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
      rw [hpow]
      exact widlundIterate_orthog hH hS' r₁ (2 * k)
        (Submodule.neg_mem _ (Module.End.pow_apply_mem_krylovSubspace K.toEuclideanLin
          (precondRhs H r₁) (by omega)))

private lemma cfcSqrt_exact_sol_eq {H S : Matrix I I ℝ} (hH : H.PosDef) (hS : S = -Sᵀ)
    (b : EuclideanSpace ℝ I) :
    let R := CFC.sqrt H
    let J := symmetrizedSkew H S
    let q := R.toEuclideanLin (precondRhs H b)
    R.toEuclideanLin ((H + S)⁻¹.toEuclideanLin b) =
      (1 - J).toEuclideanLin ((1 - J ^ 2)⁻¹.toEuclideanLin q) := by
  intro R J q
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hHS_unit : IsUnit (H + S) := isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS'
  have hA : (1 - J ^ 2).PosDef := posDef_one_sub_sq_symmetrizedSkew H hS
  have h1J_unit : IsUnit (1 + J) := by
    have hJ_skew : J = -Jᴴ := by rw [conjTranspose_symmetrizedSkew H hS', neg_neg]
    simpa using isUnit_smul_one_add_of_eq_neg_conjTranspose hJ_skew zero_lt_one
  have hlhs : (1 + J).toEuclideanLin (R.toEuclideanLin ((H + S)⁻¹.toEuclideanLin b)) = q := by
    have h0 := cfcSqrt_residual_eq hH S b ((H + S)⁻¹.toEuclideanLin b)
    rw [(inv_toEuclideanLin_cancel hHS_unit b).2, sub_self] at h0
    have h1 := congr_arg (CFC.sqrt H)⁻¹.toEuclideanLin h0
    rw [map_zero, (inv_toEuclideanLin_cancel (isUnit_cfcSqrt_of_posDef hH) _).1] at h1
    exact (sub_eq_zero.mp h1).symm
  have hrhs : (1 + J).toEuclideanLin
      ((1 - J).toEuclideanLin ((1 - J ^ 2)⁻¹.toEuclideanLin q)) = q := by
    have hcomp : (1 + J).toEuclideanLin
        ((1 - J).toEuclideanLin ((1 - J ^ 2)⁻¹.toEuclideanLin q)) =
        (1 - J ^ 2).toEuclideanLin ((1 - J ^ 2)⁻¹.toEuclideanLin q) := by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
        one_add_mul_one_sub]
    rw [hcomp, (inv_toEuclideanLin_cancel hA.isUnit q).2]
  have heq := congr_arg (1 + J)⁻¹.toEuclideanLin (hlhs.trans hrhs.symm)
  simpa only [(inv_toEuclideanLin_cancel h1J_unit _).1] using heq

private lemma energyNorm_sub_one_sub_precondSkew_eq {H S : Matrix I I ℝ} (hH : H.PosDef)
    (hS : S = -Sᵀ) (b w : EuclideanSpace ℝ I) :
    let R := CFC.sqrt H
    let A := 1 - symmetrizedSkew H S ^ 2
    let q := R.toEuclideanLin (precondRhs H b)
    H.energyNorm ((H + S)⁻¹.toEuclideanLin b - (1 - precondSkew H S).toEuclideanLin w) =
      A.energyNorm (A⁻¹.toEuclideanLin q - R.toEuclideanLin w) := by
  intro R A q
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hH)
  have hR_gram : Rᴴ * R = H := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  have hinter : R * (1 - precondSkew H S) = (1 - symmetrizedSkew H S) * R := by
    dsimp only [R]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      ← cfcSqrt_mul_precondSkew_mul_inv hH S, Matrix.mul_assoc, nonsing_inv_mul R hdetR,
      Matrix.mul_one]
  rw [Matrix.energyNorm_conjTranspose_mul_self hR_gram.symm, map_sub,
    cfcSqrt_exact_sol_eq hH hS b]
  have hRw : R.toEuclideanLin ((1 - precondSkew H S).toEuclideanLin w) =
      (1 - symmetrizedSkew H S).toEuclideanLin (R.toEuclideanLin w) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hinter]
  rw [hRw, ← map_sub, ← Matrix.energyNorm_conjTranspose_mul_self
    (one_sub_sq_gram_symmetrizedSkew H hS)]

/-- **Even-subsequence $H$-energy norm minimization** (`[Wid78]`, `[Eise83]`, `[SzyWid93]`): over
$\mathbb{R}$ ($H > 0$, $S = -S^T$), the $2k$-th Widlund iterate minimizes $\|x_* - z\|_H$ over
$z \in (I - K)\mathcal{K}_{2k}(K, \hat{b})$ where $x_* = (H + S)^{-1} b$. -/
theorem isLeast_energyNorm_widlundIterate_two_mul {H S : Matrix I I ℝ} (hH : H.PosDef)
    (hS : S = -Sᵀ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := (H + S)⁻¹.toEuclideanLin b
    IsLeast
      { t : ℝ | ∃ z ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
          (precondRhs H b) (2 * k)).map (1 - precondSkew H S).toEuclideanLin,
        t = H.energyNorm (x_star - z) }
      (H.energyNorm (x_star - widlundIterate H S b (2 * k))) := by
  intro x_star
  let R := CFC.sqrt H
  let J := symmetrizedSkew H S
  let q := R.toEuclideanLin (precondRhs H b)
  let A := 1 - J ^ 2
  let y_cg := A.cgIterate q 0 k
  let y_star := A⁻¹.toEuclideanLin q
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hJt : Jᵀ = -J := by
    rw [← real_conjTranspose_eq_transpose]; exact conjTranspose_symmetrizedSkew H hS'
  have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hH
  have hA : A.PosDef := posDef_one_sub_sq_symmetrizedSkew H hS
  have h1J_gram : A = (1 - J)ᴴ * (1 - J) := one_sub_sq_gram_symmetrizedSkew H hS
  have hy_mem : y_cg ∈ Module.End.krylovSubspace (1 - J ^ 2).toEuclideanLin q k := by
    have hm := A.cgIterate_sub_mem_krylovSubspace hA q 0 k
    rwa [sub_zero, map_zero, sub_zero] at hm
  refine ⟨?_, ?_⟩
  · refine ⟨widlundIterate H S b (2 * k), ?_, rfl⟩
    rw [widlundIterate_two_mul_eq_cgIterate hH hS b k]
    refine Submodule.mem_map_of_mem ?_
    rw [← map_inv_cfcSqrt_krylovSubspace hH (precondRhs H b) (2 * k)]
    exact Submodule.mem_map_of_mem (krylovSubspace_sq_le_two_mul J q k hy_mem)
  · rintro _ ⟨z, hz, rfl⟩
    rcases Submodule.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [widlundIterate_two_mul_eq_cgIterate hH hS b k,
      energyNorm_sub_one_sub_precondSkew_eq hH hS b (R⁻¹.toEuclideanLin y_cg),
      (inv_toEuclideanLin_cancel hR_unit y_cg).2,
      energyNorm_sub_one_sub_precondSkew_eq hH hS b w]
    obtain ⟨ve, hve, vo, hvo, hv_eq⟩ :=
      exists_even_odd_split_krylov_two_mul J q k
        (cfcSqrt_mem_krylovSubspace_symmetrizedSkew hH hw)
    have hve_sub : ve - 0 ∈ Module.End.krylovSubspace A.toEuclideanLin
        (q - A.toEuclideanLin 0) k := by rw [sub_zero, map_zero, sub_zero]; exact hve
    have hcg_le : A.energyNorm (y_cg - y_star) ≤ A.energyNorm (ve - y_star) :=
      ((A.existsUnique_cgIterate_orthog hA q 0 k).2 y_cg
        (A.cgIterate_sub_mem_krylovSubspace hA q 0 k)).1.mpr
          (fun _ hu ↦ A.cgIterate_orthog hA q 0 k hu) ve hve_sub
    change A.energyNorm (y_star - y_cg) ≤ A.energyNorm (y_star - R.toEuclideanLin w)
    rw [← A.energyNorm_neg (y_star - y_cg), neg_sub]
    refine hcg_le.trans ?_
    rw [← A.energyNorm_neg (ve - y_star), neg_sub]
    have horth_A :
        ⟪(1 - J).toEuclideanLin (y_star - ve), (1 - J).toEuclideanLin (-vo)⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
      have hcomp : (1 - J)ᴴ.toEuclideanLin ((1 - J).toEuclideanLin (y_star - ve)) =
          q - A.toEuclideanLin ve := by
        have hm : (1 - J)ᴴ.toEuclideanLin ((1 - J).toEuclideanLin (y_star - ve)) =
            A.toEuclideanLin (y_star - ve) := by
          simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, h1J_gram.symm]
        rw [hm, map_sub, (inv_toEuclideanLin_cancel hA.isUnit q).2]
      rw [hcomp, real_inner_comm, inner_neg_left]
      have hres_even : q - A.toEuclideanLin ve ∈ evenKrylovSpan J q :=
        Submodule.sub_mem _ (self_mem_evenKrylovSpan J q)
          (one_sub_sq_mem_evenKrylovSpan (krylovSubspace_sq_le_evenKrylovSpan J q k hve))
      rw [odd_even_krylov_orthog hJt q hvo hres_even, neg_zero]
    have hpyth : A.energyNorm (y_star - R.toEuclideanLin w) ^ 2 =
        A.energyNorm (y_star - ve) ^ 2 + A.energyNorm (-vo) ^ 2 := by
      rw [hv_eq, show y_star - (ve + vo) = (y_star - ve) + (-vo) by abel,
        Matrix.energyNorm_conjTranspose_mul_self h1J_gram,
        Matrix.energyNorm_conjTranspose_mul_self h1J_gram,
        Matrix.energyNorm_conjTranspose_mul_self h1J_gram, map_add, sq, sq, sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_A]
    rw [← Real.sqrt_sq (A.energyNorm_nonneg (y_star - ve)),
      ← Real.sqrt_sq (A.energyNorm_nonneg (y_star - R.toEuclideanLin w))]
    exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- **Odd-subsequence $H$-energy norm minimization** (`[Eise83]`, `[SzyWid93]`): over $\mathbb{R}$
($H > 0$, $S = -S^T$), the $(2k + 1)$-st Widlund iterate minimizes $\|x_* - (x_1^W + z)\|_H$ over
$z \in (I - K)\mathcal{K}_{2k}(K, \hat{b} - (I + K) x_1^W)$. -/
theorem isLeast_energyNorm_widlundIterate_two_mul_add_one {H S : Matrix I I ℝ} (hH : H.PosDef)
    (hS : S = -Sᵀ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := (H + S)⁻¹.toEuclideanLin b
    let x₁ := widlundIterate H S b 1
    IsLeast
      { t : ℝ | ∃ z ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
          (precondRhs H b - (1 + precondSkew H S).toEuclideanLin x₁) (2 * k)).map
            (1 - precondSkew H S).toEuclideanLin,
        t = H.energyNorm (x_star - (x₁ + z)) }
      (H.energyNorm (x_star - widlundIterate H S b (2 * k + 1))) := by
  intro x_star x₁
  let r₁ := b - (H + S).toEuclideanLin x₁
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hHS_unit : IsUnit (H + S) := isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS'
  have hr₁_hat : precondRhs H r₁ = precondRhs H b - (1 + precondSkew H S).toEuclideanLin x₁ := by
    dsimp only [r₁]; rw [precondRhs_def, precondRhs_def, map_sub]; congr 1
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      inv_mul_add_eq_one_add_precondSkew hH.isUnit S]
  have hr₁_star : (H + S)⁻¹.toEuclideanLin r₁ = x_star - x₁ := by
    dsimp only [r₁, x_star]; rw [map_sub, (inv_toEuclideanLin_cancel hHS_unit x₁).1]
  have hleast := isLeast_energyNorm_widlundIterate_two_mul hH hS r₁ k
  dsimp only at hleast; rw [hr₁_hat, hr₁_star] at hleast
  have hset :
      { t : ℝ | ∃ z ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
          (precondRhs H b - (1 + precondSkew H S).toEuclideanLin x₁) (2 * k)).map
            (1 - precondSkew H S).toEuclideanLin,
        t = H.energyNorm (x_star - (x₁ + z)) } =
      { t : ℝ | ∃ z ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
          (precondRhs H b - (1 + precondSkew H S).toEuclideanLin x₁) (2 * k)).map
            (1 - precondSkew H S).toEuclideanLin,
        t = H.energyNorm (x_star - x₁ - z) } := by
    ext t; constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, by congr 1; abel⟩
  rw [hset, widlundIterate_two_mul_add_one hH hS b k,
    show x_star - (x₁ + widlundIterate H S r₁ (2 * k)) =
      (x_star - x₁) - widlundIterate H S r₁ (2 * k) by abel]
  exact hleast

private lemma l2_opNorm_map_ofReal (M : Matrix I I ℝ) :
    ‖M.map (algebraMap ℝ ℂ)‖ = ‖M‖ := by
  let MC : Matrix I I ℂ := M.map (algebraMap ℝ ℂ)
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun w ↦ ?_
    let wre : EuclideanSpace ℝ I := WithLp.toLp 2 fun i ↦ (w.ofLp i).re
    let wim : EuclideanSpace ℝ I := WithLp.toLp 2 fun i ↦ (w.ofLp i).im
    have hw_sq : ‖w‖ ^ 2 = ‖wre‖ ^ 2 + ‖wim‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [wre, wim, sq]
    have hMw : ∀ i : I, (MC.toEuclideanLin w).ofLp i =
        ((M.toEuclideanLin wre).ofLp i : ℂ) + Complex.I * ((M.toEuclideanLin wim).ofLp i : ℂ) :=
      fun i ↦ by
        simp only [MC, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.map_apply,
          wre, wim, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcoe : (algebraMap ℝ ℂ) (M i j) = (M i j : ℂ) := rfl
        rw [hcoe]; conv_lhs => rw [← Complex.re_add_im (w.ofLp j)]
        ring
    have hMCw_sq : ‖MC.toEuclideanLin w‖ ^ 2 =
        ‖M.toEuclideanLin wre‖ ^ 2 + ‖M.toEuclideanLin wim‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hMw i, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Real.norm_eq_abs, sq]
    have hpart : ∀ v : EuclideanSpace ℝ I, ‖M.toEuclideanLin v‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖v‖ ^ 2 :=
      fun v ↦ by
        have h1 : ‖M.toEuclideanLin v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact M.l2_opNorm_mulVec v)
        rwa [mul_pow] at h1
    change ‖MC.toEuclideanLin w‖ ≤ ‖M‖ * ‖w‖
    rw [← Real.sqrt_sq (norm_nonneg (MC.toEuclideanLin w)),
      ← Real.sqrt_sq (mul_nonneg (norm_nonneg M) (norm_nonneg w))]
    refine Real.sqrt_le_sqrt ?_
    rw [hMCw_sq, mul_pow, hw_sq, mul_add]
    exact add_le_add (hpart wre) (hpart wim)
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg MC) fun v ↦ ?_
    let vc : EuclideanSpace ℂ I := WithLp.toLp 2 fun i ↦ (v.ofLp i : ℂ)
    have hvc_norm : ‖vc‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [vc]
    have hMvc_norm : ‖MC.toEuclideanLin vc‖ = ‖M.toEuclideanLin v‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry : (MC.toEuclideanLin vc).ofLp i = ((M.toEuclideanLin v).ofLp i : ℂ) := by
        simp [MC, vc, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
      rw [hentry, Complex.norm_real]
    change ‖M.toEuclideanLin v‖ ≤ ‖MC‖ * ‖v‖
    rw [← hMvc_norm, ← hvc_norm]; exact MC.l2_opNorm_mulVec vc

private lemma spectrum_complexify_precondSkew_eq_symmetrizedSkew {H S : Matrix I I ℝ}
    (hH : H.PosDef) :
    spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((symmetrizedSkew H S).map (algebraMap ℝ ℂ)) := by
  let R := CFC.sqrt H
  let J := symmetrizedSkew H S
  have map_mul_c : ∀ A B : Matrix I I ℝ,
      (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) :=
    fun A B ↦ by ext i j; simp [Matrix.mul_apply]
  have map_one_c : (1 : Matrix I I ℝ).map (algebraMap ℝ ℂ) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hH)
  let RC := R.map (algebraMap ℝ ℂ)
  let RinvC := (R⁻¹).map (algebraMap ℝ ℂ)
  let JC := J.map (algebraMap ℝ ℂ)
  have hR2 : RinvC * RC = 1 := by
    dsimp only [RC, RinvC]; rw [← map_mul_c, nonsing_inv_mul R hdetR, map_one_c]
  have hK : (precondSkew H S).map (algebraMap ℝ ℂ) = RinvC * JC * RC := by
    rw [precondSkew_eq_inv_cfcSqrt_mul_symmetrizedSkew_mul hH S, map_mul_c, map_mul_c]
  rw [hK, show (symmetrizedSkew H S).map (algebraMap ℝ ℂ) = JC from rfl]
  ext μ; simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have hfac : algebraMap ℂ (Matrix I I ℂ) μ - RinvC * JC * RC =
      RinvC * (algebraMap ℂ (Matrix I I ℂ) μ - JC) * RC := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hR2]
  have hdet_one : RinvC.det * RC.det = 1 := by rw [← det_mul, hR2, det_one]
  rw [hfac, det_mul, det_mul, mul_right_comm, hdet_one, one_mul]

/-- **Equivalence between imaginary spectral containment of $K = H^{-1} S$ and operator-norm bound
on $H^{-1/2} S H^{-1/2}$**: over $\mathbb{R}$ ($H > 0$, $S = -S^T$, $\lambda \ge 0$), all complex
eigenvalues of $K$ lie in $i[-\lambda, \lambda]$ if and only if
$\|H^{-1/2} S H^{-1/2}\|_2 \le \lambda$. -/
theorem spectrum_complexify_precondSkew_mem_iff {H S : Matrix I I ℝ} (hH : H.PosDef)
    (hS : S = -Sᵀ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)),
      μ.re = 0 ∧ |μ.im| ≤ lam) ↔ ‖symmetrizedSkew H S‖ ≤ lam := by
  let J := symmetrizedSkew H S
  let JC : Matrix I I ℂ := J.map (algebraMap ℝ ℂ)
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hJt : Jᵀ = -J := by
    rw [← real_conjTranspose_eq_transpose]; exact conjTranspose_symmetrizedSkew H hS'
  have hJC_skew : JC = -JCᴴ := by
    ext i j
    have hij : J i j = -J j i := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hJt j) i
    simp [JC, hij]
  let hB := isHermitian_neg_I_smul_of_skew hJC_skew
  have hnorm_eq : ‖J‖ = ‖hB.eigenvalues‖ := by
    rw [← l2_opNorm_map_ofReal J, ← (show ‖(-Complex.I) • JC‖ = ‖JC‖ by
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]), hB.l2_opNorm_eq_norm_eigenvalues]
  rw [spectrum_complexify_precondSkew_eq_symmetrizedSkew hH,
    show (symmetrizedSkew H S).map (algebraMap ℝ ℂ) = JC from rfl,
    spectrum_eq_range_I_mul_of_skew hJC_skew, hnorm_eq, pi_norm_le_iff_of_nonneg hlam]
  constructor
  · intro h i
    simpa [Real.norm_eq_abs] using
      (h (Complex.I * (hB.eigenvalues i : ℂ)) (Set.mem_range_self i)).2
  · intro h μ hμ
    rcases Set.mem_range.mp hμ with ⟨i, rfl⟩
    exact ⟨by simp, by simpa [Real.norm_eq_abs] using h i⟩

private lemma eigenvalues_one_sub_sq_mem_Icc {J : Matrix I I ℝ} (hJt : Jᵀ = -J) {lam : ℝ}
    (hJ_norm : ‖J‖ ≤ lam) (hA : (1 - J ^ 2).PosDef) (i : I) :
    hA.isHermitian.eigenvalues i ∈ Set.Icc 1 (1 + lam ^ 2) := by
  let u : EuclideanSpace ℝ I := hA.isHermitian.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 i
  have heig_vec : (1 - J ^ 2).toEuclideanLin u = hA.isHermitian.eigenvalues i • u := by
    apply WithLp.ofLp_injective 2
    simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul, u] using
      hA.isHermitian.mulVec_eigenvectorBasis i
  have hray : hA.isHermitian.eigenvalues i = 1 + ‖J.toEuclideanLin u‖ ^ 2 := by
    have h1 : ⟪u, (1 - J ^ 2).toEuclideanLin u⟫_ℝ = hA.isHermitian.eigenvalues i := by
      rw [heig_vec, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have h2 : ⟪u, (1 - J ^ 2).toEuclideanLin u⟫_ℝ = 1 + ‖J.toEuclideanLin u‖ ^ 2 := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, inner_sub_right,
        real_inner_self_eq_norm_sq, hu_norm, one_pow, sq (J : Matrix I I ℝ)]
      have hsq : ⟪u, (J * J).toEuclideanLin u⟫_ℝ = -‖J.toEuclideanLin u‖ ^ 2 := by
        have hmul : (J * J).toEuclideanLin u = J.toEuclideanLin (J.toEuclideanLin u) := by
          simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
        rw [hmul, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
          real_conjTranspose_eq_transpose, hJt, map_neg, LinearMap.neg_apply, inner_neg_left,
          real_inner_self_eq_norm_sq]
      rw [hsq, sub_neg_eq_add]
    exact h1.symm.trans h2
  rw [hray]
  have hJu : ‖J.toEuclideanLin u‖ ≤ lam := by
    calc ‖J.toEuclideanLin u‖ ≤ ‖J‖ * ‖u‖ := J.l2_opNorm_mulVec u
      _ = ‖J‖ := by rw [hu_norm, mul_one]
      _ ≤ lam := hJ_norm
  have hsq : ‖J.toEuclideanLin u‖ ^ 2 ≤ lam ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg ((norm_nonneg _).trans hJu)]; exact hJu)
  exact ⟨by linarith [sq_nonneg ‖J.toEuclideanLin u‖], by linarith⟩

/-- **Even-subsequence Chebyshev error bound** (Eisenstat; Szyld--Widlund): over
$\mathbb{R}$ ($H > 0$, $S = -S^T$, $\lambda \ge 0$), if all complex eigenvalues of $K = H^{-1} S$
satisfy $|\mathrm{Im}(\mu)| \le \lambda$, then for $x_* = (H + S)^{-1} b$,
$$\|x_* - x_{2k}^W\|_H \le
2 \left(\frac{\sqrt{1 + \lambda^2} - 1}{\sqrt{1 + \lambda^2} + 1}\right)^k \|x_*\|_H.$$ -/
theorem energyNorm_widlundIterate_two_mul_le_chebyshev {H S : Matrix I I ℝ} (hH : H.PosDef)
    (hS : S = -Sᵀ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hspec : ∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)), |μ.im| ≤ lam)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := (H + S)⁻¹.toEuclideanLin b
    H.energyNorm (x_star - widlundIterate H S b (2 * k)) ≤
      2 * ((Real.sqrt (1 + lam ^ 2) - 1) / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k *
        H.energyNorm x_star := by
  intro x_star
  let R := CFC.sqrt H
  let J := symmetrizedSkew H S
  let q := R.toEuclideanLin (precondRhs H b)
  let A := 1 - J ^ 2
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hJt : Jᵀ = -J := by
    rw [← real_conjTranspose_eq_transpose]; exact conjTranspose_symmetrizedSkew H hS'
  have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hH
  have hA : A.PosDef := posDef_one_sub_sq_symmetrizedSkew H hS
  have hspec_full : ∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)),
      μ.re = 0 ∧ |μ.im| ≤ lam := by
    intro μ hμ; have hmem := hμ
    rw [spectrum_complexify_precondSkew_eq_symmetrizedSkew hH] at hmem
    have hJC_skew : (J.map (algebraMap ℝ ℂ)) = -(J.map (algebraMap ℝ ℂ))ᴴ := by
      ext i j
      have hij : J i j = -J j i := by
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hJt j) i
      simp [hij]
    rw [spectrum_eq_range_I_mul_of_skew hJC_skew] at hmem
    rcases hmem with ⟨i, rfl⟩; exact ⟨by simp, hspec _ hμ⟩
  have hJ_norm : ‖J‖ ≤ lam := (spectrum_complexify_precondSkew_mem_iff hH hS hlam).mp hspec_full
  have hcg := A.energyNorm_cgIterate_sub_le_chebyshev hA zero_lt_one
    (le_add_of_nonneg_right (sq_nonneg lam))
    (eigenvalues_one_sub_sq_mem_Icc hJt hJ_norm hA) q 0 k
  dsimp only at hcg; rw [div_one, zero_sub, A.energyNorm_neg] at hcg
  have hlhs_eq : H.energyNorm (x_star - widlundIterate H S b (2 * k)) =
      A.energyNorm (A.cgIterate q 0 k - A⁻¹.toEuclideanLin q) := by
    rw [widlundIterate_two_mul_eq_cgIterate hH hS b k,
      energyNorm_sub_one_sub_precondSkew_eq hH hS b (R⁻¹.toEuclideanLin (A.cgIterate q 0 k)),
      (inv_toEuclideanLin_cancel hR_unit (A.cgIterate q 0 k)).2,
      ← A.energyNorm_neg (A.cgIterate q 0 k - A⁻¹.toEuclideanLin q), neg_sub]
  have hrhs_eq : H.energyNorm x_star = A.energyNorm (A⁻¹.toEuclideanLin q) := by
    simpa using energyNorm_sub_one_sub_precondSkew_eq hH hS b 0
  rw [hlhs_eq, hrhs_eq]; exact hcg

/-- **Odd-subsequence Chebyshev error bound** (Eisenstat; Szyld--Widlund): over
$\mathbb{R}$ ($H > 0$, $S = -S^T$, $\lambda \ge 0$), if all complex eigenvalues of $K = H^{-1} S$
satisfy $|\mathrm{Im}(\mu)| \le \lambda$, then for $x_* = (H + S)^{-1} b$,
$$\|x_* - x_{2k+1}^W\|_H \le
2 \left(\frac{\sqrt{1 + \lambda^2} - 1}{\sqrt{1 + \lambda^2} + 1}\right)^k \|x_* - x_1^W\|_H.$$ -/
theorem energyNorm_widlundIterate_two_mul_add_one_le_chebyshev {H S : Matrix I I ℝ}
    (hH : H.PosDef) (hS : S = -Sᵀ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hspec : ∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)), |μ.im| ≤ lam)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := (H + S)⁻¹.toEuclideanLin b
    H.energyNorm (x_star - widlundIterate H S b (2 * k + 1)) ≤
      2 * ((Real.sqrt (1 + lam ^ 2) - 1) / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k *
        H.energyNorm (x_star - widlundIterate H S b 1) := by
  intro x_star
  let x₁ := widlundIterate H S b 1
  let r₁ := b - (H + S).toEuclideanLin x₁
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  have hHS_unit : IsUnit (H + S) := isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS'
  have hr₁_star : (H + S)⁻¹.toEuclideanLin r₁ = x_star - x₁ := by
    dsimp only [r₁, x_star]; rw [map_sub, (inv_toEuclideanLin_cancel hHS_unit x₁).1]
  have hbd := energyNorm_widlundIterate_two_mul_le_chebyshev hH hS hlam hspec r₁ k
  dsimp only at hbd; rw [hr₁_star] at hbd
  rw [widlundIterate_two_mul_add_one hH hS b k,
    show x_star - (x₁ + widlundIterate H S r₁ (2 * k)) =
      (x_star - x₁) - widlundIterate H S r₁ (2 * k) by abel]
  exact hbd

end RealWidlund

/-! ### 3. Real `Fin 2` non-vacuity witness and complex `Fin 3` counterexample -/

section WitnessesAndCounterexample

/-- Real `Fin 2` witness with $H \ne I_2$ and $S = -S^T \ne 0$ jointly instantiating the real
Widlund hypotheses, non-stationary start $x_0^W \ne x_*$, exact 2-step termination, and Chebyshev
bound. -/
theorem exists_real_widlund_witness_fin_two :
    ∃ (H S : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      H.PosDef ∧ H ≠ 1 ∧ S = -Sᵀ ∧ S ≠ 0 ∧ 0 < lam ∧
        (∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)), μ.re = 0 ∧ |μ.im| ≤ lam) ∧
        widlundIterate H S b 0 ≠ (H + S)⁻¹.toEuclideanLin b ∧
        widlundIterate H S b 2 = (H + S)⁻¹.toEuclideanLin b := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![-2, 0]]
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH_ne : H ≠ 1 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [H] at h00
  have hS : S = -Sᵀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_ne : S ≠ 0 := fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [S] at h01
  have hS' : S = -Sᴴ := by rwa [real_conjTranspose_eq_transpose]
  let lam : ℝ := ‖symmetrizedSkew H S‖ + 1
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hspec : ∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)),
      μ.re = 0 ∧ |μ.im| ≤ lam :=
    (spectrum_complexify_precondSkew_mem_iff hH hS hlam_pos.le).mpr
      (by dsimp only [lam]; linarith)
  have hne0 : widlundIterate H S b 0 ≠ (H + S)⁻¹.toEuclideanLin b := by
    rw [widlundIterate_zero]; intro h0
    have hb0 : b = 0 := by
      have hHS := isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS'
      have h1 := congr_arg (H + S).toEuclideanLin h0.symm
      rwa [(inv_toEuclideanLin_cancel hHS b).2, map_zero] at h1
    have h00 := congr_fun (congr_arg WithLp.ofLp hb0) 0
    simp [b, EuclideanSpace.single] at h00
  exact ⟨H, S, b, lam, hH, hH_ne, hS, hS_ne, hlam_pos, hspec, hne0,
    widlundIterate_eq_of_card_le hH hS' b (by simp)⟩

/-- **Complex `Fin 3` counterexample for Widlund's even optimality and Chebyshev bound**: there
exist $H = I_3 > 0$, $S = \mathrm{diag}(-10i, -4i, 4i) = -S^*$, $\lambda = 10 > 0$, and
$b = (H + S) x \in \mathbb{C}^3$ such that $\sigma(K) \subseteq i[-\lambda, \lambda]$, yet at
$2k = 2$ ($k = 1$) both the Chebyshev error bound and the minimization identity
$\|x - x_2^W\|_H = \min_{z \in (I - K)\mathcal{K}_2(K, \hat{b})} \|x - z\|_H$ fail. -/
theorem exists_complex_widlund_counterexample_fin_three :
    ∃ (H S : Matrix (Fin 3) (Fin 3) ℂ) (b x : EuclideanSpace ℂ (Fin 3)) (lam : ℝ),
      H.PosDef ∧ S = -Sᴴ ∧ 0 < lam ∧
        (H + S)⁻¹.toEuclideanLin b = x ∧
        (∀ μ ∈ spectrum ℂ (precondSkew H S), μ.re = 0 ∧ |μ.im| ≤ lam) ∧
        H.energyNorm (x - widlundIterate H S b 2) >
          2 * ((Real.sqrt (1 + lam ^ 2) - 1) / (Real.sqrt (1 + lam ^ 2) + 1)) ^ 1 *
            H.energyNorm x ∧
        ¬ IsLeast
            { t : ℝ | ∃ z ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
                (precondRhs H b) 2).map (1 - precondSkew H S).toEuclideanLin,
              t = H.energyNorm (x - z) }
            (H.energyNorm (x - widlundIterate H S b 2)) := by
  let H : Matrix (Fin 3) (Fin 3) ℂ := 1
  let S : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal ![-10 * Complex.I, -4 * Complex.I, 4 * Complex.I]
  let x : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 2, 1]
  let b : EuclideanSpace ℂ (Fin 3) := (H + S).toEuclideanLin x
  let lam : ℝ := 10
  have hH : H.PosDef := Matrix.PosDef.one
  have hS : S = -Sᴴ := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hHS : IsUnit (H + S) := isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS
  have hx_sol : (H + S)⁻¹.toEuclideanLin b = x := (inv_toEuclideanLin_cancel hHS x).1
  have hspec : ∀ μ ∈ spectrum ℂ (precondSkew H S), μ.re = 0 ∧ |μ.im| ≤ lam := by
    rw [show precondSkew H S = S from precondSkew_one_left S]
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hμ
    have hsub : algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ - S =
        Matrix.diagonal fun i : Fin 3 ↦
          μ - ![-10 * Complex.I, -4 * Complex.I, 4 * Complex.I] i := by
      ext i j; by_cases hij : i = j <;> simp [S, Algebra.algebraMap_eq_smul_one, hij]
    rw [hsub, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hμ
    push Not at hμ; rcases hμ with ⟨i, -, hi⟩
    have hμ_eq := sub_eq_zero.mp hi
    fin_cases i <;> simp [hμ_eq, lam] <;> norm_num
  let y₀ : ℂ := ⟨7266018077 / 12832356805, -5636056944 / 12832356805⟩
  let y₁ : ℂ := ⟨-769980473 / 12832356805, -779624454 / 12832356805⟩
  let v₀ : EuclideanSpace ℂ (Fin 3) := b
  let v₁ : EuclideanSpace ℂ (Fin 3) := S.toEuclideanLin b
  let x₂ : EuclideanSpace ℂ (Fin 3) := y₀ • v₀ + y₁ • v₁
  have hx₂_eq : widlundIterate H S b 2 = x₂ := by
    symm; refine (eq_widlundIterate_iff hH hS b 2).mpr ⟨?_, ?_⟩
    · rw [show precondSkew H S = S from precondSkew_one_left S,
        show precondRhs H b = b from precondRhs_one b]
      have hv₀_mem : v₀ ∈ Module.End.krylovSubspace S.toEuclideanLin b 2 := by
        simpa [v₀] using Module.End.pow_apply_mem_krylovSubspace S.toEuclideanLin b
          (show 0 < 2 by omega)
      have hv₁_mem : v₁ ∈ Module.End.krylovSubspace S.toEuclideanLin b 2 := by
        simpa [v₁] using Module.End.pow_apply_mem_krylovSubspace S.toEuclideanLin b
          (show 1 < 2 by omega)
      exact Submodule.add_mem _ (Submodule.smul_mem _ y₀ hv₀_mem)
        (Submodule.smul_mem _ y₁ hv₁_mem)
    · rw [show precondSkew H S = S from precondSkew_one_left S,
        show precondRhs H b = b from precondRhs_one b, Module.End.krylovSubspace_def]
      intro w hw
      refine Submodule.span_induction (p := fun u _ ↦ ⟪u, b - (H + S).toEuclideanLin x₂⟫_ℂ = 0)
        ?_ (by simp)
        (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hw
      rintro _ ⟨j, hj, rfl⟩; dsimp only at hj ⊢; simp only [Set.mem_Iio] at hj
      interval_cases j
      · simp only [pow_zero, one_apply_eq_self, PiLp.inner_apply, Fin.sum_univ_three]
        apply Complex.ext <;>
          simp [H, S, x, b, v₀, v₁, x₂, y₀, y₁, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
            Fin.sum_univ_three] <;> norm_num
      · simp only [pow_one, PiLp.inner_apply, Fin.sum_univ_three]
        apply Complex.ext <;>
          simp [H, S, x, b, v₀, v₁, x₂, y₀, y₁, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
            Fin.sum_univ_three] <;> norm_num
  have hx_norm_sq : ‖x‖ ^ 2 = 6 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]; simp [x]; norm_num
  have herr_norm_sq : ‖x - x₂‖ ^ 2 = 399914210304 / 12832356805 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    have hnorm_c : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, hnorm_c]
    simp [H, S, x, b, v₀, v₁, x₂, y₀, y₁, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hgt_two : 2 * ‖x‖ < ‖x - x₂‖ := by
    have hsq_lt : (2 * ‖x‖) ^ 2 < ‖x - x₂‖ ^ 2 := by
      rw [mul_pow, hx_norm_sq, herr_norm_sq]; norm_num
    nlinarith [norm_nonneg x, norm_nonneg (x - x₂)]
  have hfac_lt_one : (Real.sqrt (1 + lam ^ 2) - 1) / (Real.sqrt (1 + lam ^ 2) + 1) < 1 := by
    have hpos : 0 < Real.sqrt (1 + lam ^ 2) + 1 := by positivity
    rw [div_lt_one hpos]; linarith
  have hcheb_fail : H.energyNorm (x - widlundIterate H S b 2) >
      2 * ((Real.sqrt (1 + lam ^ 2) - 1) / (Real.sqrt (1 + lam ^ 2) + 1)) ^ 1 *
        H.energyNorm x := by
    rw [hx₂_eq, show H.energyNorm (x - x₂) = ‖x - x₂‖ from Matrix.energyNorm_one _,
      show H.energyNorm x = ‖x‖ from Matrix.energyNorm_one _, pow_one]
    exact lt_of_le_of_lt (by nlinarith [norm_nonneg x]) hgt_two
  have hmin_fail : ¬ IsLeast
      { t : ℝ | ∃ z ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
          (precondRhs H b) 2).map (1 - precondSkew H S).toEuclideanLin,
        t = H.energyNorm (x - z) }
      (H.energyNorm (x - widlundIterate H S b 2)) := by
    intro hleast
    have hle := hleast.2 ⟨0, Submodule.zero_mem _, by rw [sub_zero]⟩
    rw [hx₂_eq, show H.energyNorm (x - x₂) = ‖x - x₂‖ from Matrix.energyNorm_one _,
      show H.energyNorm x = ‖x‖ from Matrix.energyNorm_one _] at hle
    linarith [norm_nonneg x, hgt_two]
  exact ⟨H, S, b, x, lam, hH, hS, by norm_num [lam], hx_sol, hspec, hcheb_fail, hmin_fail⟩

end WitnessesAndCounterexample

end Papers.arxiv_2111_05616
