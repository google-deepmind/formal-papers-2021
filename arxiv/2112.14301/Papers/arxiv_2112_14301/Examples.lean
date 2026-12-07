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

public import Papers.arxiv_2112_14301.MainTheorem

import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Illustrative Examples and Non-Self-Adjoint Counterexample for RC-Ensembles

This module formalizes Examples 3.9, 3.10, 3.11, and 3.12 of Wei Miao, Gong Cheng, and
Jr-Shin Li, *On Uniform Ensemble Controllability of Diagonalizable Linear Ensemble Systems*
(`arXiv:2112.14301`, Section 3):

1. **Purely real diagonal RR-ensembles (Example 3.9)**: when $l = 0$, the drift $A(\beta) =
   \mathrm{diag}(\lambda_1(\beta), \dots, \lambda_r(\beta))$ is symmetric ($A^* = A$),
   so `IsAdjointInvariantReachableSpan` holds automatically and uniform ensemble controllability
   reduces to controllability of the induced subensemble on each spectral fiber $\gamma^{-1}(\eta)$.
2. **Purely imaginary RC-ensembles (Example 3.10)**: when $r = 0$ and $\alpha_j = 0$, the drift
   $A(\beta) = \mathrm{diag}(G_1(\beta), \dots, G_l(\beta))$ with
   $G_j(\beta) = \begin{bsmallmatrix} 0 & -\omega_j(\beta) \\ \omega_j(\beta) & 0
   \end{bsmallmatrix}$ is skew-symmetric ($A^* = -A$), so `IsAdjointInvariantReachableSpan`
   holds unconditionally.
3. **Two-dimensional RC-ensemble with $C_3$ input symmetry (Example 3.11)**: for
   $A(\beta) = \begin{bsmallmatrix} \sqrt{3} & -3 \\ 3 & \sqrt{3} \end{bsmallmatrix} \phi(\beta)$
   and $B(\beta) = \begin{bsmallmatrix} 1 & -1/2 & -1/2 \\ 0 & -\sqrt{3}/2 & \sqrt{3}/2
   \end{bsmallmatrix} \psi(\beta)$, the cyclic identities $A^* b_1 = A b_2$, $A^* b_2 = A b_3$,
   and $A^* b_3 = A b_1$ imply `IsAdjointInvariantReachableSpan`, yielding a concrete uniformly
   ensemble controllable system on $[0, 1]$ for $\phi(\beta) = \beta$ and $\psi(\beta) = 1$.
4. **Non-self-adjoint counterexample to localizability sufficiency (Example 3.12)**: on
   $K = [0, 1]$, the rotation ensemble $\dot{x} = R(2\pi\beta) x + u$ has complexified reachable
   span inside the disc algebra $\mathcal{A} = \mathrm{alg}_{\mathbb{C}}\{e^{2\pi i \beta}\}$,
   for which $e^{-2\pi i \beta}$ is localizable modulo $\mathcal{A}$ yet lies at uniform
   distance $\ge 1$ from $\overline{\mathcal{A}}$, proving that the ensemble is not uniformly
   ensemble controllable.

## Main declarations

* `Papers.arxiv_2112_14301.isAdjointInvariantReachableSpan_rr`,
  `Papers.arxiv_2112_14301.uniformlyEnsembleControllable_rr_iff`.
* `Papers.arxiv_2112_14301.isAdjointInvariantReachableSpan_purelyImaginary_rc`,
  `Papers.arxiv_2112_14301.uniformlyEnsembleControllable_purelyImaginary_rc_iff`.
* `Papers.arxiv_2112_14301.example311Drift`, `Papers.arxiv_2112_14301.example311Input`,
  `Papers.arxiv_2112_14301.isAdjointInvariantReachableSpan_example311`,
  `Papers.arxiv_2112_14301.uniformlyEnsembleControllable_example311_iff`,
  `Papers.arxiv_2112_14301.uniformlyEnsembleControllable_example311_unitInterval`.
* `Papers.arxiv_2112_14301.example312Drift`, `Papers.arxiv_2112_14301.example312Input`,
  `Papers.arxiv_2112_14301.equivMod_unitIntervalDiscExpSubalgebra_zero_one`,
  `Papers.arxiv_2112_14301.equivClassMod_unitIntervalDiscExpSubalgebra_eq_singleton_of_mem_Ioo`,
  `Papers.arxiv_2112_14301.example312_star_exp_localizable_and_notMem_closure`,
  `Papers.arxiv_2112_14301.not_isUniformlyEnsembleControllable_example312`.

## Source correspondence

Corresponds to `SICON_UEC_complex_eigenvalues.tex`
(`arXiv:2112.14301`, Section 3):
* Example 3.9: `isAdjointInvariantReachableSpan_rr`, `uniformlyEnsembleControllable_rr_iff`.
* Example 3.10: `isAdjointInvariantReachableSpan_purelyImaginary_rc`,
  `uniformlyEnsembleControllable_purelyImaginary_rc_iff`.
* Example 3.11: `example311Drift`, `example311Input`, `example311_adjoint_mul_col0`,
  `example311_adjoint_mul_col1`, `example311_adjoint_mul_col2`,
  `isAdjointInvariantReachableSpan_example311`, `uniformlyEnsembleControllable_example311_iff`,
  `uniformlyEnsembleControllable_example311_unitInterval`.
* Example 3.12 (Eq. (3.4)):
  `example312Drift`, `example312Input`, `equivMod_unitIntervalDiscExpSubalgebra_zero_one`,
  `equivClassMod_unitIntervalDiscExpSubalgebra_eq_singleton_of_mem_Ioo`,
  `example312_star_exp_localizable_and_notMem_closure`,
  `not_isUniformlyEnsembleControllable_example312`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14301

open ContinuousMap Dynamics Matrix Set Topology

/-! ### 1. Purely real diagonal RR-ensembles (Example 3.9) -/

section Example39

/-- Explicit preimage fiber formula $\gamma^{-1}(\eta) = \{\beta \in K : \exists j,\,
\lambda_j(\beta) = \eta\}$ for a purely real diagonal RR-ensemble. -/
theorem mem_eigenvalueFiber_rr_iff {K : Type*} [TopologicalSpace K] {r : ℕ}
    {lam : Fin r → C(K, ℝ)} {η : ℂ} {β : K} :
    β ∈ eigenvalueFiber lam Fin.elim0 Fin.elim0 η ↔ ∃ j : Fin r, (lam j β : ℂ) = η := by
  simp [mem_eigenvalueFiber_iff]

/-- For any purely real diagonal RR-ensemble ($l = 0$), the drift satisfies $A^*(\beta) =
A(\beta)^\top = A(\beta)$, so `IsAdjointInvariantReachableSpan` holds unconditionally. -/
theorem isAdjointInvariantReachableSpan_rr {K m : Type*} [TopologicalSpace K] [Fintype m] {r : ℕ}
    (lam : Fin r → C(K, ℝ)) (B : C(K, Matrix (Fin (r + 2 * 0)) m ℝ)) :
    IsAdjointInvariantReachableSpan (realJordanDrift lam Fin.elim0 Fin.elim0) B := by
  intro f hf
  let Af : C(K, Fin (r + 2 * 0) → ℝ) :=
    ContinuousMap.mk (fun β ↦ realJordanDrift lam Fin.elim0 Fin.elim0 β *ᵥ f β)
      (Matrix.continuous_mulVec.comp
        ((realJordanDrift lam Fin.elim0 Fin.elim0).continuous.prodMk f.continuous))
  have heq : transposeDriftMul (realJordanDrift lam Fin.elim0 Fin.elim0) f = Af := by
    ext β i
    have htrans : (realJordanDrift lam Fin.elim0 Fin.elim0 β)ᵀ =
        realJordanDrift lam Fin.elim0 Fin.elim0 β := by
      rw [← realJordanAdjointDrift_apply_eq_transpose, realJordanAdjointDrift_def,
        realJordanDrift_apply, realJordanDrift_apply]
      congr 1
      funext j
      exact Fin.elim0 j
    simp [Af, transposeDriftMul_apply, htrans]
  rw [heq]
  exact mulVec_mem_ensembleReachableSpan (realJordanDrift lam Fin.elim0 Fin.elim0) B hf

/-- **Example 3.9**: under finite-to-one real eigenvalue branches $\lambda_1, \dots, \lambda_r$,
the RR-ensemble is uniformly ensemble controllable on $C(K, \mathbb{R}^r)$ if and only if its
induced subensemble on $\gamma^{-1}(\eta)$ is controllable for every $\eta \in \mathcal{K}$. -/
theorem uniformlyEnsembleControllable_rr_iff
    {K m : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [DecidableEq K] [Fintype m]
    {r : ℕ} {lam : Fin r → C(K, ℝ)} {B : C(K, Matrix (Fin (r + 2 * 0)) m ℝ)}
    (hfin : IsFiniteToOneEigenvalues lam Fin.elim0 Fin.elim0) :
    Dynamics.IsUniformlyEnsembleControllable (realJordanDrift lam Fin.elim0 Fin.elim0) B ↔
      ∀ η ∈ complexSpectrumUnion lam Fin.elim0 Fin.elim0,
        let _ := eigenvalueFiberFintype hfin η
        Matrix.IsControllable (ensembleSubDrift lam Fin.elim0 Fin.elim0 η)
          (ensembleSubInput lam Fin.elim0 Fin.elim0 B η) :=
  uniformlyEnsembleControllable_iff_forall_isControllable_subensemble hfin
    (isAdjointInvariantReachableSpan_rr lam B)

end Example39

/-! ### 2. Purely imaginary RC-ensembles (Example 3.10) -/

section Example310

/-- Explicit preimage fiber formula $\gamma^{-1}(\eta) = \{\beta \in K : \exists j,\,
i\omega_j(\beta) = \eta \text{ or } -i\omega_j(\beta) = \eta\}$ for a purely imaginary
RC-ensemble. -/
theorem mem_eigenvalueFiber_purelyImaginary_rc_iff {K : Type*} [TopologicalSpace K] {l : ℕ}
    {ω : Fin l → C(K, ℝ)} {η : ℂ} {β : K} :
    β ∈ eigenvalueFiber Fin.elim0 0 ω η ↔
      (∃ j : Fin l, Complex.I * ω j β = η) ∨ (∃ j : Fin l, -(Complex.I * ω j β) = η) := by
  simp [mem_eigenvalueFiber_iff, sub_eq_add_neg]

/-- For any purely imaginary RC-ensemble ($r = 0$, $\alpha = 0$), the drift is skew-symmetric
($A^*(\beta) = A(\beta)^\top = -A(\beta)$), so `IsAdjointInvariantReachableSpan` holds
unconditionally. -/
theorem isAdjointInvariantReachableSpan_purelyImaginary_rc {K m : Type*} [TopologicalSpace K]
    [Fintype m] {l : ℕ} (ω : Fin l → C(K, ℝ)) (B : C(K, Matrix (Fin (0 + 2 * l)) m ℝ)) :
    IsAdjointInvariantReachableSpan (realJordanDrift Fin.elim0 0 ω) B := by
  intro f hf
  let Af : C(K, Fin (0 + 2 * l) → ℝ) :=
    ContinuousMap.mk (fun β ↦ realJordanDrift Fin.elim0 0 ω β *ᵥ f β)
      (Matrix.continuous_mulVec.comp
        ((realJordanDrift Fin.elim0 0 ω).continuous.prodMk f.continuous))
  have heq : transposeDriftMul (realJordanDrift Fin.elim0 0 ω) f = -Af := by
    ext β i
    have htrans : (realJordanDrift Fin.elim0 0 ω β)ᵀ = -realJordanDrift Fin.elim0 0 ω β := by
      have hlam : (fun j : Fin 0 ↦ (Fin.elim0 j : C(K, ℝ)) β) = (0 : Fin 0 → ℝ) :=
        funext fun j ↦ Fin.elim0 j
      simp only [realJordanDrift_apply, hlam, Pi.zero_apply, ContinuousMap.zero_apply]
      exact Matrix.transpose_realJordanFin_zero_left _
    simp only [Af, transposeDriftMul_apply, ContinuousMap.coe_mk, ContinuousMap.neg_apply,
      Pi.neg_apply, htrans, Matrix.neg_mulVec]
  rw [heq]
  exact Submodule.neg_mem _
    (mulVec_mem_ensembleReachableSpan (realJordanDrift Fin.elim0 0 ω) B hf)

/-- **Example 3.10**: under finite-to-one purely imaginary eigenvalue branches $\pm i\omega_1,
\dots, \pm i\omega_l$, the RC-ensemble is uniformly ensemble controllable on
$C(K, \mathbb{R}^{2l})$ if and only if its induced subensemble on $\gamma^{-1}(\eta)$ is
controllable for every $\eta \in \mathcal{K}$. -/
theorem uniformlyEnsembleControllable_purelyImaginary_rc_iff
    {K m : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [DecidableEq K] [Fintype m]
    {l : ℕ} {ω : Fin l → C(K, ℝ)} {B : C(K, Matrix (Fin (0 + 2 * l)) m ℝ)}
    (hfin : IsFiniteToOneEigenvalues Fin.elim0 0 ω) :
    Dynamics.IsUniformlyEnsembleControllable (realJordanDrift Fin.elim0 0 ω) B ↔
      ∀ η ∈ complexSpectrumUnion Fin.elim0 0 ω,
        let _ := eigenvalueFiberFintype hfin η
        Matrix.IsControllable (ensembleSubDrift Fin.elim0 0 ω η)
          (ensembleSubInput Fin.elim0 0 ω B η) :=
  uniformlyEnsembleControllable_iff_forall_isControllable_subensemble hfin
    (isAdjointInvariantReachableSpan_purelyImaginary_rc ω B)

end Example310

/-! ### 3. Two-dimensional RC-ensemble with $C_3$ input symmetry (Example 3.11) -/

section Example311

/-- Drift matrix $A(\beta) = \begin{bsmallmatrix} \sqrt{3} & -3 \\ 3 & \sqrt{3} \end{bsmallmatrix}
\phi(\beta)$ of Example 3.11 in real Jordan form ($r = 0$, $l = 1$, $\alpha_1 = \sqrt{3}\phi$,
$\omega_1 = 3\phi$). -/
@[expose] noncomputable def example311Drift {K : Type*} [TopologicalSpace K] (φ : C(K, ℝ)) :
    C(K, Matrix (Fin 2) (Fin 2) ℝ) :=
  realJordanDrift Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ) (fun _ : Fin 1 ↦ (3 : ℝ) • φ)

/-- Definitional expansion of `example311Drift`. -/
theorem example311Drift_def {K : Type*} [TopologicalSpace K] (φ : C(K, ℝ)) :
    example311Drift φ =
      realJordanDrift Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ) (fun _ : Fin 1 ↦ (3 : ℝ) • φ) :=
  rfl

/-- Explicit $2 \times 2$ matrix entries of `example311Drift φ β`. -/
theorem example311Drift_apply {K : Type*} [TopologicalSpace K] (φ : C(K, ℝ)) (β : K) :
    example311Drift φ β =
      Matrix.of ![![Real.sqrt 3 * φ β, -(3 * φ β)], ![3 * φ β, Real.sqrt 3 * φ β]] := by
  have h0 : (Matrix.realJordanIndexEquiv 0 1).symm 0 = Sum.inr (0, 0) := rfl
  have h1 : (Matrix.realJordanIndexEquiv 0 1).symm 1 = Sum.inr (0, 1) := rfl
  rw [example311Drift_def, realJordanDrift_apply, Matrix.realJordanFin_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      h0, h1, Matrix.realJordanSum_inr_inr_same, Matrix.realJordanTwoBlock_zero_zero,
      Matrix.realJordanTwoBlock_zero_one, Matrix.realJordanTwoBlock_one_zero,
      Matrix.realJordanTwoBlock_one_one, ContinuousMap.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Input matrix $B(\beta) = \begin{bsmallmatrix} 1 & -1/2 & -1/2 \\ 0 & -\sqrt{3}/2 &
\sqrt{3}/2 \end{bsmallmatrix} \psi(\beta)$ of Example 3.11. -/
@[expose] noncomputable def example311Input {K : Type*} [TopologicalSpace K] (ψ : C(K, ℝ)) :
    C(K, Matrix (Fin 2) (Fin 3) ℝ) where
  toFun β := Matrix.of
    ![![ψ β, -(1 / 2 : ℝ) * ψ β, -(1 / 2 : ℝ) * ψ β],
      ![0, -(Real.sqrt 3 / 2) * ψ β, (Real.sqrt 3 / 2) * ψ β]]
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      fun_prop

/-- Definitional evaluation of `example311Input`. -/
theorem example311Input_def {K : Type*} [TopologicalSpace K] (ψ : C(K, ℝ)) (β : K) :
    example311Input ψ β = Matrix.of
      ![![ψ β, -(1 / 2 : ℝ) * ψ β, -(1 / 2 : ℝ) * ψ β],
        ![0, -(Real.sqrt 3 / 2) * ψ β, (Real.sqrt 3 / 2) * ψ β]] := rfl

@[simp, grind =]
lemma example311Input_apply {K : Type*} [TopologicalSpace K] (ψ : C(K, ℝ)) (β : K) :
    example311Input ψ β = Matrix.of
      ![![ψ β, -(1 / 2 : ℝ) * ψ β, -(1 / 2 : ℝ) * ψ β],
        ![0, -(Real.sqrt 3 / 2) * ψ β, (Real.sqrt 3 / 2) * ψ β]] := rfl

/-- Cyclic identity $A^* b_1 = A b_2$ in Example 3.11. -/
theorem example311_adjoint_mul_col0 {K : Type*} [TopologicalSpace K] (φ ψ : C(K, ℝ)) :
    transposeDriftMul (example311Drift φ)
        (ensembleKrylovGen (example311Drift φ) (example311Input ψ) 0 (Pi.single 0 1)) =
      ensembleKrylovGen (example311Drift φ) (example311Input ψ) 1 (Pi.single 1 1) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext β i
  fin_cases i
  · simp [transposeDriftMul_apply, ensembleKrylovGen_apply, example311Drift_apply,
      example311Input_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  · simp [transposeDriftMul_apply, ensembleKrylovGen_apply, example311Drift_apply,
      example311Input_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring_nf
    rw [hsq]
    ring

/-- Cyclic identity $A^* b_2 = A b_3$ in Example 3.11. -/
theorem example311_adjoint_mul_col1 {K : Type*} [TopologicalSpace K] (φ ψ : C(K, ℝ)) :
    transposeDriftMul (example311Drift φ)
        (ensembleKrylovGen (example311Drift φ) (example311Input ψ) 0 (Pi.single 1 1)) =
      ensembleKrylovGen (example311Drift φ) (example311Input ψ) 1 (Pi.single 2 1) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext β i
  fin_cases i
  · simp [transposeDriftMul_apply, ensembleKrylovGen_apply, example311Drift_apply,
      example311Input_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  · simp [transposeDriftMul_apply, ensembleKrylovGen_apply, example311Drift_apply,
      example311Input_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring_nf
    rw [hsq]
    ring

/-- Cyclic identity $A^* b_3 = A b_1$ in Example 3.11. -/
theorem example311_adjoint_mul_col2 {K : Type*} [TopologicalSpace K] (φ ψ : C(K, ℝ)) :
    transposeDriftMul (example311Drift φ)
        (ensembleKrylovGen (example311Drift φ) (example311Input ψ) 0 (Pi.single 2 1)) =
      ensembleKrylovGen (example311Drift φ) (example311Input ψ) 1 (Pi.single 0 1) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext β i
  fin_cases i
  · simp [transposeDriftMul_apply, ensembleKrylovGen_apply, example311Drift_apply,
      example311Input_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  · simp [transposeDriftMul_apply, ensembleKrylovGen_apply, example311Drift_apply,
      example311Input_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring_nf
    rw [hsq]
    ring

/-- Because $A(\beta)$ commutes with $A(\beta)^\top$ and $A^* b_j = A b_{\sigma(j)}$ for the
$3$-cycle $\sigma = (1\,2\,3)$, the reachable span $\mathcal{L}$ of Example 3.11 is invariant
under $A^*$ for every $\phi, \psi \in C(K, \mathbb{R})$. -/
theorem isAdjointInvariantReachableSpan_example311 {K : Type*} [TopologicalSpace K]
    (φ ψ : C(K, ℝ)) :
    IsAdjointInvariantReachableSpan (example311Drift φ) (example311Input ψ) := by
  rw [isAdjointInvariantReachableSpan_iff_generators]
  intro k j
  let σ : Fin 3 → Fin 3 := ![1, 2, 0]
  have hstep :
      transposeDriftMul (example311Drift φ)
          (ensembleKrylovGen (example311Drift φ) (example311Input ψ) k (Pi.single j 1)) =
        ensembleKrylovGen (example311Drift φ) (example311Input ψ) (k + 1) (Pi.single (σ j) 1) := by
    have hbase :
        transposeDriftMul (example311Drift φ)
            (ensembleKrylovGen (example311Drift φ) (example311Input ψ) 0 (Pi.single j 1)) =
          ensembleKrylovGen (example311Drift φ) (example311Input ψ) 1 (Pi.single (σ j) 1) := by
      fin_cases j
      · exact example311_adjoint_mul_col0 φ ψ
      · exact example311_adjoint_mul_col1 φ ψ
      · exact example311_adjoint_mul_col2 φ ψ
    ext β i
    have hcomm : Commute ((example311Drift φ β) ^ k) (example311Drift φ β)ᵀ :=
      (Matrix.commute_realJordanFin_transpose _ _ _).pow_left k
    have hbase_β :
        (example311Drift φ β)ᵀ *ᵥ (example311Input ψ β *ᵥ Pi.single j 1) =
          (example311Drift φ β * example311Input ψ β) *ᵥ Pi.single (σ j) 1 := by
      have h := congrFun (congrArg DFunLike.coe hbase) β
      simp only [transposeDriftMul_apply, ensembleKrylovGen_apply, pow_zero, pow_one,
        Matrix.one_mul] at h
      exact h
    have hvec :
        (example311Drift φ β)ᵀ *ᵥ
            ((example311Drift φ β) ^ k *ᵥ (example311Input ψ β *ᵥ Pi.single j 1)) =
          ((example311Drift φ β) ^ (k + 1) * example311Input ψ β) *ᵥ Pi.single (σ j) 1 := by
      calc
        (example311Drift φ β)ᵀ *ᵥ
              ((example311Drift φ β) ^ k *ᵥ (example311Input ψ β *ᵥ Pi.single j 1))
            = ((example311Drift φ β)ᵀ * (example311Drift φ β) ^ k) *ᵥ
                (example311Input ψ β *ᵥ Pi.single j 1) := by rw [Matrix.mulVec_mulVec]
        _ = ((example311Drift φ β) ^ k * (example311Drift φ β)ᵀ) *ᵥ
              (example311Input ψ β *ᵥ Pi.single j 1) := by rw [hcomm.symm.eq]
        _ = (example311Drift φ β) ^ k *ᵥ
              ((example311Drift φ β)ᵀ *ᵥ (example311Input ψ β *ᵥ Pi.single j 1)) := by
              rw [← Matrix.mulVec_mulVec]
        _ = (example311Drift φ β) ^ k *ᵥ
              ((example311Drift φ β * example311Input ψ β) *ᵥ Pi.single (σ j) 1) := by
              rw [hbase_β]
        _ = (example311Drift φ β) ^ k *ᵥ
              (example311Drift φ β *ᵥ (example311Input ψ β *ᵥ Pi.single (σ j) 1)) := by
              rw [← Matrix.mulVec_mulVec]
        _ = ((example311Drift φ β) ^ k * example311Drift φ β) *ᵥ
              (example311Input ψ β *ᵥ Pi.single (σ j) 1) := by rw [Matrix.mulVec_mulVec]
        _ = (example311Drift φ β) ^ (k + 1) *ᵥ
              (example311Input ψ β *ᵥ Pi.single (σ j) 1) := by rw [← pow_succ]
        _ = ((example311Drift φ β) ^ (k + 1) * example311Input ψ β) *ᵥ Pi.single (σ j) 1 := by
              rw [← Matrix.mulVec_mulVec]
    simpa only [transposeDriftMul_apply, ensembleKrylovGen_apply, Matrix.mulVec_mulVec] using
      congrFun hvec i
  rw [hstep]
  exact ensembleKrylovGen_mem_ensembleReachableSpan _ _ (k + 1) _

/-- **Example 3.11**: when $\phi$ is finite-to-one, `(example311Drift φ, example311Input ψ)` is
uniformly ensemble controllable on $C(K, \mathbb{R}^2)$ if and only if its induced subensemble on
$\gamma^{-1}(\eta) = \{\beta \in K : (\sqrt{3} \pm 3i)\phi(\beta) = \eta\}$ is controllable for
every $\eta \in \mathcal{K}$. -/
theorem uniformlyEnsembleControllable_example311_iff
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [DecidableEq K]
    {φ ψ : C(K, ℝ)}
    (hfin : IsFiniteToOneEigenvalues Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
      (fun _ : Fin 1 ↦ (3 : ℝ) • φ)) :
    Dynamics.IsUniformlyEnsembleControllable (example311Drift φ) (example311Input ψ) ↔
      ∀ η ∈ complexSpectrumUnion Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
          (fun _ : Fin 1 ↦ (3 : ℝ) • φ),
        let _ := eigenvalueFiberFintype hfin η
        Matrix.IsControllable
          (ensembleSubDrift Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
            (fun _ : Fin 1 ↦ (3 : ℝ) • φ) η)
          (ensembleSubInput Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
            (fun _ : Fin 1 ↦ (3 : ℝ) • φ) (example311Input ψ) η) :=
  uniformlyEnsembleControllable_iff_forall_isControllable_subensemble hfin
    (isAdjointInvariantReachableSpan_example311 φ ψ)

/-- Concrete UEC witness on $K = [0, 1]$ for Example 3.11 with $\phi(\beta) = \beta$ and
$\psi(\beta) = 1$: every spectral fiber has cardinality $1$ and $B(\beta)$ has full row rank $2$,
so `(example311Drift φ, example311Input 1)` is uniformly ensemble controllable. -/
theorem uniformlyEnsembleControllable_example311_unitInterval :
    Dynamics.IsUniformlyEnsembleControllable
      (example311Drift (ContinuousMap.restrict (Set.Icc (0 : ℝ) 1) (ContinuousMap.id ℝ)))
      (example311Input (1 : C(Set.Icc (0 : ℝ) 1, ℝ))) := by
  let φ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ContinuousMap.restrict (Set.Icc (0 : ℝ) 1) (ContinuousMap.id ℝ)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hfib_sub : ∀ (η : ℂ),
      (eigenvalueFiber Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
        (fun _ : Fin 1 ↦ (3 : ℝ) • φ) η).Subsingleton := by
    intro η β₁ hβ₁ β₂ hβ₂
    have hre : ∀ β ∈ eigenvalueFiber Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
        (fun _ : Fin 1 ↦ (3 : ℝ) • φ) η, Real.sqrt 3 * β.1 = η.re := by
      intro β hβ
      rw [mem_eigenvalueFiber_iff] at hβ
      rcases hβ with ⟨j, _⟩ | ⟨_, hplus⟩ | ⟨_, hminus⟩
      · exact Fin.elim0 j
      · have h := congrArg Complex.re hplus
        simpa [φ] using h
      · have h := congrArg Complex.re hminus
        simpa [φ] using h
    have h1 := hre β₁ hβ₁
    have h2 := hre β₂ hβ₂
    exact Subtype.ext (mul_left_cancel₀ hsqrt_ne (h1.trans h2.symm))
  have hfin : IsFiniteToOneEigenvalues Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
      (fun _ : Fin 1 ↦ (3 : ℝ) • φ) := fun η ↦ (hfib_sub η).finite
  rw [uniformlyEnsembleControllable_example311_iff hfin]
  intro η _
  let _ := eigenvalueFiberFintype hfin η
  have hsub_type : Subsingleton
      (eigenvalueFiber Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
        (fun _ : Fin 1 ↦ (3 : ℝ) • φ) η) :=
    (Set.subsingleton_coe _).mpr (hfib_sub η)
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv _ hBv
  have hex : ∃ p, v p ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨⟨β₀, i₀⟩, hv_ne⟩ := hex
  have hrow0 : ((ensembleSubInput Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
      (fun _ : Fin 1 ↦ (3 : ℝ) • φ) (example311Input (1 : C(Set.Icc (0 : ℝ) 1, ℝ))) η)ᵀ.map
      (algebraMap ℝ ℂ) *ᵥ v) 0 = 0 := congrFun hBv 0
  have hrow1 : ((ensembleSubInput Fin.elim0 (fun _ : Fin 1 ↦ Real.sqrt 3 • φ)
      (fun _ : Fin 1 ↦ (3 : ℝ) • φ) (example311Input (1 : C(Set.Icc (0 : ℝ) 1, ℝ))) η)ᵀ.map
      (algebraMap ℝ ℂ) *ᵥ v) 1 = 0 := congrFun hBv 1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    ensembleSubInput_def, ensembleStackedInput_apply, Fintype.sum_prod_type] at hrow0 hrow1
  rw [Finset.sum_eq_single β₀ (fun β _ hβ ↦ (hβ (Subsingleton.elim β β₀)).elim)
    (fun h ↦ (h (Finset.mem_univ β₀)).elim)] at hrow0 hrow1
  have hv0 : v (β₀, 0) = 0 := by
    simpa [Fin.sum_univ_two, example311Input_apply] using hrow0
  have hv1 : v (β₀, 1) = 0 := by
    simpa [Fin.sum_univ_two, example311Input_apply, hv0] using hrow1
  rcases i₀ with ⟨_ | _ | _, hi⟩
  · exact hv_ne hv0
  · exact hv_ne hv1
  · omega

end Example311

/-! ### 4. Non-self-adjoint counterexample to localizability sufficiency (Example 3.12) -/

section Example312

/-- Drift matrix $A(\beta) = \begin{bsmallmatrix} \cos(2\pi\beta) & -\sin(2\pi\beta) \\
\sin(2\pi\beta) & \cos(2\pi\beta) \end{bsmallmatrix}$ on $K = [0, 1]$ in Example 3.12. -/
@[expose] noncomputable def example312Drift : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ) where
  toFun β := Matrix.realJordanTwoBlock
    (Real.cos (2 * Real.pi * β.1)) (Real.sin (2 * Real.pi * β.1))
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.realJordanTwoBlock_zero_zero,
        Matrix.realJordanTwoBlock_zero_one, Matrix.realJordanTwoBlock_one_zero,
        Matrix.realJordanTwoBlock_one_one] <;>
      fun_prop

/-- Definitional evaluation of `example312Drift`. -/
theorem example312Drift_def (β : Set.Icc (0 : ℝ) 1) :
    example312Drift β =
      Matrix.realJordanTwoBlock (Real.cos (2 * Real.pi * β.1)) (Real.sin (2 * Real.pi * β.1)) :=
  rfl

@[simp, grind =]
lemma example312Drift_apply (β : Set.Icc (0 : ℝ) 1) :
    example312Drift β =
      Matrix.realJordanTwoBlock (Real.cos (2 * Real.pi * β.1)) (Real.sin (2 * Real.pi * β.1)) :=
  rfl

/-- Constant identity input matrix $B(\beta) = I_2$ on $K = [0, 1]$ in Example 3.12. -/
@[expose] def example312Input : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ) :=
  ContinuousMap.const _ 1

/-- Definitional evaluation of `example312Input`. -/
theorem example312Input_def (β : Set.Icc (0 : ℝ) 1) : example312Input β = 1 := rfl

@[simp, grind =]
lemma example312Input_apply (β : Set.Icc (0 : ℝ) 1) : example312Input β = 1 := rfl

/-- The endpoints $0$ and $1$ of $[0, 1]$ are equivalent modulo the disc exponential subalgebra
$\mathcal{A} = \mathrm{alg}_{\mathbb{C}}\{e^{2\pi i \beta}\}$ since $e^{2\pi i \cdot 0} = 1 =
e^{2\pi i \cdot 1}$. -/
theorem equivMod_unitIntervalDiscExpSubalgebra_zero_one :
    EquivMod (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ))
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
  rw [unitIntervalDiscExpSubalgebra, equivMod_adjoin_iff, equivMod_iff]
  intro f hf
  obtain rfl := Set.mem_singleton_iff.mp hf
  simp [unitIntervalExpMap_apply, Complex.exp_two_pi_mul_I]

/-- Every interior point $\beta \in (0, 1)$ has singleton equivalence class $[\beta]_{\mathcal{A}}
= \{\beta\}$ modulo the disc exponential subalgebra $\mathcal{A}$. -/
theorem equivClassMod_unitIntervalDiscExpSubalgebra_eq_singleton_of_mem_Ioo
    {β : Set.Icc (0 : ℝ) 1} (hβ : β.1 ∈ Set.Ioo (0 : ℝ) 1) :
    equivClassMod (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)) β = {β} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ (Set.mem_singleton_iff.mp hx).symm ▸ self_mem_equivClassMod _ β⟩
  have hgen : unitIntervalExpMap x = unitIntervalExpMap β :=
    hx unitIntervalExpMap (Algebra.subset_adjoin (Set.mem_singleton _))
  simp only [unitIntervalExpMap_apply, Complex.exp_eq_exp_iff_exists_int] at hgen
  obtain ⟨n, hn⟩ := hgen
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsub : (2 : ℂ) * Real.pi * Complex.I * (x.1 - β.1) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hn
  have hcomplex : ((x.1 - β.1 : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2pi_ne
    calc
      (2 : ℂ) * Real.pi * Complex.I * ((x.1 - β.1 : ℝ) : ℂ)
          = (2 : ℂ) * Real.pi * Complex.I * (x.1 - β.1) := by push_cast; ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hsub
      _ = (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) := by ring
  have hreal : x.1 - β.1 = (n : ℝ) := Complex.ofReal_inj.mp (by simpa using hcomplex)
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  have hβ0 : 0 < β.1 := hβ.1
  have hβ1 : β.1 < 1 := hβ.2
  have hn_gt : (-1 : ℤ) < n := by
    have : (-1 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hn_lt : n < (1 : ℤ) := by
    have : (n : ℝ) < (1 : ℝ) := by linarith
    exact_mod_cast this
  have hn0 : n = 0 := by omega
  subst hn0
  simp only [Int.cast_zero, sub_eq_zero] at hreal
  exact Subtype.ext hreal

/-- The conjugate mode $g(\beta) = e^{-2\pi i \beta}$ is norm-localizable by $\mathcal{A} =
\mathrm{alg}_{\mathbb{C}}\{e^{2\pi i \beta}\}$ under $\{\Re(a) : a \in \mathcal{A}\}$, yet
$g \notin \overline{\mathcal{A}}$. -/
theorem example312_star_exp_localizable_and_notMem_closure :
    IsNormLocalizableBy
      (realPartSet (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)))
      (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ))
      (star unitIntervalExpMap) ∧
    star unitIntervalExpMap ∉
      closure (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)) :=
  ⟨isNormLocalizableBy_realPartSet_star_unitIntervalExpMap,
    star_unitIntervalExpMap_notMem_closure⟩

private def toComplexUnitIntervalState :
    C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun f :=
    { toFun := fun β ↦ (f β 0 : ℂ) + Complex.I * (f β 1 : ℂ)
      continuous_toFun := by
        have h0 : Continuous fun β : Set.Icc (0 : ℝ) 1 ↦ f β 0 :=
          (continuous_apply 0).comp f.continuous
        have h1 : Continuous fun β : Set.Icc (0 : ℝ) 1 ↦ f β 1 :=
          (continuous_apply 1).comp f.continuous
        fun_prop }
  map_add' f₁ f₂ := by
    ext β
    simp [Complex.ofReal_add, mul_add]
    ring
  map_smul' c f := by
    ext β
    simp [Complex.real_smul]
    ring

@[simp]
private lemma toComplexUnitIntervalState_apply (f : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ))
    (β : Set.Icc (0 : ℝ) 1) :
    toComplexUnitIntervalState f β = (f β 0 : ℂ) + Complex.I * (f β 1 : ℂ) := rfl

private lemma continuous_toComplexUnitIntervalState :
    Continuous toComplexUnitIntervalState := by
  let L : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) 1, ℂ) :=
    toComplexUnitIntervalState
  have hbound : ∀ f : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ), ‖L f‖ ≤ 2 * ‖f‖ := by
    intro f
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro β
    have h0 : ‖f β 0‖ ≤ ‖f‖ := (norm_le_pi_norm (f β) 0).trans (f.norm_coe_le_norm β)
    have h1 : ‖f β 1‖ ≤ ‖f‖ := (norm_le_pi_norm (f β) 1).trans (f.norm_coe_le_norm β)
    calc
      ‖L f β‖ = ‖(f β 0 : ℂ) + Complex.I * (f β 1 : ℂ)‖ := rfl
      _ ≤ ‖(f β 0 : ℂ)‖ + ‖Complex.I * (f β 1 : ℂ)‖ := norm_add_le _ _
      _ = ‖f β 0‖ + ‖f β 1‖ := by simp [Complex.norm_real]
      _ ≤ ‖f‖ + ‖f‖ := add_le_add h0 h1
      _ = 2 * ‖f‖ := by ring
  exact (L.mkContinuous 2 hbound).continuous

private lemma unitIntervalExpMap_eq_cos_add_I_sin (β : Set.Icc (0 : ℝ) 1) :
    unitIntervalExpMap β =
      (Real.cos (2 * Real.pi * β.1) : ℂ) + Complex.I * (Real.sin (2 * Real.pi * β.1) : ℂ) := by
  have hexp : (2 : ℂ) * Real.pi * Complex.I * β.1 = ((2 * Real.pi * β.1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [unitIntervalExpMap_apply, hexp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
    mul_comm Complex.I]

private lemma toComplexUnitIntervalState_krylovGen (k : ℕ) (v : Fin 2 → ℝ) :
    toComplexUnitIntervalState (ensembleKrylovGen example312Drift example312Input k v) =
      unitIntervalExpMap ^ k *
        algebraMap ℂ C(Set.Icc (0 : ℝ) 1, ℂ) ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) := by
  induction k with
  | zero =>
    ext β
    simp [ensembleKrylovGen_apply]
  | succ k ih =>
    ext β
    have hstep :
        ensembleKrylovGen example312Drift example312Input (k + 1) v β =
          example312Drift β *ᵥ ensembleKrylovGen example312Drift example312Input k v β := by
      simp [ensembleKrylovGen_apply, pow_succ', Matrix.mulVec_mulVec]
    have hmul :
        toComplexUnitIntervalState
            (ensembleKrylovGen example312Drift example312Input (k + 1) v) β =
          unitIntervalExpMap β *
            toComplexUnitIntervalState
              (ensembleKrylovGen example312Drift example312Input k v) β := by
      simp only [toComplexUnitIntervalState_apply, hstep, example312Drift_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.realJordanTwoBlock_zero_zero,
        Matrix.realJordanTwoBlock_zero_one, Matrix.realJordanTwoBlock_one_zero,
        Matrix.realJordanTwoBlock_one_one, unitIntervalExpMap_eq_cos_add_I_sin,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
      calc
        ((Real.cos (2 * Real.pi * β.1) : ℂ) *
              (ensembleKrylovGen example312Drift example312Input k v β 0 : ℂ) +
            -(Real.sin (2 * Real.pi * β.1) : ℂ) *
              (ensembleKrylovGen example312Drift example312Input k v β 1 : ℂ)) +
          Complex.I *
            ((Real.sin (2 * Real.pi * β.1) : ℂ) *
              (ensembleKrylovGen example312Drift example312Input k v β 0 : ℂ) +
            (Real.cos (2 * Real.pi * β.1) : ℂ) *
              (ensembleKrylovGen example312Drift example312Input k v β 1 : ℂ))
            = (Real.cos (2 * Real.pi * β.1) : ℂ) *
                (ensembleKrylovGen example312Drift example312Input k v β 0 : ℂ) +
              (Real.sin (2 * Real.pi * β.1) : ℂ) *
                (ensembleKrylovGen example312Drift example312Input k v β 1 : ℂ) *
                Complex.I ^ 2 +
              Complex.I *
                ((Real.sin (2 * Real.pi * β.1) : ℂ) *
                  (ensembleKrylovGen example312Drift example312Input k v β 0 : ℂ) +
                (Real.cos (2 * Real.pi * β.1) : ℂ) *
                  (ensembleKrylovGen example312Drift example312Input k v β 1 : ℂ)) := by
              rw [Complex.I_sq]; ring
        _ = ((Real.cos (2 * Real.pi * β.1) : ℂ) +
              Complex.I * (Real.sin (2 * Real.pi * β.1) : ℂ)) *
            ((ensembleKrylovGen example312Drift example312Input k v β 0 : ℂ) +
              Complex.I * (ensembleKrylovGen example312Drift example312Input k v β 1 : ℂ)) := by
              ring
    rw [hmul, congrFun (congrArg DFunLike.coe ih) β]
    simp [pow_succ', mul_assoc]

/-- **Example 3.12**: the $2$-dimensional rotation ensemble `(example312Drift, example312Input)`
on $K = [0, 1]$ is **not** uniformly ensemble controllable, because the complexified reachable
span maps into $\mathcal{A} = \mathrm{alg}_{\mathbb{C}}\{e^{2\pi i \beta}\}$ while the target
state $\beta \mapsto (\cos(2\pi\beta), -\sin(2\pi\beta))$ maps to $e^{-2\pi i \beta} \notin
\overline{\mathcal{A}}$. -/
theorem not_isUniformlyEnsembleControllable_example312 :
    ¬ Dynamics.IsUniformlyEnsembleControllable example312Drift example312Input := by
  intro hctrl
  rw [isUniformlyEnsembleControllable_iff_dense_ensembleReachableSpan, dense_iff_closure_eq,
    Set.eq_univ_iff_forall] at hctrl
  have hspan_mem : ∀ f ∈ ensembleReachableSpan example312Drift example312Input,
      toComplexUnitIntervalState f ∈ unitIntervalDiscExpSubalgebra := by
    intro f hf
    refine Submodule.span_induction
      (p := fun g _ ↦ toComplexUnitIntervalState g ∈ unitIntervalDiscExpSubalgebra)
      (fun _ hg ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact unitIntervalDiscExpSubalgebra.add_mem h₁ h₂)
      (fun c g _ hg ↦ ?_) hf
    · rcases hg with ⟨k, v, rfl⟩
      rw [toComplexUnitIntervalState_krylovGen]
      exact unitIntervalDiscExpSubalgebra.mul_mem
        (unitIntervalDiscExpSubalgebra.pow_mem
          (Algebra.subset_adjoin (Set.mem_singleton unitIntervalExpMap)) k)
        (unitIntervalDiscExpSubalgebra.algebraMap_mem _)
    · have hsmul : toComplexUnitIntervalState (c • g) =
          algebraMap ℂ C(Set.Icc (0 : ℝ) 1, ℂ) (c : ℂ) • toComplexUnitIntervalState g := by
        rw [map_smul]
        ext β
        rfl
      rw [hsmul]
      exact unitIntervalDiscExpSubalgebra.toSubmodule.smul_mem (c : ℂ) hg
  let fTarget : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) :=
    ContinuousMap.mk (fun β ↦ ![Real.cos (2 * Real.pi * β.1), -Real.sin (2 * Real.pi * β.1)])
      (by
        refine continuous_pi fun i ↦ ?_
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;>
          fun_prop)
  have htarget_complex : toComplexUnitIntervalState fTarget = star unitIntervalExpMap := by
    ext β
    simp only [toComplexUnitIntervalState_apply, fTarget, ContinuousMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousMap.star_apply, RCLike.star_def,
      unitIntervalExpMap_eq_cos_add_I_sin, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring
  have himg :
      toComplexUnitIntervalState ''
          closure (ensembleReachableSpan example312Drift example312Input :
            Set C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) ⊆
        closure (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)) := by
    refine (image_closure_subset_closure_image continuous_toComplexUnitIntervalState).trans
      (closure_mono ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact hspan_mem f hf
  have hclos_mem :
      star unitIntervalExpMap ∈
        closure (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)) := by
    rw [← htarget_complex]
    exact himg ⟨fTarget, hctrl fTarget, rfl⟩
  exact star_unitIntervalExpMap_notMem_closure hclos_mem

end Example312

end Papers.arxiv_2112_14301
