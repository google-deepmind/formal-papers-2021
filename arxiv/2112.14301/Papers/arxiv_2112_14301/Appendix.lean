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

public import Papers.arxiv_2112_14301.Definitions

import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Appendix Examples and Equivalence with Separation-Matrix Controllability

This module formalizes the Appendix results and the one-dimensional separation-matrix rank
criterion of Wei Miao, Gong Cheng, and Jr-Shin Li, *On Uniform Ensemble Controllability of
Diagonalizable Linear Ensemble Systems* (`arXiv:2112.14301`), under standard Lean axioms:

1. **Appendix Example A.1**:
   - The two-dimensional RC-ensemble drift `motivatingExample2Drift` and input
     `motivatingExample2Input` on parameter sets $K \subseteq \mathbb{R}$, together with
     `motivatingExample2Drift_eq_realJordanDrift`.
   - Equivalence `motivatingExample2_complex_equiv` between uniform ensemble controllability on
     $C(K, \mathbb{R}^2)$ and uniform ensemble controllability of the complexified dynamics
     $\dot{z} = (\alpha + i\omega)z + u_0 + i\beta u_1$ on $C(K, \mathbb{C})$, proved via
     `Dynamics.isUniformlyEnsembleControllable_iff_linearEquiv_norm` and the explicit complex
     Duhamel representation `motivatingExample2ComplexTrajectory_apply`.
   - Non-equivalence of the parameter-varying control field $u_0 + i\beta u_1$ to any C-ensemble
     control field $\eta(\beta) w$, in function-space set-equality form whenever $|K| \ge 2$
     (`not_exists_complex_control_set_motivatingExample2`), in range-set form at $0 \in K$
     (`not_exists_complex_control_range_motivatingExample2`), and in complex-linear actuation form
     whenever $K$ contains a point $\beta \neq 1$
     (`not_exists_complex_control_field_motivatingExample2`).
2. **Appendix Lemma A.2 in full $n$-dimensional generality**:
   - Characterization `isControllable_diagonal_iff` of Kalman controllability for real diagonal
     drift matrices via real Popov–Belevitch–Hautus left-eigenvector support conditions.
   - Full $n$-dimensional equivalence `isControllable_subensemble_iff_diagonalInduced` between
     controllability of the subensemble systems $(\mathcal{D}_A(\gamma^{-1}(\eta)),
     \mathcal{V}_B(\gamma^{-1}(\eta)))$ for all $\eta \in \mathcal{K}$ and controllability of the
     Li–Qi induced diagonal systems for all tuples $s \in \prod_{j=1}^n \lambda_j(K)$.
3. **One-dimensional $s$-separation matrix rank criterion**:
   - Equivalence `forall_isControllable_diagonalInduced_one_iff_rank_eq` between controllability of
     all one-dimensional induced subsystems and the full row-rank condition
     $\mathrm{rank}\, D(s) = \kappa(s)$ for all $s \in a(K)$, together with the combined
     subensemble corollary `forall_isControllable_subensemble_one_iff_rank_eq`.

## Main declarations

* `Papers.arxiv_2112_14301.motivatingExample2Drift`,
  `Papers.arxiv_2112_14301.motivatingExample2Input`,
  `Papers.arxiv_2112_14301.complexStateEquiv`,
  `Papers.arxiv_2112_14301.motivatingExample2ComplexTrajectory`,
  `Papers.arxiv_2112_14301.motivatingExample2ComplexTrajectory_apply`,
  `Papers.arxiv_2112_14301.motivatingExample2_complex_equiv`,
  `Papers.arxiv_2112_14301.not_exists_complex_control_range_motivatingExample2`,
  `Papers.arxiv_2112_14301.not_exists_complex_control_field_motivatingExample2`,
  `Papers.arxiv_2112_14301.not_exists_complex_control_set_motivatingExample2`.
* `Papers.arxiv_2112_14301.diagonalDriftMatrix`,
  `Papers.arxiv_2112_14301.branchPreimageFinite`,
  `Papers.arxiv_2112_14301.isControllable_subensemble_iff_diagonalInduced`,
  `Papers.arxiv_2112_14301.forall_isControllable_diagonalInduced_one_iff_rank_eq`,
  `Papers.arxiv_2112_14301.forall_isControllable_subensemble_one_iff_rank_eq`.

## Source correspondence

Corresponds to `SICON_UEC_complex_eigenvalues.tex`
(`arXiv:2112.14301`):
* Section 2, Eqs. (2.2)–(2.3):
  `Papers.arxiv_2112_14301.forall_isControllable_diagonalInduced_one_iff_rank_eq`,
  `Papers.arxiv_2112_14301.forall_isControllable_subensemble_one_iff_rank_eq`.
* Appendix Example A.1 (Eqs. (A.1)–(A.2)):
  `Papers.arxiv_2112_14301.motivatingExample2Drift`,
  `Papers.arxiv_2112_14301.motivatingExample2Input`,
  `Papers.arxiv_2112_14301.motivatingExample2_complex_equiv`,
  `Papers.arxiv_2112_14301.not_exists_complex_control_range_motivatingExample2`,
  `Papers.arxiv_2112_14301.not_exists_complex_control_field_motivatingExample2`,
  `Papers.arxiv_2112_14301.not_exists_complex_control_set_motivatingExample2`.
* Appendix Lemma A.2 (Eqs. (A.3)–(A.4)):
  `Papers.arxiv_2112_14301.isControllable_subensemble_iff_diagonalInduced`.
-/

public section

namespace Papers.arxiv_2112_14301

open ContinuousMap Dynamics Matrix MeasureTheory Set Topology

/-! ### 1. Appendix Example A.1: 2D RC-ensemble complexification and C-ensemble obstruction -/

section MotivatingExample2

/-- Drift matrix $A(\beta) = \begin{bmatrix} \alpha(\beta) & -\omega(\beta) \\
\omega(\beta) & \alpha(\beta) \end{bmatrix}$ of the two-dimensional RC-ensemble in
Appendix Example A.1. -/
@[expose] def motivatingExample2Drift {K : Type*} [TopologicalSpace K] (α ω : C(K, ℝ)) :
    C(K, Matrix (Fin 2) (Fin 2) ℝ) where
  toFun β := Matrix.realJordanTwoBlock (α β) (ω β)
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [α.continuous, ω.continuous]

/-- Definitional expansion of `motivatingExample2Drift`. -/
theorem motivatingExample2Drift_def {K : Type*} [TopologicalSpace K] (α ω : C(K, ℝ)) (β : K) :
    motivatingExample2Drift α ω β = Matrix.realJordanTwoBlock (α β) (ω β) := rfl

@[simp, grind =]
lemma motivatingExample2Drift_apply {K : Type*} [TopologicalSpace K] (α ω : C(K, ℝ)) (β : K) :
    motivatingExample2Drift α ω β = Matrix.realJordanTwoBlock (α β) (ω β) := rfl

/-- `motivatingExample2Drift α ω` agrees with `realJordanDrift` for $r = 0$ real eigenvalues and
$l = 1$ complex-conjugate pair. -/
theorem motivatingExample2Drift_eq_realJordanDrift {K : Type*} [TopologicalSpace K]
    (α ω : C(K, ℝ)) :
    motivatingExample2Drift α ω =
      realJordanDrift (Fin.elim0) (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ ω) := by
  ext β i j
  have h0 : (Matrix.realJordanIndexEquiv 0 1).symm 0 = Sum.inr (0, 0) := rfl
  have h1 : (Matrix.realJordanIndexEquiv 0 1).symm 1 = Sum.inr (0, 1) := rfl
  rw [motivatingExample2Drift_apply, realJordanDrift_apply, Matrix.realJordanFin_def,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.realJordanSum_def]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, Matrix.realJordanTwoBlock_def]

/-- Control input matrix $B(\beta) = \begin{bmatrix} 1 & 0 \\ 0 & \beta \end{bmatrix}$ of the
two-dimensional RC-ensemble in Appendix Example A.1. -/
@[expose] def motivatingExample2Input (K : Set ℝ) : C(K, Matrix (Fin 2) (Fin 2) ℝ) where
  toFun β := Matrix.of ![![1, 0], ![0, (β : ℝ)]]
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_subtype_val]

/-- Definitional expansion of `motivatingExample2Input`. -/
theorem motivatingExample2Input_def (K : Set ℝ) (β : K) :
    motivatingExample2Input K β = Matrix.of ![![1, 0], ![0, (β : ℝ)]] := rfl

@[simp, grind =]
lemma motivatingExample2Input_apply (K : Set ℝ) (β : K) :
    motivatingExample2Input K β = Matrix.of ![![1, 0], ![0, (β : ℝ)]] := rfl

/-- Canonical $\mathbb{R}$-linear isomorphism $\mathbb{R}^2 \simeq_{\mathbb{R}} \mathbb{C}$
sending $(x_1, x_2) \mapsto x_1 + i x_2$. -/
@[expose] def complexStateEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ where
  toFun v := (v 0 : ℂ) + Complex.I * (v 1 : ℂ)
  invFun z := ![z.re, z.im]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_comm, Complex.re_add_im]
  map_add' v w := by
    simp only [Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
    ring

/-- Definitional expansion of `complexStateEquiv`. -/
theorem complexStateEquiv_def (v : Fin 2 → ℝ) :
    complexStateEquiv v = (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := rfl

@[simp, grind =]
lemma complexStateEquiv_apply (v : Fin 2 → ℝ) :
    complexStateEquiv v = (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := rfl

@[simp, grind =]
lemma complexStateEquiv_symm_apply (z : ℂ) :
    complexStateEquiv.symm z = ![z.re, z.im] := rfl

/-- Left multiplication by `Matrix.realJordanTwoBlock a w` corresponds under `complexStateEquiv`
to multiplication by $a + i w$ in $\mathbb{C}$. -/
theorem complexStateEquiv_realJordanTwoBlock_mulVec (a w : ℝ) (v : Fin 2 → ℝ) :
    complexStateEquiv (Matrix.realJordanTwoBlock a w *ᵥ v) =
      ((a : ℂ) + Complex.I * w) * complexStateEquiv v := by
  simp only [complexStateEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.realJordanTwoBlock_zero_zero, Matrix.realJordanTwoBlock_zero_one,
    Matrix.realJordanTwoBlock_one_zero, Matrix.realJordanTwoBlock_one_one, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_mul]
  calc
    (a : ℂ) * v 0 + -w * v 1 + Complex.I * (w * v 0 + a * v 1)
        = ((a : ℂ) + Complex.I * w) * (v 0 + Complex.I * v 1) -
            (Complex.I ^ 2 + 1) * (w * v 1) := by ring
    _ = ((a : ℂ) + Complex.I * w) * (v 0 + Complex.I * v 1) := by
          rw [Complex.I_sq]
          ring

/-- Left multiplication by `motivatingExample2Input K β` corresponds under `complexStateEquiv`
to $u_0 + i \beta u_1$ in $\mathbb{C}$. -/
theorem complexStateEquiv_motivatingExample2Input_mulVec (K : Set ℝ) (β : K) (u : Fin 2 → ℝ) :
    complexStateEquiv (motivatingExample2Input K β *ᵥ u) =
      (u 0 : ℂ) + Complex.I * (β : ℝ) * (u 1 : ℂ) := by
  simp only [complexStateEquiv_apply, motivatingExample2Input_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add,
    Complex.ofReal_mul]
  ring

private lemma complexStateEquiv_exp_realJordanTwoBlock_mulVec (a w t : ℝ) (v : Fin 2 → ℝ) :
    complexStateEquiv (NormedSpace.exp (t • Matrix.realJordanTwoBlock a w) *ᵥ v) =
      Complex.exp ((t : ℂ) * ((a : ℂ) + Complex.I * w)) * complexStateEquiv v := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.realJordanTwoBlock a w
  let lamC : ℂ := (a : ℂ) + Complex.I * w
  let φ : (Fin 2 → ℝ) →L[ℝ] ℂ := complexStateEquiv.toLinearMap.toContinuousLinearMap
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ) * lamC) * φ (NormedSpace.exp (s • M) *ᵥ v)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(r : ℂ) * lamC))
        (-lamC * Complex.exp (-(s : ℂ) * lamC)) s := by
      have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      have harg : HasDerivAt (fun r : ℝ ↦ -(r : ℂ) * lamC) (-lamC) s := by
        simpa using (hid.neg.mul_const lamC)
      have hcomp := HasDerivAt.scomp s (Complex.hasDerivAt_exp (-(s : ℂ) * lamC)) harg
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
    have h2 : HasDerivAt (fun r : ℝ ↦ φ (NormedSpace.exp (r • M) *ᵥ v))
        (lamC * φ (NormedSpace.exp (s • M) *ᵥ v)) s := by
      have hmat := φ.hasFDerivAt.comp_hasDerivAt s (Matrix.hasDerivAt_exp_smul_mulVec M v s)
      have heq : φ ((M * NormedSpace.exp (s • M)) *ᵥ v) =
          lamC * φ (NormedSpace.exp (s • M) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec]
        exact complexStateEquiv_realJordanTwoBlock_mulVec a w (NormedSpace.exp (s • M) *ᵥ v)
      rwa [heq] at hmat
    have hmul := h1.mul h2
    have hzero : (-lamC * Complex.exp (-(s : ℂ) * lamC)) * φ (NormedSpace.exp (s • M) *ᵥ v) +
        Complex.exp (-(s : ℂ) * lamC) * (lamC * φ (NormedSpace.exp (s • M) *ᵥ v)) = 0 := by
      ring
    exact hmul.congr_deriv hzero
  have hint : ∫ s in (0 : ℝ)..t, (0 : ℂ) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg s) (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero] at hint
  have hconst : g t = g 0 := (sub_eq_zero.mp hint.symm)
  have hg0 : g 0 = complexStateEquiv v := by
    simp [g, φ]
  have hmul := congrArg (fun z : ℂ ↦ Complex.exp ((t : ℂ) * lamC) * z) (hconst.trans hg0)
  dsimp only [g, φ] at hmul
  rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul] at hmul
  exact hmul

/-- Complexified ensemble trajectory $z(T, \beta) = x_1(T, \beta) + i x_2(T, \beta)$ of
Appendix Example A.1 in $C(K, \mathbb{C})$. -/
@[expose] noncomputable def motivatingExample2ComplexTrajectory {K : Set ℝ} [CompactSpace K]
    (α ω : C(K, ℝ)) (z₀ : C(K, ℂ)) (u : ℝ → Fin 2 → ℝ) (T : ℝ) : C(K, ℂ) :=
  ContinuousMap.comp
    (ContinuousMap.mk complexStateEquiv
      complexStateEquiv.toLinearMap.continuous_of_finiteDimensional)
    (ensembleTrajectory (motivatingExample2Drift α ω) (motivatingExample2Input K)
      (ContinuousMap.comp
        (ContinuousMap.mk complexStateEquiv.symm
          complexStateEquiv.symm.toLinearMap.continuous_of_finiteDimensional) z₀) u T)

/-- Definitional unfolding of `motivatingExample2ComplexTrajectory`. -/
theorem motivatingExample2ComplexTrajectory_def {K : Set ℝ} [CompactSpace K]
    (α ω : C(K, ℝ)) (z₀ : C(K, ℂ)) (u : ℝ → Fin 2 → ℝ) (T : ℝ) :
    motivatingExample2ComplexTrajectory α ω z₀ u T =
      ContinuousMap.comp
        (ContinuousMap.mk complexStateEquiv
          complexStateEquiv.toLinearMap.continuous_of_finiteDimensional)
        (ensembleTrajectory (motivatingExample2Drift α ω) (motivatingExample2Input K)
          (ContinuousMap.comp
            (ContinuousMap.mk complexStateEquiv.symm
              complexStateEquiv.symm.toLinearMap.continuous_of_finiteDimensional) z₀) u T) :=
  rfl

/-- Pointwise Duhamel integral formula for `motivatingExample2ComplexTrajectory` under any
piecewise-constant control $u : [0, T] \to \mathbb{R}^2$ ($T \ge 0$), matching Eq. (A.2)
$\dot{z} = (\alpha + i\omega)z + u_0 + i\beta u_1$. -/
theorem motivatingExample2ComplexTrajectory_apply {K : Set ℝ} [CompactSpace K]
    (α ω : C(K, ℝ)) (z₀ : C(K, ℂ)) {u : ℝ → Fin 2 → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hu : IsPiecewiseConstantOn u 0 T) (β : K) :
    motivatingExample2ComplexTrajectory α ω z₀ u T β =
      Complex.exp ((T : ℂ) * ((α β : ℂ) + Complex.I * ω β)) * z₀ β +
        ∫ s in (0 : ℝ)..T,
          Complex.exp (((T - s : ℝ) : ℂ) * ((α β : ℂ) + Complex.I * ω β)) *
            ((u s 0 : ℂ) + Complex.I * (β : ℝ) * (u s 1 : ℂ)) := by
  let φ : (Fin 2 → ℝ) →L[ℝ] ℂ := complexStateEquiv.toLinearMap.toContinuousLinearMap
  have htraj := ensembleTrajectory_apply_of_isPiecewiseConstantOn
    (motivatingExample2Drift α ω) (motivatingExample2Input K)
    (ContinuousMap.comp
      (ContinuousMap.mk complexStateEquiv.symm
        complexStateEquiv.symm.toLinearMap.continuous_of_finiteDimensional) z₀) hT hu β
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((T - s) • motivatingExample2Drift α ω β) *ᵥ
        (motivatingExample2Input K β *ᵥ u s)) volume 0 T :=
    Matrix.intervalIntegrable_exp_smul_mulVec_of_isPiecewiseConstantOn
      (motivatingExample2Drift α ω β) (motivatingExample2Input K β) T hT hu
  rw [motivatingExample2ComplexTrajectory_def, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  change φ (ensembleTrajectory (motivatingExample2Drift α ω) (motivatingExample2Input K)
    (ContinuousMap.comp
      (ContinuousMap.mk complexStateEquiv.symm
        complexStateEquiv.symm.toLinearMap.continuous_of_finiteDimensional) z₀) u T β) = _
  rw [htraj, Matrix.linearVariationOfConstants_def, sub_zero, map_add,
    ← φ.intervalIntegral_comp_comm hint]
  congr 1
  · change complexStateEquiv
      (NormedSpace.exp (T • Matrix.realJordanTwoBlock (α β) (ω β)) *ᵥ
        complexStateEquiv.symm (z₀ β)) = _
    rw [complexStateEquiv_exp_realJordanTwoBlock_mulVec, complexStateEquiv.apply_symm_apply]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change complexStateEquiv
      (NormedSpace.exp ((T - s) • Matrix.realJordanTwoBlock (α β) (ω β)) *ᵥ
        (motivatingExample2Input K β *ᵥ u s)) = _
    rw [complexStateEquiv_exp_realJordanTwoBlock_mulVec,
      complexStateEquiv_motivatingExample2Input_mulVec]

/-- **Complexified state equivalence (Appendix Example A.1)**: the two-dimensional RC-ensemble
`(motivatingExample2Drift α ω, motivatingExample2Input K)` is uniformly ensemble controllable on
$C(K, \mathbb{R}^2)$ if and only if the complexified system is uniformly ensemble controllable on
$C(K, \mathbb{C})$. -/
theorem motivatingExample2_complex_equiv {K : Set ℝ} [CompactSpace K] (α ω : C(K, ℝ)) :
    IsUniformlyEnsembleControllable (motivatingExample2Drift α ω) (motivatingExample2Input K) ↔
      ∀ ε : ℝ, 0 < ε → ∀ z₀ z_F : C(K, ℂ),
        ∃ T > 0, ∃ u : ℝ → Fin 2 → ℝ,
          IsPiecewiseConstantOn u 0 T ∧
            ‖motivatingExample2ComplexTrajectory α ω z₀ u T - z_F‖ < ε := by
  let ce : C(Fin 2 → ℝ, ℂ) := ContinuousMap.mk complexStateEquiv
    complexStateEquiv.toLinearMap.continuous_of_finiteDimensional
  let ceSymm : C(ℂ, Fin 2 → ℝ) := ContinuousMap.mk complexStateEquiv.symm
    complexStateEquiv.symm.toLinearMap.continuous_of_finiteDimensional
  rw [isUniformlyEnsembleControllable_iff_linearEquiv_norm complexStateEquiv]
  refine ⟨fun h ε hε z₀ z_F ↦ ?_, fun h ε hε X₀ X_F ↦ ?_⟩
  · obtain ⟨T, hT, u, hu, hdist⟩ :=
      h ε hε (ContinuousMap.comp ceSymm z₀) (ContinuousMap.comp ceSymm z_F)
    have hzf : ContinuousMap.comp ce (ContinuousMap.comp ceSymm z_F) = z_F := by
      ext β
      exact complexStateEquiv.apply_symm_apply (z_F β)
    refine ⟨T, hT, u, hu, ?_⟩
    simpa [motivatingExample2ComplexTrajectory_def, ce, ceSymm, hzf] using hdist
  · obtain ⟨T, hT, u, hu, hdist⟩ := h ε hε (ContinuousMap.comp ce X₀) (ContinuousMap.comp ce X_F)
    have hx0 : ContinuousMap.comp ceSymm (ContinuousMap.comp ce X₀) = X₀ := by
      ext β i
      exact congrFun (complexStateEquiv.symm_apply_apply (X₀ β)) i
    refine ⟨T, hT, u, hu, ?_⟩
    simpa [motivatingExample2ComplexTrajectory_def, ce, ceSymm, hx0] using hdist

/-- **Range-set obstruction to C-ensemble equivalence (Appendix Example A.1)**: whenever
$0 \in K \subseteq \mathbb{R}$, there is no complex control field $\eta : K \to \mathbb{C}$ such
that $\{u_0 + i \beta u_1 : u_0, u_1 \in \mathbb{R}\} = \{\eta(\beta) w : w \in \mathbb{C}\}$
for all $\beta \in K$. -/
theorem not_exists_complex_control_range_motivatingExample2 {K : Set ℝ} (h0 : (0 : ℝ) ∈ K) :
    ¬ ∃ η : K → ℂ, ∀ β : K,
      {z : ℂ | ∃ u v : ℝ, z = (u : ℂ) + Complex.I * (β : ℝ) * (v : ℂ)} =
        {z : ℂ | ∃ w : ℂ, z = η β * w} := by
  rintro ⟨η, hη⟩
  have hβ0 := hη ⟨0, h0⟩
  by_cases hzero : η ⟨0, h0⟩ = 0
  · have hmem1 : (1 : ℂ) ∈ {z : ℂ | ∃ w : ℂ, z = η ⟨0, h0⟩ * w} := by
      rw [← hβ0]
      exact ⟨1, 0, by simp⟩
    rcases hmem1 with ⟨w, hw⟩
    simp [hzero] at hw
  · have hmemI : Complex.I ∈
        {z : ℂ | ∃ u v : ℝ, z = (u : ℂ) + Complex.I * ((⟨0, h0⟩ : K) : ℝ) * (v : ℂ)} := by
      rw [hβ0]
      exact ⟨Complex.I * (η ⟨0, h0⟩)⁻¹, by
        rw [mul_left_comm, mul_inv_cancel₀ hzero, mul_one]⟩
    rcases hmemI with ⟨u, v, huv⟩
    have him := congrArg Complex.im huv
    norm_num at him

/-- **Complex-linear control field obstruction to C-ensemble equivalence (Appendix Example A.1)**:
whenever $K \subseteq \mathbb{R}$ contains a parameter $\beta \neq 1$, there is no complex
control field $\eta : K \to \mathbb{C}$ satisfying $u_0 + i \beta u_1 = \eta(\beta)(u_0 + i u_1)$
for all $\beta \in K$ and $u_0, u_1 \in \mathbb{R}$. -/
theorem not_exists_complex_control_field_motivatingExample2 {K : Set ℝ}
    (hK : ∃ β ∈ K, β ≠ 1) :
    ¬ ∃ η : K → ℂ, ∀ (β : K) (u v : ℝ),
      (u : ℂ) + Complex.I * (β : ℝ) * (v : ℂ) = η β * ((u : ℂ) + Complex.I * (v : ℂ)) := by
  rintro ⟨η, hη⟩
  obtain ⟨β, hβK, hβne⟩ := hK
  have h1 := hη ⟨β, hβK⟩ 1 0
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero, mul_one] at h1
  have h2 := hη ⟨β, hβK⟩ 0 1
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_one, mul_one, ← h1, one_mul] at h2
  have him := congrArg Complex.im h2
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add] at him
  exact hβne him

/-- **Function-space set obstruction to C-ensemble equivalence (Appendix Example A.1)**:
whenever $K \subseteq \mathbb{R}$ has at least two distinct elements, there is no complex control
field $\eta : K \to \mathbb{C}$ such that the subsets
$S_1 = \{f \in C(K, \mathbb{C}) \mid \exists u, v \in \mathbb{R},\, \forall \beta \in K,\,
f(\beta) = u + i \beta v\}$ and
$S_2 = \{f \in C(K, \mathbb{C}) \mid \exists w \in \mathbb{C},\, \forall \beta \in K,\,
f(\beta) = \eta(\beta) w\}$ of $C(K, \mathbb{C})$ are equal. -/
theorem not_exists_complex_control_set_motivatingExample2 {K : Set ℝ} (hK : K.Nontrivial) :
    ¬ ∃ η : K → ℂ,
      {f : C(K, ℂ) | ∃ u v : ℝ, ∀ β : K, f β = (u : ℂ) + Complex.I * (β : ℝ) * (v : ℂ)} =
        {f : C(K, ℂ) | ∃ w : ℂ, ∀ β : K, f β = η β * w} := by
  rintro ⟨η, hη⟩
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hne⟩ := hK
  have hf1 : ContinuousMap.const K (1 : ℂ) ∈
      {f : C(K, ℂ) | ∃ u v : ℝ, ∀ β : K, f β = (u : ℂ) + Complex.I * (β : ℝ) * (v : ℂ)} :=
    ⟨1, 0, fun β ↦ by simp⟩
  rw [hη] at hf1
  obtain ⟨w₁, hw₁⟩ := hf1
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    have := hw₁ ⟨β₁, hβ₁⟩
    simp [h0] at this
  let f2 : C(K, ℂ) :=
    ⟨fun β : K ↦ Complex.I * ((β : ℝ) : ℂ),
      continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)⟩
  have hf2 : f2 ∈
      {f : C(K, ℂ) | ∃ u v : ℝ, ∀ β : K, f β = (u : ℂ) + Complex.I * (β : ℝ) * (v : ℂ)} :=
    ⟨0, 1, fun β ↦ by simp [f2]⟩
  rw [hη] at hf2
  obtain ⟨w₂, hw₂⟩ := hf2
  have hval : ∀ β : K, w₁ * (Complex.I * ((β : ℝ) : ℂ)) = w₂ := by
    intro β
    have h1β := hw₁ β
    have h2β := hw₂ β
    calc
      w₁ * (Complex.I * ((β : ℝ) : ℂ)) = w₁ * f2 β := rfl
      _ = w₁ * (η β * w₂) := by rw [h2β]
      _ = (η β * w₁) * w₂ := by ring
      _ = 1 * w₂ := by rw [← h1β]; rfl
      _ = w₂ := one_mul w₂
  have h12 : w₁ * (Complex.I * (β₁ : ℂ)) = w₁ * (Complex.I * (β₂ : ℂ)) :=
    (hval ⟨β₁, hβ₁⟩).trans (hval ⟨β₂, hβ₂⟩).symm
  have h12' : (β₁ : ℂ) = (β₂ : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ hw₁_ne h12)
  exact hne (Complex.ofReal_injective h12')

/-- Specialization of `not_exists_complex_control_range_motivatingExample2` and
`not_exists_complex_control_field_motivatingExample2` to $K = [0, 1]$. -/
theorem motivatingExample2_unitInterval_obstruction :
    (¬ ∃ η : Icc (0 : ℝ) 1 → ℂ, ∀ β : Icc (0 : ℝ) 1,
      {z : ℂ | ∃ u v : ℝ, z = (u : ℂ) + Complex.I * (β : ℝ) * (v : ℂ)} =
        {z : ℂ | ∃ w : ℂ, z = η β * w}) ∧
    (¬ ∃ η : Icc (0 : ℝ) 1 → ℂ, ∀ (β : Icc (0 : ℝ) 1) (u v : ℝ),
      (u : ℂ) + Complex.I * (β : ℝ) * (v : ℂ) = η β * ((u : ℂ) + Complex.I * (v : ℂ))) :=
  ⟨not_exists_complex_control_range_motivatingExample2 ⟨le_rfl, zero_le_one⟩,
   not_exists_complex_control_field_motivatingExample2 ⟨0, ⟨le_rfl, zero_le_one⟩, zero_ne_one⟩⟩

/-- Specialization of `not_exists_complex_control_set_motivatingExample2` to $K = [0, 1]$. -/
theorem not_exists_complex_control_set_motivatingExample2_unitInterval :
    ¬ ∃ η : Icc (0 : ℝ) 1 → ℂ,
      {f : C(Icc (0 : ℝ) 1, ℂ) |
          ∃ u v : ℝ, ∀ β : Icc (0 : ℝ) 1, f β = (u : ℂ) + Complex.I * (β : ℝ) * (v : ℂ)} =
        {f : C(Icc (0 : ℝ) 1, ℂ) | ∃ w : ℂ, ∀ β : Icc (0 : ℝ) 1, f β = η β * w} :=
  not_exists_complex_control_set_motivatingExample2
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩

end MotivatingExample2

/-! ### 2. Appendix Lemma A.2: Full $n$-dimensional equivalence with Li–Qi induced systems -/

section EquivalenceToLi20

private lemma isControllable_diagonal_iff {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (d : ι → ℝ) (M : Matrix ι m ℝ) :
    Matrix.IsControllable (Matrix.diagonal d) M ↔
      ∀ (r : ℝ) (w : ι → ℝ), (∀ i : ι, d i ≠ r → w i = 0) → Mᵀ *ᵥ w = 0 → w = 0 := by
  rw [Matrix.isControllable_real_iff_pbh]
  refine ⟨fun hpbh r w hsupp hker ↦ ?_, fun hdiag μ v hv heig hker ↦ ?_⟩
  · by_contra hw
    let v : ι → ℂ := fun i ↦ (w i : ℂ)
    have hv : v ≠ 0 := fun hv0 ↦ hw (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun hv0 i))
    have heig : ((Matrix.diagonal d)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (r : ℂ) • v := by
      ext i
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_map, map_zero, Matrix.mulVec_diagonal,
        Pi.smul_apply, smul_eq_mul, v]
      by_cases hdi : d i = r
      · rw [hdi]
        rfl
      · simp [hsupp i hdi]
    have hkerℂ : (Mᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
      ext k
      have hk := congrFun hker k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Pi.zero_apply, v] at hk ⊢
      change ∑ i, (M i k : ℂ) * (w i : ℂ) = 0
      exact_mod_cast hk
    exact hpbh (r : ℂ) v hv heig hkerℂ
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := Function.ne_iff.mp hv
    have hμ : μ = (d i₀ : ℂ) := by
      have hi₀_eq := congrFun heig i₀
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_map, map_zero, Matrix.mulVec_diagonal,
        Pi.smul_apply, smul_eq_mul] at hi₀_eq
      exact (mul_right_cancel₀ hi₀ hi₀_eq).symm
    let r : ℝ := d i₀
    have hv_supp : ∀ i : ι, d i ≠ r → v i = 0 := by
      intro i hdi
      have hi_eq := congrFun heig i
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_map, map_zero, Matrix.mulVec_diagonal,
        Pi.smul_apply, smul_eq_mul, hμ] at hi_eq
      change (d i : ℂ) * v i = (r : ℂ) * v i at hi_eq
      have hneℂ : (d i : ℂ) - (r : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hdi (Complex.ofReal_inj.mp h))
      have hdiff : ((d i : ℂ) - (r : ℂ)) * v i = 0 := by
        linear_combination hi_eq
      exact (mul_eq_zero.mp hdiff).resolve_left hneℂ
    let wre : ι → ℝ := fun i ↦ (v i).re
    let wim : ι → ℝ := fun i ↦ (v i).im
    have hre_ker : Mᵀ *ᵥ wre = 0 := by
      ext k
      have hk := congrArg Complex.re (congrFun hker k)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Pi.zero_apply] at hk
      change (∑ i, (M i k : ℂ) * v i).re = 0 at hk
      rw [Complex.re_sum] at hk
      simpa [Matrix.mulVec, dotProduct, wre] using hk
    have him_ker : Mᵀ *ᵥ wim = 0 := by
      ext k
      have hk := congrArg Complex.im (congrFun hker k)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Pi.zero_apply] at hk
      change (∑ i, (M i k : ℂ) * v i).im = 0 at hk
      rw [Complex.im_sum] at hk
      simpa [Matrix.mulVec, dotProduct, wim] using hk
    have hre0 : wre = 0 := hdiag r wre (fun i hdi ↦ by simp [wre, hv_supp i hdi]) hre_ker
    have him0 : wim = 0 := hdiag r wim (fun i hdi ↦ by simp [wim, hv_supp i hdi]) him_ker
    apply hv
    ext i
    exact Complex.ext (congrFun hre0 i) (congrFun him0 i)

private lemma realJordanDrift_zero_complex_eq_diagonal {K : Type*} [TopologicalSpace K] {n : ℕ}
    (lam : Fin n → C(K, ℝ)) (β : K) :
    realJordanDrift lam (Fin.elim0) (Fin.elim0) β =
      Matrix.diagonal fun i : Fin (n + 2 * 0) ↦ lam (i.cast (Nat.add_zero n)) β := by
  ext i j
  rw [realJordanDrift_apply, Matrix.realJordanFin_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.realJordanSum_def, Matrix.realJordanIndexEquiv_def]
  rcases hsi : finSumFinEquiv.symm i with i₁ | k₁
  · have hi_eq : i = i₁.castAdd (2 * 0) :=
      finSumFinEquiv.symm.injective (hsi.trans (finSumFinEquiv_symm_apply_castAdd i₁).symm)
    rcases hsj : finSumFinEquiv.symm j with j₁ | k₂
    · have hj_eq : j = j₁.castAdd (2 * 0) :=
        finSumFinEquiv.symm.injective (hsj.trans (finSumFinEquiv_symm_apply_castAdd j₁).symm)
      simp only [Equiv.symm_trans_apply, hsi, hsj, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.refl_symm, Equiv.coe_refl, id_eq, Matrix.fromBlocks_apply₁₁]
      subst hi_eq hj_eq
      by_cases hij : i₁ = j₁
      · subst hij
        simp
      · simp [hij]
    · exact Fin.elim0 ((finProdFinEquiv.trans (finCongr (Nat.mul_comm 0 2))).symm k₂).1
  · exact Fin.elim0 ((finProdFinEquiv.trans (finCongr (Nat.mul_comm 0 2))).symm k₁).1

private lemma ensembleSubDrift_zero_complex_eq_diagonal {K : Type*} [TopologicalSpace K]
    [DecidableEq K] {n : ℕ} (lam : Fin n → C(K, ℝ)) (η : ℂ) :
    ensembleSubDrift lam (Fin.elim0) (Fin.elim0) η =
      Matrix.diagonal fun x : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η × Fin (n + 2 * 0) ↦
        lam (x.2.cast (Nat.add_zero n)) x.1.1 := by
  ext x y
  simp only [ensembleSubDrift_def, ensembleBlockDiagDrift_apply,
    realJordanDrift_zero_complex_eq_diagonal, Matrix.diagonal_apply]
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · have hxy : x = y := Prod.ext h1 h2
      simp [hxy]
    · have hxy : x ≠ y := fun h ↦ h2 (congrArg Prod.snd h)
      simp [h2, hxy]
  · have hxy : x ≠ y := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h1, hxy]

/-- Input matrix $B(\beta) \in M_{(n + 2 \cdot 0) \times m}(\mathbb{R})$ associated with
$b_1, \dots, b_n \in C(K, \mathbb{R}^m)$. -/
@[expose] def diagonalDriftMatrix {K : Type*} [TopologicalSpace K] {n : ℕ} {m : Type*}
    (b : Fin n → C(K, m → ℝ)) : C(K, Matrix (Fin (n + 2 * 0)) m ℝ) where
  toFun β := Matrix.of fun i k ↦ b (i.cast (Nat.add_zero n)) β k
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
    exact (continuous_apply k).comp (b (i.cast (Nat.add_zero n))).continuous

/-- Definitional expansion of `diagonalDriftMatrix`. -/
theorem diagonalDriftMatrix_def {K : Type*} [TopologicalSpace K] {n : ℕ} {m : Type*}
    (b : Fin n → C(K, m → ℝ)) (β : K) :
    diagonalDriftMatrix b β = Matrix.of fun i k ↦ b (i.cast (Nat.add_zero n)) β k := rfl

/-- Entrywise evaluation of `diagonalDriftMatrix`. -/
lemma diagonalDriftMatrix_apply {K : Type*} [TopologicalSpace K] {n : ℕ} {m : Type*}
    (b : Fin n → C(K, m → ℝ)) (β : K) (i : Fin (n + 2 * 0)) (k : m) :
    diagonalDriftMatrix b β i k = b (i.cast (Nat.add_zero n)) β k := rfl

/-- Finiteness of each individual branch preimage $\{\beta \in K : \lambda_j(\beta) = r\}$ under
`IsFiniteToOneEigenvalues`. -/
theorem branchPreimageFinite {K : Type*} [TopologicalSpace K] {n : ℕ}
    {lam : Fin n → C(K, ℝ)} (hfin : IsFiniteToOneEigenvalues lam (Fin.elim0) (Fin.elim0))
    (j : Fin n) (r : ℝ) :
    {β : K | lam j β = r}.Finite := by
  refine (hfin (r : ℂ)).subset fun β hβ ↦ ?_
  rw [mem_eigenvalueFiber_iff]
  exact Or.inl ⟨j, Complex.ofReal_inj.mpr hβ⟩

private lemma diagonalInducedDrift_eq_diagonal {K : Type*} [TopologicalSpace K]
    [DecidableEq K] {n : ℕ} (lam : Fin n → C(K, ℝ)) (s : Fin n → ℝ) :
    diagonalInducedDrift lam s =
      Matrix.diagonal fun p : Σ j : Fin n, {β : K // lam j β = s j} ↦ s p.1 := rfl

private lemma diagonalInducedInput_entry {K : Type*} [TopologicalSpace K]
    {n : ℕ} {m : Type*} (lam : Fin n → C(K, ℝ))
    (b : Fin n → C(K, m → ℝ)) (s : Fin n → ℝ)
    (p : Σ j : Fin n, {β : K // lam j β = s j}) (k : m) :
    diagonalInducedInput lam b s p k = b p.1 p.2.1 k := rfl

/-- **Full $n$-dimensional equivalence with Li–Qi induced subsystems (Appendix Lemma A.2)**:
for any diagonal RR-ensemble $\dot{x}(t, \beta) = \mathrm{diag}(\lambda_1(\beta), \dots,
\lambda_n(\beta)) x(t, \beta) + [b_1(\beta)^\top; \dots; b_n(\beta)^\top] u(t)$ with
finite-to-one eigenvalues, every subensemble $(\mathcal{D}_A(\gamma^{-1}(\eta)),
\mathcal{V}_B(\gamma^{-1}(\eta)))$ ($\eta \in \mathcal{K}$) is controllable if and only if every
Li–Qi induced diagonal system indexed by $s \in \prod_{j=1}^n \lambda_j(K)$ is controllable. -/
theorem isControllable_subensemble_iff_diagonalInduced {K : Type*} [TopologicalSpace K]
    [DecidableEq K] {n : ℕ} {m : Type*} [Fintype m]
    (lam : Fin n → C(K, ℝ)) (b : Fin n → C(K, m → ℝ))
    (hfin : IsFiniteToOneEigenvalues lam (Fin.elim0) (Fin.elim0)) :
    (∀ η ∈ complexSpectrumUnion lam (Fin.elim0) (Fin.elim0),
      let _ : Fintype (eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η) :=
        eigenvalueFiberFintype hfin η
      Matrix.IsControllable
        (ensembleSubDrift lam (Fin.elim0) (Fin.elim0) η)
        (ensembleSubInput lam (Fin.elim0) (Fin.elim0) (diagonalDriftMatrix b) η)) ↔
    (∀ s : Fin n → ℝ, (∀ j : Fin n, ∃ β : K, lam j β = s j) →
      let _ : ∀ j : Fin n, Fintype {β : K // lam j β = s j} :=
        fun j ↦ (branchPreimageFinite hfin j (s j)).fintype
      Matrix.IsControllable (diagonalInducedDrift lam s) (diagonalInducedInput lam b s)) := by
  classical
  refine ⟨fun hsub s hs ↦ ?_, fun hind η hη ↦ ?_⟩
  · let _ : ∀ j : Fin n, Fintype {β : K // lam j β = s j} :=
      fun j ↦ (branchPreimageFinite hfin j (s j)).fintype
    dsimp only
    rw [diagonalInducedDrift_eq_diagonal, isControllable_diagonal_iff]
    intro r w hsupp hker
    by_contra hw
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Σ j : Fin n, {β : K // lam j β = s j}, w p₀ ≠ 0 :=
      Function.ne_iff.mp hw
    have hsp₀ : s p₀.1 = r := by
      by_contra hne
      exact hp₀ (hsupp p₀ hne)
    have hr_mem : (r : ℂ) ∈ complexSpectrumUnion lam (Fin.elim0) (Fin.elim0) := by
      rw [mem_complexSpectrumUnion_iff]
      exact Or.inl ⟨p₀.1, p₀.2.1, Complex.ofReal_inj.mpr (p₀.2.2.trans hsp₀)⟩
    have hctrl_r := hsub (r : ℂ) hr_mem
    let _ : Fintype (eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ)) :=
      eigenvalueFiberFintype hfin (r : ℂ)
    dsimp only at hctrl_r
    rw [ensembleSubDrift_zero_complex_eq_diagonal, isControllable_diagonal_iff] at hctrl_r
    let W : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ) × Fin (n + 2 * 0) → ℝ :=
      fun x ↦
        if h : lam (x.2.cast (Nat.add_zero n)) x.1.1 = s (x.2.cast (Nat.add_zero n)) then
          w ⟨x.2.cast (Nat.add_zero n), ⟨x.1.1, h⟩⟩
        else 0
    have hW_supp :
        ∀ x : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ) × Fin (n + 2 * 0),
          lam (x.2.cast (Nat.add_zero n)) x.1.1 ≠ r → W x = 0 := by
      intro x hx
      dsimp only [W]
      split_ifs with h
      · exact hsupp _ (h ▸ hx)
      · rfl
    have hW_ker :
        (ensembleSubInput lam (Fin.elim0) (Fin.elim0) (diagonalDriftMatrix b) (r : ℂ))ᵀ *ᵥ W =
          0 := by
      ext k
      have hk := congrFun hker k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ensembleSubInput_def,
        ensembleStackedInput_apply, diagonalDriftMatrix_apply, Pi.zero_apply,
        Fintype.sum_prod_type] at hk ⊢
      have hswap :
          (∑ x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ),
            ∑ x₂ : Fin (n + 2 * 0), b (x₂.cast (Nat.add_zero n)) x₁.1 k * W (x₁, x₂)) =
          ∑ j : Fin n, ∑ x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ),
            b j x₁.1 k * W (x₁, j.cast (Nat.add_zero n).symm) := by
        rw [Finset.sum_comm (f := fun x₁ x₂ ↦ b (x₂.cast (Nat.add_zero n)) x₁.1 k * W (x₁, x₂))]
        refine Finset.sum_bij (fun x₂ _ ↦ x₂.cast (Nat.add_zero n))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg Fin.val h))
          (fun j _ ↦ ⟨j.cast (Nat.add_zero n).symm, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x₂ _ ↦ ?_)
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        have hcast : (x₂.cast (Nat.add_zero n)).cast (Nat.add_zero n).symm = x₂ := Fin.ext rfl
        rw [hcast]
      rw [hswap, ← hk, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hsj : s j = r
      · have hfilt :
            (∑ x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ),
              b j x₁.1 k * W (x₁, j.cast (Nat.add_zero n).symm)) =
            ∑ x₁ ∈ Finset.univ.filter
              (fun x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ) ↦
                lam j x₁.1 = s j),
              b j x₁.1 k * W (x₁, j.cast (Nat.add_zero n).symm) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          split_ifs with h
          · rfl
          · have hW0 : W (x₁, j.cast (Nat.add_zero n).symm) = 0 := by
              dsimp only [W]
              have hcast : (j.cast (Nat.add_zero n).symm).cast (Nat.add_zero n) = j := Fin.ext rfl
              split_ifs with hcond
              · exact (h (by simpa [hcast] using hcond)).elim
              · rfl
            rw [hW0, mul_zero]
        rw [hfilt]
        refine Finset.sum_bij
          (fun x₁ hx₁ ↦ (⟨x₁.1, (Finset.mem_filter.mp hx₁).2⟩ : {β : K // lam j β = s j}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ a₂ _ h ↦ Subtype.ext
            (congrArg (Subtype.val : {β : K // lam j β = s j} → K) h))
          (fun p _ ↦ ?_)
          (fun x₁ hx₁ ↦ ?_)
        · refine ⟨⟨p.1, mem_eigenvalueFiber_iff.mpr
              (Or.inl ⟨j, Complex.ofReal_inj.mpr (p.2.trans hsj)⟩)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, Subtype.ext rfl⟩
        · have hcast : (j.cast (Nat.add_zero n).symm).cast (Nat.add_zero n) = j := Fin.ext rfl
          have hW_val : W (x₁, j.cast (Nat.add_zero n).symm) =
              w ⟨j, ⟨x₁.1, (Finset.mem_filter.mp hx₁).2⟩⟩ := by
            dsimp only [W]
            have hcond : lam ((j.cast (Nat.add_zero n).symm).cast (Nat.add_zero n)) x₁.1 =
                s ((j.cast (Nat.add_zero n).symm).cast (Nat.add_zero n)) := by
              simpa [hcast] using (Finset.mem_filter.mp hx₁).2
            split_ifs with h'
            · exact congrArg w (Sigma.ext hcast (heq_of_eq (Subtype.ext rfl)))
            · exact (h' hcond).elim
          rw [hW_val]
          rfl
      · have hwj0 : ∀ p : {β : K // lam j β = s j}, w ⟨j, p⟩ = 0 :=
          fun p ↦ hsupp ⟨j, p⟩ hsj
        have hWj0 : ∀ x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ),
            W (x₁, j.cast (Nat.add_zero n).symm) = 0 := by
          intro x₁
          dsimp only [W]
          have hcast : (j.cast (Nat.add_zero n).symm).cast (Nat.add_zero n) = j := Fin.ext rfl
          split_ifs with h
          · exact hsupp _ (by simpa [hcast] using hsj)
          · rfl
        simp only [diagonalInducedInput_entry, hwj0, mul_zero, Finset.sum_const_zero]
        exact Finset.sum_eq_zero fun x₁ _ ↦ by rw [hWj0 x₁, mul_zero]
    have hW0 := hctrl_r r W hW_supp hW_ker
    have hx₀_mem : p₀.2.1 ∈ eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ) :=
      mem_eigenvalueFiber_iff.mpr
        (Or.inl ⟨p₀.1, Complex.ofReal_inj.mpr (p₀.2.2.trans hsp₀)⟩)
    let x₀ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) (r : ℂ) × Fin (n + 2 * 0) :=
      (⟨p₀.2.1, hx₀_mem⟩, p₀.1.cast (Nat.add_zero n).symm)
    have hWx₀ : W x₀ = w p₀ := by
      dsimp only [W, x₀]
      have hcast : (p₀.1.cast (Nat.add_zero n).symm).cast (Nat.add_zero n) = p₀.1 := Fin.ext rfl
      have hcond : lam ((p₀.1.cast (Nat.add_zero n).symm).cast (Nat.add_zero n)) p₀.2.1 =
          s ((p₀.1.cast (Nat.add_zero n).symm).cast (Nat.add_zero n)) := by
        simpa [hcast] using p₀.2.2
      split_ifs with h'
      · exact congrArg w (Sigma.ext hcast (heq_of_eq (Subtype.ext rfl)))
      · exact (h' hcond).elim
    exact hp₀ (hWx₀.symm.trans (congrFun hW0 x₀))
  · let _ : Fintype (eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η) :=
      eigenvalueFiberFintype hfin η
    dsimp only
    rw [ensembleSubDrift_zero_complex_eq_diagonal, isControllable_diagonal_iff]
    intro r W hW_supp hW_ker
    by_contra hW
    obtain ⟨x₀, hx₀⟩ :
        ∃ x₀ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η × Fin (n + 2 * 0), W x₀ ≠ 0 :=
      Function.ne_iff.mp hW
    have hx₀_eq : lam (x₀.2.cast (Nat.add_zero n)) x₀.1.1 = r := by
      by_contra hne
      exact hx₀ (hW_supp x₀ hne)
    let s : Fin n → ℝ := fun j ↦
      if ∃ β : K, lam j β = r then r else lam j x₀.1.1
    have hs : ∀ j : Fin n, ∃ β : K, lam j β = s j := by
      intro j
      dsimp only [s]
      split_ifs with hex
      · exact hex
      · exact ⟨x₀.1.1, rfl⟩
    have hctrl_s := hind s hs
    let _ : ∀ j : Fin n, Fintype {β : K // lam j β = s j} :=
      fun j ↦ (branchPreimageFinite hfin j (s j)).fintype
    dsimp only at hctrl_s
    rw [diagonalInducedDrift_eq_diagonal, isControllable_diagonal_iff] at hctrl_s
    let w : (Σ j : Fin n, {β : K // lam j β = s j}) → ℝ := fun p ↦
      if h : p.2.1 ∈ eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η then
        W (⟨p.2.1, h⟩, p.1.cast (Nat.add_zero n).symm)
      else 0
    have hw_supp : ∀ p : Σ j : Fin n, {β : K // lam j β = s j}, s p.1 ≠ r → w p = 0 := by
      intro p hsp
      dsimp only [w]
      split_ifs with hmem
      · by_contra hne0
        have hlam_eq : lam p.1 p.2.1 = r := by
          by_contra hlam_ne
          have hcast : (p.1.cast (Nat.add_zero n).symm).cast (Nat.add_zero n) = p.1 := Fin.ext rfl
          exact hne0 (hW_supp (⟨p.2.1, hmem⟩, p.1.cast (Nat.add_zero n).symm)
            (by simpa [hcast] using hlam_ne))
        have hex : ∃ β : K, lam p.1 β = r := ⟨p.2.1, hlam_eq⟩
        exact hsp (by simp [s, hex])
      · rfl
    have hw_ker : (diagonalInducedInput lam b s)ᵀ *ᵥ w = 0 := by
      ext k
      have hk := congrFun hW_ker k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ensembleSubInput_def,
        ensembleStackedInput_apply, diagonalDriftMatrix_apply, Pi.zero_apply,
        Fintype.sum_prod_type] at hk ⊢
      have hswap :
          (∑ x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η,
            ∑ x₂ : Fin (n + 2 * 0), b (x₂.cast (Nat.add_zero n)) x₁.1 k * W (x₁, x₂)) =
          ∑ j : Fin n, ∑ x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η,
            b j x₁.1 k * W (x₁, j.cast (Nat.add_zero n).symm) := by
        rw [Finset.sum_comm (f := fun x₁ x₂ ↦ b (x₂.cast (Nat.add_zero n)) x₁.1 k * W (x₁, x₂))]
        refine Finset.sum_bij (fun x₂ _ ↦ x₂.cast (Nat.add_zero n))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg Fin.val h))
          (fun j _ ↦ ⟨j.cast (Nat.add_zero n).symm, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x₂ _ ↦ ?_)
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        have hcast : (x₂.cast (Nat.add_zero n)).cast (Nat.add_zero n).symm = x₂ := Fin.ext rfl
        rw [hcast]
      rw [hswap] at hk
      rw [Fintype.sum_sigma, ← hk]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hsj : s j = r
      · have hfilt_W :
            (∑ x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η,
              b j x₁.1 k * W (x₁, j.cast (Nat.add_zero n).symm)) =
            ∑ x₁ ∈ Finset.univ.filter
              (fun x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η ↦ lam j x₁.1 = s j),
              b j x₁.1 k * W (x₁, j.cast (Nat.add_zero n).symm) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          split_ifs with h
          · rfl
          · have hW0 : W (x₁, j.cast (Nat.add_zero n).symm) = 0 := by
              have hcast : (j.cast (Nat.add_zero n).symm).cast (Nat.add_zero n) = j := Fin.ext rfl
              exact hW_supp _ (by simpa [hcast, hsj] using h)
            rw [hW0, mul_zero]
        have hfilt_w :
            (∑ p : {β : K // lam j β = s j},
              diagonalInducedInput lam b s ⟨j, p⟩ k * w ⟨j, p⟩) =
            ∑ p ∈ Finset.univ.filter
              (fun p : {β : K // lam j β = s j} ↦
                p.1 ∈ eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η),
              diagonalInducedInput lam b s ⟨j, p⟩ k * w ⟨j, p⟩ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with h
          · rfl
          · have hw0 : w ⟨j, p⟩ = 0 := dite_eq_right fun h' ↦ (h h').elim
            rw [hw0, mul_zero]
        rw [hfilt_W, hfilt_w]
        refine Finset.sum_bij
          (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩ :
            eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η))
          (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
          (fun a₁ _ a₂ _ h ↦ Subtype.ext
            (congrArg (Subtype.val : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η → K) h))
          (fun x₁ hx₁ ↦ ?_)
          (fun p hp ↦ ?_)
        · obtain ⟨_, hx₁j⟩ := Finset.mem_filter.mp hx₁
          refine ⟨⟨x₁.1, hx₁j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₁.2⟩, Subtype.ext rfl⟩
        · have hw_val : w ⟨j, p⟩ =
              W (⟨p.1, (Finset.mem_filter.mp hp).2⟩, j.cast (Nat.add_zero n).symm) := by
            dsimp only [w]
            have hp_fib := (Finset.mem_filter.mp hp).2
            split_ifs
            rfl
          rw [hw_val]
          rfl
      · have hwj0 : ∀ p : {β : K // lam j β = s j}, w ⟨j, p⟩ = 0 :=
          fun p ↦ hw_supp ⟨j, p⟩ hsj
        have hWj0 : ∀ x₁ : eigenvalueFiber lam (Fin.elim0) (Fin.elim0) η,
            W (x₁, j.cast (Nat.add_zero n).symm) = 0 := by
          intro x₁
          have hcast : (j.cast (Nat.add_zero n).symm).cast (Nat.add_zero n) = j := Fin.ext rfl
          refine hW_supp _ fun hlam ↦ hsj ?_
          have hlam' : lam j x₁.1 = r := by simpa [hcast] using hlam
          have hex : ∃ β : K, lam j β = r := ⟨x₁.1, hlam'⟩
          simp [s, hex]
        simp only [diagonalInducedInput_entry, hwj0, mul_zero, Finset.sum_const_zero]
        symm
        exact Finset.sum_eq_zero fun x₁ _ ↦ by rw [hWj0 x₁, mul_zero]
    have hw0 := hctrl_s r w hw_supp hw_ker
    have hs_x₀ : s (x₀.2.cast (Nat.add_zero n)) = r := by
      dsimp only [s]
      split_ifs with hex
      · rfl
      · exact (hex ⟨x₀.1.1, hx₀_eq⟩).elim
    let p₀ : Σ j : Fin n, {β : K // lam j β = s j} :=
      ⟨x₀.2.cast (Nat.add_zero n), ⟨x₀.1.1, hx₀_eq.trans hs_x₀.symm⟩⟩
    have hwp₀ : w p₀ = W x₀ := by
      dsimp only [w, p₀]
      have hx₀_fib := x₀.1.2
      split_ifs
      rfl
    exact hx₀ (hwp₀.symm.trans (congrFun hw0 p₀))

end EquivalenceToLi20

/-! ### 3. One-dimensional $s$-separation matrix rank criterion -/

section OneDimSeparationRank

/-- **One-dimensional $s$-separation matrix rank criterion**:
for a one-dimensional RR-ensemble $\dot{x}(t, \beta) = a(\beta) x(t, \beta) + b(\beta)^\top u(t)$
with finite-to-one $a : K \to \mathbb{R}$, the induced finite-dimensional subsystem at $s \in a(K)$
is controllable if and only if the $s$-separation matrix $D(s)$ has full row rank $\kappa(s)$. -/
theorem isControllable_diagonalInduced_one_iff_rank_eq {K : Type*} [TopologicalSpace K]
    [DecidableEq K] {m : Type*} [Fintype m]
    (a : C(K, ℝ)) (b : C(K, m → ℝ))
    (hfin : IsFiniteToOneEigenvalues (fun _ : Fin 1 ↦ a) (Fin.elim0) (Fin.elim0)) (s : ℝ) :
    (let _ : ∀ j : Fin 1, Fintype {β : K // (fun _ : Fin 1 ↦ a) j β = s} :=
      fun j ↦ (branchPreimageFinite hfin j s).fintype
    Matrix.IsControllable
      (diagonalInducedDrift (fun _ : Fin 1 ↦ a) (fun _ ↦ s))
      (diagonalInducedInput (fun _ : Fin 1 ↦ a) (fun _ ↦ b) (fun _ ↦ s))) ↔
    (scalarSeparationMatrix a b s).rank = Nat.card {β : K // a β = s} := by
  let instFib : Fintype {β : K // a β = s} := (branchPreimageFinite hfin 0 s).fintype
  let _ : ∀ j : Fin 1, Fintype {β : K // (fun _ : Fin 1 ↦ a) j β = s} := fun _ ↦ instFib
  dsimp only
  rw [diagonalInducedDrift_eq_diagonal, isControllable_diagonal_iff, Nat.card_eq_fintype_card,
    ← Matrix.rank_transpose]
  have hrank_iff :
      (scalarSeparationMatrix a b s)ᵀ.rank = Fintype.card {β : K // a β = s} ↔
        ∀ w : {β : K // a β = s} → ℝ, (scalarSeparationMatrix a b s)ᵀ *ᵥ w = 0 → w = 0 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (scalarSeparationMatrix a b s)ᵀ.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hrk
    change (scalarSeparationMatrix a b s)ᵀ.rank +
      Module.finrank ℝ (LinearMap.ker (scalarSeparationMatrix a b s)ᵀ.mulVecLin) =
      Fintype.card {β : K // a β = s} at hrk
    have hker0 :
        Module.finrank ℝ (LinearMap.ker (scalarSeparationMatrix a b s)ᵀ.mulVecLin) = 0 ↔
          ∀ w : {β : K // a β = s} → ℝ, (scalarSeparationMatrix a b s)ᵀ *ᵥ w = 0 → w = 0 := by
      rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
      rfl
    rw [← hker0]
    omega
  rw [hrank_iff]
  refine ⟨fun hctrl w hw ↦ ?_, fun hinj r w hsupp hker ↦ ?_⟩
  · let W : (Σ _ : Fin 1, {β : K // a β = s}) → ℝ := fun p ↦ w p.2
    have hW0 := hctrl s W (fun _ hne ↦ (hne rfl).elim) (by
      ext k
      have hk := congrFun hw k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, diagonalInducedInput_entry,
        scalarSeparationMatrix_def, Matrix.of_apply, Pi.zero_apply, Fintype.sum_sigma,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W] at hk ⊢
      exact hk)
    exact funext fun β ↦ congrFun hW0 ⟨0, β⟩
  · by_cases hsr : s = r
    · subst hsr
      have hw0 := hinj (fun β ↦ w ⟨0, β⟩) (by
        ext k
        have hk := congrFun hker k
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, diagonalInducedInput_entry,
          scalarSeparationMatrix_def, Matrix.of_apply, Pi.zero_apply, Fintype.sum_sigma,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hk ⊢
        exact hk)
      ext ⟨j, β⟩
      fin_cases j
      exact congrFun hw0 β
    · ext p
      exact hsupp p hsr

/-- Global form of `isControllable_diagonalInduced_one_iff_rank_eq` over all $s \in a(K)$. -/
theorem forall_isControllable_diagonalInduced_one_iff_rank_eq {K : Type*} [TopologicalSpace K]
    [DecidableEq K] {m : Type*} [Fintype m]
    (a : C(K, ℝ)) (b : C(K, m → ℝ))
    (hfin : IsFiniteToOneEigenvalues (fun _ : Fin 1 ↦ a) (Fin.elim0) (Fin.elim0)) :
    (∀ s ∈ Set.range a,
      let _ : ∀ j : Fin 1, Fintype {β : K // (fun _ : Fin 1 ↦ a) j β = s} :=
        fun j ↦ (branchPreimageFinite hfin j s).fintype
      Matrix.IsControllable
        (diagonalInducedDrift (fun _ : Fin 1 ↦ a) (fun _ ↦ s))
        (diagonalInducedInput (fun _ : Fin 1 ↦ a) (fun _ ↦ b) (fun _ ↦ s))) ↔
    (∀ s ∈ Set.range a,
      (scalarSeparationMatrix a b s).rank = Nat.card {β : K // a β = s}) :=
  forall₂_congr fun s _ ↦ isControllable_diagonalInduced_one_iff_rank_eq a b hfin s

/-- Combined equivalence between subensemble controllability and the $s$-separation matrix
full-row-rank condition $\mathrm{rank}\, D(s) = \kappa(s)$ for one-dimensional RR-ensembles. -/
theorem forall_isControllable_subensemble_one_iff_rank_eq {K : Type*} [TopologicalSpace K]
    [DecidableEq K] {m : Type*} [Fintype m]
    (a : C(K, ℝ)) (b : C(K, m → ℝ))
    (hfin : IsFiniteToOneEigenvalues (fun _ : Fin 1 ↦ a) (Fin.elim0) (Fin.elim0)) :
    (∀ η ∈ complexSpectrumUnion (fun _ : Fin 1 ↦ a) (Fin.elim0) (Fin.elim0),
      let _ : Fintype (eigenvalueFiber (fun _ : Fin 1 ↦ a) (Fin.elim0) (Fin.elim0) η) :=
        eigenvalueFiberFintype hfin η
      Matrix.IsControllable
        (ensembleSubDrift (fun _ : Fin 1 ↦ a) (Fin.elim0) (Fin.elim0) η)
        (ensembleSubInput (fun _ : Fin 1 ↦ a) (Fin.elim0) (Fin.elim0)
          (diagonalDriftMatrix (fun _ : Fin 1 ↦ b)) η)) ↔
    (∀ s ∈ Set.range a,
      (scalarSeparationMatrix a b s).rank = Nat.card {β : K // a β = s}) := by
  rw [isControllable_subensemble_iff_diagonalInduced (fun _ : Fin 1 ↦ a) (fun _ ↦ b) hfin,
    ← forall_isControllable_diagonalInduced_one_iff_rank_eq a b hfin]
  refine ⟨fun h s hs ↦ h (fun _ ↦ s) fun _ ↦ hs, fun h s hs ↦ ?_⟩
  have hseq : s = fun _ : Fin 1 ↦ s 0 := funext fun j ↦ by fin_cases j; rfl
  rw [hseq]
  exact h (s 0) (hs 0)

end OneDimSeparationRank

end Papers.arxiv_2112_14301
