module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import Papers.arxiv_2112_02678.LyapunovFloquet
import TauCeti.Analysis.ODE.Caratheodory

/-!
# CR3BP Defective Monodromy Logarithm and Fundamental Modal Solutions

Formalization of the CR3BP defective Jordan monodromy logarithm and Case 1 (stable) / Case 2
(unstable) fundamental modal decompositions from Section 2.3 and Section 5 of Burnett and Schaub
(`arXiv:2112.02678v1`):
- Defective `2 × 2` Jordan-block monodromy logarithms and matrix exponentials.
- Stable-orbit modal decomposition (two trivial modes + four center modes), LTV modal ODEs, and
  uniform boundedness under zero drift (`c 1 = 0`).
- Unstable-orbit modal decomposition (two trivial + two center + stable + unstable modes), LTV modal
  ODEs, and instability/blow-up when `c 5 ≠ 0` versus `[0, ∞)` boundedness in the non-unstable
  subspace.
- Concrete `6 × 6` witnesses with non-constant periodic `P(τ)` and compiling counterexamples to two
  source discrepancies.

See `Papers.arxiv_2112_02678.CR3BPVariational` for the CR3BP equations of motion, Jacobi integral,
variational Jacobian, symplectic invariance, and `+1` algebraic multiplicity `≥ 2`.

## Main declarations

- **Defective Jordan-block logarithm & drift mode**:
  `Papers.arxiv_2112_02678.exp_jordan2_block`,
  `Papers.arxiv_2112_02678.exp_monodromy_jordan`,
  `Papers.arxiv_2112_02678.exp_smul_drift_of_normalized`,
  `Papers.arxiv_2112_02678.exp_smul_drift_ne_unscaled`,
  `Papers.arxiv_2112_02678.counterexample_cr3bp_drift_scaling`.
- **Stable-orbit CR3BP modal decomposition (Case 1)**:
  `Papers.arxiv_2112_02678.cr3bpStableEta`,
  `Papers.arxiv_2112_02678.cr3bpStableMode`,
  `Papers.arxiv_2112_02678.cr3bpStableMode_def`,
  `Papers.arxiv_2112_02678.cr3bpStableVbar`,
  `Papers.arxiv_2112_02678.cr3bpStableVbar_apply`,
  `Papers.arxiv_2112_02678.complex_eigenvector_iff_real_pair`,
  `Papers.arxiv_2112_02678.hasDerivAt_cr3bpStableEta`,
  `Papers.arxiv_2112_02678.hasDerivAt_cr3bpStableEta_scaled`,
  `Papers.arxiv_2112_02678.hasDerivAt_cr3bpStableMode`,
  `Papers.arxiv_2112_02678.hasDerivAt_cr3bpStable_modal_sum`,
  `Papers.arxiv_2112_02678.cr3bpStableEta_zero_eq_Vbar`,
  `Papers.arxiv_2112_02678.cr3bpStable_initial_condition_iff`,
  `Papers.arxiv_2112_02678.exists_bound_cr3bpStable_of_no_drift`.
- **Unstable-orbit CR3BP modal decomposition (Case 2)**:
  `Papers.arxiv_2112_02678.cr3bpUnstableEta`,
  `Papers.arxiv_2112_02678.cr3bpUnstableMode`,
  `Papers.arxiv_2112_02678.cr3bpUnstableMode_def`,
  `Papers.arxiv_2112_02678.cr3bpUnstableVbar`,
  `Papers.arxiv_2112_02678.cr3bpUnstableVbar_apply`,
  `Papers.arxiv_2112_02678.not_hasDerivAt_cr3bp_eta6_typo`,
  `Papers.arxiv_2112_02678.counterexample_cr3bp_eta6_typo`,
  `Papers.arxiv_2112_02678.hasDerivAt_cr3bpUnstableEta`,
  `Papers.arxiv_2112_02678.hasDerivAt_cr3bpUnstableMode`,
  `Papers.arxiv_2112_02678.hasDerivAt_cr3bpUnstable_modal_sum`,
  `Papers.arxiv_2112_02678.cr3bpUnstableEta_zero_eq_Vbar`,
  `Papers.arxiv_2112_02678.cr3bpUnstable_initial_condition_iff`,
  `Papers.arxiv_2112_02678.tendsto_norm_cr3bpUnstable_atTop`,
  `Papers.arxiv_2112_02678.exists_bound_cr3bpUnstable_nonneg`.
- **Concrete witnesses**:
  `Papers.arxiv_2112_02678.cr3bpStable_fin6_witness`,
  `Papers.arxiv_2112_02678.cr3bpUnstable_fin6_witness`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(`arXiv:2112.02678v1`):
- Section 2.3, Eqs. (35)–(38):
  `exp_jordan2_block`, `exp_monodromy_jordan`, `exp_smul_drift_of_normalized`,
  `exp_smul_drift_ne_unscaled`, `counterexample_cr3bp_drift_scaling`.
- Section 2.3, Eqs. (39)–(43): `cr3bpStableEta`, `cr3bpStableMode`, `cr3bpStableVbar`,
  `complex_eigenvector_iff_real_pair`, `hasDerivAt_cr3bpStableEta`, `hasDerivAt_cr3bpStableMode`,
  `hasDerivAt_cr3bpStable_modal_sum`, `cr3bpStableEta_zero_eq_Vbar`,
  `cr3bpStable_initial_condition_iff`, `exists_bound_cr3bpStable_of_no_drift`.
- Section 2.3, Eqs. (44)–(46) (and Section 5):
  `cr3bpUnstableEta`, `cr3bpUnstableMode`, `cr3bpUnstableVbar`,
  `not_hasDerivAt_cr3bp_eta6_typo`, `counterexample_cr3bp_eta6_typo`,
  `hasDerivAt_cr3bpUnstableEta`, `hasDerivAt_cr3bpUnstableMode`,
  `hasDerivAt_cr3bpUnstable_modal_sum`, `cr3bpUnstableEta_zero_eq_Vbar`,
  `cr3bpUnstable_initial_condition_iff`, `tendsto_norm_cr3bpUnstable_atTop`,
  `exists_bound_cr3bpUnstable_nonneg`.

## Formalization notes

Two minor statement discrepancies in `arXiv:2112.02678v1` are documented in `README.md`
(`## Formalization Notes`) and captured with formal counterexamples and amended theorems:
1. Between Eq. (37) and Eq. (38): `Λ = (1/T) V_m L_m V_m⁻¹` with `(M - I) v₂ = v₁` yields drift
   `exp(τ Λ) v₂ = (τ / T) v₁ + v₂`, whereas Eq. (38) writes `v₁ τ + v₂` (which requires
   `(M - I) v₂ = T v₁`, i.e., `Λ v₂ = v₁`); formalized in `exp_smul_drift_ne_unscaled`,
   `counterexample_cr3bp_drift_scaling`, and `exp_monodromy_jordan`.
2. In Eq. (45f): `\bm{\eta}_6(\tau) = \bm{v}_5 e^{\lambda_6 \tau}` repeats `v₅` instead of `v₆`
   (`not_hasDerivAt_cr3bp_eta6_typo`, `counterexample_cr3bp_eta6_typo`); amended in
   `cr3bpUnstableEta`.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology
open Filter

namespace Papers.arxiv_2112_02678

/-! ### 1. Defective Jordan-Block Logarithm, Matrix Exponential, and Drift Mode -/

section DefectiveJordan

open scoped Matrix.Norms.Operator

private lemma isUnit_det_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma hasDerivAt_linearDrift {n : Type*} [Finite n] (v₁ v₂ : n → ℝ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • v₁ + v₂) v₁ τ := by
  have _ := Fintype.ofFinite n
  have h1 : HasDerivAt (fun s : ℝ ↦ s • v₁) ((1 : ℝ) • v₁) τ :=
    HasDerivAt.smul_const (hasDerivAt_id τ) v₁
  simpa only [one_smul] using h1.add_const v₂

private lemma hasDerivAt_constVec {n : Type*} (v : n → ℝ) (τ : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ v) 0 τ :=
  hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const τ _

private lemma exp_smul_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℝ} (hN : N ^ 2 = 0) (s : ℝ) :
    NormedSpace.exp (s • N) = 1 + s • N := by
  have hpow (k : ℕ) (hk : 2 ≤ k) : (s • N) ^ k = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, smul_pow, hN, smul_zero, zero_mul]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    have hk2 : 2 ≤ k := by rw [Finset.mem_range] at hk; omega
    rw [hpow k hk2, smul_zero]]
  simp [Finset.sum_range_succ]

/-- **Upper-left `2 × 2` Jordan block exponential identity (Eqs. (36)–(37))**:
if `L_m` has upper-left `2 × 2` nilpotent block `[[0, 1], [0, 0]]` in the
basis of `e₀, e₁` and `M_m` preserves the complementary subspace `i ≥ 2`, then
`exp (fromBlocks N M_m)` equals `fromBlocks ([[1, 1], [0, 1]]) (exp M_m)` and at time ratio
`s = τ / T` has `exp ((τ / T) • L_m)` acting by `v₀ ↦ v₀` and `v₁ ↦ (τ / T) • v₀ + v₁`. -/
theorem exp_jordan2_block {k : ℕ} (M_m : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then s else if i = j then 1 else 0
    let N₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (1 : ℝ) else 0
    NormedSpace.exp (s • Matrix.fromBlocks N₂ 0 0 M_m) =
      Matrix.fromBlocks J₂ 0 0 (NormedSpace.exp (s • M_m)) := by
  intro J₂ N₂
  have hN2_sq : N₂ ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N₂, sq, Matrix.mul_apply]
  have hexp2 : NormedSpace.exp (s • N₂) = J₂ := by
    rw [exp_smul_of_sq_eq_zero hN2_sq s]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N₂, J₂]
  rw [Matrix.fromBlocks_smul, smul_zero, smul_zero, Matrix.exp_fromBlocks_diagonal, hexp2]

/-- **Defective monodromy Jordan logarithm and exponential propagation (Eqs. (35)–(38))**:
Let `V_m : Matrix (Fin 6) (Fin 6) ℝ` be invertible with first two columns `v₁, v₂`, let `L_m`
be a `6 × 6` block-diagonal matrix whose upper-left `2 × 2` block is `[[0, 1], [0, 0]]`, and
let `J_m = NormedSpace.exp L_m`, `M = V_m * J_m * V_m⁻¹`, and `Λ = T⁻¹ • (V_m * L_m * V_m⁻¹)`
(`T ≠ 0`). Then:
1. `NormedSpace.exp (T • Λ) = M` and `(M - 1) *ᵥ v₁ = 0`, `(M - 1) *ᵥ v₂ = v₁`.
2. `Λ *ᵥ v₁ = 0` and `Λ *ᵥ v₂ = T⁻¹ • v₁`.
3. `NormedSpace.exp (τ • Λ) *ᵥ v₁ = v₁` and `NormedSpace.exp (τ • Λ) *ᵥ v₂ = (τ / T) • v₁ + v₂`. -/
theorem exp_monodromy_jordan {T : ℝ} (hT : T ≠ 0)
    (V_m : Matrix (Fin 6) (Fin 6) ℝ) (hVm : IsUnit V_m)
    (B : Matrix (Fin 4) (Fin 4) ℝ) :
    let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
    let N₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (1 : ℝ) else 0
    let L_m : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.reindex e e (Matrix.fromBlocks N₂ 0 0 B)
    let J_m : Matrix (Fin 6) (Fin 6) ℝ := NormedSpace.exp L_m
    let M : Matrix (Fin 6) (Fin 6) ℝ := V_m * J_m * V_m⁻¹
    let Λ : Matrix (Fin 6) (Fin 6) ℝ := T⁻¹ • (V_m * L_m * V_m⁻¹)
    let v₁ : Fin 6 → ℝ := V_m.col 0
    let v₂ : Fin 6 → ℝ := V_m.col 1
    NormedSpace.exp (T • Λ) = M ∧
      (M - 1) *ᵥ v₁ = 0 ∧ (M - 1) *ᵥ v₂ = v₁ ∧
      Λ *ᵥ v₁ = 0 ∧ Λ *ᵥ v₂ = T⁻¹ • v₁ ∧
      (∀ τ : ℝ, NormedSpace.exp (τ • Λ) *ᵥ v₁ = v₁) ∧
      (∀ τ : ℝ, NormedSpace.exp (τ • Λ) *ᵥ v₂ = (τ / T) • v₁ + v₂) := by
  intro e N₂ L_m J_m M Λ v₁ v₂
  have hVm_det : IsUnit V_m.det := isUnit_det_of_isUnit hVm
  have he_map (s : ℝ) (X : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) :
      NormedSpace.exp (s • Matrix.reindex e e X) =
        Matrix.reindex e e (NormedSpace.exp (s • X)) := by
    let φ : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ →+* Matrix (Fin 6) (Fin 6) ℝ :=
      (Matrix.reindexAlgEquiv ℝ ℝ e).toRingHom
    have hcont : Continuous φ :=
      continuous_matrix fun i j ↦
        (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
    have hsm : s • Matrix.reindex e e X = φ (s • X) := by
      ext i j; simp [φ, Matrix.reindex_apply]
    rw [hsm]
    exact (NormedSpace.map_exp φ hcont (s • X)).symm
  have hexp_s (s : ℝ) :
      NormedSpace.exp (s • Λ) =
        V_m * Matrix.reindex e e
          (Matrix.fromBlocks (Matrix.of fun i j : Fin 2 ↦
            if i = 0 ∧ j = 1 then s / T else if i = j then 1 else 0) 0 0
            (NormedSpace.exp ((s / T) • B))) * V_m⁻¹ := by
    have hsΛ : s • Λ = V_m * ((s / T) • L_m) * V_m⁻¹ := by
      dsimp only [Λ]
      rw [smul_smul, div_eq_mul_inv, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsΛ, Matrix.exp_conj V_m _ hVm]
    congr 1
    dsimp only [L_m]
    rw [he_map (s / T) (Matrix.fromBlocks N₂ 0 0 B), exp_jordan2_block B (s / T)]
  have hTΛ : NormedSpace.exp (T • Λ) = M := by
    have hT1 : T • Λ = V_m * L_m * V_m⁻¹ := by
      dsimp only [Λ]
      rw [smul_smul, mul_inv_cancel₀ hT, one_smul]
    rw [hT1, Matrix.exp_conj V_m L_m hVm]
  have hv₁_eq : v₁ = V_m *ᵥ Pi.single 0 1 := by ext i; simp [v₁]
  have hv₂_eq : v₂ = V_m *ᵥ Pi.single 1 1 := by ext i; simp [v₂]
  have hinv_e0 : V_m⁻¹ *ᵥ v₁ = Pi.single 0 1 := by
    rw [hv₁_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVm_det, Matrix.one_mulVec]
  have hinv_e1 : V_m⁻¹ *ᵥ v₂ = Pi.single 1 1 := by
    rw [hv₂_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVm_det, Matrix.one_mulVec]
  have he0_symm : e.symm (0 : Fin 6) = Sum.inl 0 := by
    simpa [e] using (finSumFinEquiv_symm_apply_castAdd (m := 2) (n := 4) 0)
  have he1_symm : e.symm (1 : Fin 6) = Sum.inl 1 := by
    simpa [e] using (finSumFinEquiv_symm_apply_castAdd (m := 2) (n := 4) 1)
  have he0_iff (i : Fin 6) : e.symm i = Sum.inl 0 ↔ i = 0 := by
    rw [← show e (Sum.inl 0) = (0 : Fin 6) from
      by simpa [e] using (finSumFinEquiv_apply_left (m := 2) (n := 4) 0)]
    exact e.symm_apply_eq
  have he1_iff (i : Fin 6) : e.symm i = Sum.inl 1 ↔ i = 1 := by
    rw [← show e (Sum.inl 1) = (1 : Fin 6) from
      by simpa [e] using (finSumFinEquiv_apply_left (m := 2) (n := 4) 1)]
    exact e.symm_apply_eq
  have hLm_e0 : L_m *ᵥ Pi.single 0 1 = 0 := by
    ext i
    have hcases : ∀ x : Fin 2 ⊕ Fin 4, Matrix.fromBlocks N₂ 0 0 B x (Sum.inl 0) = 0 := by
      rintro (a | b)
      · fin_cases a <;> simp [N₂]
      · simp
    simpa [L_m, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, he0_symm] using hcases (e.symm i)
  have hLm_e1 : L_m *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
    ext i
    have hcases : ∀ x : Fin 2 ⊕ Fin 4,
        Matrix.fromBlocks N₂ 0 0 B x (Sum.inl 1) = if x = Sum.inl 0 then 1 else 0 := by
      rintro (a | b)
      · fin_cases a <;> simp [N₂]
      · simp
    simp only [L_m, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, he1_symm, hcases (e.symm i), he0_iff i, Pi.single_apply]
  have hΛv₁ : Λ *ᵥ v₁ = 0 := by
    dsimp only [Λ]
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hinv_e0, ← Matrix.mulVec_mulVec, hLm_e0,
      Matrix.mulVec_zero, smul_zero]
  have hΛv₂ : Λ *ᵥ v₂ = T⁻¹ • v₁ := by
    dsimp only [Λ]
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hinv_e1, ← Matrix.mulVec_mulVec, hLm_e1,
      ← hv₁_eq]
  have hexp_s_v₁ (s : ℝ) : NormedSpace.exp (s • Λ) *ᵥ v₁ = v₁ := by
    rw [hexp_s s, ← Matrix.mulVec_mulVec, hinv_e0, ← Matrix.mulVec_mulVec]
    have hblock :
        Matrix.reindex e e (Matrix.fromBlocks (Matrix.of fun i j : Fin 2 ↦
            if i = 0 ∧ j = 1 then s / T else if i = j then 1 else 0) 0 0
            (NormedSpace.exp ((s / T) • B))) *ᵥ Pi.single 0 (1 : ℝ) = Pi.single 0 1 := by
      ext i
      have hcases : ∀ x : Fin 2 ⊕ Fin 4,
          Matrix.fromBlocks (Matrix.of fun i j : Fin 2 ↦
              if i = 0 ∧ j = 1 then s / T else if i = j then 1 else 0) 0 0
              (NormedSpace.exp ((s / T) • B)) x (Sum.inl 0) = if x = Sum.inl 0 then 1 else 0 := by
        rintro (a | b)
        · fin_cases a <;> simp
        · simp
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, he0_symm, hcases (e.symm i), he0_iff i, Pi.single_apply]
    rw [hblock, ← hv₁_eq]
  have hexp_s_v₂ (s : ℝ) : NormedSpace.exp (s • Λ) *ᵥ v₂ = (s / T) • v₁ + v₂ := by
    rw [hexp_s s, ← Matrix.mulVec_mulVec, hinv_e1, ← Matrix.mulVec_mulVec]
    have hblock :
        Matrix.reindex e e (Matrix.fromBlocks (Matrix.of fun i j : Fin 2 ↦
            if i = 0 ∧ j = 1 then s / T else if i = j then 1 else 0) 0 0
            (NormedSpace.exp ((s / T) • B))) *ᵥ Pi.single 1 (1 : ℝ) =
          (s / T) • Pi.single 0 1 + Pi.single 1 1 := by
      ext i
      have hcases : ∀ x : Fin 2 ⊕ Fin 4,
          Matrix.fromBlocks (Matrix.of fun i j : Fin 2 ↦
              if i = 0 ∧ j = 1 then s / T else if i = j then 1 else 0) 0 0
              (NormedSpace.exp ((s / T) • B)) x (Sum.inl 1) =
            (s / T) * (if x = Sum.inl 0 then 1 else 0) + (if x = Sum.inl 1 then 1 else 0) := by
        rintro (a | b)
        · fin_cases a <;> simp
        · simp
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he1_symm,
        hcases (e.symm i), he0_iff i, he1_iff i, Pi.single_apply]
    rw [hblock, Matrix.mulVec_add, Matrix.mulVec_smul, ← hv₁_eq, ← hv₂_eq]
  have hM_v₁ : (M - 1) *ᵥ v₁ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hTΛ, hexp_s_v₁ T, sub_self]
  have hM_v₂ : (M - 1) *ᵥ v₂ = v₁ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hTΛ, hexp_s_v₂ T, div_self hT, one_smul,
      add_sub_cancel_right]
  exact ⟨hTΛ, hM_v₁, hM_v₂, hΛv₁, hΛv₂, hexp_s_v₁, hexp_s_v₂⟩

/-- **Normalized drift-mode exponential propagation (Eq. (38))**:
when the generalized eigenvector `v₂` is normalized so that `Λ *ᵥ v₁ = 0` and `Λ *ᵥ v₂ = v₁`
(equivalently `(M - 1) *ᵥ v₂ = T • v₁`), `exp (τ • Λ) *ᵥ v₂ = τ • v₁ + v₂`. -/
theorem exp_smul_drift_of_normalized {n : Type*} [Fintype n] [DecidableEq n]
    {Λ : Matrix n n ℝ} {v₁ v₂ : n → ℝ} (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = v₁) (τ : ℝ) :
    NormedSpace.exp (τ • Λ) *ᵥ v₂ = τ • v₁ + v₂ := by
  let y : ℝ → n → ℝ := fun s ↦ s • v₁ + v₂
  have hy_deriv : ∀ s, HasDerivAt y (Λ *ᵥ y s) s := fun s ↦ by
    refine (hasDerivAt_linearDrift v₁ v₂ s).congr_deriv ?_
    simp only [y, Matrix.mulVec_add, Matrix.mulVec_smul, hv₁, hv₂, smul_zero, zero_add]
  have hexp_deriv : ∀ s, HasDerivAt (fun u ↦ NormedSpace.exp (u • Λ) *ᵥ v₂)
      (Λ *ᵥ (NormedSpace.exp (s • Λ) *ᵥ v₂)) s := fun s ↦ by
    let ev : Matrix n n ℝ →L[ℝ] (n → ℝ) := ((Matrix.mulVecBilin ℝ ℝ).flip v₂).toContinuousLinearMap
    have hd := ev.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Λ s)
    refine hd.congr_deriv ?_
    simp [ev, Matrix.mulVec_mulVec]
    rfl
  let L₀ : Matrix n n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by ext v i; simp
      map_smul' := fun r M ↦ by ext v i; simp }
  let L : Matrix n n ℝ →L[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) := L₀.toContinuousLinearMap
  have h_eq : (fun u ↦ NormedSpace.exp (u • Λ) *ᵥ v₂) = y :=
    (continuous_const (y := L Λ)).eq_of_hasDerivAt_clm_apply
      (fun s ↦ by simpa [L, L₀] using hexp_deriv s)
      (fun s ↦ by simpa [L, L₀] using hy_deriv s) (t₀ := 0)
      (by simp [y, NormedSpace.exp_zero, Matrix.one_mulVec])
  exact congrFun h_eq τ

/-- **Universal drift-scaling failure theorem (Eqs. (37) vs (38))**:
whenever `Λ *ᵥ v₁ = 0`, `Λ *ᵥ v₂ = T⁻¹ • v₁` with `T ∉ {0, 1}` and `v₁ ≠ 0`,
`τ ↦ τ • v₁ + v₂` fails the LTI ODE `z' = Λ *ᵥ z` everywhere and
`exp (τ • Λ) *ᵥ v₂ ≠ τ • v₁ + v₂` for every `τ ≠ 0`. -/
theorem exp_smul_drift_ne_unscaled {n : Type*} [Fintype n] [DecidableEq n]
    {Λ : Matrix n n ℝ} {v₁ v₂ : n → ℝ} {T : ℝ} (hT0 : T ≠ 0) (hT1 : T ≠ 1)
    (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = T⁻¹ • v₁) (hv₁_ne : v₁ ≠ 0) :
    (∀ τ : ℝ, ¬ HasDerivAt (fun s : ℝ ↦ s • v₁ + v₂) (Λ *ᵥ (τ • v₁ + v₂)) τ) ∧
      (∀ τ : ℝ, τ ≠ 0 → NormedSpace.exp (τ • Λ) *ᵥ v₂ ≠ τ • v₁ + v₂) := by
  refine ⟨fun τ hderiv ↦ ?_, fun τ hτ heq ↦ ?_⟩
  · have huniq := (hasDerivAt_linearDrift v₁ v₂ τ).unique hderiv
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv₁, hv₂, smul_zero, zero_add] at huniq
    have hzero : (1 - T⁻¹) • v₁ = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.mpr huniq
    rcases smul_eq_zero.mp hzero with hc | hv
    · exact hT1 (inv_eq_one.mp (sub_eq_zero.mp hc).symm)
    · exact hv₁_ne hv
  · have hv₁' : (T • Λ) *ᵥ v₁ = 0 := by rw [Matrix.smul_mulVec, hv₁, smul_zero]
    have hv₂' : (T • Λ) *ᵥ v₂ = v₁ := by
      rw [Matrix.smul_mulVec, hv₂, smul_smul, mul_inv_cancel₀ hT0, one_smul]
    have hexp := exp_smul_drift_of_normalized hv₁' hv₂' (τ / T)
    rw [smul_smul, div_mul_cancel₀ τ hT0] at hexp
    rw [hexp] at heq
    have hsmul : (τ / T) • v₁ = τ • v₁ := add_right_cancel heq
    have hzero : (τ / T - τ) • v₁ = 0 := by rw [sub_smul, hsmul, sub_self]
    rcases smul_eq_zero.mp hzero with hc | hv
    · have hfac : τ * (1 - T) = 0 := by
        have h1 : τ / T - τ = τ * (1 - T) / T := by field_simp [hT0]
        rw [h1, div_eq_zero_iff] at hc
        exact hc.resolve_right hT0
      rcases mul_eq_zero.mp hfac with hτ0 | hT1'
      · exact hτ hτ0
      · exact hT1 (sub_eq_zero.mp hT1').symm
    · exact hv₁_ne hv

/-- **Counterexample #1 (Eqs. (37) vs (38))**:
When `M = V_m J_m V_m⁻¹` has `(M - I) v₂ = v₁` and `Λ = T⁻¹ L` (`exp (T Λ) = M`) for `T = 2`
(indeed for any `T ≠ 0, T ≠ 1`), the unscaled curve `η₂(τ) = τ • v₁ + v₂` written in
Eq. (38) fails `η₂'(τ) = Λ *ᵥ η₂(τ)` and differs from `exp (1 • Λ) *ᵥ v₂` at
`τ = 1`. -/
theorem counterexample_cr3bp_drift_scaling :
    let T : ℝ := 2
    let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
    let N₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (1 : ℝ) else 0
    let L : Matrix (Fin 6) (Fin 6) ℝ := Matrix.reindex e e (Matrix.fromBlocks N₂ 0 0 0)
    let M : Matrix (Fin 6) (Fin 6) ℝ := NormedSpace.exp L
    let Λ : Matrix (Fin 6) (Fin 6) ℝ := T⁻¹ • L
    let v₁ : Fin 6 → ℝ := Pi.single 0 1
    let v₂ : Fin 6 → ℝ := Pi.single 1 1
    let η₂Unscaled : ℝ → Fin 6 → ℝ := fun τ ↦ τ • v₁ + v₂
    IsUnit M ∧ NormedSpace.exp (T • Λ) = M ∧
      (M - 1) *ᵥ v₁ = 0 ∧ (M - 1) *ᵥ v₂ = v₁ ∧
      (∀ τ : ℝ, ¬ HasDerivAt η₂Unscaled (Λ *ᵥ η₂Unscaled τ) τ) ∧
      η₂Unscaled 1 ≠ NormedSpace.exp ((1 : ℝ) • Λ) *ᵥ v₂ := by
  intro T e N₂ L M Λ v₁ v₂ η₂Unscaled
  have hJ := exp_monodromy_jordan (by norm_num : (2 : ℝ) ≠ 0) (1 : Matrix (Fin 6) (Fin 6) ℝ)
    isUnit_one (0 : Matrix (Fin 4) (Fin 4) ℝ)
  simp only [Matrix.one_mul, inv_one, Matrix.mul_one] at hJ
  obtain ⟨hTΛ, hMv₁, hMv₂, hΛv₁, hΛv₂, _, hexpv₂⟩ := hJ
  have hv₁_eq : (1 : Matrix (Fin 6) (Fin 6) ℝ).col 0 = v₁ := by
    ext i; fin_cases i <;> simp [v₁]
  have hv₂_eq : (1 : Matrix (Fin 6) (Fin 6) ℝ).col 1 = v₂ := by
    ext i; fin_cases i <;> simp [v₂]
  rw [hv₁_eq] at hMv₁ hMv₂ hΛv₁ hΛv₂ hexpv₂
  rw [hv₂_eq] at hMv₂ hΛv₂ hexpv₂
  refine ⟨Matrix.isUnit_exp L, hTΛ, hMv₁, hMv₂, fun τ hderiv ↦ ?_, fun heq ↦ ?_⟩
  · have huniq := (hasDerivAt_linearDrift v₁ v₂ τ).unique hderiv
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hΛv₁, hΛv₂, smul_zero, zero_add] at huniq
    have h0 := congrFun huniq 0
    simp [v₁] at h0
  · rw [hexpv₂ 1] at heq
    have h0 := congrFun heq 0
    simp [η₂Unscaled, v₁, v₂] at h0

end DefectiveJordan

/-! ### 4. Stable-Orbit CR3BP Fundamental Modal Decomposition (Case 1) -/

section StableModes

/-- Equivalence between complex conjugate eigenpairs `Λ_ℂ (vR ± i vI) = (± i ω) (vR ± i vI)`
for a real matrix `Λ` and the real `2 × 2` rotation action `Λ vR = -ω vI`, `Λ vI = ω vR`. -/
theorem complex_eigenvector_iff_real_pair {n : Type*} [Fintype n]
    (Λ : Matrix n n ℝ) (vR vI : n → ℝ) (ω : ℝ) :
    ((Λ.map (Complex.ofRealHom)) *ᵥ (fun j ↦ (vR j : ℂ) + Complex.I * (vI j : ℂ)) =
        (Complex.I * (ω : ℂ)) • (fun j ↦ (vR j : ℂ) + Complex.I * (vI j : ℂ))) ↔
      (Λ *ᵥ vR = -(ω • vI) ∧ Λ *ᵥ vI = ω • vR) := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hre := congrArg Complex.re (congrFun h i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Pi.smul_apply, smul_eq_mul, Complex.re_sum] at hre
      have hre' : ∑ j, Λ i j * vR j = -(ω * vI i) := by
        simpa [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im] using hre
      simpa [Matrix.mulVec, dotProduct] using hre'
    · have him := congrArg Complex.im (congrFun h i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Pi.smul_apply, smul_eq_mul, Complex.im_sum] at him
      have him' : ∑ j, Λ i j * vI j = ω * vR i := by
        simpa [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im] using him
      simpa [Matrix.mulVec, dotProduct] using him'
  · rintro ⟨hR, hI⟩
    ext i
    have hRi := congrFun hR i
    have hIi := congrFun hI i
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hRi hIi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Pi.smul_apply, smul_eq_mul]
    have hsplit : ∑ j, (Λ i j : ℂ) * ((vR j : ℂ) + Complex.I * (vI j : ℂ)) =
        ((∑ j, Λ i j * vR j : ℝ) : ℂ) + Complex.I * ((∑ j, Λ i j * vI j : ℝ) : ℂ) := by
      push_cast
      simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    rw [hsplit, hRi, hIi]
    push_cast
    ring_nf
    simp [Complex.I_sq]

/-- The six LTI fundamental modes `η₁(τ), ..., η₆(τ)` for Case 1 (stable CR3BP orbit: two trivial
modes + four center modes, Eq. (41)). -/
noncomputable def cr3bpStableEta
    (v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ) (ω₁ ω₂ : ℝ) (i : Fin 6) (τ : ℝ) : Fin 6 → ℝ :=
  match i with
  | 0 => v₁
  | 1 => τ • v₁ + v₂
  | 2 => (2 : ℝ) • (Real.cos (ω₁ * τ) • vR₁ - Real.sin (ω₁ * τ) • vI₁)
  | 3 => (-2 : ℝ) • (Real.sin (ω₁ * τ) • vR₁ + Real.cos (ω₁ * τ) • vI₁)
  | 4 => (2 : ℝ) • (Real.cos (ω₂ * τ) • vR₂ - Real.sin (ω₂ * τ) • vI₂)
  | 5 => (-2 : ℝ) • (Real.sin (ω₂ * τ) • vR₂ + Real.cos (ω₂ * τ) • vI₂)

/-- Unfolded formula for `cr3bpStableEta`. -/
theorem cr3bpStableEta_def
    (v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ) (ω₁ ω₂ : ℝ) (i : Fin 6) (τ : ℝ) :
    cr3bpStableEta v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i τ =
      match i with
      | 0 => v₁
      | 1 => τ • v₁ + v₂
      | 2 => (2 : ℝ) • (Real.cos (ω₁ * τ) • vR₁ - Real.sin (ω₁ * τ) • vI₁)
      | 3 => (-2 : ℝ) • (Real.sin (ω₁ * τ) • vR₁ + Real.cos (ω₁ * τ) • vI₁)
      | 4 => (2 : ℝ) • (Real.cos (ω₂ * τ) • vR₂ - Real.sin (ω₂ * τ) • vI₂)
      | 5 => (-2 : ℝ) • (Real.sin (ω₂ * τ) • vR₂ + Real.cos (ω₂ * τ) • vI₂) := by rfl

/-- The six rotating-frame fundamental modes `ψ_i(τ) = P(τ) *ᵥ η_i(τ)` for Case 1
(Eq. (40)). -/
noncomputable def cr3bpStableMode
    (P : ℝ → Matrix (Fin 6) (Fin 6) ℝ)
    (v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ) (ω₁ ω₂ : ℝ) (i : Fin 6) (τ : ℝ) : Fin 6 → ℝ :=
  P τ *ᵥ cr3bpStableEta v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i τ

/-- Unfolded formula for `cr3bpStableMode`. -/
@[simp, grind =] theorem cr3bpStableMode_def
    (P : ℝ → Matrix (Fin 6) (Fin 6) ℝ)
    (v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ) (ω₁ ω₂ : ℝ) (i : Fin 6) (τ : ℝ) :
    cr3bpStableMode P v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i τ =
      P τ *ᵥ cr3bpStableEta v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i τ := by rfl

/-- The real initial modal matrix `[Vbar]` for Case 1 (Eq. (43)):
columns `[v₁, v₂, 2 vR₁, -2 vI₁, 2 vR₂, -2 vI₂]`. -/
def cr3bpStableVbar (v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r c ↦
    match c with
    | 0 => v₁ r
    | 1 => v₂ r
    | 2 => 2 * vR₁ r
    | 3 => -2 * vI₁ r
    | 4 => 2 * vR₂ r
    | 5 => -2 * vI₂ r

/-- Entrywise evaluation of `cr3bpStableVbar`. -/
@[simp, grind =] theorem cr3bpStableVbar_apply
    (v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ) (r c : Fin 6) :
    cr3bpStableVbar v₁ v₂ vR₁ vI₁ vR₂ vI₂ r c =
      match c with
      | 0 => v₁ r | 1 => v₂ r | 2 => 2 * vR₁ r
      | 3 => -2 * vI₁ r | 4 => 2 * vR₂ r | 5 => -2 * vI₂ r := by rfl

private lemma hasDerivAt_mul_const_left (ω τ : ℝ) : HasDerivAt (fun s : ℝ ↦ ω * s) ω τ := by
  have h : HasDerivAt (fun s : ℝ ↦ ω * s) (ω * 1) τ := (hasDerivAt_id τ).const_mul ω
  simpa only [mul_one] using h

private lemma hasDerivAt_centerCos {n : Type*} [Fintype n]
    {Λ : Matrix n n ℝ} {vR vI : n → ℝ} {ω : ℝ}
    (hR : Λ *ᵥ vR = -(ω • vI)) (hI : Λ *ᵥ vI = ω • vR) (τ : ℝ) :
    HasDerivAt (fun s ↦ (2 : ℝ) • (Real.cos (ω * s) • vR - Real.sin (ω * s) • vI))
      (Λ *ᵥ ((2 : ℝ) • (Real.cos (ω * τ) • vR - Real.sin (ω * τ) • vI))) τ := by
  have hlin := hasDerivAt_mul_const_left ω τ
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * τ) * ω) τ :=
    (Real.hasDerivAt_cos (ω * τ)).comp τ hlin
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * τ) * ω) τ :=
    (Real.hasDerivAt_sin (ω * τ)).comp τ hlin
  refine (((hcos.smul_const vR).sub (hsin.smul_const vI)).const_smul (2 : ℝ)).congr_deriv ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hR, hI]
  ext j; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring

private lemma hasDerivAt_centerSin {n : Type*} [Fintype n]
    {Λ : Matrix n n ℝ} {vR vI : n → ℝ} {ω : ℝ}
    (hR : Λ *ᵥ vR = -(ω • vI)) (hI : Λ *ᵥ vI = ω • vR) (τ : ℝ) :
    HasDerivAt (fun s ↦ (-2 : ℝ) • (Real.sin (ω * s) • vR + Real.cos (ω * s) • vI))
      (Λ *ᵥ ((-2 : ℝ) • (Real.sin (ω * τ) • vR + Real.cos (ω * τ) • vI))) τ := by
  have hlin := hasDerivAt_mul_const_left ω τ
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * τ) * ω) τ :=
    (Real.hasDerivAt_cos (ω * τ)).comp τ hlin
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * τ) * ω) τ :=
    (Real.hasDerivAt_sin (ω * τ)).comp τ hlin
  refine (((hsin.smul_const vR).add (hcos.smul_const vI)).const_smul (-2 : ℝ)).congr_deriv ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hR, hI]
  ext j; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- **Every Case 1 LTI mode `cr3bpStableEta` solves `z' = Λ *ᵥ z`** (with normalized drift
`Λ v₂ = v₁`). -/
theorem hasDerivAt_cr3bpStableEta
    {Λ : Matrix (Fin 6) (Fin 6) ℝ} {v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ} {ω₁ ω₂ : ℝ}
    (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = v₁)
    (hR₁ : Λ *ᵥ vR₁ = -(ω₁ • vI₁)) (hI₁ : Λ *ᵥ vI₁ = ω₁ • vR₁)
    (hR₂ : Λ *ᵥ vR₂ = -(ω₂ • vI₂)) (hI₂ : Λ *ᵥ vI₂ = ω₂ • vR₂)
    (i : Fin 6) (τ : ℝ) :
    HasDerivAt (cr3bpStableEta v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i)
      (Λ *ᵥ cr3bpStableEta v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i τ) τ := by
  fin_cases i
  · change HasDerivAt (fun _ : ℝ ↦ v₁) (Λ *ᵥ v₁) τ
    rw [hv₁]; exact hasDerivAt_constVec v₁ τ
  · refine (hasDerivAt_linearDrift v₁ v₂ τ).congr_deriv ?_
    simp [cr3bpStableEta, Matrix.mulVec_add, Matrix.mulVec_smul, hv₁, hv₂]
  · exact hasDerivAt_centerCos hR₁ hI₁ τ
  · exact hasDerivAt_centerSin hR₁ hI₁ τ
  · exact hasDerivAt_centerCos hR₂ hI₂ τ
  · exact hasDerivAt_centerSin hR₂ hI₂ τ

/-- **`(1/T)`-scaled drift-mode variant**: if `Λ *ᵥ v₂ = T⁻¹ • v₁` (`T ≠ 0`), then
`τ ↦ (τ / T) • v₁ + v₂` solves `z' = Λ *ᵥ z`, while modes `0, 2, 3, 4, 5` match
`cr3bpStableEta`. -/
theorem hasDerivAt_cr3bpStableEta_scaled
    {Λ : Matrix (Fin 6) (Fin 6) ℝ} {v₁ v₂ : Fin 6 → ℝ} {T : ℝ} (hT : T ≠ 0)
    (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = T⁻¹ • v₁) (τ : ℝ) :
    HasDerivAt (fun s ↦ (s / T) • v₁ + v₂) (Λ *ᵥ ((τ / T) • v₁ + v₂)) τ := by
  have : T ≠ 0 := hT
  have hd : HasDerivAt (fun s ↦ (s / T) • v₁ + v₂) (T⁻¹ • v₁) τ := by
    have hs : HasDerivAt (fun s : ℝ ↦ s / T) T⁻¹ τ := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) τ := (hasDerivAt_id τ).div_const T
      simpa only [one_div] using hdiv
    exact (hs.smul_const v₁).add_const v₂
  refine hd.congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv₁, hv₂, smul_zero, zero_add]

/-- At `τ = 0`, the columns of `cr3bpStableEta` coincide with the columns of `cr3bpStableVbar`
(Eq. (43)). -/
@[simp] theorem cr3bpStableEta_zero_eq_Vbar
    (v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ) (ω₁ ω₂ : ℝ) (i : Fin 6) :
    cr3bpStableEta v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i 0 =
      (cr3bpStableVbar v₁ v₂ vR₁ vI₁ vR₂ vI₂).col i := by
  fin_cases i <;> ext j <;> simp [cr3bpStableEta, cr3bpStableVbar]

/-- **Case 1 LTV fundamental modal ODE (Eqs. (38), (40))**:
under `P'(τ) = A(τ) P(τ) - P(τ) Λ` with invertible `P(τ)`, each Case 1 modal solution
`ψ_i(τ) = P(τ) η_i(τ)` solves the linearized CR3BP LTV ODE `ψ_i'(τ) = A(τ) ψ_i(τ)`. -/
theorem hasDerivAt_cr3bpStableMode
    {A P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Λ : Matrix (Fin 6) (Fin 6) ℝ} {τ : ℝ}
    (hP : HasDerivAt P (A τ * P τ - P τ * Λ) τ) (hP_unit : IsUnit (P τ))
    {v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ} {ω₁ ω₂ : ℝ}
    (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = v₁)
    (hR₁ : Λ *ᵥ vR₁ = -(ω₁ • vI₁)) (hI₁ : Λ *ᵥ vI₁ = ω₁ • vR₁)
    (hR₂ : Λ *ᵥ vR₂ = -(ω₂ • vI₂)) (hI₂ : Λ *ᵥ vI₂ = ω₂ • vR₂) (i : Fin 6) :
    HasDerivAt (fun s ↦ cr3bpStableMode P v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i s)
      (A τ *ᵥ cr3bpStableMode P v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i τ) τ := by
  have heta := hasDerivAt_cr3bpStableEta hv₁ hv₂ hR₁ hI₁ hR₂ hI₂ i τ
  exact (hasDerivAt_lf_transform_iff hP_unit hP heta.differentiableAt).mpr heta

/-- **Case 1 LTV modal superposition ODE (Eq. (38))**: any linear combination
`δx(τ) = ∑ i, c i • ψ_i(τ)` of Case 1 CR3BP modes solves `δx'(τ) = A(τ) δx(τ)`. -/
theorem hasDerivAt_cr3bpStable_modal_sum
    {A P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Λ : Matrix (Fin 6) (Fin 6) ℝ} {τ : ℝ}
    (hP : HasDerivAt P (A τ * P τ - P τ * Λ) τ) (hP_unit : IsUnit (P τ))
    {v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ} {ω₁ ω₂ : ℝ}
    (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = v₁)
    (hR₁ : Λ *ᵥ vR₁ = -(ω₁ • vI₁)) (hI₁ : Λ *ᵥ vI₁ = ω₁ • vR₁)
    (hR₂ : Λ *ᵥ vR₂ = -(ω₂ • vI₂)) (hI₂ : Λ *ᵥ vI₂ = ω₂ • vR₂) (c : Fin 6 → ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin 6, c i • cr3bpStableMode P v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i s)
      (A τ *ᵥ ∑ i : Fin 6, c i • cr3bpStableMode P v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i τ) τ := by
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_cr3bpStableMode hP hP_unit hv₁ hv₂ hR₁ hI₁ hR₂ hI₂ i).const_smul (c i)
  refine hsum.congr_deriv ?_
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_smul _ _ _).symm

/-- **Case 1 modal constants inversion formula (Eq. (42))**:
when `P 0 = 1` and `IsUnit Vbar`, `∑ i, c i • ψ_i(0) = δx₀ ↔ c = Vbar⁻¹ *ᵥ δx₀`. -/
theorem cr3bpStable_initial_condition_iff
    {P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} (hP0 : P 0 = 1)
    {v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ} (ω₁ ω₂ : ℝ)
    (hV : IsUnit (cr3bpStableVbar v₁ v₂ vR₁ vI₁ vR₂ vI₂)) (c δx₀ : Fin 6 → ℝ) :
    (∑ i : Fin 6, c i • cr3bpStableMode P v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i 0) = δx₀ ↔
      c = (cr3bpStableVbar v₁ v₂ vR₁ vI₁ vR₂ vI₂)⁻¹ *ᵥ δx₀ := by
  let Vbar := cr3bpStableVbar v₁ v₂ vR₁ vI₁ vR₂ vI₂
  have hsum : (∑ i : Fin 6, c i • cr3bpStableMode P v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i 0) =
      Vbar *ᵥ c := by
    ext r
    simp only [cr3bpStableMode, hP0, Matrix.one_mulVec, cr3bpStableEta_zero_eq_Vbar,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.col_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  have hVdet : IsUnit Vbar.det := isUnit_det_of_isUnit hV
  constructor
  · intro hc
    calc
      c = (1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ c := (Matrix.one_mulVec _).symm
      _ = (Vbar⁻¹ * Vbar) *ᵥ c := by rw [Matrix.nonsing_inv_mul _ hVdet]
      _ = Vbar⁻¹ *ᵥ (Vbar *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Vbar⁻¹ *ᵥ δx₀ := by rw [hc]
  · intro hc
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVdet, Matrix.one_mulVec]

private lemma periodic_norm_bound
    {P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} (hPcont : Continuous P) {T : ℝ} (hT : 0 < T)
    (hPper : Function.Periodic P T) :
    ∃ MP ≥ 0, ∀ τ : ℝ, ‖P τ‖ ≤ MP := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hPcont.continuousOn (s := Set.Icc 0 T))
  refine ⟨max K 0, le_max_right K 0, fun τ ↦ ?_⟩
  set k : ℤ := ⌊τ / T⌋
  set r : ℝ := τ - (k : ℝ) * T
  have hr0 : 0 ≤ r := by
    have hle := mul_le_mul_of_nonneg_right (Int.floor_le (τ / T)) hT.le
    rw [div_mul_cancel₀ τ hT.ne'] at hle; dsimp only [r]; linarith
  have hrT : r ≤ T := by
    have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (τ / T)) hT
    rw [div_mul_cancel₀ τ hT.ne'] at hlt; dsimp only [r]; linarith
  have hτ : τ = r + (k : ℝ) * T := by dsimp only [r]; ring
  rw [hτ, hPper.int_mul k r]
  exact (hK r ⟨hr0, hrT⟩).trans (le_max_left K 0)

private lemma norm_centerCos_le (vR vI : Fin 6 → ℝ) (ω τ : ℝ) :
    ‖(2 : ℝ) • (Real.cos (ω * τ) • vR - Real.sin (ω * τ) • vI)‖ ≤ 2 * (‖vR‖ + ‖vI‖) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  have hsub := norm_sub_le (Real.cos (ω * τ) • vR) (Real.sin (ω * τ) • vI)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hsub
  nlinarith [Real.abs_cos_le_one (ω * τ), Real.abs_sin_le_one (ω * τ),
    norm_nonneg vR, norm_nonneg vI]

private lemma norm_centerSin_le (vR vI : Fin 6 → ℝ) (ω τ : ℝ) :
    ‖(-2 : ℝ) • (Real.sin (ω * τ) • vR + Real.cos (ω * τ) • vI)‖ ≤ 2 * (‖vR‖ + ‖vI‖) := by
  rw [norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
  have hadd := norm_add_le (Real.sin (ω * τ) • vR) (Real.cos (ω * τ) • vI)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hadd
  nlinarith [Real.abs_cos_le_one (ω * τ), Real.abs_sin_le_one (ω * τ),
    norm_nonneg vR, norm_nonneg vI]

/-- **Boundedness under the Case 1 no-drift condition**: if `P` is continuous and `T`-periodic
with `T ≠ 0`, and the drift constant vanishes (`c 1 = 0`), then the Case 1 modal superposition
`τ ↦ ∑ i, c i • cr3bpStableMode P ... i τ` is uniformly bounded over all `τ ∈ ℝ`. -/
theorem exists_bound_cr3bpStable_of_no_drift
    {P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} (hPcont : Continuous P) {T : ℝ} (hT : T ≠ 0)
    (hPper : Function.Periodic P T)
    (v₁ v₂ vR₁ vI₁ vR₂ vI₂ : Fin 6 → ℝ) (ω₁ ω₂ : ℝ) {c : Fin 6 → ℝ} (hc1 : c 1 = 0) :
    ∃ B : ℝ, ∀ τ : ℝ,
      ‖∑ i : Fin 6, c i • cr3bpStableMode P v₁ v₂ vR₁ vI₁ vR₂ vI₂ ω₁ ω₂ i τ‖ ≤ B := by
  have hPper_abs : Function.Periodic P |T| := by
    rcases le_or_gt 0 T with hle | hlt
    · rwa [abs_of_nonneg hle]
    · rw [abs_of_neg hlt]; exact hPper.neg
  obtain ⟨MP, hMP_nn, hP_bd⟩ := periodic_norm_bound hPcont (abs_pos.mpr hT) hPper_abs
  let Mη : ℝ := ‖v₁‖ + 2 * (‖vR₁‖ + ‖vI₁‖) + 2 * (‖vR₂‖ + ‖vI₂‖)
  refine ⟨∑ i : Fin 6, |c i| * (MP * Mη), fun τ ↦ ?_⟩
  refine (norm_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = 1
  · subst hi; simp [hc1]
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Matrix.linfty_opNorm_mulVec (P τ) _).trans ?_
    refine mul_le_mul (hP_bd τ) ?_ (norm_nonneg _) hMP_nn
    fin_cases i
    · change ‖v₁‖ ≤ Mη
      dsimp [Mη]; linarith [norm_nonneg vR₁, norm_nonneg vI₁, norm_nonneg vR₂, norm_nonneg vI₂]
    · exact False.elim (hi rfl)
    · exact (norm_centerCos_le vR₁ vI₁ ω₁ τ).trans
        (by dsimp [Mη]; linarith [norm_nonneg v₁, norm_nonneg vR₂, norm_nonneg vI₂])
    · exact (norm_centerSin_le vR₁ vI₁ ω₁ τ).trans
        (by dsimp [Mη]; linarith [norm_nonneg v₁, norm_nonneg vR₂, norm_nonneg vI₂])
    · exact (norm_centerCos_le vR₂ vI₂ ω₂ τ).trans
        (by dsimp [Mη]; linarith [norm_nonneg v₁, norm_nonneg vR₁, norm_nonneg vI₁])
    · exact (norm_centerSin_le vR₂ vI₂ ω₂ τ).trans
        (by dsimp [Mη]; linarith [norm_nonneg v₁, norm_nonneg vR₁, norm_nonneg vI₁])

end StableModes

/-! ### 5. Unstable-Orbit CR3BP Fundamental Modal Decomposition (Case 2) -/

section UnstableModes

/-- The repaired six LTI fundamental modes `η₁(τ), ..., η₆(τ)` for Case 2 (unstable CR3BP orbit:
two trivial + two center + stable + unstable mode, repairing the `v₅ e^{λ₆ τ}`
index typo in Eq. (45f)). -/
noncomputable def cr3bpUnstableEta
    (v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ) (ω₁ lam₅ lam₆ : ℝ) (i : Fin 6) (τ : ℝ) : Fin 6 → ℝ :=
  match i with
  | 0 => v₁
  | 1 => τ • v₁ + v₂
  | 2 => (2 : ℝ) • (Real.cos (ω₁ * τ) • vR₁ - Real.sin (ω₁ * τ) • vI₁)
  | 3 => (-2 : ℝ) • (Real.sin (ω₁ * τ) • vR₁ + Real.cos (ω₁ * τ) • vI₁)
  | 4 => Real.exp (lam₅ * τ) • v₅
  | 5 => Real.exp (lam₆ * τ) • v₆

/-- Unfolded formula for `cr3bpUnstableEta`. -/
theorem cr3bpUnstableEta_def
    (v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ) (ω₁ lam₅ lam₆ : ℝ) (i : Fin 6) (τ : ℝ) :
    cr3bpUnstableEta v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ =
      match i with
      | 0 => v₁
      | 1 => τ • v₁ + v₂
      | 2 => (2 : ℝ) • (Real.cos (ω₁ * τ) • vR₁ - Real.sin (ω₁ * τ) • vI₁)
      | 3 => (-2 : ℝ) • (Real.sin (ω₁ * τ) • vR₁ + Real.cos (ω₁ * τ) • vI₁)
      | 4 => Real.exp (lam₅ * τ) • v₅
      | 5 => Real.exp (lam₆ * τ) • v₆ := by rfl

/-- The six rotating-frame fundamental modes `ψ_i(τ) = P(τ) *ᵥ η_i(τ)` for Case 2
(Eq. (44)). -/
noncomputable def cr3bpUnstableMode
    (P : ℝ → Matrix (Fin 6) (Fin 6) ℝ)
    (v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ) (ω₁ lam₅ lam₆ : ℝ) (i : Fin 6) (τ : ℝ) : Fin 6 → ℝ :=
  P τ *ᵥ cr3bpUnstableEta v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ

/-- Unfolded formula for `cr3bpUnstableMode`. -/
@[simp, grind =] theorem cr3bpUnstableMode_def
    (P : ℝ → Matrix (Fin 6) (Fin 6) ℝ)
    (v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ) (ω₁ lam₅ lam₆ : ℝ) (i : Fin 6) (τ : ℝ) :
    cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ =
      P τ *ᵥ cr3bpUnstableEta v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ := by rfl

/-- The real initial modal matrix `[Vbar]` for Case 2 (Eq. (46)):
columns `[v₁, v₂, 2 vR₁, -2 vI₁, v₅, v₆]`. -/
def cr3bpUnstableVbar (v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r c ↦
    match c with
    | 0 => v₁ r
    | 1 => v₂ r
    | 2 => 2 * vR₁ r
    | 3 => -2 * vI₁ r
    | 4 => v₅ r
    | 5 => v₆ r

/-- Entrywise evaluation of `cr3bpUnstableVbar`. -/
@[simp, grind =] theorem cr3bpUnstableVbar_apply
    (v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ) (r c : Fin 6) :
    cr3bpUnstableVbar v₁ v₂ vR₁ vI₁ v₅ v₆ r c =
      match c with
      | 0 => v₁ r | 1 => v₂ r | 2 => 2 * vR₁ r
      | 3 => -2 * vI₁ r | 4 => v₅ r | 5 => v₆ r := by rfl

private lemma hasDerivAt_exp_smul_vec {n : Type*} [Fintype n]
    {Λ : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ} (hv : Λ *ᵥ v = lam • v) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s) • v) (Λ *ᵥ (Real.exp (lam * τ) • v)) τ := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * τ) * lam) τ :=
    (Real.hasDerivAt_exp (lam * τ)).comp τ (hasDerivAt_mul_const_left lam τ)
  refine (hexp.smul_const v).congr_deriv ?_
  rw [Matrix.mulVec_smul, hv, smul_smul, mul_comm]

/-- **Universal failure theorem for the Eq. (45f) vector index typo**:
whenever `Λ *ᵥ v₅ = lam₅ • v₅` with `lam₅ ≠ lam₆` and `v₅ ≠ 0`, the source curve
`τ ↦ Real.exp (lam₆ * τ) • v₅` fails the LTI ODE `η'(τ) = Λ *ᵥ η(τ)` at every `τ : ℝ`. -/
theorem not_hasDerivAt_cr3bp_eta6_typo {n : Type*} [Fintype n]
    {Λ : Matrix n n ℝ} {v₅ : n → ℝ} {lam₅ lam₆ : ℝ}
    (hv₅ : Λ *ᵥ v₅ = lam₅ • v₅) (hlam : lam₅ ≠ lam₆) (hv₅_ne : v₅ ≠ 0) (τ : ℝ) :
    ¬ HasDerivAt (fun s : ℝ ↦ Real.exp (lam₆ * s) • v₅)
      (Λ *ᵥ (Real.exp (lam₆ * τ) • v₅)) τ := by
  intro hderiv
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam₆ * s)) (Real.exp (lam₆ * τ) * lam₆) τ :=
    (Real.hasDerivAt_exp (lam₆ * τ)).comp τ (hasDerivAt_mul_const_left lam₆ τ)
  have huniq := (hexp.smul_const v₅).unique hderiv
  rw [Matrix.mulVec_smul, hv₅, smul_smul] at huniq
  have hzero : (Real.exp (lam₆ * τ) * (lam₆ - lam₅)) • v₅ = 0 := by
    rw [mul_sub, sub_smul, huniq, sub_self]
  rcases smul_eq_zero.mp hzero with hc | hv
  · exact hlam.symm (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (Real.exp_pos _).ne'))
  · exact hv₅_ne hv

/-- **Counterexample #2 (Eq. (45f), line 508)**:
On a concrete `6 × 6` Case 2 LTI matrix `Λ` with `λ₅ = -1`, `λ₆ = 1`, `v₅ = e₄`, `v₆ = e₅`,
the literal source formula `τ ↦ Real.exp (λ₆ * τ) • v₅` fails BOTH `HasDerivAt η₆ (Λ *ᵥ η₆ τ) τ`
(at every `τ`) and `η₆ 0 = v₆` (breaking `[η₁(0), ..., η₆(0)] = Vbar`). -/
theorem counterexample_cr3bp_eta6_typo :
    let Λ : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1
      else if i = 2 ∧ j = 3 then -1
      else if i = 3 ∧ j = 2 then 1
      else if i = 4 ∧ j = 4 then -1
      else if i = 5 ∧ j = 5 then 1
      else 0
    let v₅ : Fin 6 → ℝ := Pi.single 4 1
    let v₆ : Fin 6 → ℝ := Pi.single 5 1
    let lam₅ : ℝ := -1
    let lam₆ : ℝ := 1
    let η₆SourceTypo : ℝ → Fin 6 → ℝ := fun τ ↦ Real.exp (lam₆ * τ) • v₅
    Λ *ᵥ v₅ = lam₅ • v₅ ∧ Λ *ᵥ v₆ = lam₆ • v₆ ∧ v₅ ≠ v₆ ∧
      (∀ τ : ℝ, ¬ HasDerivAt η₆SourceTypo (Λ *ᵥ η₆SourceTypo τ) τ) ∧
      η₆SourceTypo 0 ≠ v₆ := by
  intro Λ v₅ v₆ lam₅ lam₆ η₆SourceTypo
  have hv₅ : Λ *ᵥ v₅ = lam₅ • v₅ := by ext i; fin_cases i <;> simp [Λ, v₅, lam₅]
  have hv₆ : Λ *ᵥ v₆ = lam₆ • v₆ := by ext i; fin_cases i <;> simp [Λ, v₆, lam₆]
  have hne : v₅ ≠ v₆ := fun h ↦ by
    have h4 := congrFun h 4
    simp [v₅, v₆] at h4
  refine ⟨hv₅, hv₆, hne, fun τ hderiv ↦ ?_, fun h0 ↦ ?_⟩
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam₆ * s)) (Real.exp (lam₆ * τ) * lam₆) τ :=
      (Real.hasDerivAt_exp (lam₆ * τ)).comp τ (hasDerivAt_mul_const_left lam₆ τ)
    have huniq := (hexp.smul_const v₅).unique hderiv
    rw [Matrix.mulVec_smul, hv₅] at huniq
    have h4 := congrFun huniq 4
    simp [v₅, lam₅, lam₆] at h4
    linarith [Real.exp_pos τ]
  · have h4 := congrFun h0 4
    simp [η₆SourceTypo, v₅, v₆] at h4

/-- **Every repaired Case 2 LTI mode `cr3bpUnstableEta` solves `z' = Λ *ᵥ z`**. -/
theorem hasDerivAt_cr3bpUnstableEta
    {Λ : Matrix (Fin 6) (Fin 6) ℝ} {v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ} {ω₁ lam₅ lam₆ : ℝ}
    (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = v₁)
    (hR₁ : Λ *ᵥ vR₁ = -(ω₁ • vI₁)) (hI₁ : Λ *ᵥ vI₁ = ω₁ • vR₁)
    (hv₅ : Λ *ᵥ v₅ = lam₅ • v₅) (hv₆ : Λ *ᵥ v₆ = lam₆ • v₆)
    (i : Fin 6) (τ : ℝ) :
    HasDerivAt (cr3bpUnstableEta v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i)
      (Λ *ᵥ cr3bpUnstableEta v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ) τ := by
  fin_cases i
  · change HasDerivAt (fun _ : ℝ ↦ v₁) (Λ *ᵥ v₁) τ
    rw [hv₁]; exact hasDerivAt_constVec v₁ τ
  · refine (hasDerivAt_linearDrift v₁ v₂ τ).congr_deriv ?_
    simp [cr3bpUnstableEta, Matrix.mulVec_add, Matrix.mulVec_smul, hv₁, hv₂]
  · exact hasDerivAt_centerCos hR₁ hI₁ τ
  · exact hasDerivAt_centerSin hR₁ hI₁ τ
  · exact hasDerivAt_exp_smul_vec hv₅ τ
  · exact hasDerivAt_exp_smul_vec hv₆ τ

/-- At `τ = 0`, the columns of the repaired `cr3bpUnstableEta` coincide with `cr3bpUnstableVbar`
(Eq. (46)). -/
@[simp] theorem cr3bpUnstableEta_zero_eq_Vbar
    (v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ) (ω₁ lam₅ lam₆ : ℝ) (i : Fin 6) :
    cr3bpUnstableEta v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i 0 =
      (cr3bpUnstableVbar v₁ v₂ vR₁ vI₁ v₅ v₆).col i := by
  fin_cases i <;> ext j <;> simp [cr3bpUnstableEta, cr3bpUnstableVbar]

/-- **Case 2 LTV fundamental modal ODE (Eqs. (38), (44))**:
under `P'(τ) = A(τ) P(τ) - P(τ) Λ` with invertible `P(τ)`, each Case 2 modal solution
`ψ_i(τ) = P(τ) η_i(τ)` solves the linearized CR3BP LTV ODE `ψ_i'(τ) = A(τ) ψ_i(τ)`. -/
theorem hasDerivAt_cr3bpUnstableMode
    {A P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Λ : Matrix (Fin 6) (Fin 6) ℝ} {τ : ℝ}
    (hP : HasDerivAt P (A τ * P τ - P τ * Λ) τ) (hP_unit : IsUnit (P τ))
    {v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ} {ω₁ lam₅ lam₆ : ℝ}
    (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = v₁)
    (hR₁ : Λ *ᵥ vR₁ = -(ω₁ • vI₁)) (hI₁ : Λ *ᵥ vI₁ = ω₁ • vR₁)
    (hv₅ : Λ *ᵥ v₅ = lam₅ • v₅) (hv₆ : Λ *ᵥ v₆ = lam₆ • v₆) (i : Fin 6) :
    HasDerivAt (fun s ↦ cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i s)
      (A τ *ᵥ cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ) τ := by
  have heta := hasDerivAt_cr3bpUnstableEta hv₁ hv₂ hR₁ hI₁ hv₅ hv₆ i τ
  exact (hasDerivAt_lf_transform_iff hP_unit hP heta.differentiableAt).mpr heta

/-- **Case 2 LTV modal superposition ODE (Eq. (44a))**: any linear combination
`δx(τ) = ∑ i, c i • ψ_i(τ)` of Case 2 CR3BP modes solves `δx'(τ) = A(τ) δx(τ)`. -/
theorem hasDerivAt_cr3bpUnstable_modal_sum
    {A P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Λ : Matrix (Fin 6) (Fin 6) ℝ} {τ : ℝ}
    (hP : HasDerivAt P (A τ * P τ - P τ * Λ) τ) (hP_unit : IsUnit (P τ))
    {v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ} {ω₁ lam₅ lam₆ : ℝ}
    (hv₁ : Λ *ᵥ v₁ = 0) (hv₂ : Λ *ᵥ v₂ = v₁)
    (hR₁ : Λ *ᵥ vR₁ = -(ω₁ • vI₁)) (hI₁ : Λ *ᵥ vI₁ = ω₁ • vR₁)
    (hv₅ : Λ *ᵥ v₅ = lam₅ • v₅) (hv₆ : Λ *ᵥ v₆ = lam₆ • v₆) (c : Fin 6 → ℝ) :
    HasDerivAt
      (fun s ↦ ∑ i : Fin 6, c i • cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i s)
      (A τ *ᵥ ∑ i : Fin 6, c i • cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ) τ := by
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_cr3bpUnstableMode hP hP_unit hv₁ hv₂ hR₁ hI₁ hv₅ hv₆ i).const_smul (c i)
  refine hsum.congr_deriv ?_
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_smul _ _ _).symm

/-- **Case 2 modal constants inversion formula**:
when `P 0 = 1` and `IsUnit Vbar`, `∑ i, c i • ψ_i(0) = δx₀ ↔ c = Vbar⁻¹ *ᵥ δx₀`. -/
theorem cr3bpUnstable_initial_condition_iff
    {P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} (hP0 : P 0 = 1)
    {v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ} (ω₁ lam₅ lam₆ : ℝ)
    (hV : IsUnit (cr3bpUnstableVbar v₁ v₂ vR₁ vI₁ v₅ v₆)) (c δx₀ : Fin 6 → ℝ) :
    (∑ i : Fin 6, c i • cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i 0) = δx₀ ↔
      c = (cr3bpUnstableVbar v₁ v₂ vR₁ vI₁ v₅ v₆)⁻¹ *ᵥ δx₀ := by
  let Vbar := cr3bpUnstableVbar v₁ v₂ vR₁ vI₁ v₅ v₆
  have hsum : (∑ i : Fin 6, c i • cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i 0) =
      Vbar *ᵥ c := by
    ext r
    simp only [cr3bpUnstableMode, hP0, Matrix.one_mulVec, cr3bpUnstableEta_zero_eq_Vbar,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.col_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  have hVdet : IsUnit Vbar.det := isUnit_det_of_isUnit hV
  constructor
  · intro hc
    calc
      c = (1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ c := (Matrix.one_mulVec _).symm
      _ = (Vbar⁻¹ * Vbar) *ᵥ c := by rw [Matrix.nonsing_inv_mul _ hVdet]
      _ = Vbar⁻¹ *ᵥ (Vbar *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Vbar⁻¹ *ᵥ δx₀ := by rw [hc]
  · intro hc
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVdet, Matrix.one_mulVec]

private lemma exists_pos_le_norm_mulVec_of_periodic
    {P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} (hPcont : Continuous P) {T : ℝ} (hT : 0 < T)
    (hPper : Function.Periodic P T) (hPunit : ∀ τ, IsUnit (P τ)) :
    ∃ m > 0, ∀ τ : ℝ, ∀ w : Fin 6 → ℝ, m * ‖w‖ ≤ ‖P τ *ᵥ w‖ := by
  let Pinv : ℝ → Matrix (Fin 6) (Fin 6) ℝ := fun τ ↦ (P τ)⁻¹
  have hPdet_ne : ∀ τ, (P τ).det ≠ 0 := fun τ ↦ (isUnit_det_of_isUnit (hPunit τ)).ne_zero
  have hPinv_cont : Continuous Pinv := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hdet_unit : IsUnit (P τ).det := isUnit_det_of_isUnit (hPunit τ)
    have hinv_at : ContinuousAt (Inv.inv : Matrix (Fin 6) (Fin 6) ℝ → Matrix (Fin 6) (Fin 6) ℝ)
        (P τ) :=
      continuousAt_matrix_inv (P τ) (NormedRing.inverse_continuousAt hdet_unit.unit)
    exact hinv_at.comp hPcont.continuousAt
  have hper_inv : Function.Periodic Pinv T := fun s ↦ by simp [Pinv, hPper s]
  obtain ⟨K, _, hPinv_bd⟩ := periodic_norm_bound hPinv_cont hT hper_inv
  set M := max K 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun τ w ↦ ?_⟩
  have hdet_unit := isUnit_det_of_isUnit (hPunit τ)
  have hw : w = Pinv τ *ᵥ (P τ *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
  have hnorm : ‖w‖ ≤ M * ‖P τ *ᵥ w‖ := by
    conv_lhs => rw [hw]
    exact (Matrix.linfty_opNorm_mulVec (Pinv τ) (P τ *ᵥ w)).trans
      (mul_le_mul_of_nonneg_right ((hPinv_bd τ).trans (le_max_left K 1)) (norm_nonneg _))
  rw [inv_mul_le_iff₀ hM_pos]
  exact hnorm

/-- **Instability theorem for Case 2 (line 515)**: when `λ₅ < 0 < λ₆`, `P` is continuous,
`T`-periodic (`T > 0`), and pointwise invertible, `cr3bpUnstableVbar` is invertible (`IsUnit`),
and the unstable-mode coefficient `c 5` is nonzero, the trajectory norm tends to `+∞` as
`τ → +∞`. -/
theorem tendsto_norm_cr3bpUnstable_atTop
    {P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} (hPcont : Continuous P) {T : ℝ} (hT : 0 < T)
    (hPper : Function.Periodic P T) (hPunit : ∀ τ, IsUnit (P τ))
    {v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ} {ω₁ lam₅ lam₆ : ℝ}
    (hlam₅ : lam₅ < 0) (hlam₆ : 0 < lam₆)
    (hV : IsUnit (cr3bpUnstableVbar v₁ v₂ vR₁ vI₁ v₅ v₆))
    {c : Fin 6 → ℝ} (hc5 : c 5 ≠ 0) :
    Tendsto
      (fun τ ↦ ‖∑ i : Fin 6, c i • cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ‖)
      atTop atTop := by
  let Vbar := cr3bpUnstableVbar v₁ v₂ vR₁ vI₁ v₅ v₆
  have hVdet : IsUnit Vbar.det := isUnit_det_of_isUnit hV
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_le_norm_mulVec_of_periodic hPcont hT hPper hPunit
  have hVinv_norm_pos : 0 < ‖Vbar⁻¹‖ := by
    by_contra hle
    have hVinv0 : Vbar⁻¹ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    have h1 : (1 : Matrix (Fin 6) (Fin 6) ℝ) = 0 := by
      rw [← Matrix.mul_nonsing_inv Vbar hVdet, hVinv0, Matrix.mul_zero]
    have h00 := congrFun (congrFun h1 0) 0
    simp at h00
  have hlow (w : Fin 6 → ℝ) : ‖Vbar⁻¹‖⁻¹ * ‖w‖ ≤ ‖Vbar *ᵥ w‖ := by
    have hw : w = Vbar⁻¹ *ᵥ (Vbar *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVdet, Matrix.one_mulVec]
    have h1 : ‖w‖ ≤ ‖Vbar⁻¹‖ * ‖Vbar *ᵥ w‖ := by
      conv_lhs => rw [hw]
      exact Matrix.linfty_opNorm_mulVec _ _
    rwa [inv_mul_le_iff₀ hVinv_norm_pos]
  let coeff : ℝ → Fin 6 → ℝ := fun τ i ↦
    match i with
    | 0 => c 0 + c 1 * τ
    | 1 => c 1
    | 2 => c 2 * Real.cos (ω₁ * τ) - c 3 * Real.sin (ω₁ * τ)
    | 3 => c 2 * Real.sin (ω₁ * τ) + c 3 * Real.cos (ω₁ * τ)
    | 4 => c 4 * Real.exp (lam₅ * τ)
    | 5 => c 5 * Real.exp (lam₆ * τ)
  have hdecomp (τ : ℝ) :
      (∑ i : Fin 6, c i • cr3bpUnstableEta v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ) =
        Vbar *ᵥ coeff τ := by
    ext r
    simp only [Finset.sum_apply, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul,
      cr3bpUnstableEta, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Vbar,
      cr3bpUnstableVbar, coeff, Matrix.of_apply]
    ring
  have hsum_eq (τ : ℝ) :
      (∑ i : Fin 6, c i • cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ) =
        P τ *ᵥ (Vbar *ᵥ coeff τ) := by
    rw [← hdecomp τ]
    simp only [cr3bpUnstableMode, Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hnorm_ge (τ : ℝ) :
      m * ‖Vbar⁻¹‖⁻¹ * |c 5| * Real.exp (lam₆ * τ) ≤
        ‖∑ i : Fin 6, c i • cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ‖ := by
    rw [hsum_eq τ]
    have h1 := hm τ (Vbar *ᵥ coeff τ)
    have h2 := mul_le_mul_of_nonneg_left (hlow (coeff τ)) hm_pos.le
    have h3 : |c 5| * Real.exp (lam₆ * τ) ≤ ‖coeff τ‖ := by
      have h5 := norm_le_pi_norm (coeff τ) 5
      simpa only [coeff, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos (lam₆ * τ))] using h5
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg hm_pos.le (inv_nonneg.mpr hVinv_norm_pos.le))
    linarith
  have hc_pos : 0 < m * ‖Vbar⁻¹‖⁻¹ * |c 5| :=
    mul_pos (mul_pos hm_pos (inv_pos.mpr hVinv_norm_pos)) (abs_pos.mpr hc5)
  have hexp_top :
      Tendsto (fun τ : ℝ ↦ (m * ‖Vbar⁻¹‖⁻¹ * |c 5|) * Real.exp (lam₆ * τ)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam₆)).const_mul_atTop hc_pos
  have _ := hlam₅
  exact tendsto_atTop_mono hnorm_ge hexp_top

/-- **Boundedness on `[0, ∞)` in the stable/center-only subspace**: when `c 1 = 0`, `c 5 = 0`,
and `lam₅ ≤ 0`, `‖∑ i, c i • ψ_i(τ)‖` is uniformly bounded for all `τ ≥ 0`. -/
theorem exists_bound_cr3bpUnstable_nonneg
    {P : ℝ → Matrix (Fin 6) (Fin 6) ℝ} (hPcont : Continuous P) {T : ℝ} (hT : 0 < T)
    (hPper : Function.Periodic P T)
    (v₁ v₂ vR₁ vI₁ v₅ v₆ : Fin 6 → ℝ) (ω₁ lam₅ lam₆ : ℝ)
    (hlam₅ : lam₅ ≤ 0) {c : Fin 6 → ℝ} (hc1 : c 1 = 0) (hc5 : c 5 = 0) :
    ∃ B : ℝ, ∀ τ : ℝ, 0 ≤ τ →
      ‖∑ i : Fin 6, c i • cr3bpUnstableMode P v₁ v₂ vR₁ vI₁ v₅ v₆ ω₁ lam₅ lam₆ i τ‖ ≤ B := by
  obtain ⟨MP, hMP_nn, hP_bd⟩ := periodic_norm_bound hPcont hT hPper
  let Mη : ℝ := ‖v₁‖ + 2 * (‖vR₁‖ + ‖vI₁‖) + ‖v₅‖
  refine ⟨∑ i : Fin 6, |c i| * (MP * Mη), fun τ hτ ↦ ?_⟩
  refine (norm_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi1 : i = 1
  · subst hi1; simp [hc1]
  by_cases hi5 : i = 5
  · subst hi5; simp [hc5]
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Matrix.linfty_opNorm_mulVec (P τ) _).trans ?_
  refine mul_le_mul (hP_bd τ) ?_ (norm_nonneg _) hMP_nn
  fin_cases i
  · change ‖v₁‖ ≤ Mη
    dsimp [Mη]; linarith [norm_nonneg vR₁, norm_nonneg vI₁, norm_nonneg v₅]
  · exact False.elim (hi1 rfl)
  · exact (norm_centerCos_le vR₁ vI₁ ω₁ τ).trans
      (by dsimp [Mη]; linarith [norm_nonneg v₁, norm_nonneg v₅])
  · exact (norm_centerSin_le vR₁ vI₁ ω₁ τ).trans
      (by dsimp [Mη]; linarith [norm_nonneg v₁, norm_nonneg v₅])
  · change ‖Real.exp (lam₅ * τ) • v₅‖ ≤ Mη
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (lam₅ * τ))]
    have hexp_le : Real.exp (lam₅ * τ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg hlam₅ hτ
    dsimp [Mη]
    nlinarith [norm_nonneg v₅, norm_nonneg v₁, norm_nonneg vR₁, norm_nonneg vI₁]
  · exact False.elim (hi5 rfl)

end UnstableModes

/-! ### 4. Concrete Witnesses for Case 1 (Stable) and Case 2 (Unstable) -/

section Witnesses

/-- `6 × 6` `2π`-periodic planar rotation matrix used in CR3BP modal witness constructions. -/
noncomputable def cr3bpWitnessRot (τ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then Real.cos τ
    else if i.1 = 0 ∧ j.1 = 1 then -Real.sin τ
    else if i.1 = 1 ∧ j.1 = 0 then Real.sin τ
    else if i.1 = 1 ∧ j.1 = 1 then Real.cos τ
    else if i = j then 1
    else 0

/-- `6 × 6` planar `90°` generator for `cr3bpWitnessRot`. -/
def cr3bpWitnessJ : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then -1
    else if i.1 = 1 ∧ j.1 = 0 then 1
    else 0

/-- Unfolded formula for `cr3bpWitnessRot`. -/
theorem cr3bpWitnessRot_def (τ : ℝ) :
    cr3bpWitnessRot τ =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 0 then Real.cos τ
        else if i.1 = 0 ∧ j.1 = 1 then -Real.sin τ
        else if i.1 = 1 ∧ j.1 = 0 then Real.sin τ
        else if i.1 = 1 ∧ j.1 = 1 then Real.cos τ
        else if i = j then 1
        else 0 := by rfl

/-- Unfolded formula for `cr3bpWitnessJ`. -/
theorem cr3bpWitnessJ_def :
    cr3bpWitnessJ =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 1 then -1
        else if i.1 = 1 ∧ j.1 = 0 then 1
        else 0 := by rfl

private lemma cr3bpWitnessRot_periodic :
    Function.Periodic cr3bpWitnessRot (2 * Real.pi) := fun τ ↦ by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cr3bpWitnessRot, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma continuous_cr3bpWitnessRot : Continuous cr3bpWitnessRot := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [cr3bpWitnessRot, Matrix.of_apply,
      and_self, and_false, false_and, ↓reduceIte,
      Nat.reduceEqDiff, zero_ne_one, one_ne_zero]
  all_goals first
    | exact Real.continuous_cos
    | exact Real.continuous_sin
    | exact Real.continuous_sin.neg
    | exact continuous_const

private lemma cr3bpWitnessRot_neg_mul (τ : ℝ) :
    cr3bpWitnessRot (-τ) * cr3bpWitnessRot τ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cr3bpWitnessRot, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_six, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6).1) = 3 from rfl, show ((4 : Fin 6).1) = 4 from rfl,
      show ((5 : Fin 6).1) = 5 from rfl, Fin.ext_iff, and_self, and_false, false_and,
      ↓reduceIte, Nat.reduceEqDiff, zero_ne_one, one_ne_zero, Real.cos_neg, Real.sin_neg,
      mul_zero, zero_mul, mul_one, add_zero, zero_add] <;>
    first | ring1 | linear_combination Real.cos_sq_add_sin_sq τ

private lemma cr3bpWitnessRot_mul_neg (τ : ℝ) :
    cr3bpWitnessRot τ * cr3bpWitnessRot (-τ) = 1 := by
  simpa using cr3bpWitnessRot_neg_mul (-τ)

private lemma isUnit_cr3bpWitnessRot (τ : ℝ) : IsUnit (cr3bpWitnessRot τ) :=
  ⟨⟨cr3bpWitnessRot τ, cr3bpWitnessRot (-τ),
    cr3bpWitnessRot_mul_neg τ, cr3bpWitnessRot_neg_mul τ⟩, rfl⟩

private lemma hasDerivAt_cr3bpWitnessRot (τ : ℝ) :
    HasDerivAt cr3bpWitnessRot (cr3bpWitnessJ * cr3bpWitnessRot τ) τ := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [cr3bpWitnessRot, cr3bpWitnessJ, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_six, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6).1) = 3 from rfl, show ((4 : Fin 6).1) = 4 from rfl,
      show ((5 : Fin 6).1) = 5 from rfl, Fin.ext_iff, and_self, and_false, false_and,
      ↓reduceIte, Nat.reduceEqDiff, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add]
  all_goals first
    | exact (Real.hasDerivAt_cos τ).congr_deriv (by ring)
    | exact (Real.hasDerivAt_sin τ).congr_deriv (by ring)
    | exact (Real.hasDerivAt_sin τ).neg.congr_deriv (by ring)
    | exact (hasDerivAt_const τ (0 : ℝ)).congr_deriv (by ring)
    | exact hasDerivAt_const τ (1 : ℝ)

/-- `6 × 6` Case 1 LTI modal generator with frequencies `ω₁ = 1`, `ω₂ = 2`. -/
def cr3bpWitnessStableLambda : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 2 ∧ j = 3 then 1
    else if i = 3 ∧ j = 2 then -1
    else if i = 4 ∧ j = 5 then 2
    else if i = 5 ∧ j = 4 then -2
    else 0

/-- `6 × 6` Case 2 LTI modal generator with `ω₁ = 1`, `λ₅ = -1`, `λ₆ = 1`. -/
def cr3bpWitnessUnstableLambda : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 2 ∧ j = 3 then 1
    else if i = 3 ∧ j = 2 then -1
    else if i = 4 ∧ j = 4 then -1
    else if i = 5 ∧ j = 5 then 1
    else 0

/-- `6 × 6` `2π`-periodic LTV state matrix `(J P + P Λ_stable) P⁻¹` for the Case 1 witness. -/
noncomputable def cr3bpWitnessStableA (s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (cr3bpWitnessJ * cr3bpWitnessRot s + cr3bpWitnessRot s * cr3bpWitnessStableLambda) *
    cr3bpWitnessRot (-s)

/-- `6 × 6` `2π`-periodic LTV state matrix `(J P + P Λ_unstable) P⁻¹` for the Case 2 witness. -/
noncomputable def cr3bpWitnessUnstableA (s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (cr3bpWitnessJ * cr3bpWitnessRot s + cr3bpWitnessRot s * cr3bpWitnessUnstableLambda) *
    cr3bpWitnessRot (-s)

/-- Unfolded formula for `cr3bpWitnessStableLambda`. -/
theorem cr3bpWitnessStableLambda_def :
    cr3bpWitnessStableLambda =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1
        else if i = 2 ∧ j = 3 then 1
        else if i = 3 ∧ j = 2 then -1
        else if i = 4 ∧ j = 5 then 2
        else if i = 5 ∧ j = 4 then -2
        else 0 := by rfl

/-- Unfolded formula for `cr3bpWitnessUnstableLambda`. -/
theorem cr3bpWitnessUnstableLambda_def :
    cr3bpWitnessUnstableLambda =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1
        else if i = 2 ∧ j = 3 then 1
        else if i = 3 ∧ j = 2 then -1
        else if i = 4 ∧ j = 4 then -1
        else if i = 5 ∧ j = 5 then 1
        else 0 := by rfl

/-- Unfolded formula for `cr3bpWitnessStableA`. -/
theorem cr3bpWitnessStableA_def (s : ℝ) :
    cr3bpWitnessStableA s =
      (cr3bpWitnessJ * cr3bpWitnessRot s + cr3bpWitnessRot s * cr3bpWitnessStableLambda) *
        cr3bpWitnessRot (-s) := by rfl

/-- Unfolded formula for `cr3bpWitnessUnstableA`. -/
theorem cr3bpWitnessUnstableA_def (s : ℝ) :
    cr3bpWitnessUnstableA s =
      (cr3bpWitnessJ * cr3bpWitnessRot s + cr3bpWitnessRot s * cr3bpWitnessUnstableLambda) *
        cr3bpWitnessRot (-s) := by rfl

private lemma hasDerivAt_cr3bpWitnessRot_stable (τ : ℝ) :
    HasDerivAt cr3bpWitnessRot
      (cr3bpWitnessStableA τ * cr3bpWitnessRot τ -
        cr3bpWitnessRot τ * cr3bpWitnessStableLambda) τ := by
  refine (hasDerivAt_cr3bpWitnessRot τ).congr_deriv ?_
  dsimp only [cr3bpWitnessStableA]
  rw [Matrix.mul_assoc, cr3bpWitnessRot_neg_mul, Matrix.mul_one, add_sub_cancel_right]

private lemma hasDerivAt_cr3bpWitnessRot_unstable (τ : ℝ) :
    HasDerivAt cr3bpWitnessRot
      (cr3bpWitnessUnstableA τ * cr3bpWitnessRot τ -
        cr3bpWitnessRot τ * cr3bpWitnessUnstableLambda) τ := by
  refine (hasDerivAt_cr3bpWitnessRot τ).congr_deriv ?_
  dsimp only [cr3bpWitnessUnstableA]
  rw [Matrix.mul_assoc, cr3bpWitnessRot_neg_mul, Matrix.mul_one, add_sub_cancel_right]

private lemma cr3bpWitness_stable_Vbar_isUnit :
    IsUnit (cr3bpStableVbar (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
      (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1)) := by
  have hdiag : cr3bpStableVbar (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
      (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) =
      Matrix.diagonal ![1, 1, 2, -2, 2, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cr3bpStableVbar]
  have hdet : (cr3bpStableVbar (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
      (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1)).det = 16 := by
    rw [hdiag, Matrix.det_diagonal]; norm_num [Fin.prod_univ_six]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (by linarith))

private lemma cr3bpWitness_unstable_Vbar_isUnit :
    IsUnit (cr3bpUnstableVbar (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
      (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1)) := by
  have hdiag : cr3bpUnstableVbar (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
      (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) =
      Matrix.diagonal ![1, 1, 2, -2, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cr3bpUnstableVbar]
  have hdet : (cr3bpUnstableVbar (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
      (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1)).det = -4 := by
    rw [hdiag, Matrix.det_diagonal]; norm_num [Fin.prod_univ_six]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (by linarith))

private lemma cr3bpWitnessRot_pi_div_two_ne_one : cr3bpWitnessRot (Real.pi / 2) ≠ 1 := fun h1 ↦ by
  have h00 := congrFun (congrFun h1 0) 0
  simp [cr3bpWitnessRot] at h00

private lemma cr3bpWitness_stable_bounded :
    ∃ B : ℝ, ∀ τ : ℝ,
      ‖∑ i : Fin 6, (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ) i •
        cr3bpStableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
          (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 2 i τ‖ ≤ B :=
  exists_bound_cr3bpStable_of_no_drift continuous_cr3bpWitnessRot Real.two_pi_pos.ne'
    cr3bpWitnessRot_periodic (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
    (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 2
    (c := ![1, 0, 1, 0, 1, 0]) (by simp)

private lemma cr3bpWitness_unstable_tendsto :
    Tendsto (fun τ ↦ ‖∑ i : Fin 6, (![0, 0, 0, 0, 0, 1] : Fin 6 → ℝ) i •
      cr3bpUnstableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
        (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 i τ‖) atTop atTop :=
  tendsto_norm_cr3bpUnstable_atTop continuous_cr3bpWitnessRot Real.two_pi_pos
    cr3bpWitnessRot_periodic isUnit_cr3bpWitnessRot (by norm_num) (by norm_num)
    cr3bpWitness_unstable_Vbar_isUnit (c := ![0, 0, 0, 0, 0, 1]) (by simp)

private lemma cr3bpWitness_unstable_bounded :
    ∃ B : ℝ, ∀ τ : ℝ, 0 ≤ τ →
      ‖∑ i : Fin 6, (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ) i •
        cr3bpUnstableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
          (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 i τ‖ ≤ B :=
  exists_bound_cr3bpUnstable_nonneg continuous_cr3bpWitnessRot Real.two_pi_pos
    cr3bpWitnessRot_periodic (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
    (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 (by norm_num)
    (c := ![1, 0, 1, 0, 1, 0]) (by simp) (by simp)

/-- Concrete `6 × 6` Case 1 (stable) witness with a non-constant `2π`-periodic LF factor
`P(τ)` (`P (π / 2) ≠ 1`), realizing two trivial modes plus four center modes with frequencies
`ω₁ = 1`, `ω₂ = 2`, verifying `HasDerivAt` for every `η_i`, the LTV modal superposition ODE,
invertibility of `cr3bpStableVbar`, and uniform boundedness when `c 1 = 0`. -/
theorem cr3bpStable_fin6_witness :
    IsUnit (cr3bpStableVbar (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
        (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1)) ∧
      Function.Periodic cr3bpWitnessRot (2 * Real.pi) ∧
      cr3bpWitnessRot (Real.pi / 2) ≠ 1 ∧
      (∀ i : Fin 6, ∀ τ : ℝ,
        HasDerivAt
          (cr3bpStableEta (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
            (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 2 i)
          (cr3bpWitnessStableLambda *ᵥ
            cr3bpStableEta (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
              (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 2 i τ) τ) ∧
      (∀ τ : ℝ,
        HasDerivAt
          (fun s ↦ ∑ i : Fin 6, (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ) i •
            cr3bpStableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
              (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 2 i s)
          (cr3bpWitnessStableA τ *ᵥ
            ∑ i : Fin 6, (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ) i •
              cr3bpStableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
                (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 2 i τ) τ) ∧
      ∃ B : ℝ, ∀ τ : ℝ,
        ‖∑ i : Fin 6, (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ) i •
          cr3bpStableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
            (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 2 i τ‖ ≤ B := by
  have hv₁ : cr3bpWitnessStableLambda *ᵥ Pi.single 0 1 = 0 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessStableLambda]
  have hv₂ : cr3bpWitnessStableLambda *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessStableLambda]
  have hR₁ : cr3bpWitnessStableLambda *ᵥ Pi.single 2 1 = -((1 : ℝ) • Pi.single 3 1) := by
    ext i; fin_cases i <;> simp [cr3bpWitnessStableLambda]
  have hI₁ : cr3bpWitnessStableLambda *ᵥ Pi.single 3 1 = (1 : ℝ) • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessStableLambda]
  have hR₂ : cr3bpWitnessStableLambda *ᵥ Pi.single 4 1 = -((2 : ℝ) • Pi.single 5 1) := by
    ext i; fin_cases i <;> simp [cr3bpWitnessStableLambda]
  have hI₂ : cr3bpWitnessStableLambda *ᵥ Pi.single 5 1 = (2 : ℝ) • Pi.single 4 1 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessStableLambda]
  exact ⟨cr3bpWitness_stable_Vbar_isUnit, cr3bpWitnessRot_periodic,
    cr3bpWitnessRot_pi_div_two_ne_one,
    hasDerivAt_cr3bpStableEta hv₁ hv₂ hR₁ hI₁ hR₂ hI₂,
    fun τ ↦ hasDerivAt_cr3bpStable_modal_sum
      (hasDerivAt_cr3bpWitnessRot_stable τ)
      (isUnit_cr3bpWitnessRot τ) hv₁ hv₂ hR₁ hI₁ hR₂ hI₂ (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ),
    cr3bpWitness_stable_bounded⟩

/-- Concrete `6 × 6` Case 2 (unstable) witness with a non-constant `2π`-periodic LF factor
`P(τ)` (`P (π / 2) ≠ 1`), realizing two trivial modes, two center modes (`ω₁ = 1`), one stable
mode (`λ₅ = -1`), and one unstable mode (`λ₆ = 1`), witnessing `HasDerivAt` for every `η_i`, the
LTV modal superposition ODE, `atTop` blow-up when `c 5 = 1 ≠ 0`, and uniform boundedness on
`[0, ∞)` when `c 1 = c 5 = 0`. -/
theorem cr3bpUnstable_fin6_witness :
    IsUnit (cr3bpUnstableVbar (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
        (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1)) ∧
      Function.Periodic cr3bpWitnessRot (2 * Real.pi) ∧
      cr3bpWitnessRot (Real.pi / 2) ≠ 1 ∧
      (∀ i : Fin 6, ∀ τ : ℝ,
        HasDerivAt
          (cr3bpUnstableEta (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
            (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 i)
          (cr3bpWitnessUnstableLambda *ᵥ
            cr3bpUnstableEta (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
              (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 i τ) τ) ∧
      (∀ τ : ℝ,
        HasDerivAt
          (fun s ↦ ∑ i : Fin 6, (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ) i •
            cr3bpUnstableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
              (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 i s)
          (cr3bpWitnessUnstableA τ *ᵥ
            ∑ i : Fin 6, (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ) i •
              cr3bpUnstableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
                (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 i τ) τ) ∧
      Tendsto (fun τ ↦ ‖∑ i : Fin 6, (![0, 0, 0, 0, 0, 1] : Fin 6 → ℝ) i •
        cr3bpUnstableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
          (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 i τ‖) atTop atTop ∧
      ∃ B : ℝ, ∀ τ : ℝ, 0 ≤ τ →
        ‖∑ i : Fin 6, (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ) i •
          cr3bpUnstableMode cr3bpWitnessRot (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
            (Pi.single 3 1) (Pi.single 4 1) (Pi.single 5 1) 1 (-1) 1 i τ‖ ≤ B := by
  have hv₁ : cr3bpWitnessUnstableLambda *ᵥ Pi.single 0 1 = 0 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessUnstableLambda]
  have hv₂ : cr3bpWitnessUnstableLambda *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessUnstableLambda]
  have hR₁ : cr3bpWitnessUnstableLambda *ᵥ Pi.single 2 1 = -((1 : ℝ) • Pi.single 3 1) := by
    ext i; fin_cases i <;> simp [cr3bpWitnessUnstableLambda]
  have hI₁ : cr3bpWitnessUnstableLambda *ᵥ Pi.single 3 1 = (1 : ℝ) • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessUnstableLambda]
  have hv₅ : cr3bpWitnessUnstableLambda *ᵥ Pi.single 4 1 = (-1 : ℝ) • Pi.single 4 1 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessUnstableLambda]
  have hv₆ : cr3bpWitnessUnstableLambda *ᵥ Pi.single 5 1 = (1 : ℝ) • Pi.single 5 1 := by
    ext i; fin_cases i <;> simp [cr3bpWitnessUnstableLambda]
  exact ⟨cr3bpWitness_unstable_Vbar_isUnit, cr3bpWitnessRot_periodic,
    cr3bpWitnessRot_pi_div_two_ne_one,
    hasDerivAt_cr3bpUnstableEta hv₁ hv₂ hR₁ hI₁ hv₅ hv₆,
    fun τ ↦ hasDerivAt_cr3bpUnstable_modal_sum
      (hasDerivAt_cr3bpWitnessRot_unstable τ)
      (isUnit_cr3bpWitnessRot τ) hv₁ hv₂ hR₁ hI₁ hv₅ hv₆ (![1, 0, 1, 0, 1, 0] : Fin 6 → ℝ),
    cr3bpWitness_unstable_tendsto, cr3bpWitness_unstable_bounded⟩

end Witnesses

end Papers.arxiv_2112_02678
