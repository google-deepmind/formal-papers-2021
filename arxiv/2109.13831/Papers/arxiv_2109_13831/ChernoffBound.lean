module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.ExpanderWalk
public import Papers.arxiv_2109_13831.MajorizationInequalities
public import Papers.arxiv_2109_13831.TProduct
public import Papers.arxiv_2109_13831.WolkowiczStyan

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2109_13831.LieTrotter
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# T-Product Tensor Expander Chernoff Bound (Theorem 1 and Corollary 1)

This module completes the formalization of the main theorem and identity corollary of
*T-product Tensor Expander Chernoff Bound* (`arXiv:2109.13831v1`, Sections 1 and 4.2):

1. **Spectral polynomial and exponential Ky Fan tools**: `polyPowFn`, `tKyFanNorm_mono_of_tLe`,
   `tKyFanNorm_tExp_smul_ge` (Jensen inequality repairing Eq. 1799 for `k ≥ 2`), and
   `tKyFanNorm_polyPowFn_tAbs_le` (spectral splitting with `a_l^s` repairing Eq. 1817).
2. **Main theorem (`thm:tensor expander`)**: `tProduct_expander_chernoff_bound`, proved for small
   positive `t` satisfying `2 * κ * n * s * r * (1 + 8 / (1 - lam)) * t < π` using
   `MajorizationInequalities.tMultivariate_kyFan_ineq_arith`,
   `WolkowiczStyan.expanderWalk_expectation_tKyFanNorm_abs_rpow_le`, and
   `WolkowiczStyan.integral_betaZero_expr_mul_exp_le`.
3. **Identity-function specialization (`cor:tensor expander one variable`)**:
   `tProduct_expander_chernoff_bound_id` and the explicit closed-form exponential tail bound
   `tProduct_expander_chernoff_bound_id_exp`.

The joint non-vacuity witness and compiling errata counterexamples live in
`Papers.arxiv_2109_13831.WitnessesAndErrata`.

## Main declarations

- `Papers.arxiv_2109_13831.polyPowFn`
- `Papers.arxiv_2109_13831.tKyFanNorm_mono_of_tLe`
- `Papers.arxiv_2109_13831.tKyFanNorm_tExp_smul_ge`
- `Papers.arxiv_2109_13831.tKyFanNorm_polyPowFn_tAbs_le`
- `Papers.arxiv_2109_13831.tProduct_expander_chernoff_bound`
- `Papers.arxiv_2109_13831.tProduct_expander_chernoff_bound_id`
- `Papers.arxiv_2109_13831.tProduct_expander_chernoff_bound_id_exp`
-/

public section

noncomputable section

open Finset Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2109_13831

/-! ### 1. Polynomial-Power Functional Calculus, Loewner Monotonicity, and Jensen Bound -/

section ChernoffHelpers

/-- Nonnegative-coefficient polynomial raised to power `s`:
`polyPowFn a n s x = (∑ l ∈ Finset.range (n + 1), a l * x ^ l) ^ s`. -/
@[expose] def polyPowFn (a : ℕ → ℝ) (n : ℕ) (s : ℝ) (x : ℝ) : ℝ :=
  (∑ l ∈ Finset.range (n + 1), a l * x ^ l) ^ s

theorem polyPowFn_def (a : ℕ → ℝ) (n : ℕ) (s : ℝ) (x : ℝ) :
    polyPowFn a n s x = (∑ l ∈ Finset.range (n + 1), a l * x ^ l) ^ s := rfl

@[simp]
theorem polyPowFn_id_coeff :
    polyPowFn (fun l ↦ if l = 1 then (1 : ℝ) else 0) 1 1 = id := by
  ext x
  simp [polyPowFn, Real.rpow_one]

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma convexOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert i s hi ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) =
          f i + fun x ↦ ∑ j ∈ s, f j x := funext fun x ↦ Finset.sum_insert hi
      rw [heq]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The tensor exponential of any T-symmetric real tensor is TPD. -/
theorem isTPD_tExp_of_isTSymm {m p : ℕ} [NeZero p] {A : Tensor3 m m p ℝ} (hA : IsTSymm A) :
    IsTPD (tExp A) := by
  rw [isTPD_iff_bcirc_posDef, bcirc_tExp]
  exact (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm A).mp hA)).posDef_exp

/-- `tCfc f A` is T-symmetric for any real tensor `A`. -/
theorem isTSymm_tCfc {m p : ℕ} [NeZero p] (f : ℝ → ℝ) (A : Tensor3 m m p ℝ) :
    IsTSymm (tCfc f A) := by
  rw [isTSymm_iff_bcirc_isSymm, ← Matrix.isHermitian_iff_isSymm, bcirc_tCfc]
  exact isHermitian_cfc f (bcirc A)

/-- For a T-symmetric real tensor `A`, `tCfc id A = A`. -/
theorem tCfc_id_of_isTSymm {m p : ℕ} [NeZero p] {A : Tensor3 m m p ℝ} (hA : IsTSymm A) :
    tCfc id A = A := by
  apply bcirc_injective
  rw [bcirc_tCfc]
  have hH : IsSelfAdjoint (bcirc A) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp
      (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm A).mp hA))
  exact cfc_id ℝ (bcirc A)

private lemma isTSymm_sum_fin {V : Type*} {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (hg : ∀ v, IsTSymm (g v)) (κ : ℕ) (ω : ℕ → V) :
    IsTSymm (∑ j : Fin κ, g (ω j.1)) := by
  rw [isTSymm_iff_bcirc_isSymm]
  have hbc : bcirc (∑ j : Fin κ, g (ω j.1)) = ∑ j : Fin κ, bcirc (g (ω j.1)) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [bcirc_apply, Matrix.sum_apply, Finset.sum_apply]
  rw [hbc, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (isTSymm_iff_bcirc_isSymm _).mp (hg (ω j.1))

private lemma tKyFanNorm_eq_kyFanSum {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (C : Tensor3 m n p 𝕜) :
    tKyFanNorm k C = (bcirc C).toEuclideanLin.kyFanSum k := by
  rw [tKyFanNorm_eq_tUnitarilyInvariantNorm, tUnitarilyInvariantNorm_def,
    TauCeti.UnitarilyInvariantSeminorm.kyFan_apply]

private lemma tKyFanNorm_nonneg {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (C : Tensor3 m n p 𝕜) : 0 ≤ tKyFanNorm k C := by
  rw [tKyFanNorm_eq_kyFanSum]
  exact LinearMap.kyFanSum_nonneg _ _

/-- Monotonicity of `tKyFanNorm k` under the T-product Loewner order `tLe A B` when `A` is TPSD. -/
theorem tKyFanNorm_mono_of_tLe {m p : ℕ} [NeZero p] (k : ℕ) {A B : Tensor3 m m p ℝ}
    (hA : IsTPSD A) (hAB : tLe A B) : tKyFanNorm k A ≤ tKyFanNorm k B := by
  have hAp : (bcirc A).PosSemidef := (isTPSD_iff_bcirc_posSemidef A).mp hA
  have hBAp : (bcirc (B - A)).PosSemidef := (isTPSD_iff_bcirc_posSemidef (B - A)).mp hAB
  have hBp : (bcirc B).PosSemidef := by
    rw [show bcirc B = bcirc A + bcirc (B - A) by rw [← bcirc_add, add_sub_cancel]]
    exact hAp.add hBAp
  let N := Fintype.card (Fin p × Fin m)
  let r := min k N
  have hr : r ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin p × Fin m)) := by
    rw [finrank_euclideanSpace]; exact min_le_right _ _
  have hkyA : (bcirc A).toEuclideanLin.kyFanSum k = (bcirc A).toEuclideanLin.kyFanSum r := by
    have hrk := (bcirc A).toEuclideanLin.kyFanSum_min_finrank_range k
    have hle1 := (bcirc A).toEuclideanLin.kyFanSum_mono (min_le_left k N)
    have hle2 : (bcirc A).toEuclideanLin.kyFanSum k ≤ (bcirc A).toEuclideanLin.kyFanSum r := by
      rw [← hrk]
      refine (bcirc A).toEuclideanLin.kyFanSum_mono (min_le_min_left k ?_)
      simpa only [finrank_euclideanSpace] using (bcirc A).toEuclideanLin.finrank_range_le
    exact le_antisymm hle2 hle1
  obtain ⟨v, hv, hsum_v⟩ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hAp).exists_orthonormal_sum_re_inner_eq_kyFanSum hr
  have hpt : ∀ i : Fin r,
      RCLike.re ⟪v i, (bcirc A).toEuclideanLin (v i)⟫_ℝ ≤
        RCLike.re ⟪v i, (bcirc B).toEuclideanLin (v i)⟫_ℝ := fun i ↦ by
    have hpos := (Matrix.isPositive_toEuclideanLin_iff.mpr hBAp).inner_nonneg_right (v i)
    have hdiff : (bcirc (B - A)).toEuclideanLin =
        (bcirc B).toEuclideanLin - (bcirc A).toEuclideanLin := by
      rw [bcirc_sub, map_sub]
    rw [hdiff, LinearMap.sub_apply, inner_sub_right] at hpos
    simpa only [RCLike.re_to_real, sub_nonneg] using hpos
  have hB_le : (∑ i : Fin r, RCLike.re ⟪v i, (bcirc B).toEuclideanLin (v i)⟫_ℝ) ≤
      (bcirc B).toEuclideanLin.kyFanSum r := by
    have hnorm := (bcirc B).toEuclideanLin.norm_sum_inner_le_kyFanSum hv hv
    rw [Fintype.card_fin] at hnorm
    exact (le_abs_self _).trans hnorm
  rw [tKyFanNorm_eq_kyFanSum, tKyFanNorm_eq_kyFanSum, hkyA, ← hsum_v]
  exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans
    (hB_le.trans ((bcirc B).toEuclideanLin.kyFanSum_mono (min_le_left k N)))

private lemma exp_matrix_apply_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (μ : ℝ)
    (hv : B.toEuclideanLin v = μ • v) :
    (NormedSpace.exp B).toEuclideanLin v = Real.exp μ • v := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  have hpow : ∀ n : ℕ, (B ^ n).toEuclideanLin v = (μ ^ n) • v := fun n ↦ by
    induction n with
    | zero => simp [Matrix.toEuclideanLin]
    | succ n ih =>
        rw [pow_succ', show (B * B ^ n).toEuclideanLin =
            B.toEuclideanLin ∘ₗ (B ^ n).toEuclideanLin by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
          LinearMap.comp_apply, ih, map_smul, hv, smul_smul, mul_comm, ← pow_succ']
  let φ : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun M N ↦ by simp [map_add]
      map_smul' := fun c M ↦ by simp [map_smul] }
  have hφ_cont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map φ.toAddMonoidHom hφ_cont
  have hfn1 : (φ.toAddMonoidHom ∘ fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • B ^ n) =
      fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹) * μ ^ n) • v := funext fun n ↦ by
    change ((n.factorial : ℝ)⁻¹ • B ^ n).toEuclideanLin v = _
    rw [map_smul, LinearMap.smul_apply, hpow n, smul_smul]
  rw [hfn1] at h1
  have h2 : HasSum (fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹) * μ ^ n) • v) (Real.exp μ • v) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) μ).smul_const v
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using hs
  exact h1.unique h2

/-- Jensen lower bound on the Ky Fan `k`-norm of `tExp (t • Y)` for `IsTPD Y` and
`1 ≤ k ≤ m * p` (repairing Eq. 1799 for `k ≥ 2`):
`k * exp ((t / k) * tKyFanNorm k Y) ≤ tKyFanNorm k (tExp (t • Y))`. -/
theorem tKyFanNorm_tExp_smul_ge {m p k : ℕ} [NeZero p] {Y : Tensor3 m m p ℝ} (hY : IsTPD Y)
    (hk1 : 1 ≤ k) (hk : k ≤ m * p) (t : ℝ) :
    (k : ℝ) * Real.exp ((t / k) * tKyFanNorm k Y) ≤ tKyFanNorm k (tExp (t • Y)) := by
  have hYp : (bcirc Y).PosDef := (isTPD_iff_bcirc_posDef Y).mp hY
  have hYh : (bcirc Y).IsHermitian := hYp.isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hYh
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hcard : Fintype.card (Fin p × Fin m) = m * p := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  let idx : Fin k → Fin (Fintype.card (Fin p × Fin m)) :=
    fun i ↦ ⟨i.1, lt_of_lt_of_le i.isLt (hcard.symm ▸ hk)⟩
  let u : Fin k → EuclideanSpace ℝ (Fin p × Fin m) := fun i ↦ b (idx i)
  have hu : Orthonormal ℝ u :=
    b.orthonormal.comp idx fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have heig_u : ∀ i : Fin k,
      (bcirc Y).toEuclideanLin (u i) = hYh.eigenvalues₀ (idx i) • u i := fun i ↦
    hT.apply_eigenvectorBasis finrank_euclideanSpace (idx i)
  have hexp_u : ∀ i : Fin k,
      (bcirc (tExp (t • Y))).toEuclideanLin (u i) =
        Real.exp (t * hYh.eigenvalues₀ (idx i)) • u i := fun i ↦ by
    rw [bcirc_tExp, bcirc_smul]
    refine exp_matrix_apply_eigenvector (t • bcirc Y) (u i) (t * hYh.eigenvalues₀ (idx i)) ?_
    rw [map_smul, LinearMap.smul_apply, heig_u i, smul_smul]
  have hky_exp : (∑ i : Fin k, Real.exp (t * hYh.eigenvalues₀ (idx i))) ≤
      tKyFanNorm k (tExp (t • Y)) := by
    have hinner : ∑ i : Fin k, ⟪u i, (bcirc (tExp (t • Y))).toEuclideanLin (u i)⟫_ℝ =
        ∑ i : Fin k, Real.exp (t * hYh.eigenvalues₀ (idx i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hexp_u i, inner_smul_right, orthonormal_iff_ite.mp hu i i]; simp
    have hnorm := (bcirc (tExp (t • Y))).toEuclideanLin.norm_sum_inner_le_kyFanSum hu hu
    rw [Fintype.card_fin, hinner, Real.norm_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)] at hnorm
    exact hnorm
  have hky_Y : tKyFanNorm k Y = ∑ i : Fin k, hYh.eigenvalues₀ (idx i) := by
    rw [tKyFanNorm_eq_kyFanSum, LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Matrix.singularValues_toEuclideanLin_of_posSemidef hYp.posSemidef (idx i)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hjens := convexOn_exp.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hk_pos.le)
    (by simp [hk_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    (p := fun i : Fin k ↦ t * hYh.eigenvalues₀ (idx i)) (t := Finset.univ)
  simp only [smul_eq_mul] at hjens
  have hsum_w : (∑ i : Fin k, (k : ℝ)⁻¹ * (t * hYh.eigenvalues₀ (idx i))) =
      (t / k) * tKyFanNorm k Y := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hky_Y]; ring
  have hrhs_w : (∑ i : Fin k, (k : ℝ)⁻¹ * Real.exp (t * hYh.eigenvalues₀ (idx i))) =
      (k : ℝ)⁻¹ * ∑ i : Fin k, Real.exp (t * hYh.eigenvalues₀ (idx i)) :=
    (Finset.mul_sum _ _ _).symm
  rw [hsum_w, hrhs_w] at hjens
  have hmul := mul_le_mul_of_nonneg_left hjens hk_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
  exact hmul.trans hky_exp

/-- `tKyFanNorm k (tOne m p 𝕜) = k` whenever `k ≤ m * p`. -/
theorem tKyFanNorm_tOne_eq {m p k : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (hk : k ≤ m * p) :
    tKyFanNorm k (tOne m p 𝕜) = (k : ℝ) := by
  have hcard : Fintype.card (Fin p × Fin m) = m * p := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have hlin : (bcirc (tOne m p 𝕜)).toEuclideanLin =
      (LinearMap.id : EuclideanSpace 𝕜 (Fin p × Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin p × Fin m)) := by
    rw [bcirc_tOne]; ext x i; simp [Matrix.toEuclideanLin]
  have hup : tKyFanNorm k (tOne m p 𝕜) ≤ (k : ℝ) := by
    rw [tKyFanNorm_eq_kyFanSum, hlin, LinearMap.kyFanSum_def]
    exact (Finset.sum_le_sum fun j _ ↦
      LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ by simp) j).trans_eq
      (by simp [Finset.sum_const, Finset.card_range])
  have hlo : (k : ℝ) ≤ tKyFanNorm k (tOne m p 𝕜) := by
    let b := EuclideanSpace.basisFun (Fin p × Fin m) 𝕜
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
    let u : Fin k → EuclideanSpace 𝕜 (Fin p × Fin m) :=
      fun i ↦ b (e ⟨i.1, lt_of_lt_of_le i.isLt (hcard.symm ▸ hk)⟩)
    have hu : Orthonormal 𝕜 u := b.orthonormal.comp _ fun _ _ h ↦
      Fin.ext (Fin.mk.inj (e.injective h))
    have hnorm := (bcirc (tOne m p 𝕜)).toEuclideanLin.norm_sum_inner_le_kyFanSum hu hu
    have hsum : ∑ i : Fin k, ⟪u i, (bcirc (tOne m p 𝕜)).toEuclideanLin (u i)⟫_𝕜 = (k : 𝕜) := by
      rw [hlin]
      have h1 : ∀ i : Fin k, ⟪u i, LinearMap.id (u i)⟫_𝕜 = (1 : 𝕜) := fun i ↦ by
        change ⟪u i, u i⟫_𝕜 = 1
        rw [orthonormal_iff_ite.mp hu i i]; simp
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i]; simp
    rw [Fintype.card_fin, hsum, norm_natCast] at hnorm
    exact hnorm
  exact le_antisymm hup hlo

private lemma tKyFanNorm_smul_eq {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (c : 𝕜)
    (C : Tensor3 m n p 𝕜) : tKyFanNorm k (c • C) = ‖c‖ * tKyFanNorm k C := by
  rw [tKyFanNorm_eq_kyFanSum, tKyFanNorm_eq_kyFanSum, bcirc_smul, map_smul,
    LinearMap.kyFanSum_smul]

/-- Ky Fan `k`-norm bound for `polyPowFn a n s` applied to `tAbs P` via Lemma 10 (`s ≥ 1`,
`a l ≥ 0`, `k ≤ m * p`), pulling `a l ^ s` out cleanly (repairing Eq. 1817). -/
theorem tKyFanNorm_polyPowFn_tAbs_le {m p k n : ℕ} [NeZero p] (a : ℕ → ℝ)
    (ha : ∀ l ≤ n, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s) (hk : k ≤ m * p) (P : Tensor3 m m p ℂ) :
    tKyFanNorm k (tCfc (polyPowFn a n s) (tAbs P)) ≤
      (n + 1 : ℝ) ^ (s - 1) *
        (a 0 ^ s * (k : ℝ) +
          ∑ l ∈ Finset.Icc 1 n, a l ^ s * tKyFanNorm k (tRpow (tAbs P) ((l : ℝ) * s))) := by
  let A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := bcirc (tAbs P)
  have hA : A.PosSemidef := by
    rw [show A = CFC.abs (bcirc P) by simp [A]]
    exact Matrix.posSemidef_abs _
  have hAnn : (0 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) ≤ A := hA.nonneg
  have hAh : A.IsHermitian := hA.isHermitian
  have hAsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hAh
  have hspec_nn : ∀ μ ∈ spectrum ℝ A, 0 ≤ μ := fun μ hμ ↦
    spectrum_nonneg_of_nonneg hAnn hμ
  let C : Fin (n + 1) → Tensor3 m m p ℂ := fun i ↦ (a i.1 : ℂ) • tPow (tAbs P) i.1
  have hsum_ineq := tKyFanNorm_sum_rpow_le C k hs
  let q : ℝ → ℝ := fun x ↦ ∑ l ∈ Finset.range (n + 1), a l * x ^ l
  have hq_cont : Continuous q := continuous_finset_sum' _ fun l _ ↦
    continuous_const.mul (continuous_pow l)
  have hsum_bcirc : bcirc (∑ i : Fin (n + 1), C i) = cfc q A := by
    have hb : bcirc (∑ i : Fin (n + 1), C i) =
        ∑ l ∈ Finset.range (n + 1), (a l : ℂ) • A ^ l := by
      rw [show bcirc (∑ i : Fin (n + 1), C i) = ∑ i : Fin (n + 1), bcirc (C i) by
        ext ⟨r1, c1⟩ ⟨r2, c2⟩; simp [bcirc_apply, Matrix.sum_apply, Finset.sum_apply]]
      rw [← Fin.sum_univ_eq_sum_range (fun l ↦ (a l : ℂ) • A ^ l) (n + 1)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [C, bcirc_smul, bcirc_tPow, A]
    have hcfc : cfc q A = ∑ l ∈ Finset.range (n + 1), (a l : ℂ) • A ^ l := by
      rw [show q = ∑ l ∈ Finset.range (n + 1), fun x ↦ a l * x ^ l from
          funext fun x ↦
            (Finset.sum_apply x (Finset.range (n + 1)) (fun l x ↦ a l * x ^ l)).symm,
        cfc_sum (fun l x ↦ a l * x ^ l) A (Finset.range (n + 1))
          (fun l _ ↦ (continuous_const.mul (continuous_pow l)).continuousOn)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [cfc_const_mul (a l) (fun x : ℝ ↦ x ^ l) A (continuous_pow l).continuousOn,
        cfc_pow_id A l hAsa, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    rw [hb, hcfc]
  have hq_spec_nn : ∀ μ ∈ spectrum ℝ A, 0 ≤ q μ := fun μ hμ ↦
    Finset.sum_nonneg fun l hl ↦
      mul_nonneg (ha l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
        (pow_nonneg (hspec_nn μ hμ) l)
  have hcfc_nn : (0 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) ≤ cfc q A :=
    cfc_nonneg hq_spec_nn
  have hlhs_eq : tRpow (tAbs (∑ i : Fin (n + 1), C i)) s = tCfc (polyPowFn a n s) (tAbs P) := by
    apply bcirc_injective
    rw [bcirc_tRpow, bcirc_tAbs, hsum_bcirc, CFC.abs_of_nonneg (cfc q A) hcfc_nn,
      CFC.rpow_eq_cfc_real hcfc_nn, ← cfc_comp' (fun y : ℝ ↦ y ^ s) q A
        (Real.continuous_rpow_const (by linarith)).continuousOn hq_cont.continuousOn,
      bcirc_tCfc]
    rfl
  have hterm : ∀ i : Fin (n + 1),
      tKyFanNorm k (tRpow (tAbs (C i)) s) =
        a i.1 ^ s * tKyFanNorm k (tRpow (tAbs P) ((i.1 : ℝ) * s)) := fun i ↦ by
    have hai : 0 ≤ a i.1 := ha i.1 (Nat.lt_succ_iff.mp i.isLt)
    have hCi_eq : bcirc (C i) = cfc (fun x ↦ a i.1 * x ^ i.1) A := by
      rw [show C i = (a i.1 : ℂ) • tPow (tAbs P) i.1 from rfl, bcirc_smul, bcirc_tPow,
        cfc_const_mul (a i.1) (fun x : ℝ ↦ x ^ i.1) A (continuous_pow _).continuousOn,
        cfc_pow_id A i.1 hAsa, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    have hCi_nn : (0 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) ≤ bcirc (C i) := by
      rw [hCi_eq]
      exact cfc_nonneg fun μ hμ ↦ mul_nonneg hai (pow_nonneg (hspec_nn μ hμ) _)
    have hrhs_bcirc : bcirc (tRpow (tAbs (C i)) s) =
        bcirc (((a i.1 ^ s : ℝ) : ℂ) • tRpow (tAbs P) ((i.1 : ℝ) * s)) := by
      rw [bcirc_tRpow, bcirc_tAbs, CFC.abs_of_nonneg (bcirc (C i)) hCi_nn,
        CFC.rpow_eq_cfc_real hCi_nn, hCi_eq,
        ← cfc_comp' (fun y : ℝ ↦ y ^ s) (fun x ↦ a i.1 * x ^ i.1) A
          (Real.continuous_rpow_const (by linarith)).continuousOn
          (continuous_const.mul (continuous_pow _)).continuousOn]
      have hcongr : cfc (fun x ↦ (a i.1 * x ^ i.1) ^ s) A =
          cfc (fun x ↦ a i.1 ^ s * x ^ ((i.1 : ℝ) * s)) A := by
        refine cfc_congr fun μ hμ ↦ ?_
        have hμ0 : 0 ≤ μ := hspec_nn μ hμ
        rw [Real.mul_rpow hai (pow_nonneg hμ0 _), ← Real.rpow_natCast μ i.1,
          ← Real.rpow_mul hμ0]
      rw [hcongr, cfc_const_mul (a i.1 ^ s) (fun x ↦ x ^ ((i.1 : ℝ) * s)) A
          (Real.continuous_rpow_const (mul_nonneg (Nat.cast_nonneg _) (by linarith))).continuousOn,
        ← CFC.rpow_eq_cfc_real hAnn, RCLike.real_smul_eq_coe_smul (K := ℂ),
        bcirc_smul, bcirc_tRpow]
      rfl
    rw [bcirc_injective hrhs_bcirc, tKyFanNorm_smul_eq, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hai _)]
  have hzero_t : tKyFanNorm k (tRpow (tAbs P) ((0 : ℝ) * s)) = (k : ℝ) := by
    rw [zero_mul, show tRpow (tAbs P) 0 = tOne m p ℂ by
      apply bcirc_injective; rw [bcirc_tRpow, bcirc_tOne]; exact CFC.rpow_zero A hAnn]
    exact tKyFanNorm_tOne_eq hk
  rw [hlhs_eq] at hsum_ineq
  refine hsum_ineq.trans_eq ?_
  congr 1
  · push_cast; rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, hzero_t]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ a (j + 1) ^ s *
    tKyFanNorm k (tRpow (tAbs P) (((j : ℝ) + 1) * s))) n]
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun l hl ↦ ⟨l - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega), by
      have := Finset.mem_Icc.mp hl; omega⟩)
    (fun j _ ↦ by push_cast; rfl)

end ChernoffHelpers

/-! ### 2. Main T-Product Tensor Expander Chernoff Bound (Theorem 1) -/

section MainChernoffBound

private lemma bcirc_tToComplex_tExp {m p : ℕ} [NeZero p] (A : Tensor3 m m p ℝ) :
    bcirc (tToComplex (tExp A)) = NormedSpace.exp (bcirc (tToComplex A)) := by
  rw [bcirc_tToComplex, bcirc_tExp]
  let f : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ →+*
      Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_one' := by ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
      map_mul' := fun M N ↦ by ext i j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun M N ↦ by ext i j; simp }
  have hf_cont : Continuous f :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  have hsmul : ∀ (c : ℝ) (M : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ), f (c • M) = c • f M :=
    fun c M ↦ by ext i j; simp [f]
  let _ : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (bcirc A)).map f hf_cont
  rw [show (f ∘ fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • bcirc A ^ n) =
      fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (f (bcirc A)) ^ n by
      funext n; rw [Function.comp_apply, hsmul, map_pow]] at hs
  exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (f (bcirc A))).unique hs).symm

private lemma walkExpProd_succ' {V : Type*} {m p : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (t a b : ℝ) (k : ℕ) (ω : ℕ → V) :
    walkExpProd g t a b (k + 1) ω =
      tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω 0))) ⋆ₜ
        walkExpProd g t a b k (fun j ↦ ω (j + 1)) := by
  change (List.ofFn fun j : Fin (k + 1) ↦
    tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω j.1)))).foldr tMul
      (tOne m p ℂ) = _
  rw [List.ofFn_succ, List.foldr_cons]; rfl

/-- Bridge between `walkExpProd g (2 * t) 1 τ κ ω` and `tFinProd` of complex powers
`tCpow (tExp (t • g (ω j))) (1 + i τ)`. -/
theorem walkExpProd_two_mul_eq_tFinProd {V : Type*} {m p : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (hg_sym : ∀ v, IsTSymm (g v)) (t τ : ℝ) (κ : ℕ) (ω : ℕ → V) :
    walkExpProd g (2 * t) 1 τ κ ω =
      tFinProd fun j : Fin κ ↦ tCpow (tExp (t • g (ω j.1))) (1 + (τ : ℂ) * Complex.I) := by
  have hsingle : ∀ v : V,
      tCpow (tExp (t • g v)) (1 + (τ : ℂ) * Complex.I) =
        tExp ((((2 * t : ℝ) : ℂ) * (1 + Complex.I * (τ : ℂ)) / 2) • tToComplex (g v)) :=
    fun v ↦ by
      apply bcirc_injective
      rw [bcirc_tCpow, bcirc_tToComplex_tExp, bcirc_tExp, bcirc_smul]
      have hH : (bcirc (tToComplex (t • g v))).IsHermitian := by
        have hs : (bcirc (t • g v)).IsSymm := by
          rw [bcirc_smul]; exact ((isTSymm_iff_bcirc_isSymm _).mp (hg_sym v)).smul t
        ext ⟨k, a⟩ ⟨l, b⟩
        simp only [Matrix.conjTranspose_apply, bcirc_tToComplex, Matrix.map_apply,
          RCLike.star_def, Complex.conj_ofReal]
        exact congrArg Complex.ofReal (congrFun₂ hs (k, a) (l, b))
      rw [hH.cfc_log_exp, bcirc_tToComplex, bcirc_smul, bcirc_tToComplex]
      congr 1; ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul]
      push_cast; ring
  induction κ generalizing ω with
  | zero =>
      rw [tFinProd_zero]; rfl
  | succ k ih =>
      rw [tFinProd_succ, walkExpProd_succ' g (2 * t) 1 τ k ω]
      simp only [Fin.val_zero, Fin.val_succ, Complex.ofReal_one]
      rw [← hsingle (ω 0), ih (fun j ↦ ω (j + 1))]

private lemma convexOn_polyPowFn_exp {a : ℕ → ℝ} {n : ℕ} (ha : ∀ l ≤ n, 0 ≤ a l)
    {s : ℝ} (hs : 1 ≤ s) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ polyPowFn a n s (Real.exp x)) := by
  let q : ℝ → ℝ := fun x ↦ ∑ l ∈ Finset.range (n + 1), a l * Real.exp (l * x)
  have hq_eq : (fun x : ℝ ↦ polyPowFn a n s (Real.exp x)) = fun x ↦ (q x) ^ s := by
    ext x
    simp only [polyPowFn, q, ← Real.exp_nat_mul]
  have hq_conv : ConvexOn ℝ Set.univ q := by
    refine convexOn_finset_sum' (Finset.range (n + 1)) fun l hl ↦ ?_
    have hal : 0 ≤ a l := ha l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    have hcomp : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp ((l : ℝ) * x)) :=
      convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (l : ℝ))
    exact hcomp.smul hal
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦
    Finset.sum_nonneg fun l hl ↦
      mul_nonneg (ha l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (Real.exp_pos _).le
  have hrpow_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ ↦ y ^ s) := convexOn_rpow hs
  rw [hq_eq]
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  calc (q (u • x + v • y)) ^ s
      ≤ (u * q x + v * q y) ^ s :=
          Real.rpow_le_rpow (hq_nn _)
            (by simpa only [smul_eq_mul] using
              hq_conv.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv)
            (by linarith)
    _ ≤ u * (q x) ^ s + v * (q y) ^ s := by
        simpa only [smul_eq_mul] using hrpow_conv.2 (hq_nn x) (hq_nn y) hu hv huv

private lemma integrable_stationaryWalkLaw_tensor_fn {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {m p : ℕ} (g : V → Tensor3 m m p ℝ) (κ : ℕ)
    (F : Tensor3 m m p ℝ → ℝ) :
    Integrable (fun ω : ℕ → V ↦ F (∑ j : Fin κ, g (ω j.1))) (stationaryWalkLaw G hdeg) := by
  cases κ with
  | zero => simp
  | succ k =>
      let Φ : (Fin (k + 1) → V) → ℝ := fun w ↦ F (∑ j : Fin (k + 1), g (w j))
      change Integrable (fun ω : ℕ → V ↦ Φ (fun j : Fin (k + 1) ↦ ω j.1))
        (stationaryWalkLaw G hdeg)
      exact integrable_stationaryWalkLaw_prefix G hdeg k Φ

private lemma continuous_tAbs_matrix (m p : ℕ) :
    Continuous (CFC.abs :
      Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) := by
  have heq : (CFC.abs :
      Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) =
      fun A ↦ cfc Real.sqrt (Aᴴ * A) := by
    ext A
    rw [CFC.abs, Matrix.star_eq_conjTranspose,
      CFC.sqrt_eq_real_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg, cfcₙ_eq_cfc]
  rw [heq]
  exact (TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).comp_continuous
    ((continuous_id.matrix_conjTranspose).mul continuous_id)
    fun A ↦ Matrix.isHermitian_conjTranspose_mul_self A

private lemma continuous_bcirc_walkExpProd {V : Type*} {m p : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (hg_sym : ∀ v, IsTSymm (g v)) (t : ℝ) (κ : ℕ) (ω : ℕ → V) :
    Continuous fun τ : ℝ ↦ bcirc (walkExpProd g (2 * t) 1 τ κ ω) := by
  simp_rw [walkExpProd_two_mul_eq_tFinProd g hg_sym t _ κ ω, bcirc_tFinProd, bcirc_tCpow]
  refine continuous_matFinProd fun j ↦
    (NormedSpace.contDiff_exp (𝕂 := ℂ) (k := ⊤)).continuous.comp ?_
  exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).smul
    continuous_const)

private lemma norm_bcirc_tRpow_tAbs_le {m p : ℕ} [NeZero p] (P : Tensor3 m m p ℂ)
    {M q : ℝ} (hP : ‖bcirc P‖ ≤ M) (hq : 0 ≤ q) :
    ‖bcirc (tRpow (tAbs P) q)‖ ≤ M ^ q := by
  have hM : 0 ≤ M := (norm_nonneg (bcirc P)).trans hP
  have hpsd : (CFC.abs (bcirc P)).PosSemidef := Matrix.posSemidef_abs _
  have hnorm_abs : ‖CFC.abs (bcirc P)‖ ≤ M := by simpa [Matrix.norm_abs] using hP
  rw [bcirc_tRpow, bcirc_tAbs]
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [CFC.rpow_zero _ hpsd.nonneg, Real.rpow_zero]
    exact Matrix.l2_opNorm_one_le
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have h0 : CFC.abs (bcirc P) ^ q = 0 := Subsingleton.elim _ 0
      rw [h0, norm_zero]
      exact Real.rpow_nonneg hM q
    · have : Nonempty (Fin p × Fin m) := ⟨⟨0, ⟨0, hm_pos⟩⟩⟩
      rw [(Matrix.posSemidef_rpow (CFC.abs (bcirc P)) q).l2_opNorm_eq_eigenvalues₀_zero,
        hpsd.eigenvalues₀_rpow hq_pos]
      refine Real.rpow_le_rpow (hpsd.eigenvalues₀_nonneg _) ?_ hq
      rw [← hpsd.l2_opNorm_eq_eigenvalues₀_zero]
      exact hnorm_abs

private lemma tKyFanNorm_tRpow_tAbs_le_card_mul {m p k : ℕ} [NeZero p] (P : Tensor3 m m p ℂ)
    {M q : ℝ} (hP : ‖bcirc P‖ ≤ M) (hq : 0 ≤ q) :
    tKyFanNorm k (tRpow (tAbs P) q) ≤ (k : ℝ) * M ^ q := by
  rw [tKyFanNorm_eq_kyFanSum, LinearMap.kyFanSum_def]
  have hM : 0 ≤ M := (norm_nonneg (bcirc P)).trans hP
  have hx : ∀ x : EuclideanSpace ℂ (Fin p × Fin m),
      ‖(bcirc (tRpow (tAbs P) q)).toEuclideanLin x‖ ≤ M ^ q * ‖x‖ := fun x ↦ by
    have hclm := (Matrix.toEuclideanCLM (n := Fin p × Fin m) (𝕜 := ℂ)
      (bcirc (tRpow (tAbs P) q))).le_opNorm x
    have happ : (Matrix.toEuclideanCLM (n := Fin p × Fin m) (𝕜 := ℂ)
        (bcirc (tRpow (tAbs P) q))) x =
        (bcirc (tRpow (tAbs P) q)).toEuclideanLin x :=
      congrFun (congrArg DFunLike.coe
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (bcirc (tRpow (tAbs P) q)))) x
    rw [happ, Matrix.l2_opNorm_toEuclideanCLM] at hclm
    exact hclm.trans (mul_le_mul_of_nonneg_right (norm_bcirc_tRpow_tAbs_le P hP hq) (norm_nonneg x))
  exact (Finset.sum_le_sum fun j _ ↦
    LinearMap.singularValues_le_of_norm_apply_le (Real.rpow_nonneg hM q) hx j).trans_eq
    (by simp [Finset.sum_const, Finset.card_range])

private lemma continuous_tKyFanNorm_tRpow_tAbs {m p : ℕ} (k : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (F : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) (hF : Continuous F) :
    Continuous fun τ : ℝ ↦
      (CFC.abs (F τ) ^ q).toEuclideanLin.kyFanSum k := by
  have hpow : Continuous fun τ : ℝ ↦ CFC.abs (F τ) ^ q := by
    have heq : (fun τ : ℝ ↦ CFC.abs (F τ) ^ q) =
        fun τ ↦ cfc (fun x : ℝ ↦ x ^ q) (CFC.abs (F τ)) := funext fun τ ↦
      CFC.rpow_eq_cfc_real (Matrix.posSemidef_abs (F τ)).nonneg
    rw [heq]
    exact (TauCeti.continuousOn_matrix_cfc (Real.continuous_rpow_const hq)).comp_continuous
      ((continuous_tAbs_matrix m p).comp hF) fun τ ↦ (Matrix.posSemidef_abs (F τ)).isHermitian
  have hsum : (fun τ : ℝ ↦ (CFC.abs (F τ) ^ q).toEuclideanLin.kyFanSum k) =
      fun τ ↦ ∑ j ∈ Finset.range k,
        if hj : j < Fintype.card (Fin p × Fin m) then
          (Matrix.posSemidef_rpow (CFC.abs (F τ)) q).isHermitian.eigenvalues₀ ⟨j, hj⟩
        else 0 := funext fun τ ↦ by
    rw [LinearMap.kyFanSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · exact Matrix.singularValues_toEuclideanLin_of_posSemidef
        (Matrix.posSemidef_rpow _ q) ⟨j, hj⟩
    · exact LinearMap.singularValues_of_finrank_le _
        (by simpa [finrank_euclideanSpace] using le_of_not_gt hj)
  rw [hsum]
  refine continuous_finset_sum' _ fun j _ ↦ ?_
  split_ifs with hj
  · exact (continuous_apply ⟨j, hj⟩).comp
      (Matrix.continuous_eigenvalues₀.comp
        (hpow.subtype_mk fun τ ↦ (Matrix.posSemidef_rpow (CFC.abs (F τ)) q).isHermitian))
  · exact continuous_const

private lemma integrable_tKyFanNorm_tRpow_tAbs_walkExpProd {V : Type*} {m p k : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (hg_sym : ∀ v, IsTSymm (g v)) {r t s : ℝ}
    (hg_norm : ∀ v, tOpNorm (g v) ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s) (κ l : ℕ) (ω : ℕ → V) :
    Integrable (fun τ : ℝ ↦
      tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ κ ω)) ((l : ℝ) * s)) *
        betaZero τ) := by
  let Mbound : ℝ := Real.exp ((κ : ℝ) * (2 * t) * r)
  have hP_norm : ∀ τ : ℝ, ‖bcirc (walkExpProd g (2 * t) 1 τ κ ω)‖ ≤ Mbound := fun τ ↦
    norm_bcirc_walkExpProd_le g (by linarith) hg_sym hg_norm τ κ ω
  have hq : 0 ≤ (l : ℝ) * s := mul_nonneg (Nat.cast_nonneg l) hs
  have hcont : Continuous fun τ : ℝ ↦
      tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ κ ω)) ((l : ℝ) * s)) *
        betaZero τ := by
    refine Continuous.mul ?_ continuous_betaZero
    have hfun : (fun τ : ℝ ↦
        tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ κ ω)) ((l : ℝ) * s))) =
        fun τ ↦ (CFC.abs (bcirc (walkExpProd g (2 * t) 1 τ κ ω)) ^
          ((l : ℝ) * s)).toEuclideanLin.kyFanSum k :=
      funext fun τ ↦ by rw [tKyFanNorm_eq_kyFanSum, bcirc_tRpow, bcirc_tAbs]
    rw [hfun]
    exact continuous_tKyFanNorm_tRpow_tAbs k hq _ (continuous_bcirc_walkExpProd g hg_sym t κ ω)
  refine (integrable_betaZero.const_mul ((k : ℝ) * Mbound ^ ((l : ℝ) * s))).mono'
    hcont.aestronglyMeasurable (ae_of_all volume fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (tKyFanNorm_nonneg _ _) (betaZero_pos τ).le)]
  exact mul_le_mul_of_nonneg_right
    (tKyFanNorm_tRpow_tAbs_le_card_mul (walkExpProd g (2 * t) 1 τ κ ω) (hP_norm τ) hq)
    (betaZero_pos τ).le

private lemma integrable_tKyFanNorm_polyPowFn_walkExpProd {V : Type*} {m p k n κ : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (hg_sym : ∀ v, IsTSymm (g v)) {r t s : ℝ}
    (hg_norm : ∀ v, tOpNorm (g v) ≤ r) (ht : 0 ≤ t) (a : ℕ → ℝ) (ha : ∀ l ≤ n, 0 ≤ a l)
    (hs : 1 ≤ s) (hk : k ≤ m * p) (ω : ℕ → V) :
    Integrable (fun τ : ℝ ↦
      tKyFanNorm k (tCfc (polyPowFn a n s) (tAbs (walkExpProd g (2 * t) 1 τ κ ω))) *
        betaZero τ) := by
  let P : ℝ → Tensor3 m m p ℂ := fun τ ↦ walkExpProd g (2 * t) 1 τ κ ω
  have hint_rhs : Integrable (fun τ : ℝ ↦
      (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
        ∑ l ∈ Finset.Icc 1 n, a l ^ s * tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s))) *
          betaZero τ) := by
    have h1 : (fun τ : ℝ ↦
        (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
          ∑ l ∈ Finset.Icc 1 n, a l ^ s * tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s))) *
            betaZero τ) =
        fun τ ↦ ((n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ))) * betaZero τ +
          ∑ l ∈ Finset.Icc 1 n, ((n + 1 : ℝ) ^ (s - 1) * a l ^ s) *
            (tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s)) * betaZero τ) := funext fun τ ↦ by
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1]
    exact (integrable_betaZero.const_mul _).add
      (MeasureTheory.integrable_finsetSum _ fun l _ ↦
        (integrable_tKyFanNorm_tRpow_tAbs_walkExpProd g hg_sym hg_norm ht
          (by linarith) κ l ω).const_mul _)
  have hcont : Continuous fun τ : ℝ ↦
      tKyFanNorm k (tCfc (polyPowFn a n s) (tAbs (P τ))) * betaZero τ := by
    refine Continuous.mul ?_ continuous_betaZero
    have hcfc_cont : Continuous fun τ : ℝ ↦ cfc (polyPowFn a n s) (CFC.abs (bcirc (P τ))) := by
      have hpc : Continuous (polyPowFn a n s) :=
        (Real.continuous_rpow_const (by linarith)).comp
          (continuous_finset_sum' _ fun _ _ ↦ continuous_const.mul (continuous_pow _))
      exact (TauCeti.continuousOn_matrix_cfc hpc).comp_continuous
        ((continuous_tAbs_matrix m p).comp (continuous_bcirc_walkExpProd g hg_sym t κ ω))
        fun τ ↦ (Matrix.posSemidef_abs _).isHermitian
    have hspec_nn : ∀ (τ : ℝ) (x : ℝ), x ∈ spectrum ℝ (CFC.abs (bcirc (P τ))) →
        0 ≤ polyPowFn a n s x := fun τ x hx ↦ by
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.posSemidef_abs _).nonneg hx
      exact Real.rpow_nonneg (Finset.sum_nonneg fun l hl ↦
        mul_nonneg (ha l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (pow_nonneg hx0 l)) _
    have hfun : (fun τ : ℝ ↦ tKyFanNorm k (tCfc (polyPowFn a n s) (tAbs (P τ)))) =
        fun τ ↦ ∑ j ∈ Finset.range k,
          if hj : j < Fintype.card (Fin p × Fin m) then
            (Matrix.posSemidef_cfc_of_nonneg (A := CFC.abs (bcirc (P τ)))
              (hspec_nn τ)).isHermitian.eigenvalues₀ ⟨j, hj⟩
          else 0 := funext fun τ ↦ by
      rw [tKyFanNorm_eq_kyFanSum, LinearMap.kyFanSum_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · simp only [bcirc_tCfc, bcirc_tAbs]
        exact Matrix.singularValues_toEuclideanLin_of_posSemidef
          (Matrix.posSemidef_cfc_of_nonneg (hspec_nn τ)) ⟨j, hj⟩
      · exact LinearMap.singularValues_of_finrank_le _
          (by simpa [finrank_euclideanSpace] using le_of_not_gt hj)
    rw [hfun]
    exact continuous_finset_sum' _ fun j _ ↦ by
      split_ifs with hj
      · exact (continuous_apply ⟨j, hj⟩).comp
          (Matrix.continuous_eigenvalues₀.comp
            (hcfc_cont.subtype_mk fun τ ↦
              isHermitian_cfc (polyPowFn a n s) (CFC.abs (bcirc (P τ)))))
      · exact continuous_const
  refine hint_rhs.mono' hcont.aestronglyMeasurable (ae_of_all volume fun τ ↦ ?_)
  have hnn : 0 ≤ tKyFanNorm k (tCfc (polyPowFn a n s) (tAbs (P τ))) * betaZero τ :=
    mul_nonneg (tKyFanNorm_nonneg k _) (betaZero_pos τ).le
  change ‖tKyFanNorm k (tCfc (polyPowFn a n s) (tAbs (P τ))) * betaZero τ‖ ≤ _
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right (tKyFanNorm_polyPowFn_tAbs_le a ha hs hk (P τ))
    (betaZero_pos τ).le

private lemma walkExpProd_two_mul_congr {V : Type*} {m p : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (hg_sym : ∀ v, IsTSymm (g v)) (t τ : ℝ) (κ : ℕ)
    {ω₁ ω₂ : ℕ → V} (h : ∀ j < κ, ω₁ j = ω₂ j) :
    walkExpProd g (2 * t) 1 τ κ ω₁ = walkExpProd g (2 * t) 1 τ κ ω₂ := by
  simp_rw [walkExpProd_two_mul_eq_tFinProd g hg_sym]
  congr 1; funext j; rw [h j.1 j.isLt]

private lemma integral_walkExpProd_swap {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {m p k : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (hg_sym : ∀ v, IsTSymm (g v)) {r t s : ℝ} (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (κ l : ℕ) :
    ∫ ω, (∫ τ : ℝ, tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ κ ω)) ((l : ℝ) * s)) *
        betaZero τ) ∂(stationaryWalkLaw G hdeg) =
      ∫ τ : ℝ, (∫ ω, tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ κ ω)) ((l : ℝ) * s))
          ∂(stationaryWalkLaw G hdeg)) * betaZero τ := by
  let μ := stationaryWalkLaw G hdeg
  let P : (ℕ → V) → ℝ → Tensor3 m m p ℂ := fun ω τ ↦ walkExpProd g (2 * t) 1 τ κ ω
  cases κ with
  | zero =>
      simp only [walkExpProd_two_mul_eq_tFinProd g hg_sym, tFinProd_zero]
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  | succ k' =>
      let extW : (Fin (k' + 1) → V) → (ℕ → V) := fun w j ↦
        if hj : j < k' + 1 then w ⟨j, hj⟩ else w 0
      have heq_ext : ∀ (ω : ℕ → V) (τ : ℝ),
          P ω τ = P (extW (fun j : Fin (k' + 1) ↦ ω j.1)) τ := fun ω τ ↦
        walkExpProd_two_mul_congr g hg_sym t τ (k' + 1)
          fun j hj ↦ by dsimp only [extW]; split_ifs; rfl
      let Φ : (Fin (k' + 1) → V) → ℝ → ℝ := fun w τ ↦
        tKyFanNorm k (tRpow (tAbs (P (extW w) τ)) ((l : ℝ) * s))
      rw [show (∫ ω, (∫ τ : ℝ, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) *
            betaZero τ) ∂μ) =
          ∫ ω, (∫ τ : ℝ, Φ (fun j : Fin (k' + 1) ↦ ω j.1) τ * betaZero τ) ∂μ from
        integral_congr_ae (ae_of_all μ fun ω ↦
          integral_congr_ae (ae_of_all volume fun τ ↦ by
            dsimp only [Φ]; rw [← heq_ext ω τ]))]
      rw [stationaryWalkLaw_integral_prefix G hdeg k' (fun w ↦ ∫ τ : ℝ, Φ w τ * betaZero τ)]
      have hfin : (∑ w : Fin (k' + 1) → V,
          (∏ i : Fin k', G.randomWalkMatrix (w i.castSucc) (w i.succ)) *
            ∫ τ : ℝ, Φ w τ * betaZero τ) =
          ∫ τ : ℝ, (∑ w : Fin (k' + 1) → V,
            (∏ i : Fin k', G.randomWalkMatrix (w i.castSucc) (w i.succ)) * Φ w τ) *
              betaZero τ := by
        simp_rw [← integral_const_mul]
        rw [← MeasureTheory.integral_finsetSum Finset.univ fun w _ ↦
          (integrable_tKyFanNorm_tRpow_tAbs_walkExpProd g hg_sym hg_norm ht hs
            (k' + 1) l (extW w)).const_mul _]
        refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
        dsimp only
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hfin, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
      dsimp only
      rw [← mul_assoc]
      congr 1
      rw [← stationaryWalkLaw_integral_prefix G hdeg k' (fun w ↦ Φ w τ)]
      refine (integral_congr_ae (ae_of_all μ fun ω ↦ ?_)).symm
      dsimp only [Φ]
      exact congrArg (fun X ↦ tKyFanNorm k (tRpow (tAbs X) ((l : ℝ) * s))) (heq_ext ω τ)

private lemma integrable_walkExpProd_rpow_integral {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {m p k : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (hg_sym : ∀ v, IsTSymm (g v)) (t s : ℝ) (κ l : ℕ) :
    Integrable (fun ω : ℕ → V ↦
      ∫ τ : ℝ, tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ κ ω)) ((l : ℝ) * s)) *
        betaZero τ) (stationaryWalkLaw G hdeg) := by
  cases κ with
  | zero =>
      simp only [walkExpProd_two_mul_eq_tFinProd g hg_sym, tFinProd_zero]
      exact integrable_const _
  | succ k' =>
      let extW : (Fin (k' + 1) → V) → (ℕ → V) := fun w j ↦
        if hj : j < k' + 1 then w ⟨j, hj⟩ else w 0
      let Φ : (Fin (k' + 1) → V) → ℝ := fun w ↦
        ∫ τ : ℝ,
          tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ (k' + 1) (extW w)))
            ((l : ℝ) * s)) * betaZero τ
      have hfun : (fun ω : ℕ → V ↦
          ∫ τ : ℝ,
            tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ (k' + 1) ω)) ((l : ℝ) * s)) *
              betaZero τ) =
          fun ω ↦ Φ (fun j : Fin (k' + 1) ↦ ω j.1) := funext fun ω ↦ by
        congr 1; ext τ
        exact congrArg (fun X ↦ tKyFanNorm k (tRpow (tAbs X) ((l : ℝ) * s)) * betaZero τ)
          (walkExpProd_two_mul_congr g hg_sym t τ (k' + 1)
            fun j hj ↦ by dsimp only [extW]; split_ifs; rfl)
      rw [hfun]
      exact integrable_stationaryWalkLaw_prefix G hdeg k' Φ

private lemma walkExpProd_term_integral_le {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p k n κ : ℕ} [NeZero p] {lam r t s : ℝ} {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r) (hs : 1 ≤ s)
    (hk1 : 1 ≤ k) (hk : k ≤ m * p) (ht_pos : 0 < t)
    (ht_small : 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t < Real.pi)
    {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    let WS : ℝ := (k : ℝ) * m * p + Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) * m * p)
    ∫ ω, (∫ τ : ℝ,
        tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ κ ω)) ((l : ℝ) * s)) * betaZero τ)
        ∂(stationaryWalkLaw G hdeg) ≤
      WS * (2 * Real.pi / (Real.pi - 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t)) *
        Real.exp (4 * (κ : ℝ) / (1 - lam) +
          2 * (κ : ℝ) * (l : ℝ) * s * r * (1 + 8 / (1 - lam)) * t) := by
  dsimp only
  let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
  let μ := stationaryWalkLaw G hdeg
  let P : (ℕ → V) → ℝ → Tensor3 m m p ℂ := fun ω τ ↦ walkExpProd g (2 * t) 1 τ κ ω
  let WS : ℝ := (k : ℝ) * m * p + Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) * m * p)
  have hr0 : 0 ≤ r := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact (norm_nonneg (bcirc (g v₀))).trans (hg_norm v₀)
  have hlam0 : 0 ≤ lam := nonneg_of_mul_nonneg_right hG.nonneg (Nat.cast_pos.mpr hd)
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have hls : 1 ≤ (l : ℝ) * s := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    nlinarith
  let α_l : ℝ := 2 * (κ : ℝ) * (l : ℝ) * s * r * (1 + 8 / (1 - lam)) * t
  have hα_l_nn : 0 ≤ α_l := by positivity
  have hα_l_le : α_l ≤ 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t := by
    have hlnR : (l : ℝ) ≤ n := by exact_mod_cast hln
    dsimp only [α_l]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlnR (by positivity)) (by linarith)) hr0) (by positivity))
      ht_pos.le
  have hα_l_lt : α_l < Real.pi := hα_l_le.trans_lt ht_small
  rw [integral_walkExpProd_swap hdeg g hg_sym hg_norm ht_pos.le (by linarith) κ l]
  have hpt_τ : ∀ τ : ℝ,
      (∫ ω, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) ∂μ) * betaZero τ ≤
        WS * Real.exp (4 * (κ : ℝ) / (1 - lam)) *
          (Real.exp (α_l * Real.sqrt (1 + τ ^ 2)) *
            (Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)))) := fun τ ↦ by
    have hwalk := expanderWalk_expectation_tKyFanNorm_abs_rpow_le hG hd hlam_lt
      (by linarith : 0 ≤ 2 * t) hg_sym hg_norm hk1 hk hls τ κ
    have hexp_eq : (κ : ℝ) * ((l : ℝ) * s * (2 * t) * r * Real.sqrt (1 + τ ^ 2) +
        4 / (1 - lam) + 8 * ((l : ℝ) * s) * (2 * t) * r * Real.sqrt (1 + τ ^ 2) / (1 - lam)) =
        4 * (κ : ℝ) / (1 - lam) + α_l * Real.sqrt (1 + τ ^ 2) := by
      dsimp only [α_l]; ring
    rw [hexp_eq, Real.exp_add] at hwalk
    have hbeta_eq : betaZero τ = Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)) := betaZero_def τ
    rw [hbeta_eq]
    exact (mul_le_mul_of_nonneg_right hwalk (div_nonneg Real.pi_pos.le
      (by linarith [Real.cosh_pos (Real.pi * τ)]))).trans_eq (by dsimp only [WS]; ring)
  have hint_L : Integrable (fun τ : ℝ ↦
      (∫ ω, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) ∂μ) * betaZero τ) := by
    have hmaj_int : Integrable (fun τ : ℝ ↦
        (WS * Real.exp (4 * (κ : ℝ) / (1 - lam))) *
          (Real.exp (α_l * Real.sqrt (1 + τ ^ 2)) *
            (Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1))))) :=
      (integrable_betaZero_expr_mul_exp hα_l_lt).const_mul _
    have hcont_L : Continuous fun τ : ℝ ↦
        (∫ ω, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) ∂μ) * betaZero τ := by
      refine Continuous.mul ?_ continuous_betaZero
      cases κ with
      | zero =>
          simp only [P, walkExpProd_two_mul_eq_tFinProd g hg_sym, tFinProd_zero, integral_const,
            Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
          exact continuous_const
      | succ k' =>
          let extW : (Fin (k' + 1) → V) → (ℕ → V) := fun w j ↦
            if hj : j < k' + 1 then w ⟨j, hj⟩ else w 0
          have hfun : (fun τ : ℝ ↦
              ∫ ω, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) ∂μ) =
              fun τ ↦ (Fintype.card V : ℝ)⁻¹ * ∑ w : Fin (k' + 1) → V,
                (∏ i : Fin k', G.randomWalkMatrix (w i.castSucc) (w i.succ)) *
                  tKyFanNorm k (tRpow (tAbs (P (extW w) τ)) ((l : ℝ) * s)) := funext fun τ ↦ by
            rw [← stationaryWalkLaw_integral_prefix G hdeg k'
              (fun w ↦ tKyFanNorm k (tRpow (tAbs (P (extW w) τ)) ((l : ℝ) * s)))]
            refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
            dsimp only [P]
            exact congrArg (fun X ↦ tKyFanNorm k (tRpow (tAbs X) ((l : ℝ) * s)))
              (walkExpProd_two_mul_congr g hg_sym t τ (k' + 1)
                fun j hj ↦ by dsimp only [extW]; split_ifs; rfl).symm
          rw [hfun]
          refine continuous_const.mul (continuous_finset_sum' _ fun w _ ↦
            continuous_const.mul ?_)
          have hq : 0 ≤ (l : ℝ) * s := mul_nonneg (Nat.cast_nonneg l) (by linarith)
          have hfun2 : (fun τ : ℝ ↦
              tKyFanNorm k (tRpow (tAbs (P (extW w) τ)) ((l : ℝ) * s))) =
              fun τ ↦ (CFC.abs (bcirc (P (extW w) τ)) ^ ((l : ℝ) * s)).toEuclideanLin.kyFanSum
                k :=
            funext fun τ ↦ by rw [tKyFanNorm_eq_kyFanSum, bcirc_tRpow, bcirc_tAbs]
          rw [hfun2]
          exact continuous_tKyFanNorm_tRpow_tAbs k hq (fun τ ↦ bcirc (P (extW w) τ))
            (continuous_bcirc_walkExpProd g hg_sym t (k' + 1) (extW w))
    refine hmaj_int.mono' hcont_L.aestronglyMeasurable (ae_of_all volume fun τ ↦ ?_)
    have hnn : 0 ≤ (∫ ω, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) ∂μ) * betaZero τ :=
      mul_nonneg (integral_nonneg fun ω ↦ tKyFanNorm_nonneg k _) (betaZero_pos τ).le
    rw [Real.norm_of_nonneg hnn]
    exact hpt_τ τ
  have hint_R : Integrable (fun τ : ℝ ↦
      WS * Real.exp (4 * (κ : ℝ) / (1 - lam)) *
        (Real.exp (α_l * Real.sqrt (1 + τ ^ 2)) *
          (Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1))))) :=
    (integrable_betaZero_expr_mul_exp hα_l_lt).const_mul _
  have hstep_int := integral_mono hint_L hint_R hpt_τ
  rw [integral_const_mul] at hstep_int
  have hbeta_tail := integral_betaZero_expr_mul_exp_le hα_l_nn hα_l_lt
  have hpi_mono : 2 * Real.pi / (Real.pi - α_l) ≤
      2 * Real.pi / (Real.pi - 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t) :=
    div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ht_small) (sub_le_sub_left hα_l_le _)
  have hWS_nn : 0 ≤ WS * Real.exp (4 * (κ : ℝ) / (1 - lam)) := by positivity
  calc ∫ τ : ℝ, (∫ ω, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) ∂μ) * betaZero τ
      ≤ (WS * Real.exp (4 * (κ : ℝ) / (1 - lam))) *
          (Real.exp α_l * (2 * Real.pi / (Real.pi - α_l))) :=
        hstep_int.trans (mul_le_mul_of_nonneg_left hbeta_tail hWS_nn)
    _ ≤ (WS * Real.exp (4 * (κ : ℝ) / (1 - lam))) *
          (Real.exp α_l *
            (2 * Real.pi /
              (Real.pi - 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpi_mono (Real.exp_pos _).le) hWS_nn
    _ = WS * (2 * Real.pi /
          (Real.pi - 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t)) *
          Real.exp (4 * (κ : ℝ) / (1 - lam) + α_l) := by
        rw [Real.exp_add]; ring

private lemma chernoff_rhs_alg {ki expv powv a0k a0s WS K Ptail sumL : ℝ}
    (h0 : ki * a0k = a0s) (hWS : ki * WS = K) :
    (ki * expv) * (powv * (a0k + WS * Ptail * sumL)) =
      powv * expv * (a0s + K * Ptail * sumL) := by
  rw [← h0, ← hWS]; ring

private lemma chernoff_markov_le_expect_W {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {m p k n κ : ℕ} [NeZero p] {t ϑ s : ℝ} {a : ℕ → ℝ}
    {g : V → Tensor3 m m p ℝ} (hk1 : 1 ≤ k) (hk : k ≤ m * p) (ht_pos : 0 < t)
    (hcond1 : ∀ᵐ ω ∂(stationaryWalkLaw G hdeg),
      tLe (tExp (t • tCfc (polyPowFn a n s) (∑ j : Fin κ, g (ω j.1))))
        (tCfc (polyPowFn a n s) (tExp (t • ∑ j : Fin κ, g (ω j.1)))))
    (hcond2 : ∀ᵐ ω ∂(stationaryWalkLaw G hdeg),
      IsTPD (tCfc (polyPowFn a n s) (∑ j : Fin κ, g (ω j.1)))) :
    (stationaryWalkLaw G hdeg).real
        {ω | ϑ ≤ tKyFanNorm k (tCfc (polyPowFn a n s) (∑ j : Fin κ, g (ω j.1)))} ≤
      (k : ℝ)⁻¹ * Real.exp (-(ϑ * t / k)) *
        ∫ ω, tKyFanNorm k (tCfc (polyPowFn a n s) (tExp (t • ∑ j : Fin κ, g (ω j.1))))
          ∂(stationaryWalkLaw G hdeg) := by
  let μ := stationaryWalkLaw G hdeg
  let f : ℝ → ℝ := polyPowFn a n s
  let S : (ℕ → V) → Tensor3 m m p ℝ := fun ω ↦ ∑ j : Fin κ, g (ω j.1)
  let F : (ℕ → V) → Tensor3 m m p ℝ := fun ω ↦ tCfc f (S ω)
  let Z : (ℕ → V) → ℝ := fun ω ↦ tKyFanNorm k (tExp (t • F ω))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let ε : ℝ := (k : ℝ) * Real.exp (ϑ * t / k)
  have hε_pos : 0 < ε := by positivity
  have hsubset_ae : ∀ᵐ ω ∂μ, ϑ ≤ tKyFanNorm k (F ω) → ε ≤ Z ω := by
    filter_upwards [hcond2] with ω hω_tpd hϑ
    have hjens := tKyFanNorm_tExp_smul_ge hω_tpd hk1 hk t
    calc ε = (k : ℝ) * Real.exp ((t / k) * ϑ) := by dsimp only [ε]; ring_nf
      _ ≤ (k : ℝ) * Real.exp ((t / k) * tKyFanNorm k (F ω)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hϑ (by positivity))) hk_pos.le
      _ ≤ Z ω := hjens
  have hmeas_le : μ.real {ω | ϑ ≤ tKyFanNorm k (F ω)} ≤ μ.real {ω | ε ≤ Z ω} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsubset_ae)
  have hZ_nn : 0 ≤ᵐ[μ] Z := ae_of_all μ fun ω ↦ tKyFanNorm_nonneg _ _
  have hZ_int : Integrable Z μ :=
    integrable_stationaryWalkLaw_tensor_fn hdeg g κ fun X ↦ tKyFanNorm k (tExp (t • tCfc f X))
  have hmarkov : μ.real {ω | ϑ ≤ tKyFanNorm k (F ω)} ≤ ε⁻¹ * ∫ ω, Z ω ∂μ := by
    have hm := mul_meas_ge_le_integral_of_nonneg hZ_nn hZ_int ε
    have hm' := (le_inv_mul_iff₀ hε_pos).mpr hm
    exact hmeas_le.trans (hm'.trans_eq (by rw [mul_comm]))
  have hinvε : ε⁻¹ = (k : ℝ)⁻¹ * Real.exp (-(ϑ * t / k)) := by
    dsimp only [ε]; rw [mul_inv, ← Real.exp_neg]
  let W : (ℕ → V) → ℝ := fun ω ↦ tKyFanNorm k (tCfc f (tExp (t • S ω)))
  have hW_int : Integrable W μ :=
    integrable_stationaryWalkLaw_tensor_fn hdeg g κ fun X ↦ tKyFanNorm k (tCfc f (tExp (t • X)))
  have hZW_le : ∫ ω, Z ω ∂μ ≤ ∫ ω, W ω ∂μ := by
    refine integral_mono_ae hZ_int hW_int ?_
    filter_upwards [hcond1] with ω hω
    have hF_tpd : IsTPSD (tExp (t • F ω)) := by
      have hsym : IsTSymm (t • F ω) := by
        rw [isTSymm_iff_bcirc_isSymm, bcirc_smul]
        exact ((isTSymm_iff_bcirc_isSymm _).mp (isTSymm_tCfc f (S ω))).smul t
      rw [isTPSD_iff_bcirc_posSemidef, bcirc_tExp]
      exact ((Matrix.isHermitian_iff_isSymm.mpr
        ((isTSymm_iff_bcirc_isSymm _).mp hsym)).posDef_exp).posSemidef
    exact tKyFanNorm_mono_of_tLe k hF_tpd hω
  exact hmarkov.trans ((mul_le_mul_of_nonneg_left hZW_le (inv_nonneg.mpr hε_pos.le)).trans_eq
    (by rw [hinvε]))

private lemma chernoff_W_le_RHS {V : Type*} {m p k n κ : ℕ} [NeZero p] {r t s : ℝ} {a : ℕ → ℝ}
    {g : V → Tensor3 m m p ℝ} (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (ha : ∀ l ≤ n, 0 ≤ a l) (hs : 1 ≤ s) (hk : k ≤ m * p) (ht : 0 ≤ t) (ω : ℕ → V) :
    tKyFanNorm k (tCfc (polyPowFn a n s) (tExp (t • ∑ j : Fin κ, g (ω j.1)))) ≤
      (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
        ∑ l ∈ Finset.Icc 1 n, a l ^ s *
          ∫ τ : ℝ, tKyFanNorm k (tRpow (tAbs (walkExpProd g (2 * t) 1 τ κ ω)) ((l : ℝ) * s)) *
            betaZero τ) := by
  let f : ℝ → ℝ := polyPowFn a n s
  let P : ℝ → Tensor3 m m p ℂ := fun τ ↦ walkExpProd g (2 * t) 1 τ κ ω
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    (Real.continuous_rpow_const (by linarith)).comp_continuousOn
      (continuous_finset_sum' _ fun _ _ ↦ continuous_const.mul (continuous_pow _)).continuousOn
  have hf_nn : ∀ x > 0, 0 ≤ f x := fun x hx ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun l hl ↦
      mul_nonneg (ha l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) (pow_nonneg hx.le l)) _
  have hf_conv : ConvexOn ℝ Set.univ (fun x ↦ f (Real.exp x)) := convexOn_polyPowFn_exp ha hs
  have hpt_W : tKyFanNorm k (tCfc f (tExp (t • ∑ j : Fin κ, g (ω j.1)))) ≤
      ∫ τ : ℝ, tKyFanNorm k (tCfc f (tAbs (P τ))) * betaZero τ := by
    let C : Fin κ → Tensor3 m m p ℝ := fun j ↦ tExp (t • g (ω j.1))
    have hC_tpd : ∀ j : Fin κ, IsTPD (C j) := fun j ↦ by
      refine isTPD_tExp_of_isTSymm ?_
      rw [isTSymm_iff_bcirc_isSymm, bcirc_smul]
      exact ((isTSymm_iff_bcirc_isSymm _).mp (hg_sym (ω j.1))).smul t
    have hsum_log : ∑ j : Fin κ, tLog (C j) = t • ∑ j : Fin κ, g (ω j.1) := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_) |>.trans (Finset.smul_sum.symm)
      apply bcirc_injective
      rw [bcirc_tLog, bcirc_tExp, bcirc_smul]
      have hH : (bcirc (t • g (ω j.1))).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm, bcirc_smul]
        exact ((isTSymm_iff_bcirc_isSymm _).mp (hg_sym (ω j.1))).smul t
      exact hH.cfc_log_exp
    have h9 := tMultivariate_kyFan_ineq_arith hC_tpd k hf_cont hf_nn hf_conv
    rw [hsum_log] at h9
    refine h9.trans_eq (integral_congr_ae (ae_of_all volume fun τ ↦ ?_))
    exact congrArg (fun X ↦ tKyFanNorm k (tCfc f (tAbs X)) * betaZero τ)
      (walkExpProd_two_mul_eq_tFinProd g hg_sym t τ κ ω).symm
  have h_rpow_int : ∀ l : ℕ,
      Integrable (fun τ : ℝ ↦ tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s)) * betaZero τ) :=
    fun l ↦ integrable_tKyFanNorm_tRpow_tAbs_walkExpProd g hg_sym hg_norm ht (by linarith) κ l ω
  have hint_rhs : Integrable (fun τ : ℝ ↦
      (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
        ∑ l ∈ Finset.Icc 1 n, a l ^ s * tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s))) *
          betaZero τ) := by
    have h1 : (fun τ : ℝ ↦
        (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
          ∑ l ∈ Finset.Icc 1 n, a l ^ s * tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s))) *
            betaZero τ) =
        fun τ ↦ ((n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ))) * betaZero τ +
          ∑ l ∈ Finset.Icc 1 n, ((n + 1 : ℝ) ^ (s - 1) * a l ^ s) *
            (tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s)) * betaZero τ) := funext fun τ ↦ by
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1]
    exact (integrable_betaZero.const_mul _).add
      (MeasureTheory.integrable_finsetSum _ fun l _ ↦ (h_rpow_int l).const_mul _)
  have hint_lhs : Integrable (fun τ : ℝ ↦ tKyFanNorm k (tCfc f (tAbs (P τ))) * betaZero τ) :=
    integrable_tKyFanNorm_polyPowFn_walkExpProd g hg_sym hg_norm ht a ha hs hk ω
  have hint_mono := integral_mono hint_lhs hint_rhs fun τ ↦
    mul_le_mul_of_nonneg_right (tKyFanNorm_polyPowFn_tAbs_le a ha hs hk (P τ))
      (betaZero_pos τ).le
  refine hpt_W.trans (hint_mono.trans_eq ?_)
  have hrhs_eq : (fun τ : ℝ ↦
      (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
        ∑ l ∈ Finset.Icc 1 n, a l ^ s * tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s))) *
          betaZero τ) =
      fun τ ↦ (n + 1 : ℝ) ^ (s - 1) * ((a 0 ^ s * (k : ℝ)) * betaZero τ +
        ∑ l ∈ Finset.Icc 1 n, a l ^ s *
          (tKyFanNorm k (tRpow (tAbs (P τ)) ((l : ℝ) * s)) * betaZero τ)) := by
    ext τ; rw [mul_assoc, add_mul, Finset.sum_mul]
    congr 2; refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrhs_eq, integral_const_mul, integral_add (integrable_betaZero.const_mul _)
      (MeasureTheory.integrable_finsetSum _ fun l _ ↦ (h_rpow_int l).const_mul _),
    integral_const_mul, integral_betaZero, mul_one,
    MeasureTheory.integral_finsetSum _ fun l _ ↦ (h_rpow_int l).const_mul _]
  congr 2
  exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _

private lemma chernoff_expect_W_le {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p k n κ : ℕ} [NeZero p] {lam r t s : ℝ} {a : ℕ → ℝ} {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (ha : ∀ l ≤ n, 0 ≤ a l) (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ m * p)
    (ht_pos : 0 < t)
    (ht_small : 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t < Real.pi) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    let WS : ℝ := (k : ℝ) * m * p + Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) * m * p)
    ∫ ω, tKyFanNorm k (tCfc (polyPowFn a n s) (tExp (t • ∑ j : Fin κ, g (ω j.1))))
        ∂(stationaryWalkLaw G hdeg) ≤
      (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
        WS * (2 * Real.pi / (Real.pi - 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t)) *
          ∑ l ∈ Finset.Icc 1 n, a l ^ s *
            Real.exp (4 * (κ : ℝ) / (1 - lam) +
              2 * (κ : ℝ) * (l : ℝ) * s * r * (1 + 8 / (1 - lam)) * t)) := by
  dsimp only
  let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
  let μ := stationaryWalkLaw G hdeg
  let f : ℝ → ℝ := polyPowFn a n s
  let W : (ℕ → V) → ℝ := fun ω ↦ tKyFanNorm k (tCfc f (tExp (t • ∑ j : Fin κ, g (ω j.1))))
  let P : (ℕ → V) → ℝ → Tensor3 m m p ℂ := fun ω τ ↦ walkExpProd g (2 * t) 1 τ κ ω
  let RHS_fn : (ℕ → V) → ℝ := fun ω ↦
    (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
      ∑ l ∈ Finset.Icc 1 n, a l ^ s *
        ∫ τ : ℝ, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) * betaZero τ)
  have hW_int : Integrable W μ :=
    integrable_stationaryWalkLaw_tensor_fn hdeg g κ fun X ↦ tKyFanNorm k (tCfc f (tExp (t • X)))
  have hint_l : ∀ l ∈ Finset.Icc 1 n, Integrable (fun ω : ℕ → V ↦
      a l ^ s * ∫ τ : ℝ, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) * betaZero τ) μ :=
    fun l _ ↦ (integrable_walkExpProd_rpow_integral hdeg g hg_sym t s κ l).const_mul _
  have hRHS_int : Integrable RHS_fn μ := by
    have h1 : RHS_fn = fun ω ↦ ((n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ))) +
        (n + 1 : ℝ) ^ (s - 1) * ∑ l ∈ Finset.Icc 1 n,
          a l ^ s * ∫ τ : ℝ, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) * betaZero τ :=
      funext fun ω ↦ mul_add _ _ _
    rw [h1]
    exact (integrable_const _).add ((MeasureTheory.integrable_finsetSum _ hint_l).const_mul _)
  have hmono := integral_mono hW_int hRHS_int
    (fun ω ↦ chernoff_W_le_RHS hg_sym hg_norm ha hs hk ht_pos.le ω)
  have hRHS_eq : ∫ ω, RHS_fn ω ∂μ =
      (n + 1 : ℝ) ^ (s - 1) * (a 0 ^ s * (k : ℝ) +
        ∑ l ∈ Finset.Icc 1 n, a l ^ s *
          ∫ ω, (∫ τ : ℝ, tKyFanNorm k (tRpow (tAbs (P ω τ)) ((l : ℝ) * s)) * betaZero τ) ∂μ) := by
    dsimp only [RHS_fn]
    rw [integral_const_mul, integral_add (integrable_const _)
        (MeasureTheory.integrable_finsetSum _ hint_l),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
      MeasureTheory.integral_finsetSum _ hint_l]
    simp_rw [integral_const_mul]
  refine hmono.trans (hRHS_eq.symm ▸
    mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.rpow_nonneg (by positivity) _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hal : 0 ≤ a l ^ s := Real.rpow_nonneg (ha l (Finset.mem_Icc.mp hl).2) _
  have hterm := walkExpProd_term_integral_le hG hd hlam_lt hg_sym hg_norm hs hk1 hk ht_pos
    ht_small (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
  exact (mul_le_mul_of_nonneg_left hterm hal).trans_eq (by ring)

/-- **Theorem 1** (`\label{thm:tensor expander}`, `TProd_Major_Expander_v2.tex:162–183`):
T-product tensor expander Chernoff bound in Ky Fan `k`-norm for a polynomial-power test function
`polyPowFn a n s` (`a l ≥ 0`, `1 ≤ s`, `1 ≤ k ≤ m * p`) and small `t > 0` satisfying
`2 * κ * n * s * r * (1 + 8 / (1 - lam)) * t < π`.

Note on source correspondence: fixes four discrepancies in the preprint statement/proof — drops the
impossible Gaussian bound on `β₀(τ)` (Condition 4) in favor of exact hyperbolic-tail integration,
includes the Jensen factor `1 / k` in the exponent `-(ϑ * t / k)` (Eq. 1799 for `k ≥ 2`), raises
coefficients to `a l ^ s` (Eq. 1817), and uses the corrected Wolkowicz–Styan and expander-walk
constants (`m * p + √((m * p - k) * m * p / k)` and `4 * κ / (1 - lam)`). -/
theorem tProduct_expander_chernoff_bound {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p k n κ : ℕ} [NeZero p] {lam r t ϑ s : ℝ} {a : ℕ → ℝ} {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (ha : ∀ l ≤ n, 0 ≤ a l) (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ m * p)
    (ht_pos : 0 < t)
    (ht_small : 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t < Real.pi)
    (hcond1 : let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
      ∀ᵐ ω ∂(stationaryWalkLaw G hdeg),
        tLe (tExp (t • tCfc (polyPowFn a n s) (∑ j : Fin κ, g (ω j.1))))
          (tCfc (polyPowFn a n s) (tExp (t • ∑ j : Fin κ, g (ω j.1)))))
    (hcond2 : let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
      ∀ᵐ ω ∂(stationaryWalkLaw G hdeg),
        IsTPD (tCfc (polyPowFn a n s) (∑ j : Fin κ, g (ω j.1)))) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    let α_n : ℝ := 2 * (κ : ℝ) * (n : ℝ) * s * r * (1 + 8 / (1 - lam)) * t
    (stationaryWalkLaw G hdeg).real
        {ω | ϑ ≤ tKyFanNorm k (tCfc (polyPowFn a n s) (∑ j : Fin κ, g (ω j.1)))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-(ϑ * t / k)) *
        (a 0 ^ s + ((m * p : ℝ) + Real.sqrt (((m * p - k : ℕ) : ℝ) * m * p / k)) *
          (2 * Real.pi / (Real.pi - α_n)) *
          ∑ l ∈ Finset.Icc 1 n, a l ^ s *
            Real.exp (4 * (κ : ℝ) / (1 - lam) +
              2 * (κ : ℝ) * (l : ℝ) * s * r * (1 + 8 / (1 - lam)) * t)) := by
  have : Nonempty V := hG.nonempty
  dsimp only
  let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have h1 := chernoff_markov_le_expect_W (ϑ := ϑ) hdeg hk1 hk ht_pos hcond1 hcond2
  have h2 := chernoff_expect_W_le hG hd hlam_lt hg_sym hg_norm ha hs hk1 hk ht_pos ht_small
  dsimp only at h2
  have hcomb := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hWS_inv : (k : ℝ)⁻¹ * ((k : ℝ) * m * p +
        Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) * m * p)) =
      (m * p : ℝ) + Real.sqrt (((m * p - k : ℕ) : ℝ) * m * p / k) := by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hsqrt_inv : (k : ℝ)⁻¹ * Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) * m * p) =
        Real.sqrt (((m * p - k : ℕ) : ℝ) * m * p / k) := by
      rw [show (k : ℝ)⁻¹ = Real.sqrt (((k : ℝ)⁻¹) ^ 2) from
        (Real.sqrt_sq (inv_nonneg.mpr hk_pos.le)).symm, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hk_ne]
    rw [mul_add, hsqrt_inv, show (k : ℝ)⁻¹ * ((k : ℝ) * m * p) = (m * p : ℝ) by field_simp [hk_ne]]
  have hzero_k : (k : ℝ)⁻¹ * (a 0 ^ s * (k : ℝ)) = a 0 ^ s := by field_simp [hk_pos.ne']
  exact hcomb.trans_eq (chernoff_rhs_alg hzero_k hWS_inv)

end MainChernoffBound

/-! ### 3. Corollary 1: Identity-Function Specialization (`cor:tensor expander one variable`) -/

section IdentityCorollary

/-- **Corollary 1** (`\label{cor:tensor expander one variable}`, fixed small-`t` parameter form):
specialization of `tProduct_expander_chernoff_bound` to `f = id` (`n = 1`, `s = 1`, `a₀ = 0`,
`a₁ = 1`). Condition 1 holds automatically for `f = id`. -/
theorem tProduct_expander_chernoff_bound_id {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p k κ : ℕ} [NeZero p] {lam r t ϑ : ℝ} {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (hk1 : 1 ≤ k) (hk : k ≤ m * p) (ht_pos : 0 < t)
    (ht_small : 2 * (κ : ℝ) * r * (1 + 8 / (1 - lam)) * t < Real.pi)
    (hpd : let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
      ∀ᵐ ω ∂(stationaryWalkLaw G hdeg), IsTPD (∑ j : Fin κ, g (ω j.1))) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    let A : ℝ := 2 * (κ : ℝ) * r * (1 + 8 / (1 - lam))
    (stationaryWalkLaw G hdeg).real {ω | ϑ ≤ tKyFanNorm k (∑ j : Fin κ, g (ω j.1))} ≤
      ((m * p : ℝ) + Real.sqrt (((m * p - k : ℕ) : ℝ) * m * p / k)) *
        (2 * Real.pi / (Real.pi - A * t)) *
        Real.exp (4 * (κ : ℝ) / (1 - lam) + A * t - ϑ * t / k) := by
  have : Nonempty V := hG.nonempty
  dsimp only
  let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
  let a : ℕ → ℝ := fun l ↦ if l = 1 then 1 else 0
  have ha : ∀ l ≤ 1, 0 ≤ a l := fun l _ ↦ by dsimp only [a]; split_ifs <;> norm_num
  have hpoly : polyPowFn a 1 1 = id := polyPowFn_id_coeff
  have hcond1 : ∀ᵐ ω ∂(stationaryWalkLaw G hdeg),
      tLe (tExp (t • tCfc (polyPowFn a 1 1) (∑ j : Fin κ, g (ω j.1))))
        (tCfc (polyPowFn a 1 1) (tExp (t • ∑ j : Fin κ, g (ω j.1)))) := ae_of_all _ fun ω ↦ by
    rw [hpoly, tCfc_id_of_isTSymm (isTSymm_sum_fin g hg_sym κ ω),
      tCfc_id_of_isTSymm (isTPD_tExp_of_isTSymm (by
        rw [isTSymm_iff_bcirc_isSymm, bcirc_smul]
        exact ((isTSymm_iff_bcirc_isSymm _).mp (isTSymm_sum_fin g hg_sym κ ω)).smul t)).1]
    exact (show IsTPSD (_ - _) from by
      rw [sub_self, isTPSD_iff_bcirc_posSemidef, bcirc_zero]
      exact Matrix.PosSemidef.zero)
  have hcond2 : ∀ᵐ ω ∂(stationaryWalkLaw G hdeg),
      IsTPD (tCfc (polyPowFn a 1 1) (∑ j : Fin κ, g (ω j.1))) := by
    filter_upwards [hpd] with ω hω
    rwa [hpoly, tCfc_id_of_isTSymm (isTSymm_sum_fin g hg_sym κ ω)]
  have hthm := tProduct_expander_chernoff_bound (ϑ := ϑ) hG hd hlam_lt hg_sym hg_norm ha le_rfl
    hk1 hk ht_pos (by simpa only [Nat.cast_one, mul_one] using ht_small) hcond1 hcond2
  have hev : {ω : ℕ → V | ϑ ≤ tKyFanNorm k (∑ j : Fin κ, g (ω j.1))} =
      {ω : ℕ → V | ϑ ≤ tKyFanNorm k (tCfc (polyPowFn a 1 1) (∑ j : Fin κ, g (ω j.1)))} :=
    Set.ext fun ω ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [hpoly, tCfc_id_of_isTSymm (isTSymm_sum_fin g hg_sym κ ω)]
  rw [hev]
  refine hthm.trans_eq ?_
  have hzero : a 0 ^ (1 : ℝ) = 0 := by simp [a]
  have hIcc : (∑ l ∈ Finset.Icc 1 1, a l ^ (1 : ℝ) *
      Real.exp (4 * (κ : ℝ) / (1 - lam) +
        2 * (κ : ℝ) * (l : ℝ) * r * (1 + 8 / (1 - lam)) * t)) =
      Real.exp (4 * (κ : ℝ) / (1 - lam) +
        2 * (κ : ℝ) * r * (1 + 8 / (1 - lam)) * t) := by
    simp [a]
  simp only [Nat.cast_one, sub_self, Real.rpow_zero, one_mul, hzero, zero_add, mul_one]
  rw [hIcc, ← mul_assoc, mul_comm (Real.exp (-(ϑ * t / k))), mul_assoc _ (Real.exp _),
    ← Real.exp_add]
  exact congrArg₂ (· * ·) rfl (congrArg Real.exp (by ring))

/-- **Corollary 1** (`\label{cor:tensor expander one variable}`, closed-form exponential tail):
chooses `t = π / (2 * A)` (where `A = 2 * κ * r * (1 + 8 / (1 - lam)) > 0`, automatically derived
from `hpd` and `1 ≤ k ≤ m * p`) to obtain a parameter-free exponential tail bound in `ϑ`. -/
theorem tProduct_expander_chernoff_bound_id_exp {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p k κ : ℕ} [NeZero p] {lam r ϑ : ℝ} {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (hk1 : 1 ≤ k) (hk : k ≤ m * p)
    (hpd : let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
      ∀ᵐ ω ∂(stationaryWalkLaw G hdeg), IsTPD (∑ j : Fin κ, g (ω j.1))) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    let A : ℝ := 2 * (κ : ℝ) * r * (1 + 8 / (1 - lam))
    (stationaryWalkLaw G hdeg).real {ω | ϑ ≤ tKyFanNorm k (∑ j : Fin κ, g (ω j.1))} ≤
      4 * ((m * p : ℝ) + Real.sqrt (((m * p - k : ℕ) : ℝ) * m * p / k)) *
        Real.exp (4 * (κ : ℝ) / (1 - lam) + Real.pi / 2 - Real.pi * ϑ / (2 * k * A)) := by
  have : Nonempty V := hG.nonempty
  dsimp only
  let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
  have hmp_pos : 0 < m * p := lt_of_lt_of_le hk1 hk
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_right hmp_pos
  have hω_ex : ∃ ω : ℕ → V, IsTPD (∑ j : Fin κ, g (ω j.1)) := hpd.exists
  obtain ⟨ω₀, hω₀⟩ := hω_ex
  have hsum_ne : ∑ j : Fin κ, g (ω₀ j.1) ≠ 0 := by
    intro h0
    let X : Tensor3 m 1 p ℝ := fun q i _ ↦ if q = 0 ∧ i = ⟨0, hm_pos⟩ then 1 else 0
    have hX_ne : X ≠ 0 := fun hx ↦ by
      have := congrFun (congrFun (congrFun hx 0) ⟨0, hm_pos⟩) 0
      simp [X] at this
    have hpos := hω₀.2 X hX_ne
    rw [h0, zero_tMul] at hpos
    simp [tInner_def] at hpos
  have hκ_pos : 0 < κ := by
    by_contra h0
    have hκ0 : κ = 0 := Nat.eq_zero_of_not_pos h0
    subst hκ0; simp at hsum_ne
  have hr_pos : 0 < r := by
    have hj : ∃ j : Fin κ, g (ω₀ j.1) ≠ 0 := by
      by_contra hall; push Not at hall; exact hsum_ne (Finset.sum_eq_zero fun j _ ↦ hall j)
    obtain ⟨j, hj⟩ := hj
    have hbj : bcirc (g (ω₀ j.1)) ≠ 0 := fun h ↦ hj (bcirc_injective (by simpa using h))
    exact lt_of_lt_of_le (norm_pos_iff.mpr hbj) (hg_norm (ω₀ j.1))
  have hlam0 : 0 ≤ lam := nonneg_of_mul_nonneg_right hG.nonneg (Nat.cast_pos.mpr hd)
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_lt
  let A : ℝ := 2 * (κ : ℝ) * r * (1 + 8 / (1 - lam))
  have hA_pos : 0 < A := by positivity
  let t : ℝ := Real.pi / (2 * A)
  have ht_pos : 0 < t := by positivity
  have hAt : A * t = Real.pi / 2 := by dsimp only [t]; field_simp [hA_pos.ne']
  have ht_small : 2 * (κ : ℝ) * r * (1 + 8 / (1 - lam)) * t < Real.pi := by
    change A * t < Real.pi; rw [hAt]; linarith [Real.pi_pos]
  have hbound := tProduct_expander_chernoff_bound_id (ϑ := ϑ) hG hd hlam_lt hg_sym hg_norm hk1 hk
    ht_pos ht_small hpd
  dsimp only at hbound
  refine hbound.trans_eq ?_
  have hcoef : 2 * Real.pi / (Real.pi - A * t) = 4 := by
    rw [hAt]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; norm_num
  have harg : ϑ * t / k = Real.pi * ϑ / (2 * k * A) := by
    dsimp only [t]; field_simp [hA_pos.ne']
  rw [hcoef, hAt, harg]
  ring

end IdentityCorollary

end Papers.arxiv_2109_13831

