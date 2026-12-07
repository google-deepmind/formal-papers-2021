module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.GueMoments

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Papers.arxiv_2109_10880.KyFanInequalities
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Subexponential Tensor Bernstein MGF and Ky Fan `k`-Norm Expectation Bounds

Deterministic Loewner-order moment generating bound for subexponential T-product tensors, a formal
disproof showing that `IsGUETensorEnsemble` (unbounded GUE entries) is incompatible with almost-sure
subexponential operator bounds `X^q ⪯ (q! / 2) A^2`, and non-vacuous expectation bounds for the Ky
Fan `k`-norm of `tExp (θ • X)` for general measurable Hermitian subexponential random tensors.

## Main declarations

* `tExp_smul_tLe_subexp`, `tExp_smul_tLe_subexp_of_isTPD`: deterministic subexponential
  Loewner bound `tExp (t • X) ≤ tIdentity + t • X + (t ^ 2 / (2 * (1 - t))) • tPow A 2`
  for `0 ≤ t < 1`.
* `tKyFanNorm_le_min_mul_tSingMax`: sharp Ky Fan `k`-norm operator bound
  `tKyFanNorm k C ≤ (min k (p * m) : ℝ) * tSingMax C`.
* `continuous_tExp`: continuity of the tensor exponential `tExp`.
* `not_isGUETensorEnsemble_and_ae_tPow_tLe`: proves that `IsGUETensorEnsemble P X` and
  `∀ᵐ ω ∂P, ∀ q ≥ 2, tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2)` are mutually
  contradictory (`False`).
* `tSingMax_le_of_tPow_two_tLe`, `integrable_tSingMax_of_ae_tPow_two_tLe`: operator-norm bound and
  integrability of `tSingMax (X ω)` from the `q = 2` Loewner bound alone.
* `integrable_tKyFanNorm_tExp_smul_of_subexp`,
  `integrable_tKyFanNorm_tExp_smul_of_subexp_of_isTPD`: integrability of
  `ω ↦ tKyFanNorm k (tExp (θ • X ω))` for `0 ≤ θ < 1`.
* `integral_tKyFanNorm_tExp_smul_le_subexp_integral_min`,
  `integral_tKyFanNorm_tExp_smul_le_subexp_integral`: non-vacuous expectation bounds for
  `tKyFanNorm k (tExp (θ • X))` in terms of `∫ ω, tSingMax (X ω) ∂P`.
* `integral_tSingMax_le_phiTail_of_tail`, `integral_tKyFanNorm_tExp_smul_le_subexp_min`,
  `integral_tKyFanNorm_tExp_smul_le_subexp_min_of_isTPD`,
  `integral_tKyFanNorm_tExp_smul_le_subexp`,
  `integral_tKyFanNorm_tExp_smul_le_subexp_of_isTPD`: tail-bound versions with `phiTail p m d₁ d₂`.

## Source correspondence (`arXiv:2109.10880v2`, §4.3)

* `\label{lem:Subexponential Bernstein mgf}` (lines 1914–1944): `tExp_smul_tLe_subexp`,
  `tExp_smul_tLe_subexp_of_isTPD`.
* `\label{lma:Ky Fan k norm bound for random tensors subexp}` (lines 1983–2025):
  `not_isGUETensorEnsemble_and_ae_tPow_tLe` (refuting the simultaneous GUE + subexponential
  assumption), plus non-vacuous `tKyFanNorm_le_min_mul_tSingMax`,
  `integrable_tKyFanNorm_tExp_smul_of_subexp`,
  `integral_tKyFanNorm_tExp_smul_le_subexp_integral_min`,
  `integral_tKyFanNorm_tExp_smul_le_subexp_min`, `integral_tKyFanNorm_tExp_smul_le_subexp`, and
  `_of_isTPD` variants.

## Formalization Notes

* `\label{lem:Subexponential Bernstein mgf}` (lines 1916–1931) reuses `p` for both the tensor
  slice dimension and the moment exponent `q ≥ 2`, states `0 < t < 1` (the bound also holds at
  `t = 0`), and works over real symmetric tensors (here formalized over general `[RCLike 𝕜]`).
* `\label{lma:Ky Fan k norm bound for random tensors subexp}` (lines 1983–2025) combines
  `IsGUETensorEnsemble` (unbounded Gaussian entries, refuted by
  `not_isGUETensorEnsemble_and_ae_tPow_tLe`) with `X^q ⪯ (q! / 2) A^2` a.s., omits `0 ≤ θ < 1`,
  writes `k` without clamping to `min k (p * m)`, writes the divergent integral `Φ(m, d₁, d₂)`
  instead of `phiTail p m d₁ d₂`, and prints an extra `𝔼` in `θ 𝔼 Φ(m, d₁, d₂)` (line 2020).
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexOrder ENNReal MatrixOrder NNReal

/-! ### 1. Subexponential Bernstein MGF Loewner Bound -/

section SubexponentialMGF

private lemma matrix_isHermitian_smul_real {ι : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (r : ℝ) : (r • M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_smul, star_trivial]
  exact congrArg (r • ·) (congr_fun (congr_fun hM.eq i) j)

private lemma matrix_isHermitian_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*}
    [RCLike 𝕜] {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (q : ℕ) : (M ^ q).IsHermitian := by
  induction q with
  | zero => simp
  | succ q ih =>
    change (M ^ (q + 1))ᴴ = M ^ (q + 1)
    conv_lhs => rw [pow_succ', Matrix.conjTranspose_mul, hM.eq, ih, ← pow_succ]

private lemma matrix_real_smul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*}
    [RCLike 𝕜] (r : ℝ) (M : Matrix ι ι 𝕜) (q : ℕ) : (r • M) ^ q = (r ^ q) • M ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, pow_succ, ih, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ, ← pow_succ]

private lemma isHermitian_im_quadForm_eq_zero {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (x : ι → 𝕜) :
    RCLike.im (star x ⬝ᵥ (M *ᵥ x)) = 0 := by
  apply RCLike.conj_eq_iff_im.mp
  calc starRingEnd 𝕜 (star x ⬝ᵥ (M *ᵥ x))
      = ∑ i, ∑ j, x i * star (M i j) * star (x j) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ i, star (x j) * (M j i * x i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show star (M i j) = M j i from congr_fun (congr_fun hM.eq j) i]; ring
    _ = star x ⬝ᵥ (M *ᵥ x) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

private lemma re_quadForm_matrix_add {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (M N : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    RCLike.re (star v ⬝ᵥ ((M + N) *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (M *ᵥ v)) + RCLike.re (star v ⬝ᵥ (N *ᵥ v)) := by
  rw [Matrix.add_mulVec, dotProduct_add, map_add]

private lemma re_quadForm_matrix_smul_real {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (r : ℝ) (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    RCLike.re (star v ⬝ᵥ ((r • M) *ᵥ v)) = r * RCLike.re (star v ⬝ᵥ (M *ᵥ v)) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re]

private lemma re_quadForm_matrix_sum {ι κ : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (s : Finset κ) (F : κ → Matrix ι ι 𝕜) (v : ι → 𝕜) :
    RCLike.re (star v ⬝ᵥ ((∑ k ∈ s, F k) *ᵥ v)) =
      ∑ k ∈ s, RCLike.re (star v ⬝ᵥ (F k *ᵥ v)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, re_quadForm_matrix_add, ih]

private lemma tendsto_sum_aux {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset α) (f : α → ℕ → β) (l : α → β)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun N ↦ ∑ a ∈ s, f a N) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma matrix_exp_smul_le_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] (BX BA : Matrix ι ι 𝕜) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsub : ∀ q : ℕ, 2 ≤ q → ((((q.factorial : ℝ) / 2) • BA ^ 2) - BX ^ q).PosSemidef)
    (v : ι → 𝕜) :
    0 ≤ RCLike.re (star v ⬝ᵥ
      ((1 + t • BX + (t ^ 2 / (2 * (1 - t))) • BA ^ 2 -
        NormedSpace.exp (t • BX)) *ᵥ v)) := by
  let a : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, t ^ (k + 2) / 2
  let P : ℕ → Matrix ι ι 𝕜 := fun N ↦
    ∑ q ∈ Finset.range (N + 2), ((q.factorial : ℝ)⁻¹) • (t • BX) ^ q
  let S : ℕ → Matrix ι ι 𝕜 := fun N ↦ 1 + t • BX + a N • BA ^ 2 - P N
  have hS_eq : ∀ N : ℕ, S N = ∑ k ∈ Finset.range N,
      (t ^ (k + 2) / ((k + 2).factorial : ℝ)) •
        ((((k + 2).factorial : ℝ) / 2) • BA ^ 2 - BX ^ (k + 2)) := fun N ↦ by
    have hP_split : P N = 1 + t • BX +
        ∑ k ∈ Finset.range N, (((k + 2).factorial : ℝ)⁻¹) • (t • BX) ^ (k + 2) := by
      dsimp only [P]
      rw [show N + 2 = 2 + N by ring, Finset.sum_range_add, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
        Nat.factorial_one, pow_one]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 2 k]
    have hterm : ∀ k : ℕ, (t ^ (k + 2) / ((k + 2).factorial : ℝ)) •
          ((((k + 2).factorial : ℝ) / 2) • BA ^ 2 - BX ^ (k + 2)) =
        (t ^ (k + 2) / 2) • BA ^ 2 - (((k + 2).factorial : ℝ)⁻¹) • (t • BX) ^ (k + 2) := fun k ↦ by
      have hfac : ((k + 2).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [smul_sub, smul_smul, matrix_real_smul_pow, smul_smul]
      congr 2
      · field_simp [hfac]
      · ring
    dsimp only [S, a]
    rw [hP_split, add_sub_add_left_eq_sub, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
  have hS_nonneg : ∀ N : ℕ, 0 ≤ RCLike.re (star v ⬝ᵥ (S N *ᵥ v)) := fun N ↦ by
    rw [hS_eq N, re_quadForm_matrix_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [re_quadForm_matrix_smul_real]
    exact mul_nonneg (div_nonneg (pow_nonneg ht0 _) (Nat.cast_nonneg _))
      ((hsub (k + 2) (by omega)).re_dotProduct_nonneg v)
  have ha_tend : Tendsto a atTop (𝓝 (t ^ 2 / (2 * (1 - t)))) := by
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
    have hgeom : HasSum (fun k : ℕ ↦ t ^ (k + 2) / 2) (t ^ 2 / (2 * (1 - t))) := by
      have h0 := (hasSum_geometric_of_lt_one ht0 ht1).mul_left (t ^ 2 / 2)
      convert h0 using 1
      · ext k; rw [pow_add]; ring
      · field_simp [h1t]
    exact hgeom.tendsto_sum_nat
  have hP_entry : ∀ i j : ι,
      Tendsto (fun N ↦ P N i j) atTop (𝓝 (NormedSpace.exp (t • BX) i j)) := fun i j ↦ by
    have instQ : NormedAlgebra ℚ 𝕜 := .restrictScalars ℚ ℝ 𝕜
    have hhas : HasSum (fun q : ℕ ↦ ((q.factorial : ℝ)⁻¹) • ((t • BX) ^ q) i j)
        (NormedSpace.exp (t • BX) i j) := by
      refine (@Matrix.exp_series_hasSum_exp_apply
        𝕜 _ instQ _ ι _ _ (t • BX) i j).congr fun s ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only
      rw [@Algebra.smul_def ℚ 𝕜 _ _ instQ.toAlgebra, map_inv₀, map_natCast,
        RCLike.real_smul_eq_coe_mul]
      push_cast; rfl
    have heq : (fun N ↦ P N i j) =
        fun N ↦ ∑ q ∈ Finset.range (N + 2), ((q.factorial : ℝ)⁻¹) • ((t • BX) ^ q) i j := by
      ext N; simp only [P, Matrix.sum_apply, Matrix.smul_apply]
    rw [heq]
    simpa only [Function.comp_def] using hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  have hS_entry : ∀ i j : ι, Tendsto (fun N ↦ S N i j) atTop
      (𝓝 ((1 : Matrix ι ι 𝕜) i j + t • BX i j +
        (t ^ 2 / (2 * (1 - t))) • (BA ^ 2) i j - NormedSpace.exp (t • BX) i j)) := fun i j ↦ by
    simp only [S, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    exact (tendsto_const_nhds.add (ha_tend.smul_const _)).sub (hP_entry i j)
  have hS_tend : Tendsto (fun N ↦ RCLike.re (star v ⬝ᵥ (S N *ᵥ v))) atTop
      (𝓝 (RCLike.re (star v ⬝ᵥ
        ((1 + t • BX + (t ^ 2 / (2 * (1 - t))) • BA ^ 2 -
          NormedSpace.exp (t • BX)) *ᵥ v)))) := by
    have hlim : RCLike.re (star v ⬝ᵥ
        ((1 + t • BX + (t ^ 2 / (2 * (1 - t))) • BA ^ 2 -
          NormedSpace.exp (t • BX)) *ᵥ v)) =
        RCLike.re (∑ i : ι, ∑ j : ι, star (v i) *
          (((1 : Matrix ι ι 𝕜) i j + t • BX i j +
            (t ^ 2 / (2 * (1 - t))) • (BA ^ 2) i j -
              NormedSpace.exp (t • BX) i j) * v j)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply]
    rw [hlim]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine (RCLike.continuous_re.tendsto _).comp ?_
    refine tendsto_sum_aux Finset.univ _ _ fun i _ ↦ tendsto_sum_aux Finset.univ _ _ fun j _ ↦ ?_
    exact tendsto_const_nhds.mul ((hS_entry i j).mul tendsto_const_nhds)
  exact ge_of_tendsto hS_tend (Eventually.of_forall hS_nonneg)

private lemma bcirc_exp_smul_le_quadForm {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {X A : Tensor3D (Fin m) (Fin m) p 𝕜} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsub : ∀ q : ℕ, 2 ≤ q → tLe (tPow X q) (((q.factorial : ℝ) / 2) • tPow A 2))
    (v : Fin p × Fin m → 𝕜) :
    0 ≤ RCLike.re (star v ⬝ᵥ
      ((1 + t • bcirc X + (t ^ 2 / (2 * (1 - t))) • bcirc A ^ 2 -
        NormedSpace.exp (t • bcirc X)) *ᵥ v)) := by
  refine matrix_exp_smul_le_quadForm (bcirc X) (bcirc A) ht0 ht1 (fun q hq ↦ ?_) v
  have h := hsub q hq
  rwa [tLe_iff_bcirc_le, bcirc_smul, bcirc_tPow, bcirc_tPow, Matrix.le_iff] at h

/-- **Subexponential Bernstein MGF Loewner bound**:
if `X` and `A` are Hermitian T-product tensors satisfying
`tLe (tPow X q) (((q.factorial : ℝ) / 2) • tPow A 2)` for every `q ≥ 2`, then for `0 ≤ t < 1`,
`tLe (tExp (t • X)) (tIdentity + t • X + (t ^ 2 / (2 * (1 - t))) • tPow A 2)`. -/
theorem tExp_smul_tLe_subexp {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {X A : Tensor3D (Fin m) (Fin m) p 𝕜} (hX : IsHermitian X) (hA : IsHermitian A)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsub : ∀ q : ℕ, 2 ≤ q → tLe (tPow X q) (((q.factorial : ℝ) / 2) • tPow A 2)) :
    tLe (tExp (t • X)) (tIdentity + t • X + (t ^ 2 / (2 * (1 - t))) • tPow A 2) := by
  rw [tLe_iff_bcirc_le, bcirc_tExp, bcirc_add, bcirc_add, bcirc_tIdentity, bcirc_smul, bcirc_smul,
    bcirc_tPow, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hM : (1 + t • bcirc X + (t ^ 2 / (2 * (1 - t))) • bcirc A ^ 2 -
      NormedSpace.exp (t • bcirc X)).IsHermitian := by
    have h1 : (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜).IsHermitian :=
      Matrix.isHermitian_one
    have h2 : (t • bcirc X).IsHermitian := matrix_isHermitian_smul_real hX.bcirc_isHermitian t
    have h3 : ((t ^ 2 / (2 * (1 - t))) • bcirc A ^ 2).IsHermitian :=
      matrix_isHermitian_smul_real (matrix_isHermitian_pow hA.bcirc_isHermitian 2) _
    have h4 : (NormedSpace.exp (t • bcirc X)).IsHermitian := by
      simpa only [bcirc_tExp, bcirc_smul] using
        (isHermitian_tExp (hX.smul_real t)).bcirc_isHermitian
    exact ((h1.add h2).add h3).sub h4
  refine ⟨hM, fun v ↦ RCLike.nonneg_iff.mpr
    ⟨bcirc_exp_smul_le_quadForm ht0 ht1 hsub v, isHermitian_im_quadForm_eq_zero hM v⟩⟩

/-- Convenience specialization of `tExp_smul_tLe_subexp` when `A` is T-positive definite (`IsTPD`).
-/
theorem tExp_smul_tLe_subexp_of_isTPD {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {X A : Tensor3D (Fin m) (Fin m) p 𝕜} (hX : IsHermitian X) (hA : IsTPD A)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsub : ∀ q : ℕ, 2 ≤ q → tLe (tPow X q) (((q.factorial : ℝ) / 2) • tPow A 2)) :
    tLe (tExp (t • X)) (tIdentity + t • X + (t ^ 2 / (2 * (1 - t))) • tPow A 2) :=
  tExp_smul_tLe_subexp hX ((isTPD_def A).mp hA).1 ht0 ht1 hsub

end SubexponentialMGF

/-! ### 2. Sharp Ky Fan `k`-Norm Operator Bound and Continuity of `tExp` -/

section KyFanAndContinuity

/-- Sharp Ky Fan `k`-norm bound in terms of `tSingMax`:
`tKyFanNorm k C ≤ (min k (p * m) : ℝ) * tSingMax C`. -/
theorem tKyFanNorm_le_min_mul_tSingMax {p m : ℕ} [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k C ≤ (min k (p * m) : ℝ) * tSingMax C := by
  rw [tKyFanNorm_eq_sum_tSingVec]
  have hle : ∑ i : Fin (p * m) with i.val < k, tSingVec C i ≤
      ((Finset.univ.filter fun i : Fin (p * m) ↦ i.val < k).card : ℝ) * tSingMax C := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ _) ↦ tSingVec_le_tSingMax C i
  have hcard : (Finset.univ.filter fun i : Fin (p * m) ↦ i.val < k).card = min k (p * m) := by
    have hmap : (Finset.univ.filter fun j : Fin (p * m) ↦ j.val < k) =
        Finset.univ.map (Fin.castLEEmb (min_le_right k (p * m))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.val, lt_min hj j.isLt⟩, Fin.ext rfl⟩,
        fun ⟨i, hi⟩ ↦ hi ▸ (lt_min_iff.mp i.isLt).1⟩
    rw [hmap, Finset.card_map, Finset.card_fin]
  rw [hcard] at hle
  push_cast at hle
  exact hle

private lemma continuous_bcirc {p m : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    Continuous (bcirc (α := Fin m) (β := Fin m) (p := p) (R := 𝕜)) :=
  continuous_pi fun ⟨i, a⟩ ↦ continuous_pi fun ⟨j, b⟩ ↦ by
    simp only [bcirc_apply]
    exact (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply (i - j)))

private lemma continuous_bcircInv {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] :
    Continuous (bcircInv (α := Fin m) (β := Fin m) (p := p) (R := 𝕜)) :=
  continuous_pi fun k ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ by
    simp only [bcircInv_apply]
    exact (continuous_apply (0, b)).comp (continuous_apply (k, a))

/-- Continuity of the tensor exponential `tExp : Tensor3D (Fin m) (Fin m) p 𝕜 → ...`. -/
theorem continuous_tExp {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] :
    Continuous (tExp (p := p) (m := m) (𝕜 := 𝕜)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) :=
    .restrictScalars ℚ ℝ _
  rw [show (tExp (p := p) (m := m) (𝕜 := 𝕜)) =
      fun C ↦ bcircInv (NormedSpace.exp (bcirc C)) from funext tExp_def]
  exact continuous_bcircInv.comp (NormedSpace.exp_continuous.comp continuous_bcirc)

end KyFanAndContinuity

/-! ### 3. Expectation Bounds for Ky Fan `k`-Norm of Subexponential `tExp (θ • X)` -/

section SubexpKyFanExpectation

private lemma tSingMax_tIdentity {m p : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] :
    tSingMax (tIdentity (α := Fin m) (p := p) (R := 𝕜)) = 1 := by
  rw [tSingMax_def, tSingVec_tIdentity]

private lemma tSingMax_smul_real {m p : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {r : ℝ} (hr : 0 ≤ r) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSingMax (r • C) = r * tSingMax C := by
  have hsmul : r • C = (r : 𝕜) • C := by
    ext d a b; simp [RCLike.real_smul_eq_coe_mul]
  rw [hsmul, tSingMax_def, tSingVec_smul, Pi.smul_apply, smul_eq_mul, RCLike.norm_ofReal,
    abs_of_nonneg hr, ← tSingMax_def]

private lemma isTPSD_tPow_two {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsHermitian H) : IsTPSD (tPow H 2) := by
  rw [isTPSD_iff_bcirc_posSemidef, bcirc_tPow]
  have heq : (bcirc H) ^ 2 = (bcirc H)ᴴ * bcirc H := by rw [hH.bcirc_isHermitian.eq, sq]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (bcirc H)

/-- If `H` is Hermitian and `H ^ 2 ⪯ A ^ 2` in the tensor Loewner order, then
`tSingMax H ≤ tSingMax A`. -/
theorem tSingMax_le_of_tPow_two_tLe {m p : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {H A : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsHermitian H)
    (hle : tLe (tPow H 2) (tPow A 2)) : tSingMax H ≤ tSingMax A := by
  open scoped Matrix.Norms.L2Operator in
  have hkf : tKyFanNorm 1 (tPow H 2) ≤ tKyFanNorm 1 (tPow A 2) :=
    tKyFanNorm_of_tLe 1 (isTPSD_tPow_two hH) hle
  rw [← tOpNorm_eq_tKyFanNorm_one, ← tOpNorm_eq_tKyFanNorm_one, tOpNorm_def, tOpNorm_def,
    bcirc_tPow, bcirc_tPow] at hkf
  have hsqH : ‖(bcirc H) ^ 2‖ = ‖bcirc H‖ ^ 2 := by
    have heq : (bcirc H) ^ 2 = (bcirc H)ᴴ * bcirc H := by rw [hH.bcirc_isHermitian.eq, sq]
    rw [heq, ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self, sq]
  have hsqA : ‖(bcirc A) ^ 2‖ ≤ ‖bcirc A‖ ^ 2 := by
    rw [sq]; exact (Matrix.l2_opNorm_mul (bcirc A) (bcirc A)).trans_eq (sq _).symm
  have hle_sq : ‖bcirc H‖ ^ 2 ≤ ‖bcirc A‖ ^ 2 := hsqH ▸ hkf.trans hsqA
  rw [← tOpNorm_def, ← tOpNorm_def, tOpNorm_eq_tSingMax, tOpNorm_eq_tSingMax] at hle_sq
  exact (abs_le_of_sq_le_sq' hle_sq (tSingMax_nonneg A)).2

/-- **Inconsistency of GUE Ensemble and Almost-Sure Subexponential Operator Bounds**: no GUE
T-product tensor ensemble `IsGUETensorEnsemble P X` (whose diagonal entries are unbounded Gaussians)
can satisfy `X ^ q ⪯ (q! / 2) • A ^ 2` almost surely for all `q ≥ 2` against a fixed tensor `A`.
Refutes the joint hypothesis in `\label{lma:Ky Fan k norm bound for random tensors subexp}` and
`\label{thm:Generalized Tensor Bernstein Bound}` (`arXiv:2109.10880v2`, lines 148–172,
1983–2050). -/
theorem not_isGUETensorEnsemble_and_ae_tPow_tLe {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Tensor3D (Fin m) (Fin m) p ℂ} (hX : IsGUETensorEnsemble P X)
    {A : Tensor3D (Fin m) (Fin m) p ℂ}
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2)) :
    False := by
  open scoped Matrix.Norms.L2Operator in
  let j₀ : Fin m := ⟨0, NeZero.pos m⟩
  let k₀ : Fin p := 0
  let f : Ω → ℝ := fun ω ↦ (Matrix.blockCirculantFreq (X ω) k₀ j₀ j₀).re
  have hbdd : ∀ᵐ ω ∂P, f ω ≤ tSingMax A := hsub.mono fun ω hω ↦ by
    have h2 : tLe (tPow (X ω) 2) (tPow A 2) := by
      simpa using hω 2 le_rfl
    have hsing : tSingMax (X ω) ≤ tSingMax A :=
      tSingMax_le_of_tPow_two_tLe (hX.isHermitian ω) h2
    have hf_le : f ω ≤ ‖Matrix.blockCirculantFreq (X ω) k₀‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (Matrix.norm_apply_le_l2_opNorm _ j₀ j₀))
    have hsup : ‖Matrix.blockCirculantFreq (X ω) k₀‖ ≤ tSingMax (X ω) := by
      rw [tSingMax_complex_eq_sup'_block]
      exact Finset.le_sup' (fun k : Fin p ↦ ‖Matrix.blockCirculantFreq (X ω) k‖)
        (Finset.mem_univ k₀)
    exact hf_le.trans (hsup.trans hsing)
  let R : ℝ := tSingMax A + 1
  have hnull : P {ω | R < f ω} = 0 :=
    measure_mono_null (fun ω (hω : R < f ω) ↦ not_le.mpr (by linarith : tSingMax A < f ω))
      (ae_iff.mp hbdd)
  have hf_meas : Measurable f :=
    Complex.measurable_re.comp
      (Matrix.measurable_iff.mp (hX.measurable_blockCirculantFreq k₀) j₀ j₀)
  let v : ℝ≥0 := ⟨1 / (m : ℝ), by have := NeZero.pos m; positivity⟩
  have hv : v ≠ 0 := by
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    exact NNReal.coe_ne_zero.mp (one_div_pos.mpr hm).ne'
  have hgauss_zero : gaussianReal 0 v (Set.Ioi R) = 0 := by
    rw [← hX.hasLaw_diag k₀ j₀, Measure.map_apply hf_meas measurableSet_Ioi]
    exact hnull
  rw [gaussianReal_apply 0 hv (Set.Ioi R)] at hgauss_zero
  let s : Set ℝ := Set.Icc (R + 1) (R + 2)
  have hs_sub : s ⊆ Set.Ioi R := fun x hx ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hx).1])
  have hs_zero : ∫⁻ x in s, gaussianPDF 0 v x = 0 :=
    le_antisymm ((lintegral_mono_set hs_sub).trans hgauss_zero.le) bot_le
  let c : ℝ := gaussianPDFReal 0 v (R + 2)
  have hc_pos : 0 < c := gaussianPDFReal_pos 0 v (R + 2) hv
  have hlow : ∀ x ∈ s, ENNReal.ofReal c ≤ gaussianPDF 0 v x := fun x hx ↦ by
    apply ENNReal.ofReal_le_ofReal
    have hx1 : 0 ≤ x := by linarith [(Set.mem_Icc.mp hx).1, tSingMax_nonneg A]
    have hx2 : x ≤ R + 2 := (Set.mem_Icc.mp hx).2
    have hsq : x ^ 2 ≤ (R + 2) ^ 2 := by nlinarith
    have hvpos : 0 < (2 * (v : ℝ)) :=
      mul_pos two_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    dsimp only [c, gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [sub_zero, sub_zero]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) hvpos.le
  have hvol : ENNReal.ofReal c * volume s ≤ 0 := by
    calc ENNReal.ofReal c * volume s = ∫⁻ _ in s, ENNReal.ofReal c := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in s, gaussianPDF 0 v x := setLIntegral_mono_ae' measurableSet_Icc
          (Eventually.of_forall hlow)
      _ = 0 := hs_zero
  rw [Real.volume_Icc, show (R + 2) - (R + 1) = (1 : ℝ) by ring,
    ENNReal.ofReal_one, mul_one] at hvol
  exact (ENNReal.ofReal_pos.mpr hc_pos).not_ge hvol

private lemma measurable_tSingMax_tensor {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hX_meas : Measurable X) :
    Measurable (fun ω ↦ tSingMax (X ω)) := by
  have hbcirc_meas : Measurable (fun ω ↦ bcirc (X ω)) :=
    Matrix.measurable_iff.mpr fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
      simp only [bcirc_apply]
      exact Matrix.measurable_iff.mp ((measurable_pi_apply (i - j)).comp hX_meas) a b
  have hcont : Continuous (fun M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 ↦
      tSingMax (bcircInv M)) := by
    rw [show (fun M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 ↦ tSingMax (bcircInv M)) =
      fun M ↦ tSingVec (bcircInv M) ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ from
        funext fun M ↦ tSingMax_def _]
    exact ((continuous_apply _).comp continuous_tSingVec).comp continuous_bcircInv
  have hfun : (fun ω ↦ tSingMax (X ω)) = fun ω ↦ tSingMax (bcircInv (bcirc (X ω))) := by
    ext ω; rw [bcircInv_bcirc]
  rw [hfun]
  exact hcont.measurable.comp hbcirc_meas

/-- Integrability of `ω ↦ tSingMax (X ω)` from measurability and `X ^ 2 ⪯ A ^ 2` a.e. -/
theorem integrable_tSingMax_of_ae_tPow_two_tLe {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (h2 : ∀ᵐ ω ∂P, tLe (tPow (X ω) 2) (tPow A 2)) :
    Integrable (fun ω ↦ tSingMax (X ω)) P := by
  refine Integrable.of_bound (measurable_tSingMax_tensor hX_meas).aestronglyMeasurable
    (tSingMax A) (h2.mono fun ω hω ↦ ?_)
  rw [Real.norm_of_nonneg (tSingMax_nonneg _)]
  exact tSingMax_le_of_tPow_two_tLe (hX_herm ω) hω

private lemma tKyFanNorm_tExp_smul_ae_le {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {P : Measure Ω}
    {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hX_herm : ∀ ω, IsHermitian (X ω))
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsHermitian A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    (k : ℕ) :
    ∀ᵐ ω ∂P, tKyFanNorm k (tExp (θ • X ω)) ≤
      (min k (p * m) : ℝ) *
        (1 + θ * tSingMax (X ω) + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) := by
  have hc0 : 0 ≤ θ ^ 2 / (2 * (1 - θ)) := div_nonneg (sq_nonneg θ) (by linarith)
  refine hsub.mono fun ω hω ↦ ?_
  have hmgf := tExp_smul_tLe_subexp (hX_herm ω) hA hθ0 hθ1 hω
  have htpsd : IsTPSD (tExp (θ • X ω)) :=
    (isTPD_tExp ((hX_herm ω).smul_real θ)).isTPSD
  calc tKyFanNorm k (tExp (θ • X ω))
      ≤ tKyFanNorm k (tIdentity + θ • X ω + (θ ^ 2 / (2 * (1 - θ))) • tPow A 2) :=
        tKyFanNorm_of_tLe k htpsd hmgf
    _ ≤ (min k (p * m) : ℝ) *
          tSingMax (tIdentity + θ • X ω + (θ ^ 2 / (2 * (1 - θ))) • tPow A 2) :=
        tKyFanNorm_le_min_mul_tSingMax k _
    _ ≤ (min k (p * m) : ℝ) *
          (tSingMax (tIdentity (α := Fin m) (p := p) (R := 𝕜)) + tSingMax (θ • X ω) +
            tSingMax ((θ ^ 2 / (2 * (1 - θ))) • tPow A 2)) := by
        gcongr
        exact (tSingMax_add_le _ _).trans (add_le_add (tSingMax_add_le _ _) le_rfl)
    _ = (min k (p * m) : ℝ) *
          (1 + θ * tSingMax (X ω) + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) := by
        rw [tSingMax_tIdentity, tSingMax_smul_real hθ0, tSingMax_smul_real hc0]

/-- Integrability of `ω ↦ tKyFanNorm k (tExp (θ • X ω))` for general measurable Hermitian random
tensors satisfying the subexponential moment condition and `0 ≤ θ < 1`. -/
theorem integrable_tKyFanNorm_tExp_smul_of_subexp {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsHermitian A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    (k : ℕ) :
    Integrable (fun ω ↦ tKyFanNorm k (tExp (θ • X ω))) P := by
  have hf_meas : Measurable (fun ω ↦ tKyFanNorm k (tExp (θ • X ω))) := by
    have hbcirc_meas : Measurable (fun ω ↦ bcirc (X ω)) :=
      Matrix.measurable_iff.mpr fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
        simp only [bcirc_apply]
        exact Matrix.measurable_iff.mp ((measurable_pi_apply (i - j)).comp hX_meas) a b
    have hcont : Continuous (fun M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 ↦
        tKyFanNorm k (tExp (θ • bcircInv M))) := by
      simp_rw [tKyFanNorm_def]
      exact (continuous_tUINorm _).comp
        (continuous_tExp.comp ((continuous_const_smul θ).comp continuous_bcircInv))
    have hfun : (fun ω ↦ tKyFanNorm k (tExp (θ • X ω))) =
        fun ω ↦ tKyFanNorm k (tExp (θ • bcircInv (bcirc (X ω)))) := by
      ext ω; rw [bcircInv_bcirc]
    rw [hfun]
    exact hcont.measurable.comp hbcirc_meas
  have hsing_int : Integrable (fun ω ↦ tSingMax (X ω)) P :=
    integrable_tSingMax_of_ae_tPow_two_tLe hX_herm hX_meas
      (hsub.mono fun ω hω ↦ by simpa using hω 2 le_rfl)
  have hg_int : Integrable (fun ω ↦ (min k (p * m) : ℝ) *
      (1 + θ * tSingMax (X ω) + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2))) P :=
    (((integrable_const 1).add (hsing_int.const_mul θ)).add (integrable_const _)).const_mul _
  refine hg_int.mono' hf_meas.aestronglyMeasurable ?_
  refine (tKyFanNorm_tExp_smul_ae_le hX_herm hA hθ0 hθ1 hsub k).mono fun ω hω ↦ ?_
  rw [Real.norm_of_nonneg (tKyFanNorm_nonneg k _)]
  exact hω

/-- Convenience specialization of `integrable_tKyFanNorm_tExp_smul_of_subexp` when `A` is `IsTPD`.
-/
theorem integrable_tKyFanNorm_tExp_smul_of_subexp_of_isTPD {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPD A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    (k : ℕ) :
    Integrable (fun ω ↦ tKyFanNorm k (tExp (θ • X ω))) P :=
  integrable_tKyFanNorm_tExp_smul_of_subexp hX_herm hX_meas ((isTPD_def A).mp hA).1 hθ0 hθ1 hsub k

/-- Non-vacuous Ky Fan `k`-norm expectation bound for subexponential Hermitian random tensors in
terms of `∫ ω, tSingMax (X ω) ∂P` and the sharp `min k (p * m)` factor. -/
theorem integral_tKyFanNorm_tExp_smul_le_subexp_integral_min {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsHermitian A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    (k : ℕ) :
    ∫ ω, tKyFanNorm k (tExp (θ • X ω)) ∂P ≤
      (min k (p * m) : ℝ) *
        (1 + θ * ∫ ω, tSingMax (X ω) ∂P + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) := by
  have hf_int := integrable_tKyFanNorm_tExp_smul_of_subexp hX_herm hX_meas hA hθ0 hθ1 hsub k
  have hsing_int : Integrable (fun ω ↦ tSingMax (X ω)) P :=
    integrable_tSingMax_of_ae_tPow_two_tLe hX_herm hX_meas
      (hsub.mono fun ω hω ↦ by simpa using hω 2 le_rfl)
  have h1_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have h2_int : Integrable (fun ω ↦ θ * tSingMax (X ω)) P := hsing_int.const_mul θ
  have h3_int : Integrable (fun _ : Ω ↦ (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) P :=
    integrable_const _
  have h12_int : Integrable (fun ω ↦ 1 + θ * tSingMax (X ω)) P := h1_int.add h2_int
  have hg_int : Integrable (fun ω ↦ (min k (p * m) : ℝ) *
      (1 + θ * tSingMax (X ω) + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2))) P :=
    (h12_int.add h3_int).const_mul _
  have hmono := integral_mono_ae hf_int hg_int
    (tKyFanNorm_tExp_smul_ae_le hX_herm hA hθ0 hθ1 hsub k)
  rw [integral_const_mul,
    integral_add (f := fun ω ↦ 1 + θ * tSingMax (X ω)) h12_int h3_int,
    integral_add (f := fun _ : Ω ↦ (1 : ℝ)) h1_int h2_int,
    integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul] at hmono
  exact hmono

/-- Non-vacuous Ky Fan `k`-norm expectation bound for subexponential Hermitian random tensors with
unclamped `k` prefactor. -/
theorem integral_tKyFanNorm_tExp_smul_le_subexp_integral {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsHermitian A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    (k : ℕ) :
    ∫ ω, tKyFanNorm k (tExp (θ • X ω)) ∂P ≤
      (k : ℝ) *
        (1 + θ * ∫ ω, tSingMax (X ω) ∂P + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) := by
  have hsing_nn : 0 ≤ ∫ ω, tSingMax (X ω) ∂P :=
    integral_nonneg fun ω ↦ tSingMax_nonneg (X ω)
  have hrhs_nn : 0 ≤ 1 + θ * ∫ ω, tSingMax (X ω) ∂P +
      (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2) := by
    have h1 : 0 ≤ θ * ∫ ω, tSingMax (X ω) ∂P := mul_nonneg hθ0 hsing_nn
    have h2 : 0 ≤ (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2) :=
      mul_nonneg (div_nonneg (sq_nonneg θ) (by linarith)) (tSingMax_nonneg _)
    linarith
  have hmin := integral_tKyFanNorm_tExp_smul_le_subexp_integral_min
    hX_herm hX_meas hA hθ0 hθ1 hsub k
  exact hmin.trans (mul_le_mul_of_nonneg_right (min_le_left (k : ℝ) ((p : ℝ) * (m : ℝ))) hrhs_nn)

/-- General layer-cake bound: any measurable random tensor `X` satisfying the tail decay
`P(σ_max(X) > 2 + ε) ≤ 2 p d₁ exp(-d₂ m ε^(3/2))` (`0 ≤ d₁`, `0 < d₂`) has integrable `tSingMax`
with `𝔼[σ_max(X)] ≤ phiTail p m d₁ d₂`. -/
theorem integral_tSingMax_le_phiTail_of_tail {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_meas : Measurable X) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ ε : ℝ, 0 < ε → P.real {ω | 2 + ε < tSingMax (X ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2))) :
    Integrable (fun ω ↦ tSingMax (X ω)) P ∧
      ∫ ω, tSingMax (X ω) ∂P ≤ phiTail p m d₁ d₂ := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let s : Ω → ℝ := fun ω ↦ tSingMax (X ω)
  have hs_nn : ∀ ω, 0 ≤ s ω := fun ω ↦ tSingMax_nonneg (X ω)
  have hs_meas : Measurable s := measurable_tSingMax_tensor hX_meas
  have hlayer := lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hs_nn) hs_meas.aemeasurable
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 2 ∪ Set.Ioi 2 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_two).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 2) (Set.Ioi 2) := Set.Ioc_disjoint_Ioi_same
  have hlint_split : ∫⁻ y in Set.Ioi 0, P {ω | y < s ω} =
      (∫⁻ y in Set.Ioc 0 2, P {ω | y < s ω}) + ∫⁻ y in Set.Ioi 2, P {ω | y < s ω} := by
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hleft : ∫⁻ y in Set.Ioc (0 : ℝ) 2, P {ω | y < s ω} ≤ ENNReal.ofReal 2 := by
    calc ∫⁻ y in Set.Ioc (0 : ℝ) 2, P {ω | y < s ω}
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 2, (1 : ENNReal) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun _ _ ↦ prob_le_one)
      _ = ENNReal.ofReal 2 := by simp [Real.volume_Ioc]
  let φ : ℝ → ℝ := fun z ↦
    min 1 (2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * z ^ ((3 : ℝ) / 2)))
  have hφ_int : IntegrableOn φ (Set.Ioi 0) :=
    integrableOn_phiTail_integrand p m hm d₁ d₂ hd₂
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦
    le_min zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Nat.cast_nonneg p)) hd₁) (Real.exp_pos _).le)
  have hshift : ∫⁻ y in Set.Ioi 2, P {ω | y < s ω} =
      ∫⁻ z in Set.Ioi 0, P {ω | 2 + z < s ω} := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) 2
    have hemb := measurableEmbedding_addRight (2 : ℝ)
    have hpre : (fun z : ℝ ↦ z + 2) ⁻¹' Set.Ioi 2 = Set.Ioi 0 := by ext z; simp
    have h := hmp.setLIntegral_comp_preimage_emb hemb (fun y : ℝ ↦ P {ω | y < s ω}) (Set.Ioi 2)
    rw [hpre] at h
    simpa only [add_comm _ (2 : ℝ)] using h.symm
  have hright : ∫⁻ y in Set.Ioi 2, P {ω | y < s ω} ≤ ENNReal.ofReal (∫ z in Set.Ioi 0, φ z) := by
    rw [hshift, ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nn)]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun z hz ↦ ?_)
    have hle_min : P.real {ω | 2 + z < s ω} ≤ φ z :=
      le_min ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (htail z hz)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hle_min
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (s ω) ∂P ≤ ENNReal.ofReal (phiTail p m d₁ d₂) := by
    rw [hlayer, hlint_split]
    refine (add_le_add hleft hright).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ hφ_nn z),
      ← phiTail_def]
  have hs_int : Integrable s P := by
    refine ⟨hs_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖s ω‖ₑ ∂P < ⊤
    have h_enorm : ∀ ω, ‖s ω‖ₑ = ENNReal.ofReal (s ω) := fun ω ↦ Real.eNorm_of_nonneg (hs_nn ω)
    simp_rw [h_enorm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hs_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hs_nn) hs_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (phiTail_nonneg p m hd₁ d₂) hlint_le

/-- Sharp Ky Fan `k`-norm expectation bound for subexponential Hermitian random tensors with a
singular-value right-tail bound (`min k (p * m)` factor). -/
theorem integral_tKyFanNorm_tExp_smul_le_subexp_min {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsHermitian A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ ε : ℝ, 0 < ε → P.real {ω | 2 + ε < tSingMax (X ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))
    (k : ℕ) :
    ∫ ω, tKyFanNorm k (tExp (θ • X ω)) ∂P ≤
      (min k (p * m) : ℝ) *
        (1 + θ * phiTail p m d₁ d₂ + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) := by
  have h1 := integral_tKyFanNorm_tExp_smul_le_subexp_integral_min hX_herm hX_meas hA hθ0 hθ1 hsub k
  have h2 := (integral_tSingMax_le_phiTail_of_tail hX_meas hd₁ hd₂ htail).2
  exact h1.trans (by gcongr)

/-- Convenience specialization of `integral_tKyFanNorm_tExp_smul_le_subexp_min` when `A` is `IsTPD`.
-/
theorem integral_tKyFanNorm_tExp_smul_le_subexp_min_of_isTPD {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPD A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ ε : ℝ, 0 < ε → P.real {ω | 2 + ε < tSingMax (X ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))
    (k : ℕ) :
    ∫ ω, tKyFanNorm k (tExp (θ • X ω)) ∂P ≤
      (min k (p * m) : ℝ) *
        (1 + θ * phiTail p m d₁ d₂ + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) :=
  integral_tKyFanNorm_tExp_smul_le_subexp_min hX_herm hX_meas ((isTPD_def A).mp hA).1 hθ0 hθ1 hsub
    hd₁ hd₂ htail k

/-- Ky Fan `k`-norm expectation bound for subexponential `tExp (θ • X)` matching
`\label{lma:Ky Fan k norm bound for random tensors subexp}` (`k * [...]`). -/
theorem integral_tKyFanNorm_tExp_smul_le_subexp {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsHermitian A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ ε : ℝ, 0 < ε → P.real {ω | 2 + ε < tSingMax (X ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))
    (k : ℕ) :
    ∫ ω, tKyFanNorm k (tExp (θ • X ω)) ∂P ≤
      (k : ℝ) *
        (1 + θ * phiTail p m d₁ d₂ + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) := by
  have hrhs_nn : 0 ≤ 1 + θ * phiTail p m d₁ d₂ +
      (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2) := by
    have h1 : 0 ≤ θ * phiTail p m d₁ d₂ := mul_nonneg hθ0 (phiTail_nonneg p m hd₁ d₂)
    have h2 : 0 ≤ (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2) :=
      mul_nonneg (div_nonneg (sq_nonneg θ) (by linarith)) (tSingMax_nonneg _)
    linarith
  exact (integral_tKyFanNorm_tExp_smul_le_subexp_min hX_herm hX_meas hA hθ0 hθ1 hsub hd₁ hd₂ htail
    k).trans (mul_le_mul_of_nonneg_right (min_le_left (k : ℝ) ((p : ℝ) * (m : ℝ))) hrhs_nn)

/-- Convenience specialization of `integral_tKyFanNorm_tExp_smul_le_subexp` when `A` is `IsTPD`. -/
theorem integral_tKyFanNorm_tExp_smul_le_subexp_of_isTPD {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hX_herm : ∀ ω, IsHermitian (X ω)) (hX_meas : Measurable X)
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPD A) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X ω) q) (((q.factorial : ℝ) / 2) • tPow A 2))
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ ε : ℝ, 0 < ε → P.real {ω | 2 + ε < tSingMax (X ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))
    (k : ℕ) :
    ∫ ω, tKyFanNorm k (tExp (θ • X ω)) ∂P ≤
      (k : ℝ) *
        (1 + θ * phiTail p m d₁ d₂ + (θ ^ 2 / (2 * (1 - θ))) * tSingMax (tPow A 2)) :=
  integral_tKyFanNorm_tExp_smul_le_subexp hX_herm hX_meas ((isTPD_def A).mp hA).1 hθ0 hθ1 hsub hd₁
    hd₂ htail k

end SubexpKyFanExpectation

end Papers.arxiv_2109_10880
