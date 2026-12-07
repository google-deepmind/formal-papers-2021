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

public import Papers.arxiv_2109_10880.KyFanInequalities
public import Papers.arxiv_2109_10880.MultivariateNorm

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2109_10880.SubexpBernstein
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Ky Fan `k`-Norm Tail Bounds for Polynomials of Random Tensor Sums

Formalizes §4.1 (`\label{thm:Ky Fan norm prob bound for fun of tensors sum}`, lines 1726–1779) of
`arXiv:2109.10880v2`:

1. **Deterministic Hirschman + Young Ky Fan polynomial bound**:
   `tKyFanNorm_tCfc_poly_tExp_sum_le` combines `multivariate_tUINorm_exp_sum_tLog_add_le`,
   unitary cancellation (`tSingVec_tCpow_one_add_mul_I_tExp`), `tKyFanNorm_tCfc_poly_tpsd_le`,
   and `tKyFanNorm_rpow_tAbs_prod_le_sum` to prove the sharp pathwise bound (`a l ^ s`).
2. **Expectation and probability tail bounds**:
   `integrable_tKyFanNorm_tCfc_poly_tExp_sum`, `integral_tKyFanNorm_tCfc_poly_tExp_sum_le`,
   `prob_tEigMax_tCfc_poly_sum_le` (no TPSD assumption on `g(S)`),
   `prob_tOpNorm_tCfc_poly_sum_le` (`k = 1`, TPSD `g(S)`), and
   `prob_tKyFanNorm_tCfc_poly_sum_le_sharp` / `prob_tKyFanNorm_tCfc_poly_sum_le` (repaired
   general-`k` bound with `exp (-θ * t / min k (p * m))` and optional `sInf` minimization).

## Formalization Notes

* `\label{thm:Ky Fan norm prob bound for fun of tensors sum}` (lines 1737–1742, 1751, 1764–1772):
  1. Line 1751 equates `Pr(‖g(S)‖_{(k)} ≥ θ)` with `Pr(‖exp(t g(S))‖_{(k)} ≥ exp(θ t))`, which
     fails for general `k ≥ 2` (requiring `exp (-θ t / min k (p * m))` via Jensen on TPSD `g(S)`)
     and fails when `g(S)` is not TPSD (refuted in `ErrataWitnesses.lean`).
  2. Lines 1739, 1764, and 1771 print `a_l^{l s}` instead of the sharp `a_l^s`.
  3. The paper conflates the tensor dimension `m` with the number of summands `N` (`Fin N`).
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Complex Filter Finset Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal MatrixOrder

/-! ### 1. Deterministic Hirschman + Young Bound for Polynomials of `exp (t ∑ X_j)` -/

section DeterministicPolySumBound

/-- A finite sum of Hermitian T-product tensors is Hermitian. -/
theorem isHermitian_sum {p m N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin N → Tensor3D (Fin m) (Fin m) p 𝕜} (hX : ∀ j, IsHermitian (X j)) :
    IsHermitian (∑ j : Fin N, X j) := by
  classical
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, isHermitian_def]; ext k a b; simp [tConjTranspose_apply]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]; exact (hX j).add ih

private lemma isHermitian_smul_real_tensor {p m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) (r : ℝ) : IsHermitian (r • C) := by
  rw [isHermitian_def] at hC ⊢; ext k a b
  have h1 := congr_fun (congr_fun (congr_fun hC k) a) b
  simp only [tConjTranspose_apply] at h1
  simp only [tConjTranspose_apply, Pi.smul_apply, Matrix.smul_apply, star_smul, star_trivial, h1]

private lemma tCfc_id_eq_self {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsHermitian Y) :
    tCfc (fun x : ℝ ↦ x) Y = Y :=
  bcirc_injective (by
    rw [bcirc_tCfc _ hY]
    exact cfc_id' ℝ (bcirc Y) (Matrix.isHermitian_iff_isSelfAdjoint.mp hY.bcirc_isHermitian))

/-- Identity specialization: `a₀ = 0, n = 1, a = fun _ ↦ 1, s = 1` reduces `tCfc gPoly Y` to
`Y`. -/
theorem tCfc_poly_id_eq {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsHermitian Y) :
    tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (fun _ : Fin 1 ↦ (1 : ℝ)) l * x ^ (l.1 + 1)) ^ (1 : ℝ))
      Y = Y := by
  have heq : (fun x : ℝ ↦
      (0 + ∑ l : Fin 1, (fun _ : Fin 1 ↦ (1 : ℝ)) l * x ^ (l.1 + 1)) ^ (1 : ℝ)) =
      fun x : ℝ ↦ x := by
    ext x; simp [Real.rpow_one]
  rw [heq, tCfc_id_eq_self hY]

/-- Nonnegative polynomial of a TPSD tensor is TPSD. -/
theorem isTPSD_tCfc_poly_of_isTPSD {p m n : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {Y : Tensor3D (Fin m) (Fin m) p 𝕜} (hY : IsTPSD Y)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {a : Fin n → ℝ} (ha : ∀ l, 0 ≤ a l) (s : ℝ) :
    IsTPSD (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) Y) :=
  isTPSD_tCfc_of_isTPSD _ hY fun _ hx ↦
    Real.rpow_nonneg (add_nonneg ha₀ (Finset.sum_nonneg fun l _ ↦
      mul_nonneg (ha l) (pow_nonneg hx _))) s

private lemma convexOn_poly_rpow_exp {n : ℕ} {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    {a : Fin n → ℝ} (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦
      (a₀ + ∑ l : Fin n, a l * (Real.exp u) ^ (l.1 + 1)) ^ s) := by
  let h : ℝ → ℝ := fun u ↦ a₀ + ∑ l : Fin n, a l * (Real.exp u) ^ (l.1 + 1)
  have hh_nn : ∀ u : ℝ, 0 ≤ h u := fun u ↦
    add_nonneg ha₀ (Finset.sum_nonneg fun l _ ↦
      mul_nonneg (ha l) (pow_nonneg (Real.exp_pos u).le _))
  have hterm_conv : ∀ l : Fin n,
      ConvexOn ℝ Set.univ (fun u : ℝ ↦ a l * (Real.exp u) ^ (l.1 + 1)) := fun l ↦
    ⟨convex_univ, fun u _ v _ α β hα hβ hab ↦ by
      simp only [smul_eq_mul, ← Real.exp_nat_mul]
      have hexp := convexOn_exp.2 (Set.mem_univ (((l.1 + 1 : ℕ) : ℝ) * u))
        (Set.mem_univ (((l.1 + 1 : ℕ) : ℝ) * v)) hα hβ hab
      simp only [smul_eq_mul] at hexp
      rw [show ((l.1 + 1 : ℕ) : ℝ) * (α * u + β * v) =
          α * (((l.1 + 1 : ℕ) : ℝ) * u) + β * (((l.1 + 1 : ℕ) : ℝ) * v) by ring]
      nlinarith [ha l]⟩
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hab ↦ ?_⟩
    dsimp only [h]; simp only [smul_eq_mul]
    have hsum : ∑ l : Fin n, a l * (Real.exp (α * u + β * v)) ^ (l.1 + 1) ≤
        ∑ l : Fin n, (α * (a l * (Real.exp u) ^ (l.1 + 1)) +
          β * (a l * (Real.exp v) ^ (l.1 + 1))) :=
      Finset.sum_le_sum fun l _ ↦ (hterm_conv l).2 (Set.mem_univ u) (Set.mem_univ v) hα hβ hab
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    nlinarith
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : h (α * u + β * v) ≤ α * h u + β * h v :=
    hh_conv.2 (Set.mem_univ u) (Set.mem_univ v) hα hβ hab
  have h2 : (h (α * u + β * v)) ^ s ≤ (α * h u + β * h v) ^ s :=
    Real.rpow_le_rpow (hh_nn _) h1 (zero_le_one.trans hs)
  have h3 := (convexOn_rpow hs).2 (Set.mem_Ici.mpr (hh_nn u)) (Set.mem_Ici.mpr (hh_nn v))
    hα hβ hab
  simp only [smul_eq_mul] at h3
  exact h2.trans h3

private lemma tSingVec_tCpow_one_add_mul_I_tExp {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsHermitian H) (t τ : ℝ) :
    tSingVec (tCpow (tToComplex (tExp (t • H))) (1 + (τ : ℂ) * Complex.I)) =
      tSingVec (tExp (t • H)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    .restrictScalars ℚ ℝ _
  let Ht : Tensor3D (Fin m) (Fin m) p ℂ := tToComplex (t • H)
  have hHt : IsHermitian Ht := isHermitian_tToComplex_iff.mpr (isHermitian_smul_real_tensor hH t)
  have hC_eq : tToComplex (tExp (t • H)) = tExp Ht := tToComplex_tExp (t • H)
  have hB_eq : tLog (tToComplex (tExp (t • H))) = Ht := by rw [hC_eq, tLog_tExp hHt]
  have hmul : tCpow (tToComplex (tExp (t • H))) (1 + (τ : ℂ) * Complex.I) =
      tProd (tExp Ht) (tCpow (tToComplex (tExp (t • H))) ((τ : ℂ) * Complex.I)) := by
    refine bcirc_injective ?_
    rw [bcirc_tCpow (isHermitian_tToComplex_iff.mpr (isHermitian_tExp
        (isHermitian_smul_real_tensor hH t))), ← bcirc_tLog (isHermitian_tToComplex_iff.mpr
        (isHermitian_tExp (isHermitian_smul_real_tensor hH t))), hB_eq,
      bcirc_tProd, bcirc_tExp, bcirc_tCpow (isHermitian_tToComplex_iff.mpr (isHermitian_tExp
        (isHermitian_smul_real_tensor hH t))), ← bcirc_tLog (isHermitian_tToComplex_iff.mpr
        (isHermitian_tExp (isHermitian_smul_real_tensor hH t))), hB_eq,
      add_smul, one_smul]
    exact NormedSpace.exp_add_of_commute
      (Commute.smul_right (Commute.refl (bcirc Ht)) ((τ : ℂ) * Complex.I))
  have hU : IsUnitary (tCpow (tToComplex (tExp (t • H))) ((τ : ℂ) * Complex.I)) :=
    isUnitary_tCpow_mul_I (isHermitian_tToComplex_iff.mpr
      (isHermitian_tExp (isHermitian_smul_real_tensor hH t))) τ
  rw [hmul, tSingVec_tProd_unitary_right hU, ← hC_eq, tSingVec_tToComplex]

private lemma tRpow_tExp_smul {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsHermitian H) (r t : ℝ) :
    tRpow (tExp (t • H)) r = tExp ((r * t) • H) := by
  refine bcirc_injective ?_
  have htH := isHermitian_smul_real_tensor hH t
  have hE_tpd : IsTPD (tExp (t • H)) := isTPD_tExp htH
  rw [bcirc_tRpow hE_tpd.isTPSD r,
    Matrix.PosDef.rpow_eq_exp_smul_cfc_log (isTPD_iff_bcirc_posDef.mp hE_tpd) r,
    ← bcirc_tLog ((isTPD_def _).mp hE_tpd).1, tLog_tExp htH, ← bcirc_smul, ← bcirc_tExp,
    smul_smul]

/-- **Deterministic Ky Fan `k`-norm bound for polynomials of `exp(t ∑ X_j)`**
(`\label{eq3:thm:Ky Fan norm prob bound for fun of tensors sum}` &
`\label{eq4:thm:Ky Fan norm prob bound for fun of tensors sum}`):
holds for any `[RCLike 𝕜]`, arbitrary `N`, all `t : ℝ`, with sharp `a l ^ s` and `min k (p * m)`.
-/
theorem tKyFanNorm_tCfc_poly_tExp_sum_le {p m N n : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin N → Tensor3D (Fin m) (Fin m) p 𝕜) (hX : ∀ j, IsHermitian (X j))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    (t : ℝ) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j) (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1)
    (k : ℕ) :
    tKyFanNorm k (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j))) ≤
      (n + 1 : ℝ) ^ (s - 1) * (a₀ ^ s * (min k (p * m) : ℝ) +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j)) / q j) := by
  let gPoly : ℝ → ℝ := fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s
  have hg_nn : ∀ x > 0, 0 ≤ gPoly x := fun x hx ↦
    Real.rpow_nonneg (add_nonneg ha₀ (Finset.sum_nonneg fun l _ ↦
      mul_nonneg (ha l) (pow_nonneg hx.le _))) s
  have hg_conv : ConvexOn ℝ Set.univ (fun u ↦ gPoly (Real.exp u)) :=
    convexOn_poly_rpow_exp ha₀ ha hs
  let C : Fin N → Tensor3D (Fin m) (Fin m) p 𝕜 := fun j ↦ tExp (t • X j)
  have hC : ∀ j, IsTPD (C j) := fun j ↦ isTPD_tExp (isHermitian_smul_real_tensor (hX j) t)
  have hsum_log : ∑ j : Fin N, tLog (C j) = t • ∑ j : Fin N, X j := by
    simp_rw [C, tLog_tExp (isHermitian_smul_real_tensor (hX _) t), ← Finset.smul_sum]
  obtain ⟨hint, hmult⟩ := multivariate_tUINorm_exp_sum_tLog_add_le C hC
    (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) hg_nn hg_conv
  rw [hsum_log] at hmult
  simp_rw [← tKyFanNorm_def] at hint hmult
  let P₁ := fun τ : ℝ ↦ (List.ofFn fun j : Fin N ↦
    tCpow (tToComplex (C j)) (1 + (τ : ℂ) * Complex.I)).foldl tProd tIdentity
  let B : ℝ := (n + 1 : ℝ) ^ (s - 1) * (a₀ ^ s * (min k (p * m) : ℝ) +
    ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
      tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j)) / q j)
  have hpt : ∀ τ : ℝ, tKyFanNorm k (tCfc gPoly (tAbs (P₁ τ))) ≤ B := fun τ ↦ by
    have hpoly := tKyFanNorm_tCfc_poly_tpsd_le (isTPSD_tAbs (P₁ τ)) a₀ ha₀ a ha hs k
    refine hpoly.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ha l) s)))
      (Real.rpow_nonneg (by positivity) _))
    have hprod_le := tKyFanNorm_rpow_tAbs_prod_le_sum
      (fun j : Fin N ↦ tCpow (tToComplex (C j)) (1 + (τ : ℂ) * Complex.I))
      (show 1 ≤ (l.1 + 1 : ℝ) * s by
        have hl : (1 : ℝ) ≤ (l.1 + 1 : ℝ) := by exact_mod_cast Nat.succ_pos l.1
        nlinarith)
      hq_pos hq_sum k
    refine hprod_le.trans_eq (Finset.sum_congr rfl fun j _ ↦ congrArg (· / q j) ?_)
    have hsing_eq : tSingVec (tAbs (tCpow (tToComplex (C j)) (1 + (τ : ℂ) * Complex.I))) =
        tSingVec (C j) := by
      rw [tSingVec_tAbs]; exact tSingVec_tCpow_one_add_mul_I_tExp (hX j) t τ
    have hpow_nn : 0 ≤ (l.1 + 1 : ℝ) * s * q j :=
      mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hs)) (hq_pos j).le
    rw [tKyFanNorm_eq_sum_tSingVec, tSingVec_tRpow (isTPSD_tAbs _) hpow_nn, hsing_eq,
      ← tSingVec_tRpow (hC j).isTPSD hpow_nn, ← tKyFanNorm_eq_sum_tSingVec,
      tRpow_tExp_smul (hX j)]
    congr 2; rw [show ((l.1 + 1 : ℝ) * s * q j) * t = q j * (l.1 + 1 : ℝ) * s * t by ring]
  refine hmult.trans ((integral_mono hint (integrable_hirschmanBetaZero.const_mul B)
    fun τ ↦ mul_le_mul_of_nonneg_right (hpt τ) (hirschmanBetaZero_nonneg τ)).trans_eq ?_)
  rw [integral_const_mul, integral_hirschmanBetaZero_eq_one, mul_one]

end DeterministicPolySumBound

/-! ### 2. Measurability, Expectation, and Markov Tail Bounds -/

section ProbabilityTailBounds

private lemma finset_continuous_sum {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finset_integrable_sum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ν : Measure Ω} {s : Finset ι} {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂ν = ∑ i ∈ s, ∫ ω, f i ω ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    rw [integral_add (hf j (Finset.mem_insert_self j s))
      (finset_integrable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_finset_sum_tensor {Ω : Type*} [MeasurableSpace Ω] {m p N : ℕ}
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜) (hX : ∀ j, Measurable (X j)) :
    Measurable (fun ω ↦ ∑ j : Fin N, X j ω) :=
  measurable_pi_iff.mpr fun k ↦ Matrix.measurable_iff.mpr fun a b ↦ by
    simp only [Finset.sum_apply, Matrix.sum_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      Matrix.measurable_iff.mp ((measurable_pi_apply k).comp (hX j)) a b

private lemma measurable_bcirc_tensor {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ} {𝕜 : Type*}
    [MeasurableSpace 𝕜]
    {Y : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hY : Measurable Y) :
    Measurable (fun ω ↦ bcirc (Y ω)) :=
  Matrix.measurable_iff.mpr fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
    simp only [bcirc_apply]
    exact Matrix.measurable_iff.mp ((measurable_pi_apply (i - j)).comp hY) a b

private lemma measurable_tEigVec_tensor {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {Y : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hY_herm : ∀ ω, IsHermitian (Y ω))
    (hY_meas : Measurable Y) : Measurable (fun ω ↦ (hY_herm ω).tEigVec) := by
  have hsub : Measurable (fun ω ↦ (⟨bcirc (Y ω), (hY_herm ω).bcirc_isHermitian⟩ :
      {B : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 // B.IsHermitian})) :=
    Measurable.subtype_mk (measurable_bcirc_tensor hY_meas)
  have heq : (fun ω ↦ (hY_herm ω).tEigVec) =
      fun ω idx ↦ (⟨bcirc (Y ω), (hY_herm ω).bcirc_isHermitian⟩ :
        {B : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 // B.IsHermitian}).2.eigenvalues₀
          (Fin.cast (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) idx) :=
    funext fun ω ↦ IsHermitian.tEigVec_def (hY_herm ω)
  rw [heq]
  exact measurable_pi_iff.mpr fun idx ↦
    (measurable_pi_apply
      (Fin.cast (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) idx)).comp
      (Matrix.measurable_eigenvalues₀.comp hsub)

private lemma tEigVec_smul_real_eq_decSort {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsHermitian H) (t : ℝ) :
    (isHermitian_smul_real_tensor hH t).tEigVec = TauCeti.decSort (fun i ↦ t * hH.tEigVec i) := by
  have hcfc : tCfc (fun x : ℝ ↦ t * x) H = t • H := bcirc_injective (by
    rw [bcirc_tCfc _ hH, bcirc_smul]
    exact cfc_const_mul_id t (bcirc H)
      (Matrix.isHermitian_iff_isSelfAdjoint.mp hH.bcirc_isHermitian))
  have h1 := tEigVec_tCfc_eq_decSort_comp (fun x : ℝ ↦ t * x) hH
  ext idx
  have h1i := congr_fun h1 idx
  simp only [IsHermitian.tEigVec_def] at h1i ⊢
  have heig := (isHermitian_smul_real_tensor hH t).bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_tCfc (fun x : ℝ ↦ t * x) hH).bcirc_isHermitian (by rw [hcfc])
  rw [congr_fun heig _]; exact h1i

private lemma tKyFanNorm_tCfc_tExp_smul_eq {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (f : ℝ → ℝ) {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsHermitian H) (t : ℝ) (k : ℕ) :
    tKyFanNorm k (tCfc f (tExp (t • H))) =
      kyFanGaugeSeminorm (p * m) k (fun i ↦ f (Real.exp (t * hH.tEigVec i))) := by
  have hρ := isSymmetricGauge_kyFanGaugeSeminorm (p * m) k
  have htH := isHermitian_smul_real_tensor hH t
  rw [tKyFanNorm_def, tUINorm_tCfc_of_isSymmetricGauge hρ f (isHermitian_tExp htH),
    show f ∘ (isHermitian_tExp htH).tEigVec =
      fun i ↦ f (Real.exp (htH.tEigVec i)) from funext fun i ↦ by
        rw [Function.comp_apply, congr_fun (tEigVec_tExp htH) i, Function.comp_apply],
    tEigVec_smul_real_eq_decSort hH t]
  have hperm : (fun i : Fin (p * m) ↦
        f (Real.exp (TauCeti.decSort (fun j ↦ t * hH.tEigVec j) i))) =
      (fun j : Fin (p * m) ↦ f (Real.exp (t * hH.tEigVec j))) ∘
        Tuple.sortDesc (fun j ↦ t * hH.tEigVec j) := by
    ext i
    rw [Function.comp_apply, TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
  rw [hperm, hρ.map_comp_perm]

private lemma continuous_poly_rpow {n : ℕ} (a₀ : ℝ) (a : Fin n → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    Continuous (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) :=
  Continuous.rpow_const
    (continuous_const.add (finset_continuous_sum Finset.univ fun l _ ↦
      continuous_const.mul (continuous_pow (l.1 + 1))))
    fun _ ↦ Or.inr (zero_le_one.trans hs)

private lemma tEigVec_smul_of_nonneg {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsHermitian H) {t : ℝ} (ht : 0 ≤ t) :
    (isHermitian_smul_real_tensor hH t).tEigVec = fun i ↦ t * hH.tEigVec i := by
  have hcfc : tCfc (fun x : ℝ ↦ t * x) H = t • H := bcirc_injective (by
    rw [bcirc_tCfc _ hH, bcirc_smul]
    exact cfc_const_mul_id t (bcirc H)
      (Matrix.isHermitian_iff_isSelfAdjoint.mp hH.bcirc_isHermitian))
  have hmono : Monotone (fun x : ℝ ↦ t * x) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h ht
  have h1 := tEigVec_tCfc_of_monotone hmono hH
  ext idx
  have h1i := congr_fun h1 idx
  simp only [IsHermitian.tEigVec_def, Function.comp_apply] at h1i ⊢
  have heig := (isHermitian_smul_real_tensor hH t).bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_tCfc (fun x : ℝ ↦ t * x) hH).bcirc_isHermitian (by rw [hcfc])
  rw [congr_fun heig _, h1i]

private lemma tEigMax_tExp_smul_eq_exp_mul {p m : ℕ} [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜]
    {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH : IsHermitian H) {t : ℝ} (ht : 0 ≤ t) :
    tSingMax (tExp (t • H)) =
      Real.exp (t * hH.tEigVec ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩) := by
  have htpsd : IsTPSD (tExp (t • H)) := (isTPD_tExp (isHermitian_smul_real_tensor hH t)).isTPSD
  rw [tSingMax_def, tSingVec_of_isTPSD htpsd]
  have heig := congr_fun (tEigVec_tExp (isHermitian_smul_real_tensor hH t))
    ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
  have hsm := congr_fun (tEigVec_smul_of_nonneg hH ht)
    ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
  change (isHermitian_tExp (isHermitian_smul_real_tensor hH t)).tEigVec _ = _
  rw [heig, Function.comp_apply, hsm]

private lemma exp_tKyFanNorm_div_min_le {p m : ℕ} [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜]
    {H : Tensor3D (Fin m) (Fin m) p 𝕜} (hH_tpsd : IsTPSD H) {t : ℝ} (ht : 0 ≤ t)
    {k : ℕ} (hk : 1 ≤ k) :
    (min k (p * m) : ℝ) * Real.exp (t * tKyFanNorm k H / (min k (p * m) : ℝ)) ≤
      tKyFanNorm k (tExp (t • H)) := by
  let hH : IsHermitian H := ((isTPSD_def H).mp hH_tpsd).1
  let s : Finset (Fin (p * m)) := Finset.univ.filter fun i : Fin (p * m) ↦ i.val < k
  have hcard : s.card = min k (p * m) := by
    have hmap : s = Finset.univ.map (Fin.castLEEmb (min_le_right k (p * m))) := by
      ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.val, lt_min hj j.isLt⟩, Fin.ext rfl⟩,
        fun ⟨i, hi⟩ ↦ hi ▸ (lt_min_iff.mp i.isLt).1⟩
    rw [hmap, Finset.card_map, Finset.card_fin]
  have hmin_pos : (0 : ℝ) < (min k (p * m) : ℝ) :=
    lt_min (Nat.cast_pos.mpr hk)
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos p)) (Nat.cast_pos.mpr (NeZero.pos m)))
  have hsum_w : ∑ _ ∈ s, (min k (p * m) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    push_cast
    exact mul_inv_cancel₀ hmin_pos.ne'
  have hjensen := convexOn_exp.map_sum_le (t := s) (w := fun _ ↦ (min k (p * m) : ℝ)⁻¹)
    (p := fun i ↦ t * hH.tEigVec i)
    (fun _ _ ↦ inv_nonneg.mpr hmin_pos.le) hsum_w (fun _ _ ↦ Set.mem_univ _)
  have hsing_H : tKyFanNorm k H = ∑ i ∈ s, hH.tEigVec i := by
    rw [tKyFanNorm_eq_sum_tSingVec, tSingVec_of_isTPSD hH_tpsd]
  have hsing_E : tKyFanNorm k (tExp (t • H)) = ∑ i ∈ s, Real.exp (t * hH.tEigVec i) := by
    have htpsd_E : IsTPSD (tExp (t • H)) :=
      (isTPD_tExp (isHermitian_smul_real_tensor hH t)).isTPSD
    rw [tKyFanNorm_eq_sum_tSingVec, tSingVec_of_isTPSD htpsd_E]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig := congr_fun (tEigVec_tExp (isHermitian_smul_real_tensor hH t)) i
    have hsm := congr_fun (tEigVec_smul_of_nonneg hH ht) i
    change (isHermitian_tExp (isHermitian_smul_real_tensor hH t)).tEigVec i = _
    rw [heig, Function.comp_apply, hsm]
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  rw [← hsing_H, ← hsing_E] at hjensen
  rw [div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left hjensen hmin_pos.le).trans_eq (by
    rw [← mul_assoc, mul_inv_cancel₀ hmin_pos.ne', one_mul])

private lemma measureReal_le_of_subset_union_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B N : Set Ω}
    (hsub : A ⊆ B ∪ N) (hN : P N = 0) : P.real A ≤ P.real B := by
  have h1 : P A ≤ P B := by
    calc P A ≤ P (B ∪ N) := measure_mono hsub
      _ ≤ P B + P N := measure_union_le B N
      _ = P B := by rw [hN, add_zero]
  exact ENNReal.toReal_mono (measure_ne_top P B) h1

/-- Integrability of `ω ↦ tKyFanNorm k (tCfc gPoly (tExp (t • ∑ j, X j ω)))` from summand MGF
integrability. -/
theorem integrable_tKyFanNorm_tCfc_poly_tExp_sum {Ω : Type*} [MeasurableSpace Ω] {m p N n : ℕ}
    [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    (t : ℝ) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j) (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1)
    (k : ℕ)
    (hInt : ∀ (l : Fin n) (j : Fin N),
      Integrable (fun ω ↦ tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P) :
    Integrable (fun ω ↦ tKyFanNorm k (tCfc
      (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
      (tExp (t • ∑ j : Fin N, X j ω)))) P := by
  let S : Ω → Tensor3D (Fin m) (Fin m) p 𝕜 := fun ω ↦ ∑ j : Fin N, X j ω
  have hS_herm : ∀ ω, IsHermitian (S ω) := fun ω ↦ isHermitian_sum fun j ↦ hX_herm j ω
  have hS_meas : Measurable S := measurable_finset_sum_tensor X hX_meas
  let gPoly : ℝ → ℝ := fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s
  have hLHS_eq : (fun ω ↦ tKyFanNorm k (tCfc gPoly (tExp (t • S ω)))) =
      fun ω ↦ kyFanGaugeSeminorm (p * m) k
        (fun i ↦ gPoly (Real.exp (t * (hS_herm ω).tEigVec i))) :=
    funext fun ω ↦ tKyFanNorm_tCfc_tExp_smul_eq gPoly (hS_herm ω) t k
  have hLHS_meas : Measurable (fun ω ↦ tKyFanNorm k (tCfc gPoly (tExp (t • S ω)))) := by
    rw [hLHS_eq]
    exact (continuous_seminorm_fin (kyFanGaugeSeminorm (p * m) k)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (continuous_poly_rpow a₀ a hs).measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          ((measurable_pi_apply i).comp (measurable_tEigVec_tensor hS_herm hS_meas)))))
  have hRHS_int : Integrable (fun ω ↦ (n + 1 : ℝ) ^ (s - 1) * (a₀ ^ s * (min k (p * m) : ℝ) +
      ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
        tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) / q j)) P :=
    ((integrable_const _).add (finset_integrable_sum fun l _ ↦
      (finset_integrable_sum fun j _ ↦ (hInt l j).div_const (q j)).const_mul _)).const_mul _
  refine hRHS_int.mono' hLHS_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (tKyFanNorm_nonneg k _)]
  exact tKyFanNorm_tCfc_poly_tExp_sum_le (fun j ↦ X j ω) (fun j ↦ hX_herm j ω) ha₀ a ha hs t
    hq_pos hq_sum k

/-- Expectation bound for `tKyFanNorm k (tCfc gPoly (tExp (t • ∑ j, X j)))`. -/
theorem integral_tKyFanNorm_tCfc_poly_tExp_sum_le {Ω : Type*} [MeasurableSpace Ω] {m p N n : ℕ}
    [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    (t : ℝ) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j) (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1)
    (k : ℕ)
    (hInt : ∀ (l : Fin n) (j : Fin N),
      Integrable (fun ω ↦ tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P) :
    ∫ ω, tKyFanNorm k (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))) ∂P ≤
      (n + 1 : ℝ) ^ (s - 1) * (a₀ ^ s * (min k (p * m) : ℝ) +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) / q j) := by
  have hLHS_int := integrable_tKyFanNorm_tCfc_poly_tExp_sum X hX_herm hX_meas ha₀ a ha hs t hq_pos
    hq_sum k hInt
  have hterm_int : ∀ l : Fin n, Integrable (fun ω ↦ a l ^ s * ∑ j : Fin N,
      tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) / q j) P := fun l ↦
    (finset_integrable_sum fun j _ ↦ (hInt l j).div_const (q j)).const_mul _
  have hRHS_int : Integrable (fun ω ↦ (n + 1 : ℝ) ^ (s - 1) * (a₀ ^ s * (min k (p * m) : ℝ) +
      ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
        tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) / q j)) P :=
    ((integrable_const _).add (finset_integrable_sum fun l _ ↦ hterm_int l)).const_mul _
  have hmono := integral_mono hLHS_int hRHS_int fun ω ↦
    tKyFanNorm_tCfc_poly_tExp_sum_le (fun j ↦ X j ω) (fun j ↦ hX_herm j ω) ha₀ a ha hs t
      hq_pos hq_sum k
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_const _)
      (finset_integrable_sum fun l _ ↦ hterm_int l),
    integral_const, probReal_univ, one_smul,
    finset_integral_sum fun l _ ↦ hterm_int l]
  congr 2; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, finset_integral_sum fun j _ ↦ (hInt l j).div_const (q j)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_div (q j) _

/-- **General Hermitian largest-eigenvalue tail bound** for §4.1 (without requiring TPSD on
`g(∑ X_j)`). -/
theorem prob_tEigMax_tCfc_poly_sum_le {Ω : Type*} [MeasurableSpace Ω] {m p N n : ℕ} [NeZero p]
    [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1) {k : ℕ} (hk : 1 ≤ k)
    (hInt : ∀ (l : Fin n) (j : Fin N),
      Integrable (fun ω ↦ tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P)
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ (isHermitian_tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (isHermitian_sum fun j ↦ hX_herm j ω)).tEigVec
        ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t) * (a₀ ^ s * (min k (p * m) : ℝ) +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) / q j) := by
  let gPoly : ℝ → ℝ := fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s
  let S : Ω → Tensor3D (Fin m) (Fin m) p 𝕜 := fun ω ↦ ∑ j : Fin N, X j ω
  have hS_herm : ∀ ω, IsHermitian (S ω) := fun ω ↦ isHermitian_sum fun j ↦ hX_herm j ω
  let F : Ω → ℝ := fun ω ↦ tKyFanNorm k (tCfc gPoly (tExp (t • S ω)))
  have hF_int := integrable_tKyFanNorm_tCfc_poly_tExp_sum X hX_herm hX_meas ha₀ a ha hs t hq_pos
    hq_sum k hInt
  let E_good : Set Ω := {ω | tLe (tExp (t • tCfc gPoly (S ω))) (tCfc gPoly (tExp (t • S ω)))}
  have hsub_ae : P.real {ω | θ ≤ (isHermitian_tCfc gPoly (hS_herm ω)).tEigVec
        ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩} ≤
      P.real {ω | Real.exp (θ * t) ≤ F ω} := by
    refine measureReal_le_of_subset_union_null (fun ω hω ↦ ?_) (ae_iff.mp hcond)
    by_cases hc : ω ∈ E_good
    · left
      have h1 : Real.exp (θ * t) ≤
          Real.exp (t * (isHermitian_tCfc gPoly (hS_herm ω)).tEigVec
            ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩) :=
        Real.exp_le_exp.mpr (by rw [mul_comm θ t]; exact mul_le_mul_of_nonneg_left hω ht.le)
      rw [← tEigMax_tExp_smul_eq_exp_mul (isHermitian_tCfc gPoly (hS_herm ω)) ht.le,
        ← tKyFanNorm_one_eq_tSingMax] at h1
      have h2 := (tKyFanNorm_mono_k hk (tExp (t • tCfc gPoly (S ω)))).trans
        (tKyFanNorm_of_tLe k (isTPD_tExp
          (isHermitian_smul_real_tensor (isHermitian_tCfc gPoly (hS_herm ω)) t)).isTPSD hc)
      exact h1.trans h2
    · exact Or.inr hc
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ tKyFanNorm_nonneg k _) hF_int (Real.exp (θ * t))
  have hprob_le : P.real {ω | Real.exp (θ * t) ≤ F ω} ≤ Real.exp (-θ * t) * ∫ ω, F ω ∂P := by
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div]
    exact (le_div_iff₀' (Real.exp_pos (θ * t))).mpr hmarkov
  refine hsub_ae.trans (hprob_le.trans ?_)
  have hExp_le := integral_tKyFanNorm_tCfc_poly_tExp_sum_le X hX_herm hX_meas ha₀ a ha hs t
    hq_pos hq_sum k hInt
  refine (mul_le_mul_of_nonneg_left hExp_le (Real.exp_pos _).le).trans_eq (by ring)

/-- **`k = 1` / `tOpNorm` tail bound** for §4.1 (under TPSD on `g(∑ X_j)`). -/
theorem prob_tOpNorm_tCfc_poly_sum_le {Ω : Type*} [MeasurableSpace Ω] {m p N n : ℕ} [NeZero p]
    [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1)
    (hInt : ∀ (l : Fin n) (j : Fin N),
      Integrable (fun ω ↦ tOpNorm (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tOpNorm (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t) * (a₀ ^ s +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (∫ ω, tOpNorm (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) / q j) := by
  let gPoly : ℝ → ℝ := fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s
  let S : Ω → Tensor3D (Fin m) (Fin m) p 𝕜 := fun ω ↦ ∑ j : Fin N, X j ω
  have hS_herm : ∀ ω, IsHermitian (S ω) := fun ω ↦ isHermitian_sum fun j ↦ hX_herm j ω
  have hprob : P.real {ω | θ ≤ tOpNorm (tCfc gPoly (S ω))} ≤
      P.real {ω | θ ≤ (isHermitian_tCfc gPoly (hS_herm ω)).tEigVec
        ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩} := by
    refine measureReal_le_of_subset_union_null (fun ω hω ↦ ?_) (ae_iff.mp hTPSD)
    by_cases htpsd : IsTPSD (tCfc gPoly (S ω))
    · left
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rwa [tOpNorm_eq_tSingMax, tSingMax_def, tSingVec_of_isTPSD htpsd] at hω
    · exact Or.inr htpsd
  have hInt' : ∀ (l : Fin n) (j : Fin N), Integrable (fun ω ↦
      tKyFanNorm 1 (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P := fun l j ↦ by
    simpa only [tOpNorm_eq_tKyFanNorm_one] using hInt l j
  have hmain := prob_tEigMax_tCfc_poly_sum_le X hX_herm hX_meas ha₀ a ha hs ht hq_pos hq_sum
    le_rfl hInt' hcond θ
  have hmin1 : min (1 : ℝ) ((p : ℝ) * (m : ℝ)) = 1 :=
    min_eq_left (by
      have hpm : (1 : ℕ) ≤ p * m := Nat.mul_pos (NeZero.pos p) (NeZero.pos m)
      exact_mod_cast hpm)
  simp_rw [← tOpNorm_eq_tKyFanNorm_one] at hmain
  refine hprob.trans (hmain.trans_eq ?_)
  rw [show ((1 : ℕ) : ℝ) = (1 : ℝ) from Nat.cast_one, hmin1, mul_one]

/-- **Sharp repaired Ky Fan `k`-norm tail bound** for §4.1 (`k ≥ 1`, TPSD `g(∑ X_j)`), with
`exp (-θ * t / min k (p * m))` and canceled `(min k (p * m) : ℝ)` factor. -/
theorem prob_tKyFanNorm_tCfc_poly_sum_le_sharp {Ω : Type*} [MeasurableSpace Ω] {m p N n : ℕ}
    [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1) {k : ℕ} (hk : 1 ≤ k)
    (hInt : ∀ (l : Fin n) (j : Fin N),
      Integrable (fun ω ↦ tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tKyFanNorm k (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) * (a₀ ^ s +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) /
            ((min k (p * m) : ℝ) * q j)) := by
  let gPoly : ℝ → ℝ := fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s
  let S : Ω → Tensor3D (Fin m) (Fin m) p 𝕜 := fun ω ↦ ∑ j : Fin N, X j ω
  have hS_herm : ∀ ω, IsHermitian (S ω) := fun ω ↦ isHermitian_sum fun j ↦ hX_herm j ω
  let F : Ω → ℝ := fun ω ↦ tKyFanNorm k (tCfc gPoly (tExp (t • S ω)))
  have hF_int := integrable_tKyFanNorm_tCfc_poly_tExp_sum X hX_herm hX_meas ha₀ a ha hs t hq_pos
    hq_sum k hInt
  have hmin_pos : (0 : ℝ) < (min k (p * m) : ℝ) :=
    lt_min (Nat.cast_pos.mpr hk)
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos p)) (Nat.cast_pos.mpr (NeZero.pos m)))
  let c : ℝ := (min k (p * m) : ℝ) * Real.exp (t * θ / (min k (p * m) : ℝ))
  have hc_pos : 0 < c := mul_pos hmin_pos (Real.exp_pos _)
  let E_good : Set Ω := {ω | IsTPSD (tCfc gPoly (S ω)) ∧
    tLe (tExp (t • tCfc gPoly (S ω))) (tCfc gPoly (tExp (t • S ω)))}
  have hprob_le : P.real {ω | θ ≤ tKyFanNorm k (tCfc gPoly (S ω))} ≤ P.real {ω | c ≤ F ω} := by
    refine measureReal_le_of_subset_union_null (fun ω hω ↦ ?_) (ae_iff.mp (hTPSD.and hcond))
    by_cases hgood : ω ∈ E_good
    · left
      have h1 : c ≤ tKyFanNorm k (tExp (t • tCfc gPoly (S ω))) := by
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hmin_pos.le).trans
          (exp_tKyFanNorm_div_min_le hgood.1 ht.le hk)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hω ht.le) hmin_pos.le
      have h2 := tKyFanNorm_of_tLe k (isTPD_tExp
        (isHermitian_smul_real_tensor (isHermitian_tCfc gPoly (hS_herm ω)) t)).isTPSD hgood.2
      exact h1.trans h2
    · exact Or.inr hgood
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ tKyFanNorm_nonneg k _) hF_int c
  have hmc : P.real {ω | c ≤ F ω} ≤ c⁻¹ * ∫ ω, F ω ∂P :=
    ((le_div_iff₀' hc_pos).mpr hmarkov).trans_eq (inv_mul_eq_div _ _).symm
  have hExp_le := integral_tKyFanNorm_tCfc_poly_tExp_sum_le X hX_herm hX_meas ha₀ a ha hs t
    hq_pos hq_sum k hInt
  refine hprob_le.trans (hmc.trans ((mul_le_mul_of_nonneg_left hExp_le
    (inv_nonneg.mpr hc_pos.le)).trans_eq ?_))
  calc c⁻¹ * ((n + 1 : ℝ) ^ (s - 1) * (a₀ ^ s * (min k (p * m) : ℝ) +
          ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
            (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) / q j))
      = (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) *
          ((min k (p * m) : ℝ)⁻¹ * (a₀ ^ s * (min k (p * m) : ℝ) +
            ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
              (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) /
                q j)) := by
          dsimp [c]; rw [mul_inv, ← Real.exp_neg,
            show -(t * θ / (min k (p * m) : ℝ)) = -θ * t / (min k (p * m) : ℝ) by ring]; ring
    _ = (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) * (a₀ ^ s +
          ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
            (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) /
              ((min k (p * m) : ℝ) * q j)) := by
          congr 1; rw [mul_add, Finset.mul_sum]; congr 1
          · rw [mul_left_comm, inv_mul_cancel₀ hmin_pos.ne', mul_one]
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_left_comm, Finset.mul_sum]
            exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring)

/-- **Repaired Ky Fan `k`-norm tail bound** matching the paper's `k a₀^s + ∑∑ ... / q_j` layout
with `exp (-θ * t / min k (p * m))` and `min k (p * m)`. -/
theorem prob_tKyFanNorm_tCfc_poly_sum_le {Ω : Type*} [MeasurableSpace Ω] {m p N n : ℕ}
    [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1) {k : ℕ} (hk : 1 ≤ k)
    (hInt : ∀ (l : Fin n) (j : Fin N),
      Integrable (fun ω ↦ tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tKyFanNorm k (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) *
        (a₀ ^ s * (min k (p * m) : ℝ) + ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) / q j) := by
  have h1 := prob_tKyFanNorm_tCfc_poly_sum_le_sharp X hX_herm hX_meas ha₀ a ha hs ht hq_pos hq_sum
    hk hInt hTPSD hcond θ
  have hmin1 : (1 : ℝ) ≤ (min k (p * m) : ℝ) :=
    le_min (by exact_mod_cast hk) (by exact_mod_cast Nat.mul_pos (NeZero.pos p) (NeZero.pos m))
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
      (Real.rpow_nonneg (ha l) s))) (by positivity))
  · exact le_mul_of_one_le_right (Real.rpow_nonneg ha₀ s) hmin1
  · refine div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ tKyFanNorm_nonneg k _) (hq_pos j) ?_
    exact le_mul_of_one_le_left (hq_pos j).le hmin1

/-- `sInf` minimization corollary over all feasible `(t, q)` parameters satisfying the Loewner and
integrability assumptions. -/
theorem prob_tKyFanNorm_tCfc_poly_sum_le_sInf {Ω : Type*} [MeasurableSpace Ω] {m p N n : ℕ}
    [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {k : ℕ} (hk : 1 ≤ k)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (θ : ℝ)
    {B : Set ℝ} (hB_ne : B.Nonempty)
    (hB_spec : ∀ b ∈ B, ∃ (t : ℝ) (q : Fin N → ℝ),
      0 < t ∧ (∀ j, 0 < q j) ∧ (∑ j : Fin N, (q j)⁻¹ = 1) ∧
      (∀ (l : Fin n) (j : Fin N),
        Integrable (fun ω ↦ tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P) ∧
      (∀ᵐ ω ∂P, tLe
        (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
          (∑ j : Fin N, X j ω)))
        (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
          (tExp (t • ∑ j : Fin N, X j ω)))) ∧
      b = (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) * (a₀ ^ s +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) /
            ((min k (p * m) : ℝ) * q j))) :
    P.real {ω | θ ≤ tKyFanNorm k (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      sInf B := by
  refine le_csInf hB_ne fun b hb ↦ ?_
  obtain ⟨t, q, ht, hq_pos, hq_sum, hInt, hcond, rfl⟩ := hB_spec b hb
  exact prob_tKyFanNorm_tCfc_poly_sum_le_sharp X hX_herm hX_meas ha₀ a ha hs ht hq_pos hq_sum hk
    hInt hTPSD hcond θ

end ProbabilityTailBounds

end Papers.arxiv_2109_10880
