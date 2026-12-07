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

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.ExpanderWalk
public import Papers.arxiv_2109_13831.TProduct

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Wolkowicz–Styan Ky Fan Bound, Unconditional Expander Moments, and `β₀(τ)` Tail Estimates

This module formalizes the trace, operator-norm, and hyperbolic-weight tail infrastructure for
Section 4.2 of *T-product Tensor Expander Chernoff Bound* (`arXiv:2109.13831v1`):

1. **Wolkowicz–Styan (1980, Theorem 2.2) Ky Fan trace bound**:
   `matrix_kyFanSum_le_wolkowiczStyan`, `tKyFanNorm_le_wolkowiczStyan`, and
   `IsTPSD.tKyFanNorm_le_wolkowiczStyan`.
2. **Unconditional all-`τ` expander walk product and Ky Fan moment bounds**:
   deterministic unitary-phase operator-norm bound `norm_bcirc_walkExpProd_le`, all-`τ`
   trace-moment bound `expanderWalk_expectation_bcircTrace_le_all_tau`, trace-power bound
   `bcircTrace_rpow_abs_le`, `|P_τ|^{2q}` moment bound
   `expanderWalk_expectation_bcircTrace_abs_two_mul_le`, and Ky Fan `k`-norm bound
   `expanderWalk_expectation_tKyFanNorm_abs_rpow_le`.
3. **Hyperbolic weight `β₀(τ)` integrability and exponential tail estimates**:
   `pi_div_two_cosh_add_one_le`, `integrable_betaZero_expr_mul_exp`,
   `integral_betaZero_expr_mul_exp_le`, and `integral_betaZero_expr`.

## Formalization Notes

- Eqs. (177) and (1837) omit a factor of `k` in the Wolkowicz–Styan trace upper bound (writing
  `1 / (m * p)` and `(m * p - k) / (k * m * p)` instead of `(k / (m * p))` and
  `k * (m * p - k) / (m * p)`), which produces `mp + √((mp - k) mp / k)` instead of the
  corrected prefactor `k * mp + √(k * (mp - k) * mp)`.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory Filter
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

/-! ### 1. Wolkowicz–Styan (1980, Theorem 2.2) Ky Fan Trace Bound -/

section WolkowiczStyanBounds

/-- **Wolkowicz–Styan (1980, Theorem 2.2)** upper bound on the Ky Fan `k`-sum of a positive
semidefinite matrix `X` (`k ≤ Fintype.card ι`):
`kyFanSum k X ≤ (k / N) * re Tr(X) + √((k * (N - k) / N) * re Tr(X * X))`. -/
theorem matrix_kyFanSum_le_wolkowiczStyan {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι 𝕜} (hX : X.PosSemidef) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    X.toEuclideanLin.kyFanSum k ≤
      ((k : ℝ) / Fintype.card ι) * RCLike.re X.trace +
        Real.sqrt (((k : ℝ) * ((Fintype.card ι - k : ℕ) : ℝ) / Fintype.card ι) *
          RCLike.re (X * X).trace) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [LinearMap.kyFanSum_zero_right]
  set N : ℕ := Fintype.card ι
  have hN_pos : 0 < N := hk_pos.trans_le hk
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_posR.ne'
  let lam : Fin N → ℝ := hX.isHermitian.eigenvalues₀
  let s : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k
  have hs_card : s.card = k := by
    dsimp only [s]; rw [Fin.card_filter_val_lt, min_eq_right hk]
  have hky : X.toEuclideanLin.kyFanSum k = ∑ i ∈ s, lam i := by
    rw [LinearMap.kyFanSum_def]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h ↦ Fin.ext_iff.mp h)
      (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, rfl⟩)
      (fun j hj ↦ Matrix.singularValues_toEuclideanLin_of_posSemidef hX
        ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩)
  have htr : RCLike.re X.trace = ∑ i : Fin N, lam i := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    let e := Fintype.equivOfCardEq (Fintype.card_fin N)
    refine (Fintype.sum_equiv e (fun i : Fin N ↦ lam i)
      (fun j : ι ↦ RCLike.re (hX.isHermitian.eigenvalues j : 𝕜)) fun i ↦ ?_).symm
    rw [RCLike.ofReal_re, hX.isHermitian.eigenvalues_apply_equivOfCardEq]
  have htr2 : RCLike.re (X * X).trace = ∑ i : Fin N, lam i ^ 2 := by
    have hsq := Matrix.schattenNorm_two_sq X
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul X, hX.isHermitian.eq] at hsq
    rw [hsq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hX i]
  let μ : ℝ := (∑ i : Fin N, lam i) / N
  let w : Fin N → ℝ := fun i ↦ (if i ∈ s then (1 : ℝ) else 0) - (k : ℝ) / N
  have hw_sum : ∑ i : Fin N, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, hs_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hN_ne]; ring
  have hw_sq : ∑ i : Fin N, w i ^ 2 = (k : ℝ) * ((N - k : ℕ) : ℝ) / N := by
    have hpt : ∀ i : Fin N,
        w i ^ 2 = (if i ∈ s then 1 - 2 * ((k : ℝ) / N) else 0) + ((k : ℝ) / N) ^ 2 := by
      intro i; dsimp only [w]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, hs_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub hk]
    field_simp [hN_ne]; ring
  have hw_dot : ∑ i : Fin N, w i * (lam i - μ) = (∑ i ∈ s, lam i) - (k : ℝ) * μ := by
    have hpt : ∀ i : Fin N,
        w i * (lam i - μ) =
          (if i ∈ s then lam i else 0) - ((k : ℝ) / N) * lam i - μ * w i := by
      intro i; dsimp only [w]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum, hw_sum, mul_zero, sub_zero]
    have hsum_lam : ∑ i : Fin N, lam i = N * μ := by
      dsimp only [μ]; field_simp [hN_ne]
    rw [hsum_lam]; field_simp [hN_ne]
  have hlam_sq : ∑ i : Fin N, (lam i - μ) ^ 2 ≤ ∑ i : Fin N, lam i ^ 2 := by
    have hpt : ∀ i : Fin N, (lam i - μ) ^ 2 = lam i ^ 2 - 2 * μ * lam i + μ ^ 2 := by
      intro i; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_lam : ∑ i : Fin N, lam i = N * μ := by
      dsimp only [μ]; field_simp [hN_ne]
    rw [hsum_lam]
    nlinarith [mul_nonneg hN_posR.le (sq_nonneg μ)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i ↦ lam i - μ)
  rw [hw_dot, hw_sq] at hcs
  have hbound_sq : ((∑ i ∈ s, lam i) - (k : ℝ) * μ) ^ 2 ≤
      ((k : ℝ) * ((N - k : ℕ) : ℝ) / N) * RCLike.re (X * X).trace := by
    refine hcs.trans ?_
    rw [htr2]
    exact mul_le_mul_of_nonneg_left hlam_sq (by positivity)
  have hdiff := Real.le_sqrt_of_sq_le hbound_sq
  rw [hky, htr]
  have hkμ : (k : ℝ) * μ = ((k : ℝ) / N) * ∑ i : Fin N, lam i := by
    dsimp only [μ]; ring
  linarith

private lemma tKyFanNorm_eq_kyFanSum {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (C : Tensor3 m n p 𝕜) :
    tKyFanNorm k C = (bcirc C).toEuclideanLin.kyFanSum k := rfl

private lemma bcircTrace_eq_trace {m p : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜]
    (C : Tensor3 m m p 𝕜) : bcircTrace C = (bcirc C).trace := rfl

/-- Wolkowicz–Styan Ky Fan `k`-norm bound for complex T-product tensors with PSD block-circulant
matrix `bcirc X`. -/
theorem tKyFanNorm_le_wolkowiczStyan {m p k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Tensor3 m m p 𝕜} (hX : (bcirc X).PosSemidef) (hk : k ≤ m * p) :
    tKyFanNorm k X ≤
      ((k : ℝ) / (m * p : ℕ)) * RCLike.re (bcircTrace X) +
        Real.sqrt (((k : ℝ) * ((m * p - k : ℕ) : ℝ) / (m * p : ℕ)) *
          RCLike.re (bcircTrace (X ⋆ₜ X))) := by
  have hcard : Fintype.card (Fin p × Fin m) = m * p := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have h := matrix_kyFanSum_le_wolkowiczStyan hX (hcard.symm ▸ hk)
  simpa only [tKyFanNorm_eq_kyFanSum, bcircTrace_eq_trace, bcirc_tMul, hcard] using h

/-- Wolkowicz–Styan Ky Fan `k`-norm bound for real TPSD tensors (`IsTPSD X`). -/
theorem IsTPSD.tKyFanNorm_le_wolkowiczStyan {m p k : ℕ} [NeZero p]
    {X : Tensor3 m m p ℝ} (hX : IsTPSD X) (hk : k ≤ m * p) :
    tKyFanNorm k X ≤
      ((k : ℝ) / (m * p : ℕ)) * bcircTrace X +
        Real.sqrt (((k : ℝ) * ((m * p - k : ℕ) : ℝ) / (m * p : ℕ)) *
          bcircTrace (X ⋆ₜ X)) := by
  simpa only [RCLike.re_to_real] using
    Papers.arxiv_2109_13831.tKyFanNorm_le_wolkowiczStyan
      ((isTPSD_iff_bcirc_posSemidef X).mp hX) hk

end WolkowiczStyanBounds

/-! ### 2. Unconditional All-`τ` Expander Walk Moment and Ky Fan Bounds -/

section AllTauExpanderBounds

private lemma norm_bcirc_tExp_phase_le {m p : ℕ} [NeZero p] (A : Tensor3 m m p ℝ)
    (hA : IsTSymm A) {t : ℝ} (ht : 0 ≤ t) (τ : ℝ) :
    ‖bcirc (tExp (((t * (1 + Complex.I * τ) / 2 : ℂ)) • tToComplex A))‖ ≤
      Real.exp (t * tOpNorm A / 2) := by
  let B : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := bcirc (tToComplex A)
  let X : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := ((t / 2 : ℝ) : ℂ) • B
  let Y : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := (((t * τ / 2 : ℝ) : ℂ) * Complex.I) • B
  have hB_herm : Bᴴ = B := by
    have hS : (bcirc A).IsSymm := (isTSymm_iff_bcirc_isSymm A).mp hA
    ext ⟨k, i⟩ ⟨l, j⟩
    have hij := congrFun₂ hS (k, i) (l, j)
    simp only [B, Matrix.conjTranspose_apply, bcirc_tToComplex, Matrix.map_apply,
      RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal hij
  have hY_skew : Yᴴ = -Y := by
    ext a b
    have hBba : starRingEnd ℂ (B b a) = B a b := by
      simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun₂ hB_herm a b
    simp only [Y, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, hBba]
    ring
  have hcomm : Commute X Y := ((Commute.refl B).smul_left _).smul_right _
  have hsplit : ((t * (1 + Complex.I * τ) / 2 : ℂ)) • B = X + Y := by
    rw [show (t * (1 + Complex.I * τ) / 2 : ℂ) =
        ((t / 2 : ℝ) : ℂ) + ((t * τ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, add_smul]
  have hU_unit : (NormedSpace.exp Y)ᴴ * NormedSpace.exp Y = 1 := by
    rw [← Matrix.exp_conjTranspose, hY_skew,
      ← Matrix.exp_add_of_commute (-Y) Y (Commute.neg_left (Commute.refl Y)),
      neg_add_cancel, NormedSpace.exp_zero]
  have hU_norm : ‖NormedSpace.exp Y‖ ≤ 1 := by
    have hsq : ‖NormedSpace.exp Y‖ * ‖NormedSpace.exp Y‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU_unit]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (NormedSpace.exp Y)]
  have hX_norm : ‖NormedSpace.exp X‖ ≤ Real.exp (t * tOpNorm A / 2) := by
    have h1 := TauCeti.norm_exp_smul_le (𝔸 := Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)
      Matrix.l2_opNorm_one_le B ((t / 2 : ℝ) : ℂ)
    have hnormB : ‖B‖ = tOpNorm A := tOpNorm_tToComplex A
    have hnormc : ‖((t / 2 : ℝ) : ℂ)‖ = t / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine h1.trans_eq ?_
    rw [hnormB, hnormc]; congr 1; ring
  rw [bcirc_tExp, bcirc_smul]
  change ‖NormedSpace.exp (((t * (1 + Complex.I * τ) / 2 : ℂ)) • B)‖ ≤ _
  rw [hsplit, Matrix.exp_add_of_commute X Y hcomm]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hX_norm hU_norm (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _))

private lemma walkExpProd_zero {V : Type*} {m p : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (t a b : ℝ) (ω : ℕ → V) :
    walkExpProd g t a b 0 ω = tOne m p ℂ := rfl

private lemma walkExpProd_succ {V : Type*} {m p : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (t a b : ℝ) (k : ℕ) (ω : ℕ → V) :
    walkExpProd g t a b (k + 1) ω =
      tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω 0))) ⋆ₜ
        walkExpProd g t a b k (fun j ↦ ω (j + 1)) := by
  change (List.ofFn fun j : Fin (k + 1) ↦
    tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω j.1)))).foldr tMul
      (tOne m p ℂ) = _
  rw [List.ofFn_succ, List.foldr_cons]; rfl

/-- Deterministic spectral-norm bound for the walk exponential product `walkExpProd g t 1 τ κ ω`:
for `0 ≤ t`, T-symmetric `g v` with `tOpNorm (g v) ≤ r`, and all `τ : ℝ`,
`‖bcirc (walkExpProd g t 1 τ κ ω)‖ ≤ Real.exp (κ * t * r)`. -/
theorem norm_bcirc_walkExpProd_le {V : Type*} {m p : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) {r t : ℝ} (ht : 0 ≤ t) (hg_sym : ∀ v, IsTSymm (g v))
    (hg_norm : ∀ v, tOpNorm (g v) ≤ r) (τ : ℝ) (κ : ℕ) (ω : ℕ → V) :
    ‖bcirc (walkExpProd g t 1 τ κ ω)‖ ≤ Real.exp ((κ : ℝ) * t * r) := by
  induction κ generalizing ω with
  | zero =>
    rw [walkExpProd_zero, bcirc_tOne]
    simpa using (Matrix.l2_opNorm_one_le (n := Fin p × Fin m) (𝕜 := ℂ))
  | succ k ih =>
    have hr0 : 0 ≤ r := (norm_nonneg (bcirc (g (ω 0)))).trans (hg_norm (ω 0))
    have hstep : ‖bcirc (tExp (((t * (1 + Complex.I * τ) / 2 : ℂ)) •
        tToComplex (g (ω 0))))‖ ≤ Real.exp (t * r) := by
      refine (norm_bcirc_tExp_phase_le (g (ω 0)) (hg_sym (ω 0)) ht τ).trans
        (Real.exp_le_exp.mpr ?_)
      have h0 := hg_norm (ω 0)
      nlinarith [norm_nonneg (bcirc (g (ω 0)))]
    rw [walkExpProd_succ, bcirc_tMul]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul hstep (ih (fun j ↦ ω (j + 1))) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; push_cast; ring

private def extendWalkPrefix {V : Type*} {n : ℕ} (w : Fin (n + 1) → V) : ℕ → V :=
  fun j ↦ if hj : j < n + 1 then w ⟨j, hj⟩ else w 0

private lemma extendWalkPrefix_apply_lt {V : Type*} {n : ℕ} (w : Fin (n + 1) → V)
    {j : ℕ} (hj : j < n + 1) : extendWalkPrefix w j = w ⟨j, hj⟩ := by
  dsimp only [extendWalkPrefix]; split_ifs; rfl

private lemma walkExpProd_congr {V : Type*} {m p : ℕ} [NeZero p]
    (g : V → Tensor3 m m p ℝ) (t a b : ℝ) : ∀ (κ : ℕ) {ω₁ ω₂ : ℕ → V},
    (∀ j < κ, ω₁ j = ω₂ j) → walkExpProd g t a b κ ω₁ = walkExpProd g t a b κ ω₂
  | 0, _, _, _ => by rw [walkExpProd_zero, walkExpProd_zero]
  | k + 1, ω₁, ω₂, h => by
    rw [walkExpProd_succ, walkExpProd_succ, h 0 (Nat.zero_lt_succ k),
      walkExpProd_congr g t a b k fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj)]

private lemma integrable_stationaryWalkLaw_of_walkExpProd {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (t a b : ℝ) (κ : ℕ) (F : Tensor3 m m p ℂ → ℝ) :
    Integrable (fun ω : ℕ → V ↦ F (walkExpProd g t a b κ ω)) (stationaryWalkLaw G hdeg) := by
  cases κ with
  | zero =>
    simp_rw [walkExpProd_zero]; exact integrable_const _
  | succ k =>
    let Φ : (Fin (k + 1) → V) → ℝ := fun w ↦ F (walkExpProd g t a b (k + 1) (extendWalkPrefix w))
    have hfun : (fun ω : ℕ → V ↦ F (walkExpProd g t a b (k + 1) ω)) =
        fun ω ↦ Φ (fun j : Fin (k + 1) ↦ ω j.1) := by
      funext ω; dsimp only [Φ]; congr 1
      exact walkExpProd_congr g t a b (k + 1)
        fun j hj ↦ (extendWalkPrefix_apply_lt (fun i : Fin (k + 1) ↦ ω i.1) hj).symm
    rw [hfun]
    exact integrable_stationaryWalkLaw_prefix G hdeg k Φ

/-- Unconditional all-`τ` version of **Lemma 9**:
combining `ExpanderWalk.expanderWalk_expectation_bcircTrace_le` in the small-`τ` regime with the
deterministic unitary-phase bound `norm_bcirc_walkExpProd_le` for large `|τ|`, the moment bound
holds for every `τ : ℝ`. -/
theorem expanderWalk_expectation_bcircTrace_le_all_tau {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p : ℕ} [NeZero p] {lam r t : ℝ} {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (ht : 0 ≤ t) (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (τ : ℝ) (κ : ℕ) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    ∫ ω, RCLike.re (bcircTrace (walkExpProd g t 1 τ κ ω ⋆ₜ walkExpProdRev g t 1 τ κ ω))
        ∂(stationaryWalkLaw G hdeg) ≤
      (m ^ 2 * p ^ 2 : ℝ) *
        Real.exp ((κ : ℝ) * (2 * t * r * Real.sqrt (1 + τ ^ 2) + 8 / (1 - lam) +
          16 * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam))) := by
  have : Nonempty V := hG.nonempty
  dsimp only
  by_cases hcond : t * r * Real.sqrt (1 + τ ^ 2) < 1 ∧
      lam * (2 * Real.exp (t * r * Real.sqrt (1 + τ ^ 2)) - 1) ≤ 1
  · have h1 := expanderWalk_expectation_bcircTrace_le 1 τ hG hd hlam_lt ht
      hg_sym hg_norm (by simpa only [one_pow] using hcond.1)
      (by simpa only [one_pow] using hcond.2) κ
    simpa only [one_pow] using h1
  · let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    let v₀ : V := Classical.arbitrary V
    have hr0 : 0 ≤ r := (norm_nonneg (bcirc (g v₀))).trans (hg_norm v₀)
    have hlam0 : 0 ≤ lam := nonneg_of_mul_nonneg_right hG.nonneg (Nat.cast_pos.mpr hd)
    have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_lt
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + τ ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + τ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg τ])
    have hexp_le : Real.exp (2 * ((κ : ℝ) * t * r)) ≤
        Real.exp ((κ : ℝ) * (2 * t * r * Real.sqrt (1 + τ ^ 2) + 8 / (1 - lam) +
          16 * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam))) := by
      rw [show 2 * ((κ : ℝ) * t * r) = (κ : ℝ) * (2 * t * r) by ring]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg κ))
      nlinarith [mul_nonneg ht hr0,
        show 0 ≤ 8 / (1 - lam) by positivity,
        show 0 ≤ 16 * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam) by positivity]
    have hmp_le : (m * p : ℝ) ≤ (m ^ 2 * p ^ 2 : ℝ) := by
      exact_mod_cast (show m * p ≤ m ^ 2 * p ^ 2 by
        simp only [sq]; exact Nat.mul_le_mul (Nat.le_mul_self m) (Nat.le_mul_self p))
    let C : ℝ := (m * p : ℝ) * Real.exp (2 * ((κ : ℝ) * t * r))
    have hpt : ∀ ω : ℕ → V,
        RCLike.re (bcircTrace (walkExpProd g t 1 τ κ ω ⋆ₜ walkExpProdRev g t 1 τ κ ω)) ≤ C := by
      intro ω
      rw [walkExpProdRev_eq_tConjTranspose hg_sym]
      let P := walkExpProd g t 1 τ κ ω
      have hcard : (Fintype.card (Fin p × Fin m) : ℝ) = (m * p : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]; push_cast; rfl
      have htr : RCLike.re (bcircTrace (P ⋆ₜ tConjTranspose P)) ≤
          (m * p : ℝ) * ‖bcirc (P ⋆ₜ tConjTranspose P)‖ := by
        refine (RCLike.re_le_norm _).trans ?_
        simpa only [bcircTrace_eq_trace, hcard] using
          Matrix.norm_trace_le_card_mul_l2_opNorm (bcirc (P ⋆ₜ tConjTranspose P))
      have hnormP : ‖bcirc (P ⋆ₜ tConjTranspose P)‖ ≤ Real.exp (2 * ((κ : ℝ) * t * r)) := by
        rw [bcirc_tMul, bcirc_tConjTranspose]
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        rw [Matrix.l2_opNorm_conjTranspose, ← sq]
        have hP_le := norm_bcirc_walkExpProd_le g ht hg_sym hg_norm τ κ ω
        refine (pow_le_pow_left₀ (norm_nonneg _) hP_le 2).trans_eq ?_
        rw [← Real.exp_nat_mul]; push_cast; rfl
      exact htr.trans (mul_le_mul_of_nonneg_left hnormP (by positivity))
    have hint : Integrable (fun ω : ℕ → V ↦
        RCLike.re (bcircTrace (walkExpProd g t 1 τ κ ω ⋆ₜ walkExpProdRev g t 1 τ κ ω)))
        (stationaryWalkLaw G hdeg) := by
      simp_rw [walkExpProdRev_eq_tConjTranspose hg_sym]
      exact integrable_stationaryWalkLaw_of_walkExpProd hdeg g t 1 τ κ
        (fun P ↦ RCLike.re (bcircTrace (P ⋆ₜ tConjTranspose P)))
    have hint_le : ∫ ω, RCLike.re (bcircTrace
        (walkExpProd g t 1 τ κ ω ⋆ₜ walkExpProdRev g t 1 τ κ ω))
        ∂(stationaryWalkLaw G hdeg) ≤ C := by
      refine (integral_mono hint (integrable_const C) hpt).trans_eq ?_
      simp [integral_const]
    exact hint_le.trans (mul_le_mul hmp_le hexp_le (Real.exp_pos _).le (by positivity))

private lemma re_bcircTrace_tRpow_tAbs {m p : ℕ} [NeZero p] (A : Tensor3 m m p ℂ) (s : ℝ) :
    RCLike.re (bcircTrace (tRpow (tAbs A) s)) =
      ∑ i : Fin p × Fin m, (Matrix.posSemidef_abs (bcirc A)).isHermitian.eigenvalues i ^ s := by
  rw [bcircTrace_eq_trace, bcirc_tRpow, bcirc_tAbs,
    CFC.rpow_eq_cfc_real (Matrix.posSemidef_abs (bcirc A)).nonneg,
    (Matrix.posSemidef_abs (bcirc A)).isHermitian.trace_cfc, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

/-- Trace-power comparison for complex tensors: if `‖bcirc P‖ ≤ M` and `2 ≤ q`, then
`re bcircTrace(|P|^q) ≤ M^(q - 2) * re bcircTrace(P ⋆ₜ Pᴴ)`. -/
theorem bcircTrace_rpow_abs_le {m p : ℕ} [NeZero p] (P : Tensor3 m m p ℂ)
    {M q : ℝ} (hP : ‖bcirc P‖ ≤ M) (hq : 2 ≤ q) :
    RCLike.re (bcircTrace (tRpow (tAbs P) q)) ≤
      M ^ (q - 2) * RCLike.re (bcircTrace (P ⋆ₜ tConjTranspose P)) := by
  let A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := bcirc P
  let B : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := CFC.abs A
  have hB_psd : B.PosSemidef := Matrix.posSemidef_abs A
  have hM_nn : 0 ≤ M := (norm_nonneg A).trans hP
  have hB_norm : ‖B‖ ≤ M := by simpa only [B, Matrix.norm_abs] using hP
  have heig_nn : ∀ i : Fin p × Fin m, 0 ≤ hB_psd.isHermitian.eigenvalues i :=
    hB_psd.eigenvalues_nonneg
  have heig_le : ∀ i : Fin p × Fin m, hB_psd.isHermitian.eigenvalues i ≤ M := fun i ↦ by
    have hnorm := hB_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues
    have hi : ‖hB_psd.isHermitian.eigenvalues i‖ ≤ ‖hB_psd.isHermitian.eigenvalues‖ :=
      norm_le_pi_norm _ i
    rw [Real.norm_of_nonneg (heig_nn i), ← hnorm] at hi
    exact hi.trans hB_norm
  have htr_q : RCLike.re (bcircTrace (tRpow (tAbs P) q)) =
      ∑ i : Fin p × Fin m, hB_psd.isHermitian.eigenvalues i ^ q :=
    re_bcircTrace_tRpow_tAbs P q
  have htr_2 : RCLike.re (bcircTrace (P ⋆ₜ tConjTranspose P)) =
      ∑ i : Fin p × Fin m, hB_psd.isHermitian.eigenvalues i ^ 2 := by
    rw [bcircTrace_eq_trace, bcirc_tMul, bcirc_tConjTranspose]
    change RCLike.re (A * Aᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.abs_mul_self A,
      show B * B = B ^ (2 : ℝ) by
        rw [← sq, ← CFC.rpow_natCast B 2 hB_psd.nonneg]; norm_num,
      CFC.rpow_eq_cfc_real hB_psd.nonneg, hB_psd.isHermitian.trace_cfc, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [RCLike.ofReal_re, ← Real.rpow_natCast]; rfl
  rw [htr_q, htr_2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le (heig_nn i) with h0 | hpos
  · rw [← h0, Real.zero_rpow hq0.ne', sq, mul_zero, mul_zero]
  · have hsplit : hB_psd.isHermitian.eigenvalues i ^ q =
        hB_psd.isHermitian.eigenvalues i ^ (q - 2) * hB_psd.isHermitian.eigenvalues i ^ 2 := by
      rw [← Real.rpow_natCast (hB_psd.isHermitian.eigenvalues i) 2, ← Real.rpow_add hpos]
      congr 1; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (heig_nn i) (heig_le i) (sub_nonneg.mpr hq)) (sq_nonneg _)

/-- All-`τ` moment bound for `bcircTrace (|walkExpProd g t 1 τ κ ω|^{2q})` when `1 ≤ q`. -/
theorem expanderWalk_expectation_bcircTrace_abs_two_mul_le {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p : ℕ} [NeZero p] {lam r t : ℝ} {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (ht : 0 ≤ t) (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    {q : ℝ} (hq : 1 ≤ q) (τ : ℝ) (κ : ℕ) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    ∫ ω, RCLike.re (bcircTrace (tRpow (tAbs (walkExpProd g t 1 τ κ ω)) (2 * q)))
        ∂(stationaryWalkLaw G hdeg) ≤
      (m ^ 2 * p ^ 2 : ℝ) *
        Real.exp ((κ : ℝ) * (2 * q * t * r * Real.sqrt (1 + τ ^ 2) + 8 / (1 - lam) +
          16 * q * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam))) := by
  have : Nonempty V := hG.nonempty
  dsimp only
  let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
  let M : ℝ := Real.exp ((κ : ℝ) * t * r)
  have hpt : ∀ ω : ℕ → V,
      RCLike.re (bcircTrace (tRpow (tAbs (walkExpProd g t 1 τ κ ω)) (2 * q))) ≤
        M ^ (2 * q - 2) * RCLike.re (bcircTrace
          (walkExpProd g t 1 τ κ ω ⋆ₜ walkExpProdRev g t 1 τ κ ω)) := fun ω ↦ by
    rw [walkExpProdRev_eq_tConjTranspose hg_sym]
    exact bcircTrace_rpow_abs_le (walkExpProd g t 1 τ κ ω)
      (norm_bcirc_walkExpProd_le g ht hg_sym hg_norm τ κ ω) (by linarith)
  have hint_lhs : Integrable (fun ω : ℕ → V ↦
      RCLike.re (bcircTrace (tRpow (tAbs (walkExpProd g t 1 τ κ ω)) (2 * q))))
      (stationaryWalkLaw G hdeg) :=
    integrable_stationaryWalkLaw_of_walkExpProd hdeg g t 1 τ κ
      (fun P ↦ RCLike.re (bcircTrace (tRpow (tAbs P) (2 * q))))
  have hint_rhs : Integrable (fun ω : ℕ → V ↦
      RCLike.re (bcircTrace (walkExpProd g t 1 τ κ ω ⋆ₜ walkExpProdRev g t 1 τ κ ω)))
      (stationaryWalkLaw G hdeg) := by
    simp_rw [walkExpProdRev_eq_tConjTranspose hg_sym]
    exact integrable_stationaryWalkLaw_of_walkExpProd hdeg g t 1 τ κ
      (fun P ↦ RCLike.re (bcircTrace (P ⋆ₜ tConjTranspose P)))
  have hint_mono := integral_mono hint_lhs (hint_rhs.const_mul (M ^ (2 * q - 2))) hpt
  rw [integral_const_mul] at hint_mono
  have hexp_step := expanderWalk_expectation_bcircTrace_le_all_tau hG hd hlam_lt ht hg_sym
    hg_norm τ κ
  have hM_nn : 0 ≤ M ^ (2 * q - 2) := Real.rpow_nonneg (Real.exp_pos _).le _
  have hcomb := hint_mono.trans (mul_le_mul_of_nonneg_left hexp_step hM_nn)
  refine hcomb.trans ?_
  rw [mul_left_comm (M ^ (2 * q - 2)) (m ^ 2 * p ^ 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  let v₀ : V := Classical.arbitrary V
  have hr0 : 0 ≤ r := (norm_nonneg (bcirc (g v₀))).trans (hg_norm v₀)
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + τ ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + τ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg τ])
  refine sub_nonneg.mp ?_
  rw [show (κ : ℝ) * (2 * q * t * r * Real.sqrt (1 + τ ^ 2) + 8 / (1 - lam) +
      16 * q * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam)) -
      ((κ : ℝ) * t * r * (2 * q - 2) + (κ : ℝ) * (2 * t * r * Real.sqrt (1 + τ ^ 2) +
        8 / (1 - lam) + 16 * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam))) =
      (κ : ℝ) * t * r * (2 * (q - 1) * (Real.sqrt (1 + τ ^ 2) - 1) +
        16 * (q - 1) * Real.sqrt (1 + τ ^ 2) / (1 - lam)) by ring]
  have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have hs1 : 0 ≤ Real.sqrt (1 + τ ^ 2) - 1 := sub_nonneg.mpr hsqrt_ge
  positivity

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_int : Integrable Z μ)
    (hsqrt_int : Integrable (fun ω ↦ Real.sqrt (Z ω)) μ) :
    ∫ ω, Real.sqrt (Z ω) ∂μ ≤ Real.sqrt (∫ ω, Z ω ∂μ) := by
  set c : ℝ := ∫ ω, Z ω ∂μ
  have hc_nn : 0 ≤ c := integral_nonneg hZ_nn
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hZ_ae : Z =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg hZ_nn hZ_int).mp hc0.symm
    have hsqrt_ae : (fun ω ↦ Real.sqrt (Z ω)) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hZ_ae] with ω hω
      simp [hω]
    rw [integral_congr_ae hsqrt_ae, integral_zero, ← hc0, Real.sqrt_zero]
  · have h2sqrt_pos : 0 < 2 * Real.sqrt c := by positivity
    have hpt : ∀ ω : Ω, (2 * Real.sqrt c) * Real.sqrt (Z ω) ≤ c + Z ω := fun ω ↦ by
      nlinarith [sq_nonneg (Real.sqrt (Z ω) - Real.sqrt c), Real.sq_sqrt (hZ_nn ω),
        Real.sq_sqrt hc_pos.le]
    have hint := integral_mono (hsqrt_int.const_mul (2 * Real.sqrt c))
      ((integrable_const c).add hZ_int) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add (integrable_const c) hZ_int, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
    rw [show c + c = (2 * Real.sqrt c) * Real.sqrt c by nlinarith [Real.sq_sqrt hc_pos.le]] at hint
    exact le_of_mul_le_mul_left hint h2sqrt_pos

/-- All-`τ` Ky Fan `k`-norm moment bound (`1 ≤ k ≤ m * p`, `1 ≤ q`) via Wolkowicz–Styan,
Cauchy–Schwarz, Jensen, and `expanderWalk_expectation_bcircTrace_abs_two_mul_le`. -/
theorem expanderWalk_expectation_tKyFanNorm_abs_rpow_le {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p k : ℕ} [NeZero p] {lam r t : ℝ} {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (ht : 0 ≤ t) (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (hk1 : 1 ≤ k) (hk : k ≤ m * p) {q : ℝ} (hq : 1 ≤ q) (τ : ℝ) (κ : ℕ) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    ∫ ω, tKyFanNorm k (tRpow (tAbs (walkExpProd g t 1 τ κ ω)) q)
        ∂(stationaryWalkLaw G hdeg) ≤
      ((k : ℝ) * m * p + Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) * m * p)) *
        Real.exp ((κ : ℝ) * (q * t * r * Real.sqrt (1 + τ ^ 2) + 4 / (1 - lam) +
          8 * q * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam))) := by
  have : Nonempty V := hG.nonempty
  dsimp only
  let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
  have hmp_pos : 0 < m * p := le_trans hk1 hk
  have hmp_posR : (0 : ℝ) < (m * p : ℕ) := Nat.cast_pos.mpr hmp_pos
  let Z : (ℕ → V) → ℝ := fun ω ↦
    RCLike.re (bcircTrace (tRpow (tAbs (walkExpProd g t 1 τ κ ω)) (2 * q)))
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    dsimp only [Z]
    rw [re_bcircTrace_tRpow_tAbs]
    exact Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg ((Matrix.posSemidef_abs _).eigenvalues_nonneg i) _
  have hZ_int : Integrable Z (stationaryWalkLaw G hdeg) :=
    integrable_stationaryWalkLaw_of_walkExpProd hdeg g t 1 τ κ
      (fun P ↦ RCLike.re (bcircTrace (tRpow (tAbs P) (2 * q))))
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (Z ω)) (stationaryWalkLaw G hdeg) :=
    integrable_stationaryWalkLaw_of_walkExpProd hdeg g t 1 τ κ
      (fun P ↦ Real.sqrt (RCLike.re (bcircTrace (tRpow (tAbs P) (2 * q)))))
  have hky_int : Integrable (fun ω ↦ tKyFanNorm k (tRpow (tAbs (walkExpProd g t 1 τ κ ω)) q))
      (stationaryWalkLaw G hdeg) :=
    integrable_stationaryWalkLaw_of_walkExpProd hdeg g t 1 τ κ
      (fun P ↦ tKyFanNorm k (tRpow (tAbs P) q))
  let α : ℝ :=
    (k : ℝ) / Real.sqrt (m * p : ℕ) +
      Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) / (m * p : ℕ))
  have hpt : ∀ ω : ℕ → V,
      tKyFanNorm k (tRpow (tAbs (walkExpProd g t 1 τ κ ω)) q) ≤ α * Real.sqrt (Z ω) := by
    intro ω
    let A := walkExpProd g t 1 τ κ ω
    let P := tRpow (tAbs A) q
    have hP_psd : (bcirc P).PosSemidef := by
      rw [show P = tRpow (tAbs A) q from rfl, bcirc_tRpow]
      exact Matrix.posSemidef_rpow _ q
    have hws := tKyFanNorm_le_wolkowiczStyan hP_psd hk
    have hPP_eq : bcircTrace (P ⋆ₜ P) = bcircTrace (tRpow (tAbs A) (2 * q)) := by
      rw [bcircTrace_eq_trace, bcirc_tMul, bcircTrace_eq_trace,
        bcirc_tRpow, bcirc_tRpow, bcirc_tAbs]
      let B := CFC.abs (bcirc A)
      have hB : B.PosSemidef := Matrix.posSemidef_abs _
      congr 1
      change B ^ q * B ^ q = B ^ (2 * q)
      rw [← sq, ← CFC.rpow_natCast (B ^ q) 2 CFC.rpow_nonneg,
        CFC.rpow_rpow_of_exponent_nonneg B q (2 : ℕ) (by linarith) (by norm_num) hB.nonneg]
      congr 1; norm_num; ring
    have hcs_tr : RCLike.re (bcircTrace P) ≤ Real.sqrt (m * p : ℕ) * Real.sqrt (Z ω) := by
      let B := CFC.abs (bcirc A)
      have hB : B.PosSemidef := Matrix.posSemidef_abs _
      have htr1 : RCLike.re (bcircTrace P) =
          ∑ i : Fin p × Fin m, hB.isHermitian.eigenvalues i ^ q :=
        re_bcircTrace_tRpow_tAbs A q
      have htr2 : Z ω = ∑ i : Fin p × Fin m, (hB.isHermitian.eigenvalues i ^ q) ^ 2 := by
        dsimp only [Z]
        rw [re_bcircTrace_tRpow_tAbs]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hB.eigenvalues_nonneg i), mul_comm q _]
        rfl
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin p × Fin m ↦ (1 : ℝ))
        (fun i ↦ hB.isHermitian.eigenvalues i ^ q)
      have hcard : ∑ _ : Fin p × Fin m, (1 : ℝ) ^ 2 = ((m * p : ℕ) : ℝ) := by
        simp [Nat.mul_comm p m]
      rw [hcard, ← htr2] at hcs
      simp_rw [one_mul] at hcs
      rw [← htr1] at hcs
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    have hcoeff1 : ((k : ℝ) / (m * p : ℕ)) * RCLike.re (bcircTrace P) ≤
        ((k : ℝ) / Real.sqrt (m * p : ℕ)) * Real.sqrt (Z ω) := by
      refine (mul_le_mul_of_nonneg_left hcs_tr (by positivity)).trans_eq ?_
      have hsqrt_ne : Real.sqrt (m * p : ℕ) ≠ 0 := (Real.sqrt_pos.mpr hmp_posR).ne'
      have hmp_sq : ((m * p : ℕ) : ℝ) = Real.sqrt (m * p : ℕ) * Real.sqrt (m * p : ℕ) :=
        (Real.mul_self_sqrt hmp_posR.le).symm
      have hmul : ((k : ℝ) / (m * p : ℕ)) * Real.sqrt (m * p : ℕ) =
          (k : ℝ) / Real.sqrt (m * p : ℕ) := by
        conv_lhs => arg 1; arg 2; rw [hmp_sq]
        field_simp [hsqrt_ne]
      rw [← mul_assoc, hmul]
    have hcoeff2 :
        Real.sqrt (((k : ℝ) * ((m * p - k : ℕ) : ℝ) / (m * p : ℕ)) *
            RCLike.re (bcircTrace (P ⋆ₜ P))) =
          Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) / (m * p : ℕ)) * Real.sqrt (Z ω) := by
      rw [hPP_eq]; exact Real.sqrt_mul (by positivity) _
    exact hws.trans ((add_le_add hcoeff1 hcoeff2.le).trans_eq (by dsimp only [α]; ring))
  have hint1 : ∫ ω, tKyFanNorm k (tRpow (tAbs (walkExpProd g t 1 τ κ ω)) q)
      ∂(stationaryWalkLaw G hdeg) ≤ α * Real.sqrt (∫ ω, Z ω ∂(stationaryWalkLaw G hdeg)) := by
    refine (integral_mono hky_int (hsqrt_int.const_mul α) hpt).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_sqrt_le_sqrt_integral _ hZ_nn hZ_int hsqrt_int) (by positivity)
  let E : ℝ := (κ : ℝ) * (q * t * r * Real.sqrt (1 + τ ^ 2) + 4 / (1 - lam) +
    8 * q * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam))
  have hZ_bound : Real.sqrt (∫ ω, Z ω ∂(stationaryWalkLaw G hdeg)) ≤
      (m * p : ℕ) * Real.exp E := by
    have h2 := expanderWalk_expectation_bcircTrace_abs_two_mul_le hG hd hlam_lt ht hg_sym
      hg_norm hq τ κ
    have hrhs_sq : (m ^ 2 * p ^ 2 : ℝ) *
        Real.exp ((κ : ℝ) * (2 * q * t * r * Real.sqrt (1 + τ ^ 2) + 8 / (1 - lam) +
          16 * q * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam))) =
        (((m * p : ℕ) : ℝ) * Real.exp E) ^ 2 := by
      have hexp2 : Real.exp ((κ : ℝ) * (2 * q * t * r * Real.sqrt (1 + τ ^ 2) + 8 / (1 - lam) +
          16 * q * t * r * Real.sqrt (1 + τ ^ 2) / (1 - lam))) =
          Real.exp E * Real.exp E := by
        rw [← Real.exp_add]; congr 1; dsimp only [E]; ring
      rw [hexp2, Nat.cast_mul]; ring
    rw [hrhs_sq] at h2
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))
  refine (hint1.trans (mul_le_mul_of_nonneg_left hZ_bound (by positivity))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hsqrt_ne : Real.sqrt (m * p : ℕ) ≠ 0 := (Real.sqrt_pos.mpr hmp_posR).ne'
  have hmp_sq : ((m * p : ℕ) : ℝ) = Real.sqrt (m * p : ℕ) * Real.sqrt (m * p : ℕ) :=
    (Real.mul_self_sqrt hmp_posR.le).symm
  have hterm1 : ((k : ℝ) / Real.sqrt (m * p : ℕ)) * (m * p : ℕ) ≤ (k : ℝ) * m * p := by
    have heq : ((k : ℝ) / Real.sqrt (m * p : ℕ)) * (m * p : ℕ) =
        (k : ℝ) * Real.sqrt (m * p : ℕ) := by
      conv_lhs => arg 2; rw [hmp_sq]
      field_simp [hsqrt_ne]
    have hle_mp : Real.sqrt (m * p : ℕ) ≤ (m * p : ℕ) := by
      refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
      rw [sq]
      exact_mod_cast Nat.le_mul_self (m * p)
    rw [heq, show (k : ℝ) * m * p = (k : ℝ) * ((m * p : ℕ) : ℝ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left hle_mp (Nat.cast_nonneg k)
  have hterm2 :
      Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) / (m * p : ℕ)) * (m * p : ℕ) =
        Real.sqrt ((k : ℝ) * ((m * p - k : ℕ) : ℝ) * m * p) := by
    conv_lhs => arg 2; rw [← Real.sqrt_sq hmp_posR.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [Nat.cast_mul]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hmp_pos)).ne'
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hmp_pos)).ne'
    field_simp [hm_ne, hp_ne]
  dsimp only [α]
  rw [add_mul, hterm2]
  exact add_le_add hterm1 le_rfl

end AllTauExpanderBounds

/-! ### 3. Exponential Tail and Normalization Bounds for `β₀(τ)` -/

section BetaZeroEstimates

/-- Pointwise exponential decay bound for the hyperbolic weight
`π / (2 * (cosh (π * τ) + 1)) ≤ π * exp (-π * |τ|)`. -/
theorem pi_div_two_cosh_add_one_le (τ : ℝ) :
    Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)) ≤ Real.pi * Real.exp (-(Real.pi * |τ|)) := by
  have h1 : Real.exp (Real.pi * |τ|) ≤ 2 * (Real.cosh (Real.pi * τ) + 1) := by
    rw [← Real.cosh_abs (Real.pi * τ), abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |τ|))]
  calc Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1))
      ≤ Real.pi / Real.exp (Real.pi * |τ|) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (Real.exp_pos _) h1
    _ = Real.pi * Real.exp (-(Real.pi * |τ|)) := by rw [div_eq_mul_inv, Real.exp_neg]

private lemma betaZero_expr_mul_exp_le {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (τ : ℝ) :
    Real.exp (a * Real.sqrt (1 + τ ^ 2)) * (Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1))) ≤
      (Real.pi * Real.exp b) * Real.exp (-((Real.pi - b) * |τ|)) := by
  have hsqrt_le : Real.sqrt (1 + τ ^ 2) ≤ 1 + |τ| := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + |τ|)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs τ, abs_nonneg τ])
  have hexp_le : Real.exp (a * Real.sqrt (1 + τ ^ 2)) ≤ Real.exp (b * (1 + |τ|)) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsqrt_le hb))
  calc Real.exp (a * Real.sqrt (1 + τ ^ 2)) * (Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)))
      ≤ Real.exp (b * (1 + |τ|)) * (Real.pi * Real.exp (-(Real.pi * |τ|))) :=
        mul_le_mul hexp_le (pi_div_two_cosh_add_one_le τ)
          (div_nonneg Real.pi_pos.le (by linarith [Real.cosh_pos (Real.pi * τ)]))
          (Real.exp_pos _).le
    _ = (Real.pi * Real.exp b) * Real.exp (-((Real.pi - b) * |τ|)) := by
        rw [mul_left_comm, ← Real.exp_add,
          show b * (1 + |τ|) + -(Real.pi * |τ|) = b + -((Real.pi - b) * |τ|) by ring,
          Real.exp_add]
        ring

/-- Integrability of `exp (a * √(1 + τ²)) * (π / (2 * (cosh (π * τ) + 1)))` for all `a < π`. -/
theorem integrable_betaZero_expr_mul_exp {a : ℝ} (ha : a < Real.pi) :
    Integrable (fun τ : ℝ ↦
      Real.exp (a * Real.sqrt (1 + τ ^ 2)) * (Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)))) := by
  let b : ℝ := max a 0
  have hb_lt : b < Real.pi := max_lt ha Real.pi_pos
  have hdom : Integrable (fun τ : ℝ ↦
      (Real.pi * Real.exp b) * Real.exp (-((Real.pi - b) * |τ|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr hb_lt)).const_mul _
  have hcont : Continuous (fun τ : ℝ ↦
      Real.exp (a * Real.sqrt (1 + τ ^ 2)) * (Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)))) := by
    refine (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.add (continuous_pow 2)).sqrt))).mul
      (continuous_const.div (continuous_const.mul
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const))
        fun τ ↦ by linarith [Real.cosh_pos (Real.pi * τ)])
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg Real.pi_pos.le (by linarith [Real.cosh_pos (Real.pi * τ)])))]
  exact betaZero_expr_mul_exp_le (le_max_left a 0) (le_max_right a 0) τ

/-- Exponential tail integral bound for `0 ≤ a < π`:
`∫ τ, exp (a * √(1 + τ²)) * (π / (2 * (cosh (π * τ) + 1))) ≤ exp a * (2 * π / (π - a))`. -/
theorem integral_betaZero_expr_mul_exp_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < Real.pi) :
    ∫ τ : ℝ,
        Real.exp (a * Real.sqrt (1 + τ ^ 2)) * (Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1))) ≤
      Real.exp a * (2 * Real.pi / (Real.pi - a)) := by
  have hdom : Integrable (fun τ : ℝ ↦
      (Real.pi * Real.exp a) * Real.exp (-((Real.pi - a) * |τ|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr ha)).const_mul _
  refine (integral_mono (integrable_betaZero_expr_mul_exp ha) hdom
    fun τ ↦ betaZero_expr_mul_exp_le le_rfl ha0 τ).trans_eq ?_
  rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs (sub_pos.mpr ha)]
  ring

/-- Normalization of the hyperbolic weight: `∫ τ, π / (2 * (cosh (π * τ) + 1)) = 1`. -/
theorem integral_betaZero_expr :
    ∫ τ : ℝ, Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)) = 1 := by
  let F : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * Real.tanh (Real.pi * τ / 2)
  let f' : ℝ → ℝ := fun τ ↦ Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1))
  have hderiv : ∀ τ : ℝ, HasDerivAt F (f' τ) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x / 2) (Real.pi / 2) τ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul Real.pi).div_const 2
    have hcomp := (Real.hasDerivAt_tanh (Real.pi * τ / 2)).comp τ hlin
    refine (hcomp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hcosh_double : Real.cosh (Real.pi * τ) + 1 = 2 * Real.cosh (Real.pi * τ / 2) ^ 2 := by
      have hadd := Real.cosh_add (Real.pi * τ / 2) (Real.pi * τ / 2)
      rw [show Real.pi * τ / 2 + Real.pi * τ / 2 = Real.pi * τ by ring, ← sq, ← sq] at hadd
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * τ / 2)]
    have hne : Real.cosh (Real.pi * τ / 2) ≠ 0 := (Real.cosh_pos _).ne'
    dsimp only [f']
    rw [hcosh_double]
    field_simp [hne]
  have hint : Integrable f' := by
    simpa only [f', zero_mul, Real.exp_zero, one_mul] using
      integrable_betaZero_expr_mul_exp Real.pi_pos
  have hlin_top : Tendsto (fun τ : ℝ ↦ Real.pi * τ / 2) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (half_pos Real.pi_pos) tendsto_id).congr
      fun τ ↦ by simp only [id_eq]; ring
  have hlin_bot : Tendsto (fun τ : ℝ ↦ Real.pi * τ / 2) atBot atBot :=
    (Filter.Tendsto.const_mul_atBot (half_pos Real.pi_pos) tendsto_id).congr
      fun τ ↦ by simp only [id_eq]; ring
  have htop : Tendsto F atTop (nhds ((1 / 2 : ℝ) * 1)) :=
    tendsto_const_nhds.mul (Real.tendsto_tanh_atTop.comp hlin_top)
  have hbot : Tendsto F atBot (nhds ((1 / 2 : ℝ) * (-1))) :=
    tendsto_const_nhds.mul (Real.tendsto_tanh_atBot.comp hlin_bot)
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  exact hftc.trans (by norm_num)

end BetaZeroEstimates

end Papers.arxiv_2109_13831
