module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Multi-User Continuous-Aperture MIMO", arXiv:2111.08630
   (v1), https://arxiv.org/abs/2111.08630, DOI: https://doi.org/10.1109/JSAC.2023.3288244.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_08630.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# WMMSE Sum-Rate Equivalence, Alternating Updates, and Multi-User MIMO Benchmarks

This module formalizes the weighted minimum mean-square error (WMMSE) reformulation of the
downlink multi-user continuous-aperture MIMO (CAP-MIMO) sum-rate maximization problem, the
closed-form optimal updates for the auxiliary weights and polarization combiners, the continuous
pattern subproblem objective, and the multi-user benchmark schemes (matched-filtering pattern
scaling, discrete patch-antenna fully-digital MIMO subspace reduction, and the interference-free
sum-rate upper bound).

## Main declarations

* `Papers.arxiv_2111_08630.userMSE`, `expected_decoding_sq_err_eq_userMSE`,
  `userMSE_eq_quadratic`, `userMSE_pos`: decoded symbol mean-square error, stochastic second-moment
  expectation identity, Hermitian quadratic representation, and strict positivity for `σ ≠ 0`.
* `Papers.arxiv_2111_08630.wmmseObjective`, `optimalWeight`,
  `wmmseObjective_le_optimalWeight`, `wmmseObjective_eq_optimalWeight_iff`,
  `wmmseObjective_optimalWeight`: augmented WMMSE objective and global optimality of `ρ_k = E_k⁻¹`.
* `Papers.arxiv_2111_08630.subproblemP2Objective`, `optimalCombiner`,
  `userMSE_eq_min_add_quad`, `userMSE_optimalCombiner_le`,
  `subproblemP2Objective_le_optimalCombiner`, `wmmseObjective_le_optimalCombiner`: combiner
  quadratic subproblem, completing-the-square identity, and global optimality of the MMSE combiner
  `ψ_k = A_k⁻¹ β_k`.
* `Papers.arxiv_2111_08630.userMSE_optimalCombiner_eq_inv_one_add_sinr`,
  `userRate_eq_neg_logb_userMSE_optimalCombiner`, `wmmseObjective_le_sumRate`,
  `wmmseObjective_optimal_eq_sumRate`, `isGreatest_wmmseObjective_eq_sumRate`: Sherman–Morrison
  MMSE–SINR identity and exact equivalence between the augmented WMMSE problem and sum-rate
  maximization under standard Lean axioms.
* `Papers.arxiv_2111_08630.patternSubproblemTerm`,
  `userMSE_eq_one_add_patternSubproblemTerm`,
  `wmmseObjective_sub_eq_neg_sum_patternSubproblemTerm`: continuous pattern functional subproblem
  term and exact monotonic correspondence with the augmented WMMSE objective.
* `Papers.arxiv_2111_08630.matchedFilterPattern`, `transmitPower_matchedFilterPattern`,
  `patchPattern`, `patchChannel`, `transmitPower_patchPattern`, `effectiveChannel_patchPattern`,
  `userRate_le_interferenceFree`, `sumRate_le_interferenceFree`: matched-filtering benchmark,
  discrete patch-antenna MIMO subspace reduction, and interference-free sum-rate upper bound.

## Source correspondence

* `arXiv:2111.08630v3`, Section IV-A, Lemma 5,
  auxiliary weight update, combiner subproblem, and continuous pattern subproblem.
* `arXiv:2111.08630v3`, Section IV-B, monotonic alternating updates in the
  convergence chain.
* `arXiv:2111.08630v3`, Section V-A, matched-filtering baseline, patch-antenna
  fully-digital MIMO reduction, and
  interference-free sum-rate upper bound.
-/

namespace Papers.arxiv_2111_08630

open MeasureTheory Complex Matrix
open scoped ComplexConjugate ENNReal ComplexOrder

public section

/-! ### Decoded Symbol MSE, Expectation Identity, and Quadratic Form -/

/-- Decoded symbol mean-square error `E_k = |1 - ψ_kᴴ α_k|² + ∑_{j ≠ k} |ψ_kᴴ α_{k,j}|² + σ² ‖ψ_k‖²`
at user `k` for polarization combiner `ψ_k ∈ ℂ³`. -/
noncomputable def userMSE {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K) : ℝ :=
  ‖(1 : ℂ) - inner ℂ ψk (desiredChannel μ G θ k)‖ ^ 2 +
    (∑ j ∈ Finset.univ.erase k, ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2) +
    σ ^ 2 * ‖ψk‖ ^ 2

lemma userMSE_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K) :
    userMSE μ σ G θ ψk k =
      ‖(1 : ℂ) - inner ℂ ψk (desiredChannel μ G θ k)‖ ^ 2 +
        (∑ j ∈ Finset.univ.erase k, ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2) +
        σ ^ 2 * ‖ψk‖ ^ 2 := by rfl

private lemma norm_one_sub_sq_eq (z : ℂ) :
    ‖(1 : ℂ) - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private lemma conj_mul_self_eq_norm_sq (z : ℂ) :
    conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [_root_.mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_integral_ofReal {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (f : Ω → ℝ) : ∫ ω, (f ω : ℂ) ∂ℙ = ((∫ ω, f ω ∂ℙ : ℝ) : ℂ) := by
  simpa using (integral_ofReal (𝕜 := ℂ) (μ := ℙ) (f := f))

private lemma expand_add_conj_mul (s z : ℂ) :
    conj (s + z) * (s + z) =
      conj s * s + conj s * z + conj z * s + conj z * z := by
  simp only [map_add]
  ring

private lemma integrable_add_fun {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {f g : Ω → ℂ} (hf : Integrable f ℙ) (hg : Integrable g ℙ) :
    Integrable (fun ω ↦ f ω + g ω) ℙ := by
  convert hf.add hg using 1

private lemma integrable_conj_mul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 ℙ) (hg : MemLp g 2 ℙ) :
    Integrable (fun ω ↦ conj (f ω) * g ω) ℙ := by
  have hfc : MemLp (fun ω ↦ conj (f ω)) 2 ℙ :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf
  exact hfc.integrable_mul hg

/-- If `n_k` is square-integrable with isotropic second moment
`𝔼[n_{k,p} conj(n_{k,q})] = σ² δ_{pq}`, then the combined noise variance `𝔼[|ψ_kᴴ n_k|²]` equals
`σ² ‖ψ_k‖²`. -/
theorem integral_norm_inner_sq_of_isotropic_cov {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) {σ : ℝ} {nk : Ω → FieldVec} (ψk : FieldVec)
    (hn_lp : MemLp nk 2 ℙ)
    (hn_cov : ∀ p q : Fin 3,
      ∫ ω, nk ω p * conj (nk ω q) ∂ℙ = if p = q then ((σ ^ 2 : ℝ) : ℂ) else 0) :
    (∫ ω, ‖inner ℂ ψk (nk ω)‖ ^ 2 ∂ℙ) = σ ^ 2 * ‖ψk‖ ^ 2 := by
  have hcoord : ∀ p : Fin 3, MemLp (fun ω ↦ nk ω p) 2 ℙ := fun p ↦
    (EuclideanSpace.proj (𝕜 := ℂ) p).comp_memLp' hn_lp
  have hcast : (((∫ ω, ‖inner ℂ ψk (nk ω)‖ ^ 2 ∂ℙ : ℝ) : ℂ)) =
      (((σ ^ 2 * ‖ψk‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← complex_integral_ofReal ℙ]
    have hfun : (fun ω ↦ ((‖inner ℂ ψk (nk ω)‖ ^ 2 : ℝ) : ℂ)) =
        fun ω ↦ ∑ p : Fin 3, ∑ q : Fin 3,
          (conj (ψk p) * ψk q) * (nk ω p * conj (nk ω q)) := by
      funext ω
      rw [← conj_mul_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [hfun, integral_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun q _ ↦
        ((integrable_conj_mul_of_memLp (hcoord q) (hcoord p)).congr
          (Filter.Eventually.of_forall fun ω ↦ _root_.mul_comm _ _)).const_mul _]
    have hsum : (∑ p : Fin 3, ∫ ω, ∑ q : Fin 3,
        (conj (ψk p) * ψk q) * (nk ω p * conj (nk ω q)) ∂ℙ) =
        ∑ p : Fin 3, ((σ ^ 2 : ℝ) : ℂ) * (conj (ψk p) * ψk p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum _ fun q _ ↦
        ((integrable_conj_mul_of_memLp (hcoord q) (hcoord p)).congr
          (Filter.Eventually.of_forall fun ω ↦ _root_.mul_comm _ _)).const_mul _]
      have hinner : ∀ q : Fin 3,
          ∫ ω, (conj (ψk p) * ψk q) * (nk ω p * conj (nk ω q)) ∂ℙ =
            (conj (ψk p) * ψk q) * (if p = q then ((σ ^ 2 : ℝ) : ℂ) else 0) := by
        intro q
        rw [integral_const_mul, hn_cov p q]
      simp_rw [hinner]
      simp [_root_.mul_comm]
    rw [hsum, ← Finset.mul_sum]
    have hnorm : ((‖ψk‖ ^ 2 : ℝ) : ℂ) = ∑ p : Fin 3, conj (ψk p) * ψk p := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [conj_mul_self_eq_norm_sq]
    rw [Complex.ofReal_mul, hnorm]
  exact Complex.ofReal_injective hcast

/-- Stochastic expectation identity `𝔼[|ψ_kᴴ y_k - x_k|²] = userMSE μ σ G θ ψ_k k` for unit-power
mutually uncorrelated transmit symbols `X` orthogonal to receiver noise `noise`. -/
theorem expected_decoding_sq_err_eq_userMSE {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K)
    (X : Ω → Fin K → ℂ) (noise : Ω → Fin K → FieldVec)
    (hX_lp : ∀ j : Fin K, MemLp (fun ω ↦ X ω j) 2 ℙ)
    (hX_cov : ∀ j j' : Fin K, ∫ ω, conj (X ω j) * X ω j' ∂ℙ = if j = j' then 1 else 0)
    (hn_lp : MemLp (fun ω ↦ noise ω k) 2 ℙ)
    (hXn_orth : ∀ j : Fin K, ∫ ω, conj (X ω j) * inner ℂ ψk (noise ω k) ∂ℙ = 0)
    (hn_var : ∫ ω, ‖inner ℂ ψk (noise ω k)‖ ^ 2 ∂ℙ = σ ^ 2 * ‖ψk‖ ^ 2)
    (hint : ∀ j : Fin K, Integrable (fun s ↦ matAct (G k s) (θ j s)) μ) :
    (∫ ω, ‖inner ℂ ψk (receivedSignal μ G θ (X ω) (noise ω) k) - X ω k‖ ^ 2 ∂ℙ) =
      userMSE μ σ G θ ψk k := by
  let Z : Ω → ℂ := fun ω ↦ inner ℂ ψk (noise ω k)
  have hZ_lp : MemLp Z 2 ℙ := (innerSL ℂ ψk).comp_memLp' hn_lp
  let c : Fin K → ℂ := fun j ↦
    if j = k then inner ℂ ψk (desiredChannel μ G θ k) - 1
    else inner ℂ ψk (effectiveChannel μ G θ k j)
  have herr : ∀ ω : Ω,
      inner ℂ ψk (receivedSignal μ G θ (X ω) (noise ω) k) - X ω k =
        (∑ j : Fin K, c j * X ω j) + Z ω := by
    intro ω
    rw [receivedSignal_eq_desired_add_interference μ G θ (X ω) (noise ω) k hint,
      inner_add_right, inner_add_right, inner_smul_right, inner_sum,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ c j * X ω j) (Finset.mem_univ k)]
    simp only [c, ↓reduceIte, Z]
    have herase : (∑ j ∈ Finset.univ.erase k, inner ℂ ψk (X ω j • effectiveChannel μ G θ k j)) =
        ∑ j ∈ Finset.univ.erase k,
          (if j = k then inner ℂ ψk (desiredChannel μ G θ k) - 1
           else inner ℂ ψk (effectiveChannel μ G θ k j)) * X ω j :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [Finset.ne_of_mem_erase hj, inner_smul_right, _root_.mul_comm]
    rw [herase]; ring
  have hZX_orth : ∀ j : Fin K, ∫ ω, conj (Z ω) * X ω j ∂ℙ = 0 := fun j ↦ by
    have h1 : (fun ω ↦ conj (Z ω) * X ω j) = fun ω ↦ conj (conj (X ω j) * Z ω) := by
      funext ω; simp [_root_.mul_comm]
    rw [h1, integral_conj, hXn_orth j, map_zero]
  have hZZ_int : Integrable (fun ω ↦ conj (Z ω) * Z ω) ℙ :=
    integrable_conj_mul_of_memLp hZ_lp hZ_lp
  have hZZ_val : ∫ ω, conj (Z ω) * Z ω ∂ℙ = ((σ ^ 2 * ‖ψk‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (fun ω ↦ conj (Z ω) * Z ω) = fun ω ↦ ((‖Z ω‖ ^ 2 : ℝ) : ℂ) :=
      funext fun ω ↦ conj_mul_self_eq_norm_sq (Z ω)
    rw [h1, complex_integral_ofReal ℙ, hn_var]
  have hcast :
      (((∫ ω, ‖inner ℂ ψk (receivedSignal μ G θ (X ω) (noise ω) k) - X ω k‖ ^ 2 ∂ℙ : ℝ) : ℂ)) =
        ((userMSE μ σ G θ ψk k : ℝ) : ℂ) := by
    rw [← complex_integral_ofReal ℙ]
    have hpt : (fun ω ↦
        ((‖inner ℂ ψk (receivedSignal μ G θ (X ω) (noise ω) k) - X ω k‖ ^ 2 : ℝ) : ℂ)) =
        fun ω ↦
          (∑ j : Fin K, ∑ j' : Fin K, (conj (c j) * c j') * (conj (X ω j) * X ω j')) +
            (∑ j : Fin K, conj (c j) * (conj (X ω j) * Z ω)) +
            (∑ j : Fin K, c j * (conj (Z ω) * X ω j)) + conj (Z ω) * Z ω := by
      funext ω
      rw [herr ω, ← conj_mul_self_eq_norm_sq, expand_add_conj_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl
      · rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j' _ ↦ by simp only [map_mul]; ring
      · simp only [map_sum, map_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint1 : Integrable (fun ω ↦ ∑ j : Fin K, ∑ j' : Fin K,
        (conj (c j) * c j') * (conj (X ω j) * X ω j')) ℙ :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun j' _ ↦
        (integrable_conj_mul_of_memLp (hX_lp j) (hX_lp j')).const_mul _
    have hint2 : Integrable (fun ω ↦ ∑ j : Fin K, conj (c j) * (conj (X ω j) * Z ω)) ℙ :=
      integrable_finsetSum _ fun j _ ↦
        (integrable_conj_mul_of_memLp (hX_lp j) hZ_lp).const_mul _
    have hint3 : Integrable (fun ω ↦ ∑ j : Fin K, c j * (conj (Z ω) * X ω j)) ℙ :=
      integrable_finsetSum _ fun j _ ↦
        (integrable_conj_mul_of_memLp hZ_lp (hX_lp j)).const_mul _
    have hint12 := integrable_add_fun hint1 hint2
    rw [hpt, integral_add (integrable_add_fun hint12 hint3) hZZ_int,
      integral_add hint12 hint3, integral_add hint1 hint2, hZZ_val]
    have hval2 : (∫ ω, ∑ j : Fin K, conj (c j) * (conj (X ω j) * Z ω) ∂ℙ) = 0 := by
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_conj_mul_of_memLp (hX_lp j) hZ_lp).const_mul _]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hXn_orth j, mul_zero]
    have hval3 : (∫ ω, ∑ j : Fin K, c j * (conj (Z ω) * X ω j) ∂ℙ) = 0 := by
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_conj_mul_of_memLp hZ_lp (hX_lp j)).const_mul _]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hZX_orth j, mul_zero]
    have hval1 : (∫ ω, ∑ j : Fin K, ∑ j' : Fin K,
        (conj (c j) * c j') * (conj (X ω j) * X ω j') ∂ℙ) =
        ∑ j : Fin K, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun j' _ ↦
        (integrable_conj_mul_of_memLp (hX_lp j) (hX_lp j')).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun j' _ ↦
        (integrable_conj_mul_of_memLp (hX_lp j) (hX_lp j')).const_mul _]
      have hterm : ∀ j' : Fin K,
          ∫ ω, (conj (c j) * c j') * (conj (X ω j) * X ω j') ∂ℙ =
            (conj (c j) * c j') * (if j = j' then 1 else 0) := fun j' ↦ by
        rw [integral_const_mul, hX_cov j j']
      simp_rw [hterm]; simp [conj_mul_self_eq_norm_sq]
    rw [hval1, hval2, hval3, add_zero, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hck : ‖c k‖ ^ 2 = ‖(1 : ℂ) - inner ℂ ψk (desiredChannel μ G θ k)‖ ^ 2 := by
      simp only [c, ↓reduceIte]; rw [norm_sub_rev]
    have hcj : (∑ j ∈ Finset.univ.erase k, ((‖c j‖ ^ 2 : ℝ) : ℂ)) =
        ∑ j ∈ Finset.univ.erase k,
          ((‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [c, Finset.ne_of_mem_erase hj]
    rw [hck, hcj, userMSE_def]; push_cast; ring
  exact Complex.ofReal_injective hcast

private lemma sum_matAct {ι : Type*} (s : Finset ι) (M : ι → ChannelMat) (v : FieldVec) :
    matAct (∑ i ∈ s, M i) v = ∑ i ∈ s, matAct (M i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, matAct_add_left, ih, Finset.sum_insert ha]

/-- Quadratic-form representation of `userMSE` in terms of the total received covariance `A_k` and
desired channel vector `α_k`: `E_k = 1 + Re(ψ_kᴴ A_k ψ_k) - 2 Re(ψ_kᴴ α_k)`. -/
theorem userMSE_eq_quadratic {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K) :
    userMSE μ σ G θ ψk k =
      1 + (inner ℂ ψk (matAct (totalCovariance μ σ G θ k) ψk)).re -
        2 * (inner ℂ ψk (desiredChannel μ G θ k)).re := by
  have hquad :
      (inner ℂ ψk (matAct (totalCovariance μ σ G θ k) ψk)).re =
        (∑ j : Fin K, ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2) +
          σ ^ 2 * ‖ψk‖ ^ 2 := by
    rw [totalCovariance_def, matAct_add_left, sum_matAct, matAct_smul_left, matAct_one,
      inner_add_right, inner_sum, inner_smul_right, Complex.add_re]
    have h1 : (∑ j : Fin K, inner ℂ ψk (matAct
        (outerMat (effectiveChannel μ G θ k j) (effectiveChannel μ G θ k j)) ψk)).re =
        ∑ j : Fin K, ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [matAct_outerMat, inner_smul_right, ← inner_conj_symm (effectiveChannel μ G θ k j) ψk,
        conj_mul_self_eq_norm_sq, Complex.ofReal_re]
    have h2 : ((((σ ^ 2 : ℝ) : ℂ) * inner ℂ ψk ψk)).re = σ ^ 2 * ‖ψk‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [h1, h2]
  rw [userMSE_def, norm_one_sub_sq_eq, hquad, desiredChannel_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2) (Finset.mem_univ k)
  linarith

/-- For nonzero noise level `σ ≠ 0`, the decoded symbol MSE `userMSE` is strictly positive for
every combiner `ψ_k ∈ ℂ³`. -/
theorem userMSE_pos {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K) :
    0 < userMSE μ σ G θ ψk k := by
  rw [userMSE_def]
  by_cases hψ : ψk = 0
  · subst hψ
    simp
  · have h1 : 0 ≤ ‖(1 : ℂ) - inner ℂ ψk (desiredChannel μ G θ k)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 < σ ^ 2 * ‖ψk‖ ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hσ) (pow_pos (norm_pos_iff.mpr hψ) 2)
    linarith

/-! ### Augmented WMMSE Objective and Optimal Auxiliary Weight Update -/

/-- Augmented WMMSE sum-rate objective
`R_sum'(ρ, ψ, θ) = ∑_k log₂ ρ_k - (1 / ln 2) ∑_k ρ_k E_k + K / ln 2`. -/
noncomputable def wmmseObjective {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (θ : Fin K → Space3 → FieldVec) : ℝ :=
  (∑ k : Fin K, Real.logb 2 (ρ k)) -
    (1 / Real.log 2) * (∑ k : Fin K, ρ k * userMSE μ σ G θ (ψ k) k) +
    (K : ℝ) / Real.log 2

lemma wmmseObjective_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ =
      (∑ k : Fin K, Real.logb 2 (ρ k)) -
        (1 / Real.log 2) * (∑ k : Fin K, ρ k * userMSE μ σ G θ (ψ k) k) +
        (K : ℝ) / Real.log 2 := by rfl

/-- Closed-form optimal auxiliary weight `ρ_k^opt = E_k⁻¹` for fixed combiners `ψ` and patterns
`θ`. -/
noncomputable def optimalWeight {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψ : Fin K → FieldVec) (k : Fin K) : ℝ :=
  (userMSE μ σ G θ (ψ k) k)⁻¹

lemma optimalWeight_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψ : Fin K → FieldVec) :
    optimalWeight μ σ G θ ψ = fun k ↦ (userMSE μ σ G θ (ψ k) k)⁻¹ := by rfl

@[simp]
lemma optimalWeight_apply {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψ : Fin K → FieldVec) (k : Fin K) :
    optimalWeight μ σ G θ ψ k = (userMSE μ σ G θ (ψ k) k)⁻¹ := by rfl

/-- For `σ ≠ 0`, every optimal auxiliary weight `optimalWeight` is strictly positive. -/
theorem optimalWeight_pos {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψ : Fin K → FieldVec) (k : Fin K) :
    0 < optimalWeight μ σ G θ ψ k :=
  inv_pos.mpr (userMSE_pos μ hσ G θ (ψ k) k)

/-- Evaluating `wmmseObjective` at `ρ = optimalWeight μ σ G θ ψ` yields `- ∑_k log₂ E_k`. -/
theorem wmmseObjective_optimalWeight {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψ : Fin K → FieldVec) :
    wmmseObjective μ σ G (optimalWeight μ σ G θ ψ) ψ θ =
      - ∑ k : Fin K, Real.logb 2 (userMSE μ σ G θ (ψ k) k) := by
  rw [wmmseObjective_def]
  have hprod : (∑ k : Fin K, optimalWeight μ σ G θ ψ k * userMSE μ σ G θ (ψ k) k) = (K : ℝ) := by
    have h1 : ∀ k : Fin K, optimalWeight μ σ G θ ψ k * userMSE μ σ G θ (ψ k) k = 1 := fun k ↦
      inv_mul_cancel₀ (userMSE_pos μ hσ G θ (ψ k) k).ne'
    simp_rw [h1]
    simp
  have hlog : (∑ k : Fin K, Real.logb 2 (optimalWeight μ σ G θ ψ k)) =
      - ∑ k : Fin K, Real.logb 2 (userMSE μ σ G θ (ψ k) k) := by
    simp [optimalWeight_apply, Real.logb_inv, Finset.sum_neg_distrib]
  rw [hprod, hlog]
  ring

private lemma wmmseObjective_sub_optimalWeight {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ - wmmseObjective μ σ G (optimalWeight μ σ G θ ψ) ψ θ =
      (1 / Real.log 2) * ∑ k : Fin K,
        (Real.log (ρ k * userMSE μ σ G θ (ψ k) k) -
          (ρ k * userMSE μ σ G θ (ψ k) k - 1)) := by
  rw [wmmseObjective_optimalWeight μ hσ G θ ψ, wmmseObjective_def]
  have hcard : (∑ _k : Fin K, (1 : ℝ)) = (K : ℝ) := by simp
  have hlog : (1 / Real.log 2) * ∑ k : Fin K, Real.log (ρ k * userMSE μ σ G θ (ψ k) k) =
      (∑ k : Fin K, Real.logb 2 (ρ k)) +
        (∑ k : Fin K, Real.logb 2 (userMSE μ σ G θ (ψ k) k)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hEk : 0 < userMSE μ σ G θ (ψ k) k := userMSE_pos μ hσ G θ (ψ k) k
    rw [Real.logb, Real.logb, Real.log_mul (hρ k).ne' hEk.ne']
    ring
  have hlin : ∑ k : Fin K,
      (Real.log (ρ k * userMSE μ σ G θ (ψ k) k) - (ρ k * userMSE μ σ G θ (ψ k) k - 1)) =
      (∑ k : Fin K, Real.log (ρ k * userMSE μ σ G θ (ψ k) k)) -
        (∑ k : Fin K, ρ k * userMSE μ σ G θ (ψ k) k) + (K : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcard]
    ring
  rw [hlin, mul_add, mul_sub, hlog]
  ring

/-- For fixed `(ψ, θ)` and `σ ≠ 0`, `optimalWeight` globally maximizes `wmmseObjective` over all
positive weight vectors `ρ ∈ ℝ₊^K` (monotonicity of the `ρ`-update). -/
theorem wmmseObjective_le_optimalWeight {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ ≤ wmmseObjective μ σ G (optimalWeight μ σ G θ ψ) ψ θ := by
  have hdiff := wmmseObjective_sub_optimalWeight μ hσ G hρ ψ θ
  have hlog2 : 0 ≤ 1 / Real.log 2 := div_nonneg zero_le_one (Real.log_pos one_lt_two).le
  have hsum : ∑ k : Fin K,
      (Real.log (ρ k * userMSE μ σ G θ (ψ k) k) - (ρ k * userMSE μ σ G θ (ψ k) k - 1)) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have ht : 0 < ρ k * userMSE μ σ G θ (ψ k) k :=
      mul_pos (hρ k) (userMSE_pos μ hσ G θ (ψ k) k)
    linarith [Real.log_le_sub_one_of_pos ht]
  have hprod : (1 / Real.log 2) * ∑ k : Fin K,
      (Real.log (ρ k * userMSE μ σ G θ (ψ k) k) -
        (ρ k * userMSE μ σ G θ (ψ k) k - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlog2 hsum
  linarith

/-- For `σ ≠ 0` and `∀ k, 0 < ρ k`, `wmmseObjective` attains its `ρ`-maximum if and only if
`ρ = optimalWeight μ σ G θ ψ`. -/
theorem wmmseObjective_eq_optimalWeight_iff {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ = wmmseObjective μ σ G (optimalWeight μ σ G θ ψ) ψ θ ↔
      ρ = optimalWeight μ σ G θ ψ := by
  constructor
  · intro heq
    have hdiff := wmmseObjective_sub_optimalWeight μ hσ G hρ ψ θ
    rw [heq, sub_self] at hdiff
    have hlog2 : (1 / Real.log 2 : ℝ) ≠ 0 :=
      div_ne_zero one_ne_zero (Real.log_pos one_lt_two).ne'
    have hsum0 : ∑ k : Fin K,
        (Real.log (ρ k * userMSE μ σ G θ (ψ k) k) -
          (ρ k * userMSE μ σ G θ (ψ k) k - 1)) = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left hlog2
    have hterm_nonpos : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        Real.log (ρ k * userMSE μ σ G θ (ψ k) k) -
          (ρ k * userMSE μ σ G θ (ψ k) k - 1) ≤ 0 := by
      intro k _
      have ht : 0 < ρ k * userMSE μ σ G θ (ψ k) k :=
        mul_pos (hρ k) (userMSE_pos μ hσ G θ (ψ k) k)
      linarith [Real.log_le_sub_one_of_pos ht]
    have hall := (Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos).mp hsum0
    funext k
    have hk := hall k (Finset.mem_univ k)
    have hEk : 0 < userMSE μ σ G θ (ψ k) k := userMSE_pos μ hσ G θ (ψ k) k
    have ht : 0 < ρ k * userMSE μ σ G θ (ψ k) k := mul_pos (hρ k) hEk
    have ht1 : ρ k * userMSE μ σ G θ (ψ k) k = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos ht hne]
    rw [optimalWeight_apply]
    exact eq_inv_of_mul_eq_one_left ht1
  · rintro rfl
    rfl

/-! ### Combiner Quadratic Subproblem and Optimal MMSE Combiner -/

/-- Combiner quadratic subproblem objective
`- ∑_k ρ_k Re(ψ_kᴴ A_k ψ_k) + 2 ∑_k ρ_k Re(ψ_kᴴ β_k)` for fixed `(ρ, θ)`. -/
noncomputable def subproblemP2Objective {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ρ : Fin K → ℝ)
    (θ : Fin K → Space3 → FieldVec) (ψ : Fin K → FieldVec) : ℝ :=
  -(∑ k : Fin K, ρ k * (inner ℂ (ψ k) (matAct (totalCovariance μ σ G θ k) (ψ k))).re) +
    2 * (∑ k : Fin K, ρ k * (inner ℂ (ψ k) (desiredChannel μ G θ k)).re)

lemma subproblemP2Objective_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ρ : Fin K → ℝ)
    (θ : Fin K → Space3 → FieldVec) (ψ : Fin K → FieldVec) :
    subproblemP2Objective μ σ G ρ θ ψ =
      -(∑ k : Fin K, ρ k * (inner ℂ (ψ k) (matAct (totalCovariance μ σ G θ k) (ψ k))).re) +
        2 * (∑ k : Fin K, ρ k * (inner ℂ (ψ k) (desiredChannel μ G θ k)).re) := by rfl

/-- Decomposition of `wmmseObjective` isolating `subproblemP2Objective` up to terms independent of
the combiner `ψ`. -/
theorem wmmseObjective_eq_subproblemP2 {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ =
      (∑ k : Fin K, Real.logb 2 (ρ k)) + ((K : ℝ) - ∑ k : Fin K, ρ k) / Real.log 2 +
        (1 / Real.log 2) * subproblemP2Objective μ σ G ρ θ ψ := by
  rw [wmmseObjective_def, subproblemP2Objective_def]
  have hsum : (∑ k : Fin K, ρ k * userMSE μ σ G θ (ψ k) k) =
      (∑ k : Fin K, ρ k) +
        (∑ k : Fin K, ρ k * (inner ℂ (ψ k) (matAct (totalCovariance μ σ G θ k) (ψ k))).re) -
        2 * (∑ k : Fin K, ρ k * (inner ℂ (ψ k) (desiredChannel μ G θ k)).re) := by
    have hterm : ∀ k : Fin K, ρ k * userMSE μ σ G θ (ψ k) k =
        ρ k + ρ k * (inner ℂ (ψ k) (matAct (totalCovariance μ σ G θ k) (ψ k))).re -
          2 * (ρ k * (inner ℂ (ψ k) (desiredChannel μ G θ k)).re) := by
      intro k
      rw [userMSE_eq_quadratic]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring

/-- Closed-form MMSE polarization combiner `ψ_k^opt = A_k⁻¹ β_k` at user `k`. -/
noncomputable def optimalCombiner {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (k : Fin K) : FieldVec :=
  matAct (totalCovariance μ σ G θ k)⁻¹ (desiredChannel μ G θ k)

lemma optimalCombiner_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) :
    optimalCombiner μ σ G θ =
      fun k ↦ matAct (totalCovariance μ σ G θ k)⁻¹ (desiredChannel μ G θ k) := by rfl

@[simp]
lemma optimalCombiner_apply {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    optimalCombiner μ σ G θ k =
      matAct (totalCovariance μ σ G θ k)⁻¹ (desiredChannel μ G θ k) := by rfl

private lemma inner_matAct_symm_re {M : ChannelMat} (hM : M.IsHermitian) (u v : FieldVec) :
    (inner ℂ v (matAct M u)).re = (inner ℂ u (matAct M v)).re := by
  rw [inner_matAct_adj, hM.eq, ← inner_conj_symm, Complex.conj_re]

private lemma inner_matAct_self_im_eq_zero {M : ChannelMat} (hM : M.IsHermitian) (u : FieldVec) :
    (inner ℂ u (matAct M u)).im = 0 := by
  have h : conj (inner ℂ u (matAct M u)) = inner ℂ u (matAct M u) := by
    rw [inner_conj_symm]
    nth_rw 1 [← hM.eq]
    rw [← inner_matAct_adj]
  exact Complex.conj_eq_iff_im.mp h

private lemma inner_matAct_nonneg_of_posSemidef {M : ChannelMat} (hM : M.PosSemidef)
    (u : FieldVec) :
    0 ≤ (inner ℂ u (matAct M u)).re := by
  rw [inner_matAct_right]
  exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg u.ofLp)).1

private lemma inner_matAct_pos_of_posDef {M : ChannelMat} (hM : M.PosDef) {u : FieldVec}
    (hu : u ≠ 0) :
    0 < (inner ℂ u (matAct M u)).re := by
  have hu' : u.ofLp ≠ 0 := fun h0 ↦ hu ((WithLp.ofLp_eq_zero 2).mp h0)
  rw [inner_matAct_right]
  exact (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hu')).1

private lemma matAct_mul_inv_self {M : ChannelMat} (hM : M.PosDef) (u : FieldVec) :
    matAct M (matAct M⁻¹ u) = u := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← matAct_mul, Matrix.mul_nonsing_inv _ hdet, matAct_one]

private lemma matAct_inv_mul_self {M : ChannelMat} (hM : M.PosDef) (u : FieldVec) :
    matAct M⁻¹ (matAct M u) = u := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← matAct_mul, Matrix.nonsing_inv_mul _ hdet, matAct_one]

/-- Completing-the-square identity decomposing `userMSE` around `optimalCombiner`:
`E_k(ψ_k) = (1 - Re(α_kᴴ ψ_k^opt)) + Re((ψ_k - ψ_k^opt)ᴴ A_k (ψ_k - ψ_k^opt))`. -/
theorem userMSE_eq_min_add_quad {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K) :
    userMSE μ σ G θ ψk k =
      (1 - (inner ℂ (desiredChannel μ G θ k) (optimalCombiner μ σ G θ k)).re) +
        (inner ℂ (ψk - optimalCombiner μ σ G θ k)
          (matAct (totalCovariance μ σ G θ k) (ψk - optimalCombiner μ σ G θ k))).re := by
  let Ak := totalCovariance μ σ G θ k
  let αk := desiredChannel μ G θ k
  let ψopt := optimalCombiner μ σ G θ k
  have hA : Ak.PosDef := posDef_totalCovariance μ hσ G θ k
  have hAψ : matAct Ak ψopt = αk := matAct_mul_inv_self hA αk
  have hexp : (inner ℂ (ψk - ψopt) (matAct Ak (ψk - ψopt))).re =
      (inner ℂ ψk (matAct Ak ψk)).re - 2 * (inner ℂ ψk αk).re + (inner ℂ αk ψopt).re := by
    have hlin : matAct Ak (ψk - ψopt) = matAct Ak ψk - matAct Ak ψopt := by
      simp_rw [matAct_def]
      exact map_sub Ak.toEuclideanLin ψk ψopt
    rw [hlin, inner_sub_left, inner_sub_right, inner_sub_right, hAψ]
    simp only [Complex.sub_re]
    have hsymm : (inner ℂ ψopt (matAct Ak ψk)).re = (inner ℂ ψk αk).re := by
      rw [inner_matAct_symm_re hA.isHermitian, hAψ]
    have hre : (inner ℂ ψopt αk).re = (inner ℂ αk ψopt).re := by
      rw [← inner_conj_symm αk ψopt, Complex.conj_re]
    linarith
  rw [userMSE_eq_quadratic]
  change 1 + (inner ℂ ψk (matAct Ak ψk)).re - 2 * (inner ℂ ψk αk).re =
    (1 - (inner ℂ αk ψopt).re) + (inner ℂ (ψk - ψopt) (matAct Ak (ψk - ψopt))).re
  linarith [hexp]

/-- Minimum MSE value `E_k(ψ_k^opt) = 1 - Re(α_kᴴ ψ_k^opt)` achieved by `optimalCombiner`. -/
theorem userMSE_optimalCombiner {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    userMSE μ σ G θ (optimalCombiner μ σ G θ k) k =
      1 - (inner ℂ (desiredChannel μ G θ k) (optimalCombiner μ σ G θ k)).re := by
  rw [userMSE_eq_min_add_quad μ hσ G θ (optimalCombiner μ σ G θ k) k]
  simp

/-- For `σ ≠ 0`, `optimalCombiner` globally minimizes `userMSE` over all `ψ_k ∈ ℂ³`. -/
theorem userMSE_optimalCombiner_le {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K) :
    userMSE μ σ G θ (optimalCombiner μ σ G θ k) k ≤ userMSE μ σ G θ ψk k := by
  rw [userMSE_optimalCombiner μ hσ G θ k, userMSE_eq_min_add_quad μ hσ G θ ψk k]
  have hnonneg := inner_matAct_nonneg_of_posSemidef
    (posDef_totalCovariance μ hσ G θ k).posSemidef (ψk - optimalCombiner μ σ G θ k)
  linarith

/-- For `σ ≠ 0`, `userMSE` equals its minimum value if and only if `ψ_k = optimalCombiner`. -/
theorem userMSE_eq_optimalCombiner_iff {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K) :
    userMSE μ σ G θ ψk k = userMSE μ σ G θ (optimalCombiner μ σ G θ k) k ↔
      ψk = optimalCombiner μ σ G θ k := by
  constructor
  · intro heq
    rw [userMSE_eq_min_add_quad μ hσ G θ ψk k, userMSE_optimalCombiner μ hσ G θ k] at heq
    have hq0 : (inner ℂ (ψk - optimalCombiner μ σ G θ k)
        (matAct (totalCovariance μ σ G θ k) (ψk - optimalCombiner μ σ G θ k))).re = 0 := by
      linarith
    by_contra hne
    have hsub : ψk - optimalCombiner μ σ G θ k ≠ 0 := sub_ne_zero.mpr hne
    have hpos := inner_matAct_pos_of_posDef (posDef_totalCovariance μ hσ G θ k) hsub
    linarith
  · rintro rfl
    rfl

private lemma subproblemP2Objective_eq_sum_one_sub_userMSE {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ρ : Fin K → ℝ)
    (θ : Fin K → Space3 → FieldVec) (ψ : Fin K → FieldVec) :
    subproblemP2Objective μ σ G ρ θ ψ =
      ∑ k : Fin K, ρ k * (1 - userMSE μ σ G θ (ψ k) k) := by
  rw [subproblemP2Objective_def]
  have hterm : ∀ k : Fin K, ρ k * (1 - userMSE μ σ G θ (ψ k) k) =
      -(ρ k * (inner ℂ (ψ k) (matAct (totalCovariance μ σ G θ k) (ψ k))).re) +
        2 * (ρ k * (inner ℂ (ψ k) (desiredChannel μ G θ k)).re) := by
    intro k
    rw [userMSE_eq_quadratic]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- For `σ ≠ 0` and positive weights `∀ k, 0 < ρ k`, `optimalCombiner` globally maximizes
`subproblemP2Objective`. -/
theorem subproblemP2Objective_le_optimalCombiner {K : ℕ} (μ : Measure Space3) {σ : ℝ}
    (hσ : σ ≠ 0) (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ}
    (hρ : ∀ k : Fin K, 0 < ρ k) (θ : Fin K → Space3 → FieldVec)
    (ψ : Fin K → FieldVec) :
    subproblemP2Objective μ σ G ρ θ ψ ≤
      subproblemP2Objective μ σ G ρ θ (optimalCombiner μ σ G θ) := by
  rw [subproblemP2Objective_eq_sum_one_sub_userMSE,
    subproblemP2Objective_eq_sum_one_sub_userMSE]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hρ k).le
  linarith [userMSE_optimalCombiner_le μ hσ G θ (ψ k) k]

/-- For `σ ≠ 0` and `∀ k, 0 < ρ k`, `subproblemP2Objective` attains its maximum if and only if
`ψ = optimalCombiner μ σ G θ`. -/
theorem subproblemP2Objective_eq_optimalCombiner_iff {K : ℕ} (μ : Measure Space3) {σ : ℝ}
    (hσ : σ ≠ 0) (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ}
    (hρ : ∀ k : Fin K, 0 < ρ k) (θ : Fin K → Space3 → FieldVec)
    (ψ : Fin K → FieldVec) :
    subproblemP2Objective μ σ G ρ θ ψ =
        subproblemP2Objective μ σ G ρ θ (optimalCombiner μ σ G θ) ↔
      ψ = optimalCombiner μ σ G θ := by
  constructor
  · intro heq
    rw [subproblemP2Objective_eq_sum_one_sub_userMSE,
      subproblemP2Objective_eq_sum_one_sub_userMSE] at heq
    have hsum0 : ∑ k : Fin K,
        ρ k * (userMSE μ σ G θ (ψ k) k -
          userMSE μ σ G θ (optimalCombiner μ σ G θ k) k) = 0 := by
      have hsub := sub_eq_zero.mpr heq.symm
      rw [← Finset.sum_sub_distrib] at hsub
      convert hsub using 2 with k
      ring
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ ρ k * (userMSE μ σ G θ (ψ k) k -
          userMSE μ σ G θ (optimalCombiner μ σ G θ k) k) := by
      intro k _
      exact mul_nonneg (hρ k).le (sub_nonneg.mpr (userMSE_optimalCombiner_le μ hσ G θ (ψ k) k))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    funext k
    have hk := (mul_eq_zero.mp (hall k (Finset.mem_univ k))).resolve_left (hρ k).ne'
    exact (userMSE_eq_optimalCombiner_iff μ hσ G θ (ψ k) k).mp (sub_eq_zero.mp hk)
  · rintro rfl
    rfl

/-- Monotonicity of the combiner update on `wmmseObjective`: for `σ ≠ 0` and `∀ k, 0 < ρ k`,
updating `ψ` to `optimalCombiner μ σ G θ` never decreases `wmmseObjective`. -/
theorem wmmseObjective_le_optimalCombiner {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ ≤ wmmseObjective μ σ G ρ (optimalCombiner μ σ G θ) θ := by
  rw [wmmseObjective_eq_subproblemP2 μ σ G ρ ψ θ,
    wmmseObjective_eq_subproblemP2 μ σ G ρ (optimalCombiner μ σ G θ) θ]
  have hlog2 : 0 ≤ 1 / Real.log 2 := div_nonneg zero_le_one (Real.log_pos one_lt_two).le
  have hp2 := subproblemP2Objective_le_optimalCombiner μ hσ G hρ θ ψ
  linarith [mul_le_mul_of_nonneg_left hp2 hlog2]

/-- Equality characterization for the combiner update on `wmmseObjective` when `∀ k, 0 < ρ k`. -/
theorem wmmseObjective_eq_optimalCombiner_iff {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ = wmmseObjective μ σ G ρ (optimalCombiner μ σ G θ) θ ↔
      ψ = optimalCombiner μ σ G θ := by
  rw [wmmseObjective_eq_subproblemP2 μ σ G ρ ψ θ,
    wmmseObjective_eq_subproblemP2 μ σ G ρ (optimalCombiner μ σ G θ) θ]
  have hlog2 : (1 / Real.log 2 : ℝ) ≠ 0 :=
    div_ne_zero one_ne_zero (Real.log_pos one_lt_two).ne'
  constructor
  · intro heq
    have hp2 : subproblemP2Objective μ σ G ρ θ ψ =
        subproblemP2Objective μ σ G ρ θ (optimalCombiner μ σ G θ) :=
      mul_left_cancel₀ hlog2 (by linarith)
    exact (subproblemP2Objective_eq_optimalCombiner_iff μ hσ G hρ θ ψ).mp hp2
  · rintro rfl
    rfl

/-! ### Sherman–Morrison MMSE–SINR Identity and WMMSE Sum-Rate Equivalence -/

/-- Sherman–Morrison relation expressing the MMSE combiner `A_k⁻¹ α_k` as a positive scalar
multiple `(1 + α_kᴴ J_k⁻¹ α_k)⁻¹ J_k⁻¹ α_k` of the whitened desired channel. -/
theorem optimalCombiner_eq_smul_inv_interference {K : ℕ} (μ : Measure Space3) {σ : ℝ}
    (hσ : σ ≠ 0) (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (k : Fin K) :
    optimalCombiner μ σ G θ k =
      (((1 + (inner ℂ (desiredChannel μ G θ k)
        (matAct (interferenceCovariance μ σ G θ k)⁻¹
          (desiredChannel μ G θ k))).re : ℝ) : ℂ)⁻¹) •
        matAct (interferenceCovariance μ σ G θ k)⁻¹ (desiredChannel μ G θ k) := by
  let αk := desiredChannel μ G θ k
  let Jk := interferenceCovariance μ σ G θ k
  let Ak := totalCovariance μ σ G θ k
  have hJ : Jk.PosDef := posDef_interferenceCovariance μ hσ G θ k
  have hA : Ak.PosDef := posDef_totalCovariance μ hσ G θ k
  have hJinv : Jk⁻¹.PosDef := hJ.inv
  have him : (inner ℂ αk (matAct Jk⁻¹ αk)).im = 0 :=
    inner_matAct_self_im_eq_zero hJinv.isHermitian αk
  have hre_nonneg : 0 ≤ (inner ℂ αk (matAct Jk⁻¹ αk)).re :=
    inner_matAct_nonneg_of_posSemidef hJinv.posSemidef αk
  have hc_eq : inner ℂ αk (matAct Jk⁻¹ αk) = ((inner ℂ αk (matAct Jk⁻¹ αk)).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hden_pos : 0 < 1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re := by linarith
  have hden_ne : (((1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  let w : FieldVec := (((1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re : ℝ) : ℂ)⁻¹) • matAct Jk⁻¹ αk
  have hAw : matAct Ak w = αk := by
    have hAJ : matAct Ak (matAct Jk⁻¹ αk) =
        (((1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re : ℝ) : ℂ)) • αk := by
      calc matAct Ak (matAct Jk⁻¹ αk)
          = matAct Jk (matAct Jk⁻¹ αk) + matAct (outerMat αk αk) (matAct Jk⁻¹ αk) := by
            rw [show Ak = Jk + outerMat αk αk from totalCovariance_eq_add_desired μ σ G θ k,
              matAct_add_left]
        _ = (1 : ℂ) • αk + (inner ℂ αk (matAct Jk⁻¹ αk)) • αk := by
            rw [matAct_mul_inv_self hJ αk, matAct_outerMat, one_smul]
        _ = (((1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re : ℝ) : ℂ)) • αk := by
            rw [← add_smul]
            nth_rw 1 [hc_eq]
            rw [Complex.ofReal_add, Complex.ofReal_one]
    simp only [w, matAct_smul_right, hAJ, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
  calc optimalCombiner μ σ G θ k
      = matAct Ak⁻¹ (matAct Ak w) := by rw [optimalCombiner_apply, hAw]
    _ = w := matAct_inv_mul_self hA w

/-- Minimum MSE identity `E_k(ψ_k^opt) = (1 + α_kᴴ J_k⁻¹ α_k)⁻¹` relating the MMSE error to user
`k`'s post-whitening SINR. -/
theorem userMSE_optimalCombiner_eq_inv_one_add_sinr {K : ℕ} (μ : Measure Space3) {σ : ℝ}
    (hσ : σ ≠ 0) (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (k : Fin K) :
    userMSE μ σ G θ (optimalCombiner μ σ G θ k) k =
      (1 + (inner ℂ (desiredChannel μ G θ k)
        (matAct (interferenceCovariance μ σ G θ k)⁻¹ (desiredChannel μ G θ k))).re)⁻¹ := by
  let αk := desiredChannel μ G θ k
  let Jk := interferenceCovariance μ σ G θ k
  have hJinv : Jk⁻¹.PosDef := (posDef_interferenceCovariance μ hσ G θ k).inv
  have hsinr_nonneg : 0 ≤ (inner ℂ αk (matAct Jk⁻¹ αk)).re :=
    inner_matAct_nonneg_of_posSemidef hJinv.posSemidef αk
  have hden_pos : 0 < 1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re := by linarith
  rw [userMSE_optimalCombiner μ hσ G θ k, optimalCombiner_eq_smul_inv_interference μ hσ G θ k,
    inner_smul_right]
  change 1 - ((((1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re : ℝ) : ℂ)⁻¹ *
      inner ℂ αk (matAct Jk⁻¹ αk))).re =
    (1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re)⁻¹
  have hre : ((((1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re : ℝ) : ℂ)⁻¹ *
      inner ℂ αk (matAct Jk⁻¹ αk))).re =
      (1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re)⁻¹ * (inner ℂ αk (matAct Jk⁻¹ αk)).re := by
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  field_simp [hden_pos.ne']
  ring

/-- Scalar SINR expression `R_k = log₂(1 + Re(α_kᴴ J_k⁻¹ α_k))` for user `k`'s achievable rate. -/
theorem userRate_eq_logb_one_add_sinr {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    userRate μ σ G θ k =
      Real.logb 2 (1 + (inner ℂ (desiredChannel μ G θ k)
        (matAct (interferenceCovariance μ σ G θ k)⁻¹ (desiredChannel μ G θ k))).re) := by
  let αk := desiredChannel μ G θ k
  let Jk := interferenceCovariance μ σ G θ k
  have hJinv : Jk⁻¹.PosDef := (posDef_interferenceCovariance μ hσ G θ k).inv
  have him : (inner ℂ αk (matAct Jk⁻¹ αk)).im = 0 :=
    inner_matAct_self_im_eq_zero hJinv.isHermitian αk
  have hnonneg : 0 ≤ (inner ℂ αk (matAct Jk⁻¹ αk)).re :=
    inner_matAct_nonneg_of_posSemidef hJinv.posSemidef αk
  have hc : (1 : ℂ) + inner ℂ αk (matAct Jk⁻¹ αk) =
      ((1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [userRate_def, det_one_add_outerMat_mul]
  change Real.logb 2 ‖(1 : ℂ) + inner ℂ αk (matAct Jk⁻¹ αk)‖ =
    Real.logb 2 (1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re)
  rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- Rate–MMSE identity `R_k = - log₂ E_k(ψ_k^opt)` at user `k`. -/
theorem userRate_eq_neg_logb_userMSE_optimalCombiner {K : ℕ} (μ : Measure Space3) {σ : ℝ}
    (hσ : σ ≠ 0) (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (k : Fin K) :
    userRate μ σ G θ k = - Real.logb 2 (userMSE μ σ G θ (optimalCombiner μ σ G θ k) k) := by
  rw [userMSE_optimalCombiner_eq_inv_one_add_sinr μ hσ G θ k, Real.logb_inv, neg_neg,
    userRate_eq_logb_one_add_sinr μ hσ G θ k]

/-- Evaluating `wmmseObjective` at the optimal MMSE combiner and optimal weight recovers `sumRate`
identically for every pattern profile `θ`. -/
theorem wmmseObjective_optimal_eq_sumRate {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G
        (optimalWeight μ σ G θ (optimalCombiner μ σ G θ))
        (optimalCombiner μ σ G θ) θ =
      sumRate μ σ G θ := by
  rw [wmmseObjective_optimalWeight μ hσ G θ (optimalCombiner μ σ G θ), sumRate_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userRate_eq_neg_logb_userMSE_optimalCombiner μ hσ G θ k]

/-- Global upper bound `wmmseObjective μ σ G ρ ψ θ ≤ sumRate μ σ G θ` for all positive weights `ρ`
and arbitrary combiners `ψ`. -/
theorem wmmseObjective_le_sumRate {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ ≤ sumRate μ σ G θ := by
  calc wmmseObjective μ σ G ρ ψ θ
      ≤ wmmseObjective μ σ G (optimalWeight μ σ G θ ψ) ψ θ :=
        wmmseObjective_le_optimalWeight μ hσ G hρ ψ θ
    _ = - ∑ k : Fin K, Real.logb 2 (userMSE μ σ G θ (ψ k) k) :=
        wmmseObjective_optimalWeight μ hσ G θ ψ
    _ ≤ sumRate μ σ G θ := by
        rw [sumRate_def, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [userRate_eq_neg_logb_userMSE_optimalCombiner μ hσ G θ k, neg_le_neg_iff]
        exact Real.logb_le_logb_of_le one_lt_two
          (userMSE_pos μ hσ G θ (optimalCombiner μ σ G θ k) k)
          (userMSE_optimalCombiner_le μ hσ G θ (ψ k) k)

/-- Equality `wmmseObjective μ σ G ρ ψ θ = sumRate μ σ G θ` holds if and only if both `ψ` and `ρ`
match the optimal MMSE combiner and weight for `θ`. -/
theorem wmmseObjective_eq_sumRate_iff {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) (θ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ = sumRate μ σ G θ ↔
      ψ = optimalCombiner μ σ G θ ∧
        ρ = optimalWeight μ σ G θ (optimalCombiner μ σ G θ) := by
  constructor
  · intro heq
    have hle1 := wmmseObjective_le_optimalCombiner μ hσ G hρ ψ θ
    have hle2 := wmmseObjective_le_sumRate μ hσ G hρ (optimalCombiner μ σ G θ) θ
    have heq_comb : wmmseObjective μ σ G ρ ψ θ =
        wmmseObjective μ σ G ρ (optimalCombiner μ σ G θ) θ := by linarith
    have hψ : ψ = optimalCombiner μ σ G θ :=
      (wmmseObjective_eq_optimalCombiner_iff μ hσ G hρ ψ θ).mp heq_comb
    subst hψ
    have heq_rho : wmmseObjective μ σ G ρ (optimalCombiner μ σ G θ) θ =
        wmmseObjective μ σ G
          (optimalWeight μ σ G θ (optimalCombiner μ σ G θ))
          (optimalCombiner μ σ G θ) θ := by
      rw [wmmseObjective_optimal_eq_sumRate μ hσ G θ]
      exact heq
    exact ⟨rfl, (wmmseObjective_eq_optimalWeight_iff μ hσ G hρ _ θ).mp heq_rho⟩
  · rintro ⟨rfl, rfl⟩
    exact wmmseObjective_optimal_eq_sumRate μ hσ G θ

/-- Fiberwise WMMSE variational characterization: for every pattern profile `θ` and `σ ≠ 0`,
`sumRate μ σ G θ` is the greatest value of `wmmseObjective μ σ G ρ ψ θ` over `ρ > 0` and `ψ`. -/
theorem isGreatest_wmmseObjective_fiber {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) :
    IsGreatest
      {v : ℝ | ∃ (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec),
        (∀ k : Fin K, 0 < ρ k) ∧ wmmseObjective μ σ G ρ ψ θ = v}
      (sumRate μ σ G θ) := by
  refine ⟨⟨optimalWeight μ σ G θ (optimalCombiner μ σ G θ), optimalCombiner μ σ G θ,
    fun k ↦ optimalWeight_pos μ hσ G θ _ k, wmmseObjective_optimal_eq_sumRate μ hσ G θ⟩, ?_⟩
  rintro v ⟨ρ, ψ, hρ, rfl⟩
  exact wmmseObjective_le_sumRate μ hσ G hρ ψ θ

/-- Equivalent problem reformulation between the augmented WMMSE maximization problem and the
original power-constrained sum-rate maximization problem: both problems share identical maximum
objective values. -/
theorem isGreatest_wmmseObjective_eq_sumRate {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (P_T : ℝ) (G : Fin K → Space3 → ChannelMat) (v_max : ℝ) :
    IsGreatest
        {v : ℝ | ∃ (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec) (θ : Fin K → Space3 → FieldVec),
          (∀ k : Fin K, 0 < ρ k) ∧ IsPowerFeasible μ P_T θ ∧
            wmmseObjective μ σ G ρ ψ θ = v}
        v_max ↔
      IsGreatest
        {v : ℝ | ∃ θ : Fin K → Space3 → FieldVec,
          IsPowerFeasible μ P_T θ ∧ sumRate μ σ G θ = v}
        v_max := by
  constructor
  · rintro ⟨⟨ρ₀, ψ₀, θ₀, hρ₀, hfeas₀, rfl⟩, hub⟩
    have hopt₀ : wmmseObjective μ σ G ρ₀ ψ₀ θ₀ = sumRate μ σ G θ₀ := by
      apply le_antisymm (wmmseObjective_le_sumRate μ hσ G hρ₀ ψ₀ θ₀)
      exact hub ⟨optimalWeight μ σ G θ₀ (optimalCombiner μ σ G θ₀),
        optimalCombiner μ σ G θ₀, θ₀, fun k ↦ optimalWeight_pos μ hσ G θ₀ _ k, hfeas₀,
        wmmseObjective_optimal_eq_sumRate μ hσ G θ₀⟩
    refine ⟨⟨θ₀, hfeas₀, hopt₀.symm⟩, ?_⟩
    rintro v ⟨θ, hfeas, rfl⟩
    rw [hopt₀]
    exact hopt₀ ▸ hub ⟨optimalWeight μ σ G θ (optimalCombiner μ σ G θ),
      optimalCombiner μ σ G θ, θ, fun k ↦ optimalWeight_pos μ hσ G θ _ k, hfeas,
      wmmseObjective_optimal_eq_sumRate μ hσ G θ⟩
  · rintro ⟨⟨θ₀, hfeas₀, rfl⟩, hub⟩
    refine ⟨⟨optimalWeight μ σ G θ₀ (optimalCombiner μ σ G θ₀),
      optimalCombiner μ σ G θ₀, θ₀, fun k ↦ optimalWeight_pos μ hσ G θ₀ _ k, hfeas₀,
      wmmseObjective_optimal_eq_sumRate μ hσ G θ₀⟩, ?_⟩
    rintro v ⟨ρ, ψ, θ, hρ, hfeas, rfl⟩
    exact (wmmseObjective_le_sumRate μ hσ G hρ ψ θ).trans (hub ⟨θ, hfeas, rfl⟩)

/-- Optimizer correspondence between WMMSE maximization and sum-rate maximization: a feasible
triple `(ρ, ψ, θ)` maximizes `wmmseObjective` if and only if `θ` maximizes `sumRate` and `(ψ, ρ)`
are the MMSE combiner and optimal weight associated with `θ`. -/
theorem maximizer_wmmseObjective_iff {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (P_T : ℝ) (G : Fin K → Space3 → ChannelMat)
    {ρ : Fin K → ℝ} (hρ : ∀ k : Fin K, 0 < ρ k)
    (ψ : Fin K → FieldVec) {θ : Fin K → Space3 → FieldVec} (hfeas : IsPowerFeasible μ P_T θ) :
    (∀ (ρ' : Fin K → ℝ) (ψ' : Fin K → FieldVec) (θ' : Fin K → Space3 → FieldVec),
      (∀ k : Fin K, 0 < ρ' k) → IsPowerFeasible μ P_T θ' →
        wmmseObjective μ σ G ρ' ψ' θ' ≤ wmmseObjective μ σ G ρ ψ θ) ↔
      (∀ θ' : Fin K → Space3 → FieldVec,
        IsPowerFeasible μ P_T θ' → sumRate μ σ G θ' ≤ sumRate μ σ G θ) ∧
      ψ = optimalCombiner μ σ G θ ∧
      ρ = optimalWeight μ σ G θ (optimalCombiner μ σ G θ) := by
  constructor
  · intro hmax
    have hge : sumRate μ σ G θ ≤ wmmseObjective μ σ G ρ ψ θ := by
      rw [← wmmseObjective_optimal_eq_sumRate μ hσ G θ]
      exact hmax _ _ θ (fun k ↦ optimalWeight_pos μ hσ G θ _ k) hfeas
    have heq : wmmseObjective μ σ G ρ ψ θ = sumRate μ σ G θ :=
      le_antisymm (wmmseObjective_le_sumRate μ hσ G hρ ψ θ) hge
    refine ⟨?_, (wmmseObjective_eq_sumRate_iff μ hσ G hρ ψ θ).mp heq⟩
    intro θ' hfeas'
    rw [← heq, ← wmmseObjective_optimal_eq_sumRate μ hσ G θ']
    exact hmax _ _ θ' (fun k ↦ optimalWeight_pos μ hσ G θ' _ k) hfeas'
  · rintro ⟨hmax, rfl, rfl⟩ ρ' ψ' θ' hρ' hfeas'
    rw [wmmseObjective_optimal_eq_sumRate μ hσ G θ]
    exact (wmmseObjective_le_sumRate μ hσ G hρ' ψ' θ').trans (hmax θ' hfeas')

/-! ### Continuous Pattern Subproblem and Multi-User Benchmarks -/

/-- Pattern-dependent MSE component
`g_k(θ) = ∑_{j=1}^K |ψ_kᴴ α_{k,j}|² - 2 Re(ψ_kᴴ α_k)` for fixed combiner `ψ_k`. -/
noncomputable def patternSubproblemTerm {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (ψk : FieldVec) (k : Fin K)
    (θ : Fin K → Space3 → FieldVec) : ℝ :=
  (∑ j : Fin K, ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2) -
    2 * (inner ℂ ψk (desiredChannel μ G θ k)).re

lemma patternSubproblemTerm_def {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (ψk : FieldVec) (k : Fin K)
    (θ : Fin K → Space3 → FieldVec) :
    patternSubproblemTerm μ G ψk k θ =
      (∑ j : Fin K, ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2) -
        2 * (inner ℂ ψk (desiredChannel μ G θ k)).re := by rfl

/-- Decomposition `E_k = 1 + g_k(θ) + σ² ‖ψ_k‖²` separating pattern-dependent terms from noise and
constant terms. -/
theorem userMSE_eq_one_add_patternSubproblemTerm {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (ψk : FieldVec) (k : Fin K) :
    userMSE μ σ G θ ψk k = 1 + patternSubproblemTerm μ G ψk k θ + σ ^ 2 * ‖ψk‖ ^ 2 := by
  rw [userMSE_def, patternSubproblemTerm_def, norm_one_sub_sq_eq, desiredChannel_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖inner ℂ ψk (effectiveChannel μ G θ k j)‖ ^ 2) (Finset.mem_univ k)
  linarith

/-- For fixed `(ρ, ψ)`, differences in `wmmseObjective` across two pattern profiles `θ₁, θ₂` equal
`-(1 / ln 2)` times the difference in `∑_k ρ_k g_k(θ)`. -/
theorem wmmseObjective_sub_eq_neg_sum_patternSubproblemTerm {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (θ₁ θ₂ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ₁ - wmmseObjective μ σ G ρ ψ θ₂ =
      -(1 / Real.log 2) *
        ((∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₁) -
          (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₂)) := by
  have hdiff : (∑ k : Fin K, ρ k * userMSE μ σ G θ₁ (ψ k) k) -
      (∑ k : Fin K, ρ k * userMSE μ σ G θ₂ (ψ k) k) =
      (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₁) -
        (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₂) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userMSE_eq_one_add_patternSubproblemTerm, userMSE_eq_one_add_patternSubproblemTerm]
    ring
  calc wmmseObjective μ σ G ρ ψ θ₁ - wmmseObjective μ σ G ρ ψ θ₂
      = -(1 / Real.log 2) *
          ((∑ k : Fin K, ρ k * userMSE μ σ G θ₁ (ψ k) k) -
            (∑ k : Fin K, ρ k * userMSE μ σ G θ₂ (ψ k) k)) := by
        rw [wmmseObjective_def, wmmseObjective_def]
        ring
    _ = -(1 / Real.log 2) *
          ((∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₁) -
            (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₂)) := by
        rw [hdiff]

/-- Increasing `wmmseObjective` for fixed `(ρ, ψ)` is equivalent to decreasing the weighted pattern
functional `∑_k ρ_k g_k(θ)`. -/
theorem wmmseObjective_le_iff_sum_patternSubproblemTerm_le {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ρ : Fin K → ℝ) (ψ : Fin K → FieldVec)
    (θ₁ θ₂ : Fin K → Space3 → FieldVec) :
    wmmseObjective μ σ G ρ ψ θ₂ ≤ wmmseObjective μ σ G ρ ψ θ₁ ↔
      (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₁) ≤
        (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₂) := by
  have hdiff := wmmseObjective_sub_eq_neg_sum_patternSubproblemTerm μ σ G ρ ψ θ₁ θ₂
  have hlog2 : 0 < 1 / Real.log 2 := div_pos one_pos (Real.log_pos one_lt_two)
  constructor
  · intro hle
    have hnonneg : 0 ≤ wmmseObjective μ σ G ρ ψ θ₁ - wmmseObjective μ σ G ρ ψ θ₂ :=
      sub_nonneg.mpr hle
    rw [hdiff] at hnonneg
    have hmul : (1 / Real.log 2) *
        ((∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₁) -
          (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₂)) ≤ 0 := by linarith
    have hsub : (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₁) -
        (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₂) ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul hlog2
    linarith
  · intro hle
    have hnonpos : (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₁) -
        (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₂) ≤ 0 :=
      sub_nonpos.mpr hle
    have hprod : 0 ≤ -(1 / Real.log 2) *
        ((∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₁) -
          (∑ k : Fin K, ρ k * patternSubproblemTerm μ G (ψ k) k θ₂)) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlog2.le) hnonpos
    linarith

/-- Matched-filtering power scaling factor
`p = P_T / ∑_k ∫ ‖G_k(s)ᴴ ψ_k‖² dμ(s)` for downlink multi-user conjugate beamforming. -/
noncomputable def matchedFilterScale {K : ℕ} (μ : Measure Space3) (P_T : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ψ : Fin K → FieldVec) : ℝ :=
  P_T / ∑ k : Fin K, ∫ s, ‖matAct (G k s)ᴴ (ψ k)‖ ^ 2 ∂μ

lemma matchedFilterScale_def {K : ℕ} (μ : Measure Space3) (P_T : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ψ : Fin K → FieldVec) :
    matchedFilterScale μ P_T G ψ =
      P_T / ∑ k : Fin K, ∫ s, ‖matAct (G k s)ᴴ (ψ k)‖ ^ 2 ∂μ := by rfl

/-- Matched-filtering (MF) downlink pattern `θ_k(s) = √p G_k(s)ᴴ ψ_k` normalized to transmit power
budget `P_T`. -/
noncomputable def matchedFilterPattern {K : ℕ} (μ : Measure Space3) (P_T : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ψ : Fin K → FieldVec)
    (k : Fin K) (s : Space3) : FieldVec :=
  Real.sqrt (matchedFilterScale μ P_T G ψ) • matAct (G k s)ᴴ (ψ k)

lemma matchedFilterPattern_def {K : ℕ} (μ : Measure Space3) (P_T : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ψ : Fin K → FieldVec) :
    matchedFilterPattern μ P_T G ψ =
      fun k s ↦ Real.sqrt (matchedFilterScale μ P_T G ψ) • matAct (G k s)ᴴ (ψ k) := by rfl

@[simp]
lemma matchedFilterPattern_apply {K : ℕ} (μ : Measure Space3) (P_T : ℝ)
    (G : Fin K → Space3 → ChannelMat) (ψ : Fin K → FieldVec)
    (k : Fin K) (s : Space3) :
    matchedFilterPattern μ P_T G ψ k s =
      Real.sqrt (matchedFilterScale μ P_T G ψ) • matAct (G k s)ᴴ (ψ k) := by rfl

/-- For `P_T ≥ 0` and strictly positive unnormalized MF energy, `matchedFilterPattern` achieves
exact total transmit power `P_T`. -/
theorem transmitPower_matchedFilterPattern {K : ℕ} (μ : Measure Space3) {P_T : ℝ}
    (hP : 0 ≤ P_T) (G : Fin K → Space3 → ChannelMat) (ψ : Fin K → FieldVec)
    (hpos : 0 < ∑ k : Fin K, ∫ s, ‖matAct (G k s)ᴴ (ψ k)‖ ^ 2 ∂μ) :
    transmitPower μ (matchedFilterPattern μ P_T G ψ) = P_T := by
  have hp_nonneg : 0 ≤ matchedFilterScale μ P_T G ψ :=
    div_nonneg hP hpos.le
  rw [transmitPower_def]
  have hterm : ∀ k : Fin K,
      ∫ s, ‖matchedFilterPattern μ P_T G ψ k s‖ ^ 2 ∂μ =
        matchedFilterScale μ P_T G ψ * ∫ s, ‖matAct (G k s)ᴴ (ψ k)‖ ^ 2 ∂μ := by
    intro k
    have hnorm : (fun s ↦ ‖matchedFilterPattern μ P_T G ψ k s‖ ^ 2) =
        fun s ↦ matchedFilterScale μ P_T G ψ * ‖matAct (G k s)ᴴ (ψ k)‖ ^ 2 := by
      funext s
      rw [matchedFilterPattern_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hp_nonneg]
    rw [hnorm, integral_const_mul]
  simp_rw [hterm, ← Finset.mul_sum, matchedFilterScale_def]
  exact div_mul_cancel₀ P_T hpos.ne'

/-- When each conjugate-channel field `s ↦ G_k(s)ᴴ ψ_k` belongs to `L²(μ)`, `matchedFilterPattern`
is power-feasible for budget `P_T`. -/
theorem isPowerFeasible_matchedFilterPattern {K : ℕ} (μ : Measure Space3) {P_T : ℝ}
    (hP : 0 ≤ P_T) (G : Fin K → Space3 → ChannelMat) (ψ : Fin K → FieldVec)
    (hlp : ∀ k : Fin K, MemLp (fun s ↦ matAct (G k s)ᴴ (ψ k)) 2 μ)
    (hpos : 0 < ∑ k : Fin K, ∫ s, ‖matAct (G k s)ᴴ (ψ k)‖ ^ 2 ∂μ) :
    IsPowerFeasible μ P_T (matchedFilterPattern μ P_T G ψ) := by
  rw [isPowerFeasible_iff]
  refine ⟨fun k ↦ (hlp k).const_smul (Real.sqrt (matchedFilterScale μ P_T G ψ)), ?_⟩
  rw [transmitPower_matchedFilterPattern μ hP G ψ hpos]

/-- Piecewise-constant CAP-MIMO pattern `θ_k(s) = ∑_{m=1}^M A_m^{-1/2} 1_{S_m}(s) v_{k,m}` induced
by a fully-digital `M`-patch antenna precoder `v`. -/
noncomputable def patchPattern {K M : ℕ} (μ : Measure Space3)
    (S_patch : Fin M → Set Space3) (v : Fin K → Fin M → FieldVec)
    (k : Fin K) (s : Space3) : FieldVec :=
  ∑ m : Fin M,
    (Real.sqrt (μ.real (S_patch m)))⁻¹ • (S_patch m).indicator (fun _ ↦ v k m) s

lemma patchPattern_def {K M : ℕ} (μ : Measure Space3)
    (S_patch : Fin M → Set Space3) (v : Fin K → Fin M → FieldVec) :
    patchPattern μ S_patch v =
      fun k s ↦ ∑ m : Fin M,
        (Real.sqrt (μ.real (S_patch m)))⁻¹ • (S_patch m).indicator (fun _ ↦ v k m) s := by rfl

@[simp]
lemma patchPattern_apply {K M : ℕ} (μ : Measure Space3)
    (S_patch : Fin M → Set Space3) (v : Fin K → Fin M → FieldVec)
    (k : Fin K) (s : Space3) :
    patchPattern μ S_patch v k s =
      ∑ m : Fin M,
        (Real.sqrt (μ.real (S_patch m)))⁻¹ • (S_patch m).indicator (fun _ ↦ v k m) s := by rfl

/-- Discrete `3 × 3` patch-antenna channel matrix `H_{k,m} = A_m^{-1/2} ∫_{S_m} G_k(s) dμ(s)`
between patch `m` and user `k`. -/
noncomputable def patchChannel {K M : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (S_patch : Fin M → Set Space3)
    (k : Fin K) (m : Fin M) : ChannelMat :=
  (Real.sqrt (μ.real (S_patch m)))⁻¹ •
    Matrix.of fun p q ↦ ∫ s in S_patch m, G k s p q ∂μ

lemma patchChannel_def {K M : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (S_patch : Fin M → Set Space3)
    (k : Fin K) (m : Fin M) :
    patchChannel μ G S_patch k m =
      (Real.sqrt (μ.real (S_patch m)))⁻¹ •
        Matrix.of fun p q ↦ ∫ s in S_patch m, G k s p q ∂μ := by rfl

@[simp]
lemma patchChannel_apply {K M : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (S_patch : Fin M → Set Space3)
    (k : Fin K) (m : Fin M) (p q : Fin 3) :
    patchChannel μ G S_patch k m p q =
      (Real.sqrt (μ.real (S_patch m)))⁻¹ • ∫ s in S_patch m, G k s p q ∂μ := by rfl

private lemma measure_ne_top_of_real_pos {S : Set Space3} {μ : Measure Space3}
    (hpos : 0 < μ.real S) : μ S ≠ ∞ := by
  intro htop
  simp [Measure.real, htop] at hpos

private lemma memLp_finset_sum_fieldVec {ι : Type*} (t : Finset ι) {μ : Measure Space3}
    {f : ι → Space3 → FieldVec} (hf : ∀ i ∈ t, MemLp (f i) 2 μ) :
    MemLp (fun s ↦ ∑ i ∈ t, f i s) 2 μ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero
  | @insert a t ha ih =>
      have h1 : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a t)
      have h2 : MemLp (fun s ↦ ∑ i ∈ t, f i s) 2 μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have h12 : MemLp (f a + fun s ↦ ∑ i ∈ t, f i s) 2 μ := h1.add h2
      have hfun : (fun s ↦ ∑ i ∈ insert a t, f i s) = (f a + fun s ↦ ∑ i ∈ t, f i s) := by
        funext s
        simp [Finset.sum_insert ha]
      rw [hfun]
      exact h12

/-- Over pairwise-disjoint measurable patches of positive finite measure, the CAP-MIMO transmit
power of `patchPattern` equals the discrete digital precoder norm squared `∑_k ∑_m ‖v_{k,m}‖²`. -/
theorem transmitPower_patchPattern {K M : ℕ} (μ : Measure Space3)
    {S_patch : Fin M → Set Space3}
    (hmeas : ∀ m : Fin M, MeasurableSet (S_patch m))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (S_patch m₁) (S_patch m₂))
    (hpos : ∀ m : Fin M, 0 < μ.real (S_patch m))
    (v : Fin K → Fin M → FieldVec) :
    transmitPower μ (patchPattern μ S_patch v) = ∑ k : Fin K, ∑ m : Fin M, ‖v k m‖ ^ 2 := by
  rw [transmitPower_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpt : (fun s ↦ ‖patchPattern μ S_patch v k s‖ ^ 2) =
      fun s ↦ ∑ m : Fin M,
        (S_patch m).indicator (fun _ ↦ (μ.real (S_patch m))⁻¹ * ‖v k m‖ ^ 2) s := by
    funext s
    by_cases hex : ∃ m₀ : Fin M, s ∈ S_patch m₀
    · rcases hex with ⟨m₀, hm₀⟩
      have hother : ∀ m : Fin M, m ≠ m₀ → s ∉ S_patch m := fun m hm hsm ↦
        Set.disjoint_left.mp (hdisj hm) hsm hm₀
      have hlhs : patchPattern μ S_patch v k s =
          (Real.sqrt (μ.real (S_patch m₀)))⁻¹ • v k m₀ := by
        rw [patchPattern_apply, Finset.sum_eq_single m₀]
        · simp [Set.indicator_of_mem hm₀]
        · intro m _ hm
          simp [Set.indicator_of_notMem (hother m hm)]
        · intro hmem
          exact absurd (Finset.mem_univ m₀) hmem
      have hrhs : (∑ m : Fin M,
          (S_patch m).indicator (fun _ ↦ (μ.real (S_patch m))⁻¹ * ‖v k m‖ ^ 2) s) =
          (μ.real (S_patch m₀))⁻¹ * ‖v k m₀‖ ^ 2 := by
        rw [Finset.sum_eq_single m₀]
        · exact Set.indicator_of_mem hm₀ _
        · intro m _ hm
          exact Set.indicator_of_notMem (hother m hm) _
        · intro hmem
          exact absurd (Finset.mem_univ m₀) hmem
      rw [hlhs, hrhs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, inv_pow, Real.sq_sqrt (hpos m₀).le]
    · push Not at hex
      have hlhs : patchPattern μ S_patch v k s = 0 := by
        rw [patchPattern_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp [Set.indicator_of_notMem (hex m)]
      have hrhs : (∑ m : Fin M,
          (S_patch m).indicator (fun _ ↦ (μ.real (S_patch m))⁻¹ * ‖v k m‖ ^ 2) s) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem (hex m) _
      rw [hlhs, hrhs]
      simp
  have hint_ind : ∀ m : Fin M,
      Integrable ((S_patch m).indicator fun _ ↦ (μ.real (S_patch m))⁻¹ * ‖v k m‖ ^ 2) μ := by
    intro m
    rw [integrable_indicator_iff (hmeas m)]
    exact integrableOn_const (hs := (measure_ne_top_of_real_pos (hpos m)))
  rw [hpt, integral_finsetSum _ fun m _ ↦ hint_ind m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_indicator_const _ (hmeas m), smul_eq_mul,
    mul_inv_cancel_left₀ (hpos m).ne']

/-- Power-feasibility equivalence for `patchPattern`: `patchPattern μ S_patch v` satisfies the
continuous CAP-MIMO power constraint `P_T` if and only if `∑_k ∑_m ‖v_{k,m}‖² ≤ P_T`. -/
theorem isPowerFeasible_patchPattern_iff {K M : ℕ} (μ : Measure Space3) (P_T : ℝ)
    {S_patch : Fin M → Set Space3}
    (hmeas : ∀ m : Fin M, MeasurableSet (S_patch m))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (S_patch m₁) (S_patch m₂))
    (hpos : ∀ m : Fin M, 0 < μ.real (S_patch m))
    (v : Fin K → Fin M → FieldVec) :
    IsPowerFeasible μ P_T (patchPattern μ S_patch v) ↔
      ∑ k : Fin K, ∑ m : Fin M, ‖v k m‖ ^ 2 ≤ P_T := by
  have hlp : ∀ k : Fin K, MemLp (patchPattern μ S_patch v k) 2 μ := by
    intro k
    refine memLp_finset_sum_fieldVec Finset.univ fun m _ ↦ ?_
    exact (memLp_indicator_const 2 (hmeas m).nullMeasurableSet (v k m)
      (Or.inr (measure_ne_top_of_real_pos (hpos m)))).const_smul
      ((Real.sqrt (μ.real (S_patch m)))⁻¹ : ℝ)
  rw [isPowerFeasible_iff, transmitPower_patchPattern μ hmeas hdisj hpos v]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlp, h⟩⟩

/-- Effective channel reduction under `patchPattern`: the continuous aperture integral
`∫ G_k(s) θ_j(s) dμ(s)` collapses to the finite MIMO sum `∑_m H_{k,m} v_{j,m}`. -/
theorem effectiveChannel_patchPattern {K M : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) {S_patch : Fin M → Set Space3}
    (hmeas : ∀ m : Fin M, MeasurableSet (S_patch m))
    (v : Fin K → Fin M → FieldVec) (k j : Fin K)
    (hint : ∀ (m : Fin M) (p q : Fin 3),
      IntegrableOn (fun s ↦ G k s p q) (S_patch m) μ) :
    effectiveChannel μ G (patchPattern μ S_patch v) k j =
      ∑ m : Fin M, matAct (patchChannel μ G S_patch k m) (v j m) := by
  have hvec_int : ∀ m : Fin M,
      IntegrableOn (fun s ↦ matAct (G k s) (v j m)) (S_patch m) μ := by
    intro m
    have hrow : ∀ p : Fin 3,
        IntegrableOn (fun s ↦ ∑ q : Fin 3, G k s p q * v j m q) (S_patch m) μ := fun p ↦
      integrable_finsetSum _ fun q _ ↦ (hint m p q).mul_const (v j m q)
    have hdecomp : (fun s ↦ matAct (G k s) (v j m)) =
        fun s ↦ (∑ q : Fin 3, G k s 0 q * v j m q) • fieldVecMk 1 0 0 +
          (∑ q : Fin 3, G k s 1 q * v j m q) • fieldVecMk 0 1 0 +
          (∑ q : Fin 3, G k s 2 q * v j m q) • fieldVecMk 0 0 1 := by
      funext s
      ext p'
      fin_cases p' <;> simp [matAct_ofLp, Matrix.mulVec, dotProduct]
    rw [hdecomp]
    exact (((hrow 0).smul_const _).add ((hrow 1).smul_const _)).add ((hrow 2).smul_const _)
  have hind_int : ∀ m : Fin M,
      Integrable (fun s ↦ (Real.sqrt (μ.real (S_patch m)))⁻¹ •
        (S_patch m).indicator (fun s' ↦ matAct (G k s') (v j m)) s) μ := by
    intro m
    exact Integrable.smul ((Real.sqrt (μ.real (S_patch m)))⁻¹ : ℝ)
      ((integrable_indicator_iff (hmeas m)).mpr (hvec_int m))
  have hpt : (fun s ↦ matAct (G k s) (patchPattern μ S_patch v j s)) =
      fun s ↦ ∑ m : Fin M, (Real.sqrt (μ.real (S_patch m)))⁻¹ •
        (S_patch m).indicator (fun s' ↦ matAct (G k s') (v j m)) s := by
    funext s
    rw [patchPattern_apply, matAct_def, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hs : s ∈ S_patch m
    · simp [Set.indicator_of_mem hs, matAct_def]
    · simp [Set.indicator_of_notMem hs, matAct_def]
  rw [effectiveChannel_def, hpt, integral_finsetSum _ fun m _ ↦ hind_int m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_smul, integral_indicator (hmeas m)]
  ext p
  have hproj := (EuclideanSpace.proj (𝕜 := ℂ) p).integral_comp_comm (hvec_int m)
  change ((Real.sqrt (μ.real (S_patch m)))⁻¹ •
      (EuclideanSpace.proj (𝕜 := ℂ) p (∫ s in S_patch m, matAct (G k s) (v j m) ∂μ))) =
    (matAct (patchChannel μ G S_patch k m) (v j m)) p
  rw [← hproj]
  have hcoord : (fun s ↦ EuclideanSpace.proj (𝕜 := ℂ) p (matAct (G k s) (v j m))) =
      fun s ↦ ∑ q : Fin 3, G k s p q * v j m q := by
    funext s
    simp [matAct_ofLp, Matrix.mulVec, dotProduct]
  rw [hcoord, integral_finsetSum _ fun q _ ↦ (hint m p q).mul_const _]
  simp [matAct_ofLp, Matrix.mulVec, dotProduct, patchChannel_apply, integral_mul_const,
    Complex.real_smul, Finset.mul_sum, mul_assoc]

/-- Fully-digital `M`-patch MIMO achievable sum-rate
`∑_k log₂(1 + (H_k v_k)ᴴ (∑_{j ≠ k} H_k v_j (H_k v_j)ᴴ + σ² I₃)⁻¹ (H_k v_k))`. -/
noncomputable def patchSumRate {K M : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (S_patch : Fin M → Set Space3)
    (v : Fin K → Fin M → FieldVec) : ℝ :=
  sumRate μ σ G (patchPattern μ S_patch v)

lemma patchSumRate_def {K M : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (S_patch : Fin M → Set Space3)
    (v : Fin K → Fin M → FieldVec) :
    patchSumRate μ σ G S_patch v = sumRate μ σ G (patchPattern μ S_patch v) := by rfl

/-- Explicit discrete multi-user MIMO sum-rate formula matching `sumRate` on `patchPattern`. -/
theorem sumRate_patchPattern_eq {K M : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) {S_patch : Fin M → Set Space3}
    (hmeas : ∀ m : Fin M, MeasurableSet (S_patch m))
    (v : Fin K → Fin M → FieldVec)
    (hint : ∀ (k : Fin K) (m : Fin M) (p q : Fin 3),
      IntegrableOn (fun s ↦ G k s p q) (S_patch m) μ) :
    sumRate μ σ G (patchPattern μ S_patch v) =
      ∑ k : Fin K,
        let αk := ∑ m : Fin M, matAct (patchChannel μ G S_patch k m) (v k m)
        let Jk := (∑ j ∈ Finset.univ.erase k,
            let αkj := ∑ m : Fin M, matAct (patchChannel μ G S_patch k m) (v j m)
            outerMat αkj αkj) + ((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat)
        Real.logb 2 (1 + (inner ℂ αk (matAct Jk⁻¹ αk)).re) := by
  rw [sumRate_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userRate_eq_logb_one_add_sinr μ hσ G (patchPattern μ S_patch v) k,
    desiredChannel_def, effectiveChannel_patchPattern μ G hmeas v k k (hint k)]
  have hJ : interferenceCovariance μ σ G (patchPattern μ S_patch v) k =
      (∑ j ∈ Finset.univ.erase k,
        outerMat (∑ m : Fin M, matAct (patchChannel μ G S_patch k m) (v j m))
          (∑ m : Fin M, matAct (patchChannel μ G S_patch k m) (v j m))) +
        ((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat) := by
    rw [interferenceCovariance_def]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
    rw [effectiveChannel_patchPattern μ G hmeas v k j (hint k)]
  rw [hJ]

/-- Subspace inclusion of fully-digital patch-antenna MIMO in continuous CAP-MIMO: every feasible
digital precoder `v` (`∑_k ∑_m ‖v_{k,m}‖² ≤ P_T`) induces a power-feasible continuous pattern
`θ` achieving the exact same multi-user sum-rate. -/
theorem exists_powerFeasible_eq_patchSumRate {K M : ℕ} (μ : Measure Space3) (σ P_T : ℝ)
    (G : Fin K → Space3 → ChannelMat) {S_patch : Fin M → Set Space3}
    (hmeas : ∀ m : Fin M, MeasurableSet (S_patch m))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (S_patch m₁) (S_patch m₂))
    (hpos : ∀ m : Fin M, 0 < μ.real (S_patch m))
    {v : Fin K → Fin M → FieldVec}
    (hv : ∑ k : Fin K, ∑ m : Fin M, ‖v k m‖ ^ 2 ≤ P_T) :
    ∃ θ : Fin K → Space3 → FieldVec,
      IsPowerFeasible μ P_T θ ∧ sumRate μ σ G θ = patchSumRate μ σ G S_patch v :=
  ⟨patchPattern μ S_patch v,
    (isPowerFeasible_patchPattern_iff μ P_T hmeas hdisj hpos v).mpr hv, rfl⟩

/-- Interference-free per-user rate upper bound `R_k ≤ log₂(1 + ‖α_k‖² / σ²)` for `σ ≠ 0`. -/
theorem userRate_le_interferenceFree {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    userRate μ σ G θ k ≤ Real.logb 2 (1 + ‖desiredChannel μ G θ k‖ ^ 2 / σ ^ 2) := by
  let αk := desiredChannel μ G θ k
  let Jk := interferenceCovariance μ σ G θ k
  let u := matAct Jk⁻¹ αk
  have hJ : Jk.PosDef := posDef_interferenceCovariance μ hσ G θ k
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsinr_nonneg : 0 ≤ (inner ℂ αk u).re :=
    inner_matAct_nonneg_of_posSemidef hJ.inv.posSemidef αk
  have hsinr_le : (inner ℂ αk u).re ≤ ‖αk‖ ^ 2 / σ ^ 2 := by
    by_cases hu : u = 0
    · simp only [hu, inner_zero_right, Complex.zero_re]
      exact div_nonneg (sq_nonneg _) hσ2_pos.le
    · have hJu : matAct Jk u = αk := matAct_mul_inv_self hJ αk
      let P : ChannelMat := ∑ j ∈ Finset.univ.erase k,
        outerMat (effectiveChannel μ G θ k j) (effectiveChannel μ G θ k j)
      have hP_psd : P.PosSemidef :=
        Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_outerMat_self _
      have hP_nonneg : 0 ≤ (inner ℂ u (matAct P u)).re :=
        inner_matAct_nonneg_of_posSemidef hP_psd u
      have hα_decomp : αk = matAct P u + ((σ ^ 2 : ℝ) : ℂ) • u := by
        rw [← hJu, show Jk = P + ((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat) from
          interferenceCovariance_def μ σ G θ k, matAct_add_left, matAct_smul_left, matAct_one]
      have hre_lower : σ ^ 2 * ‖u‖ ^ 2 ≤ (inner ℂ αk u).re := by
        have hsymm : (inner ℂ αk u).re = (inner ℂ u αk).re := by
          rw [← inner_conj_symm u αk, Complex.conj_re]
        have huu : (inner ℂ u (((σ ^ 2 : ℝ) : ℂ) • u)).re = σ ^ 2 * ‖u‖ ^ 2 := by
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp [sq]
        rw [hsymm, hα_decomp, inner_add_right, Complex.add_re, huu]
        linarith
      have hcs : (inner ℂ αk u).re ≤ ‖αk‖ * ‖u‖ :=
        (Complex.re_le_norm (inner ℂ αk u)).trans (norm_inner_le_norm αk u)
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hmul : (σ ^ 2 * ‖u‖) * ‖u‖ ≤ ‖αk‖ * ‖u‖ := by
        calc (σ ^ 2 * ‖u‖) * ‖u‖ = σ ^ 2 * ‖u‖ ^ 2 := by ring
          _ ≤ (inner ℂ αk u).re := hre_lower
          _ ≤ ‖αk‖ * ‖u‖ := hcs
      have hu_bound : ‖u‖ ≤ ‖αk‖ / σ ^ 2 :=
        (le_div_iff₀' hσ2_pos).mpr (le_of_mul_le_mul_right hmul hu_pos)
      calc (inner ℂ αk u).re ≤ ‖αk‖ * ‖u‖ := hcs
        _ ≤ ‖αk‖ * (‖αk‖ / σ ^ 2) := mul_le_mul_of_nonneg_left hu_bound (norm_nonneg αk)
        _ = ‖αk‖ ^ 2 / σ ^ 2 := by ring
  rw [userRate_eq_logb_one_add_sinr μ hσ G θ k]
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

/-- Interference-free multi-user sum-rate upper bound
`sumRate μ σ G θ ≤ ∑_k log₂(1 + ‖α_k‖² / σ²)` for `σ ≠ 0`. -/
theorem sumRate_le_interferenceFree {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) :
    sumRate μ σ G θ ≤ ∑ k : Fin K, Real.logb 2 (1 + ‖desiredChannel μ G θ k‖ ^ 2 / σ ^ 2) := by
  rw [sumRate_def]
  exact Finset.sum_le_sum fun k _ ↦ userRate_le_interferenceFree μ hσ G θ k

end

end Papers.arxiv_2111_08630
