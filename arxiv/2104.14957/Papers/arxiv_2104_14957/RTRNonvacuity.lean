module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.LocalConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Joint Non-Vacuity Witness for Theorems 5 and 6 (`rtr_nonvacuity_witness`)

Constructs an explicit, non-stationary $d = 1, K = 2, m = 2$ trajectory on
$(\mathbb{P}^2)^2 \times \mathbb{R}^1$ with $\Psi = \mathrm{diag}(2, 1) \succ 0$,
$\rho = \beta = \zeta = 1$, and observations $x_0 = x_1 = (0) \in \mathbb{R}^1$:
- $(S^*, \eta^*) = ((I_2, I_2), (0))$ is an exact nondegenerate local minimizer
  (`IsNondegenerateLocalMin`) of $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$;
- Starting from the non-stationary point $S^0 = (\mathrm{diag}(3/4, 1), \mathrm{diag}(3/4, 1))$,
  $\eta^0 = (0)$ (`riemGradPenalized ≠ 0`, `SSeq 0 ≠ SStar`), unpreconditioned `tcgRun`
  (`MOp = id`, `nSteps t = Module.finrank ℝ (RiemTangent hS_t) ≥ 1`) produces exact Newton steps
  $s^t = (\mathrm{diag}(a_t(1 - a_t), 0), (0))$ with $a_{t+1} = a_t \exp(1 - a_t)$,
  strictly accepted with agreement ratio $\rho_t > 1 > \omega_2$ and constant trust-region radius
  $\Delta_t = 2$, forming an `IsRTRSequence` satisfying all hypotheses of **Theorem 5**
  (`tendsto_riemGradPenalized_norm_zero_of_isRTRSequence`) and **Theorem 6**
  (`local_superlinear_convergence_rtr_tcg`) simultaneously.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_14957

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.Operator

section RTRNonvacuity

private def nvMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a, 1]

private lemma nvMat_apply (a : ℝ) (i j : Fin 2) :
    nvMat a i j = if i = j then (if i = 0 then a else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nvMat]

private lemma nvMat_isSymm (a : ℝ) : (nvMat a).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nvMat]

private lemma nvMat_posDef {a : ℝ} (ha : 0 < a) : (nvMat a).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨nvMat_isSymm a, fun v hv ↦ ?_⟩
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, nvMat_apply, ↓reduceIte,
    Fin.isValue, zero_ne_one, zero_mul, add_zero, one_ne_zero, one_mul, zero_add]
  rcases hne with h0 | h1
  · have : 0 < v 0 * (a * v 0) := by nlinarith [sq_pos_of_ne_zero h0]
    nlinarith [mul_self_nonneg (v 1)]
  · have : 0 < v 1 * v 1 := by nlinarith [sq_pos_of_ne_zero h1]
    nlinarith [mul_self_nonneg (v 0)]

private lemma nvMat_inv {a : ℝ} (ha : a ≠ 0) : (nvMat a)⁻¹ = nvMat a⁻¹ := by
  refine inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [nvMat, Matrix.mul_apply, mul_inv_cancel₀ ha]

private lemma nvMat_det (a : ℝ) : (nvMat a).det = a := by
  simp [nvMat]

private def nvTan (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![u, 0]

private lemma nvTan_apply (u : ℝ) (i j : Fin 2) :
    nvTan u i j = if i = 0 ∧ j = 0 then u else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nvTan]

private lemma nvTan_isSymm (u : ℝ) : (nvTan u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nvTan]

private lemma exp_nvTan (u : ℝ) :
    NormedSpace.exp (nvTan u) = Matrix.diagonal ![Real.exp u, 1] := by
  have hpow : ∀ n : ℕ, nvTan u ^ n =
      Matrix.diagonal ![if n = 0 then 1 else u ^ n, if n = 0 then 1 else 0] := by
    intro n
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, nvTan]
      split_ifs with hk
      · subst hk; simp
      · simp [pow_succ]
  have hsumm : Summable (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • nvTan u ^ n) :=
    NormedSpace.expSeries_summable' (nvTan u)
  have htsum_entry : ∀ i j : Fin 2,
      (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ • nvTan u ^ n)) i j =
        ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ * (nvTan u ^ n) i j) := by
    intro i j
    let f : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    change f (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ • nvTan u ^ n)) = _
    rw [f.map_tsum hsumm]
    refine tsum_congr fun n ↦ ?_
    rw [f.map_smul, smul_eq_mul]
    rfl
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  ext i j
  fin_cases i <;> fin_cases j
  · have h00 := htsum_entry 0 0
    have hterm : (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ * (nvTan u ^ n) 0 0) =
        fun n : ℕ ↦ u ^ n / Nat.factorial n := by
      ext n
      rw [hpow n]
      split_ifs with hn <;> simp [hn, div_eq_inv_mul, mul_comm]
    have hval : (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ • nvTan u ^ n)) 0 0 = Real.exp u := by
      rw [h00, hterm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simpa using hval
  · have h01 := htsum_entry 0 1
    have hval : (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ • nvTan u ^ n)) 0 1 = 0 := by
      rw [h01]
      simp [hpow]
    simpa using hval
  · have h10 := htsum_entry 1 0
    have hval : (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ • nvTan u ^ n)) 1 0 = 0 := by
      rw [h10]
      simp [hpow]
    simpa using hval
  · have h11 := htsum_entry 1 1
    have hterm : (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ * (nvTan u ^ n) 1 1) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      rw [hpow n]
      split_ifs with hn <;> simp [hn]
    have hval : (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ • nvTan u ^ n)) 1 1 = 1 := by
      rw [h11, hterm, tsum_ite_eq]
    simpa using hval

private def nvPsi : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 1]

private lemma nvPsi_apply (i j : Fin 2) :
    nvPsi i j = if i = j then (if i = 0 then 2 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nvPsi]

private lemma nvPsi_isSymm : nvPsi.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nvPsi]

private lemma nvPsi_posDef : nvPsi.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨nvPsi_isSymm, fun v hv ↦ ?_⟩
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, nvPsi_apply, ↓reduceIte,
    Fin.isValue, zero_ne_one, zero_mul, add_zero, one_ne_zero, one_mul, zero_add]
  rcases hne with h0 | h1
  · have : 0 < v 0 * (2 * v 0) := by nlinarith [sq_pos_of_ne_zero h0]
    nlinarith [mul_self_nonneg (v 1)]
  · have : 0 < v 1 * v 1 := by nlinarith [sq_pos_of_ne_zero h1]
    nlinarith [mul_self_nonneg (v 0)]

private lemma nvPsi_opNorm : ‖nvPsi‖ = 2 := by
  rw [Matrix.linfty_opNorm_def]
  have h0 : ∑ j : Fin 2, ‖nvPsi 0 j‖₊ = 2 := by
    simp [Fin.sum_univ_two, nvPsi_apply]
  have h1 : ∑ j : Fin 2, ‖nvPsi 1 j‖₊ = 1 := by
    simp [Fin.sum_univ_two, nvPsi_apply]
  have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖nvPsi i j‖₊) = 2 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      fin_cases i
      · exact h0.le
      · exact h1.trans_le (by norm_num)
    · rw [← h0]
      exact Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖nvPsi i j‖₊)
        (Finset.mem_univ (0 : Fin 2))
  exact_mod_cast hsup

private lemma nvMat_opNorm {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) : ‖nvMat a‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def, NNReal.coe_le_one]
  refine Finset.sup_le fun i _ ↦ ?_
  fin_cases i
  · have ha_nn : ‖a‖₊ ≤ 1 := by exact_mod_cast (abs_of_pos ha0 ▸ ha1)
    simpa [Fin.sum_univ_two, nvMat_apply] using ha_nn
  · simp [Fin.sum_univ_two, nvMat_apply]

private lemma augObs_zero_dim1 : augObs (0 : EuclideanSpace ℝ (Fin 1)) = ![0, 1] := by
  ext i; fin_cases i <;> simp [augObs_def, Fin.snoc]

private lemma vecMulVec_augObs_zero_apply (i j : Fin 2) :
    Matrix.vecMulVec (augObs (0 : EuclideanSpace ℝ (Fin 1)))
      (augObs (0 : EuclideanSpace ℝ (Fin 1))) i j =
      if i = 1 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, augObs_zero_dim1]

private lemma softmaxWeight_two_zero (j : Fin 2) :
    softmaxWeight (K := 2) (0 : Fin 1 → ℝ) j = 1 / 2 := by
  have hfull : ∀ k : Fin 2, fullEta (0 : Fin 1 → ℝ) k = 0 := fun k ↦ by simp [fullEta_def]
  simp only [softmaxWeight_def, hfull, Real.exp_zero, Fin.sum_univ_two]
  norm_num

private lemma responsibility_nvMat {a : ℝ} (ha : 0 < a) (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (i l : Fin 2) :
    responsibility x (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ) i l = 1 / 2 := by
  rw [responsibility_def, Fin.sum_univ_two]
  have hcomp : ∀ k : Fin 2, compDensity x (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ) i k =
      (1 / 2 : ℝ) * qGaussian (augObs (x i)) (nvMat a) := fun k ↦ by
    rw [compDensity_def, softmaxWeight_two_zero k]
  rw [hcomp l, hcomp 0, hcomp 1]
  have hadd : (1 / 2 : ℝ) * qGaussian (augObs (x i)) (nvMat a) +
      (1 / 2 : ℝ) * qGaussian (augObs (x i)) (nvMat a) =
      qGaussian (augObs (x i)) (nvMat a) := by ring
  rw [hadd]
  have hq : 0 < qGaussian (augObs (x i)) (nvMat a) := by
    rw [qGaussian_def, nvMat_det]
    positivity
  rw [mul_div_assoc, div_self hq.ne', mul_one]

private lemma nvGrad_eq {a : ℝ} (ha : 0 < a) :
    riemGradPenalized 1 1 1 nvPsi (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ) =
      (fun _ : Fin 2 ↦ nvTan (1 - a), fun _ : Fin 1 ↦ 0) := by
  have hresp : ∀ i l : Fin 2,
      responsibility (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ) i l = 1 / 2 :=
    fun i l ↦ responsibility_nvMat ha _ i l
  refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
  · ext i j
    rw [riemGradPenalized_def, riemGradReformulated_def, riemGradPen_def]
    simp only [Fin.sum_univ_two, hresp, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      vecMulVec_augObs_zero_apply, nvMat_apply, nvTan_apply, nvPsi_apply, smul_eq_mul]
    fin_cases l <;> fin_cases i <;> fin_cases j <;> norm_num <;> ring
  · fin_cases r
    rw [riemGradPenalized_def, riemGradReformulated_def, riemGradPen_def]
    simp only [Fin.sum_univ_two, hresp, softmaxWeight_two_zero, Nat.cast_ofNat]
    ring

private lemma nvHess_diag_eq {a : ℝ} (ha : 0 < a) (u : ℝ) :
    riemHessPenalized 1 1 nvPsi (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ) (fun _ : Fin 2 ↦ nvTan u)
      (fun _ : Fin 1 ↦ 0) =
      (fun _ : Fin 2 ↦ nvTan (-(u / a)), fun _ : Fin 1 ↦ 0) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hresp : ∀ i l : Fin 2,
      responsibility (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ) i l = 1 / 2 :=
    fun i l ↦ responsibility_nvMat ha _ i l
  have hcoeff : ∀ l : Fin 2,
      hessCoeffA (augObs (0 : EuclideanSpace ℝ (Fin 1))) (fun _ : Fin 2 ↦ nvMat a)
        (fun _ : Fin 2 ↦ nvTan u) (fun _ : Fin 1 ↦ 0) l = -(u / a) := fun l ↦ by
    rw [hessCoeffA_def, nvMat_inv ha_ne]
    simp only [augObs_zero_dim1, dotProduct, mulVec, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, nvMat_apply, nvTan_apply, fullEta_def]
    fin_cases l <;> simp <;> ring
  have htermC : hessTermC (augObs (0 : EuclideanSpace ℝ (Fin 1))) (nvMat a) (nvTan u) = 0 := by
    ext p q
    rw [hessTermC_def, nvMat_inv ha_ne]
    simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      vecMulVec_augObs_zero_apply, nvMat_apply, nvTan_apply]
    fin_cases p <;> fin_cases q <;> norm_num
  refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
  · ext p q
    rw [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def]
    simp only [Fin.sum_univ_two, hresp, hcoeff, htermC, nvMat_inv ha_ne, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply,
      vecMulVec_augObs_zero_apply, Matrix.mul_apply, nvMat_apply, nvTan_apply, nvPsi_apply,
      smul_eq_mul]
    fin_cases l <;> fin_cases p <;> fin_cases q <;> norm_num <;> ring
  · fin_cases r
    rw [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def]
    simp only [Fin.sum_univ_two, hresp, hcoeff, Nat.cast_ofNat]
    norm_num
    ring

private lemma nvHess_at_one_coercive
    (ξS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (ξη : Fin 1 → ℝ)
    (hξS : IsTangentVec ξS) :
    (1 / 4 : ℝ) * riemNorm (fun _ : Fin 2 ↦ nvMat 1) ξS ξη ^ 2 ≤
      let h := riemHessPenalized 1 1 nvPsi
        (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ : Fin 2 ↦ nvMat 1) (0 : Fin 1 → ℝ) ξS ξη
      riemInner (fun _ : Fin 2 ↦ nvMat 1) (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη := by
  have hmat1 : (nvMat 1)⁻¹ = 1 := by
    rw [nvMat_inv one_ne_zero, inv_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [nvMat]
  have hnv1 : nvMat 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nvMat]
  have hsym0 : ξS 0 1 0 = ξS 0 0 1 := (congrFun (congrFun (hξS 0).eq 1) 0).symm
  have hsym1 : ξS 1 1 0 = ξS 1 0 1 := (congrFun (congrFun (hξS 1).eq 1) 0).symm
  have hresp : ∀ i l : Fin 2,
      responsibility (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (0 : Fin 1 → ℝ) i l = 1 / 2 := by
    rw [← hnv1]
    exact fun i l ↦ responsibility_nvMat zero_lt_one _ i l
  set u₀ : ℝ := ξS 0 0 0
  set v₀ : ℝ := ξS 0 0 1
  set w₀ : ℝ := ξS 0 1 1
  set u₁ : ℝ := ξS 1 0 0
  set v₁ : ℝ := ξS 1 0 1
  set w₁ : ℝ := ξS 1 1 1
  set z : ℝ := ξη 0
  have hnorm_sq : riemNorm (fun _ : Fin 2 ↦ nvMat 1) ξS ξη ^ 2 =
      u₀ ^ 2 + 2 * v₀ ^ 2 + w₀ ^ 2 + u₁ ^ 2 + 2 * v₁ ^ 2 + w₁ ^ 2 + z ^ 2 := by
    have hnn : 0 ≤ riemInner (fun _ : Fin 2 ↦ nvMat 1) ξS ξS ξη ξη :=
      riemInner_nonneg (fun _ ↦ nvMat_posDef zero_lt_one) hξS ξη
    rw [riemNorm_def, Real.sq_sqrt hnn, riemInner_def]
    simp only [spdInner_def, hmat1, Matrix.one_mul, Matrix.mul_one, Fin.sum_univ_two,
      Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp [hsym0, hsym1, u₀, v₀, w₀, u₁, v₁, w₁, z]
    ring
  have hquad :
      (let h := riemHessPenalized 1 1 nvPsi
        (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ : Fin 2 ↦ nvMat 1) (0 : Fin 1 → ℝ) ξS ξη
       riemInner (fun _ : Fin 2 ↦ nvMat 1) (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) =
      (7 / 8 : ℝ) * u₀ ^ 2 + (1 / 4 : ℝ) * u₀ * u₁ + (1 / 2 : ℝ) * u₀ * z +
        (7 / 8 : ℝ) * u₁ ^ 2 - (1 / 2 : ℝ) * u₁ * z +
        2 * v₀ ^ 2 + 2 * v₁ ^ 2 + w₀ ^ 2 + w₁ ^ 2 + (1 / 2 : ℝ) * z ^ 2 := by
    dsimp only
    rw [riemInner_def]
    simp only [spdInner_def, riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def,
      hessTermC_def, hessCoeffA_def]
    rw [hmat1, hnv1]
    simp only [Matrix.one_mul, Matrix.mul_one, Fin.sum_univ_two, hresp, softmaxWeight_two_zero,
      nvPsi_apply, augObs_zero_dim1, dotProduct, mulVec, fullEta_def, Matrix.trace, Matrix.diag,
      Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.one_apply, smul_eq_mul, Nat.cast_ofNat]
    simp [hsym0, hsym1, u₀, v₀, w₀, u₁, v₁, w₁, z]
    ring
  rw [hnorm_sq, hquad]
  have hsos :
      (7 / 8 : ℝ) * u₀ ^ 2 + (1 / 4 : ℝ) * u₀ * u₁ + (1 / 2 : ℝ) * u₀ * z +
        (7 / 8 : ℝ) * u₁ ^ 2 - (1 / 2 : ℝ) * u₁ * z +
        2 * v₀ ^ 2 + 2 * v₁ ^ 2 + w₀ ^ 2 + w₁ ^ 2 + (1 / 2 : ℝ) * z ^ 2 -
      (1 / 4 : ℝ) * (u₀ ^ 2 + 2 * v₀ ^ 2 + w₀ ^ 2 + u₁ ^ 2 + 2 * v₁ ^ 2 + w₁ ^ 2 + z ^ 2) =
      (3 / 8 : ℝ) * (u₀ + u₁) ^ 2 + (1 / 4 : ℝ) * (u₀ - u₁ + z) ^ 2 +
        (3 / 2 : ℝ) * v₀ ^ 2 + (3 / 2 : ℝ) * v₁ ^ 2 +
        (3 / 4 : ℝ) * w₀ ^ 2 + (3 / 4 : ℝ) * w₁ ^ 2 := by
    ring
  have hnn_sos : 0 ≤
      (3 / 8 : ℝ) * (u₀ + u₁) ^ 2 + (1 / 4 : ℝ) * (u₀ - u₁ + z) ^ 2 +
        (3 / 2 : ℝ) * v₀ ^ 2 + (3 / 2 : ℝ) * v₁ ^ 2 +
        (3 / 4 : ℝ) * w₀ ^ 2 + (3 / 4 : ℝ) * w₁ ^ 2 := by
    positivity
  linarith

private lemma exp_neg_lt_quad {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) < 1 - u + u ^ 2 / 2 := by
  let h₁ : ℝ → ℝ := fun t ↦ -1 + t + Real.exp (-t)
  have hh₁_deriv : ∀ t : ℝ, HasDerivAt h₁ (1 - Real.exp (-t)) t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ ↦ (-1 + s) + Real.exp (-s))
        ((0 + 1) + Real.exp (-t) * (-1)) t :=
      ((hasDerivAt_const t (-1 : ℝ)).add (hasDerivAt_id' t)).add
        ((hasDerivAt_id' t).neg.exp)
    refine hd.congr_deriv ?_
    ring
  have hh₁_mono : StrictMonoOn h₁ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hh₁_deriv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [(hh₁_deriv t).deriv]
        have ht_pos : 0 < t := by simpa [interior_Ici] using ht
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)])
  have hh₁_pos : ∀ t : ℝ, 0 < t → 0 < h₁ t := fun t ht ↦ by
    have h0 : h₁ 0 = 0 := by simp [h₁]
    rw [← h0]
    exact hh₁_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
  let h₂ : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hh₂_deriv : ∀ t : ℝ, HasDerivAt h₂ (h₁ t) t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s))
        ((0 - 1 + (2 * t ^ (2 - 1)) / 2) - Real.exp (-t) * (-1)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_id' t).neg.exp)
    refine hd.congr_deriv ?_
    simp only [h₁]
    ring
  have hh₂_mono : StrictMonoOn h₂ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hh₂_deriv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [(hh₂_deriv t).deriv]
        exact hh₁_pos t (by simpa [interior_Ici] using ht))
  have h0 : h₂ 0 = 0 := by simp [h₂]
  have hpos := hh₂_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu.le hu
  rw [h0] at hpos
  dsimp only [h₂] at hpos
  linarith

private lemma one_sub_mul_exp_bounds {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 1 / 4) :
    0 < 1 - (1 - u) * Real.exp u ∧ 1 - (1 - u) * Real.exp u ≤ u / 2 := by
  refine ⟨?_, ?_⟩
  · have hlt : 1 - u < Real.exp (-u) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')]
    have hmul : (1 - u) * Real.exp u < Real.exp (-u) * Real.exp u :=
      mul_lt_mul_of_pos_right hlt (Real.exp_pos u)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  · let k : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp t - (1 - t / 2)
    have hk_deriv : ∀ t : ℝ, HasDerivAt k (1 / 2 - t * Real.exp t) t := by
      intro t
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.exp s - (1 - s / 2))
          (((0 - 1) * Real.exp t + (1 - t) * Real.exp t) - (0 - 1 / 2)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul (Real.hasDerivAt_exp t)).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2))
      refine hd.congr_deriv ?_
      ring
    have hexp_lt2 : ∀ t : ℝ, t ≤ 1 / 4 → Real.exp t < 2 := by
      intro t ht
      have h1 : Real.exp t ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr ht
      have hpow : Real.exp (1 / 4 : ℝ) ^ 4 < (2 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp (1 / 4 : ℝ) < 2 :=
        (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide)).mp hpow
      exact lt_of_le_of_lt h1 h2
    have hk_mono : MonotoneOn k (Set.Icc 0 (1 / 4)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
        (fun t _ ↦ (hk_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hk_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hk_deriv t).deriv]
          have ht_mem := interior_subset ht
          have ht1 : t ≤ 1 / 4 := ht_mem.2
          have hexp := hexp_lt2 t ht1
          have hmul : t * Real.exp t ≤ (1 / 4 : ℝ) * 2 :=
            mul_le_mul ht1 hexp.le (Real.exp_pos t).le (by norm_num)
          linarith)
    have h0 : k 0 = 0 := by simp [k]
    have hle := hk_mono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu_pos.le, hu_le⟩ hu_pos.le
    rw [h0] at hle
    dsimp only [k] at hle
    linarith

private def nvASeq : ℕ → ℝ
  | 0 => 3 / 4
  | t + 1 => nvASeq t * Real.exp (1 - nvASeq t)

private lemma nvASeq_bounds :
    ∀ t : ℕ, 0 < nvASeq t ∧ nvASeq t < 1 ∧ 1 - nvASeq t ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by
  intro t
  induction t with
  | zero =>
    norm_num [nvASeq]
  | succ k ih =>
    rcases ih with ⟨hak_pos, hak_lt1, hak_rate⟩
    have huk_pos : 0 < 1 - nvASeq k := sub_pos.mpr hak_lt1
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have huk_le : 1 - nvASeq k ≤ 1 / 4 := by
      calc 1 - nvASeq k ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := hak_rate
        _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ = 1 / 4 := mul_one _
    obtain ⟨_, h2⟩ := one_sub_mul_exp_bounds huk_pos huk_le
    have ha_succ : nvASeq (k + 1) = nvASeq k * Real.exp (1 - nvASeq k) := rfl
    refine ⟨mul_pos hak_pos (Real.exp_pos _), ?_, ?_⟩
    · have : 1 - nvASeq (k + 1) = 1 - (1 - (1 - nvASeq k)) * Real.exp (1 - nvASeq k) := by
        rw [ha_succ]; ring
      linarith
    · have heq : 1 - nvASeq (k + 1) = 1 - (1 - (1 - nvASeq k)) * Real.exp (1 - nvASeq k) := by
        rw [ha_succ]; ring
      rw [heq]
      calc 1 - (1 - (1 - nvASeq k)) * Real.exp (1 - nvASeq k)
          ≤ (1 - nvASeq k) / 2 := h2
        _ ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) / 2 := div_le_div_of_nonneg_right hak_rate (by norm_num)
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by ring

private def nvRTRParams : RTRParams where
  delta0 := 2
  deltaBar := 4
  rhoPrime := 1 / 8
  omega1 := 1 / 4
  omega2 := 1 / 2
  tau1 := 1 / 4
  tau2 := 2
  hdelta0 := by norm_num
  hdelta0_le := by norm_num
  hrhoPrime_pos := by norm_num
  hrhoPrime_lt := by norm_num
  homega1_nonneg := by norm_num
  homega1_le_omega2 := by norm_num
  homega2_le_one := by norm_num
  htau1_pos := by norm_num
  htau1_le := by norm_num
  htau2_gt_one := by norm_num

private def nvTCgParams : TCgParams where
  delta := 2
  exponent := 1 / 2
  kappa := 1 / 2
  hdelta := by norm_num
  hexponent_pos := by norm_num
  hexponent_lt_one := by norm_num
  hkappa := by norm_num

private lemma nvMat_inv_mul_nvTan {a u : ℝ} (ha : a ≠ 0) :
    (nvMat a)⁻¹ * nvTan u = nvTan (u / a) := by
  rw [nvMat_inv ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, nvMat_apply, nvTan_apply] ; field_simp [ha]

private lemma spdInner_nvMat_nvTan {a u v : ℝ} (ha : a ≠ 0) :
    spdInner (nvMat a) (nvTan u) (nvTan v) = (u * v) / a ^ 2 := by
  rw [spdInner_def, Matrix.mul_assoc ((nvMat a)⁻¹ * nvTan u), nvMat_inv_mul_nvTan ha,
    nvMat_inv_mul_nvTan ha]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, nvTan_apply]
  norm_num
  ring

private lemma nv_tcg_step1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : V →ₗ[ℝ] V) (gNeg sGoal : V) (a : ℝ)
    (hgNeg_ne0 : ‖gNeg‖ ≠ 0)
    (hHp0 : H (-gNeg) = a⁻¹ • (-gNeg))
    (hcurv_pos : 0 < @inner ℝ V _ (-gNeg) (H (-gNeg)))
    (halpha_eq : @inner ℝ V _ gNeg gNeg / @inner ℝ V _ (-gNeg) (H (-gNeg)) = a)
    (hsNext_val : (0 : V) + a • (-gNeg) = sGoal)
    (hsGoal_lt2 : ‖sGoal‖ < 2)
    (ha_ne : a ≠ 0) :
    (tcgRun nvTCgParams H LinearMap.id gNeg 1).s = sGoal ∧
      (tcgRun nvTCgParams H LinearMap.id gNeg 1).halted = true := by
  have hnot_curv : ¬ (@inner ℝ V _ (-gNeg) (H (-gNeg)) ≤ 0) := not_le.mpr hcurv_pos
  have hnot_bound : ¬ (nvTCgParams.delta <
      ‖(0 : V) + (@inner ℝ V _ gNeg gNeg / @inner ℝ V _ (-gNeg) (H (-gNeg))) • (-gNeg)‖) := by
    rw [halpha_eq, hsNext_val]
    exact not_lt.mpr hsGoal_lt2.le
  have hrNext0 : gNeg + a • H (-gNeg) = 0 := by
    rw [hHp0, smul_smul, mul_inv_cancel₀ ha_ne, one_smul, add_neg_cancel]
  rw [tcgRun_def]
  dsimp only [Nat.repeat]
  rw [tcgStep_def]
  have hhalt0 : decide (‖gNeg‖ = 0) = false := decide_eq_false hgNeg_ne0
  simp only [hhalt0, Bool.false_eq_true, ↓reduceIte, LinearMap.id_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_curv,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_bound]
  simp_rw [halpha_eq]
  refine ⟨hsNext_val, ?_⟩
  rw [hrNext0, norm_zero, decide_eq_true_iff]
  exact mul_nonneg (norm_nonneg gNeg)
    (le_min (Real.rpow_nonneg (norm_nonneg gNeg) _) nvTCgParams.hkappa.le)

private lemma nat_repeat_succ_apply {α : Type*} (f : α → α) :
    ∀ (n : ℕ) (x : α), Nat.repeat f (n + 1) x = f (Nat.repeat f n x)
  | 0, _ => rfl
  | k + 1, x => by simp only [Nat.repeat]

private lemma nv_tcgRun_succ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H M : V →ₗ[ℝ] V) (g : V) (n : ℕ) :
    tcgRun prm H M g (n + 1) = tcgStep prm H M ‖g‖ (tcgRun prm H M g n) :=
  nat_repeat_succ_apply (tcgStep prm H M ‖g‖) n _

private lemma nv_tcg_step_exact (a : ℝ) (ha_pos : 0 < a) (ha_lt1 : a < 1)
    (hS : IsReformulatedParam (fun _ : Fin 2 ↦ nvMat a))
    (n : ℕ) (hn : 1 ≤ n) :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let gNeg : RiemTangent hS := -riemGradVec 1 1 1 nvPsi_posDef x hS (0 : Fin 1 → ℝ)
    let st := tcgRun nvTCgParams
      (riemHessNegOp (by omega : 1 ≤ 2) 1 1 nvPsi nvPsi_posDef.isHermitian.eq x hS
        (0 : Fin 1 → ℝ))
      LinearMap.id gNeg n
    ((fun _ : Fin 2 ↦ nvTan (a * (1 - a)), fun _ : Fin 1 ↦ 0)) = st.s.val := by
  dsimp only
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let H_t := riemHessNegOp (by omega : 1 ≤ 2) 1 1 nvPsi nvPsi_posDef.isHermitian.eq
    x hS (0 : Fin 1 → ℝ)
  let gNeg : RiemTangent hS := -riemGradVec 1 1 1 nvPsi_posDef x hS (0 : Fin 1 → ℝ)
  let sGoal : RiemTangent hS :=
    ⟨(fun _ : Fin 2 ↦ nvTan (a * (1 - a)), fun _ : Fin 1 ↦ 0), fun _ ↦ nvTan_isSymm _⟩
  have hgNeg_val : gNeg.val = (fun _ : Fin 2 ↦ nvTan (a - 1), fun _ : Fin 1 ↦ 0) := by
    rw [riemTangent_neg_val, riemGradVec_val]
    change -(riemGradPenalized 1 1 1 nvPsi x (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ)) = _
    rw [nvGrad_eq ha_pos]
    refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
    · ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [nvTan]
    · fin_cases r; simp
  have hp0_eq : (-gNeg).val = (fun _ : Fin 2 ↦ nvTan (1 - a), fun _ : Fin 1 ↦ 0) := by
    rw [riemTangent_neg_val, hgNeg_val]
    refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
    · ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [nvTan]
    · fin_cases r; simp
  have hgNeg_inner : @inner ℝ (RiemTangent hS) _ gNeg gNeg = 2 * ((1 - a) / a) ^ 2 := by
    rw [riemTangent_inner_eq, hgNeg_val]
    change riemInner (fun _ : Fin 2 ↦ nvMat a) (fun _ ↦ nvTan (a - 1))
      (fun _ ↦ nvTan (a - 1)) (fun _ ↦ 0) (fun _ ↦ 0) = _
    rw [riemInner_def]
    simp only [Fin.sum_univ_two, spdInner_nvMat_nvTan ha_ne, mul_zero]
    ring
  have hgNeg_norm_pos : 0 < ‖gNeg‖ := by
    rw [norm_pos_iff, ← inner_self_ne_zero (𝕜 := ℝ), hgNeg_inner]
    have hne : (1 - a) / a ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha_lt1.ne') ha_ne
    positivity
  have hgNeg_ne0 : ‖gNeg‖ ≠ 0 := hgNeg_norm_pos.ne'
  have hHp0 : H_t (-gNeg) = a⁻¹ • (-gNeg) := by
    refine RiemTangent.ext (Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_))
    · dsimp only [H_t]
      rw [riemTangent_smul_val]
      have hp0_1 : (-gNeg).val.1 = fun _ : Fin 2 ↦ nvTan (1 - a) := congrArg Prod.fst hp0_eq
      have hp0_2 : (-gNeg).val.2 = fun _ : Fin 1 ↦ 0 := congrArg Prod.snd hp0_eq
      change -(riemHessPenalized 1 1 nvPsi x (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ)
        (-gNeg).val.1 (-gNeg).val.2).1 l = (a⁻¹ • (-gNeg).val).1 l
      rw [hp0_1, hp0_2, nvHess_diag_eq ha_pos (1 - a)]
      change -(fun _ : Fin 2 ↦ nvTan (-((1 - a) / a)), (fun _ : Fin 1 ↦ (0 : ℝ))).1 l =
        a⁻¹ • (-gNeg).val.1 l
      rw [hp0_1]
      ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [nvTan, smul_eq_mul] <;> ring
    · dsimp only [H_t]
      rw [riemTangent_smul_val]
      have hp0_1 : (-gNeg).val.1 = fun _ : Fin 2 ↦ nvTan (1 - a) := congrArg Prod.fst hp0_eq
      have hp0_2 : (-gNeg).val.2 = fun _ : Fin 1 ↦ 0 := congrArg Prod.snd hp0_eq
      change -(riemHessPenalized 1 1 nvPsi x (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ)
        (-gNeg).val.1 (-gNeg).val.2).2 r = (a⁻¹ • (-gNeg).val).2 r
      rw [hp0_1, hp0_2, nvHess_diag_eq ha_pos (1 - a)]
      change -(fun _ : Fin 2 ↦ nvTan (-((1 - a) / a)), (fun _ : Fin 1 ↦ (0 : ℝ))).2 r =
        a⁻¹ • (-gNeg).val.2 r
      rw [hp0_2]
      fin_cases r; simp
  have hcurv_val : @inner ℝ (RiemTangent hS) _ (-gNeg) (H_t (-gNeg)) =
      a⁻¹ * (2 * ((1 - a) / a) ^ 2) := by
    rw [hHp0, inner_smul_right, inner_neg_left, inner_neg_right, neg_neg, hgNeg_inner]
  have hcurv_pos : 0 < @inner ℝ (RiemTangent hS) _ (-gNeg) (H_t (-gNeg)) := by
    rw [hcurv_val]
    have h1 : 0 < a⁻¹ := inv_pos.mpr ha_pos
    have h2 : 0 < ((1 - a) / a) ^ 2 := sq_pos_of_pos (div_pos (sub_pos.mpr ha_lt1) ha_pos)
    positivity
  have halpha_eq :
      @inner ℝ (RiemTangent hS) _ gNeg gNeg /
        @inner ℝ (RiemTangent hS) _ (-gNeg) (H_t (-gNeg)) = a := by
    rw [hgNeg_inner, hcurv_val]
    have h2 : (2 * ((1 - a) / a) ^ 2) ≠ 0 := by
      have : 0 < ((1 - a) / a) ^ 2 := sq_pos_of_pos (div_pos (sub_pos.mpr ha_lt1) ha_pos)
      positivity
    field_simp [ha_ne, h2]
  have hsNext_val : (0 + a • (-gNeg) : RiemTangent hS) = sGoal := by
    refine RiemTangent.ext (Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_))
    · rw [zero_add, riemTangent_smul_val, hp0_eq]
      ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;>
        simp [sGoal, nvTan, smul_eq_mul]
    · rw [zero_add, riemTangent_smul_val, hp0_eq]
      fin_cases r
      simp [sGoal]
  have hsGoal_inner : @inner ℝ (RiemTangent hS) _ sGoal sGoal = 2 * (1 - a) ^ 2 := by
    rw [riemTangent_inner_eq]
    change riemInner (fun _ : Fin 2 ↦ nvMat a) (fun _ ↦ nvTan (a * (1 - a)))
      (fun _ ↦ nvTan (a * (1 - a))) (fun _ ↦ 0) (fun _ ↦ 0) = _
    rw [riemInner_def]
    simp only [Fin.sum_univ_two, spdInner_nvMat_nvTan ha_ne, mul_zero]
    field_simp [ha_ne]
    ring
  have hsGoal_lt2 : ‖sGoal‖ < 2 := by
    have hsq : ‖sGoal‖ ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hsGoal_inner]
      have h1 : (1 - a) ^ 2 < 1 := by nlinarith
      linarith
    exact (sq_lt_sq₀ (norm_nonneg sGoal) (by norm_num)).mp hsq
  have hstep1 := nv_tcg_step1 H_t gNeg sGoal a hgNeg_ne0 hHp0 hcurv_pos halpha_eq
    hsNext_val hsGoal_lt2 ha_ne
  have hrun_ge : ∀ m : ℕ, (tcgRun nvTCgParams H_t LinearMap.id gNeg (1 + m)).s = sGoal ∧
      (tcgRun nvTCgParams H_t LinearMap.id gNeg (1 + m)).halted = true := by
    intro m
    induction m with
    | zero => simpa using hstep1
    | succ k ihk =>
      have hstep_eq : tcgRun nvTCgParams H_t LinearMap.id gNeg (1 + (k + 1)) =
          tcgStep nvTCgParams H_t LinearMap.id ‖gNeg‖
            (tcgRun nvTCgParams H_t LinearMap.id gNeg (1 + k)) := by
        rw [← add_assoc]
        exact nv_tcgRun_succ nvTCgParams H_t LinearMap.id gNeg (1 + k)
      rw [hstep_eq, tcgStep_def]
      simp only [ihk.2, ↓reduceIte]
      exact ⟨ihk.1, trivial⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [(hrun_ge m).1]

private lemma nv_rtr_step_update (t : ℕ) :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let SSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k _ ↦ nvMat (nvASeq k)
    let ηSeq : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let deltaSeq : ℕ → ℝ := fun _ ↦ 2
    let sSSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k _ ↦ nvTan (nvASeq k * (1 - nvASeq k))
    let sηSeq : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let g := riemGradPenalized 1 1 1 nvPsi x (SSeq t) (ηSeq t)
    let negGS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ -g.1 l
    let negGη : Fin 1 → ℝ := fun r ↦ -g.2 r
    let h := riemHessPenalized 1 1 nvPsi x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
    let negHS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ -h.1 l
    let negHη : Fin 1 → ℝ := fun r ↦ -h.2 r
    let fCur := -penalizedLogLik 1 1 1 nvPsi x (SSeq t) (ηSeq t)
    let ms := rtrQuadModel fCur (SSeq t) negGS negHS (sSSeq t) negGη negHη (sηSeq t)
    let predRed := fCur - ms
    let nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
    let fNext := -penalizedLogLik 1 1 1 nvPsi x nextCand.1 nextCand.2
    let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
    (deltaSeq (t + 1) =
      if rhoT < nvRTRParams.omega1 then nvRTRParams.tau1 * deltaSeq t
      else if nvRTRParams.omega2 < rhoT ∧
          riemNorm (SSeq t) (sSSeq t) (sηSeq t) = deltaSeq t then
        min (nvRTRParams.tau2 * deltaSeq t) nvRTRParams.deltaBar
      else deltaSeq t) ∧
    ((SSeq (t + 1), ηSeq (t + 1)) =
      if nvRTRParams.rhoPrime < rhoT then nextCand else (SSeq t, ηSeq t)) := by
  dsimp only
  set a : ℝ := nvASeq t
  have ha_pos : 0 < a := (nvASeq_bounds t).1
  have ha_lt1 : a < 1 := (nvASeq_bounds t).2.1
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let SSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k _ ↦ nvMat (nvASeq k)
  let ηSeq : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let deltaSeq : ℕ → ℝ := fun _ ↦ 2
  let sSSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k _ ↦ nvTan (nvASeq k * (1 - nvASeq k))
  let sηSeq : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  have hnext_eq : expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t) =
      (SSeq (t + 1), ηSeq (t + 1)) := by
    refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
    · simp only [expRetraction_def, SSeq, sSSeq]
      change nvMat a * NormedSpace.exp ((nvMat a)⁻¹ * nvTan (a * (1 - a))) =
        nvMat (nvASeq (t + 1))
      rw [nvMat_inv_mul_nvTan ha_ne, mul_div_cancel_left₀ _ ha_ne, exp_nvTan]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, nvMat_apply, nvASeq, a]
    · fin_cases r; simp [expRetraction_def, ηSeq, sηSeq]
  have hs_norm_lt2 : riemNorm (SSeq t) (sSSeq t) (sηSeq t) < 2 := by
    have hsq : riemNorm (SSeq t) (sSSeq t) (sηSeq t) ^ 2 < (2 : ℝ) ^ 2 := by
      have hnn : 0 ≤ riemInner (SSeq t) (sSSeq t) (sSSeq t) (sηSeq t) (sηSeq t) :=
        riemInner_nonneg (fun _ ↦ nvMat_posDef ha_pos) (fun _ ↦ nvTan_isSymm (a * (1 - a)))
          (fun _ ↦ (0 : ℝ))
      have ha_eq : nvASeq t = a := rfl
      rw [riemNorm_def, Real.sq_sqrt hnn, riemInner_def]
      simp only [SSeq, sSSeq, sηSeq, ha_eq, Fin.sum_univ_two, spdInner_nvMat_nvTan ha_ne,
        mul_zero, Finset.sum_const_zero, add_zero]
      have hinner_val :
          (a * (1 - a)) * (a * (1 - a)) / a ^ 2 + (a * (1 - a)) * (a * (1 - a)) / a ^ 2 =
            2 * (1 - a) ^ 2 := by
        field_simp [ha_ne]
        ring
      rw [hinner_val]
      have h1 : (1 - a) ^ 2 < 1 := by nlinarith
      linarith
    exact (sq_lt_sq₀ (by rw [riemNorm_def]; exact Real.sqrt_nonneg _) (by norm_num)).mp hsq
  have hs_norm_ne : riemNorm (SSeq t) (sSSeq t) (sηSeq t) ≠ deltaSeq t := hs_norm_lt2.ne
  have hpred_eq :
      -penalizedLogLik 1 1 1 nvPsi x (SSeq t) (ηSeq t) -
        rtrQuadModel (-penalizedLogLik 1 1 1 nvPsi x (SSeq t) (ηSeq t)) (SSeq t)
          (fun l ↦ -(riemGradPenalized 1 1 1 nvPsi x (SSeq t) (ηSeq t)).1 l)
          (fun l ↦ -(riemHessPenalized 1 1 nvPsi x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).1 l)
          (sSSeq t)
          (fun r ↦ -(riemGradPenalized 1 1 1 nvPsi x (SSeq t) (ηSeq t)).2 r)
          (fun r ↦ -(riemHessPenalized 1 1 nvPsi x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).2 r)
          (sηSeq t) =
        (1 - a) ^ 2 / a := by
    have hg1 : riemGradPenalized 1 1 1 nvPsi x (SSeq t) (ηSeq t) =
        (fun _ : Fin 2 ↦ nvTan (1 - a), fun _ : Fin 1 ↦ 0) := nvGrad_eq ha_pos
    have hh1 : riemHessPenalized 1 1 nvPsi x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t) =
        (fun _ : Fin 2 ↦ nvTan (-(a * (1 - a) / a)), fun _ : Fin 1 ↦ 0) :=
      nvHess_diag_eq ha_pos (a * (1 - a))
    have hg1_fst : (riemGradPenalized 1 1 1 nvPsi x (SSeq t) (ηSeq t)).1 =
        fun _ : Fin 2 ↦ nvTan (1 - a) := congrArg Prod.fst hg1
    have hg1_snd : (riemGradPenalized 1 1 1 nvPsi x (SSeq t) (ηSeq t)).2 =
        fun _ : Fin 1 ↦ 0 := congrArg Prod.snd hg1
    have hh1_fst : (riemHessPenalized 1 1 nvPsi x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).1 =
        fun _ : Fin 2 ↦ nvTan (-(a * (1 - a) / a)) := congrArg Prod.fst hh1
    have hh1_snd : (riemHessPenalized 1 1 nvPsi x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).2 =
        fun _ : Fin 1 ↦ 0 := congrArg Prod.snd hh1
    have ha_eq : nvASeq t = a := rfl
    have hneg1 : -nvTan (1 - a) = nvTan (-(1 - a)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nvTan]
    have hneg2 : -nvTan (-(a * (1 - a) / a)) = nvTan (a * (1 - a) / a) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nvTan]
    rw [rtrQuadModel_def, riemInner_def, riemInner_def]
    rw [hg1_fst, hg1_snd, hh1_fst, hh1_snd]
    dsimp only [SSeq, sSSeq]
    rw [ha_eq]
    simp only [hneg1, hneg2, Fin.sum_univ_two, spdInner_nvMat_nvTan ha_ne, neg_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    field_simp [ha_ne]
    ring
  have hpred_pos : 0 < (1 - a) ^ 2 / a := div_pos (sq_pos_of_pos (sub_pos.mpr ha_lt1)) ha_pos
  have hf_formula : ∀ r : ℝ, 0 < r →
      -penalizedLogLik 1 1 1 nvPsi x (fun _ : Fin 2 ↦ nvMat r) (0 : Fin 1 → ℝ) =
        Real.log (2 * Real.pi) + 2 * Real.log r + 2 * r⁻¹ + 1 -
          weightPenalty (K := 2) 1 (0 : Fin 1 → ℝ) := by
    intro r hr
    have hquad_y : augObs (0 : EuclideanSpace ℝ (Fin 1)) ⬝ᵥ
        ((nvMat r)⁻¹ *ᵥ augObs (0 : EuclideanSpace ℝ (Fin 1))) = 1 := by
      simp [nvMat_inv hr.ne', augObs_zero_dim1, dotProduct, mulVec, Fin.sum_univ_two, nvMat_apply]
    have hlog_comp : ∀ i : Fin 2,
        Real.log (∑ k : Fin 2,
          compDensity x (fun _ : Fin 2 ↦ nvMat r) (0 : Fin 1 → ℝ) i k) =
          -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log r := by
      intro i
      have hxi : x i = (0 : EuclideanSpace ℝ (Fin 1)) := rfl
      have hsum : ∑ k : Fin 2,
          compDensity x (fun _ : Fin 2 ↦ nvMat r) (0 : Fin 1 → ℝ) i k =
          (2 * Real.pi) ^ (-(1 : ℝ) / 2) * r ^ (-(1 : ℝ) / 2) := by
        simp only [compDensity_def, Fin.sum_univ_two, softmaxWeight_two_zero, qGaussian_def,
          Nat.cast_one, hxi, hquad_y]
        rw [nvMat_det]
        norm_num
        ring
      rw [hsum]
      have hpi : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have hrp : 0 < r ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hr _
      rw [Real.log_mul hpi.ne' hrp.ne', Real.log_rpow (by positivity), Real.log_rpow hr]
      ring
    have hmat_pen : matrixPenalty 1 1 nvPsi (nvMat r) =
        -(1 / 2 : ℝ) * Real.log r - r⁻¹ - 1 / 2 := by
      rw [matrixPenalty_def, nvMat_det, nvMat_inv hr.ne']
      have htr : (nvPsi * nvMat r⁻¹).trace = 2 * r⁻¹ + 1 := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, nvPsi_apply, nvMat_apply]
      rw [htr]
      ring
    rw [penalizedLogLik_def, reformulatedLogLik_def, totalPenalty_def]
    simp only [Fin.sum_univ_two]
    have hl0 : Real.log (compDensity x (fun _ : Fin 2 ↦ nvMat r) (0 : Fin 1 → ℝ) 0 0 +
        compDensity x (fun _ : Fin 2 ↦ nvMat r) (0 : Fin 1 → ℝ) 0 1) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log r := by
      simpa only [Fin.sum_univ_two] using hlog_comp 0
    have hl1 : Real.log (compDensity x (fun _ : Fin 2 ↦ nvMat r) (0 : Fin 1 → ℝ) 1 0 +
        compDensity x (fun _ : Fin 2 ↦ nvMat r) (0 : Fin 1 → ℝ) 1 1) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log r := by
      simpa only [Fin.sum_univ_two] using hlog_comp 1
    rw [hl0, hl1, hmat_pen]
    ring
  have ha_next_pos : 0 < nvASeq (t + 1) := (nvASeq_bounds (t + 1)).1
  have hf_diff :
      -penalizedLogLik 1 1 1 nvPsi x (SSeq t) (ηSeq t) -
        (-penalizedLogLik 1 1 1 nvPsi x (expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).1
          (expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)).2) =
        (2 / a) * (a ^ 2 - a + 1 - Real.exp (a - 1)) := by
    rw [hnext_eq]
    change -penalizedLogLik 1 1 1 nvPsi x (fun _ : Fin 2 ↦ nvMat a) (0 : Fin 1 → ℝ) -
      (-penalizedLogLik 1 1 1 nvPsi x (fun _ : Fin 2 ↦ nvMat (nvASeq (t + 1))) (0 : Fin 1 → ℝ)) =
      _
    rw [hf_formula a ha_pos, hf_formula (nvASeq (t + 1)) ha_next_pos]
    have ha_succ : nvASeq (t + 1) = a * Real.exp (1 - a) := rfl
    rw [ha_succ, Real.log_mul ha_ne (Real.exp_pos _).ne', Real.log_exp, mul_inv,
      ← Real.exp_neg, neg_sub]
    field_simp [ha_ne]
    ring
  have hgt_pred :
      (1 - a) ^ 2 / a < (2 / a) * (a ^ 2 - a + 1 - Real.exp (a - 1)) := by
    have hexp := exp_neg_lt_quad (sub_pos.mpr ha_lt1)
    have hnum : (1 - a) ^ 2 < 2 * (a ^ 2 - a + 1 - Real.exp (a - 1)) := by
      have heq : Real.exp (-(1 - a)) = Real.exp (a - 1) := by ring_nf
      rw [heq] at hexp
      linarith
    calc (1 - a) ^ 2 / a < (2 * (a ^ 2 - a + 1 - Real.exp (a - 1))) / a :=
          div_lt_div_of_pos_right hnum ha_pos
      _ = (2 / a) * (a ^ 2 - a + 1 - Real.exp (a - 1)) := by ring
  have hrho_gt1 :
      1 < if (1 - a) ^ 2 / a = 0 then 0 else
        ((2 / a) * (a ^ 2 - a + 1 - Real.exp (a - 1))) / ((1 - a) ^ 2 / a) := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpred_pos.ne']
    exact (one_lt_div hpred_pos).mpr hgt_pred
  have hrho_not_lt_w1 : ¬ ((if (1 - a) ^ 2 / a = 0 then 0 else
      ((2 / a) * (a ^ 2 - a + 1 - Real.exp (a - 1))) / ((1 - a) ^ 2 / a)) <
      nvRTRParams.omega1) := by
    have hw1 : nvRTRParams.omega1 < 1 := by norm_num [nvRTRParams]
    linarith
  have hrho_gt_rhoPrime : nvRTRParams.rhoPrime < if (1 - a) ^ 2 / a = 0 then 0 else
      ((2 / a) * (a ^ 2 - a + 1 - Real.exp (a - 1))) / ((1 - a) ^ 2 / a) := by
    have hrp : nvRTRParams.rhoPrime < 1 := by norm_num [nvRTRParams]
    linarith
  change _ ∧ _
  rw [hpred_eq, hf_diff]
  refine ⟨?_, ?_⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrho_not_lt_w1,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs_norm_ne]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrho_gt_rhoPrime h, hnext_eq]

/-- **Joint Non-Vacuity Witness for Theorems 5 and 6 (`Chapters/RNTR.tex`)**:
There exist concrete parameters ($d = 1, K = 2, m = 2, \rho = \beta = \zeta = 1,
\Psi = \mathrm{diag}(2, 1) \succ 0, x_0 = x_1 = (0)$), a nondegenerate local minimizer
$(S^*, \eta^*) = ((I_2, I_2), (0))$ of $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$, and a
non-stationary Algorithm 1 trajectory $(\theta^t, \Delta_t, s^t)_{t \in \mathbb{N}}$ starting at
$S^0 = (\mathrm{diag}(3/4, 1), \mathrm{diag}(3/4, 1)), \eta^0 = (0)$ with unpreconditioned tCG
subproblem solves (`MOp = id`, `nSteps t = Module.finrank ℝ (RiemTangent hS_t)`) that
simultaneously satisfies every hypothesis of **Theorem 5**
(`tendsto_riemGradPenalized_norm_zero_of_isRTRSequence`) and **Theorem 6**
(`local_superlinear_convergence_rtr_tcg`), while being non-stationary at $t = 0$. -/
theorem rtr_nonvacuity_witness :
    ∃ (p : RTRParams) (Ψ : Matrix (Fin 2) (Fin 2) ℝ) (hΨ : Ψ.PosDef)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (SStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (ηStar : Fin 1 → ℝ)
      (cCauchy : ℝ)
      (SSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (ηSeq : ℕ → Fin 1 → ℝ) (deltaSeq : ℕ → ℝ)
      (sSSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (sηSeq : ℕ → Fin 1 → ℝ)
      (tcgPrm : ℕ → TCgParams)
      (nSteps : ℕ → ℕ)
      (ε C : ℝ) (τSeq : ℕ → ℝ),
      p.rhoPrime < p.omega1 ∧ p.omega1 < 1 ∧
      IsNondegenerateLocalMin 1 1 1 Ψ x SStar ηStar ∧
      IsRTRSequence p 1 1 1 Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq ∧
      (∀ t : ℕ, (tcgPrm t).delta = deltaSeq t) ∧
      (∀ t : ℕ, (tcgPrm t).exponent = 1 / 2) ∧
      (∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)),
        Module.finrank ℝ (RiemTangent hS_t) ≤ nSteps t) ∧
      (∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)),
        let gNeg : RiemTangent hS_t := -riemGradVec 1 1 1 hΨ x hS_t (ηSeq t)
        let st := tcgRun (tcgPrm t)
          (riemHessNegOp (by omega : 1 ≤ 2) 1 1 Ψ hΨ.isHermitian.eq x hS_t (ηSeq t))
          LinearMap.id gNeg (nSteps t)
        (sSSeq t, sηSeq t) = st.s.val) ∧
      0 < ε ∧ 0 < C ∧
      (∀ (t : ℕ) (j : Fin 2), ε < softmaxWeight (ηSeq t) j) ∧
      (∀ t : ℕ, 0 < τSeq t) ∧ (∀ t : ℕ, τSeq t < C) ∧
      (∀ (t : ℕ) (j : Fin 2), ‖SSeq t j‖ ≤ τSeq t * ‖Ψ‖) ∧
      Tendsto (fun t ↦ (SSeq t, ηSeq t)) atTop (𝓝 (SStar, ηStar)) ∧
      SSeq 0 ≠ SStar ∧
      riemGradPenalized 1 1 1 Ψ x (SSeq 0) (ηSeq 0) ≠ 0 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let SStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ nvMat 1
  let ηStar : Fin 1 → ℝ := fun _ ↦ 0
  have hSStar : IsReformulatedParam SStar := fun _ ↦ nvMat_posDef zero_lt_one
  have hstat : riemGradPenalized 1 1 1 nvPsi x SStar ηStar = 0 := by
    change riemGradPenalized 1 1 1 nvPsi x
      (fun _ : Fin 2 ↦ nvMat 1) (0 : Fin 1 → ℝ) = 0
    rw [nvGrad_eq zero_lt_one]
    refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
    · ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [nvTan]
    · fin_cases r; rfl
  have hloc : IsLocalMinOn
      (fun θ : (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) × (Fin 1 → ℝ) ↦
        -penalizedLogLik 1 1 1 nvPsi x θ.1 θ.2)
      {θ | IsReformulatedParam θ.1} (SStar, ηStar) :=
    isLocalMinOn_of_grad_eq_zero_of_hess_pos (by omega : 1 ≤ 2) nvPsi x hSStar ηStar hstat
      (by norm_num : (0 : ℝ) < 1 / 4) nvHess_at_one_coercive
  have hnondeg_ker : ∀ (ξS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (ξη : Fin 1 → ℝ),
      IsTangentVec ξS → riemHessPenalized 1 1 nvPsi x SStar ηStar ξS ξη = 0 →
        ξS = 0 ∧ ξη = 0 := by
    intro ξS ξη hξS hhess0
    have hlow := nvHess_at_one_coercive ξS ξη hξS
    have hinner0 :
        (let h := riemHessPenalized 1 1 nvPsi (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          (fun _ : Fin 2 ↦ nvMat 1) (0 : Fin 1 → ℝ) ξS ξη
         riemInner (fun _ : Fin 2 ↦ nvMat 1) (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) = 0 := by
      dsimp only
      change (let h := riemHessPenalized 1 1 nvPsi x SStar ηStar ξS ξη
        riemInner SStar (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) = 0
      rw [hhess0]
      simp [riemInner_def, spdInner_def]
    rw [hinner0] at hlow
    have hnorm0 : riemNorm SStar ξS ξη = 0 := by
      have hsq0 : riemNorm SStar ξS ξη ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hin0 : riemInner SStar ξS ξS ξη ξη = 0 := by
      have h1 : Real.sqrt (riemInner SStar ξS ξS ξη ξη) = 0 := by
        simpa only [riemNorm_def] using hnorm0
      rw [← Real.sq_sqrt (riemInner_nonneg hSStar hξS ξη), h1, sq, mul_zero]
    exact (riemInner_eq_zero_iff hSStar hξS ξη).mp hin0
  have hmin : IsNondegenerateLocalMin 1 1 1 nvPsi x SStar ηStar :=
    ⟨hSStar, hloc, hnondeg_ker⟩
  let SSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun t _ ↦ nvMat (nvASeq t)
  let ηSeq : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let deltaSeq : ℕ → ℝ := fun _ ↦ 2
  let sSSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t _ ↦ nvTan (nvASeq t * (1 - nvASeq t))
  let sηSeq : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let tcgPrm : ℕ → TCgParams := fun _ ↦ nvTCgParams
  let nSteps : ℕ → ℕ := fun _ ↦ Module.finrank ℝ (tangentSubmodule 1 2)
  have hnSteps_pos : ∀ t : ℕ, 1 ≤ nSteps t := fun _ ↦
    finrank_tangentSubmodule_pos (by omega : 1 ≤ 2)
  have hS_seq_pd : ∀ t : ℕ, IsReformulatedParam (SSeq t) := fun t _ ↦
    nvMat_posDef (nvASeq_bounds t).1
  have hrtr : IsRTRSequence nvRTRParams 1 1 1 nvPsi x (1 / 2) SSeq ηSeq deltaSeq sSSeq sηSeq :=
    isRTRSequence_of_tcgRun (by omega : 1 ≤ 2) nvRTRParams 1 1 1 nvPsi_posDef x SSeq ηSeq deltaSeq
      sSSeq sηSeq rfl (hS_seq_pd 0) tcgPrm (fun _ ↦ rfl) nSteps hnSteps_pos
      (fun t hS_t ↦ nv_tcg_step_exact (nvASeq t) (nvASeq_bounds t).1 (nvASeq_bounds t).2.1
        hS_t (nSteps t) (hnSteps_pos t))
      nv_rtr_step_update
  have hconv_a : Tendsto nvASeq atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow_tend : Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using h1.const_mul (1 / 4 : ℝ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hpow_tend
    rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (nvASeq_bounds t).2.1), neg_sub]
    exact (nvASeq_bounds t).2.2
  have hconv : Tendsto (fun t ↦ (SSeq t, ηSeq t)) atTop (𝓝 (SStar, ηStar)) := by
    have hS_cont : Continuous (fun a : ℝ ↦ (fun _ : Fin 2 ↦ nvMat a)) := by
      refine continuous_pi fun _ ↦ continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [nvMat] <;> continuity
    have hS_tend : Tendsto SSeq atTop (𝓝 SStar) := by
      simpa only [Function.comp_def, SSeq, SStar] using (hS_cont.tendsto 1).comp hconv_a
    have hη_tend : Tendsto ηSeq atTop (𝓝 ηStar) := tendsto_const_nhds
    exact hS_tend.prodMk_nhds hη_tend
  have hS0_ne : SSeq 0 ≠ SStar := by
    intro h0
    have h00 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [SSeq, SStar, nvMat, nvASeq] at h00
    norm_num at h00
  have hgrad0_ne : riemGradPenalized 1 1 1 nvPsi x (SSeq 0) (ηSeq 0) ≠ 0 := by
    intro h0
    have h1 : riemGradPenalized 1 1 1 nvPsi x (SSeq 0) (ηSeq 0) =
        (fun _ : Fin 2 ↦ nvTan (1 - (3 / 4 : ℝ)), fun _ : Fin 1 ↦ 0) :=
      nvGrad_eq (by norm_num : (0 : ℝ) < 3 / 4)
    rw [h1] at h0
    have h00 := congrFun (congrFun (congrFun (congrArg Prod.fst h0) 0) 0) 0
    simp [nvTan] at h00
    norm_num at h00
  refine ⟨nvRTRParams, nvPsi, nvPsi_posDef, x, SStar, ηStar, 1 / 2, SSeq, ηSeq, deltaSeq, sSSeq,
    sηSeq, tcgPrm, nSteps, 1 / 4, 2, fun _ ↦ 1, by norm_num [nvRTRParams],
    by norm_num [nvRTRParams], hmin, hrtr, fun _ ↦ rfl, fun _ ↦ rfl,
    fun t hS_t ↦ le_of_eq (finrank_riemTangent hS_t),
    fun t hS_t ↦ nv_tcg_step_exact (nvASeq t) (nvASeq_bounds t).1 (nvASeq_bounds t).2.1
      hS_t (nSteps t) (hnSteps_pos t),
    by norm_num, by norm_num,
    fun t j ↦ by
      have h0 : ηSeq t = (0 : Fin 1 → ℝ) := rfl
      rw [h0, softmaxWeight_two_zero]
      norm_num,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num,
    fun t j ↦ ?_, hconv, hS0_ne, hgrad0_ne⟩
  rw [nvPsi_opNorm, one_mul]
  have hle1 : ‖SSeq t j‖ ≤ 1 := nvMat_opNorm (nvASeq_bounds t).1 (nvASeq_bounds t).2.1.le
  linarith

end RTRNonvacuity

end Papers.arxiv_2104_14957
