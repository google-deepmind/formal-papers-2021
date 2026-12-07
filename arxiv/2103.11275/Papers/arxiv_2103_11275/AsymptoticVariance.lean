module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2103_11275.AsymptoticLinearization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2103_11275.ConsistencyBounds
import Papers.arxiv_2103_11275.SigmoidApproximation
import Papers.arxiv_2103_11275.VariationalOptimum

/-!
# Asymptotic M-Estimator Variance Expansion, Joint Witness, and End-to-End ANN Bound

Non-asymptotic `O((min(n, m))^{-3/2})` variance error bound and `o(1 / min(n, m))` asymptotic
M-estimator variance expansion matching Proposition 2 (``,
``), together with a continuous non-atomic correlated joint model witness on
`ℝ × ℝ` verifying all standing regularity hypotheses jointly, and an end-to-end three-layer
sigmoid `NeuralNetwork.ANN` consistency corollary (``,
``) for *Self-supervised Representation Learning with Relative Predictive
Coding* (`arXiv:2103.11275v3`).

## Main declarations

- `Papers.arxiv_2103_11275.abs_variance_jRPCEmpirical_sub_asymptotic_le`:
  explicit `O((min(n, m))^{-3/2})` non-asymptotic approximation error between `Var[jRPCEmpirical]`
  and the asymptotic variance `(1 / n) Var_{P_XY}[posQuadTerm β ∘ r_{α,β,γ}] +
  (1 / m) Var_{P_X ⊗ P_Y}[negQuadTerm α γ ∘ r_{α,β,γ}]`.
- `Papers.arxiv_2103_11275.variance_jRPCEmpirical_asymptotic_eq`,
  `Papers.arxiv_2103_11275.variance_jRPCEmpirical_asymptotic_le`:
  `o(1 / min(n, m))` asymptotic variance expansion and upper bound by `posVarianceBound` and
  `negVarianceBound` along `Filter.atTop ×ˢ Filter.atTop`.
- `Papers.arxiv_2103_11275.exists_joint_rpc_model_witness`:
  concrete non-atomic positively correlated model on `ℝ × ℝ` with a smooth bounded identifiable
  critic family on `Fin 1 → ℝ` jointly witnessing all regularity, well-specification,
  identifiability, and strict positivity hypotheses.
- `Papers.arxiv_2103_11275.jRPCEmpirical_sigmoid_ann_consistency_bound`:
  end-to-end finite-sample consistency and universal-approximation bound for canonical three-layer
  `Real.sigmoid` `NeuralNetwork.ANN` critics on compact Euclidean ball domains.
- `Papers.arxiv_2103_11275.exists_counterexample_proof_prop2_rearrangement`:
  concrete non-atomic correlated witness refuting the unnumbered rearrangement display
  `+ (1 / m) ∑_{j=m}^n` in `sections/proofs/proof_prop2.tex`.

## Source correspondence

- `sections/2_method.tex` (``, ``),
  `sections/proofs/proof_prop1.tex` (``, ``,
  ``), `sections/proofs/proof_prop2_asymp.tex` (``,
  ``, ``, ``), and
  `sections/proofs/proof_prop2.tex` in `arXiv:2103.11275v3`.

## Formalization Notes

None in `proof_prop2_asymp.tex`; regular M-estimation conditions (`Theorem 5.23` in Van der Vaart
2000) are formalized explicitly via compactness, parameter smoothness, boundedness, `a.e.`
well-specification, and quadratic `L²(P_X ⊗ P_Y)` identifiability. For the approximation-bias term
in `jRPCEmpirical_sigmoid_ann_consistency_bound` and
`exists_counterexample_proof_prop2_rearrangement`, see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_11275

open Filter MeasureTheory ProbabilityTheory NeuralNetwork Set
open scoped Asymptotics BigOperators ENNReal NNReal Topology

/-! ### 1. Asymptotic Variance Expansion (``, ``) -/

section AsymptoticVarianceExpansion

/-- Exact `O((min(n, m))^{-3/2})` non-asymptotic approximation error between `Var[jRPCEmpirical]`
and the oracle asymptotic variance `(1 / n) * Var_{P_XY}[posQuadTerm β ∘ r_{α,β,γ}] +
(1 / m) * Var_{P_X ⊗ P_Y}[negQuadTerm α γ ∘ r_{α,β,γ}]`. -/
theorem abs_variance_jRPCEmpirical_sub_asymptotic_le {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {α β γ ρ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {Θ : Set E} (hΘ : IsCompact Θ) {θStar : E} (hθStar : θStar ∈ Θ)
    {F : E → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ)
    (hSpec : F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY)
    (hIdent : ∀ θ ∈ Θ, κ * dist θ θStar ^ 2 ≤ ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd P_XY) :
    ∃ C > 0, ∀ {n m : ℕ}, 0 < n → 0 < m →
      |variance (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
            jRPCEmpirical α β γ Θ F s.1 s.2) (rpcSampleMeasure n m P_XY) -
          ((1 / (n : ℝ)) *
              variance (fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z)) P_XY +
            (1 / (m : ℝ)) *
              variance (fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z))
                (marginalProd P_XY))| ≤
        C / ((min n m : ℝ) * √(min n m : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hlin⟩ := integral_sq_jRPCEmpirical_sub_optimal_le hac hα hβ hγ hρ hκ
    hΘ hθStar hBounded hSmooth hSpec hIdent
  set V_tot : ℝ := posVarianceBound α β γ + negVarianceBound α β γ
  have hV_pos : 0 < V_tot := add_pos (posVarianceBound_pos α hβ γ)
    (negVarianceBound_pos hα.le hβ hγ)
  set C_err : ℝ := 2 * √(V_tot * C₀) + C₀
  have hCerr_pos : 0 < C_err := by positivity
  refine ⟨C_err, hCerr_pos, fun {n m} hn hm ↦ ?_⟩
  set μ := rpcSampleMeasure n m P_XY
  set J : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ := fun s ↦
    jRPCEmpirical α β γ Θ F s.1 s.2
  set S : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ := fun s ↦
    rpcEmpiricalScore α β γ s.1 s.2 (F θStar)
  set R : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ := fun s ↦ J s - S s
  have hFStar := isBoundedCriticFamily_iff.mp hBounded θStar hθStar
  have hS_lp : MemLp S 2 μ :=
    memLp_two_rpcEmpiricalScore hα.le hβ hγ P_XY hFStar.1 hFStar.2 hn hm
  have hJ_lp : MemLp J 2 μ :=
    memLp_two_jRPCEmpirical hα.le hβ hγ hρ.le P_XY hΘ ⟨θStar, hθStar⟩ hBounded hSmooth hn hm
  have hR_lp : MemLp R 2 μ := hJ_lp.sub hS_lp
  have hJ_eq : J = S + R := by ext s; dsimp only [R, Pi.add_apply]; ring
  have hvar_add : variance J μ = variance S μ + 2 * covariance S R μ + variance R μ := by
    rw [hJ_eq, variance_add hS_lp hR_lp]
  have hasym_eq : variance S μ =
      (1 / (n : ℝ)) * variance (fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z)) P_XY +
        (1 / (m : ℝ)) *
          variance (fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z))
            (marginalProd P_XY) := by
    rw [variance_rpcEmpiricalScore_eq hα.le hβ hγ hn hm P_XY hFStar.1 hFStar.2]
    have hpos_ae : (fun z ↦ posQuadTerm β (F θStar z)) =ᵐ[P_XY]
        fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z) :=
      (hac.ae_eq hSpec).mono fun z hz ↦ by dsimp only; rw [hz]
    have hneg_ae : (fun z ↦ negQuadTerm α γ (F θStar z)) =ᵐ[marginalProd P_XY]
        fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z) :=
      hSpec.mono fun z hz ↦ by dsimp only; rw [hz]
    rw [variance_congr hpos_ae, variance_congr hneg_ae]
  set n' : ℝ := (min n m : ℝ)
  have hn'_ge1 : (1 : ℝ) ≤ n' := by
    dsimp only [n']
    exact_mod_cast le_min (Nat.succ_le_iff.mpr hn) (Nat.succ_le_iff.mpr hm)
  have hn'_pos : 0 < n' := lt_of_lt_of_le zero_lt_one hn'_ge1
  have hsqrt_ge1 : (1 : ℝ) ≤ √n' := Real.one_le_sqrt.mpr hn'_ge1
  have hVarS_le : variance S μ ≤ V_tot / n' := by
    have h1 := variance_rpcEmpiricalScore_le hα.le hβ hγ hn hm P_XY hFStar.1 hFStar.2
    have hn_inv : 1 / (n : ℝ) ≤ 1 / n' :=
      one_div_le_one_div_of_le hn'_pos (by dsimp only [n']; exact_mod_cast min_le_left n m)
    have hm_inv : 1 / (m : ℝ) ≤ 1 / n' :=
      one_div_le_one_div_of_le hn'_pos (by dsimp only [n']; exact_mod_cast min_le_right n m)
    have hpos_le : (1 / (n : ℝ)) * posVarianceBound α β γ ≤ (1 / n') * posVarianceBound α β γ :=
      mul_le_mul_of_nonneg_right hn_inv (posVarianceBound_pos α hβ γ).le
    have hneg_le : (1 / (m : ℝ)) * negVarianceBound α β γ ≤ (1 / n') * negVarianceBound α β γ :=
      mul_le_mul_of_nonneg_right hm_inv (negVarianceBound_pos hα.le hβ hγ).le
    calc variance S μ
        ≤ (1 / (n : ℝ)) * posVarianceBound α β γ + (1 / (m : ℝ)) * negVarianceBound α β γ := h1
      _ ≤ (1 / n') * posVarianceBound α β γ + (1 / n') * negVarianceBound α β γ :=
          add_le_add hpos_le hneg_le
      _ = V_tot / n' := by dsimp only [V_tot]; ring
  have hVarR_le : variance R μ ≤ C₀ / n' ^ 2 :=
    (variance_le_expectation_sq hR_lp.aestronglyMeasurable).trans (hlin hn hm)
  have hVarR_le_32 : variance R μ ≤ C₀ / (n' * √n') := by
    refine hVarR_le.trans (div_le_div_of_nonneg_left hC₀_pos.le (by positivity) ?_)
    have hsqrt_le : √n' ≤ n' := by nlinarith [hsqrt_ge1, Real.sq_sqrt hn'_pos.le]
    nlinarith [hn'_pos.le, hsqrt_le]
  have hCov_le : |covariance S R μ| ≤ √(V_tot * C₀) / (n' * √n') := by
    have hcs := abs_covariance_le_sqrt_variance_mul hS_lp hR_lp
    have hs1 : √(variance S μ) ≤ √(V_tot / n') := Real.sqrt_le_sqrt hVarS_le
    have hs2 : √(variance R μ) ≤ √(C₀ / n' ^ 2) := Real.sqrt_le_sqrt hVarR_le
    have hs2_eq : √(C₀ / n' ^ 2) = √C₀ / n' := by
      rw [Real.sqrt_div hC₀_pos.le, Real.sqrt_sq hn'_pos.le]
    have hs1_eq : √(V_tot / n') = √V_tot / √n' := Real.sqrt_div hV_pos.le n'
    calc |covariance S R μ|
        ≤ √(variance S μ) * √(variance R μ) := hcs
      _ ≤ √(V_tot / n') * √(C₀ / n' ^ 2) :=
          mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (√V_tot / √n') * (√C₀ / n') := by rw [hs1_eq, hs2_eq]
      _ = √(V_tot * C₀) / (n' * √n') := by
          rw [div_mul_div_comm, ← Real.sqrt_mul hV_pos.le, mul_comm √n' n']
  have hdiff_eq : variance J μ -
      ((1 / (n : ℝ)) * variance (fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z)) P_XY +
        (1 / (m : ℝ)) *
          variance (fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z))
            (marginalProd P_XY)) =
      2 * covariance S R μ + variance R μ := by
    rw [hvar_add, hasym_eq]; ring
  rw [hdiff_eq]
  calc |2 * covariance S R μ + variance R μ|
      ≤ |2 * covariance S R μ| + |variance R μ| := abs_add_le _ _
    _ = 2 * |covariance S R μ| + variance R μ := by
        rw [abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (variance_nonneg R μ)]
    _ ≤ 2 * (√(V_tot * C₀) / (n' * √n')) + C₀ / (n' * √n') :=
        add_le_add (mul_le_mul_of_nonneg_left hCov_le (by norm_num)) hVarR_le_32
    _ = C_err / (n' * √n') := by dsimp only [C_err]; ring

/-- **Asymptotic Variance Expansion (``, ``):**
along `Filter.atTop ×ˢ Filter.atTop`, the empirical estimator variance `Var[jRPCEmpirical]`
equals `(1 / n) Var_{P_XY}[posQuadTerm β ∘ r_{α,β,γ}] + (1 / m) Var_{P_X ⊗ P_Y}[negQuadTerm α γ ∘
r_{α,β,γ}] + o(1 / min(n, m))`. -/
theorem variance_jRPCEmpirical_asymptotic_eq {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {α β γ ρ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {Θ : Set E} (hΘ : IsCompact Θ) {θStar : E} (hθStar : θStar ∈ Θ)
    {F : E → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ)
    (hSpec : F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY)
    (hIdent : ∀ θ ∈ Θ, κ * dist θ θStar ^ 2 ≤ ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd P_XY) :
    (fun p : ℕ × ℕ ↦
        variance (fun s : (Fin p.1 → 𝒳 × 𝒴) × (Fin p.2 → 𝒳 × 𝒴) ↦
            jRPCEmpirical α β γ Θ F s.1 s.2) (rpcSampleMeasure p.1 p.2 P_XY) -
          ((1 / (p.1 : ℝ)) *
              variance (fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z)) P_XY +
            (1 / (p.2 : ℝ)) *
              variance (fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z))
                (marginalProd P_XY))) =o[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦ 1 / (min p.1 p.2 : ℝ) := by
  obtain ⟨C, hC_pos, hbound⟩ := abs_variance_jRPCEmpirical_sub_asymptotic_le hac hα hβ hγ hρ hκ
    hΘ hθStar hBounded hSmooth hSpec hIdent
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((C / c) ^ 2))
  have hN_ge1 : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0
    have h1 : (1 : ℝ) ≤ max 1 ((C / c) ^ 2) := le_max_left _ _
    linarith [hN]
  have hN_sq : (C / c) ^ 2 ≤ (N : ℝ) := (le_max_right (1 : ℝ) _).trans hN.le
  rw [Filter.Eventually, Filter.mem_prod_iff]
  refine ⟨Set.Ici N, Filter.Ici_mem_atTop N, Set.Ici N, Filter.Ici_mem_atTop N, ?_⟩
  rintro ⟨n, m⟩ ⟨hnN, hmN⟩
  change N ≤ n at hnN
  change N ≤ m at hmN
  have hminN : N ≤ min n m := le_min hnN hmN
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_le_iff.mp hN_ge1) hnN
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_le_iff.mp hN_ge1) hmN
  have hmin_pos : (0 : ℝ) < (min n m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.succ_le_iff.mp hN_ge1) hminN
  have hsqrt_ge : C / c ≤ √(min n m : ℝ) := by
    have hle : (C / c) ^ 2 ≤ (min n m : ℝ) := hN_sq.trans (by exact_mod_cast hminN)
    exact (Real.sqrt_sq (div_nonneg hC_pos.le hc.le)).symm.trans_le (Real.sqrt_le_sqrt hle)
  have hsqrt_pos : 0 < √(min n m : ℝ) := Real.sqrt_pos.mpr hmin_pos
  have hc_ge : C / √(min n m : ℝ) ≤ c := (div_le_iff₀ hsqrt_pos).mpr
    (((div_le_iff₀ hc).mp hsqrt_ge).trans_eq (mul_comm _ _))
  have hnorm_rhs : ‖(1 : ℝ) / (min n m : ℝ)‖ = 1 / (min n m : ℝ) := by
    rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Set.mem_ofPred_eq]
  rw [Real.norm_eq_abs, hnorm_rhs]
  refine (hbound hn_pos hm_pos).trans ?_
  calc C / ((min n m : ℝ) * √(min n m : ℝ))
      = (C / √(min n m : ℝ)) * (1 / (min n m : ℝ)) := by ring
    _ ≤ c * (1 / (min n m : ℝ)) := mul_le_mul_of_nonneg_right hc_ge (by positivity)

/-- **Combined Asymptotic Variance Identity and Uniform Upper Bound (``,
``):** there exists `rem =o(1 / min(n, m))` such that for all `n, m > 0`,
`Var[jRPCEmpirical]` satisfies both the exact asymptotic decomposition and the uniform upper bound
by `(1 / n) * posVarianceBound α β γ + (1 / m) * negVarianceBound α β γ + rem (n, m)`. -/
theorem variance_jRPCEmpirical_asymptotic_le {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {α β γ ρ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {Θ : Set E} (hΘ : IsCompact Θ) {θStar : E} (hθStar : θStar ∈ Θ)
    {F : E → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ)
    (hSpec : F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY)
    (hIdent : ∀ θ ∈ Θ, κ * dist θ θStar ^ 2 ≤ ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd P_XY) :
    ∃ rem : ℕ × ℕ → ℝ,
      (rem =o[Filter.atTop ×ˢ Filter.atTop] fun p : ℕ × ℕ ↦ 1 / (min p.1 p.2 : ℝ)) ∧
      ∀ {n m : ℕ}, 0 < n → 0 < m →
        variance (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
            jRPCEmpirical α β γ Θ F s.1 s.2) (rpcSampleMeasure n m P_XY) =
          (1 / (n : ℝ)) *
              variance (fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z)) P_XY +
            (1 / (m : ℝ)) *
              variance (fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z))
                (marginalProd P_XY) +
            rem (n, m) ∧
        variance (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
            jRPCEmpirical α β γ Θ F s.1 s.2) (rpcSampleMeasure n m P_XY) ≤
          (1 / (n : ℝ)) * posVarianceBound α β γ + (1 / (m : ℝ)) * negVarianceBound α β γ +
            rem (n, m) := by
  let rem : ℕ × ℕ → ℝ := fun p ↦
    variance (fun s : (Fin p.1 → 𝒳 × 𝒴) × (Fin p.2 → 𝒳 × 𝒴) ↦
        jRPCEmpirical α β γ Θ F s.1 s.2) (rpcSampleMeasure p.1 p.2 P_XY) -
      ((1 / (p.1 : ℝ)) *
          variance (fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z)) P_XY +
        (1 / (p.2 : ℝ)) *
          variance (fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z))
            (marginalProd P_XY))
  refine ⟨rem, variance_jRPCEmpirical_asymptotic_eq hac hα hβ hγ hρ hκ hΘ hθStar hBounded
    hSmooth hSpec hIdent, fun {n m} hn hm ↦ ?_⟩
  have heq : variance (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        jRPCEmpirical α β γ Θ F s.1 s.2) (rpcSampleMeasure n m P_XY) =
      (1 / (n : ℝ)) * variance (fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z)) P_XY +
        (1 / (m : ℝ)) *
          variance (fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z))
            (marginalProd P_XY) +
        rem (n, m) := by
    dsimp only [rem]; ring
  refine ⟨heq, ?_⟩
  have hpos_le : variance (fun z ↦ posQuadTerm β (relativeDensityRatio α β γ P_XY z)) P_XY ≤
      posVarianceBound α β γ :=
    variance_posQuadTerm_le hα.le hβ hγ P_XY (measurable_relativeDensityRatio α β γ P_XY)
      (relativeDensityRatio_bounds hα hβ hγ P_XY)
  have hneg_le : variance (fun z ↦ negQuadTerm α γ (relativeDensityRatio α β γ P_XY z))
        (marginalProd P_XY) ≤ negVarianceBound α β γ :=
    variance_negQuadTerm_le hα.le hβ hγ (marginalProd P_XY)
      (measurable_relativeDensityRatio α β γ P_XY) (relativeDensityRatio_bounds hα hβ hγ P_XY)
  have hmul_pos := mul_le_mul_of_nonneg_left hpos_le (by positivity : 0 ≤ 1 / (n : ℝ))
  have hmul_neg := mul_le_mul_of_nonneg_left hneg_le (by positivity : 0 ≤ 1 / (m : ℝ))
  linarith

end AsymptoticVarianceExpansion

/-! ### 2. Continuous Non-Atomic Correlated Model Witness -/

section JointModelWitness

private noncomputable def leftRealMeas : Measure ℝ :=
  volume.restrict (Set.Icc (-1 : ℝ) 0)

private noncomputable def rightRealMeas : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

private noncomputable def unifRealMeas : Measure ℝ :=
  (1 / 2 : ℝ≥0) • leftRealMeas + (1 / 2 : ℝ≥0) • rightRealMeas

private noncomputable def corrRealMeas : Measure (ℝ × ℝ) :=
  (3 / 8 : ℝ≥0) • (leftRealMeas.prod leftRealMeas) +
    (3 / 8 : ℝ≥0) • (rightRealMeas.prod rightRealMeas) +
    (1 / 8 : ℝ≥0) • (leftRealMeas.prod rightRealMeas) +
    (1 / 8 : ℝ≥0) • (rightRealMeas.prod leftRealMeas)

private lemma leftRealMeas_univ : leftRealMeas Set.univ = 1 := by
  rw [leftRealMeas, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma rightRealMeas_univ : rightRealMeas Set.univ = 1 := by
  rw [rightRealMeas, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
  norm_num

private instance instIsProbabilityMeasureLeftReal : IsProbabilityMeasure leftRealMeas :=
  ⟨leftRealMeas_univ⟩

private instance instIsProbabilityMeasureRightReal : IsProbabilityMeasure rightRealMeas :=
  ⟨rightRealMeas_univ⟩

private lemma unifRealMeas_univ : unifRealMeas Set.univ = 1 := by
  simp only [unifRealMeas, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    leftRealMeas_univ, rightRealMeas_univ, mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private instance instIsProbabilityMeasureUnifReal : IsProbabilityMeasure unifRealMeas :=
  ⟨unifRealMeas_univ⟩

private lemma corrRealMeas_univ : corrRealMeas Set.univ = 1 := by
  simp only [corrRealMeas, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (3 / 8 : ℝ≥0) + 3 / 8 + 1 / 8 + 1 / 8 = 1)

private instance instIsProbabilityMeasureCorrReal : IsProbabilityMeasure corrRealMeas :=
  ⟨corrRealMeas_univ⟩

private lemma leftRealMeas_singleton (x : ℝ) : leftRealMeas {x} = 0 :=
  le_antisymm (by
    rw [leftRealMeas, Measure.restrict_apply (measurableSet_singleton x)]
    exact (measure_mono Set.inter_subset_left).trans (measure_singleton x).le) bot_le

private lemma rightRealMeas_singleton (x : ℝ) : rightRealMeas {x} = 0 :=
  le_antisymm (by
    rw [rightRealMeas, Measure.restrict_apply (measurableSet_singleton x)]
    exact (measure_mono Set.inter_subset_left).trans (measure_singleton x).le) bot_le

private lemma prod_singleton_eq_zero' {μ ν : Measure ℝ} [SFinite ν]
    (hμ : ∀ x, μ {x} = 0) (x y : ℝ) : (μ.prod ν) {(x, y)} = 0 := by
  have hsing : ({(x, y)} : Set (ℝ × ℝ)) = {x} ×ˢ {y} := by ext w; simp [Prod.ext_iff]
  rw [hsing, Measure.prod_prod, hμ x, zero_mul]

private lemma fst_nnreal_smul' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0) (μ : Measure (α × β)) : (c • μ).fst = c • μ.fst := by
  ext s hs; rw [Measure.fst_apply hs, smul_apply, smul_apply, Measure.fst_apply hs]

private lemma snd_nnreal_smul' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0) (μ : Measure (α × β)) : (c • μ).snd = c • μ.snd := by
  ext s hs; rw [Measure.snd_apply hs, smul_apply, smul_apply, Measure.snd_apply hs]

private lemma corrRealMeas_fst : corrRealMeas.fst = unifRealMeas := by
  simp only [corrRealMeas, unifRealMeas, Measure.fst_add, fst_nnreal_smul', Measure.fst_prod]
  ext s _hs
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hcoef : (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; norm_num
  calc ((3 / 8 : ℝ≥0) : ℝ≥0∞) * leftRealMeas s + ((3 / 8 : ℝ≥0) : ℝ≥0∞) * rightRealMeas s +
        ((1 / 8 : ℝ≥0) : ℝ≥0∞) * leftRealMeas s + ((1 / 8 : ℝ≥0) : ℝ≥0∞) * rightRealMeas s
    _ = (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) * leftRealMeas s +
          (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) * rightRealMeas s := by
          simp only [add_mul]; ac_rfl
    _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * leftRealMeas s +
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) * rightRealMeas s := by rw [hcoef]

private lemma corrRealMeas_snd : corrRealMeas.snd = unifRealMeas := by
  simp only [corrRealMeas, unifRealMeas, Measure.snd_add, snd_nnreal_smul', Measure.snd_prod]
  ext s _hs
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hcoef : (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; norm_num
  calc ((3 / 8 : ℝ≥0) : ℝ≥0∞) * leftRealMeas s + ((3 / 8 : ℝ≥0) : ℝ≥0∞) * rightRealMeas s +
        ((1 / 8 : ℝ≥0) : ℝ≥0∞) * rightRealMeas s + ((1 / 8 : ℝ≥0) : ℝ≥0∞) * leftRealMeas s
    _ = (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) * leftRealMeas s +
          (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) * rightRealMeas s := by
          simp only [add_mul]; ac_rfl
    _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * leftRealMeas s +
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) * rightRealMeas s := by rw [hcoef]

private lemma marginalProd_corrRealMeas :
    marginalProd corrRealMeas =
      (1 / 4 : ℝ≥0) • (leftRealMeas.prod leftRealMeas) +
        (1 / 4 : ℝ≥0) • (rightRealMeas.prod rightRealMeas) +
        (1 / 4 : ℝ≥0) • (leftRealMeas.prod rightRealMeas) +
        (1 / 4 : ℝ≥0) • (rightRealMeas.prod leftRealMeas) := by
  rw [marginalProd_def, corrRealMeas_fst, corrRealMeas_snd]
  simp only [unifRealMeas, Measure.add_prod, Measure.prod_add,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_add, smul_smul]
  have hquarter : (1 / 2 : ℝ≥0) * (1 / 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by norm_num
  rw [hquarter]
  ac_rfl

private lemma leftRealMeas_compl_Iic_zero : leftRealMeas (Set.Iic 0)ᶜ = 0 := by
  rw [leftRealMeas, Measure.restrict_apply measurableSet_Iic.compl]
  have hsub : (Set.Iic (0 : ℝ))ᶜ ∩ Set.Icc (-1 : ℝ) 0 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iic, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, h2⟩
    exact h1 h2
  rw [hsub, measure_empty]

private lemma rightRealMeas_compl_Ioi_zero : rightRealMeas (Set.Ioi 0)ᶜ = 0 := by
  rw [rightRealMeas, Measure.restrict_apply measurableSet_Ioi.compl]
  have hsub : (Set.Ioi (0 : ℝ))ᶜ ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Ioc,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, -⟩
    exact h1 h2
  rw [hsub, measure_empty]

private lemma leftRealMeas_compl_Icc : leftRealMeas (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [leftRealMeas, Measure.restrict_apply measurableSet_Icc.compl]
  have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ ∩ Set.Icc (-1 : ℝ) 0 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3⟩
    exact h1 ⟨h2, h3.trans zero_le_one⟩
  rw [hsub, measure_empty]

private lemma rightRealMeas_compl_Icc : rightRealMeas (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [rightRealMeas, Measure.restrict_apply measurableSet_Icc.compl]
  have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3⟩
    exact h1 ⟨by linarith, h3⟩
  rw [hsub, measure_empty]

private lemma prod_compl_rect_null {μ ν : Measure ℝ} [SFinite ν] {A B : Set ℝ}
    (hA : μ Aᶜ = 0) (hB : ν Bᶜ = 0) : (μ.prod ν) (A ×ˢ B)ᶜ = 0 := by
  have hsub : (A ×ˢ B)ᶜ ⊆ Aᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Bᶜ := by
    rintro ⟨x, y⟩ hxy
    by_cases hx : x ∈ A
    · right; exact ⟨trivial, fun hy ↦ hxy ⟨hx, hy⟩⟩
    · left; exact ⟨hx, trivial⟩
  refine measure_mono_null hsub (le_antisymm ?_ bot_le)
  refine (measure_union_le _ _).trans_eq ?_
  rw [Measure.prod_prod, Measure.prod_prod, hA, hB, zero_mul, mul_zero, add_zero]

private def sameQuadPred (z : ℝ × ℝ) : Prop := z.1 ≤ 0 ↔ z.2 ≤ 0

private lemma measurableSet_sameQuad : MeasurableSet {z : ℝ × ℝ | sameQuadPred z} := by
  have h1 : MeasurableSet {z : ℝ × ℝ | z.1 ≤ 0} := measurableSet_le measurable_fst measurable_const
  have h2 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ 0} := measurableSet_le measurable_snd measurable_const
  have heq : {z : ℝ × ℝ | sameQuadPred z} =
      ({z : ℝ × ℝ | z.1 ≤ 0} ∩ {z : ℝ × ℝ | z.2 ≤ 0}) ∪
        ({z : ℝ × ℝ | z.1 ≤ 0}ᶜ ∩ {z : ℝ × ℝ | z.2 ≤ 0}ᶜ) := by
    ext z; simp only [sameQuadPred, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff]; tauto
  rw [heq]
  exact (h1.inter h2).union (h1.compl.inter h2.compl)

private lemma withDensity_const_rect {μ ν : Measure ℝ} [SFinite ν] {A B : Set ℝ}
    (hA : μ Aᶜ = 0) (hB : ν Bᶜ = 0) (φ : ℝ × ℝ → ℝ≥0∞) (c : ℝ≥0∞)
    (hφ : ∀ z ∈ A ×ˢ B, φ z = c) :
    (μ.prod ν).withDensity φ = c • (μ.prod ν) := by
  have hae : φ =ᵐ[μ.prod ν] fun _ ↦ c := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) (prod_compl_rect_null hA hB)
    exact fun hmem ↦ hz (hφ z hmem)
  rw [withDensity_congr_ae hae, withDensity_const]

private noncomputable def corrRealDensity (z : ℝ × ℝ) : ℝ≥0∞ :=
  {w : ℝ × ℝ | sameQuadPred w}.indicator (fun _ ↦ ((3 / 2 : ℝ≥0) : ℝ≥0∞)) z +
    {w : ℝ × ℝ | sameQuadPred w}ᶜ.indicator (fun _ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) z

private lemma corrRealMeas_eq_withDensity :
    corrRealMeas = (marginalProd corrRealMeas).withDensity corrRealDensity := by
  have hS : ∀ {z : ℝ × ℝ}, sameQuadPred z → corrRealDensity z = ((3 / 2 : ℝ≥0) : ℝ≥0∞) :=
    fun {z} hp ↦ by
      rw [corrRealDensity, Set.indicator_of_mem hp, Set.indicator_of_notMem (by simp [hp]),
        add_zero]
  have hSc : ∀ {z : ℝ × ℝ}, ¬ sameQuadPred z → corrRealDensity z = ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
    fun {z} hp ↦ by
      rw [corrRealDensity, Set.indicator_of_notMem hp, Set.indicator_of_mem (by simp [hp]),
        zero_add]
  have hLL : (leftRealMeas.prod leftRealMeas).withDensity corrRealDensity =
      ((3 / 2 : ℝ≥0) : ℝ≥0∞) • (leftRealMeas.prod leftRealMeas) :=
    withDensity_const_rect leftRealMeas_compl_Iic_zero leftRealMeas_compl_Iic_zero corrRealDensity _
      fun _ hz ↦ hS (iff_of_true hz.1 hz.2)
  have hRR : (rightRealMeas.prod rightRealMeas).withDensity corrRealDensity =
      ((3 / 2 : ℝ≥0) : ℝ≥0∞) • (rightRealMeas.prod rightRealMeas) :=
    withDensity_const_rect rightRealMeas_compl_Ioi_zero rightRealMeas_compl_Ioi_zero
      corrRealDensity _ fun _ hz ↦ hS (iff_of_false (not_le_of_gt hz.1) (not_le_of_gt hz.2))
  have hLR : (leftRealMeas.prod rightRealMeas).withDensity corrRealDensity =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (leftRealMeas.prod rightRealMeas) :=
    withDensity_const_rect leftRealMeas_compl_Iic_zero rightRealMeas_compl_Ioi_zero
      corrRealDensity _ fun _ hz ↦ hSc fun h ↦ (not_le_of_gt hz.2) (h.mp hz.1)
  have hRL : (rightRealMeas.prod leftRealMeas).withDensity corrRealDensity =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (rightRealMeas.prod leftRealMeas) :=
    withDensity_const_rect rightRealMeas_compl_Ioi_zero leftRealMeas_compl_Iic_zero
      corrRealDensity _ fun _ hz ↦ hSc fun h ↦ (not_le_of_gt hz.1) (h.mpr hz.2)
  rw [marginalProd_corrRealMeas]
  simp only [ENNReal.smul_def]
  rw [withDensity_add_measure, withDensity_add_measure,
    withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure,
    withDensity_smul_measure, withDensity_smul_measure, hLL, hRR, hLR, hRL]
  simp only [smul_smul, ← ENNReal.coe_mul]
  have hc1 : ((1 / 4 : ℝ≥0) * (3 / 2 : ℝ≥0)) = (3 / 8 : ℝ≥0) := by norm_num
  have hc2 : ((1 / 4 : ℝ≥0) * (1 / 2 : ℝ≥0)) = (1 / 8 : ℝ≥0) := by norm_num
  rw [hc1, hc2, corrRealMeas]
  simp [ENNReal.smul_def]

private lemma integral_leftReal_id : ∫ x, x ∂leftRealMeas = -1 / 2 := by
  rw [leftRealMeas, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), integral_id]
  norm_num

private lemma integral_rightReal_id : ∫ x, x ∂rightRealMeas = 1 / 2 := by
  rw [rightRealMeas, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
  norm_num

private lemma integral_leftReal_sq : ∫ x, x ^ 2 ∂leftRealMeas = 1 / 3 := by
  rw [leftRealMeas, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), integral_pow]
  norm_num

private lemma integral_rightReal_sq : ∫ x, x ^ 2 ∂rightRealMeas = 1 / 3 := by
  rw [rightRealMeas, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  norm_num

private lemma integrable_corrReal {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {B : ℝ}
    (hB : ∀ z : ℝ × ℝ, z.1 ∈ Set.Icc (-1 : ℝ) 1 → z.2 ∈ Set.Icc (-1 : ℝ) 1 → |f z| ≤ B) :
    MemLp f 2 corrRealMeas ∧ Integrable f corrRealMeas := by
  have hae : ∀ᵐ z : ℝ × ℝ ∂corrRealMeas, |f z| ≤ B := by
    rw [ae_iff, corrRealMeas, add_apply, add_apply, add_apply]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hnull : ∀ {μ ν : Measure ℝ} [SFinite ν], μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 →
        ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 →
        (μ.prod ν) {z : ℝ × ℝ | ¬|f z| ≤ B} = 0 := fun h1 h2 ↦ by
      refine measure_mono_null ?_
        (prod_compl_rect_null (A := Set.Icc (-1 : ℝ) 1) (B := Set.Icc (-1 : ℝ) 1) h1 h2)
      intro z hz hmem
      exact hz (hB z hmem.1 hmem.2)
    rw [hnull leftRealMeas_compl_Icc leftRealMeas_compl_Icc,
      hnull rightRealMeas_compl_Icc rightRealMeas_compl_Icc,
      hnull leftRealMeas_compl_Icc rightRealMeas_compl_Icc,
      hnull rightRealMeas_compl_Icc leftRealMeas_compl_Icc]
    simp
  have hmem : MemLp f 2 corrRealMeas :=
    MemLp.of_bound hf_meas.aestronglyMeasurable B
      (hae.mono fun z hz ↦ by rw [Real.norm_eq_abs]; exact hz)
  exact ⟨hmem, hmem.integrable one_le_two⟩

private lemma integral_two_indicators_real {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {z | p z}) (a b : ℝ) :
    (∫ z, (if p z then a else b) ∂ν) =
      a * ν.real {z | p z} + b * ν.real {z | p z}ᶜ := by
  let S : Set Ω := {z | p z}
  have heq : (fun z ↦ if p z then a else b) =
      fun z ↦ S.indicator (fun _ ↦ a) z + Sᶜ.indicator (fun _ ↦ b) z := by
    ext z; by_cases hz : p z <;> simp [S, hz]
  have hi1 : Integrable (S.indicator fun _ : Ω ↦ a) ν := (integrable_const a).indicator hp
  have hi2 : Integrable (Sᶜ.indicator fun _ ↦ b) ν := (integrable_const b).indicator hp.compl
  rw [heq, integral_add hi1 hi2, integral_indicator_const _ hp, integral_indicator_const _ hp.compl,
    smul_eq_mul, smul_eq_mul, mul_comm (ν.real S) a, mul_comm (ν.real Sᶜ) b]

private lemma variance_two_values {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {z | p z}) (a b : ℝ) :
    variance (fun z ↦ if p z then a else b) ν =
      ν.real {z | p z} * (1 - ν.real {z | p z}) * (a - b) ^ 2 := by
  have hm : Measurable (fun z ↦ if p z then a else b) :=
    Measurable.ite hp measurable_const measurable_const
  have hmem : MemLp (fun z ↦ if p z then a else b) 2 ν :=
    MemLp.of_bound hm.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _)
  rw [variance_eq_sub hmem]
  have hsq : (fun z ↦ (if p z then a else b) ^ 2) = fun z ↦ if p z then a ^ 2 else b ^ 2 := by
    ext z; split_ifs <;> rfl
  change (∫ z, (if p z then a else b) ^ 2 ∂ν) - (∫ z, (if p z then a else b) ∂ν) ^ 2 = _
  rw [hsq, integral_two_indicators_real ν hp (a ^ 2) (b ^ 2),
    integral_two_indicators_real ν hp a b, probReal_compl_eq_one_sub hp]
  ring

/-- **Joint Regularity, Well-Specification, Identifiability, and Positivity Witness:**
there exists a non-atomic positively correlated joint probability measure `P_XY` on `ℝ × ℝ`
(mutually absolutely continuous with `marginalProd P_XY`, with `0 < pearsonCorr Prod.fst Prod.snd
P_XY`), together with a compact nontrivial `1`-smooth `[-1, 1]`-bounded critic family on
`Fin 1 → ℝ`, well-specified at `θStar = 0`, satisfying exact `L²(P_X ⊗ P_Y)` identifiability with
`κ = 1`, `0 < jRPC 1 1 1 P_XY`, and strictly positive asymptotic positive- and negative-sample
variances. -/
theorem exists_joint_rpc_model_witness :
    ∃ (P_XY : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P_XY),
      NullSingletonClass P_XY ∧
      NullSingletonClass (marginalProd P_XY) ∧
      P_XY ≪ marginalProd P_XY ∧
      marginalProd P_XY ≪ P_XY ∧
      0 < pearsonCorr Prod.fst Prod.snd P_XY ∧
      ∃ (Θ : Set (Fin 1 → ℝ)) (F : (Fin 1 → ℝ) → ℝ × ℝ → ℝ) (θStar : Fin 1 → ℝ),
        IsCompact Θ ∧
        Θ.Nontrivial ∧
        θStar ∈ Θ ∧
        IsBoundedCriticFamily Θ F (-1) 1 ∧
        IsSmoothCriticFamily Θ F 1 ∧
        F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio 1 1 1 P_XY ∧
        (∀ θ ∈ Θ, (1 : ℝ) * dist θ θStar ^ 2 ≤
          ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd P_XY) ∧
        0 < jRPC 1 1 1 P_XY ∧
        0 < variance (fun z ↦ posQuadTerm 1 (relativeDensityRatio 1 1 1 P_XY z)) P_XY ∧
        0 < variance (fun z ↦ negQuadTerm 1 1 (relativeDensityRatio 1 1 1 P_XY z))
          (marginalProd P_XY) := by
  classical
  have hac1 : corrRealMeas ≪ marginalProd corrRealMeas := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hzero ↦ ?_
    rw [marginalProd_corrRealMeas, add_apply, add_apply, add_apply] at hzero
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, add_eq_zero, mul_eq_zero] at hzero
    have hq : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
    rw [corrRealMeas, add_apply, add_apply, add_apply]
    simp only [smul_apply, hzero.1.1.1.resolve_left hq, hzero.1.1.2.resolve_left hq,
      hzero.1.2.resolve_left hq, hzero.2.resolve_left hq, smul_zero, add_zero]
  have hac2 : marginalProd corrRealMeas ≪ corrRealMeas := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hzero ↦ ?_
    rw [corrRealMeas, add_apply, add_apply, add_apply] at hzero
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, add_eq_zero, mul_eq_zero] at hzero
    have h38 : ((3 / 8 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
    have h18 : ((1 / 8 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
    rw [marginalProd_corrRealMeas, add_apply, add_apply, add_apply]
    simp only [smul_apply, hzero.1.1.1.resolve_left h38, hzero.1.1.2.resolve_left h38,
      hzero.1.2.resolve_left h18, hzero.2.resolve_left h18, smul_zero, add_zero]
  have hnull1 : NullSingletonClass corrRealMeas := ⟨fun ⟨x, y⟩ ↦ by
    rw [corrRealMeas, add_apply, add_apply, add_apply]
    simp only [smul_apply, prod_singleton_eq_zero' leftRealMeas_singleton x y,
      prod_singleton_eq_zero' rightRealMeas_singleton x y, smul_zero, add_zero]⟩
  have hnull2 : NullSingletonClass (marginalProd corrRealMeas) := ⟨fun ⟨x, y⟩ ↦ by
    rw [marginalProd_corrRealMeas, add_apply, add_apply, add_apply]
    simp only [smul_apply, prod_singleton_eq_zero' leftRealMeas_singleton x y,
      prod_singleton_eq_zero' rightRealMeas_singleton x y, smul_zero, add_zero]⟩
  have hfst_lp := (integrable_corrReal measurable_fst (B := 1) fun z hz _ ↦
    abs_le.mpr hz).1
  have hsnd_lp := (integrable_corrReal measurable_snd (B := 1) fun z _ hz ↦
    abs_le.mpr hz).1
  have haeL : ∀ᵐ x : ℝ ∂leftRealMeas, |x| ≤ 1 := by
    rw [ae_iff]
    refine measure_mono_null ?_ leftRealMeas_compl_Icc
    intro x hx hmem
    exact hx (abs_le.mpr hmem)
  have haeR : ∀ᵐ x : ℝ ∂rightRealMeas, |x| ≤ 1 := by
    rw [ae_iff]
    refine measure_mono_null ?_ rightRealMeas_compl_Icc
    intro x hx hmem
    exact hx (abs_le.mpr hmem)
  have hunif_coe : unifRealMeas =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • leftRealMeas + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • rightRealMeas := by
    simp only [unifRealMeas, ENNReal.smul_def]
  have hint_x_unif : ∫ x, x ∂unifRealMeas = 0 := by
    have hiL : Integrable (fun x : ℝ ↦ x) leftRealMeas :=
      (MemLp.of_bound measurable_id.aestronglyMeasurable 1
        (haeL.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx)).integrable one_le_two
    have hiR : Integrable (fun x : ℝ ↦ x) rightRealMeas :=
      (MemLp.of_bound measurable_id.aestronglyMeasurable 1
        (haeR.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx)).integrable one_le_two
    rw [hunif_coe, integral_add_measure (hiL.smul_measure ENNReal.coe_ne_top)
        (hiR.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.coe_toReal, integral_leftReal_id, integral_rightReal_id]
    norm_num
  have hint_x2_unif : ∫ x, x ^ 2 ∂unifRealMeas = 1 / 3 := by
    have hiL : Integrable (fun x : ℝ ↦ x ^ 2) leftRealMeas :=
      (MemLp.of_bound (measurable_id.pow_const 2).aestronglyMeasurable 1
        (haeL.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg x)]
          nlinarith [abs_le.mp hx])).integrable one_le_two
    have hiR : Integrable (fun x : ℝ ↦ x ^ 2) rightRealMeas :=
      (MemLp.of_bound (measurable_id.pow_const 2).aestronglyMeasurable 1
        (haeR.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg x)]
          nlinarith [abs_le.mp hx])).integrable one_le_two
    rw [hunif_coe, integral_add_measure (hiL.smul_measure ENNReal.coe_ne_top)
        (hiR.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.coe_toReal, integral_leftReal_sq, integral_rightReal_sq]
    norm_num
  have hint_fst : ∫ z, z.1 ∂corrRealMeas = 0 := by
    have hmap : ∫ z, z.1 ∂corrRealMeas = ∫ x, x ∂corrRealMeas.fst :=
      (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [hmap, corrRealMeas_fst, hint_x_unif]
  have hint_snd : ∫ z, z.2 ∂corrRealMeas = 0 := by
    have hmap : ∫ z, z.2 ∂corrRealMeas = ∫ y, y ∂corrRealMeas.snd :=
      (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [hmap, corrRealMeas_snd, hint_x_unif]
  have hvar_fst : variance Prod.fst corrRealMeas = 1 / 3 := by
    rw [variance_eq_sub hfst_lp]
    have hmap : ∫ z, (Prod.fst ^ 2) z ∂corrRealMeas = ∫ x, x ^ 2 ∂corrRealMeas.fst :=
      (integral_map measurable_fst.aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [hmap, corrRealMeas_fst, hint_x2_unif, hint_fst]
    norm_num
  have hvar_snd : variance Prod.snd corrRealMeas = 1 / 3 := by
    rw [variance_eq_sub hsnd_lp]
    have hmap : ∫ z, (Prod.snd ^ 2) z ∂corrRealMeas = ∫ y, y ^ 2 ∂corrRealMeas.snd :=
      (integral_map measurable_snd.aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [hmap, corrRealMeas_snd, hint_x2_unif, hint_snd]
    norm_num
  have hcov : covariance Prod.fst Prod.snd corrRealMeas = 1 / 8 := by
    rw [covariance_eq_sub hfst_lp hsnd_lp, hint_fst, hint_snd, mul_zero, sub_zero]
    have hpi : ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 → ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 →
        Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) (μ.prod ν) :=
      fun μ ν [IsFiniteMeasure μ] [IsFiniteMeasure ν] h1 h2 ↦ by
      refine (MemLp.of_bound
        (measurable_fst.mul measurable_snd).aestronglyMeasurable 1 ?_).integrable one_le_two
      rw [ae_iff]
      refine measure_mono_null ?_
        (prod_compl_rect_null (A := Set.Icc (-1 : ℝ) 1) (B := Set.Icc (-1 : ℝ) 1) h1 h2)
      intro z hz hmem
      apply hz
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      have h1' : |z.1| ≤ 1 := abs_le.mpr hmem.1
      have h2' : |z.2| ≤ 1 := abs_le.mpr hmem.2
      nlinarith [abs_nonneg z.1, abs_nonneg z.2]
    have hiLL := (hpi leftRealMeas leftRealMeas leftRealMeas_compl_Icc
      leftRealMeas_compl_Icc).smul_measure (c := ((3 / 8 : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top
    have hiRR := (hpi rightRealMeas rightRealMeas rightRealMeas_compl_Icc
      rightRealMeas_compl_Icc).smul_measure (c := ((3 / 8 : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top
    have hiLR := (hpi leftRealMeas rightRealMeas leftRealMeas_compl_Icc
      rightRealMeas_compl_Icc).smul_measure (c := ((1 / 8 : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top
    have hiRL := (hpi rightRealMeas leftRealMeas rightRealMeas_compl_Icc
      leftRealMeas_compl_Icc).smul_measure (c := ((1 / 8 : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top
    have hcorr_coe : corrRealMeas =
        ((3 / 8 : ℝ≥0) : ℝ≥0∞) • (leftRealMeas.prod leftRealMeas) +
          ((3 / 8 : ℝ≥0) : ℝ≥0∞) • (rightRealMeas.prod rightRealMeas) +
          ((1 / 8 : ℝ≥0) : ℝ≥0∞) • (leftRealMeas.prod rightRealMeas) +
          ((1 / 8 : ℝ≥0) : ℝ≥0∞) • (rightRealMeas.prod leftRealMeas) := by
      simp only [corrRealMeas, ENNReal.smul_def]
    change ∫ z : ℝ × ℝ, z.1 * z.2 ∂corrRealMeas = 1 / 8
    rw [hcorr_coe, integral_add_measure ((hiLL.add_measure hiRR).add_measure hiLR) hiRL,
      integral_add_measure (hiLL.add_measure hiRR) hiLR, integral_add_measure hiLL hiRR]
    simp only [integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal]
    have hpm : ∀ (μ ν : Measure ℝ) [SFinite μ] [SFinite ν],
        (∫ z : ℝ × ℝ, z.1 * z.2 ∂(μ.prod ν)) = (∫ x, x ∂μ) * ∫ y, y ∂ν :=
      fun μ ν [SFinite μ] [SFinite ν] ↦ integral_prod_mul (f := id) (g := id)
    rw [hpm, hpm, hpm, hpm, integral_leftReal_id, integral_rightReal_id]
    norm_num
  have hcorr_pos : 0 < pearsonCorr Prod.fst Prod.snd corrRealMeas := by
    rw [pearsonCorr_def, hcov, hvar_fst, hvar_snd]; positivity
  have hr_ae : densityRatio corrRealMeas =ᵐ[marginalProd corrRealMeas]
      fun z ↦ if sameQuadPred z then (3 / 2 : ℝ) else (1 / 2 : ℝ) := by
    have hφ_meas : Measurable corrRealDensity :=
      (measurable_const.indicator measurableSet_sameQuad).add
        (measurable_const.indicator measurableSet_sameQuad.compl)
    have hrn := Measure.rnDeriv_withDensity (marginalProd corrRealMeas) hφ_meas
    rw [← corrRealMeas_eq_withDensity] at hrn
    filter_upwards [hrn] with z hz
    rw [densityRatio_apply, hz, corrRealDensity]
    by_cases hp : sameQuadPred z
    · simp [hp]
    · simp [hp]
  have hrel_ae : relativeDensityRatio 1 1 1 corrRealMeas =ᵐ[marginalProd corrRealMeas]
      fun z ↦ if sameQuadPred z then (1 / 5 : ℝ) else (-1 / 3 : ℝ) := by
    filter_upwards [hr_ae] with z hz
    rw [relativeDensityRatio_apply, hz]
    split_ifs <;> norm_num
  let Θ : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 / 3 : ℝ) (1 / 3)
  let F : (Fin 1 → ℝ) → ℝ × ℝ → ℝ := fun θ z ↦
    (if sameQuadPred z then (1 / 5 : ℝ) else (-1 / 3 : ℝ)) + θ 0
  let θStar : Fin 1 → ℝ := 0
  have hΘ_comp : IsCompact Θ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hθStar_mem : θStar ∈ Θ := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hΘ_nontriv : Θ.Nontrivial := ⟨0, hθStar_mem, fun _ ↦ 1 / 3,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun h ↦ by have := congr_fun h 0; norm_num at this⟩
  have hF_bdd : IsBoundedCriticFamily Θ F (-1) 1 := by
    rw [isBoundedCriticFamily_iff]
    intro θ hθ
    refine ⟨(Measurable.ite measurableSet_sameQuad measurable_const measurable_const).add
      measurable_const, fun z ↦ ?_⟩
    have hθ0 : -1 / 3 ≤ θ 0 ∧ θ 0 ≤ 1 / 3 := hθ 0 trivial
    dsimp only [F]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hF_smooth : IsSmoothCriticFamily Θ F 1 := by
    rw [isSmoothCriticFamily_iff]
    intro z θ₁ _ θ₂ _
    have hdiff : F θ₁ z - F θ₂ z = θ₁ 0 - θ₂ 0 := by dsimp only [F]; ring
    rw [one_mul, hdiff, ← Real.dist_eq]
    exact dist_le_pi_dist θ₁ θ₂ 0
  have hSpec : F θStar =ᵐ[marginalProd corrRealMeas] relativeDensityRatio 1 1 1 corrRealMeas := by
    filter_upwards [hrel_ae] with z hz
    dsimp only [F, θStar]
    rw [hz, Pi.zero_apply, add_zero]
  have hIdent : ∀ θ ∈ Θ, (1 : ℝ) * dist θ θStar ^ 2 ≤
      ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd corrRealMeas := fun θ _ ↦ by
    have hpt : (fun z ↦ (F θ z - F θStar z) ^ 2) = fun _ ↦ (θ 0) ^ 2 := by
      ext z; dsimp only [F, θStar]; rw [Pi.zero_apply]; ring
    rw [hpt, integral_const, probReal_univ, one_smul]
    have hdist : dist θ θStar ≤ |θ 0| := by
      rw [dist_pi_le_iff (abs_nonneg _)]
      intro k; fin_cases k; simp [θStar]
    have hsq : dist θ θStar ^ 2 ≤ (θ 0) ^ 2 := by
      rw [← sq_abs (θ 0)]
      exact (sq_le_sq₀ dist_nonneg (abs_nonneg _)).mpr hdist
    linarith [hsq]
  have hL_Iic : leftRealMeas (Set.Iic 0) = 1 := by
    have h := measure_add_measure_compl (μ := leftRealMeas) (s := Set.Iic (0 : ℝ)) measurableSet_Iic
    rw [leftRealMeas_compl_Iic_zero, add_zero, leftRealMeas_univ] at h; exact h
  have hR_Ioi : rightRealMeas (Set.Ioi 0) = 1 := by
    have h := measure_add_measure_compl
      (μ := rightRealMeas) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    rw [rightRealMeas_compl_Ioi_zero, add_zero, rightRealMeas_univ] at h; exact h
  have hL_Ioi : leftRealMeas (Set.Ioi 0) = 0 := by
    simpa only [Set.compl_Iic] using leftRealMeas_compl_Iic_zero
  have hR_Iic : rightRealMeas (Set.Iic 0) = 0 := by
    simpa only [Set.compl_Ioi] using rightRealMeas_compl_Ioi_zero
  have hprod : ∀ (μ ν : Measure ℝ) [SFinite ν],
      (μ.prod ν) {z : ℝ × ℝ | sameQuadPred z} =
        μ (Set.Iic 0) * ν (Set.Iic 0) + μ (Set.Ioi 0) * ν (Set.Ioi 0) := fun μ ν [SFinite ν] ↦ by
    have heq : {z : ℝ × ℝ | sameQuadPred z} =
        (Set.Iic 0 ×ˢ Set.Iic 0) ∪ (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      ext z
      simp only [sameQuadPred, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
        Set.mem_Iic, Set.mem_Ioi]
      rcases le_or_gt z.1 0 with h1 | h1 <;> rcases le_or_gt z.2 0 with h2 | h2
      · simp [h1, h2]
      · simp [h1, not_le_of_gt h2, not_lt_of_ge h1, h2]
      · simp [not_le_of_gt h1, h2, h1, not_lt_of_ge h2]
      · simp [not_le_of_gt h1, not_le_of_gt h2, h1, h2]
    have hdisj : Disjoint (Set.Iic (0 : ℝ) ×ˢ Set.Iic (0 : ℝ)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      rw [Set.disjoint_left]
      rintro ⟨x, _⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
      exact not_lt_of_ge hx1 hx2
    rw [heq, measure_union hdisj (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.prod_prod, Measure.prod_prod]
  have hS_corr : corrRealMeas.real {z : ℝ × ℝ | sameQuadPred z} = 3 / 4 := by
    have hm : corrRealMeas {z : ℝ × ℝ | sameQuadPred z} = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [corrRealMeas, add_apply, add_apply, add_apply]
      simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, hprod,
        hL_Iic, hR_Ioi, hL_Ioi, hR_Iic, mul_one, mul_zero, add_zero, zero_add, ← ENNReal.coe_add]
      congr 1; norm_num
    rw [Measure.real, hm, ENNReal.coe_toReal]; norm_num
  have hS_marg : (marginalProd corrRealMeas).real {z : ℝ × ℝ | sameQuadPred z} = 1 / 2 := by
    have hm : marginalProd corrRealMeas {z : ℝ × ℝ | sameQuadPred z} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [marginalProd_corrRealMeas, add_apply, add_apply, add_apply]
      simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, hprod,
        hL_Iic, hR_Ioi, hL_Ioi, hR_Iic, mul_one, mul_zero, add_zero, zero_add, ← ENNReal.coe_add]
      congr 1; norm_num
    rw [Measure.real, hm, ENNReal.coe_toReal]; norm_num
  have hj_pos : 0 < jRPC 1 1 1 corrRealMeas := by
    have hFStar_adm : F θStar ∈ admissibleCritics corrRealMeas := by
      obtain ⟨hm, hb⟩ := (isBoundedCriticFamily_iff.mp hF_bdd) θStar hθStar_mem
      exact mem_admissibleCritics_of_bounded hm fun z ↦ abs_le.mpr (hb z)
    rw [← (rpcPopulationScore_eq_jRPC_iff zero_lt_one zero_lt_one zero_lt_one hac1
      hFStar_adm).mpr hSpec]
    have hF0 : F θStar = fun z ↦ if sameQuadPred z then (1 / 5 : ℝ) else (-1 / 3 : ℝ) := by
      ext z; dsimp only [F, θStar]; simp
    have hF0_sq : (fun z ↦ F θStar z ^ 2) = fun z ↦
        if sameQuadPred z then (1 / 25 : ℝ) else (1 / 9 : ℝ) := by
      ext z; rw [hF0]; by_cases hp : sameQuadPred z <;> simp [hp] <;> norm_num
    have h1 : (∫ z, F θStar z ∂corrRealMeas) = (1 / 5) * (3 / 4) + (-1 / 3) * (1 / 4) := by
      rw [hF0, integral_two_indicators_real corrRealMeas measurableSet_sameQuad (1 / 5) (-1 / 3),
        hS_corr, probReal_compl_eq_one_sub measurableSet_sameQuad, hS_corr]; norm_num
    have h2 : (∫ z, F θStar z ∂marginalProd corrRealMeas) =
        (1 / 5) * (1 / 2) + (-1 / 3) * (1 / 2) := by
      rw [hF0, integral_two_indicators_real (marginalProd corrRealMeas) measurableSet_sameQuad
          (1 / 5) (-1 / 3),
        hS_marg, probReal_compl_eq_one_sub measurableSet_sameQuad, hS_marg]; norm_num
    have h3 : (∫ z, F θStar z ^ 2 ∂corrRealMeas) = (1 / 25) * (3 / 4) + (1 / 9) * (1 / 4) := by
      rw [hF0_sq, integral_two_indicators_real corrRealMeas measurableSet_sameQuad (1 / 25) (1 / 9),
        hS_corr, probReal_compl_eq_one_sub measurableSet_sameQuad, hS_corr]; norm_num
    have h4 : (∫ z, F θStar z ^ 2 ∂marginalProd corrRealMeas) =
        (1 / 25) * (1 / 2) + (1 / 9) * (1 / 2) := by
      rw [hF0_sq, integral_two_indicators_real (marginalProd corrRealMeas) measurableSet_sameQuad
          (1 / 25) (1 / 9),
        hS_marg, probReal_compl_eq_one_sub measurableSet_sameQuad, hS_marg]; norm_num
    rw [rpcPopulationScore_def, h1, h2, h3, h4]
    norm_num
  have hvarP_pos : 0 < variance (fun z ↦ posQuadTerm 1 (relativeDensityRatio 1 1 1 corrRealMeas z))
      corrRealMeas := by
    have hae : (fun z ↦ posQuadTerm 1 (relativeDensityRatio 1 1 1 corrRealMeas z)) =ᵐ[corrRealMeas]
        fun z ↦ if sameQuadPred z then posQuadTerm 1 (1 / 5) else posQuadTerm 1 (-1 / 3) := by
      filter_upwards [hac1.ae_eq hrel_ae] with z hz
      rw [hz]; by_cases hp : sameQuadPred z <;> simp [hp]
    rw [variance_congr hae, variance_two_values corrRealMeas measurableSet_sameQuad, hS_corr,
      posQuadTerm_def, posQuadTerm_def]
    norm_num
  have hvarM_pos : 0 < variance
      (fun z ↦ negQuadTerm 1 1 (relativeDensityRatio 1 1 1 corrRealMeas z))
      (marginalProd corrRealMeas) := by
    have hae : (fun z ↦ negQuadTerm 1 1 (relativeDensityRatio 1 1 1 corrRealMeas z)) =ᵐ[
          marginalProd corrRealMeas]
        fun z ↦ if sameQuadPred z then negQuadTerm 1 1 (1 / 5) else negQuadTerm 1 1 (-1 / 3) := by
      filter_upwards [hrel_ae] with z hz
      rw [hz]; by_cases hp : sameQuadPred z <;> simp [hp]
    rw [variance_congr hae, variance_two_values (marginalProd corrRealMeas) measurableSet_sameQuad,
      hS_marg, negQuadTerm_def, negQuadTerm_def]
    norm_num
  refine ⟨corrRealMeas, inferInstance, hnull1, hnull2, hac1, hac2, hcorr_pos, Θ, F, θStar,
    hΘ_comp, hΘ_nontriv, hθStar_mem, hF_bdd, hF_smooth, hSpec, hIdent, hj_pos,
    hvarP_pos, hvarM_pos⟩

end JointModelWitness

/-! ### 3. End-to-End Three-Layer Sigmoid `NeuralNetwork.ANN` Consistency Corollary -/

section EndToEndSigmoidConsistency

private lemma norm_concatEuclid_le {dx dy : ℕ} {R_in : ℝ} (hR : 0 ≤ R_in)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) R_in ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin dy)) R_in) :
    ‖concatEuclid (z.1.1, z.2.1)‖ ≤ 2 * R_in := by
  have hz1 : ‖z.1.1‖ ≤ R_in := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.1.2
  have hz2 : ‖z.2.1‖ ≤ R_in := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.2
  have hsq : ‖concatEuclid (z.1.1, z.2.1)‖ ^ 2 ≤ (2 * R_in) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [concatEuclid_ofLp]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [← PiLp.norm_sq_eq_of_L2 _ z.1.1, ← PiLp.norm_sq_eq_of_L2 _ z.2.1]
    have hs1 : ‖z.1.1‖ ^ 2 ≤ R_in ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr hz1
    have hs2 : ‖z.2.1‖ ^ 2 ≤ R_in ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr hz2
    nlinarith [sq_nonneg R_in]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma exists_measurable_ae_eq_pair' {Z : Type*} [MeasurableSpace Z]
    {μ ν : Measure Z} {f : Z → ℝ} (hfμ : AEStronglyMeasurable f μ)
    (hfν : AEStronglyMeasurable f ν) :
    ∃ g : Z → ℝ, Measurable g ∧ g =ᵐ[μ] f ∧ g =ᵐ[ν] f := by
  classical
  let gμ := hfμ.mk f
  let gν := hfν.mk f
  obtain ⟨Bμ, hBμ_sub, hBμ_meas, hBμ_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hfμ.ae_eq_mk)
  obtain ⟨Bν, hBν_sub, _, hBν_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hfν.ae_eq_mk)
  refine ⟨fun z ↦ if z ∈ Bμ then gν z else gμ z,
    Measurable.ite hBμ_meas hfν.stronglyMeasurable_mk.measurable
      hfμ.stronglyMeasurable_mk.measurable,
    ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) hBμ_null),
    ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) hBν_null)⟩
  · change ¬(if z ∈ Bμ then gν z else gμ z) = f z at hz
    split_ifs at hz with hzB
    · exact hzB
    · exact hBμ_sub fun heq : f z = gμ z ↦ hz heq.symm
  · change ¬(if z ∈ Bμ then gν z else gμ z) = f z at hz
    by_cases hzBν : z ∈ Bν
    · exact hzBν
    · split_ifs at hz with hzBμ
      · exact False.elim (hzBν (hBν_sub fun heq : f z = gν z ↦ hz heq.symm))
      · exact False.elim (hzBμ (hBμ_sub fun heq : f z = gμ z ↦ hz heq.symm))

/-- **End-to-End Three-Layer Sigmoid `NeuralNetwork.ANN` Consistency Corollary
(``, ``):** on compact Euclidean ball domains
`closedBall 0 R_in × closedBall 0 R_in`, for any target approximation tolerance `ε > 0`, there exist
hidden width `N : ℕ`, parameter bound `B > 0`, and rate constant `C > 0` such that the canonical
three-layer sigmoid `ANN` family on `rpcSigmoidBox dx dy N B (-α / γ) (1 / β)` achieves population
approximation bias at most `ε` and high-probability estimation error at most
`ε + C * √((d + log(1 / δ)) / min n m)`. -/
theorem jRPCEmpirical_sigmoid_ann_consistency_bound (dx dy : ℕ) {α β γ R_in : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hR_in : 0 < R_in)
    (P_XY : Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) R_in ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin dy)) R_in))
    [IsProbabilityMeasure P_XY] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      let Θ := rpcSigmoidBox dx dy N B (-α / γ) (1 / β)
      let F : (Fin (rpcSigmoidParamDim dx dy N) → ℝ) →
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) R_in ×
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin dy)) R_in) → ℝ :=
        fun θ z ↦ rpcSigmoidEval θ (z.1.1, z.2.1)
      IsCompact Θ ∧ Θ.Nonempty ∧
        IsBoundedCriticFamily Θ F (-α / γ) (1 / β) ∧
        rpcApproxBias α β γ P_XY Θ F ≤ ε ∧
        ∀ {n m : ℕ}, 0 < n → 0 < m → ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
          (rpcSampleMeasure n m P_XY).real
            {s | |jRPC α β γ P_XY - jRPCEmpirical α β γ Θ F s.1 s.2| ≤
                ε + C * √(((rpcSigmoidParamDim dx dy N : ℝ) + Real.log (1 / δ)) /
                  (min n m : ℝ))} ≥ 1 - δ := by
  let Bx := Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) R_in
  let By := Metric.closedBall (0 : EuclideanSpace ℝ (Fin dy)) R_in
  let ι : Bx × By → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
    Prod.map Subtype.val Subtype.val
  have hι_meas : Measurable ι := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hι_emb : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtype_coe measurableSet_closedBall).prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_closedBall)
  let Q_XY : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) := P_XY.map ι
  have hQ_eq : Q_XY = P_XY.map ι := rfl
  have hQ_prob : IsProbabilityMeasure Q_XY :=
    ⟨by rw [hQ_eq, Measure.map_apply hι_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmarg_eq : marginalProd Q_XY = (marginalProd P_XY).map ι := by
    have hfst : Q_XY.fst = P_XY.fst.map Subtype.val := by
      rw [hQ_eq, Measure.fst, Measure.fst, Measure.map_map measurable_fst hι_meas,
        Measure.map_map measurable_subtype_coe measurable_fst]
      rfl
    have hsnd : Q_XY.snd = P_XY.snd.map Subtype.val := by
      rw [hQ_eq, Measure.snd, Measure.snd, Measure.map_map measurable_snd hι_meas,
        Measure.map_map measurable_subtype_coe measurable_snd]
      rfl
    rw [marginalProd_def, hfst, hsnd,
      Measure.map_prod_map P_XY.fst P_XY.snd measurable_subtype_coe measurable_subtype_coe,
      ← marginalProd_def]
  have hscore_map : ∀ {g : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ},
      g ∈ admissibleCritics Q_XY →
      (g ∘ ι ∈ admissibleCritics P_XY ∧
        rpcPopulationScore α β γ Q_XY g = rpcPopulationScore α β γ P_XY (g ∘ ι)) := fun {g} hg ↦ by
    obtain ⟨hgQ, hgM⟩ := mem_admissibleCritics_iff.mp hg
    have hgQ' : MemLp (g ∘ ι) 2 P_XY := by
      rw [hQ_eq] at hgQ
      exact (memLp_map_measure_iff hgQ.aestronglyMeasurable hι_meas.aemeasurable).mp hgQ
    have hgM' : MemLp (g ∘ ι) 2 (marginalProd P_XY) := by
      rw [hmarg_eq] at hgM
      exact (memLp_map_measure_iff hgM.aestronglyMeasurable hι_meas.aemeasurable).mp hgM
    refine ⟨mem_admissibleCritics_iff.mpr ⟨hgQ', hgM'⟩, ?_⟩
    have h1 : ∫ w, g w ∂Q_XY = ∫ z, g (ι z) ∂P_XY := by
      rw [hQ_eq]
      exact integral_map hι_meas.aemeasurable (hQ_eq ▸ hgQ.aestronglyMeasurable)
    have h2 : ∫ w, g w ∂marginalProd Q_XY = ∫ z, g (ι z) ∂marginalProd P_XY := by
      rw [hmarg_eq]
      exact integral_map hι_meas.aemeasurable (hmarg_eq ▸ hgM.aestronglyMeasurable)
    have h3 : ∫ w, g w ^ 2 ∂Q_XY = ∫ z, (g (ι z)) ^ 2 ∂P_XY := by
      rw [hQ_eq]
      exact integral_map hι_meas.aemeasurable
        (((hQ_eq ▸ hgQ.aestronglyMeasurable).pow 2).congr (ae_of_all _ fun _ ↦ rfl))
    have h4 : ∫ w, g w ^ 2 ∂marginalProd Q_XY = ∫ z, (g (ι z)) ^ 2 ∂marginalProd P_XY := by
      rw [hmarg_eq]
      exact integral_map hι_meas.aemeasurable
        (((hmarg_eq ▸ hgM.aestronglyMeasurable).pow 2).congr (ae_of_all _ fun _ ↦ rfl))
    rw [rpcPopulationScore_def, rpcPopulationScore_def, h1, h2, h3, h4]
    rfl
  have hjRPC_eq : jRPC α β γ Q_XY = jRPC α β γ P_XY := by
    have hset : rpcPopulationScore α β γ Q_XY '' admissibleCritics Q_XY =
        rpcPopulationScore α β γ P_XY '' admissibleCritics P_XY := by
      ext y
      constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨hf, hsc⟩ := hscore_map hg
        exact ⟨g ∘ ι, hf, hsc.symm⟩
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨hfP, hfM⟩ := mem_admissibleCritics_iff.mp hf
        obtain ⟨f₀, hf₀_meas, haeP, haeM⟩ :=
          exists_measurable_ae_eq_pair' hfP.aestronglyMeasurable hfM.aestronglyMeasurable
        let g : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
          Function.extend ι f₀ 0
        have hg_meas : Measurable g := hι_emb.measurable_extend hf₀_meas measurable_const
        have hg_comp : g ∘ ι = f₀ := funext fun z ↦ hι_emb.injective.extend_apply f₀ 0 z
        have hf₀P : MemLp f₀ 2 P_XY := hfP.ae_eq haeP.symm
        have hf₀M : MemLp f₀ 2 (marginalProd P_XY) := hfM.ae_eq haeM.symm
        have hgQ : MemLp g 2 Q_XY := by
          rw [hQ_eq]
          exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable hι_meas.aemeasurable).mpr
            (hg_comp.symm ▸ hf₀P)
        have hgM : MemLp g 2 (marginalProd Q_XY) := by
          rw [hmarg_eq]
          exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable hι_meas.aemeasurable).mpr
            (hg_comp.symm ▸ hf₀M)
        have hgm : g ∈ admissibleCritics Q_XY := mem_admissibleCritics_iff.mpr ⟨hgQ, hgM⟩
        have hsc0 : rpcPopulationScore α β γ P_XY f₀ = rpcPopulationScore α β γ P_XY f := by
          rw [rpcPopulationScore_def, rpcPopulationScore_def,
            integral_congr_ae haeP, integral_congr_ae haeM,
            integral_congr_ae (haeP.mono fun _ h ↦ congrArg (· ^ 2) h),
            integral_congr_ae (haeM.mono fun _ h ↦ congrArg (· ^ 2) h)]
        refine ⟨g, hgm, ?_⟩
        rw [(hscore_map hgm).2, hg_comp, hsc0]
    rw [jRPC_def, jRPC_def, hset]
  obtain ⟨N, B, hB_pos, hΘ_comp, hΘ_ne, hQ_bdd, hQ_bias⟩ :=
    exists_rpcSigmoidBox_approxBias_le dx dy hα hβ hγ Q_XY hε
  set cL : ℝ := -α / γ
  set cU : ℝ := 1 / β
  have hc : cL < cU := (div_neg_of_neg_of_pos (neg_neg_of_pos hα) hγ).trans (by positivity)
  set Θ := rpcSigmoidBox dx dy N B cL cU
  let F : (Fin (rpcSigmoidParamDim dx dy N) → ℝ) → Bx × By → ℝ :=
    fun θ z ↦ rpcSigmoidEval θ (z.1.1, z.2.1)
  have hF_bdd : IsBoundedCriticFamily Θ F cL cU := by
    rw [isBoundedCriticFamily_iff]
    intro θ hθ
    obtain ⟨hm, hb⟩ := (isBoundedCriticFamily_iff.mp hQ_bdd) θ hθ
    exact ⟨hm.comp hι_meas, fun z ↦ hb (ι z)⟩
  obtain ⟨ρ, hρ_pos, hSmooth_on⟩ :=
    isSmoothCriticFamilyOn_rpcSigmoidBox dx dy N hc.le hB_pos.le (by positivity : 0 ≤ 2 * R_in)
  have hF_smooth : IsSmoothCriticFamily Θ F ρ := by
    rw [isSmoothCriticFamily_iff]
    intro z θ₁ hθ₁ θ₂ hθ₂
    have hz_mem : ι z ∈
        {w : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) | ‖concatEuclid w‖ ≤ 2 * R_in} :=
      norm_concatEuclid_le hR_in.le z
    exact (isSmoothCriticFamilyOn_iff.mp hSmooth_on) (ι z) hz_mem θ₁ hθ₁ θ₂ hθ₂
  have hbias_eq : rpcApproxBias α β γ P_XY Θ F = rpcApproxBias α β γ Q_XY Θ rpcSigmoidEval := by
    rw [rpcApproxBias_def, rpcApproxBias_def]
    congr 1
    ext y
    refine exists_congr fun θ ↦ and_congr_right fun hθ ↦ ?_
    obtain ⟨hm, hb⟩ := (isBoundedCriticFamily_iff.mp hQ_bdd) θ hθ
    have hadm : rpcSigmoidEval θ ∈ admissibleCritics Q_XY := by
      refine mem_admissibleCritics_of_bounded hm (B := max |cU| |cL|) fun w ↦ ?_
      obtain ⟨hlo, hhi⟩ := hb w
      exact abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le cL).trans hlo),
        hhi.trans ((le_abs_self cU).trans (le_max_left _ _))⟩
    have hsc := (hscore_map hadm).2
    have hcomp : rpcSigmoidEval θ ∘ ι = F θ := rfl
    dsimp only
    rw [hjRPC_eq, hsc, hcomp]
  have hP_bias : rpcApproxBias α β γ P_XY Θ F ≤ ε := hbias_eq ▸ hQ_bias
  set R_Θ : ℝ := max B (max |cU - cL| |cL|)
  have hR_Θ_nn : 0 ≤ R_Θ := le_trans hB_pos.le (le_max_left _ _)
  have hΘ_ball : Θ ⊆ Metric.closedBall (0 : Fin (rpcSigmoidParamDim dx dy N) → ℝ) R_Θ := by
    intro θ hθ
    rw [Metric.mem_closedBall, dist_pi_le_iff hR_Θ_nn]
    intro k
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    dsimp only [Θ] at hθ
    rw [rpcSigmoidBox_def, Set.mem_univ_pi] at hθ
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hi := hθ (Fin.castAdd 2 i)
      simp only [Fin.addCases_left, Set.mem_Icc] at hi
      exact (abs_le.mpr hi).trans (le_max_left _ _)
    · fin_cases j
      · have h0 := hθ (Fin.natAdd (N * (dx + dy) + N + N + 1) 0)
        simp only [Fin.addCases_right, Matrix.cons_val_zero, Set.mem_Icc] at h0
        change |θ (Fin.natAdd (N * (dx + dy) + N + N + 1) 0)| ≤ R_Θ
        rw [le_antisymm h0.2 h0.1]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · have h1 := hθ (Fin.natAdd (N * (dx + dy) + N + N + 1) 1)
        simp only [Fin.addCases_right, Matrix.cons_val_one, Matrix.cons_val_zero,
          Set.mem_Icc] at h1
        change |θ (Fin.natAdd (N * (dx + dy) + N + N + 1) 1)| ≤ R_Θ
        rw [le_antisymm h1.2 h1.1]
        exact (le_max_right _ _).trans (le_max_right _ _)
  have hd_pos : 0 < rpcSigmoidParamDim dx dy N := Nat.succ_pos _
  set C := rpcConsistencyConst α β γ cL cU ρ R_Θ
  have hC_pos : 0 < C := rpcConsistencyConst_pos hα hβ hγ hc hρ_pos hR_Θ_nn
  refine ⟨N, B, C, hB_pos, hC_pos, hΘ_comp, hΘ_ne, hF_bdd, hP_bias, fun {n m} hn hm {δ} hδ ↦ ?_⟩
  have hcons := (jRPCEmpirical_consistency_bound_fin hd_pos hα hβ hγ hc hρ_pos hR_Θ_nn
    P_XY hΘ_comp hΘ_ne hΘ_ball hF_bdd hF_smooth hn hm hδ).2
  obtain ⟨θStar, _, _, hprob⟩ := hcons
  refine hprob.trans (measureReal_mono (fun s hs ↦ ?_) (measure_ne_top _ _))
  exact hs.1.trans (add_le_add_left hP_bias _)

end EndToEndSigmoidConsistency

/-! ### 4. Counterexample to the Rearrangement Display in `proof_prop2.tex` -/

section ProofProp2RearrangementCounterexample

/-- Concrete continuous non-atomic correlated probability model (`corrRealMeas` on `ℝ × ℝ`) and
compact nontrivial `[-1, 1]`-bounded `1`-smooth critic family demonstrating that replacing
`- (1 / m) ∑_{j=1}^m (α f + (γ/2) f²)` by `+ (1 / m) ∑_{j=m}^n (α f + (γ/2) f²)` in the
unnumbered rearrangement of `sections/proofs/proof_prop2.tex` alters the empirical objective under
aligned 1-based sample indexing (`0 ≠ 2` for `n = m = 1` sign reversal alone, and `0 ≠ 7 / 2` for
`n = 2`, `m = 1` with `ys 2 = ys 1`), whereas `rpcEmpiricalScore_eq_quadTerms` gives the exact
identity. -/
theorem exists_counterexample_proof_prop2_rearrangement :
    ∃ (P_XY : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P_XY)
      (Θ : Set ℝ) (F : ℝ → ℝ × ℝ → ℝ) (xs ys : ℕ → ℝ × ℝ),
      P_XY ≪ marginalProd P_XY ∧
      IsCompact Θ ∧ Θ.Nontrivial ∧
      IsBoundedCriticFamily Θ F (-1) 1 ∧
      IsSmoothCriticFamily Θ F 1 ∧
      ys 2 = ys 1 ∧
      jRPCEmpirical 1 1 1 Θ F (fun i : Fin 1 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1)) ≠
        sSup ((fun θ ↦
          ((1 / (1 : ℝ)) * ∑ i ∈ Finset.Icc 1 1,
              posQuadTerm 1 (F θ (xs i)) +
            (1 / (1 : ℝ)) * ∑ j ∈ Finset.Icc 1 1,
              negQuadTerm 1 1 (F θ (ys j)))) '' Θ) ∧
      jRPCEmpirical 1 1 1 Θ F (fun i : Fin 2 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1)) ≠
        sSup ((fun θ ↦
          ((1 / (2 : ℝ)) * ∑ i ∈ Finset.Icc 1 2,
              posQuadTerm 1 (F θ (xs i)) +
            (1 / (1 : ℝ)) * ∑ j ∈ Finset.Icc 1 2,
              negQuadTerm 1 1 (F θ (ys j)))) '' Θ) := by
  have hac : corrRealMeas ≪ marginalProd corrRealMeas := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hzero ↦ ?_
    rw [marginalProd_corrRealMeas, add_apply, add_apply, add_apply] at hzero
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, add_eq_zero, mul_eq_zero] at hzero
    have hq : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
    rw [corrRealMeas, add_apply, add_apply, add_apply]
    simp only [smul_apply, hzero.1.1.1.resolve_left hq, hzero.1.1.2.resolve_left hq,
      hzero.1.2.resolve_left hq, hzero.2.resolve_left hq, smul_zero, add_zero]
  let Θ : Set ℝ := Set.Icc (0 : ℝ) 1
  let F : ℝ → ℝ × ℝ → ℝ := fun θ _ ↦ θ
  let xs : ℕ → ℝ × ℝ := fun _ ↦ (0, 0)
  let ys : ℕ → ℝ × ℝ := fun _ ↦ (0, 0)
  have hΘ_comp : IsCompact Θ := isCompact_Icc
  have hΘ_ne : Θ.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hΘ_nontriv : Θ.Nontrivial := ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩,
    by norm_num⟩
  have hF_bdd : IsBoundedCriticFamily Θ F (-1) 1 := by
    rw [isBoundedCriticFamily_iff]
    intro θ hθ
    exact ⟨measurable_const, fun _ ↦ ⟨by linarith [hθ.1], hθ.2⟩⟩
  have hF_smooth : IsSmoothCriticFamily Θ F 1 := by
    rw [isSmoothCriticFamily_iff]
    intro _ θ₁ _ θ₂ _
    rw [one_mul, Real.dist_eq]
  refine ⟨corrRealMeas, inferInstance, Θ, F, xs, ys, hac, hΘ_comp, hΘ_nontriv, hF_bdd, hF_smooth,
    rfl, ?_, ?_⟩
  · have hlhs1_pt : ∀ θ ∈ Θ,
        rpcEmpiricalScore 1 1 1 (fun i : Fin 1 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1))
            (F θ) = -(θ ^ 2) := fun θ _ ↦ by
      rw [rpcEmpiricalScore_eq_quadTerms]
      simp only [F, posQuadTerm_def, negQuadTerm_def, Fin.sum_univ_one]
      norm_num
      ring
    have hlhs1_eq :
        jRPCEmpirical 1 1 1 Θ F (fun i : Fin 1 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1)) =
          0 := by
      rw [jRPCEmpirical_def]
      refine le_antisymm (csSup_le (hΘ_ne.image _) ?_) ?_
      · rintro _ ⟨θ, hθ, rfl⟩
        dsimp only
        rw [hlhs1_pt θ hθ]
        linarith [sq_nonneg θ]
      · have h0 : (0 : ℝ) ∈ Θ := ⟨by norm_num, by norm_num⟩
        have h0_val :
            rpcEmpiricalScore 1 1 1 (fun i : Fin 1 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1))
              (F 0) = 0 := by rw [hlhs1_pt 0 h0]; norm_num
        have hbdd : BddAbove ((fun θ ↦
            rpcEmpiricalScore 1 1 1 (fun i : Fin 1 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1))
              (F θ)) '' Θ) :=
          ⟨0, by rintro _ ⟨θ, hθ, rfl⟩; dsimp only; rw [hlhs1_pt θ hθ]; linarith [sq_nonneg θ]⟩
        exact h0_val ▸ le_csSup hbdd ⟨0, h0, rfl⟩
    have hrhs1_ge : (2 : ℝ) ≤ sSup ((fun θ ↦
        ((1 / (1 : ℝ)) * ∑ i ∈ Finset.Icc 1 1, posQuadTerm 1 (F θ (xs i)) +
          (1 / (1 : ℝ)) * ∑ j ∈ Finset.Icc 1 1, negQuadTerm 1 1 (F θ (ys j)))) '' Θ) := by
      have h1 : (1 : ℝ) ∈ Θ := ⟨by norm_num, by norm_num⟩
      have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      have hval : (1 / (1 : ℝ)) * ∑ i ∈ Finset.Icc 1 1, posQuadTerm 1 (F 1 (xs i)) +
          (1 / (1 : ℝ)) * ∑ j ∈ Finset.Icc 1 1, negQuadTerm 1 1 (F 1 (ys j)) = 2 := by
        simp only [hIcc1, Finset.sum_singleton, F, posQuadTerm_def, negQuadTerm_def]
        norm_num
      refine hval ▸ le_csSup ⟨4, ?_⟩ ⟨1, h1, rfl⟩
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only
      simp only [hIcc1, Finset.sum_singleton, F, posQuadTerm_def, negQuadTerm_def]
      nlinarith [hθ.1, hθ.2]
    linarith
  · have hlhs_pt : ∀ θ ∈ Θ,
        rpcEmpiricalScore 1 1 1 (fun i : Fin 2 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1))
            (F θ) = -(θ ^ 2) := fun θ _ ↦ by
      rw [rpcEmpiricalScore_eq_quadTerms]
      simp only [F, posQuadTerm_def, negQuadTerm_def, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num
      ring
    have hlhs_eq :
        jRPCEmpirical 1 1 1 Θ F (fun i : Fin 2 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1)) =
          0 := by
      rw [jRPCEmpirical_def]
      refine le_antisymm (csSup_le (hΘ_ne.image _) ?_) ?_
      · rintro _ ⟨θ, hθ, rfl⟩
        dsimp only
        rw [hlhs_pt θ hθ]
        linarith [sq_nonneg θ]
      · have h0 : (0 : ℝ) ∈ Θ := ⟨by norm_num, by norm_num⟩
        have h0_val :
            rpcEmpiricalScore 1 1 1 (fun i : Fin 2 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1))
              (F 0) = 0 := by rw [hlhs_pt 0 h0]; norm_num
        have hbdd : BddAbove ((fun θ ↦
            rpcEmpiricalScore 1 1 1 (fun i : Fin 2 ↦ xs (i.1 + 1)) (fun j : Fin 1 ↦ ys (j.1 + 1))
              (F θ)) '' Θ) :=
          ⟨0, by rintro _ ⟨θ, hθ, rfl⟩; dsimp only; rw [hlhs_pt θ hθ]; linarith [sq_nonneg θ]⟩
        exact h0_val ▸ le_csSup hbdd ⟨0, h0, rfl⟩
    have hrhs_ge : (7 / 2 : ℝ) ≤ sSup ((fun θ ↦
        ((1 / (2 : ℝ)) * ∑ i ∈ Finset.Icc 1 2, posQuadTerm 1 (F θ (xs i)) +
          (1 / (1 : ℝ)) * ∑ j ∈ Finset.Icc 1 2, negQuadTerm 1 1 (F θ (ys j)))) '' Θ) := by
      have h1 : (1 : ℝ) ∈ Θ := ⟨by norm_num, by norm_num⟩
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      have hval : (1 / (2 : ℝ)) * ∑ i ∈ Finset.Icc 1 2, posQuadTerm 1 (F 1 (xs i)) +
          (1 / (1 : ℝ)) * ∑ j ∈ Finset.Icc 1 2, negQuadTerm 1 1 (F 1 (ys j)) = 7 / 2 := by
        simp only [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), F, posQuadTerm_def,
          negQuadTerm_def]
        norm_num
      refine hval ▸ le_csSup ⟨4, ?_⟩ ⟨1, h1, rfl⟩
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only
      simp only [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), F, posQuadTerm_def,
        negQuadTerm_def]
      nlinarith [hθ.1, hθ.2]
    linarith

end ProofProp2RearrangementCounterexample

end Papers.arxiv_2103_11275
