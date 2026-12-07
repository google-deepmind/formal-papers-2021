module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.BilevelSBMA

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# SBMA Errata Counterexamples and Concrete 2D Intended-Domain Witness

Formalizes the three Appendix I source discrepancy counterexamples and the concrete 2D quadratic
bilevel
intended-domain witness over `EuclideanSpace ℝ (Fin 2)` and `Fin 4` for
`Papers.«arxiv-2104.14840».sbma_convergence` (`arXiv:2104.14840v7`, Appendix I).

## Main declarations

* `Papers.«arxiv-2104.14840».exists_sbma_swapped_coeff_counterexample` — counterexample showing
  the cyclic permutation of `(C_2, C_3, C_4)` in Lemma 16 (`\label{lem:sbo_var_1_proj}`,
  `lines 2105–2108`) fails.
* `Papers.«arxiv-2104.14840».exists_sbma_proj_radius_counterexample` — counterexample showing
  `\label{eqn:sbo_proj}` (`lines 2036, 2048, 2055`) cannot project `V` onto operator-norm radius
  `L_{gxy}` or `1 / L_{gxy}`.
* `Papers.«arxiv-2104.14840».exists_sbma_thm6_missing_eps_counterexample` — counterexample showing
  Theorem 6's `T ≥ 20 Δ_F / η_x` bound (`line 2067`) without `/ ε²` fails `ε`-stationarity.
* `Papers.«arxiv-2104.14840».exists_bilevelSBMA_witness` — joint 2D non-degenerate witness with
  `G_{xy} ≠ 0`, `G_{yy} ≠ I`, and non-constant unbiased stochastic oracles satisfying every
  hypothesis and conclusion of `sbma_convergence`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2104_14840

/-! ### Source Discrepancy Counterexamples and Concrete 2D Intended-Domain Witness -/

section CounterexampleAndWitness

private lemma norm_euclideanSingle {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (a : ℝ) :
    ‖(EuclideanSpace.single i a : EuclideanSpace ℝ ι)‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
  · simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma euclideanSingle_eq_smul {ι : Type*} [DecidableEq ι] (i : ι) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ ι) = a • EuclideanSpace.single i 1 := by
  ext j; simp

/-- **Erratum counterexample for Lemma 16 (`lem:sbo_var_1_proj`, lines 2105–2108):** the paper's
statement cyclically permutes the variance coefficients `(C_2, C_3, C_4)` (attaching `C_2` to
`‖v - ∇_y f‖²`, `C_3` to `‖V - ∇²_{xy} g‖²`, and `C_4` to `‖H - (∇²_{yy} g)⁻¹‖²`), whereas the
proof (`lines 2141–2148`) pairs `C_2 = sbmaCV` with `V`, `C_3 = sbmaCH` with `H`, and
`C_4 = sbmaCv` with `v`. On `EuclideanSpace ℝ (Fin 1)` with `C_fy = 1`, `C_gxy = 10`, `lam = 1`,
`v = e_0`, `V = 10 I`, `H = I`, and `y = y*(x)`, the true squared error is `100` while the
paper's cyclically permuted bound is `2 * C_2 = 12 < 100`. -/
theorem exists_sbma_swapped_coeff_counterexample :
    ∃ (u : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 1))
      (V H : FrobMat 1 1)
      (gx_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gy_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Gxy Gyy_inv : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
      (yStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x y : EuclideanSpace ℝ (Fin 1)),
      let C_fy : ℝ := 1
      let C_gxy : ℝ := 10
      let lam : ℝ := 1
      let C_0 : ℝ := bilevelC0 0 0 0 0 C_fy C_gxy lam
      (∀ x' y', ‖gy_f x' y'‖ ≤ C_fy) ∧
      (∀ x' y', ‖Gxy x' y'‖ ≤ C_gxy) ∧
      ‖v‖ ≤ C_fy ∧
      ‖frobMatToCLM V‖ ≤ C_gxy ∧
      ‖frobMatToCLM H‖ ≤ 1 / lam ∧
      ¬ (‖sbmaDir u v V H - bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x‖ ^ 2 ≤
          2 * (sbmaCu * ‖u - gx_f x (yStar x)‖ ^ 2 +
            sbmaCV C_fy lam * ‖v - gy_f x (yStar x)‖ ^ 2 +
            sbmaCH C_fy C_gxy * ‖V - clmToFrobMat (Gxy x (yStar x))‖ ^ 2 +
            sbmaCv C_gxy lam * ‖H - clmToFrobMat (Gyy_inv x (yStar x))‖ ^ 2 +
            C_0 * ‖y - yStar x‖ ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single 0 1
  let Gxy₀ : E →L[ℝ] E := (10 : ℝ) • 1
  let Gyy_inv₀ : E →L[ℝ] E := 1
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [norm_euclideanSingle, abs_of_pos zero_lt_one]
  have hGxy₀_norm : ‖Gxy₀‖ ≤ 10 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    simp only [Gxy₀, smul_apply, one_apply_eq_self, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    exact le_rfl
  refine ⟨0, e₀, clmToFrobMat Gxy₀, clmToFrobMat Gyy_inv₀,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ Gxy₀, fun _ _ ↦ Gyy_inv₀, fun _ ↦ 0, 0, 0, ?_⟩
  dsimp only
  refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ hGxy₀_norm, by simp [he₀_norm],
    by rw [frobMatToCLM_clmToFrobMat]; exact hGxy₀_norm,
    by
      rw [frobMatToCLM_clmToFrobMat, div_one]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E),
    ?_⟩
  have hdir : sbmaDir (0 : E) e₀ (clmToFrobMat Gxy₀) (clmToFrobMat Gyy_inv₀) =
      -((10 : ℝ) • e₀) := by
    rw [sbmaDir_def, frobMatToCLM_clmToFrobMat, frobMatToCLM_clmToFrobMat]
    simp [Gxy₀, Gyy_inv₀]
  have hgrad : bilevelHypergrad (fun _ _ : E ↦ (0 : E)) (fun _ _ ↦ 0)
      (fun _ _ ↦ Gxy₀) (fun _ _ ↦ Gyy_inv₀) (fun _ ↦ 0) 0 = 0 := by
    simp [bilevelHypergrad_def, bilevelApproxGrad_def]
  rw [hdir, hgrad, sub_zero, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 10), he₀_norm, mul_one, sub_self, sub_self, sub_self,
    sub_zero, norm_zero, zero_pow two_ne_zero, he₀_norm]
  norm_num [sbmaCV_def, bilevelC0_def]

/-- **Erratum counterexample for `V_{t+1}` projection radius (`eqn:sbo_proj`, lines 2036, 2048,
2055):** `eqn:sbo_proj` projects `V_{t+1}` onto the operator-norm ball of radius `L_gxy` (or
`1 / L_gxy`), where `L_gxy` is the Lipschitz constant of `∇²_{xy} g`, rather than the operator-norm
bound `C_gxy` (`ass:5_proj`, line 2021). For the smooth lower-level objective
`g(x, y) = ‖y‖² / 2 + (x₀ + arctan x₀) y₀` on `EuclideanSpace ℝ (Fin 1)`, the cross-Hessian
`∇²_{xy} g(x, y) = (1 + (1 + x₀²)⁻¹) I` is strictly `L_gxy`-Lipschitz with `L_gxy = 1 > 0` and
bounded by `C_gxy = 2`, so `∇²_{xy} g(0, 0) = 2 I` lies in `opNormBall 1 1 C_gxy` (`radius 2`)
but outside both `opNormBall 1 1 L_gxy` (`radius 1`) and `opNormBall 1 1 (1 / L_gxy)`
(`radius 1`). -/
theorem exists_sbma_proj_radius_counterexample :
    ∃ (Gxy : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
      (L_gxy C_gxy : ℝ),
      0 < L_gxy ∧ 0 < C_gxy ∧
      (∀ x₁ x₂ y₁ y₂,
        ‖clmToFrobMat (Gxy x₁ y₁) - clmToFrobMat (Gxy x₂ y₂)‖ ≤
          L_gxy * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
      (∀ x y, ‖Gxy x y‖ ≤ C_gxy) ∧
      clmToFrobMat (Gxy 0 0) ∈ opNormBall 1 1 C_gxy ∧
      clmToFrobMat (Gxy 0 0) ∉ opNormBall 1 1 L_gxy ∧
      clmToFrobMat (Gxy 0 0) ∉ opNormBall 1 1 (1 / L_gxy) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let φ : ℝ → ℝ := fun t ↦ 1 + (1 + t ^ 2)⁻¹
  let Gxy : E → E → (E →L[ℝ] E) := fun x _ ↦ φ (x 0) • (1 : E →L[ℝ] E)
  have hφ_pos : ∀ t, 0 < φ t := fun t ↦ by dsimp only [φ]; positivity
  have hφ_le : ∀ t, φ t ≤ 2 := fun t ↦ by
    dsimp only [φ]
    have h1 : (1 + t ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
    linarith
  have hφ_lip : ∀ a b : ℝ, |φ a - φ b| ≤ |a - b| := fun a b ↦ by
    have ha : (0 : ℝ) < 1 + a ^ 2 := by positivity
    have hb : (0 : ℝ) < 1 + b ^ 2 := by positivity
    have hdiff : φ a - φ b = (b - a) * (b + a) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
      dsimp only [φ]; field_simp [ha.ne', hb.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_sub_comm b a,
      abs_of_pos (mul_pos ha hb)]
    have hnum : |b + a| ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
      have htri : |b + a| ≤ |b| + |a| := abs_add_le b a
      have hsq : |b| + |a| ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
        have h1 : 0 ≤ (|a| - 1 / 2) ^ 2 + (|b| - 1 / 2) ^ 2 + a ^ 2 * b ^ 2 := by positivity
        nlinarith [sq_abs a, sq_abs b]
      exact htri.trans hsq
    rw [div_le_iff₀ (mul_pos ha hb)]
    exact mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
  have hnorm_smul_id : ∀ c : ℝ, ‖c • (1 : E →L[ℝ] E)‖ = |c| := fun c ↦ by simp [norm_smul]
  have hnorm0 : ‖Gxy 0 0‖ = 2 := by
    dsimp only [Gxy]; rw [hnorm_smul_id]; dsimp only [φ]; norm_num
  refine ⟨Gxy, 1, 2, zero_lt_one, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y₁ y₂
    have hsub : clmToFrobMat (Gxy x₁ y₁) - clmToFrobMat (Gxy x₂ y₂) =
        clmToFrobMat ((φ (x₁ 0) - φ (x₂ 0)) • (1 : E →L[ℝ] E)) := by
      rw [← map_sub]; congr 1; ext v i; simp [Gxy, sub_mul]
    rw [hsub]
    have hle := norm_clmToFrobMat_le ((φ (x₁ 0) - φ (x₂ 0)) • (1 : E →L[ℝ] E))
    simp only [Nat.cast_one, Real.sqrt_one, one_mul, hnorm_smul_id] at hle
    have hx_norm : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x₁ - x₂) (0 : Fin 1)
    linarith [hφ_lip (x₁ 0) (x₂ 0), norm_nonneg (y₁ - y₂)]
  · intro x y
    dsimp only [Gxy]; rw [hnorm_smul_id, abs_of_pos (hφ_pos _)]; exact hφ_le _
  · rw [mem_opNormBall_iff, frobMatToCLM_clmToFrobMat, hnorm0]
  · rw [mem_opNormBall_iff, frobMatToCLM_clmToFrobMat, hnorm0]; norm_num
  · rw [mem_opNormBall_iff, frobMatToCLM_clmToFrobMat, hnorm0]; norm_num

private def ceSbmaAB (γ η_x a₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, a₀)
  | t + 1 =>
      let p := ceSbmaAB γ η_x a₀ t
      let b' := (1 - γ) * p.2 + γ * p.1
      (p.1 - η_x * b', b')

private lemma neumannProd_id_two (n : ℕ) :
    neumannProd (2 : ℝ) (fun _ ↦ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) n =
      ((1 / 2 : ℝ) ^ n) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  induction n with
  | zero => simp [neumannProd_zero]
  | succ m ih =>
    rw [neumannProd_succ, ih]
    ext v i
    simp [pow_succ]; ring

/-- **Erratum counterexample for missing `/ ε²` in Theorem 6 horizon bound (`thm:6`, line 2067):**
Theorem 6 states `T ≥ 20 Δ_F / η_x` without dividing by `ε²`. On the noiseless 2D quadratic bilevel
instance `f(x, y) = ‖x‖² / 2`, `g(x, y) = ‖y‖² / 2` (`Y = Set.univ`, `λ = 1`, `C_gyy = 2`,
`L_fx = L_gy = C_fy = C_gxy = L_y = σ = 1`, `L_fy = L_gxy = L_gyy = 0`, `L_F = 2`), starting at
`x₀ = u₀ = (1/10) e₀`, `y₀ = v₀ = 0`, `V₀ = 0`, `H₀ = I` (`Δ_F = 1/200`, all initial tracking
errors `δ_{y,0} = Δ_{fx,0} = Δ_{fy,0} = Δ_{gxy,0} = Δ_{gyy,0} = 0`), executing `sbmaSeq` with
`ε = 1/20`, `k = 2048`, `γ = 10⁻¹²`, `η_y = 1 / 2000000`, `η_x = 10⁻¹⁴`, and `T = 10¹³` satisfies
every Assumption 5, `IsFilteredSbmaOracle`, step-size, `k`, and printed `T ≥ 20 Δ_F / η_x` bound,
yet every iterate `t ≤ T` has `‖∇F(x_t)‖ ≥ 9 / 100 > ε = 1 / 20`, violating both average squared
hypergradient norm `≤ ε²` and `IsEpsStationary`. -/
theorem exists_sbma_thm6_missing_eps_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let P : Measure PUnit := Measure.dirac ()
    let Y : Set E := Set.univ
    let f : E → E → ℝ := fun x _ ↦ ‖x‖ ^ 2 / 2
    let g : E → E → ℝ := fun _ y ↦ ‖y‖ ^ 2 / 2
    let gx_f : E → E → E := fun x _ ↦ x
    let gy_f : E → E → E := fun _ _ ↦ 0
    let gy : E → E → E := fun _ y ↦ y
    let Gxy : E → E → (E →L[ℝ] E) := fun _ _ ↦ 0
    let Gyy : E → E → (E →L[ℝ] E) := fun _ _ ↦ 1
    let Gyy_inv : E → E → (E →L[ℝ] E) := fun _ _ ↦ 1
    let F : E → ℝ := fun x ↦ f x (bilevelArgmin g Y x)
    let gradF : E → E := bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Y)
    let L_F : ℝ := bilevelLF 1 0 0 0 1 1 1 1
    let γ : ℝ := 1 / 10 ^ 12
    let η_y : ℝ := 1 / 2000000
    let η_x : ℝ := 1 / 10 ^ 14
    let ε : ℝ := 1 / 20
    let Δ_F : ℝ := 1 / 200
    let k : ℕ := 2048
    let T : ℕ := 10 ^ 13
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit))
      (u x v y : ℕ → PUnit → E) (V H : ℕ → PUnit → FrobMat 2 2)
      (O_fx O_fy O_gy : ℕ → PUnit → E) (O_gxy : ℕ → PUnit → FrobMat 2 2)
      (O_gyy : ℕ → ℕ → PUnit → (E →L[ℝ] E)) (p : ℕ → PUnit → ℕ),
      TauCeti.HasLipschitzGrad L_F F gradF ∧
      (∀ z, (0 : ℝ) ≤ F z) ∧
      (∫ ω, (F (x 0 ω) - 0) ∂P ≤ Δ_F) ∧
      (∀ x', StrongConvexOn Y 1 (g x')) ∧
      (∀ x' y', HasFDerivAt (g x') (innerSL ℝ (gy x' y')) y') ∧
      (∀ x' y', IsLoewnerBounds (Gyy x' y') 1 2) ∧
      (∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) =
        sbmaSeq Y 1 1 1 2 k (u 0 ω) (v 0 ω) (V 0 ω) (H 0 ω) (x 0 ω) (y 0 ω)
          (1 - γ) η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
          (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t) ∧
      IsFilteredSbmaOracle P ℱ gx_f gy_f gy Gxy Gyy_inv
        x O_fx y O_fy O_gy O_gxy O_gyy p 2 1 1 (sbmaC5 2 2 1 k) k ∧
      γ ≤ ε ^ 2 / (80 * (sbmaCu * 1 ^ 2 + sbmaCv 1 1 * 1 ^ 2 +
        sbmaCV 1 1 * 1 ^ 2 + sbmaCH 1 1 * sbmaC5 2 2 1 k)) ∧
      η_y ≤ 1 * ε ^ 2 / ((80 * bilevelC0 1 0 0 0 1 1 1 + 1600 * (sbmaCu * 1 ^ 2)) * 1 ^ 2) ∧
      η_x ≤ min (η_y * 1 / (56 * Real.sqrt (bilevelC0 1 0 0 0 1 1 1 + sbmaCu + sbmaCv 1 1 +
          sbmaCV 1 1) * 1)) (γ / (8 * (1 + 1) * (sbmaCu * 1 ^ 2))) ∧
      (2 / 1 : ℝ) * Real.log ((4 / γ) * (4 / 1 + 4 * γ ^ 2 / 1) * (1 / (1 * ε ^ 2))) ≤ (k : ℝ) ∧
      32 * sbmaCH 1 1 * ((2 : ℝ) / 1 ^ 2) * (1 - 1 / 2) ^ (2 * k) ≤ ε ^ 2 / 4 ∧
      20 * Δ_F / η_x ≤ (T : ℝ) ∧
      (∫ ω, ‖y 0 ω - bilevelArgmin g Y (x 0 ω)‖ ^ 2 ∂P = 0) ∧
      (∫ ω, ‖u 1 ω - gx_f (x 0 ω) (bilevelArgmin g Y (x 0 ω))‖ ^ 2 ∂P = 0) ∧
      (∫ ω, ‖v 1 ω - gy_f (x 0 ω) (bilevelArgmin g Y (x 0 ω))‖ ^ 2 ∂P = 0) ∧
      (∫ ω, ‖V 1 ω - clmToFrobMat (Gxy (x 0 ω) (bilevelArgmin g Y (x 0 ω)))‖ ^ 2 ∂P = 0) ∧
      (∫ ω, ‖H 1 ω - clmToFrobMat (Gyy_inv (x 0 ω) (bilevelArgmin g Y (x 0 ω)))‖ ^ 2 ∂P = 0) ∧
      ¬ (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤ ε ^ 2) ∧
      ¬ IsEpsStationary (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (by omega)))
          gradF (fun q : PUnit × Fin (T + 1) ↦ x q.2 q.1) ε := by
  intro E P Y f g gx_f gy_f gy Gxy Gyy Gyy_inv F gradF L_F γ η_y η_x ε Δ_F k T
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit) :=
    ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) 1
  let HId : FrobMat 2 2 := clmToFrobMat (1 : E →L[ℝ] E)
  let u : ℕ → PUnit → E := fun t _ ↦ (ceSbmaAB γ η_x (1 / 10) t).2 • e₀
  let x : ℕ → PUnit → E := fun t _ ↦ (ceSbmaAB γ η_x (1 / 10) t).1 • e₀
  let v : ℕ → PUnit → E := fun _ _ ↦ 0
  let y : ℕ → PUnit → E := fun _ _ ↦ 0
  let V : ℕ → PUnit → FrobMat 2 2 := fun _ _ ↦ 0
  let H : ℕ → PUnit → FrobMat 2 2 := fun _ _ ↦ HId
  let O_fx : ℕ → PUnit → E := fun t _ ↦ (ceSbmaAB γ η_x (1 / 10) t).1 • e₀
  let O_fy : ℕ → PUnit → E := fun _ _ ↦ 0
  let O_gy : ℕ → PUnit → E := fun _ _ ↦ 0
  let O_gxy : ℕ → PUnit → FrobMat 2 2 := fun _ _ ↦ 0
  let O_gyy : ℕ → ℕ → PUnit → (E →L[ℝ] E) := fun _ _ _ ↦ 1
  let p : ℕ → PUnit → ℕ := fun _ _ ↦ 10
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [norm_euclideanSingle, abs_of_pos zero_lt_one]
  have hsc : StrongConvexOn Y 1 (fun z : E ↦ ‖z‖ ^ 2 / 2) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
    have hq : s * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - ‖s • a + t • b‖ ^ 2 = s * t * ‖a - b‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm b a]
      rw [show s = 1 - t by linarith]; ring
    dsimp only [smul_eq_mul]; nlinarith
  have hderiv : ∀ z : E, HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2 / 2) (innerSL ℝ z) z := fun z ↦ by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < 2 * c)] with w hw
    have hd : ‖w - z‖ < 2 * c := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hrem : ‖w‖ ^ 2 / 2 - ‖z‖ ^ 2 / 2 - innerSL ℝ z (w - z) = ‖w - z‖ ^ 2 / 2 := by
      have hsq : ‖z + (w - z)‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, w - z⟫_ℝ + ‖w - z‖ ^ 2 :=
        norm_add_sq_real z (w - z)
      rw [add_sub_cancel] at hsq
      simp only [innerSL_apply_apply]; linarith
    rw [hrem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (w - z)]
  have hargmin : ∀ z : E, bilevelArgmin g Y z = 0 := fun z ↦
    ((bilevelArgmin_stronglyConvex ⟨0, Set.mem_univ 0⟩ isClosed_univ zero_lt_one
      (fun _ ↦ hsc) (fun _ ↦ ((continuous_norm.pow 2).div_const 2).continuousOn) z).2
      0 (Set.mem_univ 0) fun w _ ↦ by
        change (‖(0 : E)‖ ^ 2 / 2 : ℝ) ≤ ‖w‖ ^ 2 / 2
        rw [norm_zero, zero_pow two_ne_zero, zero_div]; positivity).symm
  have hgradF_eq : gradF = id := by
    funext z; simp [gradF, bilevelHypergrad_def, bilevelApproxGrad_def, gx_f, gy_f, Gxy]
  have hLF_eq : L_F = 2 := by
    dsimp only [L_F]; rw [bilevelLF_def, bilevelC0_def]
    norm_num [Real.sqrt_eq_iff_mul_self_eq]
  have hF_lip : TauCeti.HasLipschitzGrad L_F F gradF := by
    rw [hLF_eq, hgradF_eq]
    exact (TauCeti.hasLipschitzGrad_iff (L := 2)).2 ⟨by norm_num, fun z ↦ hderiv z,
      fun a b ↦ by simpa using (by linarith [norm_nonneg (a - b)] : ‖a - b‖ ≤ 2 * ‖a - b‖)⟩
  have hHId_mem : HId ∈ opNormBall 2 2 (1 / (1 : ℝ)) := by
    rw [mem_opNormBall_iff]; dsimp only [HId]
    rw [frobMatToCLM_clmToFrobMat, div_one]; exact ContinuousLinearMap.norm_id_le
  have hneumann_eq : neumannInvEst (2 : ℝ) k 10 (fun _ ↦ (1 : E →L[ℝ] E)) = 1 := by
    rw [neumannInvEst_def, neumannProd_id_two, smul_smul]; dsimp only [k]
    norm_num
  have hseq : ∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) =
      sbmaSeq Y 1 1 1 2 k (u 0 ω) (v 0 ω) (V 0 ω) (H 0 ω) (x 0 ω) (y 0 ω)
        (1 - γ) η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
        (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t := by
    intro t ω
    induction t with
    | zero => simp [sbmaSeq_zero]
    | succ m ih =>
      rw [sbmaSeq_succ, ← ih]; dsimp only
      have hu' : (1 - γ) • u m ω + (1 - (1 - γ)) • O_fx m ω = u (m + 1) ω := by
        simp only [u, O_fx, ceSbmaAB, sub_sub_cancel, smul_smul, ← add_smul]
      have hv' : Optimization.metricProj (Metric.closedBall (0 : E) 1)
          ((1 - γ) • v m ω + (1 - (1 - γ)) • O_fy m ω) = 0 := by
        simp only [v, O_fy, smul_zero, add_zero]
        exact Optimization.metricProj_eq_self (Metric.mem_closedBall_self zero_le_one)
      have hV' : Optimization.metricProj (opNormBall 2 2 1)
          ((1 - γ) • V m ω + (1 - (1 - γ)) • O_gxy m ω) = 0 := by
        simp only [V, O_gxy, smul_zero, add_zero]
        exact Optimization.metricProj_eq_self (by rw [mem_opNormBall_iff]; simp)
      have hH' : Optimization.metricProj (opNormBall 2 2 (1 / 1))
          ((1 - γ) • H m ω + (1 - (1 - γ)) •
            clmToFrobMat (neumannInvEst 2 k (p m ω) (fun i ↦ O_gyy m i ω))) = HId := by
        simp only [H, p, O_gyy, hneumann_eq, sub_sub_cancel]
        rw [← add_smul, show (1 - γ) + γ = (1 : ℝ) by ring, one_smul]
        exact Optimization.metricProj_eq_self hHId_mem
      have hy' : Optimization.metricProj Y (y m ω - η_y • O_gy m ω) = 0 := by
        simp only [y, O_gy, smul_zero, sub_zero]
        exact Optimization.metricProj_eq_self (Set.mem_univ 0)
      rw [hu', hv', hV', hH', hy']
      have hx' : x m ω - η_x • sbmaDir (u (m + 1) ω) 0 0 HId = x (m + 1) ω := by
        simp only [sbmaDir_def, map_zero, sub_zero, x, u, ceSbmaAB, smul_smul, ← sub_smul]
      rw [hx']
  have horacle : IsFilteredSbmaOracle P ℱ gx_f gy_f gy Gxy Gyy_inv
      x O_fx y O_fy O_gy O_gxy O_gyy p 2 1 1 (sbmaC5 2 2 1 k) k := by
    refine ⟨zero_le_one, by norm_num [sbmaC5_def, k], fun t ↦ ?_⟩
    have hh_eq : (fun ω ↦ clmToFrobMat (neumannInvEst 2 k (p t ω) (fun i ↦ O_gyy t i ω))) =
        fun _ ↦ HId := funext fun _ ↦ by simp [p, O_gyy, hneumann_eq, HId]
    have hh_ce : P[fun ω ↦ clmToFrobMat (neumannInvEst 2 k (p t ω) (fun i ↦ O_gyy t i ω)) |
        ℱ t] = fun _ ↦ HId := by rw [hh_eq, condExp_const (ℱ.le t)]
    refine ⟨memLp_const _, memLp_const _, memLp_const _, memLp_const _,
      by rw [hh_eq]; exact memLp_const _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact EventuallyEq.of_eq (condExp_const (ℱ.le t) _)
    · exact EventuallyEq.of_eq (condExp_const (ℱ.le t) _)
    · exact EventuallyEq.of_eq (condExp_const (ℱ.le t) _)
    · exact EventuallyEq.of_eq (by
        rw [condExp_const (ℱ.le t)]; funext _; simp [Gxy])
    · simp only [O_fx, gx_f, x, sub_self, norm_zero, zero_pow two_ne_zero, condExp_const (ℱ.le t)]
      exact Eventually.of_forall fun _ ↦ by norm_num
    · simp only [O_fy, gy_f, sub_self, norm_zero, zero_pow two_ne_zero, condExp_const (ℱ.le t)]
      exact Eventually.of_forall fun _ ↦ by norm_num
    · simp only [O_gy, gy, y, sub_self, norm_zero, zero_pow two_ne_zero, condExp_const (ℱ.le t)]
      exact Eventually.of_forall fun _ ↦ by norm_num
    · simp only [O_gxy, Gxy, map_zero, sub_self, norm_zero, zero_pow two_ne_zero,
        condExp_const (ℱ.le t)]
      exact Eventually.of_forall fun _ ↦ by norm_num
    · simp only [hh_ce, Gyy_inv, HId, sub_self, norm_zero]
      exact Eventually.of_forall fun _ ↦ by positivity
    · have hzero : (fun ω ↦ ‖clmToFrobMat (neumannInvEst 2 k (p t ω) (fun i ↦ O_gyy t i ω)) -
          P[fun ω ↦ clmToFrobMat (neumannInvEst 2 k (p t ω) (fun i ↦ O_gyy t i ω)) |
            ℱ t] ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        rw [hh_ce, congrFun hh_eq ω, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [hzero, condExp_const (ℱ.le t)]
      exact Eventually.of_forall fun _ ↦ by norm_num [sbmaC5_def, k]
  have hab_bounds : ∀ t ≤ T,
      ((1 / 10 : ℝ) * (1 - (t : ℝ) * η_x) ≤ (ceSbmaAB γ η_x (1 / 10) t).1 ∧
        (ceSbmaAB γ η_x (1 / 10) t).1 ≤ 1 / 10) ∧
      (0 ≤ (ceSbmaAB γ η_x (1 / 10) t).2 ∧ (ceSbmaAB γ η_x (1 / 10) t).2 ≤ 1 / 10) := by
    intro t ht
    induction t with
    | zero => exact ⟨⟨by simp [ceSbmaAB], by simp [ceSbmaAB]⟩,
        ⟨by simp [ceSbmaAB], by simp [ceSbmaAB]⟩⟩
    | succ m ih =>
      obtain ⟨⟨ha_lo, ha_hi⟩, ⟨hb_lo, hb_hi⟩⟩ := ih (Nat.le_of_succ_le ht)
      have hm_le : (m : ℝ) ≤ (10 ^ 13 : ℝ) := by exact_mod_cast (Nat.le_of_succ_le ht : m ≤ T)
      have ha_nn : 0 ≤ (ceSbmaAB γ η_x (1 / 10) m).1 := by dsimp only [η_x] at ha_lo; linarith
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [ceSbmaAB] <;>
        (try push_cast) <;> dsimp only [γ, η_x] at * <;> nlinarith
  have hgrad_lb : ∀ t ≤ T, (9 / 100 : ℝ) ≤ ‖gradF (x t ())‖ := fun t ht ↦ by
    rw [hgradF_eq, id_eq]
    have ha_lo := (hab_bounds t ht).1.1
    have ht_le : (t : ℝ) ≤ (10 ^ 13 : ℝ) := by exact_mod_cast ht
    have h9 : (9 / 100 : ℝ) ≤ (ceSbmaAB γ η_x (1 / 10) t).1 := by
      dsimp only [η_x] at ha_lo; linarith
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he₀_norm, mul_one]; exact h9
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  refine ⟨ℱ, u, x, v, y, V, H, O_fx, O_fy, O_gy, O_gxy, O_gyy, p,
    hF_lip, fun z ↦ by dsimp only [F, f]; positivity,
    by
      simp only [P, integral_dirac, sub_zero, F, f, x, ceSbmaAB, norm_smul, Real.norm_eq_abs,
        he₀_norm, mul_one, Δ_F]
      norm_num,
    fun _ ↦ hsc, fun _ y' ↦ hderiv y',
    fun _ _ ↦ ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl, fun w ↦ by
      simp only [Gyy, one_apply_eq_self, real_inner_self_eq_norm_sq]
      exact ⟨by nlinarith [sq_nonneg ‖w‖], by nlinarith [sq_nonneg ‖w‖]⟩⟩,
    hseq, horacle,
    by norm_num [γ, ε, sbmaCu_def, sbmaCv_def, sbmaCV_def, sbmaCH_def, sbmaC5_def, k],
    by norm_num [η_y, ε, bilevelC0_def, sbmaCu_def],
    by
      refine le_min ?_ (by norm_num [η_x, γ, sbmaCu_def])
      have hsq : Real.sqrt (bilevelC0 1 0 0 0 1 1 1 + sbmaCu + sbmaCv 1 1 + sbmaCV 1 1) ≤ 5 := by
        rw [Real.sqrt_le_iff]; norm_num [bilevelC0_def, sbmaCu_def, sbmaCv_def, sbmaCV_def]
      have hpos : 0 < 56 * Real.sqrt (bilevelC0 1 0 0 0 1 1 1 + sbmaCu + sbmaCv 1 1 +
          sbmaCV 1 1) * 1 := by
        have hgt : 0 < bilevelC0 1 0 0 0 1 1 1 + sbmaCu + sbmaCv 1 1 + sbmaCV 1 1 := by
          norm_num [bilevelC0_def, sbmaCu_def, sbmaCv_def, sbmaCV_def]
        positivity
      rw [le_div_iff₀ hpos]; dsimp only [η_x, η_y]; nlinarith,
    by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp : (2 : ℝ) ^ 60 ≤ Real.exp 1024 :=
        (pow_le_pow_left₀ (by norm_num) h2e 60).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num))
      have hlog : Real.log ((4 / γ) * (4 / 1 + 4 * γ ^ 2 / 1) * (1 / (1 * ε ^ 2))) ≤ 1024 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        dsimp only [γ, ε]; linarith [hexp]
      dsimp only [k]; linarith,
    by
      have hpow : (1 - 1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ 20 := by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [k]; omega)
      have hch : sbmaCH 1 1 = 6 := by norm_num [sbmaCH_def]
      rw [hch]
      calc 32 * 6 * ((2 : ℝ) / 1 ^ 2) * (1 - 1 / 2) ^ (2 * k)
          ≤ 32 * 6 * ((2 : ℝ) / 1 ^ 2) * (1 / 2 : ℝ) ^ 20 := by gcongr
        _ ≤ ε ^ 2 / 4 := by norm_num [ε],
    by norm_num [Δ_F, η_x, T],
    by simp [P, y, hargmin],
    by simp [P, u, x, gx_f, ceSbmaAB]; ring_nf; simp,
    by simp [P, v, gy_f],
    by simp [P, V, Gxy],
    by simp [P, H, HId, Gyy_inv],
    ?_, ?_⟩
  · intro hle
    have hsum : ((T : ℝ) + 1) * (81 / 10000 : ℝ) ≤ ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P := by
      have h1 : ∑ t ∈ Finset.range (T + 1), (81 / 10000 : ℝ) ≤
          ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P :=
        Finset.sum_le_sum fun t ht ↦ by
          simp only [P, integral_dirac]
          have h9 := hgrad_lb t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
          nlinarith
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        using h1
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
    rw [inv_mul_cancel_left₀ hTpos.ne'] at hmul
    dsimp only [ε] at hle; linarith
  · intro hstat
    rw [isEpsStationary_iff, ProbabilityTheory.integral_prod_uniformFinMeasure (by omega)
      (V := fun t u ↦ ‖gradF (x t u)‖) (fun _ _ ↦ integrable_dirac (by simp))] at hstat
    have hsum : ((T : ℝ) + 1) * (9 / 100 : ℝ) ≤ ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖gradF (x t ω)‖ ∂P := by
      have h1 : ∑ t ∈ Finset.range (T + 1), (9 / 100 : ℝ) ≤
          ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ∂P :=
        Finset.sum_le_sum fun t ht ↦ by
          simp only [P, integral_dirac]
          exact hgrad_lb t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        using h1
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
    rw [inv_mul_cancel_left₀ hTpos.ne'] at hmul
    rw [show ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 by push_cast; ring] at hstat
    dsimp only [ε] at hstat; linarith

private noncomputable def sbmaFin4Filtration :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) where
  seq | 0 => ⊥ | _ + 1 => inferInstance
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j with | zero => omega | succ _ => exact le_rfl
  le' i := by cases i with | zero => exact bot_le | succ _ => exact le_rfl

private noncomputable abbrev sbmaFin4Measure : Measure (Fin 4) :=
  ProbabilityTheory.uniformFinMeasure 4 (by omega)

private lemma condExp_bot_sbmaFin4 {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (f : Fin 4 → H) :
    sbmaFin4Measure[f | sbmaFin4Filtration 0] = fun _ ↦ ∫ ω, f ω ∂sbmaFin4Measure := by
  change sbmaFin4Measure[f | ⊥] = _
  rw [condExp_bot' (f := f)]
  ext _
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, inv_one, one_smul]

private def sbmaRad4 (ω : Fin 4) : ℝ := if ω.1 < 2 then 1 else -1

private lemma sbmaRad4_sq (ω : Fin 4) : sbmaRad4 ω ^ 2 = 1 := by
  fin_cases ω <;> norm_num [sbmaRad4]

private lemma integral_sbmaRad4 : ∫ ω, sbmaRad4 ω ∂sbmaFin4Measure = 0 := by
  rw [sbmaFin4Measure, ProbabilityTheory.integral_uniformFinMeasure, Fin.sum_univ_four]
  norm_num [sbmaRad4]

private lemma memLp_sbmaFin4 {W : Type} [NormedAddCommGroup W] [SecondCountableTopology W]
    [MeasurableSpace W] [BorelSpace W] (φ : Fin 4 → W) : MemLp φ 2 sbmaFin4Measure :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun ω ↦ ‖φ ω‖)
    (Eventually.of_forall fun ω ↦ Finset.le_sup' (fun ω ↦ ‖φ ω‖) (Finset.mem_univ ω))

private lemma stronglyMeasurable_sbmaFin4_succ {W : Type} [NormedAddCommGroup W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W] (t : ℕ) (φ : Fin 4 → W) :
    StronglyMeasurable[sbmaFin4Filtration (t + 1)] φ := by
  change StronglyMeasurable φ
  exact Measurable.of_discrete.stronglyMeasurable

private abbrev sbmaWitE := EuclideanSpace ℝ (Fin 2)
private noncomputable def sbmaWitC : sbmaWitE := EuclideanSpace.single 0 1
private noncomputable def sbmaWitGyy0 : sbmaWitE →L[ℝ] sbmaWitE := (2 : ℝ) • 1
private noncomputable def sbmaWitGyyInv0 : sbmaWitE →L[ℝ] sbmaWitE := (2⁻¹ : ℝ) • 1
private noncomputable def sbmaWitGyx : sbmaWitE →L[ℝ] sbmaWitE := (1 : ℝ) • 1
private noncomputable def sbmaWitGxy0 : sbmaWitE →L[ℝ] sbmaWitE := (1 : ℝ) • 1

private noncomputable def sbmaWitF (x y : sbmaWitE) : ℝ := ‖x‖ ^ 2 / 2 + ⟪sbmaWitC, y⟫_ℝ

private noncomputable def sbmaWitG (x y : sbmaWitE) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, sbmaWitGyy0 y⟫_ℝ + ⟪sbmaWitGyx x, y⟫_ℝ

private def sbmaWitGxf (x _ : sbmaWitE) : sbmaWitE := x
private noncomputable def sbmaWitGyf (_ _ : sbmaWitE) : sbmaWitE := sbmaWitC
private noncomputable def sbmaWitGy (x y : sbmaWitE) : sbmaWitE := sbmaWitGyx x + sbmaWitGyy0 y
private noncomputable def sbmaWitGxy (_ _ : sbmaWitE) : sbmaWitE →L[ℝ] sbmaWitE := sbmaWitGxy0
private noncomputable def sbmaWitGyy (_ _ : sbmaWitE) : sbmaWitE →L[ℝ] sbmaWitE := sbmaWitGyy0
private noncomputable def sbmaWitGyyInv (_ _ : sbmaWitE) : sbmaWitE →L[ℝ] sbmaWitE := sbmaWitGyyInv0

private noncomputable def sbmaWitTraj :
    ℕ → Fin 4 → sbmaWitE × sbmaWitE × FrobMat 2 2 × FrobMat 2 2 × sbmaWitE × sbmaWitE
  | 0, _ => (0, 0, 0, 0, 0, 0)
  | s + 1, ω =>
      let q := sbmaWitTraj s ω
      let xt := q.2.2.2.2.1
      let yt := q.2.2.2.2.2
      let ofx := sbmaWitGxf xt yt + if s = 0 then EuclideanSpace.single 0 (sbmaRad4 ω) else 0
      let ofy := sbmaWitGyf xt yt + if s = 0 then EuclideanSpace.single 0 (sbmaRad4 ω) else 0
      let ogy := sbmaWitGy xt yt + if s = 0 then EuclideanSpace.single 0 (sbmaRad4 ω) else 0
      let ogxy := clmToFrobMat (sbmaWitGxy xt yt) +
        if s = 0 then EuclideanSpace.single (0, 0) (sbmaRad4 ω) else 0
      let pt := if s = 0 then ω.1 else 0
      let hest := clmToFrobMat (neumannInvEst 8 4 pt (fun _ ↦ sbmaWitGyy0))
      let β : ℝ := 1 - 1 / 1000
      let uN := β • q.1 + (1 - β) • ofx
      let vN := Optimization.metricProj (Metric.closedBall 0 1) (β • q.2.1 + (1 - β) • ofy)
      let VN := Optimization.metricProj (opNormBall 2 2 1) (β • q.2.2.1 + (1 - β) • ogxy)
      let HN := Optimization.metricProj (opNormBall 2 2 (1 / 2)) (β • q.2.2.2.1 + (1 - β) • hest)
      (uN, vN, VN, HN, xt - (1 / 100000 : ℝ) • sbmaDir uN vN VN HN,
        Optimization.metricProj Set.univ (yt - (1 / 1000 : ℝ) • ogy))

private noncomputable def sbmaWitU (t : ℕ) (ω : Fin 4) : sbmaWitE := (sbmaWitTraj t ω).1
private noncomputable def sbmaWitV (t : ℕ) (ω : Fin 4) : sbmaWitE := (sbmaWitTraj t ω).2.1
private noncomputable def sbmaWitMatV (t : ℕ) (ω : Fin 4) : FrobMat 2 2 := (sbmaWitTraj t ω).2.2.1
private noncomputable def sbmaWitMatH (t : ℕ) (ω : Fin 4) : FrobMat 2 2 := (sbmaWitTraj t ω).2.2.2.1
private noncomputable def sbmaWitX (t : ℕ) (ω : Fin 4) : sbmaWitE := (sbmaWitTraj t ω).2.2.2.2.1
private noncomputable def sbmaWitY (t : ℕ) (ω : Fin 4) : sbmaWitE := (sbmaWitTraj t ω).2.2.2.2.2

private noncomputable def sbmaWitOfx (t : ℕ) (ω : Fin 4) : sbmaWitE :=
  sbmaWitGxf (sbmaWitX t ω) (sbmaWitY t ω) +
    if t = 0 then EuclideanSpace.single 0 (sbmaRad4 ω) else 0

private noncomputable def sbmaWitOfy (t : ℕ) (ω : Fin 4) : sbmaWitE :=
  sbmaWitGyf (sbmaWitX t ω) (sbmaWitY t ω) +
    if t = 0 then EuclideanSpace.single 0 (sbmaRad4 ω) else 0

private noncomputable def sbmaWitOgy (t : ℕ) (ω : Fin 4) : sbmaWitE :=
  sbmaWitGy (sbmaWitX t ω) (sbmaWitY t ω) +
    if t = 0 then EuclideanSpace.single 0 (sbmaRad4 ω) else 0

private noncomputable def sbmaWitOgxy (t : ℕ) (ω : Fin 4) : FrobMat 2 2 :=
  clmToFrobMat (sbmaWitGxy (sbmaWitX t ω) (sbmaWitY t ω)) +
    if t = 0 then EuclideanSpace.single (0, 0) (sbmaRad4 ω) else 0

private noncomputable def sbmaWitOgyy (_ _ : ℕ) (_ : Fin 4) : sbmaWitE →L[ℝ] sbmaWitE :=
  sbmaWitGyy0

private def sbmaWitP (t : ℕ) (ω : Fin 4) : ℕ := if t = 0 then ω.1 else 0

private lemma sbmaWitGyy0_sa : IsSelfAdjoint sbmaWitGyy0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro w₁ w₂
  simp only [sbmaWitGyy0, ContinuousLinearMap.coe_coe, smul_apply, one_apply_eq_self,
    real_inner_smul_left, real_inner_smul_right]

private lemma sbmaWitGyy0_loew8 : IsLoewnerBounds sbmaWitGyy0 2 8 := by
  refine ⟨sbmaWitGyy0_sa, fun w ↦ ?_⟩
  simp only [sbmaWitGyy0, smul_apply, one_apply_eq_self,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  constructor <;> nlinarith [sq_nonneg ‖w‖]

private lemma sbmaWitGyy0_right : sbmaWitGyy0.comp sbmaWitGyyInv0 = 1 := by
  ext w; simp [sbmaWitGyy0, sbmaWitGyyInv0, smul_smul]

private lemma sbmaWitGyy0_left : sbmaWitGyyInv0.comp sbmaWitGyy0 = 1 := by
  ext w; simp [sbmaWitGyy0, sbmaWitGyyInv0, smul_smul]

private lemma sbmaWit_hseq (t : ℕ) (ω : Fin 4) :
    (sbmaWitU t ω, sbmaWitV t ω, sbmaWitMatV t ω, sbmaWitMatH t ω, sbmaWitX t ω, sbmaWitY t ω) =
      sbmaSeq Set.univ 1 1 2 8 4 0 0 0 0 0 0 (1 - 1 / 1000) (1 / 100000) (1 / 1000)
        (fun j ↦ sbmaWitOfx j ω) (fun j ↦ sbmaWitOfy j ω) (fun j ↦ sbmaWitOgxy j ω)
        (fun j i ↦ sbmaWitOgyy j i ω) (fun j ↦ sbmaWitP j ω) (fun j ↦ sbmaWitOgy j ω) t := by
  change sbmaWitTraj t ω = _
  induction t with
  | zero => rfl
  | succ s ih =>
    rw [sbmaSeq_succ, ← ih]
    rfl

private lemma quadBilevel2D_witness_props :
    (∀ x, bilevelArgmin sbmaWitG Set.univ x = -(2⁻¹ : ℝ) • x) ∧
    (∀ x, (-1 / 8 : ℝ) ≤ sbmaWitF x (bilevelArgmin sbmaWitG Set.univ x)) ∧
    (∀ x, StrongConvexOn Set.univ 2 (sbmaWitG x)) ∧
    (∀ x, ContinuousOn (sbmaWitG x) Set.univ) ∧
    (∀ x y, HasFDerivAt (sbmaWitG x) (innerSL ℝ (sbmaWitGy x y)) y) ∧
    (∀ x, HasFDerivAt (fun x' ↦ sbmaWitF x' (bilevelArgmin sbmaWitG Set.univ x'))
      (innerSL ℝ (bilevelHypergrad sbmaWitGxf sbmaWitGyf sbmaWitGxy sbmaWitGyyInv
        (bilevelArgmin sbmaWitG Set.univ) x)) x) ∧
    TauCeti.HasLipschitzGrad (bilevelLF 1 0 0 0 1 1 2 1)
      (fun x ↦ sbmaWitF x (bilevelArgmin sbmaWitG Set.univ x))
      (bilevelHypergrad sbmaWitGxf sbmaWitGyf sbmaWitGxy sbmaWitGyyInv
        (bilevelArgmin sbmaWitG Set.univ)) := by
  have hGyy_loew : IsLoewnerBounds sbmaWitGyy0 2 4 := by
    refine ⟨sbmaWitGyy0_sa, fun v ↦ ?_⟩
    simp only [sbmaWitGyy0, smul_apply, one_apply_eq_self,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    constructor <;> nlinarith [sq_nonneg ‖v‖]
  have hAdj : ∀ u v : sbmaWitE, ⟪u, sbmaWitGxy0 v⟫_ℝ = ⟪sbmaWitGyx u, v⟫_ℝ := fun u v ↦ by
    simp [sbmaWitGxy0, sbmaWitGyx]
  have hg_sc : ∀ x, StrongConvexOn Set.univ 2 (sbmaWitG x) := fun x ↦ by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hquad : a * ⟪u, sbmaWitGyy0 u⟫_ℝ + b * ⟪v, sbmaWitGyy0 v⟫_ℝ -
        ⟪a • u + b • v, sbmaWitGyy0 (a • u + b • v)⟫_ℝ =
          a * b * ⟪u - v, sbmaWitGyy0 (u - v)⟫_ℝ := by
      simp only [sbmaWitGyy0, smul_apply, one_apply_eq_self, inner_add_left,
        inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm v u]
      rw [show a = 1 - b by linarith]; ring
    have hlin : ⟪sbmaWitGyx x, a • u + b • v⟫_ℝ =
        a * ⟪sbmaWitGyx x, u⟫_ℝ + b * ⟪sbmaWitGyx x, v⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hlo : 2 * ‖u - v‖ ^ 2 ≤ ⟪u - v, sbmaWitGyy0 (u - v)⟫_ℝ := by
      simp only [sbmaWitGyy0, smul_apply, one_apply_eq_self,
        real_inner_smul_right, real_inner_self_eq_norm_sq]; rfl
    dsimp only [sbmaWitG, smul_eq_mul]; nlinarith [mul_nonneg ha hb]
  have hg_deriv : ∀ x y, HasFDerivAt (sbmaWitG x) (innerSL ℝ (sbmaWitGy x y)) y := fun x y ↦ by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hδ : 0 < ε / 3 := div_pos hε (by norm_num)
    filter_upwards [Metric.ball_mem_nhds y hδ] with y' hy'
    have hdist : ‖y' - y‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hy'
    have hrem : sbmaWitG x y' - sbmaWitG x y - innerSL ℝ (sbmaWitGy x y) (y' - y) =
        ‖y' - y‖ ^ 2 := by
      have hsq : ‖y'‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, y' - y⟫_ℝ + ‖y' - y‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real y (y' - y)
      have hlin : ⟪x, y'⟫_ℝ - ⟪x, y⟫_ℝ = ⟪x, y' - y⟫_ℝ := (inner_sub_right _ _ _).symm
      simp only [sbmaWitG, sbmaWitGy, sbmaWitGyy0, sbmaWitGyx, smul_apply, one_apply_eq_self,
        one_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        innerSL_apply_apply, inner_add_left]
      linarith
    rw [hrem, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (y' - y)]
  have hg_cont : ∀ x, ContinuousOn (sbmaWitG x) Set.univ := fun x y _ ↦
    (hg_deriv x y).continuousAt.continuousWithinAt
  have hargmin_eq : ∀ x, bilevelArgmin sbmaWitG Set.univ x = -(2⁻¹ : ℝ) • x := fun x ↦ by
    have hz := grad_bilevelArgmin_eq_zero (by norm_num : (0 : ℝ) < 2) hg_sc hg_deriv x
    simp only [sbmaWitGy, sbmaWitGyx, sbmaWitGyy0, smul_apply, one_apply_eq_self, one_smul] at hz
    have hmul := congrArg (fun w : sbmaWitE ↦ (2⁻¹ : ℝ) • w) hz
    simp only [smul_add, smul_smul, smul_zero,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hmul
    rw [eq_neg_of_add_eq_zero_right hmul, ← neg_smul]
  have hargmin_lip : ∀ x₁ x₂,
      ‖bilevelArgmin sbmaWitG Set.univ x₁ - bilevelArgmin sbmaWitG Set.univ x₂‖ ≤
        1 * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rw [hargmin_eq x₁, hargmin_eq x₂, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by norm_num : -(2⁻¹ : ℝ) < 0)]
    nlinarith [norm_nonneg (x₁ - x₂)]
  have hF_lower : ∀ x, (-1 / 8 : ℝ) ≤ sbmaWitF x (bilevelArgmin sbmaWitG Set.univ x) := fun x ↦ by
    rw [hargmin_eq x]
    dsimp only [sbmaWitF]
    have hc : ‖sbmaWitC‖ = 1 := by
      dsimp only [sbmaWitC]; rw [norm_euclideanSingle, abs_of_pos zero_lt_one]
    have hcs : |⟪sbmaWitC, -(2⁻¹ : ℝ) • x⟫_ℝ| ≤ (1 / 2) * ‖x‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hc, one_mul, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num : -(2⁻¹ : ℝ) < 0)]
      ring_nf; exact le_rfl
    have hlow := neg_le_of_abs_le hcs
    nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  have hF_deriv : ∀ x, HasFDerivAt (fun x' ↦ sbmaWitF x' (bilevelArgmin sbmaWitG Set.univ x'))
      (innerSL ℝ (bilevelHypergrad sbmaWitGxf sbmaWitGyf sbmaWitGxy sbmaWitGyyInv
        (bilevelArgmin sbmaWitG Set.univ) x)) x := by
    intro x
    let p₀ : sbmaWitE × sbmaWitE := (x, bilevelArgmin sbmaWitG Set.univ x)
    have hf_joint : HasFDerivAt (fun p : sbmaWitE × sbmaWitE ↦ sbmaWitF p.1 p.2)
        ((innerSL ℝ x).coprod (innerSL ℝ sbmaWitC)) p₀ := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds p₀ hε] with p hp
      have hdist : ‖p - p₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      have hsq : ‖p.1‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, p.1 - x⟫_ℝ + ‖p.1 - x‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real x (p.1 - x)
      have hlin : ⟪sbmaWitC, p.2⟫_ℝ - ⟪sbmaWitC, p₀.2⟫_ℝ = ⟪sbmaWitC, p.2 - p₀.2⟫_ℝ :=
        (inner_sub_right _ _ _).symm
      have hrem : sbmaWitF p.1 p.2 - sbmaWitF p₀.1 p₀.2 -
          ((innerSL ℝ x).coprod (innerSL ℝ sbmaWitC)) (p - p₀) = ‖p.1 - x‖ ^ 2 / 2 := by
        simp only [sbmaWitF, ContinuousLinearMap.coprod_apply, innerSL_apply_apply]
        change ‖p.1‖ ^ 2 / 2 + ⟪sbmaWitC, p.2⟫_ℝ - (‖x‖ ^ 2 / 2 + ⟪sbmaWitC, p₀.2⟫_ℝ) -
          (⟪x, p.1 - x⟫_ℝ + ⟪sbmaWitC, p.2 - p₀.2⟫_ℝ) = _
        linarith
      rw [hrem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle1 : ‖p.1 - x‖ ≤ ‖p - p₀‖ := le_max_left _ _
      nlinarith [norm_nonneg (p.1 - x), norm_nonneg (p - p₀)]
    have hgy_joint : HasFDerivAt (fun p : sbmaWitE × sbmaWitE ↦ sbmaWitGy p.1 p.2)
        (sbmaWitGyx.coprod sbmaWitGyy0) p₀ := by
      rw [hasFDerivAt_iff_isLittleO]
      have hzero : (fun p : sbmaWitE × sbmaWitE ↦
          sbmaWitGy p.1 p.2 - sbmaWitGy p₀.1 p₀.2 - (sbmaWitGyx.coprod sbmaWitGyy0) (p - p₀)) = 0 :=
        by funext p; simp only [sbmaWitGy, ContinuousLinearMap.coprod_apply, Pi.zero_apply,
          map_sub]; abel
      rw [hzero]; exact Asymptotics.isLittleO_zero _ _
    exact hasFDerivAt_bilevelObj_argmin (Gyy := sbmaWitGyy)
      (Eventually.of_forall fun x' ↦ grad_bilevelArgmin_eq_zero (by norm_num) hg_sc hg_deriv x')
      hargmin_lip hgy_joint sbmaWitGyy0_sa sbmaWitGyy0_right sbmaWitGyy0_left hAdj hf_joint
  have hc_norm1 : ‖sbmaWitC‖ ≤ 1 := by
    dsimp only [sbmaWitC]; rw [norm_euclideanSingle, abs_of_pos zero_lt_one]
  refine ⟨hargmin_eq, hF_lower, hg_sc, hg_cont, hg_deriv, hF_deriv,
    hasLipschitzGrad_bilevelObj (Gyy := sbmaWitGyy) (L_fx := 1) (L_fy := 0) (L_gxy := 0)
      (L_gyy := 0) (C_fy := 1) (C_gxy := 1) (lam := 2) (C_gyy := 4) (L_y := 1)
      (by norm_num) (fun _ _ ↦ hGyy_loew) (fun _ _ ↦ sbmaWitGyy0_right)
      (fun _ _ ↦ sbmaWitGyy0_left) (fun _ _ ↦ hc_norm1)
      (fun _ _ ↦ by
        simp only [sbmaWitGxy, sbmaWitGxy0, one_smul]; exact ContinuousLinearMap.norm_id_le)
      (fun x₁ x₂ y₁ y₂ ↦ by
        simp only [sbmaWitGxf, one_pow, one_mul]; linarith [sq_nonneg ‖y₁ - y₂‖])
      (fun _ _ _ _ ↦ by simp [sbmaWitGyf]) (fun _ _ _ _ ↦ by simp [sbmaWitGxy])
      (fun _ _ _ _ ↦ by
        simp only [sbmaWitGyy, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul, le_rfl])
      hargmin_lip hF_deriv⟩

private lemma sbmaWit_hest_zero_apply (a : Fin 4) :
    clmToFrobMat (neumannInvEst 8 4 (sbmaWitP 0 a) (fun i ↦ sbmaWitOgyy 0 i a)) =
      ((2 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ a.1) • clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE) := by
  have hstep : (1 : sbmaWitE →L[ℝ] sbmaWitE) - (8 : ℝ)⁻¹ • sbmaWitGyy0 = (3 / 4 : ℝ) • 1 := by
    ext w i
    simp only [sbmaWitGyy0, sub_apply, one_apply_eq_self, smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hpow : ∀ n : ℕ, neumannProd 8 (fun _ ↦ sbmaWitGyy0) n =
      ((3 / 4 : ℝ) ^ n) • (1 : sbmaWitE →L[ℝ] sbmaWitE) := by
    intro n
    induction n with
    | zero => simp [neumannProd_zero]
    | succ n ih =>
      rw [neumannProd_succ, ih, hstep]
      ext w i
      simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
        PiLp.smul_apply, smul_eq_mul, pow_succ]
      ring
  have hclm : neumannInvEst 8 4 (sbmaWitP 0 a) (fun i ↦ sbmaWitOgyy 0 i a) =
      ((2 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ a.1) • (1 : sbmaWitE →L[ℝ] sbmaWitE) := by
    simp only [sbmaWitOgyy, neumannInvEst_def, hpow, smul_smul, sbmaWitP, ↓reduceIte]
    congr 1; norm_num
  rw [hclm, map_smul]

private lemma sbmaWit_hest_zero_integral :
    (∫ a, clmToFrobMat (neumannInvEst 8 4 (sbmaWitP 0 a) (fun i ↦ sbmaWitOgyy 0 i a))
      ∂sbmaFin4Measure) =
      (175 / 512 : ℝ) • clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE) := by
  have hrew : (fun a : Fin 4 ↦
      clmToFrobMat (neumannInvEst 8 4 (sbmaWitP 0 a) (fun i ↦ sbmaWitOgyy 0 i a))) =
      fun a : Fin 4 ↦ ((2 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ a.1) • clmToFrobMat 1 :=
    funext sbmaWit_hest_zero_apply
  rw [hrew, integral_fintype Integrable.of_finite, Fin.sum_univ_four]
  simp only [sbmaFin4Measure, ProbabilityTheory.uniformFinMeasure_real_singleton,
    Nat.cast_ofNat, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, smul_smul]
  rw [← add_smul, ← add_smul, ← add_smul]
  congr 1; norm_num

private lemma sbmaWit_hest_zero_var :
    let h_est : Fin 4 → FrobMat 2 2 :=
      fun ω ↦ clmToFrobMat (neumannInvEst 8 4 (sbmaWitP 0 ω) (fun i ↦ sbmaWitOgyy 0 i ω))
    sbmaFin4Measure[fun ω ↦ ‖h_est ω - sbmaFin4Measure[h_est | sbmaFin4Filtration 0] ω‖ ^ 2 |
      sbmaFin4Filtration 0] ≤ᵐ[sbmaFin4Measure] fun _ ↦ sbmaC5 2 8 2 4 := by
  intro h_est
  rw [condExp_bot_sbmaFin4]
  refine Eventually.of_forall fun _ ↦ ?_
  have hC5 : sbmaC5 2 8 2 4 = 2 := by norm_num [sbmaC5_def]
  rw [hC5]
  refine (integral_mono ((memLp_sbmaFin4 _).integrable one_le_two) (integrable_const (2 : ℝ))
    fun ω ↦ ?_).trans (by simp)
  dsimp only
  rw [condExp_bot_sbmaFin4]
  change ‖clmToFrobMat (neumannInvEst 8 4 (sbmaWitP 0 ω) (fun i ↦ sbmaWitOgyy 0 i ω)) -
    ∫ a, clmToFrobMat (neumannInvEst 8 4 (sbmaWitP 0 a) (fun i ↦ sbmaWitOgyy 0 i a))
      ∂sbmaFin4Measure‖ ^ 2 ≤ 2
  rw [sbmaWit_hest_zero_apply ω, sbmaWit_hest_zero_integral, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have habs : |(2 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ ω.1 - 175 / 512| ≤ 1 / 2 := by
    fin_cases ω <;> norm_num
  have h1_n : ‖clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE)‖ ≤ 2 := by
    calc ‖clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE)‖
        ≤ Real.sqrt (2 : ℕ) * ‖(1 : sbmaWitE →L[ℝ] sbmaWitE)‖ := norm_clmToFrobMat_le _
      _ ≤ 2 * 1 := mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num)
          ContinuousLinearMap.norm_id_le (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  have hprod0 : 0 ≤ |(2 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ ω.1 - 175 / 512| *
      ‖clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE)‖ := by positivity
  have hprod : |(2 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ ω.1 - 175 / 512| *
      ‖clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE)‖ ≤ 1 := by
    nlinarith [abs_nonneg ((2 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ ω.1 - 175 / 512),
      norm_nonneg (clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE))]
  nlinarith [pow_le_pow_left₀ hprod0 hprod 2]

private lemma sbmaWit_oracle :
    IsFilteredSbmaOracle sbmaFin4Measure sbmaFin4Filtration
      sbmaWitGxf sbmaWitGyf sbmaWitGy sbmaWitGxy sbmaWitGyyInv
      sbmaWitX sbmaWitOfx sbmaWitY sbmaWitOfy sbmaWitOgy sbmaWitOgxy sbmaWitOgyy sbmaWitP
      8 2 1 (sbmaC5 2 8 2 4) 4 := by
  rw [isFilteredSbmaOracle_iff]
  refine ⟨by norm_num, sbmaC5_nonneg 2 8 2 4, fun t ↦ ?_⟩
  refine ⟨memLp_sbmaFin4 _, memLp_sbmaFin4 _, memLp_sbmaFin4 _, memLp_sbmaFin4 _, memLp_sbmaFin4 _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases t with
    | zero =>
      rw [condExp_bot_sbmaFin4]
      refine Eventually.of_forall fun _ ↦ ?_
      have h1 : ∫ a, sbmaWitOfx 0 a ∂sbmaFin4Measure = 0 := by
        have hrew : sbmaWitOfx 0 = fun a ↦ sbmaRad4 a • (EuclideanSpace.single 0 1 : sbmaWitE) := by
          funext a
          simp only [sbmaWitOfx, sbmaWitGxf, sbmaWitX, sbmaWitTraj, zero_add, ↓reduceIte]
          exact euclideanSingle_eq_smul 0 (sbmaRad4 a)
        rw [hrew, integral_smul_const, integral_sbmaRad4, zero_smul]
      rw [h1]; rfl
    | succ s =>
      rw [condExp_of_stronglyMeasurable (sbmaFin4Filtration.le (s + 1))
        (stronglyMeasurable_sbmaFin4_succ s _) ((memLp_sbmaFin4 _).integrable one_le_two)]
      exact Eventually.of_forall fun _ ↦ by simp [sbmaWitOfx]
  · cases t with
    | zero =>
      rw [condExp_bot_sbmaFin4]
      refine Eventually.of_forall fun _ ↦ ?_
      have h1 : ∫ a, sbmaWitOfy 0 a ∂sbmaFin4Measure = sbmaWitC := by
        have hrew : sbmaWitOfy 0 =
            fun a ↦ sbmaWitC + sbmaRad4 a • (EuclideanSpace.single 0 1 : sbmaWitE) := by
          funext a
          simp only [sbmaWitOfy, sbmaWitGyf, ↓reduceIte]
          rw [euclideanSingle_eq_smul]
        rw [hrew, integral_add (integrable_const sbmaWitC) Integrable.of_finite,
          integral_const, probReal_univ, one_smul, integral_smul_const, integral_sbmaRad4,
          zero_smul, add_zero]
      rw [h1]; rfl
    | succ s =>
      rw [condExp_of_stronglyMeasurable (sbmaFin4Filtration.le (s + 1))
        (stronglyMeasurable_sbmaFin4_succ s _) ((memLp_sbmaFin4 _).integrable one_le_two)]
      exact Eventually.of_forall fun _ ↦ by simp [sbmaWitOfy]
  · cases t with
    | zero =>
      rw [condExp_bot_sbmaFin4]
      refine Eventually.of_forall fun _ ↦ ?_
      have h1 : ∫ a, sbmaWitOgy 0 a ∂sbmaFin4Measure = 0 := by
        have hrew : sbmaWitOgy 0 = fun a ↦ sbmaRad4 a • (EuclideanSpace.single 0 1 : sbmaWitE) := by
          funext a
          simp only [sbmaWitOgy, sbmaWitGy, sbmaWitGyx, sbmaWitGyy0, sbmaWitX, sbmaWitY,
            sbmaWitTraj, map_zero, add_zero, zero_add, ↓reduceIte]
          exact euclideanSingle_eq_smul 0 (sbmaRad4 a)
        rw [hrew, integral_smul_const, integral_sbmaRad4, zero_smul]
      rw [h1]
      simp [sbmaWitGy, sbmaWitGyx, sbmaWitGyy0, sbmaWitX, sbmaWitY, sbmaWitTraj]
    | succ s =>
      rw [condExp_of_stronglyMeasurable (sbmaFin4Filtration.le (s + 1))
        (stronglyMeasurable_sbmaFin4_succ s _) ((memLp_sbmaFin4 _).integrable one_le_two)]
      exact Eventually.of_forall fun _ ↦ by simp [sbmaWitOgy]
  · cases t with
    | zero =>
      rw [condExp_bot_sbmaFin4]
      refine Eventually.of_forall fun _ ↦ ?_
      have h1 : ∫ a, sbmaWitOgxy 0 a ∂sbmaFin4Measure = clmToFrobMat sbmaWitGxy0 := by
        have hrew : sbmaWitOgxy 0 = fun a ↦
            clmToFrobMat sbmaWitGxy0 +
              sbmaRad4 a • (EuclideanSpace.single (0, 0) 1 : FrobMat 2 2) := by
          funext a
          simp only [sbmaWitOgxy, sbmaWitGxy, ↓reduceIte]
          rw [euclideanSingle_eq_smul]
        rw [hrew, integral_add (integrable_const _) Integrable.of_finite,
          integral_const, probReal_univ, one_smul, integral_smul_const, integral_sbmaRad4,
          zero_smul, add_zero]
      rw [h1]; rfl
    | succ s =>
      rw [condExp_of_stronglyMeasurable (sbmaFin4Filtration.le (s + 1))
        (stronglyMeasurable_sbmaFin4_succ s _) ((memLp_sbmaFin4 _).integrable one_le_two)]
      exact Eventually.of_forall fun _ ↦ by simp [sbmaWitOgxy]
  · have hrew : (fun ω ↦ ‖sbmaWitOfx t ω - sbmaWitGxf (sbmaWitX t ω) (sbmaWitY t ω)‖ ^ 2) =
        fun _ ↦ if t = 0 then (1 : ℝ) else 0 := by
      funext ω; simp only [sbmaWitOfx, add_sub_cancel_left]; split_ifs
      · rw [norm_euclideanSingle, sq_abs, sbmaRad4_sq]
      · simp
    rw [hrew, condExp_const (sbmaFin4Filtration.le t) (if t = 0 then (1 : ℝ) else 0)]
    exact Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num
  · have hrew : (fun ω ↦ ‖sbmaWitOfy t ω - sbmaWitGyf (sbmaWitX t ω) (sbmaWitY t ω)‖ ^ 2) =
        fun _ ↦ if t = 0 then (1 : ℝ) else 0 := by
      funext ω; simp only [sbmaWitOfy, add_sub_cancel_left]; split_ifs
      · rw [norm_euclideanSingle, sq_abs, sbmaRad4_sq]
      · simp
    rw [hrew, condExp_const (sbmaFin4Filtration.le t) (if t = 0 then (1 : ℝ) else 0)]
    exact Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num
  · have hrew : (fun ω ↦ ‖sbmaWitOgy t ω - sbmaWitGy (sbmaWitX t ω) (sbmaWitY t ω)‖ ^ 2) =
        fun _ ↦ if t = 0 then (1 : ℝ) else 0 := by
      funext ω; simp only [sbmaWitOgy, add_sub_cancel_left]; split_ifs
      · rw [norm_euclideanSingle, sq_abs, sbmaRad4_sq]
      · simp
    rw [hrew, condExp_const (sbmaFin4Filtration.le t) (if t = 0 then (1 : ℝ) else 0)]
    exact Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num
  · have hrew : (fun ω ↦
        ‖sbmaWitOgxy t ω - clmToFrobMat (sbmaWitGxy (sbmaWitX t ω) (sbmaWitY t ω))‖ ^ 2) =
        fun _ ↦ if t = 0 then (1 : ℝ) else 0 := by
      funext ω; simp only [sbmaWitOgxy, add_sub_cancel_left]; split_ifs
      · rw [norm_euclideanSingle, sq_abs, sbmaRad4_sq]
      · simp
    rw [hrew, condExp_const (sbmaFin4Filtration.le t) (if t = 0 then (1 : ℝ) else 0)]
    exact Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num
  · cases t with
    | zero =>
      rw [condExp_bot_sbmaFin4]
      refine Eventually.of_forall fun ω ↦ ?_
      change ‖(∫ a, clmToFrobMat (neumannInvEst 8 4 (sbmaWitP 0 a) (fun i ↦ sbmaWitOgyy 0 i a))
        ∂sbmaFin4Measure) - clmToFrobMat (sbmaWitGyyInv (sbmaWitX 0 ω) (sbmaWitY 0 ω))‖ ≤ _
      rw [sbmaWit_hest_zero_integral]
      have hinv : clmToFrobMat (sbmaWitGyyInv (sbmaWitX 0 ω) (sbmaWitY 0 ω)) =
          (2⁻¹ : ℝ) • clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE) := by
        simp [sbmaWitGyyInv, sbmaWitGyyInv0, map_smul]
      rw [hinv, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have h1_le : ‖clmToFrobMat (1 : sbmaWitE →L[ℝ] sbmaWitE)‖ ≤ Real.sqrt (2 : ℕ) := by
        simpa using (norm_clmToFrobMat_le (1 : sbmaWitE →L[ℝ] sbmaWitE)).trans
          (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.sqrt_nonneg _))
      have hcoef : |(175 / 512 : ℝ) - 2⁻¹| = (2 : ℝ)⁻¹ * (1 - 2 / 8) ^ 4 := by norm_num
      rw [hcoef, mul_comm]
      exact mul_le_mul_of_nonneg_right h1_le (by positivity)
    | succ s =>
      rw [condExp_of_stronglyMeasurable (sbmaFin4Filtration.le (s + 1))
        (stronglyMeasurable_sbmaFin4_succ s _) ((memLp_sbmaFin4 _).integrable one_le_two)]
      refine Eventually.of_forall fun ω ↦ ?_
      have heq : neumannInvEst 8 4 (sbmaWitP (s + 1) ω) (fun _ ↦ sbmaWitGyy0) =
          sbmaWitGyyInv (sbmaWitX (s + 1) ω) (sbmaWitY (s + 1) ω) := by
        simp only [sbmaWitP, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          neumannInvEst_zero, sbmaWitGyyInv, sbmaWitGyyInv0]
        congr 1; norm_num
      change ‖clmToFrobMat (neumannInvEst 8 4 (sbmaWitP (s + 1) ω) (fun _ ↦ sbmaWitGyy0)) -
        clmToFrobMat (sbmaWitGyyInv (sbmaWitX (s + 1) ω) (sbmaWitY (s + 1) ω))‖ ≤ _
      rw [heq, sub_self, norm_zero]
      positivity
  · cases t with
    | zero => exact sbmaWit_hest_zero_var
    | succ s =>
      let h_est : Fin 4 → FrobMat 2 2 :=
        fun ω ↦ clmToFrobMat (neumannInvEst 8 4 (sbmaWitP (s + 1) ω)
          (fun i ↦ sbmaWitOgyy (s + 1) i ω))
      have hzero : (fun ω ↦
          ‖h_est ω - sbmaFin4Measure[h_est | sbmaFin4Filtration (s + 1)] ω‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        have hcond : sbmaFin4Measure[h_est | sbmaFin4Filtration (s + 1)] = h_est :=
          condExp_of_stronglyMeasurable (sbmaFin4Filtration.le (s + 1))
            (stronglyMeasurable_sbmaFin4_succ s h_est)
            ((memLp_sbmaFin4 h_est).integrable one_le_two)
        funext ω
        rw [hcond, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [show (fun ω ↦ ‖clmToFrobMat (neumannInvEst 8 4 (sbmaWitP (s + 1) ω)
          (fun i ↦ sbmaWitOgyy (s + 1) i ω)) -
          sbmaFin4Measure[fun ω ↦ clmToFrobMat (neumannInvEst 8 4 (sbmaWitP (s + 1) ω)
            (fun i ↦ sbmaWitOgyy (s + 1) i ω)) | sbmaFin4Filtration (s + 1)] ω‖ ^ 2) =
          fun _ ↦ (0 : ℝ) from hzero,
        condExp_const (sbmaFin4Filtration.le (s + 1)) (0 : ℝ)]
      exact Eventually.of_forall fun _ ↦ by norm_num [sbmaC5_def]

private lemma sbmaWit_init_bound :
    8 * ((2 / (1 / 1000 : ℝ)) *
      (sbmaCu * ∫ ω, ‖sbmaWitU 1 ω -
          sbmaWitGxf (sbmaWitX 0 ω) (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω))‖ ^ 2
          ∂sbmaFin4Measure +
       sbmaCV 1 2 * ∫ ω, ‖sbmaWitMatV 1 ω -
          clmToFrobMat (sbmaWitGxy (sbmaWitX 0 ω)
            (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω)))‖ ^ 2 ∂sbmaFin4Measure +
       sbmaCH 1 1 * ∫ ω, ‖sbmaWitMatH 1 ω -
          clmToFrobMat (sbmaWitGyyInv (sbmaWitX 0 ω)
            (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω)))‖ ^ 2 ∂sbmaFin4Measure +
       sbmaCv 1 2 * ∫ ω, ‖sbmaWitV 1 ω -
          sbmaWitGyf (sbmaWitX 0 ω) (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω))‖ ^ 2
          ∂sbmaFin4Measure)) ≤
      (((250000 : ℕ) : ℝ) + 1) * (10 : ℝ) ^ 2 := by
  have hsqrt2 : Real.sqrt (2 : ℕ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hfeas1 : ∀ ω, ‖sbmaWitV 1 ω‖ ≤ 1 ∧ ‖frobMatToCLM (sbmaWitMatV 1 ω)‖ ≤ 1 ∧
      ‖frobMatToCLM (sbmaWitMatH 1 ω)‖ ≤ 1 / 2 := fun ω ↦ by
    have hv1 := congrArg (fun q ↦ q.2.1) (sbmaWit_hseq 1 ω)
    have hV1 := congrArg (fun q ↦ q.2.2.1) (sbmaWit_hseq 1 ω)
    have hH1 := congrArg (fun q ↦ q.2.2.2.1) (sbmaWit_hseq 1 ω)
    dsimp only at hv1 hV1 hH1
    refine ⟨?_, ?_, ?_⟩
    · rw [hv1]; exact sbmaSeq_v_norm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) 0
    · rw [hV1]; exact sbmaSeq_V_opNorm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) 0
    · rw [hH1]; exact sbmaSeq_H_opNorm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) 0
  have hu1_bd : ∫ ω, ‖sbmaWitU 1 ω -
      sbmaWitGxf (sbmaWitX 0 ω) (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω))‖ ^ 2
      ∂sbmaFin4Measure ≤ 1 := by
    refine (integral_mono ((memLp_sbmaFin4 _).integrable one_le_two) (integrable_const (1 : ℝ))
      fun ω ↦ ?_).trans (by simp)
    have hu1 : sbmaWitU 1 ω = (1 - (1 - 1 / 1000 : ℝ)) • EuclideanSpace.single 0 (sbmaRad4 ω) := by
      simp [sbmaWitU, sbmaWitTraj, sbmaWitGxf]
    have hx0 : sbmaWitX 0 ω = 0 := rfl
    rw [hx0, hu1]
    simp only [sbmaWitGxf, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [norm_euclideanSingle, sq_abs, sbmaRad4_sq, mul_one]
    norm_num
  have hv1_bd : ∫ ω, ‖sbmaWitV 1 ω -
      sbmaWitGyf (sbmaWitX 0 ω) (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω))‖ ^ 2
      ∂sbmaFin4Measure ≤ 4 := by
    refine (integral_mono ((memLp_sbmaFin4 _).integrable one_le_two) (integrable_const (4 : ℝ))
      fun ω ↦ ?_).trans (by simp)
    have hc : ‖sbmaWitC‖ = 1 := by
      dsimp only [sbmaWitC]; rw [norm_euclideanSingle, abs_of_pos zero_lt_one]
    have htri : ‖sbmaWitV 1 ω - sbmaWitC‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [(hfeas1 ω).1])
    simp only [sbmaWitGyf]; nlinarith [norm_nonneg (sbmaWitV 1 ω - sbmaWitC)]
  have hV1_bd : ∫ ω, ‖sbmaWitMatV 1 ω -
      clmToFrobMat (sbmaWitGxy (sbmaWitX 0 ω)
        (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω)))‖ ^ 2 ∂sbmaFin4Measure ≤ 16 := by
    refine (integral_mono ((memLp_sbmaFin4 _).integrable one_le_two) (integrable_const (16 : ℝ))
      fun ω ↦ ?_).trans (by simp)
    have hV_n : ‖sbmaWitMatV 1 ω‖ ≤ 2 := by
      calc ‖sbmaWitMatV 1 ω‖ = ‖clmToFrobMat (frobMatToCLM (sbmaWitMatV 1 ω))‖ := by
            rw [clmToFrobMat_frobMatToCLM]
        _ ≤ Real.sqrt (2 : ℕ) * ‖frobMatToCLM (sbmaWitMatV 1 ω)‖ := norm_clmToFrobMat_le _
        _ ≤ 2 * 1 := mul_le_mul hsqrt2 (hfeas1 ω).2.1 (norm_nonneg _) (by norm_num)
        _ = 2 := mul_one 2
    have hG_n : ‖clmToFrobMat sbmaWitGxy0‖ ≤ 2 := by
      calc ‖clmToFrobMat sbmaWitGxy0‖ ≤ Real.sqrt (2 : ℕ) * ‖sbmaWitGxy0‖ := norm_clmToFrobMat_le _
        _ ≤ 2 * 1 := mul_le_mul hsqrt2
            (by simp only [sbmaWitGxy0, one_smul]; exact ContinuousLinearMap.norm_id_le)
            (norm_nonneg _) (by norm_num)
        _ = 2 := mul_one 2
    have htri : ‖sbmaWitMatV 1 ω - clmToFrobMat sbmaWitGxy0‖ ≤ 4 :=
      (norm_sub_le _ _).trans (by linarith)
    simp only [sbmaWitGxy]; nlinarith [norm_nonneg (sbmaWitMatV 1 ω - clmToFrobMat sbmaWitGxy0)]
  have hH1_bd : ∫ ω, ‖sbmaWitMatH 1 ω -
      clmToFrobMat (sbmaWitGyyInv (sbmaWitX 0 ω)
        (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω)))‖ ^ 2 ∂sbmaFin4Measure ≤ 4 := by
    refine (integral_mono ((memLp_sbmaFin4 _).integrable one_le_two) (integrable_const (4 : ℝ))
      fun ω ↦ ?_).trans (by simp)
    have hH_n : ‖sbmaWitMatH 1 ω‖ ≤ 1 := by
      calc ‖sbmaWitMatH 1 ω‖ = ‖clmToFrobMat (frobMatToCLM (sbmaWitMatH 1 ω))‖ := by
            rw [clmToFrobMat_frobMatToCLM]
        _ ≤ Real.sqrt (2 : ℕ) * ‖frobMatToCLM (sbmaWitMatH 1 ω)‖ := norm_clmToFrobMat_le _
        _ ≤ 2 * (1 / 2) := mul_le_mul hsqrt2 (hfeas1 ω).2.2 (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hG_n : ‖clmToFrobMat sbmaWitGyyInv0‖ ≤ 1 := by
      have hinv_n : ‖sbmaWitGyyInv0‖ ≤ 1 / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
        simp only [sbmaWitGyyInv0, smul_apply, one_apply_eq_self, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        ring_nf; exact le_rfl
      calc ‖clmToFrobMat sbmaWitGyyInv0‖ ≤ Real.sqrt (2 : ℕ) * ‖sbmaWitGyyInv0‖ :=
            norm_clmToFrobMat_le _
        _ ≤ 2 * (1 / 2) := mul_le_mul hsqrt2 hinv_n (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have htri : ‖sbmaWitMatH 1 ω - clmToFrobMat sbmaWitGyyInv0‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    simp only [sbmaWitGyyInv]
    nlinarith [norm_nonneg (sbmaWitMatH 1 ω - clmToFrobMat sbmaWitGyyInv0)]
  have hC1 : sbmaCu = 2 := sbmaCu_def
  have hC2 : sbmaCV 1 2 = 3 / 2 := by norm_num [sbmaCV_def]
  have hC3 : sbmaCH 1 1 = 6 := by norm_num [sbmaCH_def]
  have hC4 : sbmaCv 1 2 = 3 / 2 := by norm_num [sbmaCv_def]
  rw [hC1, hC2, hC3, hC4]
  norm_num
  linarith

/-- **Concrete 2D intended-domain witness for SBMA (`sbma_convergence`, Theorem 6):** on
`EuclideanSpace ℝ (Fin 2)` with lower-level strongly convex quadratic
`g(x, y) = ‖y‖² + ⟪x, y⟫` (`λ = 2`, `C_gyy = 8`, `G_xy = I ≠ 0`), upper-level objective
`f(x, y) = ‖x‖² / 2 + ⟪e₀, y⟫`, and non-constant unbiased stochastic oracles
`(O_fx, O_fy, O_gy, O_gxy, O_gyy, p)` over `Fin 4`, every hypothesis and conclusion of
`sbma_convergence` holds jointly. -/
theorem exists_bilevelSBMA_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)))
      (f g : E → E → ℝ) (gx_f gy_f gy : E → E → E)
      (Gxy Gyy Gyy_inv : E → E → (E →L[ℝ] E))
      (gradF : E → E) (F_min Δ_F : ℝ) (k T : ℕ)
      (u x : ℕ → Fin 4 → E) (v y : ℕ → Fin 4 → E)
      (V H : ℕ → Fin 4 → FrobMat 2 2)
      (O_fx : ℕ → Fin 4 → E) (O_fy O_gy : ℕ → Fin 4 → E)
      (O_gxy : ℕ → Fin 4 → FrobMat 2 2)
      (O_gyy : ℕ → ℕ → Fin 4 → (E →L[ℝ] E))
      (p : ℕ → Fin 4 → ℕ),
      Gxy 0 0 ≠ 0 ∧ Gyy 0 0 ≠ 1 ∧ O_fx 0 0 ≠ O_fx 0 2 ∧
      TauCeti.HasLipschitzGrad (bilevelLF 1 0 0 0 1 1 2 1)
        (fun w ↦ f w (bilevelArgmin g Set.univ w)) gradF ∧
      (∀ z, F_min ≤ f z (bilevelArgmin g Set.univ z)) ∧
      (∫ ω, (f (x 0 ω) (bilevelArgmin g Set.univ (x 0 ω)) - F_min) ∂P ≤ Δ_F) ∧
      (∀ x', StrongConvexOn Set.univ 2 (g x')) ∧
      (∀ x', gradF x' = bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ) x') ∧
      (∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) =
        sbmaSeq Set.univ 1 1 2 8 k 0 0 0 0 0 0 (1 - (1 / 1000 : ℝ)) (1 / 100000) (1 / 1000)
          (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
          (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t) ∧
      IsFilteredSbmaOracle P ℱ gx_f gy_f gy Gxy Gyy_inv
        x O_fx y O_fy O_gy O_gxy O_gyy p 8 2 1 (sbmaC5 2 8 2 k) k ∧
      (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤ 10 ^ 2) ∧
      IsEpsStationary (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (by omega))) gradF
        (fun q : Fin 4 × Fin (T + 1) ↦ x q.2 q.1) 10 := by
  intro E
  obtain ⟨hargmin_eq, hF_lower, hg_sc, _hg_cont, hg_deriv, _hF_deriv, hF_smooth⟩ :=
    quadBilevel2D_witness_props
  let gradF : E → E :=
    bilevelHypergrad sbmaWitGxf sbmaWitGyf sbmaWitGxy sbmaWitGyyInv
      (bilevelArgmin sbmaWitG Set.univ)
  have hΔF_wit : ∫ ω, (sbmaWitF (sbmaWitX 0 ω) (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω)) -
      (-1 / 8 : ℝ)) ∂sbmaFin4Measure ≤ 1 / 8 := by
    have h0 : ∀ ω, sbmaWitF (sbmaWitX 0 ω) (bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω)) -
        (-1 / 8 : ℝ) = 1 / 8 := fun ω ↦ by
      change sbmaWitF 0 (bilevelArgmin sbmaWitG Set.univ 0) - (-1 / 8 : ℝ) = 1 / 8
      rw [hargmin_eq 0]; simp [sbmaWitF]; norm_num
    simp only [h0]
    rw [integral_const, probReal_univ, one_smul]
  have hconv := sbma_convergence (ℱ := sbmaFin4Filtration) (P := sbmaFin4Measure) (Y := Set.univ)
    (F := fun w ↦ sbmaWitF w (bilevelArgmin sbmaWitG Set.univ w))
    (gradF := gradF) (gx_f := sbmaWitGxf) (gy_f := sbmaWitGyf) (g := sbmaWitG) (gy := sbmaWitGy)
    (Gxy := sbmaWitGxy) (Gyy := sbmaWitGyy) (Gyy_inv := sbmaWitGyyInv)
    (L_F := bilevelLF 1 0 0 0 1 1 2 1) (L_fx := 1) (L_fy := 0) (L_gxy := 0)
    (L_gy := 2) (L_gyy := 0) (C_fy := 1) (C_gxy := 1) (lam := 2) (C_gyy := 8)
    (L_y := 1) (σ := 1) (ε := 10) (γ := 1 / 1000) (η_y := 1 / 1000) (η_x := 1 / 100000)
    (F_min := -1 / 8) (Δ_F := 1 / 8) (k := 4) (T := 250000)
    (u₀ := fun _ _ ↦ 0) (v₀ := fun _ _ ↦ 0) (V₀ := fun _ _ ↦ 0) (H₀ := fun _ _ ↦ 0)
    (x₀ := fun _ _ ↦ 0) (y₀ := fun _ _ ↦ 0)
    (u := sbmaWitU) (v := sbmaWitV) (V := sbmaWitMatV) (H := sbmaWitMatH)
    (x := sbmaWitX) (y := sbmaWitY)
    (O_fx := sbmaWitOfx) (O_fy := sbmaWitOfy) (O_gy := sbmaWitOgy)
    (O_gxy := sbmaWitOgxy) (O_gyy := sbmaWitOgyy) (p := sbmaWitP)
    hF_smooth hF_lower hΔF_wit
    ⟨0, Set.mem_univ 0⟩ isClosed_univ convex_univ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hg_sc hg_deriv
    (fun x₁ x₂ y' ↦ by
      rw [show sbmaWitGy x₁ y' - sbmaWitGy x₂ y' = x₁ - x₂ by simp [sbmaWitGy, sbmaWitGyx]]
      nlinarith [norm_nonneg (x₁ - x₂)])
    (fun x' y₁ y₂ ↦ by
      rw [show sbmaWitGy x' y₁ - sbmaWitGy x' y₂ = (2 : ℝ) • (y₁ - y₂) by
          simp [sbmaWitGy, sbmaWitGyy0, smul_sub],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    (fun _ _ ↦ sbmaWitGyy0_loew8) (fun _ _ ↦ sbmaWitGyy0_right) (fun _ _ ↦ sbmaWitGyy0_left)
    (fun _ _ ↦ by
      dsimp only [sbmaWitGyf, sbmaWitC]; rw [norm_euclideanSingle, abs_of_pos zero_lt_one])
    (fun _ _ ↦ by
      simp only [sbmaWitGxy, sbmaWitGxy0, one_smul]; exact ContinuousLinearMap.norm_id_le)
    (fun x₁ x₂ y₁ y₂ ↦ by
      simp only [sbmaWitGxf, one_pow, one_mul]; linarith [sq_nonneg ‖y₁ - y₂‖])
    (fun _ _ _ _ ↦ by simp [sbmaWitGyf]) (fun _ _ _ _ ↦ by simp [sbmaWitGxy])
    (fun _ _ _ _ ↦ by
      simp only [sbmaWitGyy, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul, le_rfl])
    (fun _ ↦ rfl)
    stronglyMeasurable_const stronglyMeasurable_const stronglyMeasurable_const
    stronglyMeasurable_const stronglyMeasurable_const stronglyMeasurable_const
    (fun t ↦ stronglyMeasurable_sbmaFin4_succ t _) (fun t ↦ stronglyMeasurable_sbmaFin4_succ t _)
    (fun t ↦ stronglyMeasurable_sbmaFin4_succ t _) (fun t ↦ stronglyMeasurable_sbmaFin4_succ t _)
    (fun t ↦ stronglyMeasurable_sbmaFin4_succ t _)
    (memLp_sbmaFin4 _) (memLp_sbmaFin4 _) (memLp_sbmaFin4 _)
    (memLp_sbmaFin4 _) (memLp_sbmaFin4 _) (memLp_sbmaFin4 _)
    (fun _ ↦ Set.mem_univ 0) sbmaWit_hseq sbmaWit_oracle
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by
      have hLF : bilevelLF 1 0 0 0 1 1 2 1 = 2 := by
        rw [bilevelLF_def, bilevelC0_def]
        norm_num [Real.sqrt_eq_iff_mul_self_eq]
      rw [hLF]; norm_num)
    (by norm_num [sbmaCu_def, sbmaCv_def, sbmaCV_def, sbmaCH_def, sbmaC5_def])
    (by norm_num [bilevelC0_def, sbmaCu_def, sbmaCv_def, sbmaCV_def, sbmaCH_def])
    (by
      have hsq : Real.sqrt (32 * bilevelC0 1 0 0 0 1 1 2 +
          1280 * (sbmaCu * 1 ^ 2 + sbmaCv 1 2 * 0 ^ 2 +
            sbmaCV 1 2 * 0 ^ 2 + sbmaCH 1 1 * (0 ^ 2 / 2 ^ 4))) ≤ 60 := by
        rw [Real.sqrt_le_iff]
        norm_num [bilevelC0_def, sbmaCu_def, sbmaCv_def, sbmaCV_def, sbmaCH_def]
      nlinarith)
    (by
      have hsq : Real.sqrt (32 * (sbmaCu * 1 ^ 2 + sbmaCv 1 2 * 0 ^ 2 +
          sbmaCV 1 2 * 0 ^ 2 + sbmaCH 1 1 * (0 ^ 2 / 2 ^ 4)) * (1 + 1 ^ 2)) ≤ 20 := by
        rw [Real.sqrt_le_iff]; norm_num [sbmaCu_def, sbmaCv_def, sbmaCV_def, sbmaCH_def]
      nlinarith)
    (by norm_num [sbmaCH_def])
    (by norm_num)
    (by
      have hy0_eq : ∀ ω, sbmaWitY 0 ω - bilevelArgmin sbmaWitG Set.univ (sbmaWitX 0 ω) = 0 :=
        fun ω ↦ by
          change (0 : sbmaWitE) - bilevelArgmin sbmaWitG Set.univ 0 = 0
          rw [hargmin_eq 0]; simp
      simp only [hy0_eq, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero]
      norm_num)
    sbmaWit_init_bound
  exact ⟨sbmaFin4Measure, inferInstance, sbmaFin4Filtration,
    sbmaWitF, sbmaWitG, sbmaWitGxf, sbmaWitGyf, sbmaWitGy,
    sbmaWitGxy, sbmaWitGyy, sbmaWitGyyInv, gradF, -1 / 8, 1 / 8, 4, 250000,
    sbmaWitU, sbmaWitX, sbmaWitV, sbmaWitY, sbmaWitMatV, sbmaWitMatH,
    sbmaWitOfx, sbmaWitOfy, sbmaWitOgy, sbmaWitOgxy, sbmaWitOgyy, sbmaWitP,
    fun h ↦ by
      have h0 := congrArg (fun M : E →L[ℝ] E ↦ M sbmaWitC 0) h
      simp [sbmaWitGxy, sbmaWitGxy0, sbmaWitC] at h0,
    fun h ↦ by
      have hc_norm : ‖sbmaWitC‖ = 1 := by
        dsimp only [sbmaWitC]; rw [norm_euclideanSingle, abs_of_pos zero_lt_one]
      have h0 := congrArg (fun M : E →L[ℝ] E ↦ ⟪sbmaWitC, M sbmaWitC⟫_ℝ) h
      simp only [sbmaWitGyy, sbmaWitGyy0, smul_apply, one_apply_eq_self, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hc_norm] at h0
      norm_num at h0,
    fun h ↦ by
      have h0 := congrArg (fun w : E ↦ w 0) h
      simp only [sbmaWitOfx, sbmaWitGxf, sbmaWitX, sbmaWitTraj, zero_add, ↓reduceIte] at h0
      norm_num [sbmaRad4] at h0,
    hF_smooth, hF_lower, hΔF_wit, hg_sc, fun _ ↦ rfl, sbmaWit_hseq,
    sbmaWit_oracle, hconv.1, hconv.2.2⟩

end CounterexampleAndWitness

end Papers.arxiv_2104_14840

end
