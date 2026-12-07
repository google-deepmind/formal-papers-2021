module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Fangyu Zou, Wei
   Liu, "Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch
   Acceleration", arXiv:2101.05471 (v1), https://arxiv.org/abs/2101.05471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05471.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Counterexamples to Literal Statements in `arXiv:2101.05471v2`

This module provides three explicit, `sorry`-free counterexamples on genuine smooth lower-bounded
objectives in `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. `counterexample_literal_A4_lem1_007`: shows that under the literal Assumption (A4)
   `E[‖g_t‖^2] ≤ G` (`sample.tex:239`) together with all standing assumptions (A1)–(A3) and
   parameter restrictions (R1)–(R3), the literal inequality of Lemma `lem1-007` (`sample.tex:1561`)
   fails strictly.
2. `counterexample_literal_sumgv`: shows that under all standing assumptions (A1)–(A5) (including
   the repaired conditional second-moment bound `E[‖g_t‖^2 | ℱ_{t-1}] ≤ G^2`), the Algorithm 2
   parameter schedule of Theorem 2 (`sample.tex:574`), and parameter restrictions (R1)–(R3), the
   literal inequality of Lemma `sumgv` (`sample.tex:1904`) fails strictly on the smooth non-convex
   sum-of-sigmoids objective.
3. `counterexample_literal_practical_adam`: shows that under all standing assumptions (A1)–(A4)
   and the parameter schedule of Corollary `practical_adam` (`sample.tex:507, 516, 1867`), the
   literal constant `C_5` fails strictly when `θ > 1` (the third bracket term requires `√θ` in the
   numerator rather than denominator).
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

noncomputable section

/-! ### Shared Deterministic Probability Space and Closed-Loop Adam Trajectory -/

private def unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := inferInstance
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private theorem stronglyMeasurable_unit {E : Type*} [TopologicalSpace E]
    (h : Unit → E) (t : ℕ) : StronglyMeasurable[unitFiltration t] h := by
  have hEq : h = fun _ => h () := by
    funext ω
    cases ω
    rfl
  rw [hEq]
  exact stronglyMeasurable_const

private theorem integrable_unit {E : Type*} [NormedAddCommGroup E] (h : Unit → E) :
    Integrable h (Measure.dirac ()) := by
  have hEq : h = fun _ => h () := by
    funext ω
    cases ω
    rfl
  rw [hEq]
  exact integrable_const (h ())

private theorem condExp_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Unit → E) (t : ℕ) :
    (Measure.dirac () : Measure Unit)[h | unitFiltration t] = h := by
  have : SigmaFinite ((Measure.dirac () : Measure Unit).trim (unitFiltration.le t)) := by
    change SigmaFinite ((Measure.dirac () : Measure Unit).trim le_rfl)
    rw [trim_eq_self]
    infer_instance
  exact MeasureTheory.condExp_of_stronglyMeasurable (unitFiltration.le t)
    (stronglyMeasurable_unit h t) (integrable_unit h)

private theorem integral_dirac_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Unit → E) :
    (∫ ω, h ω ∂(Measure.dirac () : Measure Unit)) = h () := by
  have hEq : h = fun _ => h () := by
    funext ω
    cases ω
    rfl
  rw [hEq, integral_const]
  simp

private def detAdamState {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x₁, 0, WithLp.toLp 2 (fun _ => ε))
  | n + 1 =>
      let st := detAdamState f α β θ ε x₁ n
      let g := gradient f st.1
      let v' : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun k => θ (n + 1) * st.2.2 k + (1 - θ (n + 1)) * (g k) ^ 2
      let m' : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun k => β (n + 1) * st.2.1 k + (1 - β (n + 1)) * g k
      let x' : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun k => st.1 k - α (n + 1) * m' k / Real.sqrt (v' k)
      (x', m', v')

private def detAdamGrad {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | n + 1 => gradient f (detAdamState f α β θ ε x₁ n).1

private theorem detAdam_spec {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    adamV θ ε (detAdamGrad f α β θ ε x₁) n = (detAdamState f α β θ ε x₁ n).2.2 ∧
      adamM β (detAdamGrad f α β θ ε x₁) n = (detAdamState f α β θ ε x₁ n).2.1 ∧
      adamX α β θ ε x₁ (detAdamGrad f α β θ ε x₁) (n + 1) =
        (detAdamState f α β θ ε x₁ n).1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · ext k
      simp [adamV_zero, detAdamState]
    · ext k
      simp [adamM_zero, detAdamState]
    · simp [adamX_one, detAdamState]
  | succ m ih =>
    obtain ⟨ihV, ihM, ihX⟩ := ih
    have hv : adamV θ ε (detAdamGrad f α β θ ε x₁) (m + 1) =
        (detAdamState f α β θ ε x₁ (m + 1)).2.2 := by
      ext k
      rw [adamV_succ, ihV]
      rfl
    have hm : adamM β (detAdamGrad f α β θ ε x₁) (m + 1) =
        (detAdamState f α β θ ε x₁ (m + 1)).2.1 := by
      ext k
      rw [adamM_succ, ihM]
      rfl
    have hx : adamX α β θ ε x₁ (detAdamGrad f α β θ ε x₁) (m + 2) =
        (detAdamState f α β θ ε x₁ (m + 1)).1 := by
      ext k
      rw [adamX_succ_of_pos _ _ _ _ _ _ (Nat.succ_pos m) k, ihX, hm, hv]
      rfl
    exact ⟨hv, hm, hx⟩

private theorem detAdamGrad_eq_gradient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    detAdamGrad f α β θ ε x₁ t =
      gradient f (adamX α β θ ε x₁ (detAdamGrad f α β θ ε x₁) t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  rw [(detAdam_spec f α β θ ε x₁ n).2.2]
  rfl

private theorem paramRestrictions_const_nineTenths :
    ParamRestrictions (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => (9 / 10 : ℝ))
      0 (9 / 10) 1 (fun _ => chiSeq (fun _ => (1 : ℝ)) (fun _ => (9 / 10 : ℝ)) 1) where
  alpha_pos _ _ := by norm_num
  beta_nonneg _ _ := le_rfl
  beta_le _ _ := le_rfl
  betaMax_lt_one := by norm_num
  theta_pos _ _ := by norm_num
  theta_lt_one _ _ := by norm_num
  theta_mono _ _ _ _ := le_rfl
  theta_tendsto := tendsto_const_nhds
  betaMax_sq_lt_thetaLim := by norm_num
  a_antitone _ _ _ _ := le_rfl
  C₀_pos := by norm_num
  a_le_chi _ _ := by simp [chiSeq_def]
  chi_le_mul_a _ _ := by simp [chiSeq_def]

/-! ### Counterexample 1: Literal (A4) Refutes Lemma `lem1-007` -/

private def ce1Obj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 25 : ℝ) * Optimization.gemanMcClure1D (x 0)

private theorem hasDerivAt_gemanMcClure1D (u : ℝ) :
    HasDerivAt Optimization.gemanMcClure1D (2 * u / (1 + u ^ 2) ^ 2) u := by
  have hfn : Optimization.gemanMcClure1D = fun t : ℝ => t ^ 2 / (1 + t ^ 2) := by
    funext t
    exact Optimization.gemanMcClure1D_def t
  rw [hfn]
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := hnum.const_add 1
  have hne : 1 + u ^ 2 ≠ 0 := by positivity
  convert hnum.div hden hne using 1
  ring

private theorem gradient_gemanMcClure1D (u : ℝ) :
    gradient Optimization.gemanMcClure1D u = 2 * u / (1 + u ^ 2) ^ 2 := by
  have h : HasGradientAt Optimization.gemanMcClure1D (2 * u / (1 + u ^ 2) ^ 2) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := (hasDerivAt_gemanMcClure1D u).hasFDerivAt
    convert hd using 1
    ext
    simp
  exact h.gradient

private theorem hasGradientAt_ce1Obj (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt ce1Obj
      (WithLp.toLp 2 (fun _ : Fin 1 => (1 / 25 : ℝ) * (2 * x 0 / (1 + (x 0) ^ 2) ^ 2))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcomp := (hasDerivAt_gemanMcClure1D (x 0)).comp_hasFDerivAt x p.hasFDerivAt
  have hmul := hcomp.const_mul (1 / 25 : ℝ)
  have hEq :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
        (WithLp.toLp 2 (fun _ : Fin 1 => (1 / 25 : ℝ) * (2 * x 0 / (1 + (x 0) ^ 2) ^ 2))) =
        (1 / 25 : ℝ) • (2 * x 0 / (1 + (x 0) ^ 2) ^ 2) • p := by
    ext v
    simp [p, PiLp.inner_apply]
    ring
  rw [hEq]
  exact hmul

private theorem gradient_ce1Obj (x : EuclideanSpace ℝ (Fin 1)) :
    gradient ce1Obj x =
      WithLp.toLp 2 (fun _ : Fin 1 => (1 / 25 : ℝ) * (2 * x 0 / (1 + (x 0) ^ 2) ^ 2)) :=
  (hasGradientAt_ce1Obj x).gradient

private theorem isLipschitzGrad_ce1Obj : Optimization.IsLipschitzGrad (2 / 25 : ℝ) ce1Obj := by
  rw [Optimization.isLipschitzGrad_iff]
  refine ⟨by norm_num, fun x => (hasGradientAt_ce1Obj x).differentiableAt, fun x y => ?_⟩
  have hlip := Optimization.isLipschitzGrad_gemanMcClure1D.norm_gradient_sub_le (x 0) (y 0)
  rw [gradient_gemanMcClure1D, gradient_gemanMcClure1D, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  rw [gradient_ce1Obj, gradient_ce1Obj]
  have hnorm_lhs :
      ‖WithLp.toLp 2 (fun _ : Fin 1 => (1 / 25 : ℝ) * (2 * x 0 / (1 + (x 0) ^ 2) ^ 2)) -
        WithLp.toLp 2 (fun _ : Fin 1 => (1 / 25 : ℝ) * (2 * y 0 / (1 + (y 0) ^ 2) ^ 2))‖ =
        (1 / 25 : ℝ) * |2 * x 0 / (1 + (x 0) ^ 2) ^ 2 - 2 * y 0 / (1 + (y 0) ^ 2) ^ 2| := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 25)]
  have hnorm_rhs : ‖x - y‖ = |x 0 - y 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [hnorm_lhs, hnorm_rhs]
  linarith

private theorem norm_gradient_ce1Obj_sq_le (x : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient ce1Obj x‖ ^ 2 ≤ (1 / 1000 : ℝ) := by
  rw [gradient_ce1Obj, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  set u : ℝ := x 0
  have hpos : 0 < (1 + u ^ 2) ^ 2 := by positivity
  have hkey : 3 * |u| ≤ (1 + u ^ 2) ^ 2 := by
    have hsq : 0 ≤ (u ^ 2 - 1 / 2) ^ 2 + 3 * (|u| - 1 / 2) ^ 2 := by positivity
    have habs : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith
  have hratio : |2 * u / (1 + u ^ 2) ^ 2| ≤ 2 / 3 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos,
      div_le_iff₀ hpos]
    linarith
  have hgrad_abs : |(1 / 25 : ℝ) * (2 * u / (1 + u ^ 2) ^ 2)| ≤ 2 / 75 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 25)]
    linarith
  have hsq_le : ((1 / 25 : ℝ) * (2 * u / (1 + u ^ 2) ^ 2)) ^ 2 ≤ (2 / 75 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hgrad_abs 2
  linarith [hsq_le]

/-! ### Counterexample 2: Literal Lemma `sumgv` Fails Under All Assumptions (A1)–(A5) -/

private def sigmoid (u : ℝ) : ℝ :=
  (1 + Real.exp (-u))⁻¹

private def sigmoidDeriv (u : ℝ) : ℝ :=
  sigmoid u * (1 - sigmoid u)

private theorem sigmoid_pos (u : ℝ) : 0 < sigmoid u := by
  unfold sigmoid
  positivity

private theorem sigmoid_lt_one (u : ℝ) : sigmoid u < 1 := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  exact inv_lt_one_of_one_lt₀ (by linarith)

private theorem sigmoidDeriv_eq_exp_div (u : ℝ) :
    sigmoidDeriv u = Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by
  unfold sigmoidDeriv sigmoid
  have hne : 1 + Real.exp (-u) ≠ 0 := by positivity
  field_simp [hne]
  ring

private theorem sigmoidDeriv_pos (u : ℝ) : 0 < sigmoidDeriv u := by
  rw [sigmoidDeriv_eq_exp_div]
  positivity

private theorem sigmoidDeriv_le_quarter (u : ℝ) : sigmoidDeriv u ≤ 1 / 4 := by
  unfold sigmoidDeriv
  nlinarith [sq_nonneg (sigmoid u - 1 / 2)]

private theorem hasDerivAt_sigmoid (u : ℝ) : HasDerivAt sigmoid (sigmoidDeriv u) u := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
    (Real.hasDerivAt_exp (-u)).comp u hneg
  have hadd : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
    hexp.const_add 1
  have hne : 1 + Real.exp (-u) ≠ 0 := by positivity
  have hinv := hadd.inv hne
  have heq : -(Real.exp (-u) * (-1)) / (1 + Real.exp (-u)) ^ 2 = sigmoidDeriv u := by
    rw [sigmoidDeriv_eq_exp_div]
    ring
  rw [heq] at hinv
  exact hinv

private theorem hasDerivAt_sigmoidDeriv (u : ℝ) :
    HasDerivAt sigmoidDeriv (sigmoidDeriv u * (1 - 2 * sigmoid u)) u := by
  have hs := hasDerivAt_sigmoid u
  have h1 : HasDerivAt (fun t : ℝ => 1 - sigmoid t) (-sigmoidDeriv u) u := by
    simpa using hs.const_sub 1
  have hmul : HasDerivAt (fun t : ℝ => sigmoid t * (1 - sigmoid t))
      (sigmoidDeriv u * (1 - sigmoid u) + sigmoid u * (-sigmoidDeriv u)) u :=
    hs.mul h1
  have heq : sigmoidDeriv u * (1 - sigmoid u) + sigmoid u * (-sigmoidDeriv u) =
      sigmoidDeriv u * (1 - 2 * sigmoid u) := by ring
  rw [heq] at hmul
  exact hmul

private theorem abs_sigmoidDeriv_sub_le (u v : ℝ) :
    |sigmoidDeriv u - sigmoidDeriv v| ≤ (1 / 4 : ℝ) * |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := sigmoidDeriv) (f' := fun t => sigmoidDeriv t * (1 - 2 * sigmoid t))
    (s := Set.univ) (C := (1 / 4 : ℝ))
    (fun t _ => (hasDerivAt_sigmoidDeriv t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sigmoidDeriv_pos t)]
      have h0 : 0 < sigmoid t := sigmoid_pos t
      have h1 : sigmoid t < 1 := sigmoid_lt_one t
      have habs : |1 - 2 * sigmoid t| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hd : sigmoidDeriv t ≤ 1 / 4 := sigmoidDeriv_le_quarter t
      nlinarith [sigmoidDeriv_pos t])
    convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using h

private def ce2Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, sigmoid (x k)

private theorem ce2Obj_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ce2Obj d x := by
  unfold ce2Obj
  exact Finset.sum_nonneg fun k _ => (sigmoid_pos (x k)).le

private theorem hasGradientAt_ce2Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (ce2Obj d) (WithLp.toLp 2 (fun k : Fin d => sigmoidDeriv (x k))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ k : Fin d, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => sigmoid (y k))
      ((sigmoidDeriv (x k)) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x :=
    fun k => by
      let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
      have hcomp : HasFDerivAt (sigmoid ∘ ⇑p) ((sigmoidDeriv (x k)) • p) x :=
        (hasDerivAt_sigmoid (x k)).comp_hasFDerivAt x p.hasFDerivAt
      exact hcomp
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ∑ k : Fin d, sigmoid (y k))
      (∑ k : Fin d, (sigmoidDeriv (x k)) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun k _ => hterm k
  have hEq :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        (WithLp.toLp 2 (fun k : Fin d => sigmoidDeriv (x k))) =
        ∑ k : Fin d, (sigmoidDeriv (x k)) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
    ext v
    simp [PiLp.inner_apply, mul_comm]
  rw [hEq]
  exact hsum

private theorem gradient_ce2Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (ce2Obj d) x = WithLp.toLp 2 (fun k : Fin d => sigmoidDeriv (x k)) :=
  (hasGradientAt_ce2Obj d x).gradient

private theorem isLipschitzGrad_ce2Obj (d : ℕ) :
    Optimization.IsLipschitzGrad (1 / 4 : ℝ) (ce2Obj d) := by
  rw [Optimization.isLipschitzGrad_iff]
  refine ⟨by norm_num, fun x => (hasGradientAt_ce2Obj d x).differentiableAt, fun x y => ?_⟩
  have hsq : ‖gradient (ce2Obj d) x - gradient (ce2Obj d) y‖ ^ 2 ≤
      ((1 / 4 : ℝ) * ‖x - y‖) ^ 2 := by
    rw [gradient_ce2Obj, gradient_ce2Obj, mul_pow, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hlip := abs_sigmoidDeriv_sub_le (x k) (y k)
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow, sq_abs] at hpow
    exact hpow
  nlinarith [norm_nonneg (gradient (ce2Obj d) x - gradient (ce2Obj d) y), norm_nonneg (x - y)]

private theorem norm_gradient_ce2Obj_sq_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (ce2Obj d) x‖ ^ 2 ≤ (d : ℝ) / 16 := by
  rw [gradient_ce2Obj, EuclideanSpace.norm_sq_eq]
  calc
    ∑ k : Fin d, ‖sigmoidDeriv (x k)‖ ^ 2
        ≤ ∑ _k : Fin d, (1 / 4 : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          rw [Real.norm_eq_abs, abs_of_pos (sigmoidDeriv_pos (x k))]
          exact pow_le_pow_left₀ (sigmoidDeriv_pos (x k)).le (sigmoidDeriv_le_quarter (x k)) 2
    _ = (d : ℝ) / 16 := by
          simp
          ring

private def ce2ScalarPair : ℕ → ℝ × ℝ
  | 0 => (40, Real.exp (-100))
  | n + 1 =>
      let p := ce2ScalarPair n
      let g := sigmoidDeriv p.1
      let vCur := (9 / 10 : ℝ) * p.2 + (1 / 10 : ℝ) * g ^ 2
      (p.1 - g / Real.sqrt vCur, vCur)

private theorem ce2_detAdamState_coord (d : ℕ) (n : ℕ) :
    (∀ k : Fin d,
      (detAdamState (ce2Obj d) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => (9 / 10 : ℝ))
        (Real.exp (-100)) (WithLp.toLp 2 (fun _ => (40 : ℝ))) n).1 k =
        (ce2ScalarPair n).1) ∧
    (∀ k : Fin d,
      (detAdamState (ce2Obj d) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => (9 / 10 : ℝ))
        (Real.exp (-100)) (WithLp.toLp 2 (fun _ => (40 : ℝ))) n).2.2 k =
        (ce2ScalarPair n).2) := by
  induction n with
  | zero =>
    refine ⟨fun k => rfl, fun k => rfl⟩
  | succ m ih =>
    obtain ⟨ihX, ihV⟩ := ih
    have hg : ∀ k : Fin d,
        gradient (ce2Obj d)
          (detAdamState (ce2Obj d) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
            (fun _ => (9 / 10 : ℝ)) (Real.exp (-100))
            (WithLp.toLp 2 (fun _ => (40 : ℝ))) m).1 k =
          sigmoidDeriv (ce2ScalarPair m).1 := fun k => by
      rw [gradient_ce2Obj]
      dsimp only
      rw [ihX k]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · change (detAdamState _ _ _ _ _ _ m).1 k -
        1 * (0 * (detAdamState _ _ _ _ _ _ m).2.1 k +
          (1 - 0) * gradient (ce2Obj d) (detAdamState _ _ _ _ _ _ m).1 k) /
          Real.sqrt ((9 / 10 : ℝ) * (detAdamState _ _ _ _ _ _ m).2.2 k +
            (1 - 9 / 10 : ℝ) * (gradient (ce2Obj d) (detAdamState _ _ _ _ _ _ m).1 k) ^ 2) =
        (ce2ScalarPair (m + 1)).1
      rw [ihX k, ihV k, hg k]
      simp only [ce2ScalarPair]
      ring_nf
    · change (9 / 10 : ℝ) * (detAdamState _ _ _ _ _ _ m).2.2 k +
        (1 - 9 / 10 : ℝ) * (gradient (ce2Obj d) (detAdamState _ _ _ _ _ _ m).1 k) ^ 2 =
        (ce2ScalarPair (m + 1)).2
      rw [ihV k, hg k]
      simp only [ce2ScalarPair]
      ring_nf

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private theorem ce2ScalarPair_inv (n : ℕ) (hn : n ≤ 10) :
    40 - (16 / 5 : ℝ) * (n : ℝ) ≤ (ce2ScalarPair n).1 ∧
      (ce2ScalarPair n).1 ≤ 40 ∧
      0 < (ce2ScalarPair n).2 ∧
      (ce2ScalarPair n).2 ≤ (1 / 10 : ℝ) * (sigmoidDeriv (ce2ScalarPair n).1) ^ 2 := by
  induction n with
  | zero =>
    refine ⟨by simp [ce2ScalarPair], by simp [ce2ScalarPair],
      by simp [ce2ScalarPair, Real.exp_pos], ?_⟩
    simp only [ce2ScalarPair]
    rw [sigmoidDeriv_eq_exp_div]
    have hle1 : Real.exp (-40 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hden : (1 + Real.exp (-40 : ℝ)) ^ 2 ≤ 4 := by nlinarith [Real.exp_pos (-40 : ℝ)]
    have hge : Real.exp (-40 : ℝ) / 4 ≤ Real.exp (-40 : ℝ) / (1 + Real.exp (-40 : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden
    have hsq : (Real.exp (-40 : ℝ) / 4) ^ 2 ≤
        (Real.exp (-40 : ℝ) / (1 + Real.exp (-40 : ℝ)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    have hexp20 : (160 : ℝ) ≤ Real.exp 20 := by
      have hpow : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
        pow_le_pow_left₀ (by norm_num) two_le_exp_one 20
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have h80 : (Real.exp (-40 : ℝ)) ^ 2 = Real.exp (-80 : ℝ) := by
      rw [sq, ← Real.exp_add]
      norm_num
    have h100 : Real.exp 20 * Real.exp (-100 : ℝ) = Real.exp (-80 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    have hbound : 160 * Real.exp (-100 : ℝ) ≤ Real.exp (-80 : ℝ) := by
      rw [← h100]
      exact mul_le_mul_of_nonneg_right hexp20 (Real.exp_pos (-100 : ℝ)).le
    rw [div_pow, h80] at hsq
    linarith
  | succ m ih =>
    obtain ⟨hu_lo, hu_hi, hv_pos, hv_le⟩ := ih (Nat.le_of_succ_le hn)
    set u : ℝ := (ce2ScalarPair m).1
    set vPrev : ℝ := (ce2ScalarPair m).2
    set g : ℝ := sigmoidDeriv u
    set vCur : ℝ := (9 / 10 : ℝ) * vPrev + (1 / 10 : ℝ) * g ^ 2 with hvCur_def
    set step : ℝ := g / Real.sqrt vCur
    set uNext : ℝ := u - step with huNext_def
    have hg_pos : 0 < g := sigmoidDeriv_pos u
    have hvCur_ge : (1 / 10 : ℝ) * g ^ 2 ≤ vCur := by linarith [hvCur_def]
    have hvCur_pos : 0 < vCur := by positivity
    have hvCur_le : vCur ≤ (19 / 100 : ℝ) * g ^ 2 := by linarith [hvCur_def]
    have hsqrt_pos : 0 < Real.sqrt vCur := Real.sqrt_pos.mpr hvCur_pos
    have hstep_pos : 0 < step := div_pos hg_pos hsqrt_pos
    have hstep_sq : step ^ 2 = g ^ 2 / vCur := by
      rw [div_pow, Real.sq_sqrt hvCur_pos.le]
    have hstep_le : step ≤ 16 / 5 := by
      have hsq : step ^ 2 ≤ (16 / 5 : ℝ) ^ 2 := by
        rw [hstep_sq, div_le_iff₀ hvCur_pos]
        nlinarith
      nlinarith
    have hstep_ge : 2 ≤ step := by
      have hsq : (2 : ℝ) ^ 2 ≤ step ^ 2 := by
        rw [hstep_sq, le_div_iff₀ hvCur_pos]
        nlinarith
      nlinarith
    have huNext_lo : 40 - (16 / 5 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ uNext := by
      push_cast
      linarith [huNext_def]
    have huNext_ge2 : (2 : ℝ) ≤ uNext := by
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hn
      linarith
    have huNext_hi : uNext ≤ 40 := by linarith [huNext_def]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hpow : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) two_le_exp_one 2
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hexp_neg_le : Real.exp (-uNext) ≤ 1 / 4 := by
      have h1 : Real.exp (-uNext) ≤ Real.exp (-2 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-2 : ℝ) = (Real.exp 2)⁻¹ := Real.exp_neg 2
      have h3 : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp2
      linarith
    have hden_le : (1 + Real.exp (-uNext)) ^ 2 ≤ 25 / 16 := by
      have hpos : 0 ≤ 1 + Real.exp (-uNext) := by positivity
      have h1 : 1 + Real.exp (-uNext) ≤ 5 / 4 := by linarith
      nlinarith
    have hexp_ratio : 4 * Real.exp (-u) ≤ Real.exp (-uNext) := by
      have hdiff : (2 : ℝ) ≤ u - uNext := by linarith [huNext_def]
      have hge4 : (4 : ℝ) ≤ Real.exp (u - uNext) := le_trans hexp2 (Real.exp_le_exp.mpr hdiff)
      have hprod : Real.exp (u - uNext) * Real.exp (-u) = Real.exp (-uNext) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right hge4 (Real.exp_pos _).le
    have hg_le_exp : g ≤ Real.exp (-u) := by
      change sigmoidDeriv u ≤ Real.exp (-u)
      rw [sigmoidDeriv_eq_exp_div]
      have hden1 : (1 : ℝ) ≤ (1 + Real.exp (-u)) ^ 2 := by nlinarith [Real.exp_pos (-u)]
      exact div_le_self (Real.exp_pos _).le hden1
    have hgNext_ge : (64 / 25 : ℝ) * g ≤ sigmoidDeriv uNext := by
      rw [sigmoidDeriv_eq_exp_div]
      have h1 : (4 * Real.exp (-u)) / (25 / 16 : ℝ) ≤
          Real.exp (-uNext) / (1 + Real.exp (-uNext)) ^ 2 := by
        calc
          (4 * Real.exp (-u)) / (25 / 16 : ℝ)
              ≤ Real.exp (-uNext) / (25 / 16 : ℝ) :=
                div_le_div_of_nonneg_right hexp_ratio (by norm_num)
          _ ≤ Real.exp (-uNext) / (1 + Real.exp (-uNext)) ^ 2 :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_le
      linarith
    have hgNext_sq : (4096 / 625 : ℝ) * g ^ 2 ≤ (sigmoidDeriv uNext) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hgNext_ge 2
      ring_nf at hpow ⊢
      linarith
    have hvNext_le : vCur ≤ (1 / 10 : ℝ) * (sigmoidDeriv uNext) ^ 2 := by nlinarith
    exact ⟨huNext_lo, huNext_hi, hvCur_pos, hvNext_le⟩

private theorem ce2_step_normGrad_ge (n : ℕ) (hn : n < 10) :
    (1 / 2 : ℝ) ≤
      (1 - 9 / 10 : ℝ) * (sigmoidDeriv (ce2ScalarPair n).1) ^ 2 / (ce2ScalarPair (n + 1)).2 := by
  obtain ⟨_, _, hv_pos, hv_le⟩ := ce2ScalarPair_inv n (Nat.le_of_lt hn)
  set g : ℝ := sigmoidDeriv (ce2ScalarPair n).1
  set vCur : ℝ := (9 / 10 : ℝ) * (ce2ScalarPair n).2 + (1 / 10 : ℝ) * g ^ 2 with hvCur_def
  have hg_pos : 0 < g := sigmoidDeriv_pos _
  have hvCur_pos : 0 < vCur := by positivity
  have hvCur_le : vCur ≤ (19 / 100 : ℝ) * g ^ 2 := by linarith [hvCur_def]
  change (1 / 2 : ℝ) ≤ (1 - 9 / 10 : ℝ) * g ^ 2 / vCur
  rw [le_div_iff₀ hvCur_pos]
  nlinarith

/-! ### Public Counterexample Theorems -/

public section

/-- Counterexample 1: under all standing assumptions (A1)–(A3) (including attained global minimum
`f* = 0`), parameter restrictions (R1)–(R3), and the literal Assumption (A4) `E[‖g_t‖^2] ≤ G` of
`sample.tex:239` (in fact even conditionally `E[‖g_t‖^2 | ℱ_{t-1}] ≤ G` a.e.), the literal
inequality of Lemma `lem1-007` (`sample.tex:1561`) fails strictly. -/
theorem counterexample_literal_A4_lem1_007 :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (μ : Measure Unit)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (fStar L G ε : ℝ)
      (α β θ : ℕ → ℝ) (βMax θLim C₀ : ℝ) (a : ℕ → ℝ)
      (x₁ : EuclideanSpace ℝ (Fin 1))
      (g : ℕ → Unit → EuclideanSpace ℝ (Fin 1))
      (T : ℕ),
      IsProbabilityMeasure μ ∧
      0 < ε ∧ 0 ≤ G ∧ 1 ≤ T ∧
      ParamRestrictions α β θ βMax θLim C₀ a ∧
      (∀ x, fStar ≤ f x) ∧ (∃ xMin, f xMin = fStar) ∧
      Optimization.IsLipschitzGrad L f ∧
      (∀ t ≥ 1, StronglyMeasurable[ℱ t] (g t)) ∧
      (∀ t ≥ 1, Integrable (fun ω => ‖g t ω‖ ^ 2) μ) ∧
      (∀ t ≥ 1, μ[g t | ℱ (t - 1)] =ᵐ[μ] fun ω => gradient f (xSeq α β θ ε x₁ g t ω)) ∧
      (∀ t ≥ 1, (∫ ω, ‖g t ω‖ ^ 2 ∂μ) ≤ G) ∧
      (∀ t ≥ 1, μ[fun ω => ‖g t ω‖ ^ 2 | ℱ (t - 1)] ≤ᵐ[μ] fun _ => G) ∧
      (1 : ℝ) * (Real.log (1 + G ^ 2 / (ε * (1 : ℝ))) +
          ∑ i ∈ Finset.Icc 1 T, Real.log (θ i)⁻¹) <
        ∫ ω, ∑ i ∈ Finset.Icc 1 T, ‖normalizedGradSeq θ ε g i ω‖ ^ 2 ∂μ := by
  let α : ℕ → ℝ := fun _ => 1
  let β : ℕ → ℝ := fun _ => 0
  let θ : ℕ → ℝ := fun _ => 9 / 10
  let ε : ℝ := 1 / 100000
  let G : ℝ := 1 / 1000
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  let gDet : ℕ → EuclideanSpace ℝ (Fin 1) := detAdamGrad ce1Obj α β θ ε x₁
  let g : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun t _ => gDet t
  refine ⟨unitFiltration, Measure.dirac (), ce1Obj, 0, 2 / 25, G, ε, α, β, θ,
    0, 9 / 10, 1, fun _ => chiSeq α θ 1, x₁, g, 1,
    inferInstance, by norm_num, by norm_num, le_rfl, paramRestrictions_const_nineTenths,
    ?_, ?_, isLipschitzGrad_ce1Obj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold ce1Obj
    exact mul_nonneg (by norm_num) (Optimization.gemanMcClure1D_nonneg (x 0))
  · refine ⟨0, ?_⟩
    unfold ce1Obj
    simp [Optimization.gemanMcClure1D_def]
  · intro t _
    exact stronglyMeasurable_unit (g t) t
  · intro t _
    exact integrable_unit (fun ω => ‖g t ω‖ ^ 2)
  · intro t ht
    rw [condExp_unit]
    refine Filter.Eventually.of_forall fun ω => ?_
    dsimp only
    rw [xSeq_def]
    exact detAdamGrad_eq_gradient ce1Obj α β θ ε x₁ ht
  · intro t ht
    rw [integral_dirac_unit]
    change ‖detAdamGrad ce1Obj α β θ ε x₁ t‖ ^ 2 ≤ G
    rw [detAdamGrad_eq_gradient ce1Obj α β θ ε x₁ ht]
    exact norm_gradient_ce1Obj_sq_le _
  · intro t ht
    rw [condExp_unit]
    refine Filter.Eventually.of_forall fun _ => ?_
    change ‖detAdamGrad ce1Obj α β θ ε x₁ t‖ ^ 2 ≤ G
    rw [detAdamGrad_eq_gradient ce1Obj α β θ ε x₁ ht]
    exact norm_gradient_ce1Obj_sq_le _
  · rw [integral_dirac_unit]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hg1 : g 1 () 0 = 1 / 50 := by
      change gradient ce1Obj x₁ 0 = 1 / 50
      rw [gradient_ce1Obj]
      norm_num [x₁]
    have hv1 : vSeq θ ε g 1 () 0 = 49 / 1000000 := by
      rw [vSeq_succ, vSeq_zero, hg1]
      norm_num [θ, ε]
    have hlhs : ‖normalizedGradSeq θ ε g 1 ()‖ ^ 2 = 40 / 49 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, normalizedGradSeq_apply, Real.norm_eq_abs, sq_abs]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num [θ] : (0 : ℝ) ≤ 1 - θ 1),
        Real.sq_sqrt (by rw [hv1]; norm_num), hg1, hv1]
      norm_num [θ]
    have hlog1 : Real.log (1 + G ^ 2 / (ε * (1 : ℝ))) ≤ 1 / 10 := by
      have harg : 1 + G ^ 2 / (ε * (1 : ℝ)) = 11 / 10 := by norm_num [G, ε]
      rw [harg]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]
    have hlog2 : Real.log (θ 1)⁻¹ ≤ 1 / 9 := by
      have harg : (θ 1)⁻¹ = 10 / 9 := by norm_num [θ]
      rw [harg]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)]
    linarith

/-- Counterexample 2: under all standing assumptions (A1)–(A5) of Mini-Batch Adam (including the
repaired conditional second-moment bound `E[‖g_t^{(i)}‖^2 | ℱ_{t-1}] ≤ G^2`), the Algorithm 2
schedule of Theorem 2 (`sample.tex:574`), and parameter restrictions (R1)–(R3), the literal
inequality of Lemma `sumgv` (`sample.tex:1904`) fails strictly. -/
theorem counterexample_literal_sumgv :
    ∃ (d T s : ℕ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (μ : Measure Unit)
      (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (fStar L G σ ε αVal βVal θVal : ℝ)
      (α β θ : ℕ → ℝ) (C₀ : ℝ) (a : ℕ → ℝ)
      (x₁ : EuclideanSpace ℝ (Fin d))
      (gSamples : ℕ → Fin s → Unit → EuclideanSpace ℝ (Fin d)),
      1 ≤ d ∧ 1 ≤ T ∧ 1 ≤ s ∧
      IsProbabilityMeasure μ ∧
      0 < αVal ∧ 0 ≤ βVal ∧ βVal < 1 ∧ 0 < θVal ∧
      (∀ t, α t = αVal / Real.sqrt (T : ℝ)) ∧
      (∀ t, β t = βVal) ∧
      (∀ t, θ t = 1 - θVal / (T : ℝ)) ∧
      (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ) ∧
      βVal ^ 2 / (1 - θVal / (T : ℝ)) < 1 ∧
      ParamRestrictions α β θ βVal (1 - θVal / (T : ℝ)) C₀ a ∧
      MiniBatchAssumptions ℱ μ f fStar L G σ ε α β θ x₁ gSamples ∧
      (d : ℝ) * θVal +
        2 * (d : ℝ) * (1 + 2 * σ ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4) +
        Real.sqrt (Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
          ∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T,
            ‖gradient f (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ω)‖ ^ 2) ∂μ) <
      ∫ ω, ∑ t ∈ Finset.Icc 1 T,
        ‖normalizedGradSeq θ ε (miniBatchGrad gSamples) t ω‖ ^ 2 ∂μ := by
  let d : ℕ := Nat.ceil (Real.exp 25) + 1
  let T : ℕ := 10
  let s : ℕ := 1
  let αVal : ℝ := Real.sqrt 10
  let βVal : ℝ := 0
  let θVal : ℝ := 1
  let ε : ℝ := Real.exp (-100)
  let G : ℝ := Real.sqrt (d : ℝ) / 4
  let α : ℕ → ℝ := fun _ => 1
  let β : ℕ → ℝ := fun _ => 0
  let θ : ℕ → ℝ := fun _ => 9 / 10
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => 40)
  let gDet : ℕ → EuclideanSpace ℝ (Fin d) := detAdamGrad (ce2Obj d) α β θ ε x₁
  let gSamples : ℕ → Fin s → Unit → EuclideanSpace ℝ (Fin d) := fun t _ _ => gDet t
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_gt : Real.exp 25 < (d : ℝ) := by
    have hceil : Real.exp 25 ≤ (Nat.ceil (Real.exp 25) : ℝ) := Nat.le_ceil _
    have hcast : (d : ℝ) = (Nat.ceil (Real.exp 25) : ℝ) + 1 := by simp [d]
    linarith
  have hmb : miniBatchGrad gSamples = fun t _ => gDet t := by
    funext t ω
    ext k
    simp [miniBatchGrad_apply, s, gSamples]
  have hθ_eq : (1 - θVal / (T : ℝ)) = 9 / 10 := by norm_num [θVal, T]
  have hα_eq : αVal / Real.sqrt (T : ℝ) = 1 := by
    have hpos : Real.sqrt (10 : ℝ) ≠ 0 := by positivity
    simp [αVal, T, hpos]
  refine ⟨d, T, s, unitFiltration, Measure.dirac (), ce2Obj d, 0, 1 / 4, G, 0, ε,
    αVal, βVal, θVal, α, β, θ, 1, fun _ => chiSeq α θ 1, x₁, gSamples,
    hd1, by norm_num [T], le_rfl, inferInstance,
    by positivity, le_rfl, by norm_num [βVal], by norm_num [θVal],
    fun _ => hα_eq.symm, fun _ => rfl, fun _ => hθ_eq.symm,
    by norm_num [θVal, T], by norm_num [βVal, θVal, T],
    ?_, ?_, ?_⟩
  · rw [hθ_eq]
    exact paramRestrictions_const_nineTenths
  · refine
      { s_pos := Nat.one_pos
        eps_pos := Real.exp_pos (-100)
        G_nonneg := by positivity
        sigma_nonneg := le_rfl
        lower_bound := ce2Obj_nonneg d
        lipschitz_grad := isLipschitzGrad_ce2Obj d
        sample_meas := fun t _ i => stronglyMeasurable_unit (gSamples t i) t
        sample_sq_integrable := fun t _ i => integrable_unit (fun ω => ‖gSamples t i ω‖ ^ 2)
        sample_unbiased := fun t ht i => by
          rw [condExp_unit]
          refine Filter.Eventually.of_forall fun ω => ?_
          rw [hmb]
          dsimp only
          rw [xSeq_def]
          exact detAdamGrad_eq_gradient (ce2Obj d) α β θ ε x₁ ht
        sample_second_moment_le := fun t ht i => by
          rw [condExp_unit]
          refine Filter.Eventually.of_forall fun _ => ?_
          change ‖detAdamGrad (ce2Obj d) α β θ ε x₁ t‖ ^ 2 ≤ G ^ 2
          rw [detAdamGrad_eq_gradient (ce2Obj d) α β θ ε x₁ ht]
          have hGsq : G ^ 2 = (d : ℝ) / 16 := by
            rw [div_pow, Real.sq_sqrt hd_pos.le]
            norm_num
          rw [hGsq]
          exact norm_gradient_ce2Obj_sq_le d _
        sample_var_le := fun t ht i => by
          rw [condExp_unit]
          refine Filter.Eventually.of_forall fun ω => ?_
          rw [hmb]
          dsimp only
          rw [xSeq_def]
          have hEq : gSamples t i ω = gradient (ce2Obj d) (adamX α β θ ε x₁ gDet t) :=
            detAdamGrad_eq_gradient (ce2Obj d) α β θ ε x₁ ht
          simp [hEq]
        sample_cond_orthog := fun _ _ i j hij =>
          absurd (Subsingleton.elim i j) hij }
  · rw [integral_dirac_unit, integral_dirac_unit]
    have hTerm2 :
        2 * (d : ℝ) * (1 + 2 * (0 : ℝ) ^ 2 / ((d : ℝ) * ε * (s : ℝ))) ^ ((1 : ℝ) / 4) =
          2 * (d : ℝ) := by
      simp
    have hGradSum :
        ∑ t ∈ Finset.Icc 1 T,
          ‖gradient (ce2Obj d) (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ())‖ ^ 2 ≤
          (d : ℝ) := by
      calc
        ∑ t ∈ Finset.Icc 1 T,
            ‖gradient (ce2Obj d) (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ())‖ ^ 2
            ≤ ∑ _t ∈ Finset.Icc 1 T, ((d : ℝ) / 16) :=
              Finset.sum_le_sum fun t _ => norm_gradient_ce2Obj_sq_le d _
        _ = 10 * ((d : ℝ) / 16) := by simp [T]
        _ ≤ (d : ℝ) := by linarith
    have hSqrtGrad :
        Real.sqrt (∑ t ∈ Finset.Icc 1 T,
          ‖gradient (ce2Obj d) (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ())‖ ^ 2) ≤
          Real.sqrt (d : ℝ) :=
      Real.sqrt_le_sqrt hGradSum
    have hCoeff : 2 * θVal / ((d : ℝ) * ε * (T : ℝ)) ≤ Real.exp 100 / (d : ℝ) := by
      have hε : ε⁻¹ = Real.exp 100 := by
        simp [ε, Real.exp_neg]
      have hEq : 2 * θVal / ((d : ℝ) * ε * (T : ℝ)) = Real.exp 100 / (5 * (d : ℝ)) := by
        have h1 : 2 * θVal / ((d : ℝ) * ε * (T : ℝ)) = ε⁻¹ / (5 * (d : ℝ)) := by
          have hT : (T : ℝ) = 10 := by norm_num [T]
          rw [hT]
          field_simp [θVal]
          ring
        rw [h1, hε]
      rw [hEq]
      exact div_le_div_of_nonneg_left (Real.exp_pos 100).le hd_pos (by linarith)
    have hProd :
        Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
          Real.sqrt (∑ t ∈ Finset.Icc 1 T,
            ‖gradient (ce2Obj d) (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ())‖ ^ 2) ≤
          Real.exp 50 := by
      have h1 :
          Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
            Real.sqrt (∑ t ∈ Finset.Icc 1 T,
              ‖gradient (ce2Obj d) (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ())‖ ^ 2) ≤
            Real.sqrt (Real.exp 100 / (d : ℝ)) * Real.sqrt (d : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt hCoeff) hSqrtGrad (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (Real.exp 100 / (d : ℝ)) * Real.sqrt (d : ℝ) = Real.exp 50 := by
        rw [Real.sqrt_div (Real.exp_pos 100).le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hd_pos).ne']
        have hsq : Real.exp 100 = (Real.exp 50) ^ 2 := by
          rw [sq, ← Real.exp_add]
          norm_num
        rw [hsq, Real.sqrt_sq (Real.exp_pos 50).le]
      linarith
    have hTerm3 :
        Real.sqrt (Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
          Real.sqrt (∑ t ∈ Finset.Icc 1 T,
            ‖gradient (ce2Obj d) (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ())‖ ^ 2)) ≤
          Real.exp 25 := by
      have hsq : Real.exp 50 = (Real.exp 25) ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      calc
        Real.sqrt (Real.sqrt (2 * θVal / ((d : ℝ) * ε * (T : ℝ))) *
            Real.sqrt (∑ t ∈ Finset.Icc 1 T,
              ‖gradient (ce2Obj d) (xSeq α β θ ε x₁ (miniBatchGrad gSamples) t ())‖ ^ 2))
            ≤ Real.sqrt (Real.exp 50) := Real.sqrt_le_sqrt hProd
        _ = Real.exp 25 := by rw [hsq, Real.sqrt_sq (Real.exp_pos 25).le]
    have hLHS :
        5 * (d : ℝ) ≤
          ∑ t ∈ Finset.Icc 1 T,
            ‖normalizedGradSeq θ ε (miniBatchGrad gSamples) t ()‖ ^ 2 := by
      have hstep : ∀ t ∈ Finset.Icc 1 T,
          (d : ℝ) * (1 / 2 : ℝ) ≤
            ‖normalizedGradSeq θ ε (miniBatchGrad gSamples) t ()‖ ^ 2 := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht.1)
        have hn : n < 10 := by omega
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ k : Fin d,
            (1 / 2 : ℝ) ≤ ‖normalizedGradSeq θ ε (miniBatchGrad gSamples) (n + 1) () k‖ ^ 2 := by
          intro k
          rw [normalizedGradSeq_apply, hmb, vSeq_def, Real.norm_eq_abs, sq_abs]
          have hvEq : adamV θ ε gDet (n + 1) k = (ce2ScalarPair (n + 1)).2 := by
            rw [(detAdam_spec (ce2Obj d) α β θ ε x₁ (n + 1)).1]
            exact (ce2_detAdamState_coord d (n + 1)).2 k
          have hgEq : gDet (n + 1) k = sigmoidDeriv (ce2ScalarPair n).1 := by
            change gradient (ce2Obj d) (detAdamState (ce2Obj d) α β θ ε x₁ n).1 k = _
            rw [gradient_ce2Obj]
            dsimp only
            rw [(ce2_detAdamState_coord d n).1 k]
          have hvPos : 0 < (ce2ScalarPair (n + 1)).2 :=
            (ce2ScalarPair_inv (n + 1) (Nat.succ_le_of_lt hn)).2.2.1
          rw [hvEq, hgEq, div_pow, mul_pow,
            Real.sq_sqrt (by norm_num [θ] : (0 : ℝ) ≤ 1 - θ (n + 1)),
            Real.sq_sqrt hvPos.le]
          exact ce2_step_normGrad_ge n hn
        calc
          (d : ℝ) * (1 / 2 : ℝ) = ∑ _k : Fin d, (1 / 2 : ℝ) := by simp
          _ ≤ ∑ k : Fin d,
                ‖normalizedGradSeq θ ε (miniBatchGrad gSamples) (n + 1) () k‖ ^ 2 :=
              Finset.sum_le_sum fun k _ => hcoord k
      calc
        5 * (d : ℝ) = ∑ _t ∈ Finset.Icc 1 T, ((d : ℝ) * (1 / 2 : ℝ)) := by
          simp [T]
          ring
        _ ≤ ∑ t ∈ Finset.Icc 1 T,
              ‖normalizedGradSeq θ ε (miniBatchGrad gSamples) t ()‖ ^ 2 :=
            Finset.sum_le_sum hstep
    rw [hTerm2]
    have hTerm1 : (d : ℝ) * θVal = (d : ℝ) := by simp [θVal]
    linarith

/-! ### Counterexample 3: Literal Constant `C_5` in Corollary `practical_adam` Fails for `θ > 1` -/

private def ce3Obj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - Real.cos (x 0)

private theorem ce3Obj_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ ce3Obj x := by
  unfold ce3Obj
  linarith [Real.cos_le_one (x 0)]

private theorem hasGradientAt_ce3Obj (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt ce3Obj (WithLp.toLp 2 (fun _ : Fin 1 => Real.sin (x 0))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcos : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin (x 0)) (x 0) := by
    simpa using (Real.hasDerivAt_cos (x 0)).const_sub 1
  have hcomp := hcos.comp_hasFDerivAt x p.hasFDerivAt
  have hEq :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
        (WithLp.toLp 2 (fun _ : Fin 1 => Real.sin (x 0))) =
        Real.sin (x 0) • p := by
    ext v
    simp [p, PiLp.inner_apply, mul_comm]
  rw [hEq]
  exact hcomp

private theorem gradient_ce3Obj (x : EuclideanSpace ℝ (Fin 1)) :
    gradient ce3Obj x = WithLp.toLp 2 (fun _ : Fin 1 => Real.sin (x 0)) :=
  (hasGradientAt_ce3Obj x).gradient

private theorem isLipschitzGrad_ce3Obj : Optimization.IsLipschitzGrad 1 ce3Obj := by
  rw [Optimization.isLipschitzGrad_iff]
  refine ⟨by norm_num, fun x => (hasGradientAt_ce3Obj x).differentiableAt, fun x y => ?_⟩
  rw [gradient_ce3Obj, gradient_ce3Obj, one_mul]
  have hL :
      ‖WithLp.toLp 2 (fun _ : Fin 1 => Real.sin (x 0)) -
        WithLp.toLp 2 (fun _ : Fin 1 => Real.sin (y 0))‖ = |Real.sin (x 0) - Real.sin (y 0)| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  have hR : ‖x - y‖ = |x 0 - y 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [hL, hR]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (s := Set.univ) (C := (1 : ℝ))
    (fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
    convex_univ (Set.mem_univ (y 0)) (Set.mem_univ (x 0))
  simpa [Real.norm_eq_abs] using h

private theorem norm_gradient_ce3Obj_sq_le (x : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient ce3Obj x‖ ^ 2 ≤ 1 := by
  rw [gradient_ce3Obj, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  exact Real.sin_sq_le_one (x 0)

private theorem ce3_detAdamState_cycle (n : ℕ) :
    let α : ℕ → ℝ := fun _ => (2 : ℝ)
    let β : ℕ → ℝ := fun _ => (0 : ℝ)
    let θ : ℕ → ℝ := fun _ => (1 / 2 : ℝ)
    let ε : ℝ := (Real.sin 1) ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    (detAdamState ce3Obj α β θ ε x₁ n).1 0 = (-1 : ℝ) ^ n ∧
      (detAdamState ce3Obj α β θ ε x₁ n).2.2 0 = (Real.sin 1) ^ 2 := by
  intro α β θ ε x₁
  have hsin_pos : 0 < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)
    linarith
  induction n with
  | zero =>
    simp [detAdamState, x₁, ε]
  | succ m ih =>
    obtain ⟨ihX, ihV⟩ := ih
    have hsin_m : Real.sin ((-1 : ℝ) ^ m) = (-1 : ℝ) ^ m * Real.sin 1 := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (-1 : ℝ) ^ (k + k) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [h1, one_mul]
      · have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [h1, Real.sin_neg, neg_one_mul]
    have hsin_sq : (Real.sin ((-1 : ℝ) ^ m)) ^ 2 = (Real.sin 1) ^ 2 := by
      rw [hsin_m, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    have hg : gradient ce3Obj (detAdamState ce3Obj α β θ ε x₁ m).1 0 =
        (-1 : ℝ) ^ m * Real.sin 1 := by
      rw [gradient_ce3Obj]
      dsimp only
      rw [ihX, hsin_m]
    have hv_next :
        θ (m + 1) * (detAdamState ce3Obj α β θ ε x₁ m).2.2 0 +
          (1 - θ (m + 1)) * (gradient ce3Obj (detAdamState ce3Obj α β θ ε x₁ m).1 0) ^ 2 =
        (Real.sin 1) ^ 2 := by
      rw [ihV, hg, ← hsin_m, hsin_sq]
      dsimp only [θ]
      ring
    refine ⟨?_, ?_⟩
    · change (detAdamState ce3Obj α β θ ε x₁ m).1 0 -
        α (m + 1) * (β (m + 1) * (detAdamState ce3Obj α β θ ε x₁ m).2.1 0 +
          (1 - β (m + 1)) * gradient ce3Obj (detAdamState ce3Obj α β θ ε x₁ m).1 0) /
          Real.sqrt (θ (m + 1) * (detAdamState ce3Obj α β θ ε x₁ m).2.2 0 +
            (1 - θ (m + 1)) * (gradient ce3Obj (detAdamState ce3Obj α β θ ε x₁ m).1 0) ^ 2) =
        (-1 : ℝ) ^ (m + 1)
      rw [hv_next, Real.sqrt_sq hsin_pos.le, ihX, hg]
      dsimp only [α, β]
      have hne : Real.sin 1 ≠ 0 := ne_of_gt hsin_pos
      field_simp [hne]
      rw [pow_succ]
      ring
    · exact hv_next

/-- Counterexample 3 (`sample.tex:505-520, 1856-1870`): under all standing assumptions (A1)–(A4),
parameter restrictions (R1)–(R3), and the Corollary `practical_adam` parameter setting
`α_t = α / √T`, `β_t = β`, `θ_t = 1 - θ / T` with `θ_t ≥ 1/4`, `γ = β^2 / θ_t < 1`, and
`T ≥ C_5^2 ε_target^{-4}`, the literal constant `C_5` (with `4 C_6 d α / √θ` instead of
`4 C_6 d α √θ`) violates both `E[‖∇f(x_τ)‖] ≤ √(C_5 / √T)` and `E[‖∇f(x_τ)‖] ≤ ε_target`
on `f(x) = 1 - cos(x_0)` with `θ = 500`, `T = 1000`. -/
theorem counterexample_literal_practical_adam :
    ∃ (T : ℕ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (μ : Measure Unit) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (fStar L G ε αVal βVal θVal εTarget : ℝ)
      (α β θ : ℕ → ℝ) (C₀ : ℝ) (a : ℕ → ℝ)
      (x₁ : EuclideanSpace ℝ (Fin 1)) (g : ℕ → Unit → EuclideanSpace ℝ (Fin 1)),
      1 ≤ T ∧ IsProbabilityMeasure μ ∧
      0 < αVal ∧ 0 ≤ βVal ∧ βVal < 1 ∧ 0 < θVal ∧ 0 < εTarget ∧
      (∀ t, α t = αVal / Real.sqrt (T : ℝ)) ∧
      (∀ t, β t = βVal) ∧
      (∀ t, θ t = 1 - θVal / (T : ℝ)) ∧
      (1 / 4 : ℝ) ≤ 1 - θVal / (T : ℝ) ∧
      gammaVal βVal (1 - θVal / (T : ℝ)) < 1 ∧
      βVal / (1 - θVal / (T : ℝ)) < 1 ∧
      ParamRestrictions α β θ βVal (1 - θVal / (T : ℝ)) C₀ a ∧
      AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g ∧
      let C₆ := constC6 αVal θVal L βVal (gammaVal βVal (1 - θVal / (T : ℝ))) G
      let C₅Lit := constC5Literal 1 G ε αVal βVal (constC4 f x₁ fStar) C₆ θVal
      C₅Lit ^ 2 * εTarget ^ (-4 : ℝ) ≤ (T : ℝ) ∧
      Real.sqrt (C₅Lit / Real.sqrt (T : ℝ)) < expectedUniformGradNorm μ f α β θ ε x₁ g T ∧
      εTarget < expectedUniformGradNorm μ f α β θ ε x₁ g T := by
  let T : ℕ := 1000
  let αVal : ℝ := 2 * Real.sqrt 1000
  let βVal : ℝ := 0
  let θVal : ℝ := 500
  let ε : ℝ := (Real.sin 1) ^ 2
  let εTarget : ℝ := 1 / 2
  let α : ℕ → ℝ := fun _ => (2 : ℝ)
  let β : ℕ → ℝ := fun _ => (0 : ℝ)
  let θ : ℕ → ℝ := fun _ => (1 / 2 : ℝ)
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let gDet : ℕ → EuclideanSpace ℝ (Fin 1) := detAdamGrad ce3Obj α β θ ε x₁
  let g : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun t _ => gDet t
  have hsin_gt : (5 / 6 : ℝ) < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)
    linarith
  have hsin_pos : 0 < Real.sin 1 := by linarith
  have hsin_le : Real.sin 1 ≤ 1 := Real.sin_le_one 1
  have hε_pos : 0 < ε := sq_pos_of_pos hsin_pos
  have hα_eq : αVal / Real.sqrt (T : ℝ) = 2 := by
    have hpos : Real.sqrt (1000 : ℝ) ≠ 0 := by positivity
    simp [αVal, T, hpos]
  have hθ_eq : (1 - θVal / (T : ℝ)) = 1 / 2 := by norm_num [θVal, T]
  refine ⟨T, unitFiltration, Measure.dirac (), ce3Obj, 0, 1, 1, ε, αVal, βVal, θVal, εTarget,
    α, β, θ, 1, fun _ => chiSeq α θ 1, x₁, g,
    by norm_num [T], inferInstance, by positivity, le_rfl, by norm_num [βVal],
    by norm_num [θVal], by norm_num [εTarget],
    fun _ => hα_eq.symm, fun _ => rfl, fun _ => hθ_eq.symm,
    by norm_num [θVal, T], by rw [gammaVal_def]; norm_num [βVal, θVal, T],
    by norm_num [βVal, θVal, T], ?_, ?_, ?_⟩
  · rw [hθ_eq]
    exact
      { alpha_pos := fun _ _ => by norm_num [α]
        beta_nonneg := fun _ _ => le_rfl
        beta_le := fun _ _ => le_rfl
        betaMax_lt_one := by norm_num [βVal]
        theta_pos := fun _ _ => by norm_num [θ]
        theta_lt_one := fun _ _ => by norm_num [θ]
        theta_mono := fun _ _ _ _ => le_rfl
        theta_tendsto := tendsto_const_nhds
        betaMax_sq_lt_thetaLim := by norm_num [βVal]
        a_antitone := fun _ _ _ _ => le_rfl
        C₀_pos := by norm_num
        a_le_chi := fun _ _ => by simp [chiSeq_def, α, θ]
        chi_le_mul_a := fun _ _ => by simp [chiSeq_def, α, θ] }
  · refine
      { eps_pos := hε_pos
        G_nonneg := by norm_num
        lower_bound := ce3Obj_nonneg
        lipschitz_grad := isLipschitzGrad_ce3Obj
        g_meas := fun t _ => stronglyMeasurable_unit (g t) t
        g_sq_integrable := fun t _ => integrable_unit (fun ω => ‖g t ω‖ ^ 2)
        unbiased := fun t ht => by
          rw [condExp_unit]
          refine Filter.Eventually.of_forall fun _ => ?_
          dsimp only
          rw [xSeq_def]
          exact detAdamGrad_eq_gradient ce3Obj α β θ ε x₁ ht
        second_moment_le := fun t ht => by
          rw [condExp_unit]
          refine Filter.Eventually.of_forall fun _ => ?_
          change ‖detAdamGrad ce3Obj α β θ ε x₁ t‖ ^ 2 ≤ (1 : ℝ) ^ 2
          rw [detAdamGrad_eq_gradient ce3Obj α β θ ε x₁ ht, one_pow]
          exact norm_gradient_ce3Obj_sq_le _ }
  · dsimp only
    have hgrad_eq : expectedUniformGradNorm (Measure.dirac ()) ce3Obj α β θ ε x₁ g T =
        Real.sin 1 := by
      rw [expectedUniformGradNorm_def]
      have hterm : ∀ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient ce3Obj (xSeq α β θ ε x₁ g t ω)‖ ∂(Measure.dirac ()) = Real.sin 1 := by
        intro t ht
        rw [integral_dirac_unit, xSeq_def]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp ht).1)
        have hx := (detAdam_spec ce3Obj α β θ ε x₁ m).2.2
        have hcyc := (ce3_detAdamState_cycle m).1
        rw [hx, gradient_ce3Obj, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        rw [hcyc]
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
          rw [h1, abs_of_pos hsin_pos]
        · have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
          rw [h1, Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num [T] : ((T : ℝ) ≠ 0)), one_mul]
    have hratio : αVal / Real.sqrt θVal = 2 * Real.sqrt 2 := by
      have h1000 : Real.sqrt (1000 : ℝ) = Real.sqrt 2 * Real.sqrt 500 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      change 2 * Real.sqrt 1000 / Real.sqrt 500 = 2 * Real.sqrt 2
      rw [h1000]
      have hne : Real.sqrt 500 ≠ 0 := by positivity
      field_simp [hne]
    have hC6_val :
        constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1 =
          2 * Real.sqrt 2 + 2 := by
      rw [constC6_def, gammaVal_def]
      have hγ0 : βVal ^ 2 / (1 - θVal / (T : ℝ)) = 0 := by simp [βVal]
      rw [hγ0]
      simp only [βVal, Real.sqrt_zero, sub_zero, one_pow, mul_one, one_mul,
        mul_zero, zero_add, Real.sqrt_one, div_one, hratio]
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hC6_lt : constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1 < 5 := by
      rw [hC6_val]; linarith
    have hC6_pos : 0 < constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1 := by
      rw [hC6_val]; positivity
    have hs1000_gt : (31 : ℝ) < Real.sqrt 1000 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlog_lt : Real.log (1 + 1 ^ 2 / (ε * 1)) < 3 / 2 := by
      have hε_gt : (25 / 36 : ℝ) < ε := by
        dsimp only [ε]; nlinarith
      have harg_lt : 1 + 1 ^ 2 / (ε * 1) < 5 / 2 := by
        have h1 : 1 / ε < 36 / 25 := by
          rw [div_lt_div_iff₀ hε_pos (by norm_num : (0 : ℝ) < 25)]; linarith
        simpa [one_pow, mul_one] using (show 1 + 1 / ε < 5 / 2 by linarith)
      have harg_pos : 0 < 1 + 1 ^ 2 / (ε * 1) := by positivity
      calc Real.log (1 + 1 ^ 2 / (ε * 1))
          ≤ (1 + 1 ^ 2 / (ε * 1)) - 1 := Real.log_le_sub_one_of_pos harg_pos
        _ < 3 / 2 := by linarith
    have hlog_nn1 : 0 ≤ Real.log (1 + 1 ^ 2 / (ε * 1)) :=
      Real.log_nonneg (by linarith [div_nonneg (sq_nonneg (1 : ℝ)) (mul_pos hε_pos zero_lt_one).le])
    have hlog_nn_cast : 0 ≤ Real.log (1 + 1 ^ 2 / (ε * (1 : ℕ))) := by
      simpa using hlog_nn1
    have hC4_le : constC4 ce3Obj x₁ 0 ≤ 2 := by
      rw [constC4_def, sub_zero]; unfold ce3Obj
      linarith [Real.neg_one_le_cos (x₁ 0)]
    have hsqrt_Gε : Real.sqrt (1 ^ 2 + ε * 1) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have hε_le : ε ≤ 1 := by dsimp only [ε]; nlinarith
      linarith
    have hC5_lt :
        constC5Literal 1 1 ε αVal βVal (constC4 ce3Obj x₁ 0)
          (constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1) θVal < 7 := by
      rw [constC5Literal_def]
      set C₆ := constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1
      have hpref : 2 * Real.sqrt (1 ^ 2 + ε * (1 : ℕ)) / (αVal * (1 - βVal)) < 3 / 62 := by
        have hnum : 2 * Real.sqrt (1 ^ 2 + ε * (1 : ℕ)) < 3 := by
          have h1 : 2 * Real.sqrt (1 ^ 2 + ε * 1) < 2 * (3 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left hsqrt_Gε zero_lt_two
          rw [show (2 : ℝ) * (3 / 2 : ℝ) = 3 by norm_num] at h1
          simpa using h1
        have hden : 62 < αVal * (1 - βVal) := by
          dsimp only [αVal, βVal]; linarith
        rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 62)]
        nlinarith [Real.sqrt_nonneg (1 ^ 2 + ε * (1 : ℕ))]
      have hbrack :
          constC4 ce3Obj x₁ 0 +
              C₆ * (1 : ℕ) * (αVal / Real.sqrt θVal) * Real.log (1 + 1 ^ 2 / (ε * (1 : ℕ))) +
              4 * C₆ * (1 : ℕ) * αVal / Real.sqrt θVal < 85 := by
        have ht2 : C₆ * (1 : ℕ) * (αVal / Real.sqrt θVal) *
            Real.log (1 + 1 ^ 2 / (ε * (1 : ℕ))) < 45 / 2 := by
          have h1 : C₆ * (αVal / Real.sqrt θVal) < 15 := by rw [hratio]; nlinarith
          simpa only [Nat.cast_one, mul_one] using
            (show C₆ * (αVal / Real.sqrt θVal) * Real.log (1 + 1 ^ 2 / (ε * 1)) < 45 / 2 by
              nlinarith)
        have ht3 : 4 * C₆ * (1 : ℕ) * αVal / Real.sqrt θVal < 60 := by
          have hEq : 4 * C₆ * (1 : ℕ) * αVal / Real.sqrt θVal =
              4 * C₆ * (αVal / Real.sqrt θVal) := by simp [mul_div_assoc]
          rw [hEq, hratio]; nlinarith
        linarith
      have hbrack_nn : 0 ≤ constC4 ce3Obj x₁ 0 +
          C₆ * (1 : ℕ) * (αVal / Real.sqrt θVal) * Real.log (1 + 1 ^ 2 / (ε * (1 : ℕ))) +
          4 * C₆ * (1 : ℕ) * αVal / Real.sqrt θVal := by
        have hC4_nn : 0 ≤ constC4 ce3Obj x₁ 0 := by
          rw [constC4_def, sub_zero]; exact ce3Obj_nonneg x₁
        have h1 : 0 ≤ C₆ * (1 : ℕ) * (αVal / Real.sqrt θVal) *
            Real.log (1 + 1 ^ 2 / (ε * (1 : ℕ))) := by positivity
        have h2 : 0 ≤ 4 * C₆ * (1 : ℕ) * αVal / Real.sqrt θVal := by positivity
        linarith
      have hmul :
          2 * Real.sqrt (1 ^ 2 + ε * (1 : ℕ)) / (αVal * (1 - βVal)) *
            (constC4 ce3Obj x₁ 0 +
              C₆ * (1 : ℕ) * (αVal / Real.sqrt θVal) * Real.log (1 + 1 ^ 2 / (ε * (1 : ℕ))) +
              4 * C₆ * (1 : ℕ) * αVal / Real.sqrt θVal) < (3 / 62) * 85 :=
        mul_lt_mul'' hpref hbrack
          (div_nonneg (by positivity) (by dsimp only [αVal, βVal]; positivity)) hbrack_nn
      linarith
    have hC5_nn :
        0 ≤ constC5Literal 1 1 ε αVal βVal (constC4 ce3Obj x₁ 0)
          (constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1) θVal := by
      rw [constC5Literal_def]
      have hC4_nn : 0 ≤ constC4 ce3Obj x₁ 0 := by
        rw [constC4_def, sub_zero]; exact ce3Obj_nonneg x₁
      have hpref_nn : 0 ≤ 2 * Real.sqrt (1 ^ 2 + ε * (1 : ℕ)) / (αVal * (1 - βVal)) :=
        div_nonneg (by positivity) (by dsimp only [αVal, βVal]; positivity)
      have ht2_nn : 0 ≤ constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1 *
          (1 : ℕ) * (αVal / Real.sqrt θVal) * Real.log (1 + 1 ^ 2 / (ε * (1 : ℕ))) := by
        positivity
      have ht3_nn : 0 ≤ 4 * constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1 *
          (1 : ℕ) * αVal / Real.sqrt θVal := by positivity
      exact mul_nonneg hpref_nn (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · have hpow : εTarget ^ (-4 : ℝ) = 16 := by
        dsimp only [εTarget]
        rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        norm_num
      rw [hpow]
      have hsq : constC5Literal 1 1 ε αVal βVal (constC4 ce3Obj x₁ 0)
          (constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1) θVal ^ 2 < 49 := by
        nlinarith
      have hT_eq : (T : ℝ) = 1000 := by norm_num [T]
      nlinarith
    · rw [hgrad_eq]
      have hdiv_lt :
          constC5Literal 1 1 ε αVal βVal (constC4 ce3Obj x₁ 0)
            (constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1) θVal /
            Real.sqrt (T : ℝ) < (5 / 6 : ℝ) ^ 2 := by
        have hT_eq : (T : ℝ) = 1000 := by norm_num [T]
        rw [hT_eq, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1000))]
        nlinarith
      calc Real.sqrt (constC5Literal 1 1 ε αVal βVal (constC4 ce3Obj x₁ 0)
              (constC6 αVal θVal 1 βVal (gammaVal βVal (1 - θVal / (T : ℝ))) 1) θVal /
              Real.sqrt (T : ℝ))
          < Real.sqrt ((5 / 6 : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (div_nonneg hC5_nn (Real.sqrt_nonneg _)) hdiv_lt
        _ = 5 / 6 := Real.sqrt_sq (by norm_num)
        _ < Real.sin 1 := hsin_gt
    · rw [hgrad_eq]; dsimp only [εTarget]; linarith

end

end

end Papers.arxiv_2101_05471
