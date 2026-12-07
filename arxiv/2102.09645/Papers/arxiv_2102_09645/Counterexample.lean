/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Dubois-Taine, Sharan Vaswani, Reza
   Babanezhad, Mark Schmidt, Simon Lacoste-Julien, "SVRG Meets AdaGrad: Painless Variance
   Reduction", arXiv:2102.09645 (v2), https://arxiv.org/abs/2102.09645. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09645.Defs

/-!
# Counterexample for SVRG with Armijo Line Search

Formalization of `alg:SVRG-Armijo` (`SVRG-Inner-Armijo`) and `prop:line-search-counterexample`
from Appendix K (`Proofs-Counterexample.tex`) and Section 2 (`Problem-Setup.tex`) of
*SVRG Meets AdaGrad: Painless Variance Reduction* (`arXiv:2102.09645v2`).

## Main declarations

* `Papers.arxiv_2102_09645.svrgArmijoCondition`,
  `Papers.arxiv_2102_09645.svrgArmijoLargestStep`: component Armijo decrease condition
  and maximal feasible step size `η ≤ ηMax` via `sSup`.
* `Papers.arxiv_2102_09645.svrgArmijoStep_satisfies_iff`: exact greatest-element
  characterization of `svrgArmijoLargestStep` for continuous objectives.
* `Papers.arxiv_2102_09645.svrgArmijoInnerStep`,
  `Papers.arxiv_2102_09645.svrgArmijoInner`,
  `Papers.arxiv_2102_09645.svrgArmijoOuter`: `SVRG-Inner-Armijo` (`alg:SVRG-Armijo`).
* `Papers.arxiv_2102_09645.prop_line_search_counterexample`: 1-dimensional convex smooth
  finite-sum counterexample showing `|xNext 0| ≥ |x 0|` whenever `0 < |x 0| ≤ min (1 / c) 1`.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2102_09645

/-! ### SVRG with Inner Armijo Line Search (`alg:SVRG-Armijo`) -/

/-- Component Armijo line-search sufficient-decrease condition
`φ (x - η • gVec) ≤ φ x - c * η * ‖gVec‖ ^ 2`. -/
def svrgArmijoCondition {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) (η : ℝ) : Prop :=
  φ (x - η • gVec) ≤ φ x - c * η * ‖gVec‖ ^ 2

/-- Defining formula for `svrgArmijoCondition`. -/
theorem svrgArmijoCondition_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    svrgArmijoCondition φ c x gVec η =
      (φ (x - η • gVec) ≤ φ x - c * η * ‖gVec‖ ^ 2) := by rfl

/-- Characterization of `svrgArmijoCondition`. -/
@[simp, grind =]
theorem svrgArmijoCondition_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    {x gVec : EuclideanSpace ℝ (Fin d)} {η : ℝ} :
    svrgArmijoCondition φ c x gVec η ↔
      φ (x - η • gVec) ≤ φ x - c * η * ‖gVec‖ ^ 2 := by
  rw [svrgArmijoCondition_def]

/-- Step size `0` always satisfies the Armijo condition. -/
theorem svrgArmijoCondition_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) :
    svrgArmijoCondition φ c x gVec 0 := by
  simp

/-- Greatest step size `η ∈ [0, ηMax]` satisfying `svrgArmijoCondition φ c x gVec η`. -/
def svrgArmijoLargestStep {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ηMax c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {η : ℝ | 0 ≤ η ∧ η ≤ ηMax ∧ svrgArmijoCondition φ c x gVec η}

/-- Defining formula for `svrgArmijoLargestStep`. -/
theorem svrgArmijoLargestStep_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ηMax c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) :
    svrgArmijoLargestStep φ ηMax c x gVec =
      sSup {η : ℝ | 0 ≤ η ∧ η ≤ ηMax ∧ svrgArmijoCondition φ c x gVec η} := by rfl

/-- Expanded `sSup` characterization of `svrgArmijoLargestStep`. -/
theorem svrgArmijoLargestStep_eq_sSup {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ηMax c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) :
    svrgArmijoLargestStep φ ηMax c x gVec =
      sSup {η : ℝ | 0 ≤ η ∧ η ≤ ηMax ∧ φ (x - η • gVec) ≤ φ x - c * η * ‖gVec‖ ^ 2} := by
  simp only [svrgArmijoLargestStep_def, svrgArmijoCondition_iff]

/-- Nonnegativity of `svrgArmijoLargestStep` when `0 ≤ ηMax`. -/
theorem svrgArmijoLargestStep_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ηMax : ℝ} (hηMax : 0 ≤ ηMax) (c : ℝ) (x gVec : EuclideanSpace ℝ (Fin d)) :
    0 ≤ svrgArmijoLargestStep φ ηMax c x gVec := by
  rw [svrgArmijoLargestStep_def]
  exact le_csSup ⟨ηMax, fun _ h ↦ h.2.1⟩ ⟨le_rfl, hηMax, svrgArmijoCondition_zero φ c x gVec⟩

/-- Upper bound `svrgArmijoLargestStep ≤ ηMax` when `0 ≤ ηMax`. -/
theorem svrgArmijoLargestStep_le_max {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ηMax : ℝ} (hηMax : 0 ≤ ηMax) (c : ℝ) (x gVec : EuclideanSpace ℝ (Fin d)) :
    svrgArmijoLargestStep φ ηMax c x gVec ≤ ηMax := by
  rw [svrgArmijoLargestStep_def]
  exact csSup_le ⟨0, le_rfl, hηMax, svrgArmijoCondition_zero φ c x gVec⟩ fun _ h ↦ h.2.1

/-- Any feasible step `η ∈ [0, ηMax]` satisfies `η ≤ svrgArmijoLargestStep φ ηMax c x gVec`. -/
theorem le_svrgArmijoLargestStep {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ηMax c η : ℝ}
    {x gVec : EuclideanSpace ℝ (Fin d)} (h0 : 0 ≤ η) (hmax : η ≤ ηMax)
    (hcond : svrgArmijoCondition φ c x gVec η) :
    η ≤ svrgArmijoLargestStep φ ηMax c x gVec := by
  rw [svrgArmijoLargestStep_def]
  exact le_csSup ⟨ηMax, fun _ h ↦ h.2.1⟩ ⟨h0, hmax, hcond⟩

/-- For continuous `φ` and `0 ≤ ηMax`, `svrgArmijoLargestStep` itself satisfies the Armijo
condition. -/
theorem svrgArmijoLargestStep_condition {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) {ηMax : ℝ} (hηMax : 0 ≤ ηMax) (c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) :
    svrgArmijoCondition φ c x gVec (svrgArmijoLargestStep φ ηMax c x gVec) := by
  rw [svrgArmijoLargestStep_def]
  let S : Set ℝ := {η : ℝ | 0 ≤ η ∧ η ≤ ηMax ∧ svrgArmijoCondition φ c x gVec η}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {η : ℝ | 0 ≤ η} := isClosed_Ici
    have h2 : IsClosed {η : ℝ | η ≤ ηMax} := isClosed_Iic
    have h3 : IsClosed {η : ℝ | svrgArmijoCondition φ c x gVec η} := by
      simp only [svrgArmijoCondition_iff]
      refine isClosed_le ?_ ?_
      · exact hφ.comp (continuous_const.sub (continuous_id.smul continuous_const))
      · exact continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
    change IsClosed ({η : ℝ | 0 ≤ η} ∩ ({η : ℝ | η ≤ ηMax} ∩
      {η : ℝ | svrgArmijoCondition φ c x gVec η}))
    exact h1.inter (h2.inter h3)
  have hS_ne : S.Nonempty := ⟨0, le_rfl, hηMax, svrgArmijoCondition_zero φ c x gVec⟩
  have hS_bdd : BddAbove S := ⟨ηMax, fun _ h ↦ h.2.1⟩
  exact (hS_closed.csSup_mem hS_ne hS_bdd).2.2

/-- Exact greatest-element characterization of `svrgArmijoLargestStep` for continuous `φ`. -/
theorem svrgArmijoLargestStep_isGreatest {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) {ηMax : ℝ} (hηMax : 0 ≤ ηMax) (c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) :
    IsGreatest {η : ℝ | 0 ≤ η ∧ η ≤ ηMax ∧ svrgArmijoCondition φ c x gVec η}
      (svrgArmijoLargestStep φ ηMax c x gVec) :=
  ⟨⟨svrgArmijoLargestStep_nonneg φ hηMax c x gVec,
    svrgArmijoLargestStep_le_max φ hηMax c x gVec,
    svrgArmijoLargestStep_condition hφ hηMax c x gVec⟩,
    fun _ h ↦ le_svrgArmijoLargestStep h.1 h.2.1 h.2.2⟩

/-- Equality characterization of `svrgArmijoLargestStep` as the unique greatest feasible step
in `[0, ηMax]` when `φ` is continuous and `0 ≤ ηMax`. -/
theorem svrgArmijoStep_satisfies_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) {ηMax : ℝ} (hηMax : 0 ≤ ηMax) (c : ℝ)
    (x gVec : EuclideanSpace ℝ (Fin d)) {η : ℝ} :
    svrgArmijoLargestStep φ ηMax c x gVec = η ↔
      (0 ≤ η ∧ η ≤ ηMax ∧ svrgArmijoCondition φ c x gVec η) ∧
        ∀ η', 0 ≤ η' → η' ≤ ηMax → svrgArmijoCondition φ c x gVec η' → η' ≤ η := by
  constructor
  · rintro rfl
    have hg := svrgArmijoLargestStep_isGreatest hφ hηMax c x gVec
    exact ⟨hg.1, fun η' h0 hmax hcond ↦ hg.2 ⟨h0, hmax, hcond⟩⟩
  · rintro ⟨⟨h0, hmax, hcond⟩, hle⟩
    refine le_antisymm ?_ (le_svrgArmijoLargestStep h0 hmax hcond)
    rw [svrgArmijoLargestStep_def]
    exact csSup_le ⟨0, le_rfl, hηMax, svrgArmijoCondition_zero φ c x gVec⟩
      fun η' h ↦ hle η' h.1 h.2.1 h.2.2

/-- Explicit formula for `svrgArmijoLargestStep` whenever a feasible maximum exists. -/
theorem svrgArmijoLargestStep_eq_of_max {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ηMax c η : ℝ} {x gVec : EuclideanSpace ℝ (Fin d)} (h0 : 0 ≤ η) (hmax : η ≤ ηMax)
    (hcond : svrgArmijoCondition φ c x gVec η)
    (hle : ∀ η', 0 ≤ η' → η' ≤ ηMax → svrgArmijoCondition φ c x gVec η' → η' ≤ η) :
    svrgArmijoLargestStep φ ηMax c x gVec = η := by
  refine le_antisymm ?_ (le_svrgArmijoLargestStep h0 hmax hcond)
  rw [svrgArmijoLargestStep_def]
  exact csSup_le ⟨η, h0, hmax, hcond⟩ fun η' h ↦ hle η' h.1 h.2.1 h.2.2

/-- Single inner-loop update of `SVRG-Inner-Armijo` (`alg:SVRG-Armijo`): computes
`g_t = svrgGrad g w x i` and updates `x ↦ x - η_t • g_t` using the largest Armijo step
`η_t ≤ ηMax` on component `f i`. -/
def svrgArmijoInnerStep {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ηMax c : ℝ) (w x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  let gVec := svrgGrad g w x i
  x - svrgArmijoLargestStep (f i) ηMax c x gVec • gVec

/-- Defining formula for `svrgArmijoInnerStep`. -/
theorem svrgArmijoInnerStep_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ηMax c : ℝ) (w x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    svrgArmijoInnerStep f g ηMax c w x i =
      x - svrgArmijoLargestStep (f i) ηMax c x (svrgGrad g w x i) •
        svrgGrad g w x i := by rfl

/-- Inner-loop iterate sequence `x^k_0, x^k_1, ..., x^k_m` of `SVRG-Inner-Armijo`
(`alg:SVRG-Armijo`), initialized at `x^k_0 = w`. -/
def svrgArmijoInner {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ηMax c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w
  | t + 1 =>
    let x := svrgArmijoInner f g ηMax c w ω t
    if h : t < m then svrgArmijoInnerStep f g ηMax c w x (ω ⟨t, h⟩) else x

/-- Initial inner iterate equals the snapshot `w`. -/
@[simp]
theorem svrgArmijoInner_zero {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ηMax c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    svrgArmijoInner f g ηMax c w ω 0 = w := by rfl

/-- Recursive inner-step identity for `svrgArmijoInner` when `t < m`. -/
theorem svrgArmijoInner_succ_of_lt {d n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ηMax c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) {t : ℕ} (ht : t < m) :
    svrgArmijoInner f g ηMax c w ω (t + 1) =
      svrgArmijoInnerStep f g ηMax c w (svrgArmijoInner f g ηMax c w ω t) (ω ⟨t, ht⟩) := by
  rw [svrgArmijoInner]; exact dite_eq_left ht

/-- Outer-loop snapshot sequence `w^0, w^1, ..., w^K` of `SVRG-Inner-Armijo`
(`alg:SVRG-Armijo`), setting `w^{k+1} = x^k_m`. -/
def svrgArmijoOuter {d n K m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ηMax c : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | k + 1 =>
    let wk := svrgArmijoOuter f g ηMax c w₀ ω k
    if h : k < K then svrgArmijoInner f g ηMax c wk (ω ⟨k, h⟩) m else wk

/-- Initial outer snapshot equals `w₀`. -/
@[simp]
theorem svrgArmijoOuter_zero {d n K m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ηMax c : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n) :
    svrgArmijoOuter f g ηMax c w₀ ω 0 = w₀ := by rfl

/-- Recursive outer-step identity for `svrgArmijoOuter` when `k < K`. -/
theorem svrgArmijoOuter_succ_of_lt {d n K m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ηMax c : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n)
    {k : ℕ} (hk : k < K) :
    svrgArmijoOuter f g ηMax c w₀ ω (k + 1) =
      svrgArmijoInner f g ηMax c (svrgArmijoOuter f g ηMax c w₀ ω k) (ω ⟨k, hk⟩) m := by
  rw [svrgArmijoOuter]; exact dite_eq_left hk

/-! ### 1-Dimensional Counterexample (`prop:line-search-counterexample`) -/

private def ceShift (i : Fin 2) : ℝ :=
  if i.1 = 0 then -1 else 1

private def ceComp (a : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a * (x 0 + ceShift i) ^ 2

private def ceGrad (a : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * (x 0 + ceShift i))

private lemma ce_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma ce_norm_sq_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [ce_norm_eq_abs, sq_abs]

private lemma ce_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫ = u 0 * v 0 := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

private lemma ce_finiteSumObj (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.finiteSumObj (ceComp a) x = a * (x 0 ^ 2 + 1) := by
  simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, ceComp, ceShift]
  norm_num
  ring

private lemma ce_convexOn (a : ℝ) (ha : 0 ≤ a) (i : Fin 2) :
    ConvexOn ℝ univ (ceComp a i) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [ceComp, smul_eq_mul]
  change a * (u * x 0 + v * y 0 + ceShift i) ^ 2 ≤
    u * (a * (x 0 + ceShift i) ^ 2) + v * (a * (y 0 + ceShift i) ^ 2)
  have hid : u * (a * (x 0 + ceShift i) ^ 2) + v * (a * (y 0 + ceShift i) ^ 2) -
      a * (u * x 0 + v * y 0 + ceShift i) ^ 2 = a * u * v * (x 0 - y 0) ^ 2 := by
    rw [show u = 1 - v by linarith]
    ring
  linarith [show 0 ≤ a * u * v * (x 0 - y 0) ^ 2 by positivity]

private lemma ce_hasLipschitzGrad (a : ℝ) (ha : 0 ≤ a) (i : Fin 2) :
    TauCeti.HasLipschitzGrad (2 * a) (ceComp a i) (ceGrad a i) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_iff_tendsto]
    have hnorm_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ |a| * ‖y - x‖)
        (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ |a| * ‖y - x‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      simpa using (hc.tendsto x)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
      (fun y ↦ by positivity) (fun y ↦ ?_)
    have hrem : ceComp a i y - ceComp a i x - (innerSL ℝ (ceGrad a i x)) (y - x) =
        a * (y 0 - x 0) ^ 2 := by
      simp only [ceComp, ceGrad, innerSL_apply_apply, ce_inner_eq, PiLp.sub_apply]
      change a * (y 0 + ceShift i) ^ 2 - a * (x 0 + ceShift i) ^ 2 -
        (2 * a * (x 0 + ceShift i)) * (y 0 - x 0) = a * (y 0 - x 0) ^ 2
      ring
    rw [hrem, Real.norm_eq_abs, abs_mul, abs_sq,
      show y.ofLp 0 - x.ofLp 0 = (y - x) 0 from rfl, ← ce_norm_sq_eq (y - x)]
    by_cases hyx : ‖y - x‖ = 0
    · simp [hyx]
    · have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyx)
      have heq : ‖y - x‖⁻¹ * (|a| * ‖y - x‖ ^ 2) = |a| * ‖y - x‖ := calc
        ‖y - x‖⁻¹ * (|a| * ‖y - x‖ ^ 2) = |a| * (‖y - x‖⁻¹ * ‖y - x‖ * ‖y - x‖) := by ring
        _ = |a| * ‖y - x‖ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
      exact heq.le
  · rw [ce_norm_eq_abs, ce_norm_eq_abs]
    have hsub : (ceGrad a i x - ceGrad a i y) 0 = (2 * a) * (x 0 - y 0) := by
      simp only [ceGrad, PiLp.sub_apply]
      change 2 * a * (x 0 + ceShift i) - 2 * a * (y 0 + ceShift i) = 2 * a * (x 0 - y 0)
      ring
    rw [hsub, abs_mul, abs_of_nonneg (by positivity),
      show (x - y).ofLp 0 = x.ofLp 0 - y.ofLp 0 from rfl]

private lemma ce_isMinOn (a : ℝ) (ha : 0 ≤ a) :
    IsMinOn (TauCeti.finiteSumObj (ceComp a)) univ 0 := fun x _ ↦ by
  change TauCeti.finiteSumObj (ceComp a) 0 ≤ TauCeti.finiteSumObj (ceComp a) x
  rw [ce_finiteSumObj, ce_finiteSumObj]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    mul_one]
  nlinarith [sq_nonneg (x 0)]

private lemma ce_svrgGrad (a : ℝ) (w x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    svrgGrad (ceGrad a) w x i = WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0) := by
  ext j
  fin_cases j
  simp only [svrgGrad_eq, TauCeti.finiteSumGrad_def, Fin.sum_univ_two, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceGrad, ceShift]
  fin_cases i <;> norm_num <;> ring

private lemma ce_armijo_diff (a c η u s : ℝ) :
    a * ((1 - 2 * a * η) * u + s) ^ 2 - (a * (u + s) ^ 2 - c * η * (2 * a * u) ^ 2) =
      4 * a ^ 2 * η * (a * u ^ 2 * η - ((1 - c) * u ^ 2 + s * u)) := by
  ring

private lemma ce_armijo_condition_iff (a c η : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    svrgArmijoCondition (ceComp a i) c x (svrgGrad (ceGrad a) w x i) η ↔
      4 * a ^ 2 * η * (a * x 0 ^ 2 * η - ((1 - c) * x 0 ^ 2 + ceShift i * x 0)) ≤ 0 := by
  rw [svrgArmijoCondition_iff, ce_svrgGrad, ce_norm_sq_eq]
  have h1 : (x - η • WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0)) 0 =
      (1 - 2 * a * η) * x 0 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change x 0 - η * (2 * a * x 0) = (1 - 2 * a * η) * x 0
    ring
  have h2 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a * x 0) : EuclideanSpace ℝ (Fin 1)) 0 =
      2 * a * x 0 := rfl
  rw [ceComp, ceComp, h1, h2, ← sub_nonpos, ce_armijo_diff]

private lemma ce_step_abs_ge (a c ηMax : ℝ) (ha : 0 < a) (hc : 0 < c) (hηMax : 0 < ηMax)
    (haMax : 1 / a ≤ ηMax) (w x : EuclideanSpace ℝ (Fin 1)) (hpos : 0 < |x 0|)
    (hle : |x 0| ≤ min (1 / c) 1) (i : Fin 2) :
    |x 0| ≤ |svrgArmijoInnerStep (ceComp a) (ceGrad a) ηMax c w x i 0| := by
  have hx1 : |x 0| ≤ 1 := hle.trans (min_le_right _ _)
  have hxc : |x 0| ≤ 1 / c := hle.trans (min_le_left _ _)
  have hc_abs : c * |x 0| ≤ 1 := (le_div_iff₀' hc).1 hxc
  have hx_sq : 0 < x 0 ^ 2 := sq_pos_iff.2 (abs_pos.1 hpos)
  have hs_abs : |ceShift i| = 1 := by fin_cases i <;> norm_num [ceShift]
  have hcoord : ∀ η : ℝ,
      (x - η • svrgGrad (ceGrad a) w x i) 0 = (1 - 2 * a * η) * x 0 := fun η ↦ by
    rw [ce_svrgGrad]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change x 0 - η * (2 * a * x 0) = (1 - 2 * a * η) * x 0
    ring
  rw [svrgArmijoInnerStep_def, hcoord]
  by_cases hneg : ceShift i * x 0 < 0
  · have hsu : ceShift i * x 0 = -|x 0| := by
      have hprod : |ceShift i * x 0| = |x 0| := by rw [abs_mul, hs_abs, one_mul]
      rw [← hprod, abs_of_neg hneg, neg_neg]
    have hlin_neg : (1 - c) * x 0 ^ 2 + ceShift i * x 0 < 0 := by
      rw [hsu, ← sq_abs (x 0)]
      nlinarith [mul_pos hc hpos]
    have hη_zero : svrgArmijoLargestStep (ceComp a i) ηMax c x
        (svrgGrad (ceGrad a) w x i) = 0 := by
      refine svrgArmijoLargestStep_eq_of_max le_rfl hηMax.le
        (svrgArmijoCondition_zero _ _ _ _) fun η' h0' _ hcond' ↦ ?_
      by_contra! hpos'
      rw [ce_armijo_condition_iff] at hcond'
      have hfactor : 0 < 4 * a ^ 2 * η' := by positivity
      have hquad : 0 < a * x 0 ^ 2 * η' - ((1 - c) * x 0 ^ 2 + ceShift i * x 0) := by
        have hpos_term : 0 < a * x 0 ^ 2 * η' := by positivity
        linarith
      linarith [mul_pos hfactor hquad]
    rw [hη_zero]
    simp
  · have hge0 : 0 ≤ ceShift i * x 0 := not_lt.1 hneg
    have hsu : ceShift i * x 0 = |x 0| := by
      have hprod : |ceShift i * x 0| = |x 0| := by rw [abs_mul, hs_abs, one_mul]
      rw [← hprod, abs_of_nonneg hge0]
    have hcond_inv : svrgArmijoCondition (ceComp a i) c x (svrgGrad (ceGrad a) w x i)
        (1 / a) := by
      rw [ce_armijo_condition_iff]
      have hid : 4 * a ^ 2 * (1 / a) * (a * x 0 ^ 2 * (1 / a) -
          ((1 - c) * x 0 ^ 2 + ceShift i * x 0)) =
          4 * a * (c * |x 0| ^ 2 - |x 0|) := by
        rw [hsu, sq_abs]
        field_simp [ha.ne']
        ring
      rw [hid]
      have hle0 : c * |x 0| ^ 2 - |x 0| ≤ 0 := by
        calc
          c * |x 0| ^ 2 - |x 0| = |x 0| * (c * |x 0| - 1) := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
    have hη_ge : 1 / a ≤ svrgArmijoLargestStep (ceComp a i) ηMax c x
        (svrgGrad (ceGrad a) w x i) :=
      le_svrgArmijoLargestStep (by positivity) haMax hcond_inv
    have hcoef_le : 1 - 2 * a * svrgArmijoLargestStep (ceComp a i) ηMax c x
        (svrgGrad (ceGrad a) w x i) ≤ -1 := by
      have hmul : 2 * a * (1 / a) ≤ 2 * a * svrgArmijoLargestStep (ceComp a i) ηMax c x
          (svrgGrad (ceGrad a) w x i) :=
        mul_le_mul_of_nonneg_left hη_ge (by positivity)
      rw [show 2 * a * (1 / a) = 2 by field_simp [ha.ne']] at hmul
      linarith
    have hcoef_abs : 1 ≤ |1 - 2 * a * svrgArmijoLargestStep (ceComp a i) ηMax c x
        (svrgGrad (ceGrad a) w x i)| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hcoef_abs

/-- **Proposition `prop:line-search-counterexample`** (`Problem-Setup.tex:20-26`,
`Proofs-Counterexample.tex:23-25`): for every `c > 0` and `ηMax > 0`, there exists a
1-dimensional convex `Lmax`-smooth finite-sum objective `f = (f_0 + f_1) / 2` with unique
global minimizer `x^* = 0` such that for any snapshot `w`, any iterate `x` satisfying
`0 < |x 0| ≤ min (1 / c) 1`, and either component `i ∈ {0, 1}`, the `SVRG-Inner-Armijo`
update `xNext` satisfies `|xNext 0| ≥ |x 0|` (equivalently `‖xNext - 0‖ ≥ ‖x - 0‖`). -/
theorem prop_line_search_counterexample {c ηMax : ℝ} (hc : 0 < c) (hηMax : 0 < ηMax) :
    ∃ (a : ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      0 < a ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 * a) (f i) (g i)) ∧
      ConvexOn ℝ univ (TauCeti.finiteSumObj f) ∧
      TauCeti.HasLipschitzGrad (2 * a) (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      ∀ (w x : EuclideanSpace ℝ (Fin 1)), 0 < |x 0| → |x 0| ≤ min (1 / c) 1 →
        ∀ i : Fin 2,
          let xNext := svrgArmijoInnerStep f g ηMax c w x i
          |x 0| ≤ |xNext 0| ∧ ‖x - 0‖ ≤ ‖xNext - 0‖ := by
  let a : ℝ := 1 / ηMax
  have ha : 0 < a := one_div_pos.2 hηMax
  have haMax : 1 / a ≤ ηMax := by simp [a]
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (ceComp a i) := ce_convexOn a ha.le
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 * a) (ceComp a i) (ceGrad a i) :=
    ce_hasLipschitzGrad a ha.le
  refine ⟨a, ceComp a, ceGrad a, ha, hconv, hsmooth, TauCeti.convexOn_finiteSumObj hconv,
    TauCeti.hasLipschitzGrad_finiteSumObj (by norm_num) hsmooth, ce_isMinOn a ha.le,
    fun w x hpos hle i ↦ ?_⟩
  have hstep := ce_step_abs_ge a c ηMax ha hc hηMax haMax w x hpos hle i
  refine ⟨hstep, ?_⟩
  simpa only [sub_zero, ce_norm_eq_abs] using hstep

/-- Closed-ball variant of `prop_line_search_counterexample` including `x = 0`
(`Problem-Setup.tex:25`). -/
theorem prop_line_search_counterexample_of_le {c ηMax : ℝ} (hc : 0 < c) (hηMax : 0 < ηMax) :
    ∃ (a : ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      0 < a ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 * a) (f i) (g i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      ∀ (w x : EuclideanSpace ℝ (Fin 1)), |x 0| ≤ min (1 / c) 1 →
        ∀ i : Fin 2,
          let xNext := svrgArmijoInnerStep f g ηMax c w x i
          |x 0| ≤ |xNext 0| ∧ ‖x - 0‖ ≤ ‖xNext - 0‖ := by
  obtain ⟨a, f, g, ha, hconv, hsmooth, _, _, hmin, hmain⟩ :=
    prop_line_search_counterexample hc hηMax
  refine ⟨a, f, g, ha, hconv, hsmooth, hmin, fun w x hle i ↦ ?_⟩
  by_cases hpos : 0 < |x 0|
  · exact hmain w x hpos hle i
  · have hx0 : |x 0| = 0 := le_antisymm (not_lt.1 hpos) (abs_nonneg _)
    simp only [sub_zero, ce_norm_eq_abs, hx0]
    exact ⟨abs_nonneg _, abs_nonneg _⟩

/-- Trajectory formulation of `prop_line_search_counterexample` along `alg:SVRG-Armijo`
(`svrgArmijoOuter` / `svrgArmijoInner`). -/
theorem prop_line_search_counterexample_trajectory {c ηMax : ℝ} (hc : 0 < c)
    (hηMax : 0 < ηMax) :
    ∃ (a : ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      0 < a ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 * a) (f i) (g i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      ∀ {K m : ℕ} (w₀ : EuclideanSpace ℝ (Fin 1)) (ω : Fin K → Fin m → Fin 2)
        {k t : ℕ} (hk : k < K), t < m →
        let wk := svrgArmijoOuter f g ηMax c w₀ ω k
        let xt := svrgArmijoInner f g ηMax c wk (ω ⟨k, hk⟩) t
        let xNext := svrgArmijoInner f g ηMax c wk (ω ⟨k, hk⟩) (t + 1)
        0 < |xt 0| → |xt 0| ≤ min (1 / c) 1 → |xt 0| ≤ |xNext 0| := by
  obtain ⟨a, f, g, ha, hconv, hsmooth, _, _, hmin, hmain⟩ :=
    prop_line_search_counterexample hc hηMax
  refine ⟨a, f, g, ha, hconv, hsmooth, hmin, ?_⟩
  intro K m w₀ ω k t hk ht wk xt xNext hpos hle
  change 0 < |xt 0| at hpos
  change |xt 0| ≤ min (1 / c) 1 at hle
  change |xt 0| ≤ |svrgArmijoInner f g ηMax c wk (ω ⟨k, hk⟩) (t + 1) 0|
  rw [svrgArmijoInner_succ_of_lt (ht := ht)]
  exact (hmain wk xt hpos hle (ω ⟨k, hk⟩ ⟨t, ht⟩)).1

end Papers.arxiv_2102_09645
