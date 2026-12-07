module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_04746.TimeDiscrete
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Time-Discrete Population-Level Model: Well-Posedness and Residual Identity

This module formalizes Section 3.3 (linearized and nonlinear step solvability, residual-error
identity, uniqueness, and multi-step well-posedness) and the Section 3.2 positive-cone erratum
witness of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth,
*Modeling the process of speciation using a multi-scale framework including error estimates*
(`arXiv:2102.04746v2`), under standard Lean axioms. The underlying time grid, Sobolev spaces,
coefficient packages, energy inner product, dual norm, and `unitCube3D` domain are defined in
`Papers/arxiv-2102.04746/TimeDiscrete.lean`.

## Main declarations

- `energyOpNorm`, `energyOpNorm_def`, `energyOpNorm_nonneg`, `energyDualNorm_apply_le`,
  `abs_apply_apply_le_energyOpNorm`: energy operator norm on $H_0^1(\Omega) \to H^{-1}(\Omega)$.
- `l1Norm`, `NonlinearAssum`, `l2PairingFunctional`, `rhsFunctional`,
  `IsWeakTimeDiscreteStepSol`, `IsWeakTimeDiscreteIC`: nonlinear operator hypotheses, right-hand
  side functional, and weak step/initial-condition predicates.
- `linBilinForm`, `linStepSol`, `existsUnique_linStepSol`, `energyNorm_linStepSol_le`: linearized
  Lax–Milgram problem (`\label{WPlin}`).
- `nonlinearFixedPointMap`, `energyBall`, `exists_isWeakTimeDiscreteStepSol`: frozen-nonlinearity
  Schauder fixed-point existence (`\label{WPnonlin}`).
- `residualFunctional`, `errorSemiMetric`, `residual_error_identity`: residual operator,
  semi-metric, and Lemma 3.5 residual-error identity (`\label{lem:edist}`, `\label{res_error}`).
- `isWeakTimeDiscreteStepSol_unique`, `existsUnique_isWeakTimeDiscreteStepSol`,
  `existsUnique_timeDiscreteSequence`: step uniqueness and multi-step sequence well-posedness
  (`\label{WPuniqueness}`, `\label{thm:wellposed}`).
- `benchmarkStepCoeff3D`, `benchmarkNonlinearAssum3D`,
  `eq_zero_of_mem_H01Nonneg_of_neg_mem_H01Nonneg`, `exists_ne_zero_mem_H01Nonneg`,
  `erratum_cone_not_subspace_and_riesz_maximizer_outside_cone_unitCube3D`: benchmark $d = 3$
  witnesses and Section 3.2 positive-cone counterexample on `unitCube3D`.

## Source correspondence

- Section 3.2 (`\label{assum:analysis}`, `\label{weak1}`, `\label{weakIC}`): `NonlinearAssum`,
  `rhsFunctional`, `IsWeakTimeDiscreteStepSol`, `IsWeakTimeDiscreteIC`.
- Section 3.3 (`\label{thm:wellposed}`, `\label{WPlin}`, `\label{WPnonlin}`, `\label{lem:edist}`,
  `\label{res_error}`, `\label{WPuniqueness}`): `existsUnique_linStepSol`,
  `exists_isWeakTimeDiscreteStepSol`, `residualFunctional`, `errorSemiMetric`,
  `residual_error_identity`, `isWeakTimeDiscreteStepSol_unique`,
  `existsUnique_isWeakTimeDiscreteStepSol`, `existsUnique_timeDiscreteSequence`.

## Formalization notes

- In Section 3.2 (line 252 of `arXiv:2102.04746v2`), the text writes
  $X_k := (H_{0,+}^1(\Omega), (\cdot,\cdot)_k)$ while applying Hilbert-space duality, the
  Lax–Milgram theorem, and Riesz representation (`\label{defdualnorm}`, `\label{dualprob}`) on
  $X_k$. Since $H_{0,+}^1(\Omega)$ is a proper convex cone and not a vector space, differences
  $n^k - \psi$ and Riesz maximizers exit $H_{0,+}^1(\Omega)$ (proved in
  `erratum_cone_not_subspace_and_riesz_maximizer_outside_cone_unitCube3D`). Defining $X_k$ on the
  full space $H_0^1(\Omega)$ (`Papers/arxiv-2102.04746/TimeDiscrete.lean`) makes all Section 3
  results hold.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient
variable {d : ℕ} {Ω : Opens (Euc d)}
/-- Operator norm from the step-$k$ energy space into its dual space. -/
def energyOpNorm (c : StepCoeff d Ω) (Ξ : H01 d Ω →L[ℝ] HMinus1 d Ω) : ℝ := sSup {r : ℝ | ∃ v : H01
    d Ω, energyNorm c v ≤ 1 ∧ r = energyDualNorm c (Ξ v)}
/-- Definitional unfolding of `energyOpNorm`. -/
lemma energyOpNorm_def (c : StepCoeff d Ω) (Ξ : H01 d Ω →L[ℝ] HMinus1 d Ω) : energyOpNorm c Ξ =
    sSup {r : ℝ | ∃ v : H01 d Ω, energyNorm c v ≤ 1 ∧ r = energyDualNorm c (Ξ v)} := by rfl
/-- Uniform upper bound for `energyDualNorm (Ξ v)` on the energy unit ball. -/
lemma bddAbove_energyOpNorm_set (c : StepCoeff d Ω) (Ξ : H01 d Ω →L[ℝ] HMinus1 d Ω) : BddAbove {r :
    ℝ | ∃ v : H01 d Ω, energyNorm c v ≤ 1 ∧ r = energyDualNorm c (Ξ v)} := by
  let C_inv := 1 / Real.sqrt (min c.γ (c.τ * c.G))
  let C_top := Real.sqrt (1 + c.τ * c.R_max + c.τ * c.G_max)
  refine ⟨C_top * ‖energyRieszRep c‖ * ‖Ξ‖ * C_inv, ?_⟩
  rintro r ⟨v, hv, rfl⟩; rw [energyDualNorm_eq_energyNorm_rieszRep]
  have h1 := energyNorm_le_sqrt_mul_norm c (energyRieszRep c (Ξ v))
  have h2 := (energyRieszRep c).le_opNorm (Ξ v); have h3 := Ξ.le_opNorm v
  have h4 : ‖v‖ ≤ C_inv := (norm_le_inv_sqrt_min_mul_energyNorm c v).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans (mul_one _).le)
  have hC_top : 0 ≤ C_top := Real.sqrt_nonneg _
  calc energyNorm c (energyRieszRep c (Ξ v))
      ≤ C_top * ‖energyRieszRep c (Ξ v)‖ := h1
    _ ≤ C_top * (‖energyRieszRep c‖ * ‖Ξ v‖) := mul_le_mul_of_nonneg_left h2 hC_top
    _ ≤ C_top * (‖energyRieszRep c‖ * (‖Ξ‖ * ‖v‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 (norm_nonneg (energyRieszRep c))) hC_top
    _ ≤ C_top * (‖energyRieszRep c‖ * (‖Ξ‖ * C_inv)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (norm_nonneg Ξ))
        (norm_nonneg (energyRieszRep c))) hC_top
    _ = C_top * ‖energyRieszRep c‖ * ‖Ξ‖ * C_inv := by ring
/-- Non-negativity of the energy operator norm. -/
lemma energyOpNorm_nonneg (c : StepCoeff d Ω) (Ξ : H01 d Ω →L[ℝ] HMinus1 d Ω) :
    0 ≤ energyOpNorm c Ξ :=
  le_csSup (bddAbove_energyOpNorm_set c Ξ)
    ⟨0, by simp, by simp [energyDualNorm_eq_energyNorm_rieszRep]⟩
/-- Fundamental bound for the energy operator norm. -/
theorem energyDualNorm_apply_le (c : StepCoeff d Ω) (Ξ : H01 d Ω →L[ℝ] HMinus1 d Ω) (u : H01 d Ω) :
    energyDualNorm c (Ξ u) ≤ energyOpNorm c Ξ * energyNorm c u := by
  by_cases hu : u = 0
  · subst hu; simp [energyDualNorm_eq_energyNorm_rieszRep]
  · have hpos : 0 < energyNorm c u := energyNorm_pos_of_ne_zero c hu
    let v := (energyNorm c u)⁻¹ • u
    have hv : energyNorm c v ≤ 1 := by
      rw [energyNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hle : energyDualNorm c (Ξ v) ≤ energyOpNorm c Ξ := le_csSup (bddAbove_energyOpNorm_set c Ξ)
      ⟨v, hv, rfl⟩
    have hscale : energyDualNorm c (Ξ v) = (energyNorm c u)⁻¹ * energyDualNorm c (Ξ u) := by
      simp only [v, map_smul, energyDualNorm_eq_energyNorm_rieszRep, energyNorm_smul, abs_of_pos
        (inv_pos.mpr hpos)]
    rw [hscale, inv_mul_le_iff₀ hpos, mul_comm] at hle; exact hle
/-- Bilinear pairing bound in terms of `energyOpNorm`. -/
theorem abs_apply_apply_le_energyOpNorm (c : StepCoeff d Ω) (Ξ : H01 d Ω →L[ℝ] HMinus1 d Ω) (u v :
    H01 d Ω) : |Ξ u v| ≤ energyOpNorm c Ξ * energyNorm c u * energyNorm c v := (abs_dualPairing_le c
    (Ξ u) v).trans (mul_le_mul_of_nonneg_right (energyDualNorm_apply_le c Ξ u) (energyNorm_nonneg c
    v))
/-! ### Nonlinear operator hypotheses and weak time-discrete formulation -/
/-- The $L^1(\Omega)$ norm $\|u\|_{L^1(\Omega)} = \int_\Omega |u(x)|\,\mathrm{d}x$ on
$H_0^1(\Omega)$. -/
def l1Norm (u : H01 d Ω) : ℝ :=
  ∫ x, ‖h01ValueL (d := d) (Ω := Ω) u x‖ ∂(domainMeasure Ω)
/-- Definitional unfolding of `l1Norm`. -/
lemma l1Norm_def (u : H01 d Ω) :
    l1Norm u = ∫ x, ‖h01ValueL (d := d) (Ω := Ω) u x‖ ∂(domainMeasure Ω) := by rfl
/-- Non-negativity of `l1Norm`. -/
lemma l1Norm_nonneg (u : H01 d Ω) : 0 ≤ l1Norm u := integral_nonneg fun _ => norm_nonneg _
/-- On a bounded open domain $\Omega \subset \mathbb{R}^d$, the $L^1(\Omega)$ norm is controlled by
the $L^2(\Omega)$ norm. -/
lemma l1Norm_sub_le_mul_norm_h01ValueL_sub (hΩ : IsBounded (Ω : Set (Euc d))) (u v : H01 d Ω) :
    l1Norm (u - v) ≤ ((domainMeasure Ω) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal *
      ‖h01ValueL (d := d) (Ω := Ω) u - h01ValueL (d := d) (Ω := Ω) v‖ := by
  have : Fact (volume (Ω : Set (Euc d)) < ⊤) := ⟨hΩ.measure_lt_top⟩
  let val : H01 d Ω →L[ℝ] L2Scalar d Ω := h01ValueL (d := d) (Ω := Ω)
  simpa only [l1Norm, map_sub] using MeasureTheory.Lp.integral_norm_le_mul_norm (val (u - v))
/-- Non-negativity predicate $\langle \Phi^k(u) v, v \rangle_k \ge 0$ for nonlinear interaction
maps. -/
@[expose] def IsNonnegInteraction (Φ : H01 d Ω → (H01 d Ω →L[ℝ] HMinus1 d Ω)) : Prop :=
  ∀ u v : H01 d Ω, 0 ≤ Φ u v v
/-- Local $L^1(\Omega)$-Lipschitz predicate on energy balls for nonlinear interaction maps. -/
@[expose] def IsLocallyL1LipschitzInteraction (c : StepCoeff d Ω)
    (Φ : H01 d Ω → (H01 d Ω →L[ℝ] HMinus1 d Ω)) (L : ℝ → ℝ) : Prop :=
  ∀ a > 0, ∀ u v : H01 d Ω, energyNorm c u ≤ a → energyNorm c v ≤ a →
    energyOpNorm c (Φ u - Φ v) ≤ L a * l1Norm (u - v)
/-- Monotonicity predicate $\langle \Phi^k(u) u - \Phi^k(v) v, u - v \rangle_k \ge 0$ for
nonlinear interaction maps. -/
@[expose] def IsMonotoneInteraction (Φ : H01 d Ω → (H01 d Ω →L[ℝ] HMinus1 d Ω)) : Prop :=
  ∀ u v : H01 d Ω, 0 ≤ (Φ u u - Φ v v) (u - v)
/-- Nonlinear interaction operator hypotheses (non-negativity, local $L^1$-Lipschitz continuity on
energy balls, and monotonicity) for time-discrete step $k$. -/
structure NonlinearAssum (c : StepCoeff d Ω) where
  /-- The nonlinear interaction map $\Phi^k : H_0^1(\Omega) \to (H_0^1(\Omega) \toL[\mathbb{R}]
  H^{-1}(\Omega))$. -/
  Φ : H01 d Ω → (H01 d Ω →L[ℝ] HMinus1 d Ω)
  /-- Non-negativity: $\langle \Phi^k(u) v, v \rangle_k \ge 0$ for all $u, v \in X_k$. -/
  nonneg : IsNonnegInteraction Φ
  /-- Radius-dependent Lipschitz constant $L^k(a) > 0$ on the energy ball $\mathcal{B}_a^k$. -/
  L : ℝ → ℝ
  /-- Strict positivity $L^k(a) > 0$ for every radius $a > 0$. -/ L_pos : ∀ a > 0, 0 < L a
  /-- Local Lipschitz bound. -/
  lipschitz : IsLocallyL1LipschitzInteraction c Φ L
  /-- Monotonicity. -/ monotone : IsMonotoneInteraction Φ
/-- The canonical $L^2(\Omega)$-inner-product functional $v \mapsto (u, v)_{L^2(\Omega)}$. -/
def l2PairingFunctional (u : H01 d Ω) : HMinus1 d Ω := (innerSL ℝ (h01ValueL u)).comp h01ValueL
/-- Evaluating `l2PairingFunctional u` at $v \in H_0^1(\Omega)$ yields the $L^2(\Omega)$ inner
product. -/
@[simp, grind =] lemma l2PairingFunctional_apply (u v : H01 d Ω) :
    l2PairingFunctional u v = ⟪h01ValueL u, h01ValueL v⟫_ℝ := by rfl
/-- Energy dual norm bound for `l2PairingFunctional u`. -/
theorem energyDualNorm_l2PairingFunctional_le (c : StepCoeff d Ω) (u : H01 d Ω) : energyDualNorm c
    (l2PairingFunctional u) ≤ embeddingConst c * ‖h01ValueL u‖ := by
  refine energyDualNorm_le_of_forall_le c _ (mul_nonneg (embeddingConst_pos c).le (norm_nonneg _))
    fun v => ?_
  rw [l2PairingFunctional_apply]
  calc ⟪h01ValueL u, h01ValueL v⟫_ℝ
      ≤ ‖h01ValueL u‖ * ‖h01ValueL v‖ := real_inner_le_norm _ _
    _ ≤ ‖h01ValueL u‖ * (embeddingConst c * energyNorm c v) := mul_le_mul_of_nonneg_left
      (norm_h01ValueL_le_embeddingConst_mul_energyNorm c v) (norm_nonneg _)
    _ = embeddingConst c * ‖h01ValueL u‖ * energyNorm c v := by ring
/-- The right-hand side functional $\tau_k f^k + n^{k-1} \in H^{-1}(\Omega)$ of the weak
time-discrete step equation. -/
def rhsFunctional (c : StepCoeff d Ω) (n_prev : H01 d Ω) : HMinus1 d Ω := c.τ • c.f +
    l2PairingFunctional n_prev
/-- Evaluating `rhsFunctional c n_prev` at $v \in H_0^1(\Omega)$. -/
@[simp, grind =] lemma rhsFunctional_apply (c : StepCoeff d Ω) (n_prev v : H01 d Ω) : rhsFunctional
    c n_prev v = c.τ * c.f v + ⟪h01ValueL n_prev, h01ValueL v⟫_ℝ := by simp [rhsFunctional]
/-- Upper bound for the energy dual norm of the right-hand side functional. -/
theorem energyDualNorm_rhsFunctional_le (c : StepCoeff d Ω) (n_prev : H01 d Ω) : energyDualNorm c
    (rhsFunctional c n_prev) ≤ c.τ * energyDualNorm c c.f + embeddingConst c * ‖h01ValueL n_prev‖ :=
    by
  rw [rhsFunctional]
  refine (energyDualNorm_add_le c (c.τ • c.f) (l2PairingFunctional n_prev)).trans ?_
  rw [energyDualNorm_smul, abs_of_pos c.τ_pos]
  exact add_le_add le_rfl (energyDualNorm_l2PairingFunctional_le c n_prev)
/-- Weak time-discrete step formulation. -/
def IsWeakTimeDiscreteStepSol (c : StepCoeff d Ω) (a : NonlinearAssum c) (n_prev n_curr : H01 d Ω) :
    Prop := ∀ v : H01 d Ω, energyInner c n_curr v + c.τ * a.Φ n_curr n_curr v =
      rhsFunctional c n_prev v
/-- Definitional unfolding of `IsWeakTimeDiscreteStepSol`. -/
lemma isWeakTimeDiscreteStepSol_def (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (n_prev n_curr : H01 d Ω) : IsWeakTimeDiscreteStepSol c a n_prev n_curr ↔
      ∀ v : H01 d Ω, energyInner c n_curr v + c.τ * a.Φ n_curr n_curr v =
        rhsFunctional c n_prev v := by rfl
/-- Weak initial condition. -/
def IsWeakTimeDiscreteIC (n_init n0 : H01 d Ω) : Prop :=
  ∀ v : H01 d Ω, ⟪h01ValueL (d := d) (Ω := Ω) n_init, h01ValueL (d := d) (Ω := Ω) v⟫_ℝ =
    ⟪h01ValueL (d := d) (Ω := Ω) n0, h01ValueL (d := d) (Ω := Ω) v⟫_ℝ
/-- The weak initial condition holds if and only if $n^0 = n_0$ in $H_0^1(\Omega)$. -/
@[simp, grind =] theorem isWeakTimeDiscreteIC_iff_eq (n_init n0 : H01 d Ω) :
    IsWeakTimeDiscreteIC n_init n0 ↔ n_init = n0 := by
  let val : H01 d Ω →L[ℝ] L2Scalar d Ω := h01ValueL (d := d) (Ω := Ω)
  refine ⟨fun h => ?_, fun h => h ▸ fun _ => rfl⟩
  let u : L2Scalar d Ω := val n_init
  let w : L2Scalar d Ω := val n0
  let uv : L2Scalar d Ω := val (n_init - n0)
  have huv : uv = u - w := map_sub val n_init n0
  have heq : ⟪u, uv⟫_ℝ = ⟪w, uv⟫_ℝ := h (n_init - n0)
  have hself : ⟪u - w, uv⟫_ℝ = 0 := (inner_sub_left u w uv).trans (sub_eq_zero.mpr heq)
  have hself2 : ⟪uv, uv⟫_ℝ = 0 := huv ▸ hself
  have h0 : val (n_init - n0) = 0 := inner_self_eq_zero.mp hself2
  exact sub_eq_zero.mp (h01ValueL_injective (h0.trans (map_zero val).symm))
/-! ### Section 3.3.1: Linearized problem (`\label{WPlin}`) -/
/-- Linearized bilinear form $a^k(u, v) := (u, v)_k + \tau_k \langle \hat{\Phi} u, v \rangle_k$. -/
def linBilinForm (c : StepCoeff d Ω) (Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω) :
    H01 d Ω →L[ℝ] H01 d Ω →L[ℝ] ℝ := energyBilinForm c + c.τ • Φ_hat
/-- Evaluation of `linBilinForm` at $(u, v)$. -/
@[simp, grind =] lemma linBilinForm_apply (c : StepCoeff d Ω) (Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω)
    (u v : H01 d Ω) : linBilinForm c Φ_hat u v = energyInner c u v + c.τ * Φ_hat u v := by
  simp [linBilinForm]
/-- Continuity bound for the linearized bilinear form. -/
theorem abs_linBilinForm_le (c : StepCoeff d Ω) (Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω) (u v : H01 d Ω)
    : |linBilinForm c Φ_hat u v| ≤ (1 + c.τ * energyOpNorm c Φ_hat) * energyNorm c u * energyNorm c
    v := by
  let e : ℝ := energyInner c u v; let p : ℝ := Φ_hat u v
  let op : ℝ := energyOpNorm c Φ_hat; let nu : ℝ := energyNorm c u; let nv : ℝ := energyNorm c v
  have h1 : |e| ≤ nu * nv := abs_energyInner_le c u v
  have h2 : |p| ≤ op * nu * nv := abs_apply_apply_le_energyOpNorm c Φ_hat u v
  have hτ : 0 ≤ c.τ := c.τ_pos.le
  rw [linBilinForm_apply c Φ_hat u v]
  calc |e + c.τ * p|
      ≤ |e| + |c.τ * p| := abs_add_le _ _
    _ = |e| + c.τ * |p| := by rw [abs_mul, abs_of_nonneg hτ]
    _ ≤ nu * nv + c.τ * (op * nu * nv) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hτ)
    _ = (1 + c.τ * op) * nu * nv := by ring
/-- Energy-norm coercivity bound for the linearized form. -/
theorem energyNorm_sq_le_linBilinForm_self (c : StepCoeff d Ω) {Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω}
    (hΦ : ∀ u : H01 d Ω, 0 ≤ Φ_hat u u) (u : H01 d Ω) :
    energyNorm c u ^ 2 ≤ linBilinForm c Φ_hat u u := by
  rw [linBilinForm_apply c Φ_hat u u, energyNorm_sq c u]
  exact le_add_of_nonneg_right (mul_nonneg c.τ_pos.le (hΦ u))
/-- Coercivity of `linBilinForm c Φ_hat` on $H_0^1(\Omega)$ under non-negativity of $\hat{\Phi}$. -/
theorem isCoercive_linBilinForm (c : StepCoeff d Ω) {Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω}
    (hΦ : ∀ u : H01 d Ω, 0 ≤ Φ_hat u u) : IsCoercive (linBilinForm c Φ_hat) := by
  refine ⟨min c.γ (c.τ * c.G), lt_min c.γ_pos' (mul_pos c.τ_pos c.G_pos), fun u => ?_⟩
  have h1 := mul_norm_sq_le_energyInner_self c u
  rw [sq ‖u‖, ← mul_assoc, ← energyNorm_sq c u] at h1
  exact h1.trans (energyNorm_sq_le_linBilinForm_self c hΦ u)
/-- The unique Lax–Milgram solution $\hat{n}^k \in H_0^1(\Omega)$ of the linearized problem. -/
def linStepSol (c : StepCoeff d Ω) {Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω}
    (hΦ : ∀ u : H01 d Ω, 0 ≤ Φ_hat u u) (n_prev : H01 d Ω) : H01 d Ω :=
  (isCoercive_linBilinForm c hΦ).solutionOfFunctional (rhsFunctional c n_prev)
/-- The Lax–Milgram solution `linStepSol` satisfies the linearized weak equation. -/
theorem linBilinForm_linStepSol (c : StepCoeff d Ω) {Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω}
    (hΦ : ∀ u : H01 d Ω, 0 ≤ Φ_hat u u) (n_prev v : H01 d Ω) :
    linBilinForm c Φ_hat (linStepSol c hΦ n_prev) v = rhsFunctional c n_prev v :=
  (isCoercive_linBilinForm c hΦ).apply_solutionOfFunctional_eq (rhsFunctional c n_prev) v
/-- Existence and uniqueness of the linearized step solution $\hat{n}^k \in H_0^1(\Omega)$. -/
theorem existsUnique_linStepSol (c : StepCoeff d Ω) {Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω} (hΦ : ∀ u :
    H01 d Ω, 0 ≤ Φ_hat u u) (n_prev : H01 d Ω) : ∃! u : H01 d Ω, ∀ v : H01 d Ω, linBilinForm c Φ_hat
    u v = rhsFunctional c n_prev v := ⟨linStepSol c hΦ n_prev, linBilinForm_linStepSol c hΦ n_prev,
    fun _ hu => (isCoercive_linBilinForm c hΦ).eq_solutionOfFunctional hu⟩
/-- Dual-norm stability bound for the linearized solution. -/
theorem energyNorm_linStepSol_le_dualNorm_rhs (c : StepCoeff d Ω) {Φ_hat : H01 d Ω →L[ℝ] HMinus1 d
    Ω} (hΦ : ∀ u : H01 d Ω, 0 ≤ Φ_hat u u) (n_prev : H01 d Ω) : energyNorm c (linStepSol c hΦ
    n_prev) ≤ energyDualNorm c (rhsFunctional c n_prev) := by
  let u := linStepSol c hΦ n_prev
  by_cases hu : u = 0
  · change energyNorm c u ≤ _; rw [hu, energyNorm_zero]; exact energyDualNorm_nonneg c _
  · have hpos : 0 < energyNorm c u := energyNorm_pos_of_ne_zero c hu
    have hsq : energyNorm c u * energyNorm c u ≤ energyDualNorm c (rhsFunctional c n_prev) *
      energyNorm c u := by
      calc energyNorm c u * energyNorm c u
          = energyNorm c u ^ 2 := (sq _).symm
        _ ≤ linBilinForm c Φ_hat u u := energyNorm_sq_le_linBilinForm_self c hΦ u
        _ = rhsFunctional c n_prev u := linBilinForm_linStepSol c hΦ n_prev u
        _ ≤ |rhsFunctional c n_prev u| := le_abs_self _
        _ ≤ energyDualNorm c (rhsFunctional c n_prev) * energyNorm c u := abs_dualPairing_le c
          (rhsFunctional c n_prev) u
    exact le_of_mul_le_mul_right hsq hpos
/-- Full a priori stability bound for the linearized solution. -/
theorem energyNorm_linStepSol_le (c : StepCoeff d Ω) {Φ_hat : H01 d Ω →L[ℝ] HMinus1 d Ω} (hΦ : ∀ u :
    H01 d Ω, 0 ≤ Φ_hat u u) (n_prev : H01 d Ω) : energyNorm c (linStepSol c hΦ n_prev) ≤ c.τ *
    energyDualNorm c c.f + embeddingConst c * ‖h01ValueL n_prev‖ :=
    (energyNorm_linStepSol_le_dualNorm_rhs c hΦ n_prev).trans (energyDualNorm_rhsFunctional_le c
    n_prev)
/-! ### Section 3.3.2: Nonlinear fixed-point map and existence (`\label{WPnonlin}`) -/
/-- The nonlinear fixed-point map $\mathcal{F}^k : H_0^1(\Omega) \to H_0^1(\Omega)$ for step $k$. -/
def nonlinearFixedPointMap (c : StepCoeff d Ω) (a : NonlinearAssum c) (n_prev w : H01 d Ω) : H01 d Ω
    := linStepSol c (a.nonneg w) n_prev
/-- Evaluating the frozen linearized form at `nonlinearFixedPointMap` reproduces the RHS. -/
@[simp, grind =] theorem nonlinearFixedPointMap_eq_rhs (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (n_prev w v : H01 d Ω) : energyInner c (nonlinearFixedPointMap c a n_prev w) v + c.τ * a.Φ w
    (nonlinearFixedPointMap c a n_prev w) v = rhsFunctional c n_prev v := by
  rw [← linBilinForm_apply c (a.Φ w) (nonlinearFixedPointMap c a n_prev w) v]
  exact linBilinForm_linStepSol c (a.nonneg w) n_prev v
/-- A fixed point of `nonlinearFixedPointMap c a n_prev` is a weak solution of step $k$. -/
theorem isWeakTimeDiscreteStepSol_iff_fixedPoint (c : StepCoeff d Ω) (a : NonlinearAssum c) (n_prev
    u : H01 d Ω) : IsWeakTimeDiscreteStepSol c a n_prev u ↔ nonlinearFixedPointMap c a n_prev u = u
    := by
  constructor
  · intro hu; symm; dsimp only [nonlinearFixedPointMap, linStepSol]
    refine (isCoercive_linBilinForm c (a.nonneg u)).eq_solutionOfFunctional fun v => ?_
    exact (linBilinForm_apply c (a.Φ u) u v).trans (hu v)
  · intro hfp v
    exact Eq.subst (motive := fun x =>
      energyInner c x v + c.τ * a.Φ u x v = rhsFunctional c n_prev v) hfp
      (nonlinearFixedPointMap_eq_rhs c a n_prev u v)
/-- The energy ball $\mathcal{B}_a^k := \{w \in H_0^1(\Omega) \mid \vertiii{w}_k \le a\}$. -/
def energyBall (c : StepCoeff d Ω) (rad : ℝ) : Set (H01 d Ω) := {w : H01 d Ω | energyNorm c w ≤ rad}
/-- Invariance of the canonical energy ball $\mathcal{B}_a^k$ under `nonlinearFixedPointMap`. -/
theorem nonlinearFixedPointMap_mem_energyBall (c : StepCoeff d Ω) (a : NonlinearAssum c) (n_prev w :
    H01 d Ω) : nonlinearFixedPointMap c a n_prev w ∈ energyBall c (energyDualNorm c (rhsFunctional c
    n_prev)) := energyNorm_linStepSol_le_dualNorm_rhs c (a.nonneg w) n_prev
private lemma real_sub_identity_aux {e₁ e₂ p₁₁ p₂₁ p₂₂ rhs τ : ℝ}
    (h1 : e₁ + τ * p₁₁ = rhs) (h2 : e₂ + τ * p₂₂ = rhs) :
    (e₁ - e₂) + τ * (p₂₁ - p₂₂) = -τ * (p₁₁ - p₂₁) := by
  linear_combination h1 - h2
/-- Algebraic difference identity for two frozen linearized solutions. -/
theorem nonlinearFixedPointMap_sub_identity (c : StepCoeff d Ω) (a : NonlinearAssum c) (n_prev w₁ w₂
    v : H01 d Ω) : energyInner c (nonlinearFixedPointMap c a n_prev w₁ - nonlinearFixedPointMap c a
    n_prev w₂) v + c.τ * a.Φ w₂ (nonlinearFixedPointMap c a n_prev w₁ - nonlinearFixedPointMap c a
    n_prev w₂) v = -c.τ * ((a.Φ w₁ - a.Φ w₂) (nonlinearFixedPointMap c a n_prev w₁) v) := by
  let u₁ := nonlinearFixedPointMap c a n_prev w₁
  let u₂ := nonlinearFixedPointMap c a n_prev w₂
  have h1 := nonlinearFixedPointMap_eq_rhs c a n_prev w₁ v
  have h2 := nonlinearFixedPointMap_eq_rhs c a n_prev w₂ v
  have hsub1 := energyInner_sub_left c u₁ u₂ v
  have hsub2 : a.Φ w₂ (u₁ - u₂) v = a.Φ w₂ u₁ v - a.Φ w₂ u₂ v :=
    congrArg (fun ξ : HMinus1 d Ω => ξ v) (map_sub (a.Φ w₂) u₁ u₂)
  have hlhs : energyInner c (u₁ - u₂) v + c.τ * a.Φ w₂ (u₁ - u₂) v =
      (energyInner c u₁ v - energyInner c u₂ v) + c.τ * (a.Φ w₂ u₁ v - a.Φ w₂ u₂ v) :=
    congrArg₂ (fun x y => x + c.τ * y) hsub1 hsub2
  have hrhs : -c.τ * ((a.Φ w₁ - a.Φ w₂) u₁ v) = -c.τ * (a.Φ w₁ u₁ v - a.Φ w₂ u₁ v) := rfl
  exact hlhs.trans ((real_sub_identity_aux h1 h2).trans hrhs.symm)
private lemma real_sq_le_mul_aux {ndiff e pen pair op nu₁ drhs τ : ℝ}
    (hτ : 0 ≤ τ) (hn : ndiff * ndiff = e) (hnn : 0 ≤ pen) (hid : e + pen = -τ * pair)
    (hpair : |pair| ≤ op * nu₁ * ndiff) (hu₁ : nu₁ ≤ drhs) (hop : 0 ≤ op) (hnd : 0 ≤ ndiff) :
    ndiff * ndiff ≤ (τ * op * drhs) * ndiff := by
  have h1 : -τ * pair ≤ τ * |pair| := by
    have := neg_le_abs pair; nlinarith
  have h2 : τ * |pair| ≤ τ * (op * nu₁ * ndiff) := mul_le_mul_of_nonneg_left hpair hτ
  have h3 : τ * (op * nu₁ * ndiff) ≤ τ * (op * drhs * ndiff) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁ hop) hnd) hτ
  have h5 : τ * (op * drhs * ndiff) = (τ * op * drhs) * ndiff := by ring
  linarith
/-- Energy-norm stability bound for differences of `nonlinearFixedPointMap`. -/
theorem energyNorm_nonlinearFixedPointMap_sub_le_opNorm (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (n_prev w₁ w₂ : H01 d Ω) : energyNorm c (nonlinearFixedPointMap c a n_prev w₁ -
    nonlinearFixedPointMap c a n_prev w₂) ≤ c.τ * energyOpNorm c (a.Φ w₁ - a.Φ w₂) * energyDualNorm
    c (rhsFunctional c n_prev) := by
  let u₁ := nonlinearFixedPointMap c a n_prev w₁
  let u₂ := nonlinearFixedPointMap c a n_prev w₂
  let δΦ : H01 d Ω →L[ℝ] HMinus1 d Ω := a.Φ w₁ - a.Φ w₂
  by_cases hdiff : u₁ - u₂ = 0
  · refine (congrArg (energyNorm c) hdiff |>.trans (energyNorm_zero c)).le.trans ?_
    exact mul_nonneg (mul_nonneg c.τ_pos.le (energyOpNorm_nonneg c δΦ)) (energyDualNorm_nonneg c _)
  · have hpos : 0 < energyNorm c (u₁ - u₂) := energyNorm_pos_of_ne_zero c hdiff
    have hid := nonlinearFixedPointMap_sub_identity c a n_prev w₁ w₂ (u₁ - u₂)
    have hnonneg : 0 ≤ c.τ * a.Φ w₂ (u₁ - u₂) (u₁ - u₂) :=
      mul_nonneg c.τ_pos.le (a.nonneg w₂ (u₁ - u₂))
    have hpair := abs_apply_apply_le_energyOpNorm c δΦ u₁ (u₁ - u₂)
    have hu₁ := nonlinearFixedPointMap_mem_energyBall c a n_prev w₁
    have hn : energyNorm c (u₁ - u₂) * energyNorm c (u₁ - u₂) =
        energyInner c (u₁ - u₂) (u₁ - u₂) :=
      (sq (energyNorm c (u₁ - u₂))).symm.trans (energyNorm_sq c (u₁ - u₂))
    have hsq := real_sq_le_mul_aux c.τ_pos.le hn hnonneg hid hpair hu₁
      (energyOpNorm_nonneg c δΦ) (energyNorm_nonneg c (u₁ - u₂))
    exact le_of_mul_le_mul_right hsq hpos
/-- Local $L^1(\Omega)$-Lipschitz continuity of `nonlinearFixedPointMap` on energy balls. -/
theorem energyNorm_nonlinearFixedPointMap_sub_le_l1Norm (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (n_prev : H01 d Ω) {R : ℝ} (hR : 0 < R) {w₁ w₂ : H01 d Ω} (hw₁ : energyNorm c w₁ ≤ R) (hw₂ :
    energyNorm c w₂ ≤ R) : energyNorm c (nonlinearFixedPointMap c a n_prev w₁ -
    nonlinearFixedPointMap c a n_prev w₂) ≤ c.τ * a.L R * energyDualNorm c (rhsFunctional c n_prev)
    * l1Norm (w₁ - w₂) := by
  refine (energyNorm_nonlinearFixedPointMap_sub_le_opNorm c a n_prev w₁ w₂).trans ?_
  have hlip := a.lipschitz R hR w₁ w₂ hw₁ hw₂
  have h1 : c.τ * energyOpNorm c (a.Φ w₁ - a.Φ w₂) * energyDualNorm c (rhsFunctional c n_prev) ≤ c.τ
    * (a.L R * l1Norm (w₁ - w₂)) * energyDualNorm c (rhsFunctional c n_prev) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip c.τ_pos.le) (energyDualNorm_nonneg c
    _)
  linarith
/-- Closedness of the energy ball $\mathcal{B}_R^k$ in $H_0^1(\Omega)$. -/
lemma isClosed_energyBall (c : StepCoeff d Ω) (R : ℝ) : IsClosed (energyBall c R) := isClosed_le
    (continuous_energyNorm c) continuous_const
/-- Convexity of the energy ball $\mathcal{B}_R^k$ in $H_0^1(\Omega)$. -/
lemma convex_energyBall (c : StepCoeff d Ω) (R : ℝ) : Convex ℝ (energyBall c R) := by
  intro u hu v hv a b ha hb hab; simp only [energyBall, Set.mem_ofPred_eq] at hu hv ⊢
  calc energyNorm c (a • u + b • v)
      ≤ energyNorm c (a • u) + energyNorm c (b • v) := energyNorm_add_le c _ _
    _ = a * energyNorm c u + b * energyNorm c v := by
        rw [energyNorm_smul, energyNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv
      hb)
    _ = R := by rw [← add_mul, hab, one_mul]
/-- Boundedness of the energy ball $\mathcal{B}_R^k$ in the $H_0^1(\Omega)$ norm. -/
lemma isBounded_energyBall (c : StepCoeff d Ω) (R : ℝ) : IsBounded (energyBall c R) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : H01 d Ω)]
  refine ⟨(1 / Real.sqrt (min c.γ (c.τ * c.G))) * max R 0, fun w hw => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_inv_sqrt_min_mul_energyNorm c w).trans ?_
  have hpos : 0 < min c.γ (c.τ * c.G) := lt_min c.γ_pos' (mul_pos c.τ_pos c.G_pos)
  exact mul_le_mul_of_nonneg_left (hw.trans (le_max_left R 0)) (by positivity)
/-- Helper lemma. -/
private lemma totallyBounded_image_of_lipschitz_on {X Y Z : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] {S : Set X} {g : X → Y} {f : X → Z} {K : ℝ} (hK : 0 ≤ K) (hg :
    TotallyBounded (g '' S)) (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ K * ‖g x - g y‖) :
    TotallyBounded (f '' S) := by
  rw [Metric.totallyBounded_iff] at hg ⊢; intro ε hε; have hK1 : 0 < K + 1 := by linarith
  have h2K1 : 0 < 2 * (K + 1) := by linarith
  let δ := ε / (2 * (K + 1)); obtain ⟨t, htfin, hcov⟩ := hg δ (div_pos hε h2K1)
  let t' : Set Y := {y ∈ t | ∃ x ∈ S, ‖g x - y‖ < δ}
  have ht'fin : t'.Finite := htfin.subset fun _ hy => hy.1
  choose x hxS hxg using fun (y : t') => y.2.2; have : Finite t' := ht'fin.to_subtype
  refine ⟨(fun y : t' => f (x y)) '' Set.univ, Set.Finite.image _ Set.finite_univ, ?_⟩
  rintro _ ⟨w, hwS, rfl⟩; have hgw := hcov ⟨w, hwS, rfl⟩
  simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hgw ⊢; obtain ⟨y, hy, hdist⟩ := hgw
  let y' : t' := ⟨y, hy, w, hwS, hdist⟩
  refine ⟨f (x y'), ⟨y', Set.mem_univ _, rfl⟩, ?_⟩
  have htri : ‖g w - g (x y')‖ < 2 * δ := by
    calc ‖g w - g (x y')‖ = ‖(g w - y) - (g (x y') - y)‖ := by abel_nf
      _ ≤ ‖g w - y‖ + ‖g (x y') - y‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add hdist (hxg y')
      _ = 2 * δ := (two_mul δ).symm
  calc ‖f w - f (x y')‖
      ≤ K * ‖g w - g (x y')‖ := hlip w hwS (x y') (hxS y')
    _ ≤ (K + 1) * ‖g w - g (x y')‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (2 * δ) := mul_lt_mul_of_pos_left htri hK1
    _ = ε := by dsimp [δ]; field_simp [hK1.ne']
/-- **Existence of a weak solution to time-discrete step $k$**. -/
theorem exists_isWeakTimeDiscreteStepSol (hΩ : IsBounded (Ω : Set (Euc d))) (c : StepCoeff d Ω) (a :
    NonlinearAssum c) (n_prev : H01 d Ω) : ∃ n_curr : H01 d Ω, IsWeakTimeDiscreteStepSol c a n_prev
    n_curr ∧ energyNorm c n_curr ≤ energyDualNorm c (rhsFunctional c n_prev) := by
  let R := energyDualNorm c (rhsFunctional c n_prev)
  have hR_nonneg : 0 ≤ R := energyDualNorm_nonneg c _
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · refine ⟨0, ?_, by rw [energyNorm_zero]; exact hR_nonneg⟩
    rw [isWeakTimeDiscreteStepSol_iff_fixedPoint]
    have h0 : energyNorm c (nonlinearFixedPointMap c a n_prev 0) ≤ R :=
      nonlinearFixedPointMap_mem_energyBall c a n_prev 0
    rw [← hR0] at h0; exact (energyNorm_eq_zero_iff c _).mp (le_antisymm h0 (energyNorm_nonneg c _))
  · let B := energyBall c R; let F := nonlinearFixedPointMap c a n_prev
    have hB_closed : IsClosed B := isClosed_energyBall c R
    have hB_convex : Convex ℝ B := convex_energyBall c R
    have hB_nonempty : B.Nonempty := ⟨0, by simp [B, energyBall, hR_nonneg]⟩
    have hFB : MapsTo F B B := fun w _ => nonlinearFixedPointMap_mem_energyBall c a n_prev w
    let C_inv := 1 / Real.sqrt (min c.γ (c.τ * c.G))
    have hC_inv_pos : 0 < C_inv := div_pos one_pos (Real.sqrt_pos.mpr (lt_min c.γ_pos' (mul_pos
      c.τ_pos c.G_pos)))
    let C_meas := ((domainMeasure Ω) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
    have hC_meas_nonneg : 0 ≤ C_meas := ENNReal.toReal_nonneg
    let K := C_inv * (c.τ * a.L R * R * C_meas)
    have hK_nonneg : 0 ≤ K := by have := c.τ_pos.le; have := (a.L_pos R hR_pos).le; positivity
    let val : H01 d Ω →L[ℝ] L2Scalar d Ω := h01ValueL (d := d) (Ω := Ω)
    have hlip_B : ∀ w₁ ∈ B, ∀ w₂ ∈ B, ‖F w₁ - F w₂‖ ≤ K * ‖val w₁ - val w₂‖ := by
      intro w₁ hw₁ w₂ hw₂
      calc ‖F w₁ - F w₂‖
          ≤ C_inv * energyNorm c (F w₁ - F w₂) := norm_le_inv_sqrt_min_mul_energyNorm c _
        _ ≤ C_inv * (c.τ * a.L R * R * l1Norm (w₁ - w₂)) := mul_le_mul_of_nonneg_left
          (energyNorm_nonlinearFixedPointMap_sub_le_l1Norm c a n_prev hR_pos hw₁ hw₂) hC_inv_pos.le
        _ ≤ C_inv * (c.τ * a.L R * R * (C_meas * ‖val w₁ - val w₂‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_inv_pos.le
            refine mul_le_mul_of_nonneg_left (l1Norm_sub_le_mul_norm_h01ValueL_sub hΩ w₁ w₂) ?_
            have := c.τ_pos.le; have := (a.L_pos R hR_pos).le; positivity
        _ = K * ‖val w₁ - val w₂‖ := by ring
    have hF_cont : ContinuousOn F B := by
      rw [Metric.continuousOn_iff]; intro w₁ hw₁ ε hε
      have hK1 : 0 < K * ‖val‖ + 1 := by positivity
      refine ⟨ε / (K * ‖val‖ + 1), div_pos hε hK1, fun w₂ hw₂ hdist => ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      calc ‖F w₂ - F w₁‖
          ≤ K * ‖val w₂ - val w₁‖ := hlip_B w₂ hw₂ w₁ hw₁
        _ = K * ‖val (w₂ - w₁)‖ := by rw [map_sub]
        _ ≤ K * (‖val‖ * ‖w₂ - w₁‖) := mul_le_mul_of_nonneg_left (val.le_opNorm _) hK_nonneg
        _ ≤ (K * ‖val‖ + 1) * ‖w₂ - w₁‖ := by nlinarith [norm_nonneg (w₂ - w₁)]
        _ < (K * ‖val‖ + 1) * (ε / (K * ‖val‖ + 1)) := mul_lt_mul_of_pos_left hdist hK1
        _ = ε := mul_div_cancel₀ ε hK1.ne'
    have hcomp_val : IsCompactOperator (val : H01 d Ω →ₗ[ℝ] L2Scalar d Ω) :=
      isCompactOperator_h01ValueL hΩ
    have hval_compact : IsCompact (closure (val '' B)) := by
      have h1 : IsCompact (closure ((val : H01 d Ω →ₗ[ℝ] L2Scalar d Ω) '' B)) :=
        hcomp_val.isCompact_closure_image_of_bounded (isBounded_energyBall c R)
      exact (congrArg (fun f : H01 d Ω → L2Scalar d Ω => IsCompact (closure (f '' B)))
        (ContinuousLinearMap.coe_coe val)).mp h1
    have hval_tb : TotallyBounded (val '' B) := hval_compact.totallyBounded.subset subset_closure
    have hF_tb : TotallyBounded (F '' B) :=
      totallyBounded_image_of_lipschitz_on (g := val) (f := F) hK_nonneg hval_tb hlip_B
    have hF_compact : IsCompact (closure (F '' B)) := TotallyBounded.isCompact_of_isClosed
      (TotallyBounded.closure hF_tb) isClosed_closure
    obtain ⟨n_curr, hn_mem, hn_fp⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn hB_closed
      hB_convex hB_nonempty hF_cont hFB hF_compact
    exact ⟨n_curr, (isWeakTimeDiscreteStepSol_iff_fixedPoint c a n_prev n_curr).mpr hn_fp, hn_mem⟩
/-! ### Section 3.3.3: Residual operator, semi-metric, and Lemma 3.5 (`\label{subsec:residual}`) -/
/-- The step-$k$ residual operator $\mathcal{R}^k(\psi) \in H^{-1}(\Omega)$. -/
def residualFunctional (c : StepCoeff d Ω) (a : NonlinearAssum c) (n_prev ψ : H01 d Ω) : HMinus1 d Ω
    := rhsFunctional c n_prev - energyBilinForm c ψ - c.τ • a.Φ ψ ψ
/-- Evaluating `residualFunctional c a n_prev ψ` at $v \in H_0^1(\Omega)$. -/
@[simp, grind =] lemma residualFunctional_apply (c : StepCoeff d Ω) (a : NonlinearAssum c) (n_prev ψ
    v : H01 d Ω) : residualFunctional c a n_prev ψ v = rhsFunctional c n_prev v - energyInner c ψ v
    - c.τ * a.Φ ψ ψ v := by simp [residualFunctional]
private lemma real_residual_eq_aux {res rhs en eψ enψ φn φψ τ : ℝ}
    (h1 : res = rhs - eψ - τ * φψ) (h2 : en + τ * φn = rhs) (h3 : enψ = en - eψ) :
    res = enψ + τ * (φn - φψ) := by
  rw [h1, ← h2, h3]; ring
/-- Representation of the residual functional in terms of the error $n^k - \psi$ when $n^k$ is an
exact weak step solution. -/
theorem residualFunctional_eq_of_isWeakTimeDiscreteStepSol (c : StepCoeff d Ω) (a : NonlinearAssum
    c) {n_prev n_curr : H01 d Ω} (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr) (ψ v : H01 d Ω)
    : residualFunctional c a n_prev ψ v = energyInner c (n_curr - ψ) v + c.τ * (a.Φ n_curr n_curr -
    a.Φ ψ ψ) v := by
  have h1 := residualFunctional_apply c a n_prev ψ v
  have h2 := hn v
  have h3 := energyInner_sub_left c n_curr ψ v
  have hrhs : energyInner c (n_curr - ψ) v + c.τ * (a.Φ n_curr n_curr - a.Φ ψ ψ) v =
      energyInner c (n_curr - ψ) v + c.τ * (a.Φ n_curr n_curr v - a.Φ ψ ψ v) := rfl
  exact (real_residual_eq_aux h1 h2 h3).trans hrhs.symm
/-- The nonlinear error semi-metric $\mathcal{J}^k(u, \psi)$. -/
def errorSemiMetric (c : StepCoeff d Ω) (a : NonlinearAssum c) (u ψ : H01 d Ω) : ℝ := c.τ ^ 2 *
    energyDualNorm c (a.Φ u u - a.Φ ψ ψ) ^ 2 + 2 * c.τ * (a.Φ u u - a.Φ ψ ψ) (u - ψ)
/-- Definitional unfolding of `errorSemiMetric`. -/
lemma errorSemiMetric_def (c : StepCoeff d Ω) (a : NonlinearAssum c) (u ψ : H01 d Ω) :
    errorSemiMetric c a u ψ =
      c.τ ^ 2 * energyDualNorm c (a.Φ u u - a.Φ ψ ψ) ^ 2 +
        2 * c.τ * (a.Φ u u - a.Φ ψ ψ) (u - ψ) := by rfl
/-- Non-negativity of `errorSemiMetric`. -/
theorem errorSemiMetric_nonneg (c : StepCoeff d Ω) (a : NonlinearAssum c) (u ψ : H01 d Ω) : 0 ≤
    errorSemiMetric c a u ψ := by
  rw [errorSemiMetric]
  have h1 : 0 ≤ c.τ ^ 2 * energyDualNorm c (a.Φ u u - a.Φ ψ ψ) ^ 2 := by positivity
  have h2 : 0 ≤ 2 * c.τ * (a.Φ u u - a.Φ ψ ψ) (u - ψ) := mul_nonneg (by linarith [c.τ_pos.le])
    (a.monotone u ψ)
  linarith
/-- Symmetry of `errorSemiMetric`: $\mathcal{J}^k(u, \psi) = \mathcal{J}^k(\psi, u)$. -/
theorem errorSemiMetric_comm (c : StepCoeff d Ω) (a : NonlinearAssum c) (u ψ : H01 d Ω) :
    errorSemiMetric c a u ψ = errorSemiMetric c a ψ u := by
  let δ1 : HMinus1 d Ω := a.Φ u u - a.Φ ψ ψ
  let δ2 : HMinus1 d Ω := a.Φ ψ ψ - a.Φ u u
  have hδ : δ1 = -δ2 := (neg_sub (a.Φ ψ ψ) (a.Φ u u)).symm
  have hrep : energyRieszRep c δ1 = -energyRieszRep c δ2 :=
    (congrArg (energyRieszRep c) hδ).trans (map_neg (energyRieszRep c) δ2)
  have hdual : energyDualNorm c δ1 = energyDualNorm c δ2 :=
    (energyDualNorm_eq_energyNorm_rieszRep c δ1).trans
      ((congrArg (energyNorm c) hrep).trans
        ((energyNorm_neg c (energyRieszRep c δ2)).trans
          (energyDualNorm_eq_energyNorm_rieszRep c δ2).symm))
  have hpair : δ1 (u - ψ) = δ2 (ψ - u) := by
    have hδ1 : δ1 (u - ψ) = -(δ2 (u - ψ)) :=
      congrArg (fun ξ : HMinus1 d Ω => ξ (u - ψ)) hδ
    have hsub : u - ψ = -(ψ - u) := (neg_sub ψ u).symm
    have hδ2 : δ2 (u - ψ) = -(δ2 (ψ - u)) :=
      (congrArg (fun w : H01 d Ω => δ2 w) hsub).trans (map_neg δ2 (ψ - u))
    exact hδ1.trans ((congrArg Neg.neg hδ2).trans (neg_neg _))
  exact congrArg₂ (· + ·) (congrArg (fun r => c.τ ^ 2 * r ^ 2) hdual)
    (congrArg (fun r => 2 * c.τ * r) hpair)
/-- Vanishing of `errorSemiMetric` on the diagonal: $\mathcal{J}^k(u, u) = 0$. -/
@[simp, grind =] theorem errorSemiMetric_self (c : StepCoeff d Ω) (a : NonlinearAssum c) (u : H01 d
    Ω) : errorSemiMetric c a u u = 0 := by
  simp [errorSemiMetric, energyDualNorm_eq_energyNorm_rieszRep]
private lemma real_residual_identity_aux {en φsq inner_nφ sem τ dnorm pair : ℝ}
    (hφ_sq : φsq = τ ^ 2 * dnorm ^ 2) (hφ_inner : inner_nφ = τ * pair)
    (hsem : sem = τ ^ 2 * dnorm ^ 2 + 2 * τ * pair) :
    en + 2 * inner_nφ + φsq = en + sem := by
  rw [hφ_sq, hφ_inner, hsem]; ring
/-- **Residual-error identity**: dual residual norm squared equals error plus semi-metric. -/
theorem residual_error_identity (c : StepCoeff d Ω) (a : NonlinearAssum c) {n_prev n_curr : H01 d Ω}
    (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr) (ψ : H01 d Ω) : energyDualNorm c
    (residualFunctional c a n_prev ψ) ^ 2 = energyNorm c (n_curr - ψ) ^ 2 + errorSemiMetric c a
    n_curr ψ := by
  let δΦ : HMinus1 d Ω := a.Φ n_curr n_curr - a.Φ ψ ψ
  let φ : H01 d Ω := c.τ • energyRieszRep c δΦ
  have hrep : energyRieszRep c (residualFunctional c a n_prev ψ) = (n_curr - ψ) + φ := by
    symm
    refine eq_energyRieszRep c fun v => ?_
    have h1 := energyInner_add_left c (n_curr - ψ) φ v
    have h2 : energyInner c φ v = c.τ * δΦ v :=
      (energyInner_smul_left c c.τ (energyRieszRep c δΦ) v).trans
        (congrArg (c.τ * ·) (energyInner_energyRieszRep c δΦ v))
    have h3 := residualFunctional_eq_of_isWeakTimeDiscreteStepSol c a hn ψ v
    exact (h1.trans (congrArg (energyInner c (n_curr - ψ) v + ·) h2)).trans h3.symm
  have hdual : energyDualNorm c (residualFunctional c a n_prev ψ) ^ 2 =
      energyNorm c ((n_curr - ψ) + φ) ^ 2 :=
    congrArg (· ^ 2)
      ((energyDualNorm_eq_energyNorm_rieszRep c _).trans (congrArg (energyNorm c) hrep))
  have hexp := hdual.trans (energyNorm_add_sq c (n_curr - ψ) φ)
  have hφ_sq : energyNorm c φ ^ 2 = c.τ ^ 2 * energyDualNorm c δΦ ^ 2 := by
    have hs := energyNorm_smul c c.τ (energyRieszRep c δΦ)
    have hr := (energyDualNorm_eq_energyNorm_rieszRep c δΦ).symm
    rw [hs, mul_pow, sq_abs, hr]
  have hφ_inner : energyInner c (n_curr - ψ) φ = c.τ * δΦ (n_curr - ψ) :=
    (energyInner_smul_right c c.τ (n_curr - ψ) (energyRieszRep c δΦ)).trans
      (congrArg (c.τ * ·) (energyInner_energyRieszRep_right c δΦ (n_curr - ψ)))
  exact hexp.trans (real_residual_identity_aux hφ_sq hφ_inner (errorSemiMetric_def c a n_curr ψ))
/-! ### Section 3.3.4: Uniqueness and well-posedness (`\label{thm:wellposed}`) -/
/-- For an exact weak solution $n^k$ of step $k$, the residual $\mathcal{R}^k(n^k)$ vanishes. -/
@[simp, grind =] theorem residualFunctional_eq_zero_of_isWeakTimeDiscreteStepSol (c : StepCoeff d Ω)
    (a : NonlinearAssum c) {n_prev n_curr : H01 d Ω} (hn : IsWeakTimeDiscreteStepSol c a n_prev
    n_curr) : residualFunctional c a n_prev n_curr = 0 := by
  ext v; rw [residualFunctional_apply, zero_apply, ← hn v]; ring
/-- **Uniqueness of the weak time-discrete step solution**. -/
theorem isWeakTimeDiscreteStepSol_unique (c : StepCoeff d Ω) (a : NonlinearAssum c) {n_prev n₁ n₂ :
    H01 d Ω} (h₁ : IsWeakTimeDiscreteStepSol c a n_prev n₁) (h₂ : IsWeakTimeDiscreteStepSol c a
    n_prev n₂) : n₁ = n₂ := by
  have hres := residual_error_identity c a h₁ n₂
  rw [residualFunctional_eq_zero_of_isWeakTimeDiscreteStepSol c a h₂,
    energyDualNorm_eq_energyNorm_rieszRep, map_zero, energyNorm_zero, zero_pow two_ne_zero] at hres
  have hJ : 0 ≤ errorSemiMetric c a n₁ n₂ := errorSemiMetric_nonneg c a n₁ n₂
  have hsq : energyNorm c (n₁ - n₂) ^ 2 ≤ 0 := by linarith
  have hnorm : energyNorm c (n₁ - n₂) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp ((energyNorm_eq_zero_iff c _).mp hnorm)
/-- **Single-step well-posedness**: unique solvability and energy stability of step $k$ in arbitrary
trait dimension $d$ on any bounded open domain $\Omega \subset \mathbb{R}^d$. -/
theorem existsUnique_isWeakTimeDiscreteStepSol (hΩ : IsBounded (Ω : Set (Euc d))) (c : StepCoeff d
    Ω) (a : NonlinearAssum c) (n_prev : H01 d Ω) : ∃! n_curr : H01 d Ω, IsWeakTimeDiscreteStepSol c
    a n_prev n_curr ∧ energyNorm c n_curr ≤ c.τ * energyDualNorm c c.f + embeddingConst c *
    ‖h01ValueL n_prev‖ := by
  obtain ⟨n_curr, hn_sol, hn_bound⟩ := exists_isWeakTimeDiscreteStepSol hΩ c a n_prev
  refine ⟨n_curr, ⟨hn_sol, hn_bound.trans (energyDualNorm_rhsFunctional_le c n_prev)⟩, ?_⟩
  rintro ψ ⟨hψ_sol, _⟩; exact (isWeakTimeDiscreteStepSol_unique c a hn_sol hψ_sol).symm
/-- **Multi-step time-discrete sequence well-posedness**. -/
theorem existsUnique_timeDiscreteSequence {M : ℕ} (hΩ : IsBounded (Ω : Set (Euc d))) (data :
    TimeDiscreteCoeffData d M Ω) (assum : ∀ k : Fin M, NonlinearAssum (data.step k)) : ∃! n : Fin (M
    + 1) → H01 d Ω, IsWeakTimeDiscreteIC (n 0) data.n0 ∧ ∀ k : Fin M, IsWeakTimeDiscreteStepSol
    (data.step k) (assum k) (n k.castSucc) (n k.succ) ∧ energyNorm (data.step k) (n k.succ) ≤
    (data.step k).τ * energyDualNorm (data.step k) (data.step k).f + embeddingConst (data.step k) *
    ‖h01ValueL (n k.castSucc)‖ := by
  classical
  have hstep : ∀ (k : Fin M) (n_prev : H01 d Ω), ∃ u : H01 d Ω, IsWeakTimeDiscreteStepSol (data.step
    k) (assum k) n_prev u ∧ energyNorm (data.step k) u ≤ (data.step k).τ * energyDualNorm (data.step
    k) (data.step k).f + embeddingConst (data.step k) * ‖h01ValueL n_prev‖ := fun k n_prev =>
    (existsUnique_isWeakTimeDiscreteStepSol hΩ (data.step k) (assum k) n_prev).exists
  choose nextSol hnextSol using hstep
  let stepFn : ℕ → H01 d Ω → H01 d Ω := fun j prev => if h : j < M then nextSol ⟨j, h⟩ prev else
    prev
  let seq : ℕ → H01 d Ω := fun m => Nat.rec data.n0 stepFn m
  let n : Fin (M + 1) → H01 d Ω := fun k => seq k.1
  have hsucc_eq : ∀ k : Fin M, n k.succ = nextSol k (n k.castSucc) := fun k => by
    change stepFn k.1 (seq k.1) = nextSol k (seq k.1); dsimp [stepFn]
    exact dite_eq_left_of_eq_true (eq_true k.2)
  refine ⟨n, ⟨(isWeakTimeDiscreteIC_iff_eq _ _).mpr rfl, fun k => ?_⟩, ?_⟩
  · rw [hsucc_eq k]; exact hnextSol k (n k.castSucc)
  · rintro m ⟨hm0, hmstep⟩; have h0 : m 0 = n 0 := (isWeakTimeDiscreteIC_iff_eq _ _).mp hm0
    have hind : ∀ j : ℕ, (hj : j ≤ M) → m ⟨j, Nat.lt_succ_of_le hj⟩ = n ⟨j, Nat.lt_succ_of_le hj⟩ :=
      by
      intro j
      induction j with
      | zero => intro _; exact h0
      | succ j ih =>
        intro hj; have hjM : j < M := Nat.lt_of_succ_le hj; let k : Fin M := ⟨j, hjM⟩
        have hprev : m k.castSucc = n k.castSucc := ih hjM.le; have hm_k := (hmstep k).1
        rw [hprev] at hm_k
        have hn_k : IsWeakTimeDiscreteStepSol (data.step k) (assum k) (n k.castSucc) (n k.succ) :=
          by
          rw [hsucc_eq k]; exact (hnextSol k (n k.castSucc)).1
        exact isWeakTimeDiscreteStepSol_unique (data.step k) (assum k) hm_k hn_k
    funext ⟨j, hj⟩; exact hind j (Nat.le_of_lt_succ hj)
/-! ### Benchmark domain $\Omega = (0, 1)^3$: non-vacuity and errata counterexample -/
/-- Concrete benchmark `StepCoeff 3 unitCube3D` instance on $\Omega = (0, 1)^3$. -/
noncomputable def benchmarkStepCoeff3D : StepCoeff 3 unitCube3D :=
  { τ := 1 / 20, τ_pos := by norm_num, r := fun _ => 1, b := fun _ => 1 / 1000,
    α := fun _ => -1, g := fun _ => 1, f := 0, R := 1, R_pos := by norm_num,
    R_max := 1, R_max_nonneg := by norm_num, B_max := 1 / 1000, B_max_nonneg := by norm_num,
    α_max := 1, α_max_nonneg := by norm_num, G := 1, G_pos := by norm_num,
    G_max := 1, G_le_G_max := by norm_num, r_measurable := aestronglyMeasurable_const,
    r_bound := fun _ _ => by norm_num,
    r_l2_bound := fun u => by
      have h1 : ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u; rw [L2.inner_def] at h1
      have h2 : ∫ x, (1 : ℝ) * (u x * u x) ∂(domainMeasure unitCube3D) = ∫ x, ⟪u x, u x⟫_ℝ
        ∂(domainMeasure unitCube3D) := integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only; rw [one_mul, RCLike.inner_apply, conj_trivial, mul_comm])
      rw [h2, h1, one_mul, abs_of_nonneg (sq_nonneg _)],
    b_measurable := aestronglyMeasurable_const, b_bound := fun _ _ => by norm_num,
    α_measurable := aestronglyMeasurable_const, α_bound := fun _ _ => by norm_num,
    γ_pos := by norm_num, g_measurable := aestronglyMeasurable_const,
    g_symm := fun _ _ => Matrix.isSymm_one,
    g_elliptic := fun _ _ ζ => by
      have h := real_inner_self_eq_norm_sq ζ
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      rw [Matrix.one_mulVec, one_mul, h],
    g_upper := fun _ _ η ζ => by
      have h := abs_real_inner_le_norm ζ η
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mul_comm ‖ζ‖ ‖η‖] at h
      simpa only [Matrix.one_mulVec, one_mul] using h }
/-- Concrete benchmark `NonlinearAssum benchmarkStepCoeff3D` instance ($\Phi = 0$). -/
noncomputable def benchmarkNonlinearAssum3D : NonlinearAssum benchmarkStepCoeff3D :=
  { Φ := fun _ => 0, nonneg := fun _ _ => by simp, L := fun _ => 1, L_pos := fun _ _ => by norm_num,
    lipschitz := fun _ _ _ _ _ _ => by
      dsimp only; rw [sub_self]
      have h0 : energyOpNorm benchmarkStepCoeff3D 0 = 0 := by
        refine le_antisymm ?_ (energyOpNorm_nonneg _ _)
        refine csSup_le ⟨0, ⟨0, by simp, by simp [energyDualNorm_eq_energyNorm_rieszRep]⟩⟩ ?_
        rintro r ⟨v, _, rfl⟩; simp [energyDualNorm_eq_energyNorm_rieszRep]
      rw [h0, one_mul]; exact l1Norm_nonneg _,
    monotone := fun _ _ => by simp }
/-- If both $w \in H_{0,+}^1(\Omega)$ and $-w \in H_{0,+}^1(\Omega)$, then $w = 0$. -/
lemma eq_zero_of_mem_H01Nonneg_of_neg_mem_H01Nonneg {w : H01 d Ω} (hw : w ∈ H01Nonneg d Ω)
    (hneg : -w ∈ H01Nonneg d Ω) : w = 0 := by
  apply h01ValueL_injective; rw [map_zero]; rw [mem_H01Nonneg_iff] at hw hneg; rw [map_neg] at hneg
  apply Lp.ext
  filter_upwards [hw, hneg, Lp.coeFn_neg (h01ValueL w), Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with x
    hx1 hx2 hnegx hzerox
  rw [hnegx, Pi.neg_apply] at hx2; rw [hzerox, Pi.zero_apply]; linarith
/-- Every nonempty open domain $\Omega \subset \mathbb{R}^d$ admits a nonzero element of
$H_{0,+}^1(\Omega)$. -/
theorem exists_ne_zero_mem_H01Nonneg (hΩ : (Ω : Set (Euc d)).Nonempty) :
    ∃ w ∈ H01Nonneg d Ω, w ≠ 0 := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨g, hgs, hgc, hg, hg_Icc, hgx⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ω.isOpen.mem_nhds hx)
  let phi : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  let w : H01 d Ω := h01OfTestFunction phi
  refine ⟨w, ?_, h01OfTestFunction_ne_zero (x₀ := x) (by simp [phi, hgx])⟩
  rw [mem_H01Nonneg_iff]
  filter_upwards [h01ValueL_h01OfTestFunction_ae phi] with y hy
  rw [hy]; exact (hg_Icc (Set.mem_range_self y)).1
private lemma exists_cone_not_subspace_and_riesz_maximizer_outside_cone
    (hΩ : (Ω : Set (Euc d)).Nonempty) (c : StepCoeff d Ω) :
    ∃ w ∈ H01Nonneg d Ω, w ≠ 0 ∧ (2 : ℝ) • w ∈ H01Nonneg d Ω ∧
      w - (2 : ℝ) • w ∉ H01Nonneg d Ω ∧ -((energyNorm c w)⁻¹ • w) ∉ H01Nonneg d Ω ∧
      energyInner c (w - (2 : ℝ) • w) ((energyNorm c w)⁻¹ • w) <
        energyNorm c (w - (2 : ℝ) • w) := by
  have hex := exists_ne_zero_mem_H01Nonneg (d := d) (Ω := Ω) hΩ
  rcases hex with ⟨w, hw_cone, hw_ne⟩
  have h2w_cone : (2 : ℝ) • w ∈ H01Nonneg d Ω := smul_mem_H01Nonneg (by norm_num) hw_cone
  have hsub_eq : w - (2 : ℝ) • w = -w := by module
  have hneg_not_cone : -w ∉ H01Nonneg d Ω := fun hneg => hw_ne
    (eq_zero_of_mem_H01Nonneg_of_neg_mem_H01Nonneg hw_cone hneg)
  have hw_pos : 0 < energyNorm c w := energyNorm_pos_of_ne_zero c hw_ne
  have hv_pos_cone : (energyNorm c w)⁻¹ • w ∈ H01Nonneg d Ω :=
    smul_mem_H01Nonneg (inv_nonneg.mpr hw_pos.le) hw_cone
  have hv_pos_ne : (energyNorm c w)⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hw_pos.ne') hw_ne
  have hv_neg_not_cone : -((energyNorm c w)⁻¹ • w) ∉ H01Nonneg d Ω := fun hneg => hv_pos_ne
    (eq_zero_of_mem_H01Nonneg_of_neg_mem_H01Nonneg hv_pos_cone hneg)
  have hsub_not_cone : w - (2 : ℝ) • w ∉ H01Nonneg d Ω :=
    (congrArg (· ∉ H01Nonneg d Ω) hsub_eq).mpr hneg_not_cone
  have h_norm : energyNorm c (w - (2 : ℝ) • w) = energyNorm c w :=
    (congrArg (energyNorm c) hsub_eq).trans (energyNorm_neg c w)
  have h_inner : energyInner c (w - (2 : ℝ) • w) ((energyNorm c w)⁻¹ • w) = -energyNorm c w := by
    have h1 := congrArg (fun x => energyInner c x ((energyNorm c w)⁻¹ • w)) hsub_eq
    have h2 := energyInner_neg_left c w ((energyNorm c w)⁻¹ • w)
    have h3 := energyInner_smul_right c (energyNorm c w)⁻¹ w w
    have h4 : energyInner c w w = energyNorm c w * energyNorm c w :=
      (energyNorm_sq c w).symm.trans (sq (energyNorm c w))
    have h5 : -((energyNorm c w)⁻¹ * (energyNorm c w * energyNorm c w)) = -energyNorm c w := by
      field_simp [hw_pos.ne']
    exact h1.trans (h2.trans ((congrArg Neg.neg (h3.trans (congrArg (_ * ·) h4))).trans h5))
  refine ⟨w, hw_cone, hw_ne, h2w_cone, hsub_not_cone, hv_neg_not_cone, ?_⟩
  rw [h_inner, h_norm]; linarith
/-- **Erratum counterexample on $\Omega = (0, 1)^3$**. -/
theorem erratum_cone_not_subspace_and_riesz_maximizer_outside_cone_unitCube3D : ∃ w ∈ H01Nonneg 3
    unitCube3D, w ≠ 0 ∧ (2 : ℝ) • w ∈ H01Nonneg 3 unitCube3D ∧ w - (2 : ℝ) • w ∉ H01Nonneg 3
    unitCube3D ∧ -((energyNorm benchmarkStepCoeff3D w)⁻¹ • w) ∉ H01Nonneg 3 unitCube3D ∧ energyInner
    benchmarkStepCoeff3D (w - (2 : ℝ) • w) ((energyNorm benchmarkStepCoeff3D w)⁻¹ • w) < energyNorm
    benchmarkStepCoeff3D (w - (2 : ℝ) • w) :=
  exists_cone_not_subspace_and_riesz_maximizer_outside_cone nonempty_unitCube3D benchmarkStepCoeff3D
end Papers.arxiv_2102_04746
