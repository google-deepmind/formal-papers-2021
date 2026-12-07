module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushan He, Hongyuan Zha, Xiaojing Ye,
   "Influence Estimation and Maximization via Neural Mean-Field Dynamics", arXiv:2106.02608
   (v1), https://arxiv.org/abs/2106.02608. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02608.Defs
public import Papers.arxiv_2106_02608.JumpProcess
public import PaperLib.Dynamics.KoopmanOperator.Generator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid

/-!
# Mori-Zwanzig Memory Closure and Generalized Langevin Equations

Formalization under standard Lean axioms of Section 2.2 (`thm:mz`, `eq:mz`, `eq:dyson`,
`eq:liouville`, `eq:phi_ode`) and Appendix A.2 (`subsec:pf_mz`) of He, Zha, and Ye
(*Influence Estimation and Maximization via Neural Mean-Field Dynamics*):

1. **Operator Dyson identity & linear Koopman decomposition (`eq:dyson`, `eq:liouville`)**:
   - `dyson_identity_algebra` and `dyson_identity`: Duhamel/Dyson expansion of
     `NormedSpace.exp (t • L)` via the complementary projection `Q = id - P`.
   - `orthogonal_projection_exp_orthogonal_eq_zero` and `functional_eval_exp_orthogonal_eq_zero`:
     vanishing of the orthogonal dynamics under `P` and under any evaluation functional `ℓ`
     annihilating `Q` (corresponding to resolved initial values `e₀ = 0`).
   - `moriZwanzig_operator_gle`, `moriZwanzig_eval_gle`, `moriZwanzig_projected_ode`, and
     `moriZwanzig_projected_ode_of_zero_residual`: exact observable and projected-state GLEs.
   - `liouville_koopman_hasDerivAt`, `liouville_koopman_projected_drift`, and the finite-state
     CIC Markov Koopman instantiation `cicKoopman_dyson`, `cicKoopman_moriZwanzig_gle`,
     `nodeProb_moriZwanzig_gle`.

2. **Nonlinear phase-space Mori-Zwanzig GLE (`thm:mz`, `eq:mz`, `eq:phi_ode`, `subsec:pf_mz`)**:
   - `truncProj`, `orthProj`, and `mzMemoryKernel`: truncation projection `(P g)(x, e) = g(x, 0)`,
     complementary projection `(Q g)(x, e) = g(x, e) - g(x, 0)`, and memory kernel
     `K(τ, x) = (P L φ(τ))(x, 0)` built on canonical `ODE.koopmanGenerator`.
   - `orthDynamics_vanish_on_resolved`: vanishing of orthogonal dynamics along resolved states
     `(x, 0)`.
   - `nonlinear_moriZwanzig_gle`: exact nonlinear Mori-Zwanzig GLE on `X × Y` for any ODE
     `(x, e)' = F(x, e)` with `e 0 = 0`.
   - `thm_mz_cic`: exact CIC specialization of `thm:mz` (`eq:mz`) for `nodeProb A S` with drift
     `meanFieldDrift A (nodeProb A S t)` and memory integral over `mzMemoryKernel`.

3. **Non-vacuity witnesses**:
   - `moriZwanzig_nonvacuity`: nontrivial 2-node CIC instantiation of `cicKoopman_moriZwanzig_gle`.
   - `thm_mz_cic_fin3_nonvacuity`: zero-hypothesis 3-node directed-chain witness inhabiting
     `thm_mz_cic` with an explicit closed-form orthogonal dynamics `φ`, nonzero residual
     correlation `e_{1,2}(1) ≠ 0`, and nonzero memory integral at `t = 1`.
-/

namespace Papers.arxiv_2106_02608

open scoped Matrix

public section

section OperatorDysonMoriZwanzig

/-- General Banach-algebra Dyson (Duhamel) identity: for elements `A, B` of a complete normed
algebra over `ℝ` and `t : ℝ`,
`exp (t • (A + B)) = exp (t • A) + ∫ s in 0..t, exp (s • (A + B)) * B * exp ((t - s) • A)`. -/
theorem dyson_identity_algebra {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) (t : ℝ) :
    NormedSpace.exp (t • (A + B)) =
      NormedSpace.exp (t • A) +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp (s • (A + B)) * B * NormedSpace.exp ((t - s) • A) := by
  let g : ℝ → 𝔸 := fun s ↦ NormedSpace.exp (s • (A + B)) * NormedSpace.exp ((t - s) • A)
  let g' : ℝ → 𝔸 :=
    fun s ↦ NormedSpace.exp (s • (A + B)) * B * NormedSpace.exp ((t - s) • A)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g (g' s) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (A + B)))
        (NormedSpace.exp (s • (A + B)) * (A + B)) s :=
      hasDerivAt_exp_smul_const (A + B) s
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A))
        ((-1 : ℝ) • (A * NormedSpace.exp ((t - s) • A))) s :=
      (hasDerivAt_exp_smul_const' A (t - s)).scomp s hsub
    have hmul := h1.mul h2
    convert hmul using 1
    simp only [g', neg_smul, one_smul, mul_neg, mul_add, add_mul, mul_assoc]
    abel
  have hcont : Continuous g' := by
    have hc1 : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • (A + B))) :=
      (differentiable_exp_smul_const ℝ (A + B)).continuous
    have hc2 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_const.sub continuous_id)
    exact (hc1.mul continuous_const).mul hc2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 t)
  have hg0 : g 0 = NormedSpace.exp (t • A) := by
    simp [g, zero_smul, NormedSpace.exp_zero]
  have hgt : g t = NormedSpace.exp (t • (A + B)) := by
    simp [g, sub_self, zero_smul, NormedSpace.exp_zero]
  rw [hg0, hgt] at hint
  exact eq_add_of_sub_eq' hint.symm

section IdempotentLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For an idempotent projection `P`, `P ∘L (id - P) = 0`. -/
theorem idempotent_comp_complement {P : E →L[ℝ] E} (hP : P.comp P = P) :
    P.comp (ContinuousLinearMap.id ℝ E - P) = 0 := by
  ext v
  have hv : P (P v) = P v := DFunLike.congr_fun hP v
  simp [hv]

/-- For an idempotent projection `P`, `(id - P) ∘L P = 0`. -/
theorem complement_comp_idempotent {P : E →L[ℝ] E} (hP : P.comp P = P) :
    (ContinuousLinearMap.id ℝ E - P).comp P = 0 := by
  ext v
  have hv : P (P v) = P v := DFunLike.congr_fun hP v
  simp [hv]

end IdempotentLemmas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Operator Dyson identity (`eq:dyson`) for bounded linear operators `L, P : E →L[ℝ] E` with
complementary operator `Q = id - P`:
`exp (t • L) = exp (t • (Q ∘L L)) + ∫ s in 0..t, exp (s • L) * (P ∘L L) * exp ((t - s) • Q L)`.
-/
theorem dyson_identity (L P : E →L[ℝ] E) (t : ℝ) :
    let Q := ContinuousLinearMap.id ℝ E - P
    NormedSpace.exp (t • L) =
      NormedSpace.exp (t • (Q.comp L)) +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp (s • L) * (P.comp L) * NormedSpace.exp ((t - s) • (Q.comp L)) := by
  intro Q
  have hsplit : Q.comp L + P.comp L = L := by
    ext v
    simp [Q]
  simpa [hsplit] using dyson_identity_algebra (Q.comp L) (P.comp L) t

/-- Any bounded linear functional or operator `ℓ` annihilating `Q = id - P` (`ℓ ∘L Q = 0`, such
as evaluation at a resolved state `(x₀, 0)` with `e₀ = 0`) annihilates the entire orthogonal
dynamics `exp (t • (Q ∘L L)) (Q w)` for every `t : ℝ` and `w : E`. -/
theorem functional_eval_exp_orthogonal_eq_zero {L P : E →L[ℝ] E} {ℓ : E →L[ℝ] F}
    (hℓ : ℓ.comp (ContinuousLinearMap.id ℝ E - P) = 0) (w : E) (t : ℝ) :
    let Q := ContinuousLinearMap.id ℝ E - P
    ℓ (NormedSpace.exp (t • (Q.comp L)) (Q w)) = 0 := by
  intro Q
  let f : ℝ → F := fun s ↦ ℓ (NormedSpace.exp (s • (Q.comp L)) (Q w))
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (Q.comp L)))
        ((Q.comp L) * NormedSpace.exp (s • (Q.comp L))) s :=
      hasDerivAt_exp_smul_const' (Q.comp L) s
    have hvec : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (Q.comp L)) (Q w))
        (Q (L (NormedSpace.exp (s • (Q.comp L)) (Q w)))) s := by
      simpa [ContinuousLinearMap.mul_def] using hexp.clm_apply (hasDerivAt_const s (Q w))
    have hcomp := ℓ.hasFDerivAt.comp_hasDerivAt s hvec
    have hzero : ℓ (Q (L (NormedSpace.exp (s • (Q.comp L)) (Q w)))) = 0 :=
      DFunLike.congr_fun hℓ (L (NormedSpace.exp (s • (Q.comp L)) (Q w)))
    simpa [Function.comp_def, f, hzero] using hcomp
  have hf_diff : Differentiable ℝ f := fun s ↦ (hf_deriv s).differentiableAt
  have hf_const : f t = f 0 :=
    is_const_of_deriv_eq_zero hf_diff (fun s ↦ (hf_deriv s).deriv) t 0
  have hf0 : f 0 = 0 := by
    have hℓQ : ∀ u : E, ℓ (Q u) = 0 := DFunLike.congr_fun hℓ
    simp [f, zero_smul, NormedSpace.exp_zero, hℓQ w]
  exact hf_const.trans hf0

/-- Under an idempotent projection `P`, the projected orthogonal dynamics
`P (exp (t • (Q ∘L L)) (Q w))` vanishes identically (`eq:phi_ode` in `subsec:pf_mz`). -/
theorem orthogonal_projection_exp_orthogonal_eq_zero {L P : E →L[ℝ] E} (hP : P.comp P = P)
    (w : E) (t : ℝ) :
    let Q := ContinuousLinearMap.id ℝ E - P
    P (NormedSpace.exp (t • (Q.comp L)) (Q w)) = 0 :=
  functional_eval_exp_orthogonal_eq_zero (idempotent_comp_complement hP) w t

/-- Operator-level Mori-Zwanzig generalized Langevin decomposition (`eq:z_ode_equiv2`) for the
evolution `s ↦ exp (s • L) g` of an observable `g : E` under bounded linear generator `L`. -/
theorem moriZwanzig_operator_gle (L P : E →L[ℝ] E) (g : E) (t : ℝ) :
    let Q := ContinuousLinearMap.id ℝ E - P
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) g)
      (NormedSpace.exp (t • L) (P (L g)) +
        NormedSpace.exp (t • (Q.comp L)) (Q (L g)) +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp (s • L)
            (P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L g)))))) t := by
  intro Q
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L))
      (NormedSpace.exp (t • L) * L) t :=
    hasDerivAt_exp_smul_const L t
  have hvec : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) g)
      ((NormedSpace.exp (t • L) * L) g) t := by
    simpa using hexp.clm_apply (hasDerivAt_const t g)
  have hsplit : L g = P (L g) + Q (L g) := by
    simp [Q]
  have hdyson_apply :
      NormedSpace.exp (t • L) (Q (L g)) =
        NormedSpace.exp (t • (Q.comp L)) (Q (L g)) +
          (∫ s in (0 : ℝ)..t,
            NormedSpace.exp (s • L) * (P.comp L) *
              NormedSpace.exp ((t - s) • (Q.comp L))) (Q (L g)) := by
    simpa [Q] using DFunLike.congr_fun (dyson_identity L P t) (Q (L g))
  have hint_cont : Continuous (fun s : ℝ ↦
      NormedSpace.exp (s • L) * (P.comp L) * NormedSpace.exp ((t - s) • (Q.comp L))) := by
    have hc1 : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • L)) :=
      (differentiable_exp_smul_const ℝ L).continuous
    have hc2 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • (Q.comp L))) :=
      (differentiable_exp_smul_const ℝ (Q.comp L)).continuous.comp
        (continuous_const.sub continuous_id)
    exact (hc1.mul continuous_const).mul hc2
  have hint_apply :
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp (s • L) * (P.comp L) * NormedSpace.exp ((t - s) • (Q.comp L))) (Q (L g)) =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp (s • L) (P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L g))))) := by
    simpa [ContinuousLinearMap.mul_def] using
      ContinuousLinearMap.intervalIntegral_apply (hint_cont.intervalIntegrable 0 t) (Q (L g))
  convert hvec using 1
  calc
    NormedSpace.exp (t • L) (P (L g)) + NormedSpace.exp (t • (Q.comp L)) (Q (L g)) +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp (s • L) (P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L g)))))
      = NormedSpace.exp (t • L) (P (L g)) +
          (NormedSpace.exp (t • (Q.comp L)) (Q (L g)) +
            (∫ s in (0 : ℝ)..t,
              NormedSpace.exp (s • L) * (P.comp L) *
                NormedSpace.exp ((t - s) • (Q.comp L))) (Q (L g))) := by
        rw [← hint_apply, add_assoc]
    _ = NormedSpace.exp (t • L) (P (L g)) + NormedSpace.exp (t • L) (Q (L g)) := by
        rw [← hdyson_apply]
    _ = NormedSpace.exp (t • L) (P (L g) + Q (L g)) := by
        rw [← ContinuousLinearMap.map_add]
    _ = (NormedSpace.exp (t • L) * L) g := by
        rw [← hsplit]
        rfl

/-- Exact Mori-Zwanzig generalized Langevin equation (`thm:mz`, `eq:mz`, `eq:mz_full`) for an
observable `g : E` evaluated at an initial functional `ℓ : E →L[ℝ] F` annihilating `Q = id - P`
(i.e. `ℓ ∘L Q = 0`, representing evaluation at a resolved initial state `(x₀, 0)` with `e₀ = 0`).
In this case the orthogonal noise term vanishes identically. -/
theorem moriZwanzig_eval_gle [CompleteSpace F] {L P : E →L[ℝ] E} {ℓ : E →L[ℝ] F}
    (hℓ : ℓ.comp (ContinuousLinearMap.id ℝ E - P) = 0) (g : E) (t : ℝ) :
    let Q := ContinuousLinearMap.id ℝ E - P
    HasDerivAt (fun s : ℝ ↦ ℓ (NormedSpace.exp (s • L) g))
      (ℓ (NormedSpace.exp (t • L) (P (L g))) +
        ∫ s in (0 : ℝ)..t,
          ℓ (NormedSpace.exp (s • L) (P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L g)))))))
      t := by
  intro Q
  have hgle := ℓ.hasFDerivAt.comp_hasDerivAt t (moriZwanzig_operator_gle L P g t)
  have hnoise : ℓ (NormedSpace.exp (t • (Q.comp L)) (Q (L g))) = 0 :=
    functional_eval_exp_orthogonal_eq_zero hℓ (L g) t
  have hint_cont : Continuous (fun s : ℝ ↦
      NormedSpace.exp (s • L) (P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L g)))))) := by
    have hc1 : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • L)) :=
      (differentiable_exp_smul_const ℝ L).continuous
    have hc2 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • (Q.comp L))) :=
      (differentiable_exp_smul_const ℝ (Q.comp L)).continuous.comp
        (continuous_const.sub continuous_id)
    exact hc1.clm_apply ((P.comp L).continuous.comp (hc2.clm_apply continuous_const))
  have hcomm :=
    ContinuousLinearMap.intervalIntegral_comp_comm ℓ
      (hint_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  refine hgle.congr_deriv ?_
  dsimp only [Q]
  rw [map_add, map_add, hnoise, add_zero, hcomm]

/-- Projected state-space Mori-Zwanzig generalized Langevin equation for linear dynamics
`z(t) = exp (t • L) z₀`: the resolved component `P (z t)` satisfies a closed integro-differential
equation in terms of `P (z s)` plus the orthogonal noise `P (L (exp (t • Q L) (Q z₀)))`. -/
theorem moriZwanzig_projected_ode (L P : E →L[ℝ] E) (z₀ : E) (t : ℝ) :
    let Q := ContinuousLinearMap.id ℝ E - P
    let z : ℝ → E := fun s ↦ NormedSpace.exp (s • L) z₀
    HasDerivAt (fun s : ℝ ↦ P (z s))
      (P (L (P (z t))) + P (L (NormedSpace.exp (t • (Q.comp L)) (Q z₀))) +
        ∫ s in (0 : ℝ)..t,
          P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L (P (z s))))))) t := by
  intro Q z
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (L (z s)) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • L))
        (L * NormedSpace.exp (s • L)) s :=
      hasDerivAt_exp_smul_const' L s
    simpa [z, ContinuousLinearMap.mul_def] using hexp.clm_apply (hasDerivAt_const s z₀)
  have hpz : HasDerivAt (fun s : ℝ ↦ P (z s)) (P (L (z t))) t :=
    P.hasFDerivAt.comp_hasDerivAt t (hz_deriv t)
  let w : ℝ → E := fun s ↦ NormedSpace.exp ((t - s) • (Q.comp L)) (Q (z s))
  let w' : ℝ → E := fun s ↦ NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L (P (z s))))
  have hw_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt w (w' s) s := by
    intro s _
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • (Q.comp L)))
        ((-1 : ℝ) • (NormedSpace.exp ((t - s) • (Q.comp L)) * (Q.comp L))) s :=
      (hasDerivAt_exp_smul_const (Q.comp L) (t - s)).scomp s hsub
    have hqz : HasDerivAt (fun u : ℝ ↦ Q (z u)) (Q (L (z s))) s :=
      Q.hasFDerivAt.comp_hasDerivAt s (hz_deriv s)
    have happ := hexp.clm_apply hqz
    convert happ using 1
    have hlin : Q (L (z s)) - Q (L (Q (z s))) = Q (L (P (z s))) := by
      calc
        Q (L (z s)) - Q (L (Q (z s)))
          = Q (L (z s - Q (z s))) := by rw [← map_sub, ← map_sub]
        _ = Q (L (P (z s))) := by simp [Q]
    simp only [w', neg_smul, one_smul, neg_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    rw [add_comm, ← sub_eq_add_neg, ← map_sub, hlin]
  have hw'_cont : Continuous w' := by
    have hc1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • (Q.comp L))) :=
      (differentiable_exp_smul_const ℝ (Q.comp L)).continuous.comp
        (continuous_const.sub continuous_id)
    have hc2 : Continuous z :=
      (differentiable_exp_smul_const ℝ L).continuous.clm_apply continuous_const
    exact hc1.clm_apply ((Q.comp (L.comp P)).continuous.comp hc2)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv
    (hw'_cont.intervalIntegrable 0 t)
  have hwt : w t = Q (z t) := by
    simp [w, sub_self, zero_smul, NormedSpace.exp_zero]
  have hw0 : w 0 = NormedSpace.exp (t • (Q.comp L)) (Q z₀) := by
    simp [w, z, zero_smul, NormedSpace.exp_zero]
  have hQz : Q (z t) = NormedSpace.exp (t • (Q.comp L)) (Q z₀) + ∫ s in (0 : ℝ)..t, w' s := by
    rw [hwt, hw0] at hint
    exact eq_add_of_sub_eq' hint.symm
  have hcomm :=
    ContinuousLinearMap.intervalIntegral_comp_comm (P.comp L)
      (hw'_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  refine hpz.congr_deriv ?_
  have hz_split : z t = P (z t) + Q (z t) := by simp [Q]
  exact (calc
    P (L (P (z t))) + P (L (NormedSpace.exp (t • (Q.comp L)) (Q z₀))) +
        ∫ s in (0 : ℝ)..t, P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L (P (z s))))))
      = P (L (P (z t))) + (P (L (NormedSpace.exp (t • (Q.comp L)) (Q z₀))) +
          P (L (∫ s in (0 : ℝ)..t, w' s))) := by
        rw [add_assoc]
        exact congrArg
          (fun u ↦ P (L (P (z t))) + (P (L (NormedSpace.exp (t • (Q.comp L)) (Q z₀))) + u))
          (by simpa [w'] using hcomm)
    _ = P (L (P (z t))) + P (L (Q (z t))) := by
        rw [← map_add P, ← map_add L, ← hQz]
    _ = P (L (P (z t) + Q (z t))) := by
        rw [← map_add P, ← map_add L]
    _ = P (L (z t)) := by
        rw [← hz_split]).symm

/-- When the initial condition lies in the resolved subspace (`(id - P) z₀ = 0`, corresponding
to `e₀ = 0`), the orthogonal fluctuation term vanishes in `moriZwanzig_projected_ode`. -/
theorem moriZwanzig_projected_ode_of_zero_residual {L P : E →L[ℝ] E} {z₀ : E}
    (hQ : (ContinuousLinearMap.id ℝ E - P) z₀ = 0) (t : ℝ) :
    let Q := ContinuousLinearMap.id ℝ E - P
    let z : ℝ → E := fun s ↦ NormedSpace.exp (s • L) z₀
    HasDerivAt (fun s : ℝ ↦ P (z s))
      (P (L (P (z t))) +
        ∫ s in (0 : ℝ)..t,
          P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L (P (z s))))))) t := by
  simpa [hQ] using moriZwanzig_projected_ode L P z₀ t

end OperatorDysonMoriZwanzig

section MatrixExpHelpers

open scoped Matrix.Norms.Operator

private lemma toCLM_toLin'_exp {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    (Matrix.toLin' (NormedSpace.exp M)).toContinuousLinearMap =
      NormedSpace.exp ((Matrix.toLin' M).toContinuousLinearMap) := by
  let e : Matrix V V ℝ →ₐ[ℝ] ((V → ℝ) →L[ℝ] (V → ℝ)) :=
    (Module.End.toContinuousLinearMap (V → ℝ)).toAlgHom.comp
      (Matrix.toLinAlgEquiv' (n := V) (R := ℝ)).toAlgHom
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hexp : e (NormedSpace.exp M) = NormedSpace.exp (e M) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) e he_cont M
      ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix V V ℝ)).symm ▸ edist_lt_top _ _)
  have he_apply : ∀ X : Matrix V V ℝ, e X = (Matrix.toLin' X).toContinuousLinearMap := fun _ ↦ rfl
  simpa [he_apply] using hexp

end MatrixExpHelpers

section LiouvilleAndCICKoopman

/-- Liouville/Koopman identity (`eq:liouville`, `eq:semigroup`): along a trajectory `z` solving
`z'(t) = F(z(t))`, any observable `g : Z → ℝ` differentiable at `z t` satisfies
`(d/dt) g(z(t)) = (Dg (z t)) (F (z t))`. -/
theorem liouville_koopman_hasDerivAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Z → Z} {z : ℝ → Z} {g : Z → ℝ} {Dg : Z →L[ℝ] ℝ} {t : ℝ}
    (hz : HasDerivAt z (F (z t)) t) (hg : HasFDerivAt g Dg (z t)) :
    HasDerivAt (fun s : ℝ ↦ g (z s)) (Dg (F (z t))) t :=
  hg.comp_hasDerivAt t hz

/-- Under the truncation projection `(P g)(x, e) = g(x, 0)` on `X × Y`, the projected Liouville
derivative of a resolved coordinate functional `g(x, e) = φ x` depends only on the `e = 0` drift
`F₁(x, 0)`, matching `P L x = f(x; A)` in `thm:mz`. -/
theorem liouville_koopman_projected_drift {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × Y → X × Y) {φ : X → ℝ} {Dφ : X →L[ℝ] ℝ} (x : X)
    (hφ : HasFDerivAt φ Dφ x) :
    let g : X × Y → ℝ := fun p ↦ φ p.1
    fderiv ℝ g (x, (0 : Y)) (F (x, 0)) = Dφ (F (x, 0)).1 := by
  intro g
  have hg : HasFDerivAt g (Dφ.comp (ContinuousLinearMap.fst ℝ X Y)) (x, (0 : Y)) :=
    hφ.comp (x, (0 : Y)) (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt
  rw [hg.fderiv]
  rfl

section EvalDef

variable {V : Type*}

/-- Evaluation functional on `(V → Bool) → ℝ` at the seed configuration `sourceConfig S`. -/
noncomputable def cicStateEval (S : Finset V) : ((V → Bool) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (sourceConfig S)

lemma cicStateEval_def (S : Finset V) :
    cicStateEval S = ContinuousLinearMap.proj (sourceConfig S) := by
  unfold cicStateEval; rfl

@[simp]
lemma cicStateEval_apply (S : Finset V) (g : (V → Bool) → ℝ) :
    cicStateEval S g = g (sourceConfig S) := by
  unfold cicStateEval; rfl

end EvalDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bounded linear Koopman generator on configuration observables `(V → Bool) → ℝ` induced by
the continuous-time independent cascade Markov generator `cicGenerator A`. -/
noncomputable def cicKoopmanOp (A : Matrix V V ℝ) :
    ((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ) :=
  (Matrix.toLin' (cicGenerator A)).toContinuousLinearMap

lemma cicKoopmanOp_def (A : Matrix V V ℝ) :
    cicKoopmanOp A = (Matrix.toLin' (cicGenerator A)).toContinuousLinearMap := by
  unfold cicKoopmanOp; rfl

@[simp]
lemma cicKoopmanOp_apply (A : Matrix V V ℝ) (g : (V → Bool) → ℝ) (ξ : V → Bool) :
    cicKoopmanOp A g ξ = ((cicGenerator A) *ᵥ g) ξ := by
  unfold cicKoopmanOp; rfl

/-- The matrix exponential semigroup of `cicGenerator A` agrees with the bounded-operator
exponential of `cicKoopmanOp A`. -/
theorem exp_cicKoopmanOp_eq_mulVec (A : Matrix V V ℝ) (t : ℝ) (g : (V → Bool) → ℝ) :
    NormedSpace.exp (t • cicKoopmanOp A) g =
      (NormedSpace.exp (t • cicGenerator A)) *ᵥ g := by
  set Q : Matrix (V → Bool) (V → Bool) ℝ := cicGenerator A
  have he : (Matrix.toLin' (t • Q)).toContinuousLinearMap = t • cicKoopmanOp A := by
    rw [cicKoopmanOp_def, map_smul, map_smul]
  have hexp := (toCLM_toLin'_exp (t • Q)).symm
  rw [he] at hexp
  have hval := DFunLike.congr_fun hexp g
  simpa [Q, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using hval

/-- Expectation of any configuration observable `g` under the exact CIC distribution
`stateProb A S t` equals the Koopman semigroup evaluated at `sourceConfig S`. -/
theorem cicStateEval_exp_eq_sum_stateProb (A : Matrix V V ℝ) (S : Finset V) (t : ℝ)
    (g : (V → Bool) → ℝ) :
    cicStateEval S (NormedSpace.exp (t • cicKoopmanOp A) g) =
      ∑ ξ : V → Bool, stateProb A S t ξ * g ξ := by
  rw [cicStateEval_apply, exp_cicKoopmanOp_eq_mulVec, stateProb_def]
  set Q : Matrix (V → Bool) (V → Bool) ℝ := cicGenerator A
  have hsum :
      ∑ ξ : V → Bool, ((NormedSpace.exp (t • Qᵀ)) *ᵥ initDist S) ξ * g ξ =
        dotProduct ((NormedSpace.exp (t • Qᵀ)) *ᵥ initDist S) g :=
    rfl
  change ((NormedSpace.exp (t • Q)) *ᵥ g) (sourceConfig S) =
    ∑ ξ : V → Bool, ((NormedSpace.exp (t • Qᵀ)) *ᵥ initDist S) ξ * g ξ
  rw [hsum, _root_.dotProduct_comm, ← Matrix.transpose_smul, Matrix.exp_transpose,
    Matrix.dotProduct_transpose_mulVec]
  rw [dotProduct, Finset.sum_eq_single (sourceConfig S)]
  · simp
  · intro ξ _ hne
    simp [initDist_of_ne hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Dyson identity specialized to the exact CIC Markov Koopman operator `cicKoopmanOp A`. -/
theorem cicKoopman_dyson (A : Matrix V V ℝ)
    (P : (((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ))) (t : ℝ) :
    let Q := ContinuousLinearMap.id ℝ ((V → Bool) → ℝ) - P
    NormedSpace.exp (t • cicKoopmanOp A) =
      NormedSpace.exp (t • (Q.comp (cicKoopmanOp A))) +
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp (s • cicKoopmanOp A) * (P.comp (cicKoopmanOp A)) *
            NormedSpace.exp ((t - s) • (Q.comp (cicKoopmanOp A))) :=
  dyson_identity (cicKoopmanOp A) P t

/-- Exact Mori-Zwanzig generalized Langevin equation for the expected observable
`t ↦ ∑ ξ, stateProb A S t ξ * g ξ` of the CIC jump process under any projection `P` preserving
evaluation at `sourceConfig S` (`∀ g, P g (sourceConfig S) = g (sourceConfig S)`). -/
theorem cicKoopman_moriZwanzig_gle (A : Matrix V V ℝ) (S : Finset V)
    (P : (((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ)))
    (hP : ∀ h : (V → Bool) → ℝ, P h (sourceConfig S) = h (sourceConfig S))
    (g : (V → Bool) → ℝ) (t : ℝ) :
    let L := cicKoopmanOp A
    let Q := ContinuousLinearMap.id ℝ ((V → Bool) → ℝ) - P
    HasDerivAt (fun s : ℝ ↦ ∑ ξ : V → Bool, stateProb A S s ξ * g ξ)
      (cicStateEval S (NormedSpace.exp (t • L) (P (L g))) +
        ∫ s in (0 : ℝ)..t,
          cicStateEval S
            (NormedSpace.exp (s • L) (P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L g)))))))
      t := by
  intro L Q
  have hℓ : (cicStateEval S).comp (ContinuousLinearMap.id ℝ ((V → Bool) → ℝ) - P) = 0 := by
    ext h
    simp [hP h]
  have hgle := moriZwanzig_eval_gle (L := cicKoopmanOp A) hℓ g t
  have hfun : (fun s : ℝ ↦ cicStateEval S (NormedSpace.exp (s • cicKoopmanOp A) g)) =
      (fun s : ℝ ↦ ∑ ξ : V → Bool, stateProb A S s ξ * g ξ) := by
    ext s
    exact cicStateEval_exp_eq_sum_stateProb A S s g
  rwa [hfun] at hgle

/-- Linear Markov-Koopman operator decomposition on configuration observables for each marginal
node infection probability `nodeProb A S · i` (distinct from the nonlinear phase-space GLE
`thm_mz_cic`). -/
theorem nodeProb_moriZwanzig_gle (A : Matrix V V ℝ) (S : Finset V)
    (P : (((V → Bool) → ℝ) →L[ℝ] ((V → Bool) → ℝ)))
    (hP : ∀ h : (V → Bool) → ℝ, P h (sourceConfig S) = h (sourceConfig S))
    (i : V) (t : ℝ) :
    let g : (V → Bool) → ℝ := fun ξ ↦ if ξ i = true then 1 else 0
    let L := cicKoopmanOp A
    let Q := ContinuousLinearMap.id ℝ ((V → Bool) → ℝ) - P
    HasDerivAt (fun s : ℝ ↦ nodeProb A S s i)
      (cicStateEval S (NormedSpace.exp (t • L) (P (L g))) +
        ∫ s in (0 : ℝ)..t,
          cicStateEval S
            (NormedSpace.exp (s • L)
              (P (L (NormedSpace.exp ((t - s) • (Q.comp L)) (Q (L g))))))) t := by
  intro g L Q
  have hgle := cicKoopman_moriZwanzig_gle A S P hP g t
  have hfun : (fun s : ℝ ↦ nodeProb A S s i) =
      fun s : ℝ ↦ ∑ ξ : V → Bool, stateProb A S s ξ * g ξ := by
    ext s
    rw [nodeProb_def, subsetMoment_def]
    simp [g]
  rwa [← hfun] at hgle

end LiouvilleAndCICKoopman

section NonlinearMoriZwanzigGLE

/-- Truncation projection `(P g)(x, e) = g(x, 0)` onto the resolved component `x : X`. -/
def truncProj {X Y E : Type*} [Zero Y] (g : X × Y → E) (z : X × Y) : E :=
  g (z.1, 0)

lemma truncProj_def {X Y E : Type*} [Zero Y] (g : X × Y → E) :
    truncProj g = fun z ↦ g (z.1, 0) := by
  unfold truncProj; rfl

@[simp]
lemma truncProj_apply {X Y E : Type*} [Zero Y] (g : X × Y → E) (z : X × Y) :
    truncProj g z = g (z.1, 0) := by
  unfold truncProj; rfl

lemma truncProj_idem {X Y E : Type*} [Zero Y] (g : X × Y → E) :
    truncProj (truncProj g) = truncProj g := by
  ext z
  simp

/-- Complementary orthogonal projection `(Q g)(x, e) = g(x, e) - g(x, 0)`. -/
def orthProj {X Y E : Type*} [Zero Y] [Sub E] (g : X × Y → E) (z : X × Y) : E :=
  g z - g (z.1, 0)

lemma orthProj_def {X Y E : Type*} [Zero Y] [Sub E] (g : X × Y → E) :
    orthProj g = fun z ↦ g z - g (z.1, 0) := by
  unfold orthProj; rfl

@[simp]
lemma orthProj_apply {X Y E : Type*} [Zero Y] [Sub E] (g : X × Y → E) (z : X × Y) :
    orthProj g z = g z - g (z.1, 0) := by
  unfold orthProj; rfl

lemma orthProj_zero_snd {X Y E : Type*} [Zero Y] [AddGroup E] (g : X × Y → E) (x : X) :
    orthProj g (x, 0) = 0 := by
  simp

lemma truncProj_orthProj {X Y E : Type*} [Zero Y] [AddGroup E] (g : X × Y → E) (z : X × Y) :
    truncProj (orthProj g) z = 0 := by
  simp

lemma truncProj_add_orthProj {X Y E : Type*} [Zero Y] [AddCommGroup E]
    (g : X × Y → E) (z : X × Y) :
    truncProj g z + orthProj g z = g z := by
  simp

/-- Mori-Zwanzig memory kernel `K(τ, x) = (L φ(τ))(x, 0)` built on the canonical
Lie-derivative Koopman generator `ODE.koopmanGenerator`. -/
noncomputable def mzMemoryKernel {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × Y → X × Y) (φ : ℝ → X × Y → X) (τ : ℝ) (x : X) : X :=
  ODE.koopmanGenerator F (φ τ) (x, 0)

lemma mzMemoryKernel_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × Y → X × Y) (φ : ℝ → X × Y → X) (τ : ℝ) :
    mzMemoryKernel F φ τ = fun x ↦ ODE.koopmanGenerator F (φ τ) (x, 0) := by
  unfold mzMemoryKernel; rfl

lemma mzMemoryKernel_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × Y → X × Y) (φ : ℝ → X × Y → X) (τ : ℝ) (x : X) :
    mzMemoryKernel F φ τ x = ODE.koopmanGenerator F (φ τ) (x, 0) := by
  unfold mzMemoryKernel; rfl

lemma mzMemoryKernel_eq_truncProj_koopmanGenerator {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × Y → X × Y) (φ : ℝ → X × Y → X) (τ : ℝ) (z : X × Y) :
    mzMemoryKernel F φ τ z.1 = truncProj (ODE.koopmanGenerator F (φ τ)) z := by
  rw [mzMemoryKernel_apply, truncProj_apply]

/-- Vanishing of orthogonal dynamics along resolved states `(x, 0)` (`eq:phi_ode`, `P φ = 0`):
if `φ 0 (x, 0) = 0` and `∂_τ φ(τ, (x, 0)) = (Q L φ(τ))(x, 0)`, then `φ t (x, 0) = 0` for all
`t : ℝ`. -/
theorem orthDynamics_vanish_on_resolved {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X × Y → X × Y} {φ : ℝ → X × Y → X} {x : X}
    (hφ0 : φ 0 (x, 0) = 0)
    (hφ_pde : ∀ τ : ℝ, HasDerivAt (fun r ↦ φ r (x, 0))
      (orthProj (ODE.koopmanGenerator F (φ τ)) (x, 0)) τ)
    (t : ℝ) :
    φ t (x, 0) = 0 := by
  have hzero : ∀ τ : ℝ, HasDerivAt (fun r ↦ φ r (x, 0)) 0 τ := fun τ ↦ by
    simpa [orthProj_zero_snd] using hφ_pde τ
  have hconst : φ t (x, 0) = φ 0 (x, 0) :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hzero τ).differentiableAt)
      (fun τ ↦ (hzero τ).deriv) t 0
  exact hconst.trans hφ0

/-- Exact nonlinear phase-space Mori-Zwanzig generalized Langevin equation on `X × Y` for any
ODE `(x, e)' = F(x, e)` starting from a resolved initial state `e 0 = 0`, with orthogonal
dynamics `φ` solving `∂_τ φ = Q L φ` and initial condition `φ 0 z = (F z).1 - (F (z.1, 0)).1`. -/
theorem nonlinear_moriZwanzig_gle {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X × Y → X × Y} {x : ℝ → X} {e : ℝ → Y}
    (he0 : e 0 = 0)
    (hz_ode : ∀ s : ℝ, HasDerivAt (fun r ↦ (x r, e r)) (F (x s, e s)) s)
    {φ : ℝ → X × Y → X}
    (hφ_init : ∀ z : X × Y, φ 0 z = (F z).1 - (F (z.1, 0)).1)
    (hφ_diff : ∀ τ s : ℝ, DifferentiableAt ℝ (Function.uncurry φ) (τ, (x s, e s)))
    (hφ_pde : ∀ τ s : ℝ,
      HasDerivAt (fun r ↦ φ r (x s, e s))
        (orthProj (ODE.koopmanGenerator F (φ τ)) (x s, e s)) τ)
    (hφ_pde_res : ∀ τ : ℝ,
      HasDerivAt (fun r ↦ φ r (x 0, 0))
        (orthProj (ODE.koopmanGenerator F (φ τ)) (x 0, 0)) τ)
    (t : ℝ)
    (hk_int : IntervalIntegrable (fun s ↦ mzMemoryKernel F φ (t - s) (x s))
      MeasureTheory.volume 0 t) :
    HasDerivAt x
      ((F (x t, 0)).1 + ∫ s in (0 : ℝ)..t, mzMemoryKernel F φ (t - s) (x s)) t := by
  let z : ℝ → X × Y := fun r ↦ (x r, e r)
  let ψ : ℝ → X := fun s ↦ φ (t - s) (z s)
  have hψ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt ψ (mzMemoryKernel F φ (t - s) (x s)) s := by
    intro s _
    set D : (ℝ × (X × Y)) →L[ℝ] X := fderiv ℝ (Function.uncurry φ) (t - s, z s)
    have hD : HasFDerivAt (Function.uncurry φ) D (t - s, z s) :=
      (hφ_diff (t - s) s).hasFDerivAt
    have htau_path : HasDerivAt (fun r : ℝ ↦ (r, z s)) ((1 : ℝ), (0 : X × Y)) (t - s) :=
      (hasDerivAt_id (t - s)).prodMk (hasDerivAt_const (t - s) (z s))
    have hD_tau : D ((1 : ℝ), (0 : X × Y)) =
        orthProj (ODE.koopmanGenerator F (φ (t - s))) (z s) :=
      (hD.comp_hasDerivAt (t - s) htau_path).unique (hφ_pde (t - s) s)
    have hD_space : HasFDerivAt (φ (t - s)) (D.comp (ContinuousLinearMap.inr ℝ ℝ (X × Y))) (z s) :=
      hD.comp (z s) (hasFDerivAt_prodMk_right (t - s) (z s))
    have hD_F : D ((0 : ℝ), F (z s)) = ODE.koopmanGenerator F (φ (t - s)) (z s) := by
      rw [ODE.koopmanGenerator_apply, hD_space.fderiv]
      rfl
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hpath : HasDerivAt (fun r : ℝ ↦ (t - r, z r)) ((-1 : ℝ), F (z s)) s :=
      hsub.prodMk (hz_ode s)
    have hcomp : HasDerivAt ψ (D ((-1 : ℝ), F (z s))) s := by
      simpa [Function.comp_def, ψ] using hD.comp_hasDerivAt s hpath
    refine hcomp.congr_deriv ?_
    have hvec : ((-1 : ℝ), F (z s)) = ((0 : ℝ), F (z s)) - ((1 : ℝ), (0 : X × Y)) := by
      ext <;> simp
    rw [hvec, map_sub, hD_F, hD_tau, orthProj_apply, mzMemoryKernel_apply]
    exact sub_sub_cancel (ODE.koopmanGenerator F (φ (t - s)) (z s))
      (ODE.koopmanGenerator F (φ (t - s)) (x s, 0))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hk_int
  have hφ0_res : φ 0 (x 0, 0) = 0 := by
    rw [hφ_init (x 0, 0), sub_self]
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, z, sub_zero, he0]
    exact orthDynamics_vanish_on_resolved hφ0_res hφ_pde_res t
  have hψt : ψ t = (F (x t, e t)).1 - (F (x t, 0)).1 := by
    simp only [ψ, z, sub_self]
    exact hφ_init (x t, e t)
  have hx_deriv : HasDerivAt x (F (x t, e t)).1 t :=
    (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt t (hz_ode t)
  refine hx_deriv.congr_deriv ?_
  rw [hint, hψt, hψ0, sub_zero]
  abel

/-- Exact nonlinear phase-space Mori-Zwanzig generalized Langevin equation (`thm:mz`, `eq:mz`)
for the continuous-time independent cascade marginal probabilities `nodeProb A S`:
`x'(t) = f(x(t); A) + ∫₀ᵗ K(t - s, x(s)) ds`, with `K(τ, x) = (P L φ(τ))(x, 0)`. -/
theorem thm_mz_cic {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : IsTransmissionMatrix A) (S : Finset V)
    {φ : ℝ → ((V → ℝ) × (Finset V → ℝ)) → (V → ℝ)}
    (hφ_init : ∀ z : (V → ℝ) × (Finset V → ℝ),
      φ 0 z = (cicMomentResidualDrift A z).1 - (cicMomentResidualDrift A (z.1, 0)).1)
    (hφ_diff : ∀ τ s : ℝ, DifferentiableAt ℝ (Function.uncurry φ)
      (τ, (nodeProb A S s, residualMoment A S s)))
    (hφ_pde : ∀ τ s : ℝ,
      HasDerivAt (fun r ↦ φ r (nodeProb A S s, residualMoment A S s))
        (orthProj (ODE.koopmanGenerator (cicMomentResidualDrift A) (φ τ))
          (nodeProb A S s, residualMoment A S s)) τ)
    (hφ_pde_res : ∀ τ : ℝ,
      HasDerivAt (fun r ↦ φ r (nodeProb A S 0, 0))
        (orthProj (ODE.koopmanGenerator (cicMomentResidualDrift A) (φ τ))
          (nodeProb A S 0, 0)) τ)
    (t : ℝ)
    (hk_int : IntervalIntegrable
      (fun s ↦ mzMemoryKernel (cicMomentResidualDrift A) φ (t - s) (nodeProb A S s))
      MeasureTheory.volume 0 t) :
    HasDerivAt (nodeProb A S)
      (meanFieldDrift A (nodeProb A S t) +
        ∫ s in (0 : ℝ)..t,
          mzMemoryKernel (cicMomentResidualDrift A) φ (t - s) (nodeProb A S s)) t := by
  have hgle := nonlinear_moriZwanzig_gle
    (F := cicMomentResidualDrift A)
    (x := nodeProb A S)
    (e := residualMoment A S)
    (funext (residualMoment_zero A S))
    (cicMomentResidual_hasDerivAt hA S)
    hφ_init hφ_diff hφ_pde hφ_pde_res t hk_int
  simpa [cicMomentResidualDrift_zero_fst] using hgle

/-- `C¹` nonlinear Mori-Zwanzig GLE deriving interval integrability of `mzMemoryKernel` and
resolved-state differentiation directly from `ContDiff ℝ 1 (Function.uncurry φ)` and
`Continuous F`. -/
theorem nonlinear_moriZwanzig_gle_of_contDiff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X × Y → X × Y} (hF_cont : Continuous F) {x : ℝ → X} {e : ℝ → Y}
    (he0 : e 0 = 0)
    (hz_ode : ∀ s : ℝ, HasDerivAt (fun r ↦ (x r, e r)) (F (x s, e s)) s)
    {φ : ℝ → X × Y → X}
    (hφ_init : ∀ z : X × Y, φ 0 z = (F z).1 - (F (z.1, 0)).1)
    (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_pde : ∀ τ s : ℝ,
      HasDerivAt (fun r ↦ φ r (x s, e s))
        (orthProj (ODE.koopmanGenerator F (φ τ)) (x s, e s)) τ)
    (t : ℝ) :
    HasDerivAt x
      ((F (x t, 0)).1 + ∫ s in (0 : ℝ)..t, mzMemoryKernel F φ (t - s) (x s)) t := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦
    ((ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt s (hz_ode s)).continuousAt
  have hk_cont : Continuous (fun s ↦ mzMemoryKernel F φ (t - s) (x s)) := by
    have hfd_cont : Continuous (fun p : ℝ × (X × Y) ↦ fderiv ℝ (Function.uncurry φ) p) :=
      hφ_cd.continuous_fderiv one_ne_zero
    have hpath : Continuous (fun s : ℝ ↦ (t - s, (x s, (0 : Y)))) :=
      (continuous_const.sub continuous_id).prodMk (hx_cont.prodMk continuous_const)
    have hvec : Continuous (fun s : ℝ ↦ F (x s, (0 : Y))) :=
      hF_cont.comp (hx_cont.prodMk continuous_const)
    have heq : (fun s : ℝ ↦ mzMemoryKernel F φ (t - s) (x s)) =
        fun s : ℝ ↦
          ((fderiv ℝ (Function.uncurry φ) (t - s, (x s, (0 : Y)))).comp
            (.inr ℝ ℝ (X × Y))) (F (x s, (0 : Y))) := by
      funext s
      rw [mzMemoryKernel_apply, ODE.koopmanGenerator_apply]
      have hD : HasFDerivAt (φ (t - s))
          ((fderiv ℝ (Function.uncurry φ) (t - s, (x s, (0 : Y)))).comp (.inr ℝ ℝ (X × Y)))
          (x s, (0 : Y)) :=
        ((hφ_cd.differentiable one_ne_zero) _).hasFDerivAt.comp (x s, (0 : Y))
          (hasFDerivAt_prodMk_right (t - s) (x s, (0 : Y)))
      rw [hD.fderiv]
    rw [heq]
    exact ((hfd_cont.comp hpath).clm_comp continuous_const).clm_apply hvec
  exact nonlinear_moriZwanzig_gle he0 hz_ode hφ_init
    (fun τ s ↦ (hφ_cd.differentiable one_ne_zero) _) hφ_pde
    (fun τ ↦ by simpa [he0] using hφ_pde τ 0) t (hk_cont.intervalIntegrable 0 t)

/-- `C¹` CIC nonlinear Mori-Zwanzig GLE (`thm:mz`, `eq:mz`) with interval integrability and
resolved-state PDE derived automatically from `ContDiff ℝ 1 (Function.uncurry φ)`. -/
theorem thm_mz_cic_of_contDiff {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : IsTransmissionMatrix A) (S : Finset V)
    {φ : ℝ → ((V → ℝ) × (Finset V → ℝ)) → (V → ℝ)}
    (hφ_init : ∀ z : (V → ℝ) × (Finset V → ℝ),
      φ 0 z = (cicMomentResidualDrift A z).1 - (cicMomentResidualDrift A (z.1, 0)).1)
    (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_pde : ∀ τ s : ℝ,
      HasDerivAt (fun r ↦ φ r (nodeProb A S s, residualMoment A S s))
        (orthProj (ODE.koopmanGenerator (cicMomentResidualDrift A) (φ τ))
          (nodeProb A S s, residualMoment A S s)) τ)
    (t : ℝ) :
    HasDerivAt (nodeProb A S)
      (meanFieldDrift A (nodeProb A S t) +
        ∫ s in (0 : ℝ)..t,
          mzMemoryKernel (cicMomentResidualDrift A) φ (t - s) (nodeProb A S s)) t := by
  simpa [cicMomentResidualDrift_zero_fst] using
    nonlinear_moriZwanzig_gle_of_contDiff (continuous_cicMomentResidualDrift A)
      (funext (residualMoment_zero A S)) (cicMomentResidual_hasDerivAt hA S)
      hφ_init hφ_cd hφ_pde t

/-- Exact `(2^n - n - 1)`-dimensional reduced CIC Mori-Zwanzig GLE (`thm:mz`, `eq:mz`) on
`(V → ℝ) × (ResidualSubset V → ℝ)`. -/
theorem thm_mz_cic_reduced {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : IsTransmissionMatrix A) (S : Finset V)
    {φ : ℝ → ((V → ℝ) × (ResidualSubset V → ℝ)) → (V → ℝ)}
    (hφ_init : ∀ z : (V → ℝ) × (ResidualSubset V → ℝ),
      φ 0 z =
        (cicMomentResidualReducedDrift A z).1 - (cicMomentResidualReducedDrift A (z.1, 0)).1)
    (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_pde : ∀ τ s : ℝ,
      HasDerivAt (fun r ↦ φ r (nodeProb A S s, residualMomentReduced A S s))
        (orthProj (ODE.koopmanGenerator (cicMomentResidualReducedDrift A) (φ τ))
          (nodeProb A S s, residualMomentReduced A S s)) τ)
    (t : ℝ) :
    HasDerivAt (nodeProb A S)
      (meanFieldDrift A (nodeProb A S t) +
        ∫ s in (0 : ℝ)..t,
          mzMemoryKernel (cicMomentResidualReducedDrift A) φ (t - s) (nodeProb A S s)) t := by
  simpa [cicMomentResidualReducedDrift_zero_fst] using
    nonlinear_moriZwanzig_gle_of_contDiff (continuous_cicMomentResidualReducedDrift A)
      (funext fun I ↦ (residualMomentReduced_apply A S 0 I).trans (residualMoment_zero A S I.1))
      (cicMomentResidualReduced_hasDerivAt hA S) hφ_init hφ_cd hφ_pde t

end NonlinearMoriZwanzigGLE

section NonVacuity

/-- Concrete non-vacuity witness instantiating the Dyson identity and exact linear
Markov-Koopman Mori-Zwanzig observable GLE (`cicKoopman_moriZwanzig_gle`) on a nontrivial
2-node CIC network with a nonzero transmission matrix `A` and nontrivial coordinate-truncating
projection `P`. -/
theorem moriZwanzig_nonvacuity :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (S : Finset (Fin 2))
      (P : (((Fin 2 → Bool) → ℝ) →L[ℝ] ((Fin 2 → Bool) → ℝ))),
      IsTransmissionMatrix A ∧
      A ≠ 0 ∧
      cicKoopmanOp A ≠ 0 ∧
      P.comp P = P ∧
      P ≠ 0 ∧
      P ≠ ContinuousLinearMap.id ℝ ((Fin 2 → Bool) → ℝ) ∧
      (∀ g, P g (sourceConfig S) = g (sourceConfig S)) ∧
      (∀ g t, HasDerivAt (fun s : ℝ ↦ ∑ ξ : Fin 2 → Bool, stateProb A S s ξ * g ξ)
        (cicStateEval S (NormedSpace.exp (t • cicKoopmanOp A) (P (cicKoopmanOp A g))) +
          ∫ s in (0 : ℝ)..t,
            cicStateEval S
              (NormedSpace.exp (s • cicKoopmanOp A)
                (P (cicKoopmanOp A
                  (NormedSpace.exp ((t - s) •
                    ((ContinuousLinearMap.id ℝ ((Fin 2 → Bool) → ℝ) - P).comp
                      (cicKoopmanOp A)))
                    ((ContinuousLinearMap.id ℝ ((Fin 2 → Bool) → ℝ) - P)
                      (cicKoopmanOp A g))))))) t) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let S : Finset (Fin 2) := {0}
  let P_lin : ((Fin 2 → Bool) → ℝ) →ₗ[ℝ] ((Fin 2 → Bool) → ℝ) :=
    { toFun := fun g ξ ↦ g (fun i ↦ if i = 0 then ξ 0 else false)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let P : (((Fin 2 → Bool) → ℝ) →L[ℝ] ((Fin 2 → Bool) → ℝ)) :=
    P_lin.toContinuousLinearMap
  have hA : IsTransmissionMatrix A := by
    rw [isTransmissionMatrix_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> simp [A]
    · fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_ne : A ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 1) 0
    simp [A] at this
  have hL_ne : cicKoopmanOp A ≠ 0 := by
    intro h0
    let ξ₀ : Fin 2 → Bool := fun i ↦ decide (i = 0)
    let g₁ : (Fin 2 → Bool) → ℝ := fun ξ ↦ if ξ 1 then 1 else 0
    have hval := congr_fun (DFunLike.congr_fun h0 g₁) ξ₀
    have hcalc : cicKoopmanOp A g₁ ξ₀ = 1 := by
      simp only [cicKoopmanOp_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ true)]
      · have hne : (fun _ : Fin 2 ↦ true) ≠ ξ₀ := by
          intro heq
          have := congr_fun heq 1
          simp [ξ₀] at this
        have hupd : (fun _ : Fin 2 ↦ true) = Function.update ξ₀ 1 true := by
          ext j
          fin_cases j <;> simp [ξ₀, Function.update]
        rw [cicGenerator_apply_of_ne A hne, hupd, Fin.sum_univ_two]
        have h0t : ξ₀ 0 = true := by simp [ξ₀]
        have h1f : ξ₀ 1 = false := by simp [ξ₀]
        simp [h0t, h1f, g₁, nodeInfectionRate_def, A, Fin.sum_univ_two]
      · intro η _ hη
        by_cases hη0 : η = ξ₀
        · subst hη0
          simp [g₁, ξ₀]
        · rw [cicGenerator_apply_of_ne A hη0]
          by_cases hη1 : η 1 = true
          · have hzero : (∑ i : Fin 2, if ξ₀ i = false ∧ η = Function.update ξ₀ i true
                then nodeInfectionRate A ξ₀ i else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              fin_cases i
              · simp [ξ₀]
              · split_ifs with hc
                · exfalso
                  apply hη
                  ext j
                  fin_cases j
                  · rw [hc.2]
                    simp [ξ₀, Function.update]
                  · exact hη1
                · rfl
            rw [hzero, zero_mul]
          · simp [g₁, hη1]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    simp [hcalc] at hval
  have hPP : P.comp P = P := by
    ext g ξ
    simp [P, P_lin, LinearMap.coe_toContinuousLinearMap']
  have hP0 : P ≠ 0 := by
    intro h0
    have := congr_fun (DFunLike.congr_fun h0 (fun _ ↦ 1)) (fun _ ↦ false)
    simp [P, P_lin, LinearMap.coe_toContinuousLinearMap'] at this
  have hPid : P ≠ ContinuousLinearMap.id ℝ ((Fin 2 → Bool) → ℝ) := by
    intro hid
    let g₁ : (Fin 2 → Bool) → ℝ := fun ξ ↦ if ξ 1 then 1 else 0
    have := congr_fun (DFunLike.congr_fun hid g₁) (fun _ ↦ true)
    simp [P, P_lin, LinearMap.coe_toContinuousLinearMap', g₁] at this
  have hPS : ∀ g, P g (sourceConfig S) = g (sourceConfig S) := by
    intro g
    have harg : (fun i : Fin 2 ↦ if i = 0 then sourceConfig S 0 else false) = sourceConfig S := by
      ext i
      fin_cases i <;> simp [S]
    change g (fun i : Fin 2 ↦ if i = 0 then sourceConfig S 0 else false) = g (sourceConfig S)
    rw [harg]
  exact ⟨A, S, P, hA, hA_ne, hL_ne, hPP, hP0, hPid, hPS,
    fun g t ↦ cicKoopman_moriZwanzig_gle A S P hPS g t⟩

section Fin3ChainNonVacuity

private def fin3ChainA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]]

private def fin3ChainS : Finset (Fin 3) := {0}

private noncomputable def fin3ChainPhi (τ : ℝ)
    (z : (Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) (i : Fin 3) : ℝ :=
  match i with
  | 0 => 0
  | 1 => -Real.exp (-(1 - z.1 0) * τ) * z.2 {0, 1}
  | 2 => -Real.exp (-τ - (1 - z.1 1) * (1 - Real.exp (-τ))) * z.2 {1, 2}

private lemma fin3ChainA_0 (j : Fin 3) : fin3ChainA 0 j = 0 := by fin_cases j <;> rfl
private lemma fin3ChainA_10 : fin3ChainA 1 0 = 1 := rfl
private lemma fin3ChainA_11 : fin3ChainA 1 1 = 0 := rfl
private lemma fin3ChainA_12 : fin3ChainA 1 2 = 0 := rfl
private lemma fin3ChainA_20 : fin3ChainA 2 0 = 0 := rfl
private lemma fin3ChainA_21 : fin3ChainA 2 1 = 1 := rfl
private lemma fin3ChainA_22 : fin3ChainA 2 2 = 0 := rfl
private lemma fin3Chain_src0 : sourceIndicator fin3ChainS 0 = 1 :=
  sourceIndicator_mem (Finset.mem_singleton_self 0)
private lemma fin3Chain_src1 : sourceIndicator fin3ChainS 1 = 0 :=
  sourceIndicator_notMem (by decide)
private lemma fin3Chain_src2 : sourceIndicator fin3ChainS 2 = 0 :=
  sourceIndicator_notMem (by decide)

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f 0 s) (s : ℝ) : f s = f 0 :=
  is_const_of_deriv_eq_zero (fun r ↦ (hf r).differentiableAt) (fun r ↦ (hf r).deriv) s 0

private lemma eq_zero_of_hasDerivAt_neg {f : ℝ → ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f (-f s) s) (hf0 : f 0 = 0) (s : ℝ) : f s = 0 := by
  have hg : ∀ r : ℝ, HasDerivAt (fun u ↦ Real.exp u * f u) 0 r := fun r ↦
    ((Real.hasDerivAt_exp r).fun_mul (hf r)).congr_deriv (by ring)
  exact (mul_eq_zero.mp ((eq_of_hasDerivAt_zero hg s).trans (by simp [hf0]))).resolve_left
    (Real.exp_ne_zero s)

private lemma fin3ChainA_isTransmissionMatrix : IsTransmissionMatrix fin3ChainA := by
  rw [isTransmissionMatrix_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> simp [fin3ChainA]
  · fin_cases i <;> fin_cases j <;> norm_num [fin3ChainA]

private lemma fin3Chain_nodeProb_zero (s : ℝ) : nodeProb fin3ChainA fin3ChainS s 0 = 1 := by
  have hd : ∀ r : ℝ, HasDerivAt (fun u ↦ nodeProb fin3ChainA fin3ChainS u 0) 0 r := fun r ↦
    (nodeProb_hasDerivAt fin3ChainA_isTransmissionMatrix fin3ChainS r 0).congr_deriv
      (by simp [meanFieldDrift_def, Matrix.mulVec, dotProduct, fin3ChainA_0])
  exact (eq_of_hasDerivAt_zero hd s).trans (by rw [nodeProb_zero, fin3Chain_src0])

private lemma fin3Chain_deriv_1 (r : ℝ) :
    HasDerivAt (fun u ↦ nodeProb fin3ChainA fin3ChainS u 1)
      (nodeProb fin3ChainA fin3ChainS r 0 - subsetMoment fin3ChainA fin3ChainS r {0, 1}) r := by
  rw [show (fun u ↦ nodeProb fin3ChainA fin3ChainS u 1) =
    fun u ↦ subsetMoment fin3ChainA fin3ChainS u {1} from funext fun u ↦ nodeProb_def _ _ u 1]
  refine (subsetMoment_hasDerivAt fin3ChainA fin3ChainS r ({1} : Finset (Fin 3))).congr_deriv ?_
  rw [Finset.sum_singleton, show ({1} : Finset (Fin 3)).erase 1 = ∅ by decide,
    show Finset.univ \ ({1} : Finset (Fin 3)) = {0, 2} by decide,
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  simp [fin3ChainA_10, fin3ChainA_12, nodeProb_def]

private lemma fin3Chain_deriv_01 (r : ℝ) :
    HasDerivAt (fun u ↦ subsetMoment fin3ChainA fin3ChainS u {0, 1})
      (nodeProb fin3ChainA fin3ChainS r 0 - subsetMoment fin3ChainA fin3ChainS r {0, 1}) r := by
  refine (subsetMoment_hasDerivAt fin3ChainA fin3ChainS r ({0, 1} : Finset (Fin 3))).congr_deriv ?_
  rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp [show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide,
    show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide,
    show Finset.univ \ ({0, 1} : Finset (Fin 3)) = {2} by decide,
    fin3ChainA_0, fin3ChainA_10, fin3ChainA_12, nodeProb_def]

private lemma fin3Chain_deriv_2 (r : ℝ) :
    HasDerivAt (fun u ↦ nodeProb fin3ChainA fin3ChainS u 2)
      (nodeProb fin3ChainA fin3ChainS r 1 - subsetMoment fin3ChainA fin3ChainS r {1, 2}) r := by
  rw [show (fun u ↦ nodeProb fin3ChainA fin3ChainS u 2) =
    fun u ↦ subsetMoment fin3ChainA fin3ChainS u {2} from funext fun u ↦ nodeProb_def _ _ u 2]
  refine (subsetMoment_hasDerivAt fin3ChainA fin3ChainS r ({2} : Finset (Fin 3))).congr_deriv ?_
  rw [Finset.sum_singleton, show ({2} : Finset (Fin 3)).erase 2 = ∅ by decide,
    show Finset.univ \ ({2} : Finset (Fin 3)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp [fin3ChainA_20, fin3ChainA_21, nodeProb_def]

private lemma fin3Chain_deriv_02 (r : ℝ) :
    HasDerivAt (fun u ↦ subsetMoment fin3ChainA fin3ChainS u {0, 2})
      (subsetMoment fin3ChainA fin3ChainS r {0, 1} -
        subsetMoment fin3ChainA fin3ChainS r {0, 1, 2}) r := by
  refine (subsetMoment_hasDerivAt fin3ChainA fin3ChainS r ({0, 2} : Finset (Fin 3))).congr_deriv ?_
  rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  simp [show ({0, 2} : Finset (Fin 3)).erase 0 = {2} by decide,
    show ({0, 2} : Finset (Fin 3)).erase 2 = {0} by decide,
    show Finset.univ \ ({0, 2} : Finset (Fin 3)) = {1} by decide,
    show insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} by decide,
    show insert (1 : Fin 3) ({0, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
    fin3ChainA_0, fin3ChainA_20, fin3ChainA_21]

private lemma fin3Chain_deriv_12 (r : ℝ) :
    HasDerivAt (fun u ↦ subsetMoment fin3ChainA fin3ChainS u {1, 2})
      ((subsetMoment fin3ChainA fin3ChainS r {0, 2} -
          subsetMoment fin3ChainA fin3ChainS r {0, 1, 2}) +
        (nodeProb fin3ChainA fin3ChainS r 1 -
          subsetMoment fin3ChainA fin3ChainS r {1, 2})) r := by
  refine (subsetMoment_hasDerivAt fin3ChainA fin3ChainS r ({1, 2} : Finset (Fin 3))).congr_deriv ?_
  rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  simp [show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide,
    show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide,
    show Finset.univ \ ({1, 2} : Finset (Fin 3)) = {0} by decide,
    fin3ChainA_10, fin3ChainA_12, fin3ChainA_20, fin3ChainA_21, nodeProb_def]

private lemma fin3Chain_deriv_012 (r : ℝ) :
    HasDerivAt (fun u ↦ subsetMoment fin3ChainA fin3ChainS u {0, 1, 2})
      ((subsetMoment fin3ChainA fin3ChainS r {0, 2} -
          subsetMoment fin3ChainA fin3ChainS r {0, 1, 2}) +
        (subsetMoment fin3ChainA fin3ChainS r {0, 1} -
          subsetMoment fin3ChainA fin3ChainS r {0, 1, 2})) r := by
  refine (subsetMoment_hasDerivAt fin3ChainA fin3ChainS r
      ({0, 1, 2} : Finset (Fin 3))).congr_deriv ?_
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [show Finset.univ \ ({0, 1, 2} : Finset (Fin 3)) = ∅ by decide, huniv, Fin.sum_univ_three]
  simp only [Finset.sum_empty, add_zero, ← huniv,
    show ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp [fin3ChainA_0, fin3ChainA_10, fin3ChainA_12, fin3ChainA_20, fin3ChainA_21]

private lemma fin3Chain_subsetMoment_01 (s : ℝ) :
    subsetMoment fin3ChainA fin3ChainS s {0, 1} = nodeProb fin3ChainA fin3ChainS s 1 := by
  refine sub_eq_zero.mp ((eq_of_hasDerivAt_zero (fun r ↦ by
    simpa [sub_self] using (fin3Chain_deriv_01 r).fun_sub (fin3Chain_deriv_1 r)) s).trans ?_)
  simp [subsetMoment_zero, nodeProb_zero, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    fin3Chain_src0, fin3Chain_src1]

private lemma fin3Chain_nodeProb_one (s : ℝ) :
    nodeProb fin3ChainA fin3ChainS s 1 = 1 - Real.exp (-s) := by
  refine sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg (f := fun u ↦
    nodeProb fin3ChainA fin3ChainS u 1 - (1 - Real.exp (-u))) (fun r ↦ ?_)
    (by simp [nodeProb_zero, fin3Chain_src1]) s)
  have hneg : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_neg r).exp
  have hexp : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-r)) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub hneg
  refine ((fin3Chain_deriv_1 r).fun_sub hexp).congr_deriv ?_
  rw [fin3Chain_nodeProb_zero r, fin3Chain_subsetMoment_01 r]; ring

private lemma fin3Chain_subsetMoment_012 (s : ℝ) :
    subsetMoment fin3ChainA fin3ChainS s {0, 1, 2} =
      subsetMoment fin3ChainA fin3ChainS s {1, 2} := by
  refine (sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg (fun r ↦
    ((fin3Chain_deriv_12 r).fun_sub (fin3Chain_deriv_012 r)).congr_deriv
      (by rw [fin3Chain_subsetMoment_01 r]; ring)) ?_ s)).symm
  have hz12 : ∏ i ∈ ({1, 2} : Finset (Fin 3)), sourceIndicator fin3ChainS i = 0 :=
    Finset.prod_eq_zero (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) fin3Chain_src2
  have hz012 : ∏ i ∈ ({0, 1, 2} : Finset (Fin 3)), sourceIndicator fin3ChainS i = 0 :=
    Finset.prod_eq_zero (by decide : (2 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3))) fin3Chain_src2
  simp [subsetMoment_zero, hz12, hz012]

private lemma fin3Chain_subsetMoment_02 (s : ℝ) :
    subsetMoment fin3ChainA fin3ChainS s {0, 2} = nodeProb fin3ChainA fin3ChainS s 2 := by
  refine sub_eq_zero.mp ((eq_of_hasDerivAt_zero (fun r ↦
    ((fin3Chain_deriv_02 r).fun_sub (fin3Chain_deriv_2 r)).congr_deriv
      (by rw [fin3Chain_subsetMoment_01 r, fin3Chain_subsetMoment_012 r]; ring)) s).trans ?_)
  simp [subsetMoment_zero, nodeProb_zero, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    fin3Chain_src0, fin3Chain_src2]

private lemma fin3Chain_subsetMoment_12 (s : ℝ) :
    subsetMoment fin3ChainA fin3ChainS s {1, 2} = nodeProb fin3ChainA fin3ChainS s 2 := by
  refine (sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg (fun r ↦
    ((fin3Chain_deriv_2 r).fun_sub (fin3Chain_deriv_12 r)).congr_deriv
      (by rw [fin3Chain_subsetMoment_02 r, fin3Chain_subsetMoment_012 r]; ring)) ?_ s)).symm
  simp [subsetMoment_zero, nodeProb_zero, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    fin3Chain_src1, fin3Chain_src2]

private lemma fin3Chain_nodeProb_two (s : ℝ) :
    nodeProb fin3ChainA fin3ChainS s 2 = 1 - (1 + s) * Real.exp (-s) := by
  refine sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg (f := fun u ↦
    nodeProb fin3ChainA fin3ChainS u 2 - (1 - (1 + u) * Real.exp (-u))) (fun r ↦ ?_)
    (by simp [nodeProb_zero, fin3Chain_src2]) s)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_neg r).exp
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id r)
  have hprod : HasDerivAt (fun u : ℝ ↦ 1 - (1 + u) * Real.exp (-u)) (r * Real.exp (-r)) r :=
    ((hasDerivAt_const r (1 : ℝ)).fun_sub (hlin.fun_mul hexp)).congr_deriv (by ring)
  refine ((fin3Chain_deriv_2 r).fun_sub hprod).congr_deriv ?_
  rw [fin3Chain_subsetMoment_12 r, fin3Chain_nodeProb_one r]; ring

private lemma fin3Chain_residuals (s : ℝ) :
    residualMoment fin3ChainA fin3ChainS s {0, 1} = 0 ∧
    residualMoment fin3ChainA fin3ChainS s {0, 2} = 0 ∧
    residualMoment fin3ChainA fin3ChainS s {0, 1, 2} =
      residualMoment fin3ChainA fin3ChainS s {1, 2} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [residualMoment_def, prodMoment_def, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      fin3Chain_subsetMoment_01 s, fin3Chain_nodeProb_zero s, one_mul, sub_self]
  · rw [residualMoment_def, prodMoment_def, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      fin3Chain_subsetMoment_02 s, fin3Chain_nodeProb_zero s, one_mul, sub_self]
  · rw [residualMoment_def, residualMoment_def, prodMoment_def, prodMoment_def,
      fin3Chain_subsetMoment_012 s, show ({0, 1, 2} : Finset (Fin 3)) = insert 0 {1, 2} from rfl,
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      fin3Chain_nodeProb_zero s, one_mul]

private lemma fin3Chain_exactResidualDrift_01 (x : Fin 3 → ℝ) (e : Finset (Fin 3) → ℝ) :
    exactResidualDrift fin3ChainA x e {0, 1} =
      x 0 * (1 - x 0) * (1 - x 1) - (1 - x 0) * e {0, 1} := by
  rw [exactResidualDrift_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp only [show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide,
    show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide,
    show Finset.univ \ ({0, 1} : Finset (Fin 3)) = {2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show ({1, 0} : Finset (Fin 3)) = {0, 1} by decide,
    Finset.sum_singleton, Finset.prod_singleton,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    reconstructedMoment_def, show ({0} : Finset (Fin 3)).card ≤ 1 by decide,
    show ¬ ({0, 1} : Finset (Fin 3)).card ≤ 1 by decide, ↓reduceIte,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), fin3ChainA_0, fin3ChainA_10, fin3ChainA_12]
  ring

private lemma fin3Chain_exactResidualDrift_12 (x : Fin 3 → ℝ) (e : Finset (Fin 3) → ℝ) :
    exactResidualDrift fin3ChainA x e {1, 2} =
      x 1 * (1 - x 1) * (1 - x 2) + e {0, 2} - e {0, 1, 2} - e {1, 2} +
        x 2 * e {0, 1} + x 1 * e {1, 2} := by
  have hprod012 : ∏ k ∈ ({0, 1, 2} : Finset (Fin 3)), x k = x 0 * (x 1 * x 2) := by
    rw [show ({0, 1, 2} : Finset (Fin 3)) = insert 0 {1, 2} from rfl,
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  rw [exactResidualDrift_def, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  simp only [show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide,
    show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide,
    show Finset.univ \ ({1, 2} : Finset (Fin 3)) = {0} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
    show ({1, 0} : Finset (Fin 3)) = {0, 1} by decide,
    show ({2, 1} : Finset (Fin 3)) = {1, 2} by decide,
    Finset.sum_singleton, Finset.prod_singleton,
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    reconstructedMoment_def, show ({1} : Finset (Fin 3)).card ≤ 1 by decide,
    show ¬ ({0, 2} : Finset (Fin 3)).card ≤ 1 by decide,
    show ¬ ({1, 2} : Finset (Fin 3)).card ≤ 1 by decide,
    show ¬ ({0, 1, 2} : Finset (Fin 3)).card ≤ 1 by decide, ↓reduceIte,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    hprod012, fin3ChainA_10, fin3ChainA_12, fin3ChainA_20, fin3ChainA_21]
  ring

private lemma fin3ChainPhi_uncurry_differentiable :
    Differentiable ℝ (Function.uncurry fin3ChainPhi) := by
  refine differentiable_pi.mpr fun i ↦ ?_
  have htau : Differentiable ℝ (fun p : ℝ × ((Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) ↦ p.1) :=
    differentiable_fst
  have hx : ∀ k : Fin 3, Differentiable ℝ
      (fun p : ℝ × ((Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) ↦ p.2.1 k) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Finset (Fin 3) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ _))).differentiable
  have he : ∀ I : Finset (Fin 3), Differentiable ℝ
      (fun p : ℝ × ((Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) ↦ p.2.2 I) := fun I ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin 3) ↦ ℝ) I).comp
      ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Finset (Fin 3) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ _))).differentiable
  match i with
  | 0 => exact differentiable_const 0
  | 1 =>
    exact ((((((differentiable_const 1).fun_sub (hx 0)).fun_neg).fun_mul htau).exp).fun_neg).fun_mul
      (he {0, 1})
  | 2 =>
    exact ((((htau.fun_neg).fun_sub (((differentiable_const 1).fun_sub (hx 1)).fun_mul
      ((differentiable_const 1).fun_sub (htau.fun_neg.exp)))).exp).fun_neg).fun_mul (he {1, 2})

private lemma fin3ChainPhi_koopman_apply (τ : ℝ)
    (z : (Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) :
    (ODE.koopmanGenerator (cicMomentResidualDrift fin3ChainA) (fin3ChainPhi τ) z 0 = 0) ∧
    (ODE.koopmanGenerator (cicMomentResidualDrift fin3ChainA) (fin3ChainPhi τ) z 1 =
      -Real.exp (-(1 - z.1 0) * τ) *
        exactResidualDrift fin3ChainA z.1 z.2 {0, 1}) ∧
    (ODE.koopmanGenerator (cicMomentResidualDrift fin3ChainA) (fin3ChainPhi τ) z 2 =
      -Real.exp (-τ - (1 - z.1 1) * (1 - Real.exp (-τ))) *
        ((1 - Real.exp (-τ)) * (cicMomentResidualDrift fin3ChainA z).1 1 * z.2 {1, 2} +
          exactResidualDrift fin3ChainA z.1 z.2 {1, 2})) := by
  let px : Fin 3 → ((Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)
  let pe : Finset (Fin 3) → ((Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) →L[ℝ] ℝ := fun I ↦
    (ContinuousLinearMap.proj (R := ℝ) I).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)
  have hdiff_z : DifferentiableAt ℝ (fin3ChainPhi τ) z :=
    (fin3ChainPhi_uncurry_differentiable (τ, z)).comp z
      (hasFDerivAt_prodMk_right τ z).differentiableAt
  have hcoord : ∀ i : Fin 3, ∀ D : ((Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) →L[ℝ] ℝ,
      HasFDerivAt (fun w ↦ fin3ChainPhi τ w i) D z →
      ODE.koopmanGenerator (cicMomentResidualDrift fin3ChainA) (fin3ChainPhi τ) z i =
        D (cicMomentResidualDrift fin3ChainA z) := fun i D hD ↦ by
    rw [ODE.koopmanGenerator_apply]
    have hcomp : HasFDerivAt (fun w ↦ fin3ChainPhi τ w i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (fderiv ℝ (fin3ChainPhi τ) z)) z := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp z
          hdiff_z.hasFDerivAt
    exact DFunLike.congr_fun (hcomp.unique hD) (cicMomentResidualDrift fin3ChainA z)
  refine ⟨by simpa using hcoord 0 0 (hasFDerivAt_const 0 z), ?_, ?_⟩
  · have harg : HasFDerivAt (fun w : (Fin 3 → ℝ) × (Finset (Fin 3) → ℝ) ↦ -(1 - w.1 0) * τ)
        (τ • px 0) z :=
      ((((hasFDerivAt_const (1 : ℝ) z).fun_sub (px 0).hasFDerivAt).fun_neg).mul_const
        τ).congr_fderiv (by ext v <;> simp [px])
    have hexp : HasFDerivAt
        (fun w : (Fin 3 → ℝ) × (Finset (Fin 3) → ℝ) ↦ -Real.exp (-(1 - w.1 0) * τ))
        ((-Real.exp (-(1 - z.1 0) * τ)) • (τ • px 0)) z := by
      have h := ((Real.hasDerivAt_exp (-(1 - z.1 0) * τ)).comp_hasFDerivAt z harg).fun_neg
      refine h.congr_fderiv ?_
      ext v <;> simp [px]
    rw [hcoord 1 _ (hexp.fun_mul (pe {0, 1}).hasFDerivAt)]
    have hdx0 : (cicMomentResidualDrift fin3ChainA z).1 0 = 0 := by
      simp [cicMomentResidualDrift_fst, meanFieldDrift_def, Matrix.mulVec, dotProduct, fin3ChainA_0]
    change ((-Real.exp (-(1 - z.1 0) * τ)) * (cicMomentResidualDrift fin3ChainA z).2 {0, 1} +
        z.2 {0, 1} * ((-Real.exp (-(1 - z.1 0) * τ)) *
          (τ * (cicMomentResidualDrift fin3ChainA z).1 0))) = _
    rw [hdx0, cicMomentResidualDrift_snd]; ring
  · have harg : HasFDerivAt
        (fun w : (Fin 3 → ℝ) × (Finset (Fin 3) → ℝ) ↦ -τ - (1 - w.1 1) * (1 - Real.exp (-τ)))
        ((1 - Real.exp (-τ)) • px 1) z :=
      ((hasFDerivAt_const (-τ) z).fun_sub
        (((hasFDerivAt_const (1 : ℝ) z).fun_sub (px 1).hasFDerivAt).mul_const
          (1 - Real.exp (-τ)))).congr_fderiv (by ext v <;> simp [px])
    have hexp : HasFDerivAt
        (fun w : (Fin 3 → ℝ) × (Finset (Fin 3) → ℝ) ↦
          -Real.exp (-τ - (1 - w.1 1) * (1 - Real.exp (-τ))))
        ((-Real.exp (-τ - (1 - z.1 1) * (1 - Real.exp (-τ)))) •
          ((1 - Real.exp (-τ)) • px 1)) z := by
      have h := ((Real.hasDerivAt_exp
        (-τ - (1 - z.1 1) * (1 - Real.exp (-τ)))).comp_hasFDerivAt z harg).fun_neg
      refine h.congr_fderiv ?_
      ext v <;> simp [px]
    rw [hcoord 2 _ (hexp.fun_mul (pe {1, 2}).hasFDerivAt)]
    change ((-Real.exp (-τ - (1 - z.1 1) * (1 - Real.exp (-τ)))) *
          (cicMomentResidualDrift fin3ChainA z).2 {1, 2} +
        z.2 {1, 2} * ((-Real.exp (-τ - (1 - z.1 1) * (1 - Real.exp (-τ)))) *
          ((1 - Real.exp (-τ)) * (cicMomentResidualDrift fin3ChainA z).1 1))) = _
    rw [cicMomentResidualDrift_snd]; ring

private lemma fin3ChainPhi_init (z : (Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) :
    fin3ChainPhi 0 z =
      (cicMomentResidualDrift fin3ChainA z).1 - (cicMomentResidualDrift fin3ChainA (z.1, 0)).1 := by
  ext i
  match i with
  | 0 => simp [fin3ChainPhi, cicMomentResidualDrift_fst, fin3ChainA_0]
  | 1 =>
    simp [fin3ChainPhi, cicMomentResidualDrift_fst, Fin.sum_univ_three,
      fin3ChainA_10, fin3ChainA_11, fin3ChainA_12, show ({1, 0} : Finset (Fin 3)) =
        {0, 1} by decide]
  | 2 =>
    simp [fin3ChainPhi, cicMomentResidualDrift_fst, Fin.sum_univ_three,
      fin3ChainA_20, fin3ChainA_21, fin3ChainA_22, show ({2, 1} : Finset (Fin 3)) =
        {1, 2} by decide]

private lemma fin3ChainPhi_pde (τ s : ℝ) :
    HasDerivAt
      (fun r ↦ fin3ChainPhi r (nodeProb fin3ChainA fin3ChainS s,
        residualMoment fin3ChainA fin3ChainS s))
      (orthProj (ODE.koopmanGenerator (cicMomentResidualDrift fin3ChainA) (fin3ChainPhi τ))
        (nodeProb fin3ChainA fin3ChainS s, residualMoment fin3ChainA fin3ChainS s)) τ := by
  set x := nodeProb fin3ChainA fin3ChainS s
  set e := residualMoment fin3ChainA fin3ChainS s
  obtain ⟨he01, he02, he012⟩ : e {0, 1} = 0 ∧ e {0, 2} = 0 ∧ e {0, 1, 2} = e {1, 2} :=
    fin3Chain_residuals s
  have hx0 : x 0 = 1 := fin3Chain_nodeProb_zero s
  have hK := fin3ChainPhi_koopman_apply τ (x, e)
  have hK0 := fin3ChainPhi_koopman_apply τ (x, 0)
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  match i with
  | 0 =>
    rw [show orthProj (ODE.koopmanGenerator (cicMomentResidualDrift fin3ChainA) (fin3ChainPhi τ))
      (x, e) 0 = 0 by rw [orthProj_apply, Pi.sub_apply, hK.1, hK0.1, sub_self]]
    exact hasDerivAt_const τ (0 : ℝ)
  | 1 =>
    rw [show (fun r : ℝ ↦ fin3ChainPhi r (x, e) 1) = fun _ ↦ 0 from
      funext fun r ↦ by simp [fin3ChainPhi, he01],
      show orthProj (ODE.koopmanGenerator (cicMomentResidualDrift fin3ChainA) (fin3ChainPhi τ))
        (x, e) 1 = 0 by
        rw [orthProj_apply, Pi.sub_apply, hK.2.1, hK0.2.1]
        simp only [fin3Chain_exactResidualDrift_01, Pi.zero_apply, hx0, he01]; ring]
    exact hasDerivAt_const τ (0 : ℝ)
  | 2 =>
    have hneg : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-τ)) τ := by
      simpa using (hasDerivAt_neg τ).exp
    have h2 : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-r)) (Real.exp (-τ)) τ := by
      simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub hneg
    have harg : HasDerivAt (fun r : ℝ ↦ -r - (1 - x 1) * (1 - Real.exp (-r)))
        (-1 - (1 - x 1) * Real.exp (-τ)) τ :=
      ((hasDerivAt_neg τ).fun_sub (h2.const_mul (1 - x 1))).congr_deriv (by ring)
    have hdx1 : (cicMomentResidualDrift fin3ChainA (x, e)).1 1 = 1 - x 1 := by
      simp only [cicMomentResidualDrift_fst, meanFieldDrift_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, fin3ChainA_10, fin3ChainA_11, fin3ChainA_12,
        show ({1, 0} : Finset (Fin 3)) = {0, 1} by decide, hx0, he01]; ring
    refine ((harg.exp.fun_neg).mul_const (e {1, 2})).congr_deriv ?_
    rw [orthProj_apply, Pi.sub_apply, hK.2.2, hK0.2.2]
    simp only [fin3Chain_exactResidualDrift_12, Pi.zero_apply, hdx1, he01, he02, he012]; ring

private lemma fin3ChainPhi_pde_res (τ : ℝ) :
    HasDerivAt (fun r ↦ fin3ChainPhi r (nodeProb fin3ChainA fin3ChainS 0, 0))
      (orthProj (ODE.koopmanGenerator (cicMomentResidualDrift fin3ChainA) (fin3ChainPhi τ))
        (nodeProb fin3ChainA fin3ChainS 0, 0)) τ := by
  rw [show (fun r ↦ fin3ChainPhi r (nodeProb fin3ChainA fin3ChainS 0, 0)) = fun _ ↦ 0 from
    funext fun r ↦ funext fun i ↦ match i with | 0 | 1 | 2 => by simp [fin3ChainPhi],
    orthProj_zero_snd]
  exact hasDerivAt_const τ 0

private lemma fin3Chain_mzMemoryKernel_intervalIntegrable (t : ℝ) :
    IntervalIntegrable
      (fun s ↦ mzMemoryKernel (cicMomentResidualDrift fin3ChainA) fin3ChainPhi (t - s)
        (nodeProb fin3ChainA fin3ChainS s))
      MeasureTheory.volume 0 t := by
  refine Continuous.intervalIntegrable (continuous_pi fun i ↦ ?_) 0 t
  have hsub : Continuous (fun s : ℝ ↦ t - s) := continuous_const.sub continuous_id
  have hx1 : Continuous (fun s : ℝ ↦ nodeProb fin3ChainA fin3ChainS s 1) :=
    Differentiable.continuous fun s ↦
      (nodeProb_hasDerivAt fin3ChainA_isTransmissionMatrix fin3ChainS s 1).differentiableAt
  have hx2 : Continuous (fun s : ℝ ↦ nodeProb fin3ChainA fin3ChainS s 2) :=
    Differentiable.continuous fun s ↦
      (nodeProb_hasDerivAt fin3ChainA_isTransmissionMatrix fin3ChainS s 2).differentiableAt
  match i with
  | 0 =>
    rw [show (fun s : ℝ ↦ mzMemoryKernel (cicMomentResidualDrift fin3ChainA) fin3ChainPhi (t - s)
        (nodeProb fin3ChainA fin3ChainS s) 0) = fun _ ↦ 0 from funext fun s ↦ by
      rw [mzMemoryKernel_apply]
      exact (fin3ChainPhi_koopman_apply (t - s) (nodeProb fin3ChainA fin3ChainS s, 0)).1]
    exact continuous_const
  | 1 =>
    rw [show (fun s : ℝ ↦ mzMemoryKernel (cicMomentResidualDrift fin3ChainA) fin3ChainPhi (t - s)
        (nodeProb fin3ChainA fin3ChainS s) 1) = fun _ ↦ 0 from funext fun s ↦ by
      rw [mzMemoryKernel_apply,
        (fin3ChainPhi_koopman_apply (t - s) (nodeProb fin3ChainA fin3ChainS s, 0)).2.1,
        fin3Chain_exactResidualDrift_01]
      simp [fin3Chain_nodeProb_zero s]]
    exact continuous_const
  | 2 =>
    rw [show (fun s : ℝ ↦ mzMemoryKernel (cicMomentResidualDrift fin3ChainA) fin3ChainPhi (t - s)
        (nodeProb fin3ChainA fin3ChainS s) 2) = fun s ↦
        -Real.exp (-(t - s) - (1 - nodeProb fin3ChainA fin3ChainS s 1) *
            (1 - Real.exp (-(t - s)))) *
          (nodeProb fin3ChainA fin3ChainS s 1 * (1 - nodeProb fin3ChainA fin3ChainS s 1) *
            (1 - nodeProb fin3ChainA fin3ChainS s 2)) from funext fun s ↦ by
      rw [mzMemoryKernel_apply,
        (fin3ChainPhi_koopman_apply (t - s) (nodeProb fin3ChainA fin3ChainS s, 0)).2.2,
        fin3Chain_exactResidualDrift_12]
      simp]
    exact (Real.continuous_exp.comp (hsub.neg.sub ((continuous_const.sub hx1).mul
      (continuous_const.sub (Real.continuous_exp.comp hsub.neg))))).neg.mul
      ((hx1.mul (continuous_const.sub hx1)).mul (continuous_const.sub hx2))

/-- Zero-hypothesis non-vacuity witness for the nonlinear phase-space Mori-Zwanzig generalized
Langevin equation `thm_mz_cic` on the directed 3-node chain `0 → 1 → 2`: exhibits an explicit
transmission matrix `A ≠ 0`, nonempty seed set `S = {0}`, and closed-form orthogonal dynamics
`φ` satisfying `thm_mz_cic` for all `t : ℝ`, with genuinely nonzero residual correlation
`residualMoment A S 1 {1, 2} ≠ 0` and nonzero memory integral at `t = 1`. -/
theorem thm_mz_cic_fin3_nonvacuity :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin 3))
      (φ : ℝ → ((Fin 3 → ℝ) × (Finset (Fin 3) → ℝ)) → (Fin 3 → ℝ)),
      IsTransmissionMatrix A ∧
      A ≠ 0 ∧
      S.Nonempty ∧
      residualMoment A S 1 {1, 2} ≠ 0 ∧
      (∫ s in (0 : ℝ)..1,
        mzMemoryKernel (cicMomentResidualDrift A) φ (1 - s) (nodeProb A S s)) 2 ≠ 0 ∧
      (∀ t : ℝ,
        HasDerivAt (nodeProb A S)
          (meanFieldDrift A (nodeProb A S t) +
            ∫ s in (0 : ℝ)..t,
              mzMemoryKernel (cicMomentResidualDrift A) φ (t - s) (nodeProb A S s)) t) := by
  have hA : IsTransmissionMatrix fin3ChainA := fin3ChainA_isTransmissionMatrix
  have hAne : fin3ChainA ≠ 0 := fun h0 ↦ by
    have h10 := congr_fun (congr_fun h0 1) 0; simp [fin3ChainA_10] at h10
  have hS : fin3ChainS.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hres12 : residualMoment fin3ChainA fin3ChainS 1 {1, 2} ≠ 0 := by
    rw [show residualMoment fin3ChainA fin3ChainS 1 {1, 2} =
        (1 - 2 * Real.exp (-1)) * Real.exp (-1) by
      rw [residualMoment_def, prodMoment_def, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
        fin3Chain_subsetMoment_12 1, fin3Chain_nodeProb_one 1, fin3Chain_nodeProb_two 1]; ring]
    have h2 : 2 * Real.exp (-1) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
      linarith [Real.exp_one_gt_d9]
    exact ne_of_gt (mul_pos (by linarith) (Real.exp_pos (-1)))
  have hgle : ∀ t : ℝ,
      HasDerivAt (nodeProb fin3ChainA fin3ChainS)
        (meanFieldDrift fin3ChainA (nodeProb fin3ChainA fin3ChainS t) +
          ∫ s in (0 : ℝ)..t,
            mzMemoryKernel (cicMomentResidualDrift fin3ChainA) fin3ChainPhi (t - s)
              (nodeProb fin3ChainA fin3ChainS s)) t := fun t ↦
    thm_mz_cic hA fin3ChainS fin3ChainPhi_init
      (fun τ s ↦ fin3ChainPhi_uncurry_differentiable (τ, _))
      fin3ChainPhi_pde fin3ChainPhi_pde_res t
      (fin3Chain_mzMemoryKernel_intervalIntegrable t)
  have hmem_ne : (∫ s in (0 : ℝ)..1,
      mzMemoryKernel (cicMomentResidualDrift fin3ChainA) fin3ChainPhi (1 - s)
        (nodeProb fin3ChainA fin3ChainS s)) 2 ≠ 0 := by
    have heq := (hasDerivAt_pi.mp (hgle 1) 2).unique (nodeProb_hasDerivAt hA fin3ChainS 1 2)
    have hsum : (∑ j : Fin 3, fin3ChainA 2 j * residualMoment fin3ChainA fin3ChainS 1 {2, j}) =
        residualMoment fin3ChainA fin3ChainS 1 {1, 2} := by
      simp [Fin.sum_univ_three, fin3ChainA_20, fin3ChainA_21, fin3ChainA_22,
        show ({2, 1} : Finset (Fin 3)) = {1, 2} by decide]
    rw [Pi.add_apply, hsum] at heq
    rw [show (∫ s in (0 : ℝ)..1,
        mzMemoryKernel (cicMomentResidualDrift fin3ChainA) fin3ChainPhi (1 - s)
          (nodeProb fin3ChainA fin3ChainS s)) 2 =
        -residualMoment fin3ChainA fin3ChainS 1 {1, 2} by linarith]
    exact neg_ne_zero.mpr hres12
  exact ⟨fin3ChainA, fin3ChainS, fin3ChainPhi, hA, hAne, hS, hres12, hmem_ne, hgle⟩

end Fin3ChainNonVacuity

end NonVacuity

end

end Papers.arxiv_2106_02608
