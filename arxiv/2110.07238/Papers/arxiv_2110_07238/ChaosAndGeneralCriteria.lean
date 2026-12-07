module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas M. Mikhaeil, Zahra Monfared, Daniel
   Durstewitz, "On the difficulty of learning chaotic dynamics with RNNs", arXiv:2110.07238
   (v1), https://arxiv.org/abs/2110.07238. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2110_07238.DynamicalSystems

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Calculus.FDeriv.NormComparison
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Chaos, Exploding Gradients, and Architectural Bounds for RNNs

Formalizes the chaos-gradient theorems from Sections 3.1, 3.3, and Appendices A.1.4, A.1.6,
A.2.2, A.3.1 of Mikhaeil, Monfared, and Durstewitz (`arXiv:2110.07238v3`) under standard Lean
axioms (see `GeneralGradientCriteria.lean` for Theorem 4):

- **Theorem 2**: (i) exponential divergence of `clmSubProd`, `matSubProd`,
  autonomous differentiable maps (Remark 4), `RNN.step`, LSTM block Jacobians, and
  ergodic cocycles; (ii) repaired BPTT tangent and loss-gradient divergence (non-cancellation and
  constructive monotone/nonnegative matrix forms; see `Papers/arxiv_2110_07238/README.md`).
- **Proposition 1**: `‖fderiv ℝ ((lstmVecStep cell s)^[T - 1]) z₁‖ ^ (1/T)`
  converges to `exp λ > 1`, plus `Fin M ⊕ Fin M` block-matrix and ergodic `μ`-a.e. corollaries,
  jointly witnessed on an unstable fixed point (`M = 2`).
- **Proposition 2 (repaired for `∀ i, u.bias i ≤ 0`)**: `1`-Lipschitz
  non-expansion and `λ ≤ 0` for any real Fréchet Lyapunov exponent (`README.md`).
- **Corollary 1**: `‖matProd J n‖ ≤ (‖rnn.weight‖ * γ) ^ n`, forcing
  `1 < ‖rnn.weight‖` (`tanh`) and `4 < ‖rnn.weight‖` (`sigmoid`).

## Main declarations

- `Papers.arxiv_2110_07238.HasTopLyapunovExpCLM.exists_exp_le_norm_clmSubProd`,
  `Papers.arxiv_2110_07238.HasTopLyapunovExp.exists_exp_le_and_tendsto_norm_matSubProd`,
  `Papers.arxiv_2110_07238.rnn_tendsto_norm_fderiv_iterate_atTop`,
  `Papers.arxiv_2110_07238.ergodic_ae_tendsto_norm_clmSubProd_atTop`:
  Theorem 2(i) exponential Jacobian divergence (Theorem 2, Remark 4).
- `Papers.arxiv_2110_07238.tendsto_norm_bpttVecTangent_and_loss_atTop_of_noncancellation`,
  `Papers.arxiv_2110_07238.tendsto_norm_bpttTangent_and_loss_atTop_of_noncancellation`,
  `Papers.arxiv_2110_07238.tendsto_bpttVecTangent_and_loss_real_of_hasTopLyapunovExpCLM`,
  `Papers.arxiv_2110_07238.tendsto_norm_bpttTangent_and_loss_atTop_of_noncontracting`,
  `Papers.arxiv_2110_07238.tendsto_bpttVecTangent_real_atTop`,
  `Papers.arxiv_2110_07238.tendsto_norm_bpttVecTangent_nonnegMatrix_atTop`:
  repaired Theorem 2(ii) BPTT tangent and loss gradient divergence (see
  `ChaosFullParamGradient.lean` for surjective full-bias and weight-entry pigeonhole forms).
- `Papers.arxiv_2110_07238.lstm_tendsto_root_fderiv_iterate_of_hasTopLyapunovExpCLM`,
  `Papers.arxiv_2110_07238.lstm_ergodic_ae_tendsto_root`,
  `Papers.arxiv_2110_07238.lstm_ergodic_ae_tendsto_root_nonvacuous`:
  Proposition 1, Eq. (39).
- `Papers.arxiv_2110_07238.UnitaryRNN.seqOrbit_dist_le_of_nonpos`,
  `Papers.arxiv_2110_07238.UnitaryRNN.lyapunov_nonpos_of_nonpos_bias`:
  repaired Proposition 2 for nonpositive biases `b_i ≤ 0`.
- `Papers.arxiv_2110_07238.StandardRNN.one_lt_weight_mul_of_hasTopLyapunovExp`,
  `Papers.arxiv_2110_07238.StandardRNN.one_lt_norm_weight_of_tanh_chaos`,
  `Papers.arxiv_2110_07238.StandardRNN.four_lt_norm_weight_of_sigmoid_chaos`:
  Corollary 1 and its `tanh`/`sigmoid` remarks.

## Source correspondence

- `neurips_2022.tex` Section 3.3 Theorem 2 (lines 513--557), Appendix A.2.2
  (lines 1772--1839), and Appendix A.3.1 (lines 1981--2030).
- `neurips_2022.tex` Appendix A.1.4 Proposition 1 (lines 1239--1344) and
  Appendix A.1.6 Proposition 2 (lines 1393--1418).

## Formalization notes

Theorem 2(ii) and Proposition 2 require the stated repairs; see
`Papers/arxiv_2110_07238/README.md`, `ErrataCycleAndChaos.lean`, and
`ErrataUnitaryAndTruncation.lean`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.L2Operator NNReal

/-! ### Section 1: Orbit-Level Jacobian Explosion and Repaired BPTT Divergence (Theorem 2) -/

section Theorem2PartI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `clmProd J t = 0`, every later product `clmProd J T` (`t ≤ T`) also vanishes. -/
theorem clmProd_eq_zero_of_le (J : ℕ → E →L[ℝ] E) {t T : ℕ} (htT : t ≤ T)
    (ht : clmProd J t = 0) : clmProd J T = 0 := by
  rw [← clmSubProd_zero J T, clmSubProd_comp J (Nat.zero_le t) htT, clmSubProd_zero, ht,
    ContinuousLinearMap.comp_zero]

/-- Eventual positivity of `‖clmProd J n‖` propagates backwards to every `t : ℕ`. -/
theorem clmProd_pos_of_eventually_pos {J : ℕ → E →L[ℝ] E}
    (hpos : ∀ᶠ n in atTop, 0 < ‖clmProd J n‖) (t : ℕ) : 0 < ‖clmProd J t‖ := by
  by_contra hle
  have hzero : clmProd J t = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  have hlt := hN (max t N) (le_max_right t N)
  simp [clmProd_eq_zero_of_le J (le_max_left t N) hzero] at hlt

/-- **Theorem 2(i) (base exponential growth)**: `0 < lam` forces
`Real.exp ((lam / 2) * T) ≤ ‖clmProd J T‖` eventually. -/
theorem HasTopLyapunovExpCLM.exists_exp_le_norm_clmProd {J : ℕ → E →L[ℝ] E} {lam : ℝ}
    (hlyap : HasTopLyapunovExpCLM J lam) (hlam : 0 < lam) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, Real.exp ((lam / 2) * (T : ℝ)) ≤ ‖clmProd J T‖ := by
  rw [hasTopLyapunovExpCLM_iff] at hlyap
  have hev := (hlyap.1.and (hlyap.2.eventually (Ici_mem_nhds (half_lt_self hlam)))).and
    (eventually_ge_atTop 1)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rcases hT₀ T hT with ⟨⟨hnorm, hdiv⟩, hT1⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT1)
  exact (Real.exp_le_exp.mpr ((le_div_iff₀ hTpos).mp hdiv)).trans_eq (Real.exp_log hnorm)

/-- **Theorem 2(i) (CLM sub-interval exponential explosion)**: for every `t : ℕ`, `0 < lam`
forces exponential explosion of `‖clmSubProd J t T‖`. -/
theorem HasTopLyapunovExpCLM.exists_exp_le_norm_clmSubProd {J : ℕ → E →L[ℝ] E} {lam : ℝ}
    (hlyap : HasTopLyapunovExpCLM J lam) (hlam : 0 < lam) (t : ℕ) :
    ∃ c > 0, ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, C * Real.exp (c * (T : ℝ)) ≤ ‖clmSubProd J t T‖ := by
  have htpos := clmProd_pos_of_eventually_pos ((hasTopLyapunovExpCLM_iff.mp hlyap).1) t
  obtain ⟨T₁, hT₁⟩ := hlyap.exists_exp_le_norm_clmProd hlam
  refine ⟨lam / 2, half_pos hlam, ‖clmProd J t‖⁻¹, inv_pos.mpr htpos, max t T₁, fun T hT ↦ ?_⟩
  have hcomp : clmProd J T = (clmSubProd J t T).comp (clmProd J t) := by
    rw [← clmSubProd_zero J T, clmSubProd_comp J (Nat.zero_le t) ((le_max_left t T₁).trans hT),
      clmSubProd_zero]
  have hdiv : ‖clmProd J t‖⁻¹ * ‖clmProd J T‖ ≤ ‖clmSubProd J t T‖ := by
    rw [inv_mul_le_iff₀ htpos, mul_comm, hcomp]
    exact (clmSubProd J t T).opNorm_comp_le (clmProd J t)
  exact (mul_le_mul_of_nonneg_left (hT₁ T ((le_max_right t T₁).trans hT))
    (inv_nonneg.mpr htpos.le)).trans hdiv

/-- **Theorem 2(i) (CLM norm divergence)**: `HasTopLyapunovExpCLM J lam` with `0 < lam` implies
`Tendsto (fun T ↦ ‖clmSubProd J t T‖) atTop atTop`. -/
theorem HasTopLyapunovExpCLM.tendsto_norm_clmSubProd_atTop {J : ℕ → E →L[ℝ] E} {lam : ℝ}
    (hlyap : HasTopLyapunovExpCLM J lam) (hlam : 0 < lam) (t : ℕ) :
    Tendsto (fun T ↦ ‖clmSubProd J t T‖) atTop atTop := by
  obtain ⟨c, hc, C, hC, T₀, hT₀⟩ := hlyap.exists_exp_le_norm_clmSubProd hlam t
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨T₀, hT₀⟩)
    ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul_atTop
      hC)

/-- Matrix specialization of `clmProd_pos_of_eventually_pos`. -/
theorem matProd_pos_of_eventually_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℕ → Matrix ι ι ℝ} (hpos : ∀ᶠ n in atTop, 0 < ‖matProd J n‖) (t : ℕ) :
    0 < ‖matProd J t‖ := by
  have hclm : ∀ᶠ n in atTop, 0 < ‖clmProd (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J k)) n‖ := by
    simpa only [← toEuclideanCLM_matProd, Matrix.l2_opNorm_toEuclideanCLM] using hpos
  simpa only [← toEuclideanCLM_matProd, Matrix.l2_opNorm_toEuclideanCLM] using
    clmProd_pos_of_eventually_pos hclm t

/-- **Theorem 2(i) (matrix sub-interval exponential explosion)** and divergence for `matSubProd`.
-/
theorem HasTopLyapunovExp.exists_exp_le_and_tendsto_norm_matSubProd {ι : Type*} [Fintype ι]
    [DecidableEq ι] {J : ℕ → Matrix ι ι ℝ} {lam : ℝ} (hlyap : HasTopLyapunovExp J lam)
    (hlam : 0 < lam) (t : ℕ) :
    (∃ c > 0, ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, C * Real.exp (c * (T : ℝ)) ≤ ‖matSubProd J t T‖) ∧
    Tendsto (fun T ↦ ‖matSubProd J t T‖) atTop atTop := by
  have hclm := hasTopLyapunovExp_iff_clm.mp hlyap
  refine ⟨?_, ?_⟩
  · simpa only [← toEuclideanCLM_matSubProd, Matrix.l2_opNorm_toEuclideanCLM] using
      hclm.exists_exp_le_norm_clmSubProd hlam t
  · simpa only [← toEuclideanCLM_matSubProd, Matrix.l2_opNorm_toEuclideanCLM] using
      hclm.tendsto_norm_clmSubProd_atTop hlam t

/-- Along a differentiable orbit of `f : E → E`, `fderiv ℝ (f^[T - t]) (f^[t] z₀)` equals
`clmSubProd (fun k ↦ fderiv ℝ f (f^[k] z₀)) t T`. -/
theorem fderiv_iterate_sub_eq_clmSubProd (f : E → E) (z₀ : E)
    (hf : ∀ k, DifferentiableAt ℝ f (f^[k] z₀)) (t T : ℕ) :
    fderiv ℝ (f^[T - t]) (f^[t] z₀) = clmSubProd (fun k ↦ fderiv ℝ f (f^[k] z₀)) t T := by
  have hf_sub : ∀ k < T - t, DifferentiableAt ℝ f (f^[k] (f^[t] z₀)) := fun k _ ↦ by
    simpa only [← Function.iterate_add_apply, Nat.add_comm k t] using hf (t + k)
  rw [fderiv_iterate_eq_clmProd f (f^[t] z₀) (T - t) hf_sub, clmSubProd_def]
  congr 1; funext k; rw [← Function.iterate_add_apply, Nat.add_comm k t]

/-- **Theorem 2(i) and Remark 4**: for any differentiable map `f : E → E`
along an orbit with `0 < lam`, `‖fderiv ℝ (f^[T - t]) (f^[t] z₀)‖` explodes exponentially. -/
theorem exists_exp_le_norm_fderiv_iterate_of_hasTopLyapunovExpCLM (f : E → E) (z₀ : E) {lam : ℝ}
    (hf : ∀ k, DifferentiableAt ℝ f (f^[k] z₀))
    (hlyap : HasTopLyapunovExpCLM (fun k ↦ fderiv ℝ f (f^[k] z₀)) lam) (hlam : 0 < lam) (t : ℕ) :
    (∃ c > 0, ∃ C > 0, ∃ T₀ : ℕ,
      ∀ T ≥ T₀, C * Real.exp (c * (T : ℝ)) ≤ ‖fderiv ℝ (f^[T - t]) (f^[t] z₀)‖) ∧
    Tendsto (fun T ↦ ‖fderiv ℝ (f^[T - t]) (f^[t] z₀)‖) atTop atTop := by
  obtain ⟨c, hc, C, hC, T₀, hT₀⟩ := hlyap.exists_exp_le_norm_clmSubProd hlam t
  have hsub : ∀ T, ‖fderiv ℝ (f^[T - t]) (f^[t] z₀)‖ =
      ‖clmSubProd (fun k ↦ fderiv ℝ f (f^[k] z₀)) t T‖ := fun T ↦
    congrArg norm (fderiv_iterate_sub_eq_clmSubProd f z₀ hf t T)
  exact ⟨⟨c, hc, C, hC, T₀, fun T hT ↦ by simpa only [hsub T] using hT₀ T hT⟩,
    by simpa only [hsub] using hlyap.tendsto_norm_clmSubProd_atTop hlam t⟩

/-- Specialization of Theorem 2(i) to any unified `RNN` architecture `r : RNN N M`. -/
theorem rnn_tendsto_norm_fderiv_iterate_atTop {N M : ℕ} (r : RNN N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (r.stateIndex)) {lam : ℝ}
    (hf : ∀ k, DifferentiableAt ℝ (r.step s) ((r.step s)^[k] z₀))
    (hlyap : HasTopLyapunovExpCLM (fun k ↦ fderiv ℝ (r.step s) ((r.step s)^[k] z₀)) lam)
    (hlam : 0 < lam) (t : ℕ) :
    (∃ c > 0, ∃ C > 0, ∃ T₀ : ℕ,
      ∀ T ≥ T₀, C * Real.exp (c * (T : ℝ)) ≤ ‖fderiv ℝ ((r.step s)^[T - t]) ((r.step s)^[t] z₀)‖) ∧
    Tendsto (fun T ↦ ‖fderiv ℝ ((r.step s)^[T - t]) ((r.step s)^[t] z₀)‖) atTop atTop :=
  exists_exp_le_norm_fderiv_iterate_of_hasTopLyapunovExpCLM (r.step s) z₀ hf hlyap hlam t

/-- Specialization of Theorem 2(i) to a `PLRNN` orbit avoiding switching hyperplanes
(`neurips_2022.tex` Appendix A.3.1 Remark, lines 1989--1993). -/
theorem plrnn_tendsto_norm_fderiv_iterate_atTop {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {lam : ℝ}
    (hoff : ∀ k, ∀ m : Fin M, ((p.step s)^[k] z₀) m ≠ 0)
    (hlyap : HasTopLyapunovExp (fun k ↦ p.regionMatrix ((p.step s)^[k] z₀)) lam)
    (hlam : 0 < lam) (t : ℕ) :
    (∃ c > 0, ∃ C > 0, ∃ T₀ : ℕ,
      ∀ T ≥ T₀, C * Real.exp (c * (T : ℝ)) ≤ ‖fderiv ℝ ((p.step s)^[T - t]) ((p.step s)^[t] z₀)‖) ∧
    Tendsto (fun T ↦ ‖fderiv ℝ ((p.step s)^[T - t]) ((p.step s)^[t] z₀)‖) atTop atTop := by
  have hdiff : ∀ k, DifferentiableAt ℝ (p.step s) ((p.step s)^[k] z₀) :=
    fun k ↦ (p.hasFDerivAt_step_of_ne_zero s (hoff k)).differentiableAt
  have hfderiv : ∀ k, fderiv ℝ (p.step s) ((p.step s)^[k] z₀) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix ((p.step s)^[k] z₀)) :=
    fun k ↦ (p.hasFDerivAt_step_of_ne_zero s (hoff k)).fderiv
  have hclm : HasTopLyapunovExpCLM (fun k ↦ fderiv ℝ (p.step s) ((p.step s)^[k] z₀)) lam := by
    simpa only [hfderiv] using hasTopLyapunovExp_iff_clm.mp hlyap
  exact exists_exp_le_norm_fderiv_iterate_of_hasTopLyapunovExpCLM (p.step s) z₀ hdiff hclm hlam t

/-- Block-matrix LSTM sub-interval Jacobian identity (Remark 4 / Eq. (46)).
-/
theorem lstm_blockMatrix_fderiv_sub_eq_matSubProd {N M : ℕ} (cell : NeuralNetwork.LstmCell N M)
    (s : Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M ⊕ Fin M)) (t T : ℕ) :
    fderiv ℝ ((lstmVecStep cell s)^[T - t]) ((lstmVecStep cell s)^[t] z₀) =
      Matrix.toEuclideanCLM (n := Fin M ⊕ Fin M) (𝕜 := ℝ)
        (matSubProd (fun k ↦ (Matrix.toEuclideanCLM (n := Fin M ⊕ Fin M) (𝕜 := ℝ)).symm
          (fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₀))) t T) := by
  have hdiff : ∀ k, DifferentiableAt ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₀) :=
    fun k ↦ (contDiff_lstmVecStep cell (k := 1) s).differentiable (by simp) _
  rw [fderiv_iterate_sub_eq_clmSubProd (lstmVecStep cell s) z₀ hdiff t T, toEuclideanCLM_matSubProd]
  congr 1; funext k; simp

/-- **Theorem 2(i) for LSTM block Jacobians**: exponential explosion of `‖matSubProd J_block t T‖`
on `Fin M ⊕ Fin M`. -/
theorem lstm_tendsto_norm_blockMatrix_atTop {N M : ℕ} (cell : NeuralNetwork.LstmCell N M)
    (s : Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M ⊕ Fin M)) {lam : ℝ}
    (hlyap : HasTopLyapunovExpCLM
      (fun k ↦ fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₀)) lam)
    (hlam : 0 < lam) (t : ℕ) :
    let J_block := fun k ↦ (Matrix.toEuclideanCLM (n := Fin M ⊕ Fin M) (𝕜 := ℝ)).symm
      (fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₀))
    (∃ c > 0, ∃ C > 0, ∃ T₀ : ℕ,
      ∀ T ≥ T₀, C * Real.exp (c * (T : ℝ)) ≤ ‖matSubProd J_block t T‖) ∧
    Tendsto (fun T ↦ ‖matSubProd J_block t T‖) atTop atTop := by
  intro J_block
  have hmat : HasTopLyapunovExp J_block lam := by
    rw [hasTopLyapunovExp_iff_clm]; simpa [J_block] using hlyap
  exact hmat.exists_exp_le_and_tendsto_norm_matSubProd hlam t

/-- **Theorem 2(i) (ergodic `μ`-a.e. Jacobian explosion)**: for `0 < subadditiveConstant ...`,
for `μ`-a.e. `ω` and every `t : ℕ`, `‖clmSubProd J_ω t n‖` explodes exponentially. -/
theorem ergodic_ae_tendsto_norm_clmSubProd_atTop {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    {T : Ω → Ω} (hT : Ergodic T μ) {A : Ω → F ≃L[ℝ] F}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : F →L[ℝ] F)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : F →L[ℝ] F)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : F →L[ℝ] F)‖) μ)
    (hpos : 0 < subadditiveConstant (logOperatorCocycle T A) μ) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ,
      (∃ c > 0, ∃ C > 0, ∃ T₀ : ℕ, ∀ n ≥ T₀,
        C * Real.exp (c * (n : ℝ)) ≤
          ‖clmSubProd (fun k ↦ (A (T^[k] ω) : F →L[ℝ] F)) t n‖) ∧
      Tendsto (fun n ↦ ‖clmSubProd (fun k ↦ (A (T^[k] ω) : F →L[ℝ] F)) t n‖) atTop atTop := by
  filter_upwards [ergodic_ae_hasTopLyapunovExpCLM hT hA hint_A hint_symm] with ω hω t
  exact ⟨hω.exists_exp_le_norm_clmSubProd hpos t, hω.tendsto_norm_clmSubProd_atTop hpos t⟩

end Theorem2PartI

section Theorem2PartII

/-!
#### Theorem 2(ii): Repaired BPTT Tangent and Loss Gradient Divergence

See `Papers/arxiv_2110_07238/README.md` for why the unconditioned claim in Theorem 2 /
Appendix A.2.2 fails when `dθ r` is decoupled or terms cancel across time steps.
Here every headline Theorem 2(ii) result derives gradient divergence from `HasTopLyapunovExpCLM` /
`HasTopLyapunovExp` (`0 < lam`), either unconditionally for surjective parameterizations (full bias
vector or full weight matrix) and 1D systems, or under non-contracting directional coupling
`hdir` and non-cancellation `hnc`.
-/

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 2(ii)(a) (single-step sensitivity divergence)**: exponential growth of any norm
sequence `‖f T‖` forces `Tendsto (fun T ↦ ‖f T‖) atTop atTop` (covering vector and operator
sensitivities `(clmSubProd Dz (r + 1) T) (dθ r)` and `(clmSubProd Dz (r + 1) T).comp (Dθ r)`).
-/
theorem tendsto_norm_clmSubProd_apply_atTop_of_exp_le {α : Type*} [NormedAddCommGroup α]
    (f : ℕ → α) (hgrow : ∃ c > 0, ∃ C > 0, ∀ᶠ T : ℕ in atTop,
      C * Real.exp (c * (T : ℝ)) ≤ ‖f T‖) :
    Tendsto (fun T ↦ ‖f T‖) atTop atTop := by
  rcases hgrow with ⟨c, hc, C, hC, hev⟩
  exact tendsto_atTop_mono' atTop hev
    ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul_atTop
      hC)

/-- Open-Mapping-Theorem lower bound: if `D : Θ →L[ℝ] E` is surjective between complete spaces,
then `‖L‖ ≤ C * ‖L.comp D‖` for a uniform constant `C > 0` independent of `L : E →L[ℝ] E`. -/
theorem norm_le_mul_norm_comp_of_surjective [CompleteSpace Θ] [CompleteSpace E]
    {D : Θ →L[ℝ] E} (hsurj : Function.Surjective D) :
    ∃ C > 0, ∀ L : E →L[ℝ] E, ‖L‖ ≤ C * ‖L.comp D‖ := by
  obtain ⟨C, hC, hpre⟩ := D.exists_preimage_norm_le hsurj
  refine ⟨C, hC, fun L ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (norm_nonneg _)) fun y ↦ ?_
  obtain ⟨x, hxy, hxnorm⟩ := hpre y
  calc
    ‖L y‖ = ‖(L.comp D) x‖ := by rw [ContinuousLinearMap.comp_apply, hxy]
    _ ≤ ‖L.comp D‖ * ‖x‖ := (L.comp D).le_opNorm x
    _ ≤ ‖L.comp D‖ * (C * ‖y‖) := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg _)
    _ = C * ‖L.comp D‖ * ‖y‖ := by ring

/-- From `HasTopLyapunovExpCLM Dz lam` (`0 < lam`) and surjectivity of `Dθ r`, the propagated
operator sensitivity `(clmSubProd Dz (r + 1) T).comp (Dθ r)` explodes exponentially. -/
theorem HasTopLyapunovExpCLM.tendsto_norm_clmSubProd_comp_of_surjective
    [CompleteSpace Θ] [CompleteSpace E]
    {Dz : ℕ → E →L[ℝ] E} {lam : ℝ} (hlyap : HasTopLyapunovExpCLM Dz lam) (hlam : 0 < lam)
    (Dθr : Θ →L[ℝ] E) (hsurj : Function.Surjective Dθr) (r : ℕ) :
    (∃ c > 0, ∃ C > 0, ∀ᶠ T : ℕ in atTop,
      C * Real.exp (c * (T : ℝ)) ≤ ‖(clmSubProd Dz (r + 1) T).comp Dθr‖) ∧
    Tendsto (fun T ↦ ‖(clmSubProd Dz (r + 1) T).comp Dθr‖) atTop atTop := by
  obtain ⟨K, hK, hKbound⟩ := norm_le_mul_norm_comp_of_surjective hsurj
  obtain ⟨c, hc, C, hC, T₀, hsub⟩ := hlyap.exists_exp_le_norm_clmSubProd hlam (r + 1)
  have hgrow : ∃ c > 0, ∃ C' > 0, ∀ᶠ T : ℕ in atTop,
      C' * Real.exp (c * (T : ℝ)) ≤ ‖(clmSubProd Dz (r + 1) T).comp Dθr‖ := by
    refine ⟨c, hc, C / K, div_pos hC hK, (eventually_ge_atTop T₀).mono fun T hT ↦ ?_⟩
    have h1 : C * Real.exp (c * (T : ℝ)) ≤ K * ‖(clmSubProd Dz (r + 1) T).comp Dθr‖ :=
      (hsub T hT).trans (hKbound (clmSubProd Dz (r + 1) T))
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    linarith
  exact ⟨hgrow, tendsto_norm_clmSubProd_apply_atTop_of_exp_le _ hgrow⟩

/-- Remainder-domination criterion for non-cancellation in `bpttVecTangent`. -/
theorem bpttVecTangent_noncancellation_of_remainder_le (dθ : ℕ → E) (Dz : ℕ → E →L[ℝ] E) (r : ℕ)
    {θ : ℝ} (hθ : θ < 1)
    (hrem : ∀ᶠ T : ℕ in atTop,
      ‖bpttVecTangent dθ Dz T - clmSubProd Dz (r + 1) T (dθ r)‖ ≤
        θ * ‖clmSubProd Dz (r + 1) T (dθ r)‖) :
    ∃ c > 0, ∀ᶠ T : ℕ in atTop,
      c * ‖clmSubProd Dz (r + 1) T (dθ r)‖ ≤ ‖bpttVecTangent dθ Dz T‖ := by
  refine ⟨1 - θ, sub_pos.mpr hθ, hrem.mono fun T hT ↦ ?_⟩
  have htri : ‖clmSubProd Dz (r + 1) T (dθ r)‖ ≤
      ‖bpttVecTangent dθ Dz T‖ + ‖bpttVecTangent dθ Dz T - clmSubProd Dz (r + 1) T (dθ r)‖ := by
    calc ‖clmSubProd Dz (r + 1) T (dθ r)‖
        = ‖bpttVecTangent dθ Dz T - (bpttVecTangent dθ Dz T - clmSubProd Dz (r + 1) T (dθ r))‖ := by
          congr 1; abel
      _ ≤ ‖bpttVecTangent dθ Dz T‖ +
            ‖bpttVecTangent dθ Dz T - clmSubProd Dz (r + 1) T (dθ r)‖ := norm_sub_le _ _
  linarith

/-- **Theorem 2(ii)(b) (repaired BPTT tangent and loss-gradient divergence, vector form)**:
derives exponential explosion of `bpttVecTangent dθ Dz T` and `DL T (bpttVecTangent dθ Dz T)` from
`HasTopLyapunovExpCLM Dz lam` (`0 < lam`), non-contracting directional coupling `hdir` of `dθ r`,
non-cancellation `hnc`, and loss-gradient coupling `hDL`. -/
theorem tendsto_norm_bpttVecTangent_and_loss_atTop_of_noncancellation (dθ : ℕ → E)
    (Dz : ℕ → E →L[ℝ] E) (DL : ℕ → E →L[ℝ] ℝ) (r : ℕ) {lam δ : ℝ}
    (hlam : 0 < lam) (hlyap : HasTopLyapunovExpCLM Dz lam) (hδ : 0 < δ)
    (hdir : ∃ α > 0, ∀ᶠ T : ℕ in atTop,
      α * ‖clmSubProd Dz (r + 1) T‖ ≤ ‖clmSubProd Dz (r + 1) T (dθ r)‖)
    (hnc : ∃ c > 0, ∀ᶠ T : ℕ in atTop,
      c * ‖clmSubProd Dz (r + 1) T (dθ r)‖ ≤ ‖bpttVecTangent dθ Dz T‖)
    (hDL : ∀ᶠ T : ℕ in atTop,
      δ * ‖bpttVecTangent dθ Dz T‖ ≤ ‖DL T (bpttVecTangent dθ Dz T)‖) :
    Tendsto (fun T ↦ ‖bpttVecTangent dθ Dz T‖) atTop atTop ∧
    Tendsto (fun T ↦ ‖DL T (bpttVecTangent dθ Dz T)‖) atTop atTop := by
  obtain ⟨α, hα, hev_dir⟩ := hdir
  obtain ⟨c0, hc0, C, hC, T₀, hsub⟩ := hlyap.exists_exp_le_norm_clmSubProd hlam (r + 1)
  have hdiv : Tendsto (fun T ↦ ‖clmSubProd Dz (r + 1) T (dθ r)‖) atTop atTop := by
    refine tendsto_norm_clmSubProd_apply_atTop_of_exp_le _
      ⟨c0, hc0, α * C, mul_pos hα hC, ?_⟩
    filter_upwards [hev_dir, eventually_ge_atTop T₀] with T hTdir hT₀
    calc
      (α * C) * Real.exp (c0 * (T : ℝ)) = α * (C * Real.exp (c0 * (T : ℝ))) := by ring
      _ ≤ α * ‖clmSubProd Dz (r + 1) T‖ := mul_le_mul_of_nonneg_left (hsub T hT₀) hα.le
      _ ≤ ‖clmSubProd Dz (r + 1) T (dθ r)‖ := hTdir
  rcases hnc with ⟨c, hc, hev⟩
  have htan := tendsto_atTop_mono' atTop hev (hdiv.const_mul_atTop hc)
  exact ⟨htan, tendsto_atTop_mono' atTop hDL (htan.const_mul_atTop hδ)⟩

/-- **Theorem 2(ii)(b) (1D `HasTopLyapunovExpCLM` form, without directional coupling)**:
in dimension 1 (`E = ℝ`), `HasTopLyapunovExpCLM Dz lam` (`0 < lam`) and `dθ r ≠ 0` automatically
force `‖clmSubProd Dz (r + 1) T (dθ r)‖ = ‖clmSubProd Dz (r + 1) T‖ * ‖dθ r‖`, so `hdir` is
automatic. -/
theorem tendsto_bpttVecTangent_and_loss_real_of_hasTopLyapunovExpCLM (dθ : ℕ → ℝ)
    (Dz : ℕ → ℝ →L[ℝ] ℝ) (DL : ℕ → ℝ →L[ℝ] ℝ) (r : ℕ) {lam δ : ℝ}
    (hlam : 0 < lam) (hlyap : HasTopLyapunovExpCLM Dz lam) (hdθ : dθ r ≠ 0) (hδ : 0 < δ)
    (hnc : ∃ c > 0, ∀ᶠ T : ℕ in atTop,
      c * ‖clmSubProd Dz (r + 1) T (dθ r)‖ ≤ ‖bpttVecTangent dθ Dz T‖)
    (hDL : ∀ᶠ T : ℕ in atTop,
      δ * ‖bpttVecTangent dθ Dz T‖ ≤ ‖DL T (bpttVecTangent dθ Dz T)‖) :
    Tendsto (fun T ↦ ‖bpttVecTangent dθ Dz T‖) atTop atTop ∧
    Tendsto (fun T ↦ ‖DL T (bpttVecTangent dθ Dz T)‖) atTop atTop := by
  refine tendsto_norm_bpttVecTangent_and_loss_atTop_of_noncancellation dθ Dz DL r hlam hlyap hδ
    ⟨‖dθ r‖, norm_pos_iff.mpr hdθ, Eventually.of_forall fun T ↦ ?_⟩ hnc hDL
  have hmul : (clmSubProd Dz (r + 1) T) (dθ r) = dθ r * (clmSubProd Dz (r + 1) T) 1 := by
    calc
      (clmSubProd Dz (r + 1) T) (dθ r) = (clmSubProd Dz (r + 1) T) (dθ r • (1 : ℝ)) := by
        simp [smul_eq_mul]
      _ = dθ r * (clmSubProd Dz (r + 1) T) 1 := by
        rw [(clmSubProd Dz (r + 1) T).map_smul, smul_eq_mul]
  have hnorm_id : ‖clmSubProd Dz (r + 1) T‖ = ‖(clmSubProd Dz (r + 1) T) 1‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hx : (clmSubProd Dz (r + 1) T) x = x * (clmSubProd Dz (r + 1) T) 1 := by
        calc
          (clmSubProd Dz (r + 1) T) x = (clmSubProd Dz (r + 1) T) (x • (1 : ℝ)) := by
            simp [smul_eq_mul]
          _ = x * (clmSubProd Dz (r + 1) T) 1 := by
            rw [(clmSubProd Dz (r + 1) T).map_smul, smul_eq_mul]
      rw [hx, norm_mul, mul_comm]
    · simpa using (clmSubProd Dz (r + 1) T).le_opNorm (1 : ℝ)
  rw [hmul, norm_mul, hnorm_id]

/-- **Theorem 2(ii)(b) (operator form, non-contracting coupling)**: derives divergence of
`bpttTangent Dθ Dz T` and `(DL T).comp (bpttTangent Dθ Dz T)` from `HasTopLyapunovExpCLM Dz lam`
(`0 < lam`) and non-contracting coupling `hdir`. -/
theorem tendsto_norm_bpttTangent_and_loss_atTop_of_noncontracting (Dθ : ℕ → Θ →L[ℝ] E)
    (Dz : ℕ → E →L[ℝ] E) (DL : ℕ → E →L[ℝ] ℝ) (r : ℕ) {lam δ : ℝ}
    (hlam : 0 < lam) (hlyap : HasTopLyapunovExpCLM Dz lam) (hδ : 0 < δ)
    (hdir : ∃ α > 0, ∀ᶠ T : ℕ in atTop,
      α * ‖clmSubProd Dz (r + 1) T‖ ≤ ‖(clmSubProd Dz (r + 1) T).comp (Dθ r)‖)
    (hnc : ∃ c > 0, ∀ᶠ T : ℕ in atTop,
      c * ‖(clmSubProd Dz (r + 1) T).comp (Dθ r)‖ ≤ ‖bpttTangent Dθ Dz T‖)
    (hDL : ∀ᶠ T : ℕ in atTop,
      δ * ‖bpttTangent Dθ Dz T‖ ≤ ‖(DL T).comp (bpttTangent Dθ Dz T)‖) :
    Tendsto (fun T ↦ ‖bpttTangent Dθ Dz T‖) atTop atTop ∧
    Tendsto (fun T ↦ ‖(DL T).comp (bpttTangent Dθ Dz T)‖) atTop atTop := by
  obtain ⟨α, hα, hev_dir⟩ := hdir
  obtain ⟨c0, hc0, C, hC, T₀, hsub⟩ := hlyap.exists_exp_le_norm_clmSubProd hlam (r + 1)
  have hdiv : Tendsto (fun T ↦ ‖(clmSubProd Dz (r + 1) T).comp (Dθ r)‖) atTop atTop := by
    refine tendsto_norm_clmSubProd_apply_atTop_of_exp_le _
      ⟨c0, hc0, α * C, mul_pos hα hC, ?_⟩
    filter_upwards [hev_dir, eventually_ge_atTop T₀] with T hTdir hT₀
    calc
      (α * C) * Real.exp (c0 * (T : ℝ)) = α * (C * Real.exp (c0 * (T : ℝ))) := by ring
      _ ≤ α * ‖clmSubProd Dz (r + 1) T‖ := mul_le_mul_of_nonneg_left (hsub T hT₀) hα.le
      _ ≤ ‖(clmSubProd Dz (r + 1) T).comp (Dθ r)‖ := hTdir
  rcases hnc with ⟨c, hc, hev⟩
  have htan := tendsto_atTop_mono' atTop hev (hdiv.const_mul_atTop hc)
  exact ⟨htan, tendsto_atTop_mono' atTop hDL (htan.const_mul_atTop hδ)⟩

/-- **Theorem 2(ii)(b) (repaired BPTT tangent and loss-gradient divergence, surjective operator
form)**: whenever `Dθ r : Θ →L[ℝ] E` is surjective (e.g., full bias vector or full weight matrix),
`HasTopLyapunovExpCLM Dz lam` (`0 < lam`) automatically implies divergence of
`bpttTangent Dθ Dz T` and `(DL T).comp (bpttTangent Dθ Dz T)` under `hnc` and `hDL`, with no
forcing-divergence assumption. -/
theorem tendsto_norm_bpttTangent_and_loss_atTop_of_noncancellation
    [CompleteSpace Θ] [CompleteSpace E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (DL : ℕ → E →L[ℝ] ℝ) (r : ℕ) {lam δ : ℝ}
    (hlam : 0 < lam) (hlyap : HasTopLyapunovExpCLM Dz lam) (hsurj : Function.Surjective (Dθ r))
    (hδ : 0 < δ)
    (hnc : ∃ c > 0, ∀ᶠ T : ℕ in atTop,
      c * ‖(clmSubProd Dz (r + 1) T).comp (Dθ r)‖ ≤ ‖bpttTangent Dθ Dz T‖)
    (hDL : ∀ᶠ T : ℕ in atTop,
      δ * ‖bpttTangent Dθ Dz T‖ ≤ ‖(DL T).comp (bpttTangent Dθ Dz T)‖) :
    Tendsto (fun T ↦ ‖bpttTangent Dθ Dz T‖) atTop atTop ∧
    Tendsto (fun T ↦ ‖(DL T).comp (bpttTangent Dθ Dz T)‖) atTop atTop := by
  obtain ⟨K, hK, hKbound⟩ := norm_le_mul_norm_comp_of_surjective hsurj
  refine tendsto_norm_bpttTangent_and_loss_atTop_of_noncontracting Dθ Dz DL r hlam hlyap hδ
    ⟨1 / K, one_div_pos.mpr hK, Eventually.of_forall fun T ↦ ?_⟩ hnc hDL
  rw [one_div_mul_eq_div, div_le_iff₀ hK]
  linarith [hKbound (clmSubProd Dz (r + 1) T)]

private lemma clm_real_ge_mul_of_nonneg (L : ℝ →L[ℝ] ℝ) {ρ x : ℝ}
    (hL : ρ ≤ L 1) (hx : 0 ≤ x) : ρ * x ≤ L x := by
  have hlin : L x = x * L 1 := by
    calc L x = L (x • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = x * L 1 := by rw [L.map_smul, smul_eq_mul]
  rw [hlin, mul_comm]; exact mul_le_mul_of_nonneg_left hL hx

/-- **Theorem 2(ii)(c) (constructive 1D divergence without non-cancellation)**: if `Dz k 1 ≥ ρ > 1`,
`dθ k ≥ 0`, and `dθ r > 0`, then `‖bpttVecTangent dθ Dz T‖ → ∞` exponentially. -/
theorem tendsto_bpttVecTangent_real_atTop (dθ : ℕ → ℝ) (Dz : ℕ → ℝ →L[ℝ] ℝ) (r : ℕ)
    {ρ : ℝ} (hρ : 1 < ρ) (hDz : ∀ k, ρ ≤ Dz k 1) (hdθ_nonneg : ∀ k, 0 ≤ dθ k)
    (hdθ_pos : 0 < dθ r) :
    (∀ T ≥ r + 1, ρ ^ (T - (r + 1)) * dθ r ≤ bpttVecTangent dθ Dz T) ∧
      Tendsto (fun T ↦ ‖bpttVecTangent dθ Dz T‖) atTop atTop := by
  have hρ0 : 0 ≤ ρ := by linarith
  have htan_nonneg : ∀ n, 0 ≤ bpttVecTangent dθ Dz n := fun n ↦ by
    induction n with
    | zero => rw [bpttVecTangent_zero]
    | succ m ih =>
      rw [bpttVecTangent_succ]
      exact add_nonneg (hdθ_nonneg m) ((mul_nonneg hρ0 ih).trans (clm_real_ge_mul_of_nonneg (Dz m)
        (hDz m) ih))
  have hbound : ∀ k, ρ ^ k * dθ r ≤ bpttVecTangent dθ Dz (r + 1 + k) := fun k ↦ by
    induction k with
    | zero =>
      rw [add_zero, pow_zero, one_mul, bpttVecTangent_succ]
      linarith [clm_real_ge_mul_of_nonneg (Dz r) (hDz r) (htan_nonneg r),
        mul_nonneg hρ0 (htan_nonneg r)]
    | succ m ih =>
      rw [← add_assoc, bpttVecTangent_succ]
      have hstep := (mul_le_mul_of_nonneg_left ih hρ0).trans
        (clm_real_ge_mul_of_nonneg (Dz (r + 1 + m)) (hDz _) (htan_nonneg _))
      have hexp : ρ ^ (m + 1) * dθ r = ρ * (ρ ^ m * dθ r) := by rw [pow_succ']; ring
      linarith [hdθ_nonneg (r + 1 + m)]
  have hmain : ∀ T ≥ r + 1, ρ ^ (T - (r + 1)) * dθ r ≤ bpttVecTangent dθ Dz T := fun T hT ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
    simpa only [Nat.add_sub_cancel_left] using hbound k
  refine ⟨hmain, tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (r + 1)).mono fun T hT ↦ (hmain T hT).trans (le_abs_self _))
    (((tendsto_pow_atTop_atTop_of_one_lt hρ).comp (tendsto_sub_atTop_nat (r + 1))).atTop_mul_const
      hdθ_pos)⟩

/-- Entrywise nonnegativity is preserved by `matProd`. -/
lemma matProd_nonneg_of_nonneg {M : ℕ} (A : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (hA : ∀ k i j, 0 ≤ A k i j) (n : ℕ) (i j : Fin M) : 0 ≤ matProd A n i j := by
  induction n generalizing i j with
  | zero => rw [matProd_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [matProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA k i l) (ih l j)

/-- Entrywise diagonal lower bound `ρ ^ (t - r) ≤ matSubProd A r t i₀ i₀`. -/
lemma pow_le_matSubProd_diag_of_nonneg {M : ℕ} (A : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (hA : ∀ k i j, 0 ≤ A k i j) {i₀ : Fin M} {ρ : ℝ} (hρ : 0 ≤ ρ) (hdiag : ∀ k, ρ ≤ A k i₀ i₀)
    {r t : ℕ} (hrt : r ≤ t) : ρ ^ (t - r) ≤ matSubProd A r t i₀ i₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrt; clear hrt; rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, matSubProd_succ_right A (Nat.le_add_right r m), Matrix.mul_apply]
    have hmem := Finset.single_le_sum (f := fun l ↦ A (r + m) i₀ l * matSubProd A r (r + m) l i₀)
      (fun l _ ↦ mul_nonneg (hA (r + m) i₀ l)
        (by rw [matSubProd_def]; exact matProd_nonneg_of_nonneg _ (fun s ↦ hA (r + s)) _ l i₀))
      (Finset.mem_univ i₀)
    have hprod : ρ ^ (m + 1) ≤ A (r + m) i₀ i₀ * matSubProd A r (r + m) i₀ i₀ := by
      rw [pow_succ']; exact mul_le_mul (hdiag (r + m)) ih (pow_nonneg hρ m) (hA (r + m) i₀ i₀)
    exact hprod.trans hmem

private lemma mulVec_coord_nonneg {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (hB : ∀ i j, 0 ≤ B i j)
    {v : EuclideanSpace ℝ (Fin M)} (hv : ∀ i, 0 ≤ v i) (i : Fin M) :
    0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) B v) i := by
  rw [toEuclideanCLM_eq_symm_mulVec]
  change 0 ≤ ∑ j : Fin M, B i j * v.ofLp j
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hv j)

/-- **Theorem 2(ii)(c) (constructive multi-dimensional divergence without non-cancellation)**:
when all `A k` and `dθ k` are entrywise nonnegative, `1 < ρ ≤ A k i₀ i₀`, and `0 < dθ r i₀`,
`‖bpttVecTangent dθ (fun k ↦ toEuclideanCLM (A k)) T‖` diverges exponentially. -/
theorem tendsto_norm_bpttVecTangent_nonnegMatrix_atTop {M : ℕ}
    (A : ℕ → Matrix (Fin M) (Fin M) ℝ) (dθ : ℕ → EuclideanSpace ℝ (Fin M))
    (hA : ∀ k i j, 0 ≤ A k i j) {i₀ : Fin M} {ρ : ℝ} (hρ : 1 < ρ)
    (hdiag : ∀ k, ρ ≤ A k i₀ i₀) (hdθ_nonneg : ∀ k i, 0 ≤ dθ k i) {r : ℕ}
    (hdθ_pos : 0 < dθ r i₀) :
    let Dz := fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A k)
    (∀ T ≥ r + 1, ρ ^ (T - (r + 1)) * dθ r i₀ ≤ ‖bpttVecTangent dθ Dz T‖) ∧
      Tendsto (fun T ↦ ‖bpttVecTangent dθ Dz T‖) atTop atTop := by
  intro Dz
  have hρ0 : 0 ≤ ρ := by linarith
  have htan_nonneg : ∀ n i, 0 ≤ bpttVecTangent dθ Dz n i := fun n ↦ by
    induction n with
    | zero => intro i; rw [bpttVecTangent_zero]; simp
    | succ m ih =>
      intro i; rw [bpttVecTangent_succ]
      exact add_nonneg (hdθ_nonneg m i) (mulVec_coord_nonneg (A m) (hA m) ih i)
  have hmain : ∀ T ≥ r + 1, ρ ^ (T - (r + 1)) * dθ r i₀ ≤ ‖bpttVecTangent dθ Dz T‖ := by
    intro T hT
    obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
    have hnorm : |(bpttVecTangent dθ Dz (m + 1)) i₀| ≤ ‖bpttVecTangent dθ Dz (m + 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (bpttVecTangent dθ Dz (m + 1)) i₀
    by_cases hr_eq : r = m
    · subst hr_eq; rw [Nat.sub_self, pow_zero, one_mul]
      have hcoord : dθ r i₀ ≤ (bpttVecTangent dθ Dz (r + 1)) i₀ := by
        rw [bpttVecTangent_succ]
        exact le_add_of_nonneg_right (mulVec_coord_nonneg (A r) (hA r) (htan_nonneg r) i₀)
      exact (hcoord.trans (le_abs_self _)).trans hnorm
    · have hr_mem : r ∈ Finset.range m := Finset.mem_range.mpr (lt_of_le_of_ne (by omega) hr_eq)
      have hterm_le :
          ρ ^ (m + 1 - (r + 1)) * dθ r i₀ ≤ clmSubProd Dz (r + 1) (m + 1) (dθ r) i₀ := by
        rw [show Dz = fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A k) from rfl,
          ← toEuclideanCLM_matSubProd, toEuclideanCLM_eq_symm_mulVec]
        change ρ ^ (m + 1 - (r + 1)) * dθ r i₀ ≤
          ∑ j : Fin M, matSubProd A (r + 1) (m + 1) i₀ j * dθ r j
        have hmem := Finset.single_le_sum
          (f := fun j ↦ matSubProd A (r + 1) (m + 1) i₀ j * dθ r j)
          (fun j _ ↦ mul_nonneg
            (by rw [matSubProd_def]; exact matProd_nonneg_of_nonneg _ (fun s ↦ hA _) _ i₀ j)
            (hdθ_nonneg r j))
          (Finset.mem_univ i₀)
        exact (mul_le_mul_of_nonneg_right
          (pow_le_matSubProd_diag_of_nonneg A hA hρ0 hdiag hT) hdθ_pos.le).trans hmem
      have hsum_ge :
          clmSubProd Dz (r + 1) (m + 1) (dθ r) i₀ ≤ (bpttVecTangent dθ Dz (m + 1)) i₀ := by
        rw [bpttVecTangent_eq_sum]
        have hsum_le :
            clmSubProd Dz (r + 1) (m + 1) (dθ r) i₀ ≤
              (∑ t ∈ Finset.range m, clmSubProd Dz (t + 1) (m + 1) (dθ t)) i₀ := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.single_le_sum
            (f := fun t ↦ (clmSubProd Dz (t + 1) (m + 1) (dθ t)).ofLp i₀) (fun t _ ↦ ?_) hr_mem
          rw [show Dz = fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A k) from rfl,
            ← toEuclideanCLM_matSubProd]
          exact mulVec_coord_nonneg (matSubProd A (t + 1) (m + 1)) (fun i j ↦ by
            rw [matSubProd_def]; exact matProd_nonneg_of_nonneg _ (fun s ↦ hA _) _ i j)
            (hdθ_nonneg t) i₀
        simp only [PiLp.add_apply]; linarith [hdθ_nonneg m i₀]
      exact ((hterm_le.trans hsum_ge).trans (le_abs_self _)).trans hnorm
  exact ⟨hmain, tendsto_atTop_mono' atTop ((eventually_ge_atTop (r + 1)).mono hmain)
    (((tendsto_pow_atTop_atTop_of_one_lt hρ).comp (tendsto_sub_atTop_nat (r + 1))).atTop_mul_const
      hdθ_pos)⟩

/-- **Theorem 2(ii) concrete `StandardRNN` trajectory and step-loss gradient divergence**:
derives BPTT tangent and step-loss gradient divergence from `HasTopLyapunovExp` (`0 < lam`),
non-contracting directional coupling `hdir`, non-cancellation `hnc`, and `hDL`, with no
forcing-divergence assumption. -/
theorem StandardRNN.tendsto_deriv_paramOrbit_and_stepLoss_atTop {N M : ℕ} (rnn : StandardRNN N M)
    (m k : Fin M) (s : ℕ → Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M)) (f' : ℝ → ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin M) → ℝ) (DL : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
    (r : ℕ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hf : ∀ t (i : Fin M),
      let zt := seqOrbit (fun u ↦ rnn.step (s u)) z₀ t
      HasDerivAt rnn.act (f' (rnn.preact (s t) zt i)) (rnn.preact (s t) zt i))
    (hL : ∀ T, HasFDerivAt (L T) (DL T) (seqOrbit (fun u ↦ rnn.step (s u)) z₀ T))
    (hlyap : HasTopLyapunovExp
      (fun t ↦ rnn.jacobianMatrix f' (s t) (seqOrbit (fun u ↦ rnn.step (s u)) z₀ t)) lam)
    (hdir :
      let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
        fun t w z ↦ (rnn.withWeightEntry m k w).step (s t) z
      let zt := fun t ↦ paramOrbit F z₀ (rnn.weight m k) t
      let dθ : ℕ → EuclideanSpace ℝ (Fin M) := fun t ↦
        (zt t k * f' (rnn.preact (s t) (zt t) m)) • EuclideanSpace.single m (1 : ℝ)
      let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s t) (zt t))
      ∃ α > 0, ∀ᶠ T : ℕ in atTop,
        α * ‖clmSubProd Dz (r + 1) T‖ ≤ ‖clmSubProd Dz (r + 1) T (dθ r)‖)
    (hnc :
      let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
        fun t w z ↦ (rnn.withWeightEntry m k w).step (s t) z
      let zt := fun t ↦ paramOrbit F z₀ (rnn.weight m k) t
      let dθ : ℕ → EuclideanSpace ℝ (Fin M) := fun t ↦
        (zt t k * f' (rnn.preact (s t) (zt t) m)) • EuclideanSpace.single m (1 : ℝ)
      let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s t) (zt t))
      ∃ c > 0, ∀ᶠ T : ℕ in atTop,
        c * ‖clmSubProd Dz (r + 1) T (dθ r)‖ ≤ ‖bpttVecTangent dθ Dz T‖)
    (hDL :
      let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
        fun t w z ↦ (rnn.withWeightEntry m k w).step (s t) z
      let zt := fun t ↦ paramOrbit F z₀ (rnn.weight m k) t
      let dθ : ℕ → EuclideanSpace ℝ (Fin M) := fun t ↦
        (zt t k * f' (rnn.preact (s t) (zt t) m)) • EuclideanSpace.single m (1 : ℝ)
      let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s t) (zt t))
      ∀ᶠ T : ℕ in atTop,
        δ * ‖bpttVecTangent dθ Dz T‖ ≤ ‖DL T (bpttVecTangent dθ Dz T)‖) :
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
      fun t w z ↦ (rnn.withWeightEntry m k w).step (s t) z
    let zt := fun t ↦ paramOrbit F z₀ (rnn.weight m k) t
    let dθ : ℕ → EuclideanSpace ℝ (Fin M) := fun t ↦
      (zt t k * f' (rnn.preact (s t) (zt t) m)) • EuclideanSpace.single m (1 : ℝ)
    let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s t) (zt t))
    (∀ T, HasDerivAt (fun w ↦ paramOrbit F z₀ w T) (bpttVecTangent dθ Dz T) (rnn.weight m k)) ∧
    (∀ T, HasDerivAt (fun w ↦ totalLoss L F z₀ w T)
      (∑ t ∈ Finset.range T, DL t (bpttVecTangent dθ Dz t)) (rnn.weight m k)) ∧
    Tendsto (fun T ↦ ‖deriv (fun w ↦ paramOrbit F z₀ w T) (rnn.weight m k)‖) atTop atTop ∧
    Tendsto (fun T ↦ |deriv (fun w ↦ L T (paramOrbit F z₀ w T)) (rnn.weight m k)|) atTop atTop := by
  intro F zt dθ Dz
  have hzt_eq : ∀ t, paramOrbit F z₀ (rnn.weight m k) t =
      seqOrbit (fun u ↦ rnn.step (s u)) z₀ t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ n ih =>
      simp only [paramOrbit_succ, seqOrbit_succ, F, StandardRNN.withWeightEntry_self, ih]
  have hspan : ∀ t, bpttTangent (fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (dθ j)) Dz t 1 =
      bpttVecTangent dθ Dz t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ u ih => simp [bpttTangent_succ, bpttVecTangent_succ, ih]
  have hstep_deriv : ∀ T, HasDerivAt (fun w ↦ paramOrbit F z₀ w T)
      (bpttVecTangent dθ Dz T) (rnn.weight m k) := fun T ↦ by
    refine hasDerivAt_paramOrbit F z₀ (rnn.weight m k) dθ Dz T fun t _ ↦ ?_
    exact rnn.hasFDerivAt_withWeightEntry m k (s t) (zt t) (by
      simpa only [zt, hzt_eq t] using hf t)
  have hloss_deriv : ∀ T, HasDerivAt (fun w ↦ totalLoss L F z₀ w T)
      (∑ t ∈ Finset.range T, DL t (bpttVecTangent dθ Dz t)) (rnn.weight m k) := fun T ↦ by
    have htot := hasFDerivAt_totalLoss L F z₀ (rnn.weight m k) T
      (fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (dθ t)) Dz DL
      (fun t _ ↦ rnn.hasFDerivAt_withWeightEntry m k (s t) (zt t) (by
        simpa only [zt, hzt_eq t] using hf t))
      (fun t _ ↦ (hzt_eq t).symm ▸ hL t)
    refine htot.hasDerivAt.congr_deriv ?_
    simp only [sum_apply, ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hspan t]
  have hlyap_clm : HasTopLyapunovExpCLM Dz lam := by
    have hclm := hasTopLyapunovExp_iff_clm.mp hlyap
    have hDz_eq : Dz = fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (rnn.jacobianMatrix f' (s t) (seqOrbit (fun u ↦ rnn.step (s u)) z₀ t)) :=
      funext fun t ↦ by simp only [Dz, zt, hzt_eq t]
    rwa [hDz_eq]
  have hdiv_all := tendsto_norm_bpttVecTangent_and_loss_atTop_of_noncancellation
    dθ Dz DL r hlam hlyap_clm hδ hdir hnc hDL
  refine ⟨hstep_deriv, hloss_deriv, ?_, ?_⟩
  · refine hdiv_all.1.congr fun T ↦ ?_
    rw [(hstep_deriv T).deriv]
  · refine hdiv_all.2.congr fun T ↦ ?_
    have hLT : HasDerivAt (fun w ↦ L T (paramOrbit F z₀ w T))
        (DL T (bpttVecTangent dθ Dz T)) (rnn.weight m k) :=
      ((hzt_eq T).symm ▸ hL T).comp_hasDerivAt (rnn.weight m k) (hstep_deriv T)
    rw [hLT.deriv, Real.norm_eq_abs]

end Theorem2PartII

/-! ### Section 2: Necessary Condition for Chaos in LSTMs (Proposition 1) -/

section Proposition1LSTM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- From `HasTopLyapunovExpCLM J lam`, `‖clmProd J n‖ ^ (1 / n) → Real.exp lam`. -/
theorem HasTopLyapunovExpCLM.tendsto_rpow_one_div_norm_clmProd {J : ℕ → E →L[ℝ] E} {lam : ℝ}
    (hlyap : HasTopLyapunovExpCLM J lam) :
    Tendsto (fun n : ℕ ↦ ‖clmProd J n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp lam)) := by
  rw [hasTopLyapunovExpCLM_iff] at hlyap
  refine ((Real.continuous_exp.tendsto lam).comp hlyap.2).congr' ?_
  filter_upwards [hlyap.1] with n hn
  dsimp only [Function.comp_def]; rw [Real.rpow_def_of_pos hn, mul_one_div]

/-- Shifted `(T - 1)`-step root limit `‖clmProd J (T - 1)‖ ^ (1 / T) → Real.exp lam`
matching Eq. (39). -/
theorem HasTopLyapunovExpCLM.tendsto_rpow_one_div_norm_clmProd_sub_one {J : ℕ → E →L[ℝ] E}
    {lam : ℝ} (hlyap : HasTopLyapunovExpCLM J lam) :
    Tendsto (fun T : ℕ ↦ ‖clmProd J (T - 1)‖ ^ (1 / (T : ℝ))) atTop (𝓝 (Real.exp lam)) := by
  rw [hasTopLyapunovExpCLM_iff] at hlyap
  have hsub : Tendsto (fun T : ℕ ↦ T - 1) atTop atTop := tendsto_sub_atTop_nat 1
  have hinv : Tendsto (fun T : ℕ ↦ 1 / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun T : ℕ ↦ ((T - 1 : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 1) := by
    refine (by simpa using tendsto_const_nhds.sub hinv :
      Tendsto (fun T : ℕ ↦ (1 : ℝ) - 1 / (T : ℝ)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [Nat.cast_sub hT, Nat.cast_one, sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hprod : Tendsto (fun T : ℕ ↦ Real.log ‖clmProd J (T - 1)‖ / (T : ℝ)) atTop (𝓝 lam) := by
    have hm := (hlyap.2.comp hsub).mul hratio
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    dsimp only [Function.comp_def]
    have hT1 : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_div_cancel₀ hT1]
  refine ((Real.continuous_exp.tendsto lam).comp hprod).congr' ?_
  filter_upwards [hsub.eventually hlyap.1] with T hT
  dsimp only [Function.comp_def]; rw [Real.rpow_def_of_pos hT, mul_one_div]

/-- **Proposition 1 (lines 1239--1344)**: for an LSTM trajectory with
`0 < lam`, `‖fderiv ℝ ((lstmVecStep cell s)^[T - 1]) z₁‖ ^ (1 / T) → Real.exp lam > 1`, both
in operator form and via the `Fin M ⊕ Fin M` block-matrix product. -/
theorem lstm_tendsto_root_fderiv_iterate_of_hasTopLyapunovExpCLM {N M : ℕ}
    (cell : NeuralNetwork.LstmCell N M) (s : Fin N → ℝ) (z₁ : EuclideanSpace ℝ (Fin M ⊕ Fin M))
    {lam : ℝ} (hlyap : HasTopLyapunovExpCLM
      (fun k ↦ fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₁)) lam)
    (hlam : 0 < lam) :
    1 < Real.exp lam ∧
    Tendsto (fun T : ℕ ↦ ‖fderiv ℝ ((lstmVecStep cell s)^[T - 1]) z₁‖ ^ (1 / (T : ℝ)))
      atTop (𝓝 (Real.exp lam)) ∧
    Tendsto (fun T : ℕ ↦
      ‖matProd (fun k ↦ (Matrix.toEuclideanCLM (n := Fin M ⊕ Fin M) (𝕜 := ℝ)).symm
        (fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₁))) (T - 1)‖ ^ (1 / (T : ℝ)))
      atTop (𝓝 (Real.exp lam)) := by
  have hdiff : ∀ k, DifferentiableAt ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₁) :=
    fun k ↦ (contDiff_lstmVecStep cell (k := 1) s).differentiable (by simp) _
  have hlim := hlyap.tendsto_rpow_one_div_norm_clmProd_sub_one
  refine ⟨Real.one_lt_exp_iff.mpr hlam, hlim.congr fun T ↦ ?_, hlim.congr fun T ↦ ?_⟩
  · rw [fderiv_iterate_eq_clmProd (lstmVecStep cell s) z₁ (T - 1) fun k _ ↦ hdiff k]
  · rw [← fderiv_iterate_eq_clmProd (lstmVecStep cell s) z₁ (T - 1) fun k _ ↦ hdiff k,
      lstm_blockMatrix_fderiv_iterate, Matrix.l2_opNorm_toEuclideanCLM]

/-- **Proposition 1 (ergodic `μ`-a.e. LSTM corollary)**: `‖fderiv ℝ ((lstmVecStep cell s)^[T - 1])
z₁‖ ^ (1 / T) → Real.exp lam > 1` `μ`-almost everywhere when `A z = fderiv ℝ (lstmVecStep cell s)
z` `μ`-a.e. and `0 < subadditiveConstant (logOperatorCocycle (lstmVecStep cell s) A) μ`. -/
theorem lstm_ergodic_ae_tendsto_root {N M : ℕ} (hM : 0 < M)
    (cell : NeuralNetwork.LstmCell N M) (s : Fin N → ℝ)
    [MeasurableSpace (EuclideanSpace ℝ (Fin M ⊕ Fin M))]
    [BorelSpace (EuclideanSpace ℝ (Fin M ⊕ Fin M))]
    {μ : Measure (EuclideanSpace ℝ (Fin M ⊕ Fin M))} [IsProbabilityMeasure μ]
    (hT : Ergodic (lstmVecStep cell s) μ)
    {A : EuclideanSpace ℝ (Fin M ⊕ Fin M) →
      EuclideanSpace ℝ (Fin M ⊕ Fin M) ≃L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M)}
    (hA_eq : ∀ᵐ z ∂μ, (A z : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ]
      EuclideanSpace ℝ (Fin M ⊕ Fin M)) = fderiv ℝ (lstmVecStep cell s) z)
    (hint_A : Integrable (fun z ↦ Real.log ‖(A z :
      EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M))‖) μ)
    (hint_symm : Integrable (fun z ↦ Real.log ‖((A z).symm :
      EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M))‖) μ)
    (hpos : 0 < subadditiveConstant (logOperatorCocycle (lstmVecStep cell s) A) μ) :
    let lam := subadditiveConstant (logOperatorCocycle (lstmVecStep cell s) A) μ
    1 < Real.exp lam ∧
    ∀ᵐ z₁ ∂μ,
      Tendsto (fun T : ℕ ↦ ‖fderiv ℝ ((lstmVecStep cell s)^[T - 1]) z₁‖ ^ (1 / (T : ℝ)))
        atTop (𝓝 (Real.exp lam)) := by
  intro lam
  have : Nontrivial (EuclideanSpace ℝ (Fin M ⊕ Fin M)) := by
    refine ⟨⟨EuclideanSpace.single (Sum.inl ⟨0, hM⟩) 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ v (Sum.inl ⟨0, hM⟩)) h
    simp [EuclideanSpace.single] at h0
  have hcont : Continuous (fun z ↦ fderiv ℝ (lstmVecStep cell s) z) :=
    (contDiff_lstmVecStep cell (k := 2) s).continuous_fderiv (by simp)
  have hA_meas : AEStronglyMeasurable
      (fun z ↦ (A z : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ]
        EuclideanSpace ℝ (Fin M ⊕ Fin M))) μ :=
    hcont.aestronglyMeasurable.congr (hA_eq.mono fun _ h ↦ h.symm)
  have hstep_ae : ∀ k : ℕ, ∀ᵐ z₁ ∂μ,
      (A ((lstmVecStep cell s)^[k] z₁) :
        EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M)) =
      fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₁) := fun k ↦
    ((hT.toMeasurePreserving.iterate k).quasiMeasurePreserving).ae hA_eq
  have hall_ae : ∀ᵐ z₁ ∂μ, ∀ k : ℕ,
      (A ((lstmVecStep cell s)^[k] z₁) :
        EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M)) =
      fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₁) :=
    ae_all_iff.mpr hstep_ae
  refine ⟨Real.one_lt_exp_iff.mpr hpos, ?_⟩
  filter_upwards [ergodic_ae_hasTopLyapunovExpCLM hT hA_meas hint_A hint_symm, hall_ae]
    with z₁ hz₁ hz_eq
  have hlyap : HasTopLyapunovExpCLM
      (fun k ↦ fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₁)) lam := by
    simpa only [← hz_eq] using hz₁
  exact (lstm_tendsto_root_fderiv_iterate_of_hasTopLyapunovExpCLM cell s z₁ hlyap hpos).2.1

/-- Concrete 2D LSTM cell (`N = 1`, `M = 2`) with an unstable hyperbolic fixed point, witnessing
joint non-vacuity of `lstm_ergodic_ae_tendsto_root`. -/
noncomputable def witnessChaosLstmCell : NeuralNetwork.LstmCell 1 2 where
  inputGate := ⟨0, 0, 0⟩
  forgetGate := ⟨0, 0, 0⟩
  cellGate := ⟨0, 0, fun _ ↦ 1⟩
  outputGate := ⟨0, (32 : ℝ) • 1, fun _ ↦ -16 * Real.tanh (Real.tanh 1)⟩

/-- Joint non-vacuity witness for `lstm_ergodic_ae_tendsto_root`: an explicit `M = 2`
`NeuralNetwork.LstmCell` with an unstable hyperbolic fixed point `zStar` (`c* = tanh 1 > 0`,
`h* = tanh(c*) / 2`, expanding eigenvalue `8 * tanh(tanh 1) > 2 > 1`) satisfies every hypothesis
of `lstm_ergodic_ae_tendsto_root` under `μ = Measure.dirac zStar`. -/
theorem lstm_ergodic_ae_tendsto_root_nonvacuous :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) := borel _
    let c₀ : ℝ := Real.tanh (1 : ℝ)
    let α : ℝ := Real.tanh c₀
    let zStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      (lstmPairEquiv 2).symm (fun _ ↦ α / 2, fun _ ↦ c₀)
    let μ : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) := Measure.dirac zStar
    ∃ A : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
      Ergodic (lstmVecStep witnessChaosLstmCell 0) μ ∧
      (∀ᵐ z ∂μ, (A z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) = fderiv ℝ (lstmVecStep witnessChaosLstmCell 0) z) ∧
      Integrable (fun z ↦ Real.log ‖(A z :
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))‖) μ ∧
      Integrable (fun z ↦ Real.log ‖((A z).symm :
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))‖) μ ∧
      0 < subadditiveConstant (logOperatorCocycle (lstmVecStep witnessChaosLstmCell 0) A) μ ∧
      1 < Real.exp
        (subadditiveConstant (logOperatorCocycle (lstmVecStep witnessChaosLstmCell 0) A) μ) ∧
      ∀ᵐ z₁ ∂μ, Tendsto (fun T : ℕ ↦
        ‖fderiv ℝ ((lstmVecStep witnessChaosLstmCell 0)^[T - 1]) z₁‖ ^ (1 / (T : ℝ)))
        atTop (𝓝 (Real.exp (subadditiveConstant
          (logOperatorCocycle (lstmVecStep witnessChaosLstmCell 0) A) μ))) := by
  intro _ c₀ α zStar μ
  have : BorelSpace (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) := ⟨rfl⟩
  have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hc₀_gt : (1 / 2 : ℝ) < c₀ := by
    dsimp only [c₀]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hpos : 0 < Real.exp 1 + Real.exp (-1) := by positivity
    rw [lt_div_iff₀ hpos, Real.exp_neg]
    have hexp_inv : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [inv_eq_one_div, one_div_lt_one_div (by positivity) (by norm_num)]
      exact hexp1
    nlinarith
  have htanh_half : (1 / 4 : ℝ) < Real.tanh (1 / 2 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hpos : 0 < Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ)) := by positivity
    rw [lt_div_iff₀ hpos, Real.exp_neg]
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hgt1 : 1 < Real.exp (1 / 2 : ℝ) := by
      have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      nlinarith
    have hmul := mul_lt_mul_of_pos_right (show (5 / 3 : ℝ) < Real.exp 1 by linarith)
      (inv_pos.mpr (Real.exp_pos (1 / 2 : ℝ)))
    have hinv_lt : 5 * (Real.exp (1 / 2 : ℝ))⁻¹ < 3 * Real.exp (1 / 2 : ℝ) := by
      calc 5 * (Real.exp (1 / 2 : ℝ))⁻¹ = 3 * ((5 / 3 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹) := by ring
        _ < 3 * (Real.exp 1 * (Real.exp (1 / 2 : ℝ))⁻¹) := by linarith
        _ = 3 * Real.exp (1 / 2 : ℝ) := by
            rw [← hsq, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    nlinarith
  have hα_gt : (1 / 4 : ℝ) < α := htanh_half.trans (Real.tanh_strictMono hc₀_gt)
  have h8α_gt : (2 : ℝ) < 8 * α := by linarith
  have hsig0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero]; norm_num
  have hfix : lstmVecStep witnessChaosLstmCell 0 zStar = zStar := by
    refine PiLp.ext fun x ↦ ?_
    cases x with
    | inl j =>
      simp only [witnessChaosLstmCell, neg_mul, lstmVecStep_def,
        ContinuousLinearEquiv.apply_symm_apply, NeuralNetwork.LstmCell.step_def,
        NeuralNetwork.LstmCell.stepHidden_def, NeuralNetwork.LstmGate.eval_apply,
        NeuralNetwork.LstmGate.preact_apply, mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Matrix.zero_apply, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zero_add,
        NeuralNetwork.LstmCell.stepCell_apply, add_zero, hsig0, one_div,
        NeuralNetwork.LstmCell.stepCell_def, lstmPairEquiv_symm_inl, zStar]
      rw [show (32 : ℝ) * (α / 2) + -(16 * Real.tanh (Real.tanh 1)) = 0 by dsimp only [α, c₀]; ring,
        hsig0]
      rw [show (2 : ℝ)⁻¹ * c₀ + (2 : ℝ)⁻¹ * Real.tanh 1 = c₀ by dsimp only [c₀]; ring]
      dsimp only [α]; ring
    | inr j =>
      simp [lstmVecStep_def, NeuralNetwork.LstmCell.step_def, NeuralNetwork.LstmCell.stepCell_def,
        NeuralNetwork.LstmGate.eval_apply, NeuralNetwork.LstmGate.preact_apply,
        witnessChaosLstmCell, zStar, hsig0]
      dsimp only [c₀]; ring
  let β : ℝ := (1 / 4 : ℝ) * (1 / Real.cosh c₀ ^ 2)
  let M₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks ((8 * α) • 1) (β • 1) 0 ((1 / 2 : ℝ) • 1)
  let M₀_inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks ((1 / (8 * α)) • 1) ((-(β / (4 * α))) • 1) 0 ((2 : ℝ) • 1)
  have hM_mul1 : M₀ * M₀_inv = 1 := by
    dsimp only [M₀, M₀_inv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have hα_ne : α ≠ 0 := (by linarith : 0 < α).ne'
    congr 1 <;> ext i j <;> simp [Matrix.one_apply] <;> split_ifs <;> field_simp [hα_ne] <;> ring
  have hM_mul2 : M₀_inv * M₀ = 1 := by
    dsimp only [M₀, M₀_inv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have hα_ne : α ≠ 0 := (by linarith : 0 < α).ne'
    congr 1 <;> ext i j <;> simp [Matrix.one_apply] <;> split_ifs <;> field_simp [hα_ne] <;> ring
  let J₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    { toLinearEquiv :=
        { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ) M₀
          invFun := Matrix.toEuclideanCLM (𝕜 := ℝ) M₀_inv
          left_inv := fun v ↦ by
            refine PiLp.ext fun x ↦ ?_
            simp [Matrix.mulVec_mulVec, hM_mul2]
          right_inv := fun v ↦ by
            refine PiLp.ext fun x ↦ ?_
            simp [Matrix.mulVec_mulVec, hM_mul1]
          map_add' := (Matrix.toEuclideanCLM (𝕜 := ℝ) M₀).map_add
          map_smul' := (Matrix.toEuclideanCLM (𝕜 := ℝ) M₀).map_smul }
      continuous_toFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) M₀).continuous
      continuous_invFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) M₀_inv).continuous }
  have hJ₀_coe : (J₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) = Matrix.toEuclideanCLM (𝕜 := ℝ) M₀ :=
    rfl
  have hfd : HasFDerivAt (lstmVecStep witnessChaosLstmCell 0) (Matrix.toEuclideanCLM (𝕜 := ℝ) M₀)
      zStar := by
    have hstep_coord : ∀ x : Fin 2 ⊕ Fin 2, HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ (lstmVecStep witnessChaosLstmCell 0 z) x)
        (∑ y : Fin 2 ⊕ Fin 2, M₀ x y • EuclideanSpace.proj (𝕜 := ℝ) y) zStar := by
      intro x
      cases x with
      | inr j =>
        have heq : (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
            (lstmVecStep witnessChaosLstmCell 0 z) (Sum.inr j)) =
            fun z ↦ (1 / 2 : ℝ) * z (Sum.inr j) + (1 / 2 : ℝ) * c₀ := by
          ext z
          simp [lstmVecStep_def, NeuralNetwork.LstmCell.step_def,
            NeuralNetwork.LstmCell.stepCell_def, NeuralNetwork.LstmGate.eval_apply,
            NeuralNetwork.LstmGate.preact_apply, witnessChaosLstmCell, hsig0, c₀]
        rw [heq]
        have hd := ((hasFDerivAt_const (1 / 2 : ℝ) zStar).mul
          (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).hasFDerivAt).add_const ((1 / 2 : ℝ) * c₀)
        refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [M₀, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          Fintype.sum_sum_type, mul_comm]
      | inl j =>
        have heq : (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
            (lstmVecStep witnessChaosLstmCell 0 z) (Sum.inl j)) =
            fun z ↦ Real.sigmoid (32 * z (Sum.inl j) - 16 * α) *
              Real.tanh ((1 / 2 : ℝ) * z (Sum.inr j) + (1 / 2 : ℝ) * c₀) := by
          ext z
          simp [lstmVecStep_def, NeuralNetwork.LstmCell.step_def,
            NeuralNetwork.LstmCell.stepHidden_def, NeuralNetwork.LstmCell.stepCell_def,
            NeuralNetwork.LstmGate.eval_apply, NeuralNetwork.LstmGate.preact_apply,
            witnessChaosLstmCell, hsig0, Matrix.smul_apply, Matrix.one_apply, Matrix.mulVec,
            dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
          dsimp only [α, c₀]; ring
        rw [heq]
        have harg1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
            (32 : ℝ) * z (Sum.inl j) - 16 * α)
            ((32 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)) zStar := by
          have hd := ((hasFDerivAt_const (32 : ℝ) zStar).mul
            (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).hasFDerivAt).sub_const (16 * α)
          refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
          simp
        have harg2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
            (1 / 2 : ℝ) * z (Sum.inr j) + (1 / 2 : ℝ) * c₀)
            ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)) zStar := by
          have hd := ((hasFDerivAt_const (1 / 2 : ℝ) zStar).mul
            (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).hasFDerivAt).add_const ((1 / 2 : ℝ) * c₀)
          refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
          simp
        have hval1 : (32 : ℝ) * zStar (Sum.inl j) - 16 * α = 0 := by
          simp [zStar]; ring
        have hval2 : (1 / 2 : ℝ) * zStar (Sum.inr j) + (1 / 2 : ℝ) * c₀ = c₀ := by
          simp [zStar]; ring
        have hsig_fd := (hval1 ▸ Real.hasDerivAt_sigmoid 0).comp_hasFDerivAt zStar harg1
        have htanh_fd := (hval2 ▸ Real.hasDerivAt_tanh c₀).comp_hasFDerivAt zStar harg2
        have hmul_fd := hsig_fd.fun_mul htanh_fd
        refine hmul_fd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        dsimp only [Function.comp_def]
        simp only [hval1, hval2, hsig0, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
          Fintype.sum_sum_type, M₀, β, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        dsimp only [α]; ring
    have hpi := hasFDerivAt_pi.mpr hstep_coord
    have hcomp :=
      (EuclideanSpace.equiv (Fin 2 ⊕ Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
        zStar hpi
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ PiLp.ext fun x ↦ ?_)
    simp [Matrix.mulVec, dotProduct]
  have hT_erg : Ergodic (lstmVecStep witnessChaosLstmCell 0) μ := by
    refine ⟨⟨(contDiff_lstmVecStep witnessChaosLstmCell (k := 0) 0).continuous.measurable, ?_⟩,
      ⟨fun {s} hs _ ↦ ?_⟩⟩
    · rw [Measure.map_dirac'
          (contDiff_lstmVecStep witnessChaosLstmCell (k := 0) 0).continuous.measurable,
        hfix]
    · rw [Filter.eventuallyEmptyOrUniv_iff]
      by_cases hz : zStar ∈ s
      · exact Or.inl (by simp [μ, hz])
      · exact Or.inr (by simp [μ, hz])
  have hA_ae : ∀ᵐ z ∂μ, (J₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) = fderiv ℝ (lstmVecStep witnessChaosLstmCell 0) z := by
    have hcont_df : Continuous (fun z ↦ fderiv ℝ (lstmVecStep witnessChaosLstmCell 0) z) :=
      (contDiff_lstmVecStep witnessChaosLstmCell (k := 2) 0).continuous_fderiv (by simp)
    rw [ae_dirac_iff (isClosed_eq continuous_const hcont_df).measurableSet]
    exact hfd.fderiv.symm
  have hpow_e : ∀ n : ℕ,
      operatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀) n zStar
        (EuclideanSpace.single (Sum.inl (0 : Fin 2)) (1 : ℝ)) =
      (8 * α) ^ n • EuclideanSpace.single (Sum.inl (0 : Fin 2)) (1 : ℝ) := by
    intro n
    induction n with
    | zero => simp [operatorCocycle_zero]
    | succ k ih =>
      rw [operatorCocycle_succ, ContinuousLinearMap.comp_apply, ih, map_smul, hJ₀_coe]
      have hstep1 : Matrix.toEuclideanCLM (𝕜 := ℝ) M₀
          (EuclideanSpace.single (Sum.inl (0 : Fin 2)) (1 : ℝ)) =
          (8 * α) • EuclideanSpace.single (Sum.inl (0 : Fin 2)) (1 : ℝ) := by
        refine PiLp.ext fun x ↦ ?_
        cases x with
        | inl i =>
          fin_cases i <;>
            simp [M₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, EuclideanSpace.single,
              Matrix.one_apply]
        | inr i =>
          fin_cases i <;>
            simp [M₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, EuclideanSpace.single]
      rw [hstep1, smul_smul, mul_comm ((8 * α) ^ k), pow_succ']
  have hnorm_ge : ∀ n : ℕ, (8 * α) ^ n ≤
      ‖operatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀) n zStar‖ := by
    intro n
    let e₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      EuclideanSpace.single (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) (1 : ℝ)
    have he_norm : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2)
    have h8α_nn : 0 ≤ (8 * α) ^ n := pow_nonneg (by linarith) n
    calc (8 * α) ^ n
        = ‖(8 * α) ^ n‖ * 1 := by rw [Real.norm_of_nonneg h8α_nn, mul_one]
      _ = ‖(8 * α) ^ n • e₀‖ := by rw [norm_smul, he_norm]
      _ = ‖operatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀) n zStar e₀‖ := by
          rw [hpow_e n]
      _ ≤ ‖operatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀) n zStar‖ * ‖e₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖operatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀) n zStar‖ := by
          rw [he_norm, mul_one]
  have hlim := ergodic_ae_hasTopLyapunovExpCLM hT_erg (A := fun _ ↦ J₀)
    aestronglyMeasurable_const (integrable_const _) (integrable_const _)
  have hzStar_lim : HasTopLyapunovExpCLM (fun _ ↦ (J₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)))
      (subadditiveConstant (logOperatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀))
        μ) := (Filter.Eventually.exists hlim).choose_spec
  have hlog_ge : ∀ n ≥ 1, Real.log (8 * α) ≤
      Real.log ‖clmProd (fun _ ↦ (J₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) n‖ / (n : ℝ) := by
    intro n hn
    have hpos_n : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hpos_n]
    calc Real.log (8 * α) * n = Real.log ((8 * α) ^ n) := by rw [Real.log_pow]; ring
      _ ≤ Real.log ‖operatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀) n
            zStar‖ := Real.log_le_log (by positivity) (hnorm_ge n)
      _ = Real.log ‖clmProd (fun _ ↦ (J₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ]
            EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) n‖ := by
          rw [← clmProd_eq_operatorCocycle]
  have hpos : 0 < subadditiveConstant
      (logOperatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀)) μ := by
    have hsub_ge : Real.log (8 * α) ≤
        subadditiveConstant (logOperatorCocycle (lstmVecStep witnessChaosLstmCell 0) (fun _ ↦ J₀))
          μ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hzStar_lim.2
        ((eventually_ge_atTop 1).mono fun n hn ↦ hlog_ge n hn)
    exact lt_of_lt_of_le (Real.log_pos (by linarith)) hsub_ge
  have hmain := lstm_ergodic_ae_tendsto_root (by norm_num) witnessChaosLstmCell 0 hT_erg hA_ae
    (integrable_const _) (integrable_const _) hpos
  exact ⟨fun _ ↦ J₀, hT_erg, hA_ae, integrable_const _, integrable_const _, hpos,
    hmain.1, hmain.2⟩

end Proposition1LSTM

/-! ### Section 3: Unitary RNN Non-Chaos for Nonpositive Biases (Proposition 2) -/

section Proposition2UnitaryRNN

/-- Any sequence of `1`-Lipschitz step maps is globally non-expansive on `seqOrbit`. -/
theorem seqOrbit_dist_le_of_lipschitzWith_one {X : Type*} [PseudoMetricSpace X] (F : ℕ → X → X)
    (hF : ∀ t, LipschitzWith 1 (F t)) (z₁ z₂ : X) (n : ℕ) :
    dist (seqOrbit F z₁ n) (seqOrbit F z₂ n) ≤ dist z₁ z₂ := by
  induction n with
  | zero => simp [seqOrbit_zero]
  | succ k ih =>
    rw [seqOrbit_succ, seqOrbit_succ]
    have hstep := (hF k).dist_le_mul (seqOrbit F z₁ k) (seqOrbit F z₂ k)
    rw [NNReal.coe_one, one_mul] at hstep
    exact hstep.trans ih

/-- **Proposition 2 (repaired metric no-chaos, non-autonomous)**: for `u : UnitaryRNN N M` with
`∀ i, u.bias i ≤ 0` and any `s : ℕ → Fin N → ℂ`, `dist (z₁(n)) (z₂(n)) ≤ dist z₁ z₂`. -/
theorem UnitaryRNN.seqOrbit_dist_le_of_nonpos {N M : ℕ} (u : UnitaryRNN N M)
    (hb : ∀ i, u.bias i ≤ 0) (s : ℕ → Fin N → ℂ) (z₁ z₂ : EuclideanSpace ℂ (Fin M)) (n : ℕ) :
    dist (seqOrbit (fun t ↦ u.step (s t)) z₁ n) (seqOrbit (fun t ↦ u.step (s t)) z₂ n) ≤
      dist z₁ z₂ :=
  seqOrbit_dist_le_of_lipschitzWith_one (fun t ↦ u.step (s t))
    (fun t ↦ u.lipschitzWith_step_of_nonpos hb (s t)) z₁ z₂ n

/-- **Proposition 2 (repaired metric no-chaos, autonomous)**. -/
theorem UnitaryRNN.iterate_dist_le_of_nonpos {N M : ℕ} (u : UnitaryRNN N M)
    (hb : ∀ i, u.bias i ≤ 0) (s₀ : Fin N → ℂ) (z₁ z₂ : EuclideanSpace ℂ (Fin M)) (n : ℕ) :
    dist ((u.step s₀)^[n] z₁) ((u.step s₀)^[n] z₂) ≤ dist z₁ z₂ := by
  simpa only [← seqOrbit_const] using u.seqOrbit_dist_le_of_nonpos hb (fun _ ↦ s₀) z₁ z₂ n

/-- A real Fréchet derivative of a `1`-Lipschitz map has operator norm at most `1`. -/
theorem norm_le_one_of_lipschitzWith_one_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → E} {J : E →L[ℝ] E} {x : E}
    (hg : LipschitzWith 1 g) (hJ : HasFDerivAt g J x) : ‖J‖ ≤ 1 := by
  rw [← hJ.fderiv]
  have hcomp : ‖fderiv ℝ (g ∘ (id : E → E)) x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖fderiv ℝ (id : E → E) x‖ :=
    hg.norm_fderiv_comp_le differentiableAt_id
  have hid : ‖fderiv ℝ (id : E → E) x‖ ≤ 1 := by
    rw [fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  simpa using hcomp.trans (by simpa using hid)

/-- Any operator sequence with `∀ k, ‖J k‖ ≤ 1` has `‖clmProd J n‖ ≤ 1` and `lam ≤ 0`. -/
theorem topLyapunovExpCLM_nonpos_of_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : ℕ → E →L[ℝ] E} (hJ : ∀ k, ‖J k‖ ≤ 1) :
    (∀ n, ‖clmProd J n‖ ≤ 1) ∧
    (∀ lam, HasTopLyapunovExpCLM J lam → lam ≤ 0) ∧
    (¬ ∃ lam > 0, HasTopLyapunovExpCLM J lam) := by
  have hprod : ∀ n, ‖clmProd J n‖ ≤ 1 := fun n ↦
    (norm_clmProd_le J n).trans (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hJ k))
  have hnonpos : ∀ lam, HasTopLyapunovExpCLM J lam → lam ≤ 0 := fun lam hlyap ↦ by
    rw [hasTopLyapunovExpCLM_iff] at hlyap
    refine le_of_tendsto hlyap.2 ?_
    filter_upwards [hlyap.1] with n hn
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hn.le (hprod n)) (Nat.cast_nonneg n)
  exact ⟨hprod, hnonpos, fun ⟨lam, hpos, hlyap⟩ ↦ not_lt_of_ge (hnonpos lam hlyap) hpos⟩

/-- **Proposition 2 (repaired Lyapunov no-chaos)**: along any
`ℝ`-differentiable trajectory of `UnitaryRNN` with `∀ i, u.bias i ≤ 0`, `‖J k‖ ≤ 1`,
`‖clmProd J n‖ ≤ 1`, and no positive top Lyapunov exponent exists. -/
theorem UnitaryRNN.lyapunov_nonpos_of_nonpos_bias {N M : ℕ} (u : UnitaryRNN N M)
    (hb : ∀ i, u.bias i ≤ 0) (s : ℕ → Fin N → ℂ) (z₀ : EuclideanSpace ℂ (Fin M))
    (J : ℕ → EuclideanSpace ℂ (Fin M) →L[ℝ] EuclideanSpace ℂ (Fin M))
    (hJ : ∀ k, HasFDerivAt (u.step (s k)) (J k) (seqOrbit (fun t ↦ u.step (s t)) z₀ k)) :
    (∀ k, ‖J k‖ ≤ 1) ∧
    (∀ n, ‖clmProd J n‖ ≤ 1) ∧
    (∀ lam, HasTopLyapunovExpCLM J lam → lam ≤ 0) ∧
    (¬ ∃ lam > 0, HasTopLyapunovExpCLM J lam) :=
  let hstep : ∀ k, ‖J k‖ ≤ 1 := fun k ↦
    norm_le_one_of_lipschitzWith_one_hasFDerivAt (u.lipschitzWith_step_of_nonpos hb (s k)) (hJ k)
  ⟨hstep, topLyapunovExpCLM_nonpos_of_norm_le_one hstep⟩

end Proposition2UnitaryRNN

/-! ### Section 4: Necessary Norm Conditions for Chaos in Standard RNNs (Corollary 1) -/

section Corollary1StandardRNN

/-- Along a differentiable `StandardRNN` trajectory with `‖diag(f'(preact))‖ ≤ γ`,
`‖matProd J n‖ ≤ (‖rnn.weight‖ * γ) ^ n`. -/
theorem StandardRNN.norm_matProd_jacobianMatrix_le {N M : ℕ} (rnn : StandardRNN N M)
    (f' : ℝ → ℝ) (s : ℕ → Fin N → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin M)) {γ : ℝ}
    (hγ : ∀ k, ‖Matrix.diagonal (fun i ↦ f' (rnn.preact (s k) (z k) i))‖ ≤ γ) (n : ℕ) :
    ‖matProd (fun k ↦ rnn.jacobianMatrix f' (s k) (z k)) n‖ ≤ (‖rnn.weight‖ * γ) ^ n := by
  refine (norm_matProd_le _ n).trans ?_
  calc ∏ k ∈ Finset.range n, ‖rnn.jacobianMatrix f' (s k) (z k)‖
      ≤ ∏ _k ∈ Finset.range n, (‖rnn.weight‖ * γ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        have hstep := rnn.norm_jacobianMatrix_le f' (s k) (z k)
        rw [mul_comm] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left (hγ k) (norm_nonneg _))
    _ = (‖rnn.weight‖ * γ) ^ n := by simp

/-- Trajectory chain rule connecting `StandardRNN.step` iterations with `matProd`. -/
theorem StandardRNN.hasFDerivAt_seqOrbit_step {N M : ℕ} (rnn : StandardRNN N M)
    (f' : ℝ → ℝ) (s : ℕ → Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M))
    (hf : ∀ k, ∀ i : Fin M,
      HasDerivAt rnn.act (f' (rnn.preact (s k) (seqOrbit (fun t ↦ rnn.step (s t)) z₀ k) i))
        (rnn.preact (s k) (seqOrbit (fun t ↦ rnn.step (s t)) z₀ k) i)) (n : ℕ) :
    HasFDerivAt (fun w ↦ seqOrbit (fun t ↦ rnn.step (s t)) w n)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (matProd (fun k ↦ rnn.jacobianMatrix f' (s k)
          (seqOrbit (fun t ↦ rnn.step (s t)) z₀ k)) n)) z₀ := by
  rw [toEuclideanCLM_matProd]
  exact hasFDerivAt_seqOrbit (fun t ↦ rnn.step (s t)) _ z₀ n fun k _ ↦ rnn.hasFDerivAt_step (s k)
    (hf k)

/-- **Corollary 1 (lines 1998--2026)**: `0 < lam` and
`HasTopLyapunovExp J lam` force `1 < ‖rnn.weight‖ * γ`. -/
theorem StandardRNN.one_lt_weight_mul_of_hasTopLyapunovExp {N M : ℕ} (rnn : StandardRNN N M)
    (f' : ℝ → ℝ) (s : ℕ → Fin N → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin M)) {γ lam : ℝ}
    (hγ : ∀ k, ‖Matrix.diagonal (fun i ↦ f' (rnn.preact (s k) (z k) i))‖ ≤ γ)
    (hlam : 0 < lam)
    (hlyap : HasTopLyapunovExp (fun k ↦ rnn.jacobianMatrix f' (s k) (z k)) lam) :
    1 < ‖rnn.weight‖ * γ := by
  by_contra hle
  have hmul_nonneg : 0 ≤ ‖rnn.weight‖ * γ :=
    mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hγ 0))
  have hprod_le : ∀ n, ‖matProd (fun k ↦ rnn.jacobianMatrix f' (s k) (z k)) n‖ ≤ 1 := fun n ↦
    (rnn.norm_matProd_jacobianMatrix_le f' s z hγ n).trans (pow_le_one₀ hmul_nonneg (not_lt.mp hle))
  have hclm := hasTopLyapunovExp_iff_clm.mp hlyap
  rw [hasTopLyapunovExpCLM_iff] at hclm
  have hlam_nonpos : lam ≤ 0 := by
    refine le_of_tendsto hclm.2 ?_
    filter_upwards [hclm.1] with n hn
    have hnorm :
        ‖clmProd (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s j) (z j))) n‖ ≤
          1 := by
      simpa only [← toEuclideanCLM_matProd, Matrix.l2_opNorm_toEuclideanCLM] using hprod_le n
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hn.le hnorm) (Nat.cast_nonneg n)
  exact not_lt_of_ge hlam_nonpos hlam

/-- Global diagonal derivative bound `‖diag(deriv Real.tanh (preact))‖ ≤ 1`. -/
theorem StandardRNN.norm_diagonal_deriv_tanh_le_one {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    ‖Matrix.diagonal (fun i ↦ deriv Real.tanh (rnn.preact s z i))‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hc_pos : 0 < Real.cosh (rnn.preact s z i) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
  rw [Real.deriv_tanh, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc_pos)]
  exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh (rnn.preact s z i)]) hc_pos.le

/-- **Corollary 1 Remark (`tanh`)**: `1 < ‖rnn.weight‖` is necessary for chaos with `Real.tanh`.
-/
theorem StandardRNN.one_lt_norm_weight_of_tanh_chaos {N M : ℕ} (rnn : StandardRNN N M)
    (s : ℕ → Fin N → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin M)) {lam : ℝ} (hlam : 0 < lam)
    (hlyap : HasTopLyapunovExp (fun k ↦ rnn.jacobianMatrix (deriv Real.tanh) (s k) (z k)) lam) :
    (∀ n, ‖matProd (fun k ↦ rnn.jacobianMatrix (deriv Real.tanh) (s k) (z k)) n‖ ≤
      ‖rnn.weight‖ ^ n) ∧ 1 < ‖rnn.weight‖ := by
  have hγ := fun k ↦ rnn.norm_diagonal_deriv_tanh_le_one (s k) (z k)
  exact ⟨fun n ↦ by simpa only [mul_one] using rnn.norm_matProd_jacobianMatrix_le _ s z hγ n,
    by simpa only [mul_one] using rnn.one_lt_weight_mul_of_hasTopLyapunovExp _ s z hγ hlam hlyap⟩

/-- Global diagonal derivative bound `‖diag(deriv Real.sigmoid (preact))‖ ≤ 1 / 4`. -/
theorem StandardRNN.norm_diagonal_deriv_sigmoid_le_quarter {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    ‖Matrix.diagonal (fun i ↦ deriv Real.sigmoid (rnn.preact s z i))‖ ≤ 1 / 4 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i; rw [Real.norm_eq_abs, abs_of_pos (Real.deriv_sigmoid_pos _)]
  exact Real.deriv_sigmoid_le_quarter _

/-- **Corollary 1 Remark (`sigmoid`)**: `4 < ‖rnn.weight‖` is necessary for chaos with
`Real.sigmoid`. -/
theorem StandardRNN.four_lt_norm_weight_of_sigmoid_chaos {N M : ℕ} (rnn : StandardRNN N M)
    (s : ℕ → Fin N → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin M)) {lam : ℝ} (hlam : 0 < lam)
    (hlyap : HasTopLyapunovExp (fun k ↦ rnn.jacobianMatrix (deriv Real.sigmoid) (s k) (z k)) lam) :
    (∀ n, ‖matProd (fun k ↦ rnn.jacobianMatrix (deriv Real.sigmoid) (s k) (z k)) n‖ ≤
      (‖rnn.weight‖ * (1 / 4)) ^ n) ∧ 4 < ‖rnn.weight‖ := by
  have hγ := fun k ↦ rnn.norm_diagonal_deriv_sigmoid_le_quarter (s k) (z k)
  have hmul := rnn.one_lt_weight_mul_of_hasTopLyapunovExp (deriv Real.sigmoid) s z hγ hlam hlyap
  exact ⟨fun n ↦ rnn.norm_matProd_jacobianMatrix_le (deriv Real.sigmoid) s z hγ n, by linarith⟩

end Corollary1StandardRNN

/-! ### Non-Degenerate Intended-Domain Witness (`M = 2` Unstable Orbit & Loss Divergence) -/

section NonDegenerateWitness

/-- Concrete 2D linear `StandardRNN 1 2` with `W = diag(2, 1/2)` and identity activation, realizing
the repaired hypotheses of `StandardRNN.tendsto_deriv_paramOrbit_and_stepLoss_atTop` on a genuine
`M = 2` unstable saddle orbit with positive Lyapunov exponent `Real.log 2 > 0`. -/
noncomputable def witnessSaddleRNN : StandardRNN 1 2 where
  weight := Matrix.diagonal ![2, 1 / 2]
  inputWeight := 0
  bias := 0
  act := id

lemma witnessSaddleRNN_weight : witnessSaddleRNN.weight = Matrix.diagonal ![2, 1 / 2] := by rfl
lemma witnessSaddleRNN_inputWeight : witnessSaddleRNN.inputWeight = 0 := by rfl
lemma witnessSaddleRNN_bias : witnessSaddleRNN.bias = 0 := by rfl
lemma witnessSaddleRNN_act : witnessSaddleRNN.act = id := by rfl

private lemma witnessSaddleRNN_orbit (t : ℕ) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t) 0 = (2 : ℝ) ^ t ∧
    (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t) 1 = (1 / 2 : ℝ) ^ t := by
  intro z₀
  induction t with
  | zero => simp [z₀]
  | succ k ih =>
    simp only [seqOrbit_succ, StandardRNN.step_apply, StandardRNN.preact_apply]
    have h0 : (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ k).ofLp 0 = (2 : ℝ) ^ k := ih.1
    have h1 : (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ k).ofLp 1 = (1 / 2 : ℝ) ^ k := ih.2
    simp only [show witnessSaddleRNN.weight = Matrix.diagonal ![2, 1 / 2] from rfl,
      Matrix.mulVec_diagonal, show witnessSaddleRNN.inputWeight = 0 from rfl,
      Matrix.zero_mulVec, Pi.zero_apply, show witnessSaddleRNN.bias = 0 from rfl,
      add_zero, show witnessSaddleRNN.act = id from rfl, id_eq]
    simp [h0, h1, pow_succ']

private lemma witnessSaddleRNN_jacobian (z : EuclideanSpace ℝ (Fin 2)) :
    witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0 z = Matrix.diagonal ![2, 1 / 2] := by
  rw [StandardRNN.jacobianMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessSaddleRNN]

private lemma witnessSaddleRNN_subProd_e0 (r t : ℕ) (hrt : r ≤ t) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    clmSubProd (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) D) r t
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      (2 : ℝ) ^ (t - r) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  intro D
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrt
  clear hrt
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, clmSubProd_succ_right _ (Nat.le_add_right r m),
      ContinuousLinearMap.comp_apply, ih, map_smul, pow_succ']
    have hD1 : Matrix.toEuclideanCLM (𝕜 := ℝ) D (EuclideanSpace.single (0 : Fin 2) 1) =
        (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [D, EuclideanSpace.single]
    rw [hD1, smul_smul, mul_comm ((2 : ℝ) ^ m)]

/-- Concrete `M = 2` joint inhabitation check for `HasTopLyapunovExp`,
`StandardRNN.tendsto_deriv_paramOrbit_and_stepLoss_atTop`, and full BPTT/loss divergence. -/
theorem witnessSaddleRNN_bptt_and_loss_diverge :
    let z₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ (z 0) ^ 2
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ w z ↦ (witnessSaddleRNN.withWeightEntry 0 0 w).step 0 z
    HasTopLyapunovExp (fun t ↦ witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0
      (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)) (Real.log 2) ∧
    Tendsto (fun T ↦ ‖deriv (fun w ↦ paramOrbit F z₀ w T) (witnessSaddleRNN.weight 0 0)‖)
      atTop atTop ∧
    Tendsto (fun T ↦ |deriv (fun w ↦ L T (paramOrbit F z₀ w T)) (witnessSaddleRNN.weight 0 0)|)
      atTop atTop := by
  intro z₀ L F
  let s : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
  have hz_eq : ∀ t, paramOrbit F z₀ (witnessSaddleRNN.weight 0 0) t =
      seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ n ih =>
      simp only [paramOrbit_succ, seqOrbit_succ, F, StandardRNN.withWeightEntry_self, ih]
  let dθ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (paramOrbit F z₀ (witnessSaddleRNN.weight 0 0) t 0 * 1) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let Dz : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun t ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0
      (paramOrbit F z₀ (witnessSaddleRNN.weight 0 0) t))
  have hDz_const : ∀ t, Dz t = Matrix.toEuclideanCLM (𝕜 := ℝ) D := fun _ ↦ by
    dsimp only [Dz]; rw [witnessSaddleRNN_jacobian]
  have hdθ_eq : ∀ t, dθ t = (2 : ℝ) ^ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := fun t ↦ by
    dsimp only [dθ]; rw [hz_eq t, mul_one]; exact congrArg (· • _) (witnessSaddleRNN_orbit t).1
  have htan_eq : ∀ T, bpttVecTangent dθ Dz T =
      (∑ _k ∈ Finset.range T, (2 : ℝ) ^ (T - 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    intro T
    induction T with
    | zero => simp [bpttVecTangent_zero]
    | succ m ih =>
      rw [bpttVecTangent_succ, ih, hdθ_eq m, hDz_const m, map_smul]
      have hD1 : Matrix.toEuclideanCLM (𝕜 := ℝ) D (EuclideanSpace.single (0 : Fin 2) 1) =
          (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [D, EuclideanSpace.single]
      rw [hD1, smul_smul, ← add_smul]
      congr 1
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_succ, pow_succ]
        ring
  have hnorm_mat : ∀ n : ℕ, ‖matProd (fun t ↦ witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0
      (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)) n‖ = (2 : ℝ) ^ n := fun n ↦ by
    have hfun : (fun t ↦ witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0
        (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)) = fun _ ↦ D :=
      funext fun _ ↦ witnessSaddleRNN_jacobian _
    have hpow : D ^ n = Matrix.diagonal ![(2 : ℝ) ^ n, (1 / 2 : ℝ) ^ n] := by
      induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ k ih =>
        rw [pow_succ', ih, show D = Matrix.diagonal ![2, 1 / 2] from rfl,
          Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']
    rw [hfun, matProd_const, hpow, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · change |(2 : ℝ) ^ n| ≤ (2 : ℝ) ^ n; rw [abs_of_pos (by positivity)]
      · change |(1 / 2 : ℝ) ^ n| ≤ (2 : ℝ) ^ n
        rw [abs_of_pos (by positivity)]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    · simpa [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n)] using
        (norm_le_pi_norm ![(2 : ℝ) ^ n, (1 / 2 : ℝ) ^ n] 0)
  have hlyap : HasTopLyapunovExp (fun t ↦ witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0
      (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)) (Real.log 2) := by
    refine ⟨Eventually.of_forall fun n ↦ by rw [hnorm_mat n]; positivity,
      tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)⟩
    dsimp only
    rw [hnorm_mat n, Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  let DL : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun t ↦
    ((2 : ℝ) * (2 : ℝ) ^ t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hL : ∀ t : ℕ, HasFDerivAt (L t) (DL t)
      (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t) := fun t ↦ by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      (x := seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)
    have heq : L t = fun z ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z) *
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z) := funext fun z ↦ sq (z 0)
    rw [heq]
    refine (hp.fun_mul hp).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have h0 := (witnessSaddleRNN_orbit t).1; dsimp only at h0
    change (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t 0) * v 0 +
        (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t 0) * v 0 =
      ((2 : ℝ) * (2 : ℝ) ^ t) * v 0
    rw [h0]; ring
  have hsub_eq : ∀ T ≥ 1, clmSubProd Dz 1 T (dθ 0) =
      (2 : ℝ) ^ (T - 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := fun T hT ↦ by
    rw [show Dz = fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) D from funext hDz_const,
      hdθ_eq 0, pow_zero, one_smul]
    exact witnessSaddleRNN_subProd_e0 1 T hT
  have htan_norm : ∀ T ≥ 1, ‖bpttVecTangent dθ Dz T‖ = (T : ℝ) * (2 : ℝ) ^ (T - 1) := by
    intro T _
    rw [htan_eq T, Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_smul, Real.norm_of_nonneg
      (by positivity), (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, mul_one]
  have hspec := witnessSaddleRNN.tendsto_deriv_paramOrbit_and_stepLoss_atTop 0 0 s z₀
    (fun _ ↦ 1) L DL 0 (Real.log_pos one_lt_two) one_pos
    (fun _ _ ↦ by simpa [witnessSaddleRNN] using hasDerivAt_id _) hL hlyap ?_ ?_ ?_
  · exact ⟨hlyap, hspec.2.2.1, hspec.2.2.2⟩
  · refine ⟨1, one_pos, eventually_ge_atTop 1 |>.mono fun T hT ↦ ?_⟩
    rw [one_mul, show (0 + 1 : ℕ) = 1 from rfl, hsub_eq T hT, norm_smul,
      Real.norm_of_nonneg (pow_nonneg zero_le_two _),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, mul_one]
    have hDz_sub : clmSubProd Dz 1 T =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (matSubProd (fun _ ↦ D) 1 T) := by
      rw [show Dz = fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) D from funext hDz_const,
        ← toEuclideanCLM_matSubProd]
    rw [hDz_sub, Matrix.l2_opNorm_toEuclideanCLM, matSubProd_def, matProd_const]
    have hpow : D ^ (T - 1) = Matrix.diagonal ![(2 : ℝ) ^ (T - 1), (1 / 2 : ℝ) ^ (T - 1)] := by
      induction (T - 1) with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ k ih =>
        rw [pow_succ', ih, show D = Matrix.diagonal ![2, 1 / 2] from rfl,
          Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']
    rw [hpow, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i
      · change |(2 : ℝ) ^ (T - 1)| ≤ (2 : ℝ) ^ (T - 1); rw [abs_of_pos (by positivity)]
      · change |(1 / 2 : ℝ) ^ (T - 1)| ≤ (2 : ℝ) ^ (T - 1)
        rw [abs_of_pos (by positivity)]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · refine ⟨1, one_pos, eventually_ge_atTop 1 |>.mono fun T hT ↦ ?_⟩
    rw [one_mul, show (0 + 1 : ℕ) = 1 from rfl, hsub_eq T hT, htan_norm T hT, norm_smul,
      Real.norm_of_nonneg (pow_nonneg zero_le_two _),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, mul_one]
    exact le_mul_of_one_le_left (pow_nonneg zero_le_two _) (by exact_mod_cast hT)
  · refine eventually_ge_atTop 1 |>.mono fun T hT ↦ ?_
    have hDL_eq : ‖DL T (bpttVecTangent dθ Dz T)‖ =
        (2 * (2 : ℝ) ^ T) * ((T : ℝ) * (2 : ℝ) ^ (T - 1)) := by
      rw [htan_eq T, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [DL]; rw [smul_apply, smul_eq_mul, map_smul, smul_eq_mul]
      have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by simp [EuclideanSpace.single]
      rw [h0, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [one_mul, htan_norm T hT, hDL_eq]
    have h2 : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ one_le_two
    exact le_mul_of_one_le_left (by positivity) (by linarith)

end NonDegenerateWitness

end Papers.arxiv_2110_07238
