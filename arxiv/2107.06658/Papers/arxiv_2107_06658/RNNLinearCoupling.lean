module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.MultiscaleODE

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Papers.arxiv_2107_06658.InvariantManifold
import Papers.arxiv_2107_06658.LinearCouplingLift
import Papers.arxiv_2107_06658.RNNGeneral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Linear-Coupling Continuous-Time RNN Approximation Theorem (`arXiv:2107.06658`, Theorem 5.6)

Formalizes Theorem 5.6 (`\label{t:rnnThm}`), the sharpness counterexample for constant
activations in Assumption A8 (`\label{Asigma}`), and the intended-domain `Real.tanh` witness from
Section 5.3.2 and Section 8.3 (Appendix, `\label{sec:rnnproof}`) of Matthew E. Levine and
Andrew M. Stuart, *A Framework for Machine Learning of Model Error in Dynamical Systems*
(`arXiv:2107.06658v3`):

1. **Theorem 5.6 (`\label{t:rnnThm}`, `linearCoupling_rnn_universal_approx`)**: universal
   approximation of the observed trajectory `x(t)` of `\label{eq:fgmdag}` (`ε = 1`) on `[0, T]` by
   a continuous-time linear-coupling RNN `\label{eq:hybridRNN_cont}` under Assumptions A7–A9
   (with explicit non-constancy of `σ₀`). Smooth `C²` bump-function mollification of `m†`
   (`mollify_lipschitz_contDiff2`) combined with `local_lipschitz_errorTimeDerivField` avoids any
   extra `C¹` or `C²` hypotheses on `f₀, m†, g†, h†`.
2. **Constant-activation sharpness counterexample (`counterexample_Asigma_constant_activation`)**:
   shows that `σ₀ ≡ 0` satisfies every stated clause of Assumption A8 (`\label{Asigma}`), yet
   fails universal approximation on `ẋ = y, ẏ = 1`.
3. **Intended-domain `Real.tanh` witness (`witness_linearCoupling_rnn`)**: instantiates all
   hypotheses of `linearCoupling_rnn_universal_approx` on a nontrivial coupled 2D damped system
   with `σ₀ = Real.tanh`.

## Main declarations

* `Papers.arxiv_2107_06658.linearCoupling_rnn_universal_approx`: Theorem 5.6
  (`\label{t:rnnThm}`).
* `Papers.arxiv_2107_06658.counterexample_Asigma_constant_activation`: sharpness counterexample
  for non-constancy of `σ₀` in Assumption 8 (`\label{Asigma}`).
* `Papers.arxiv_2107_06658.witness_linearCoupling_rnn`: intended-domain non-vacuity witness
  with `Real.tanh`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 5.3.2 Theorem 5.6 (`\label{t:rnnThm}`) & Section 8.3 (Appendix, `\label{sec:rnnproof}`):
  `linearCoupling_rnn_universal_approx` (see `README.md#formalization-notes` for the
  non-constancy hypothesis on `σ₀` in Assumption 8).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Set Topology WithLp
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section LinearCouplingTheorem

variable {dx dy : ℕ}

private lemma coupledSol_mollify_close
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {mDag m_ε : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {Lf₀ Lm Lg : ℝ≥0} (hf₀ : LipschitzWith Lf₀ f₀) (hm : LipschitzWith Lm mDag)
    (hm_ε : LipschitzWith Lm m_ε) (hg : LipschitzWith Lg gDag)
    {T rOut δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hm_approx : ∀ p, ‖mDag p - m_ε p‖ ≤ (Lm : ℝ) * rOut)
    (hrOut_eq : rOut = (δ / 4) / (((Lm : ℝ) + 1) * T *
      Real.exp (((max (Lf₀ + Lm) (‖(1 : ℝ)⁻¹‖₊ * Lg) : ℝ≥0) : ℝ) * T)))
    (z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t -
        coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε hg 1) z₀ t‖ ≤ δ / 4 := by
  let hLip_true := lipschitzWith_coupledRHS hf₀ hm hg 1
  let hLip_ε := lipschitzWith_coupledRHS hf₀ hm_ε hg 1
  let L_true : ℝ≥0 := max (Lf₀ + Lm) (‖(1 : ℝ)⁻¹‖₊ * Lg)
  let η₀ : ℝ := (Lm : ℝ) * rOut
  have hη₀_nn : 0 ≤ η₀ := by
    have hrOut_pos : 0 < rOut := by rw [hrOut_eq]; positivity
    exact mul_nonneg Lm.coe_nonneg hrOut_pos.le
  have hv_approx : ∀ z ∈ (Set.univ :
      Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))),
      ‖coupledRHS f₀ mDag gDag 1 z - coupledRHS f₀ m_ε gDag 1 z‖ ≤ η₀ := fun z _ ↦ by
    rw [coupledRHS_def, coupledRHS_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    have h1 : f₀ z.1 + mDag z - (f₀ z.1 + m_ε z) = mDag z - m_ε z := by abel
    rw [h1]
    exact max_le (hm_approx z) hη₀_nn
  intro t ht
  have hgron := norm_sub_globalSolution_le_of_uniform_approx (S := Set.univ)
    (w₀ := z₀) (wδ₀ := z₀) hLip_true hLip_ε hη₀_nn hv_approx (fun _ _ ↦ trivial) t ht
  rw [sub_self, norm_zero, zero_add] at hgron
  have hη₀_T_exp : η₀ * T * Real.exp ((L_true : ℝ) * t) ≤ δ / 4 := by
    have hexp_t : Real.exp ((L_true : ℝ) * t) ≤ Real.exp ((L_true : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L_true.coe_nonneg)
    have hrOut_pos : 0 < rOut := by rw [hrOut_eq]; positivity
    have hLm_lt : (Lm : ℝ) ≤ (Lm : ℝ) + 1 := by linarith
    have hexp_pos : 0 < Real.exp ((L_true : ℝ) * T) := Real.exp_pos _
    have hLm1_pos : (0 : ℝ) < (Lm : ℝ) + 1 := by positivity
    calc
      η₀ * T * Real.exp ((L_true : ℝ) * t)
          ≤ η₀ * T * Real.exp ((L_true : ℝ) * T) := by
        exact mul_le_mul_of_nonneg_left hexp_t (mul_nonneg hη₀_nn hT.le)
      _ ≤ (((Lm : ℝ) + 1) * rOut) * T * Real.exp ((L_true : ℝ) * T) := by
        dsimp [η₀]
        gcongr
      _ = δ / 4 := by
        rw [hrOut_eq]
        dsimp [L_true]
        field_simp
  exact hgron.trans hη₀_T_exp

/-- **Theorem 5.6 (`\label{t:rnnThm}`, universal approximation by continuous-time linear-coupling
hybrid RNNs)**:
under Assumptions A7 (`\label{A1}`), A8 (`\label{Asigma}`, with non-constancy
`∃ t₁ t₂, σ₀ t₁ ≠ σ₀ t₂`), and A9 (`\label{A3}`), for every `δ > 0` there exist hidden dimension
`d_r > 0` and linear-coupling RNN parameters `P : LinearCouplingRNN dx dr` (with global Lipschitz
bound `hLip` on `P.rhs f₀ σ₀`) such that for every initial condition `(x₀, y₀) ∈ B(0, ρ₀)` of
`\label{eq:fgmdag}` (`ε = 1`), there exists an RNN initial condition
`u₀ = (x_δ(0), r_δ(0)) ∈ ℝ^{dx} × ℝ^{dr}` such that `‖x(t) - x_δ(t)‖ ≤ δ` for all `t ∈ [0, T]`.

By mollifying `m†` into `m_ε ∈ C²` (preserving the exact Lipschitz constant `Lm`) and swapping the
comparison pivot in Gronwall to the exact augmented field `augmentedInvariantRHS` for `m_ε`, no
`C¹`/`C²` hypotheses on `f₀, m†, g†` are needed and the Gronwall exponential rate `L₁` depends only
on the mollified system on a fixed compact ball (independent of neural-network weights). -/
theorem linearCoupling_rnn_universal_approx
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {Lf₀ Lm Lg : ℝ≥0} (hf₀ : LipschitzWith Lf₀ f₀) (hm : LipschitzWith Lm mDag)
    (hg : LipschitzWith Lg gDag)
    {σ₀ : ℝ → ℝ} (hσ : IsBoundedMonotoneC1 σ₀) (hσ_nc : ∃ t₁ t₂ : ℝ, σ₀ t₁ ≠ σ₀ t₂)
    {T ρ₀ ρT : ℝ} (hT : 0 < T)
    (hball : HasBallBound (coupledRHS f₀ mDag gDag 1)
      (lipschitzWith_coupledRHS hf₀ hm hg 1) T ρ₀ ρT)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (dr : ℕ) (P : LinearCouplingRNN dx dr) (K : ℝ≥0) (hLip : LipschitzWith K (P.rhs f₀ σ₀)),
      0 < dr ∧
      ∀ z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ρ₀,
        ∃ u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr),
          ∀ t ∈ Icc (0 : ℝ) T,
            ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t).1 -
              (P.sol f₀ σ₀ hLip u₀ t).1‖ ≤ δ := by
  let L_true : ℝ≥0 := max (Lf₀ + Lm) (‖(1 : ℝ)⁻¹‖₊ * Lg)
  let rOut : ℝ := (δ / 4) / (((Lm : ℝ) + 1) * T * Real.exp ((L_true : ℝ) * T))
  have hrOut : 0 < rOut := by dsimp [rOut]; positivity
  obtain ⟨m_ε, hm_ε_lip, hm_ε_cd, hm_ε_approx⟩ := mollify_lipschitz_contDiff2 mDag hm hrOut
  have hm_close := coupledSol_mollify_close hf₀ hm hm_ε_lip hg hT hδ hm_ε_approx rfl
  let Rxy : ℝ := max ρT 0
  have hK_mε : IsCompact (Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) (Rxy + δ / 4)) :=
    isCompact_closedBall 0 (Rxy + δ / 4)
  obtain ⟨Mm, hMm⟩ := hK_mε.exists_bound_of_continuousOn hm_ε_lip.continuous.continuousOn
  let R : ℝ := max (Rxy + δ / 4) (max Mm 0)
  have hR_nn : 0 ≤ R := le_trans (by dsimp [Rxy]; positivity) (le_max_left _ _)
  let K_aug_xy := Metric.closedBall
    (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) (R + 1)
  have hK_aug_xy : IsCompact K_aug_xy := isCompact_closedBall 0 (R + 1)
  obtain ⟨hh_cont, Lh_nn, hLh_nn, hh_lip⟩ :=
    local_lipschitz_errorTimeDerivField hf₀ hm_ε_lip hg hm_ε_cd (R + 1)
  let L₁ : ℝ := max ((Lf₀ : ℝ) + 1) (max (Lg : ℝ) Lh_nn)
  have hL₁_nn : 0 ≤ L₁ := le_trans (by positivity) (le_max_left _ _)
  have hv₁_lip : ∀ u ∈ Metric.closedBall
      (0 : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × EuclideanSpace ℝ (Fin dx))
      (R + 1),
      ∀ v ∈ Metric.closedBall
      (0 : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × EuclideanSpace ℝ (Fin dx))
      (R + 1),
      ‖augmentedInvariantRHS f₀ m_ε gDag u - augmentedInvariantRHS f₀ m_ε gDag v‖ ≤
        L₁ * ‖u - v‖ := by
    intro u hu v hv
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hu hv
    have hu1 : u.1 ∈ K_aug_xy := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_left _ _).trans hu
    have hv1 : v.1 ∈ K_aug_xy := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_left _ _).trans hv
    rw [augmentedInvariantRHS_def, augmentedInvariantRHS_def, Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub]
    have hnorm_u1 : ‖u.1 - v.1‖ ≤ ‖u - v‖ := by simp [Prod.norm_def]
    have hnorm_u11 : ‖u.1.1 - v.1.1‖ ≤ ‖u - v‖ := by
      have : ‖u.1.1 - v.1.1‖ ≤ ‖u.1 - v.1‖ := by simp [Prod.norm_def]
      exact this.trans hnorm_u1
    have hnorm_u2 : ‖u.2 - v.2‖ ≤ ‖u - v‖ := by simp [Prod.norm_def]
    have h1 : ‖f₀ u.1.1 + u.2 - (f₀ v.1.1 + v.2)‖ ≤ L₁ * ‖u - v‖ := by
      have heq : f₀ u.1.1 + u.2 - (f₀ v.1.1 + v.2) = (f₀ u.1.1 - f₀ v.1.1) + (u.2 - v.2) := by
        abel
      rw [heq]
      have hf : ‖f₀ u.1.1 - f₀ v.1.1‖ ≤ (Lf₀ : ℝ) * ‖u.1.1 - v.1.1‖ := by
        simpa [dist_eq_norm] using hf₀.dist_le_mul u.1.1 v.1.1
      have hL1 : (Lf₀ : ℝ) + 1 ≤ L₁ := le_max_left _ _
      calc
        ‖(f₀ u.1.1 - f₀ v.1.1) + (u.2 - v.2)‖ ≤ ‖f₀ u.1.1 - f₀ v.1.1‖ + ‖u.2 - v.2‖ :=
          norm_add_le _ _
        _ ≤ (Lf₀ : ℝ) * ‖u - v‖ + ‖u - v‖ := by
          nlinarith [hf, hnorm_u11, hnorm_u2, Lf₀.coe_nonneg]
        _ = ((Lf₀ : ℝ) + 1) * ‖u - v‖ := by ring
        _ ≤ L₁ * ‖u - v‖ := mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)
    have h2 : ‖gDag u.1 - gDag v.1‖ ≤ L₁ * ‖u - v‖ := by
      have hg_d : ‖gDag u.1 - gDag v.1‖ ≤ (Lg : ℝ) * ‖u.1 - v.1‖ := by
        simpa [dist_eq_norm] using hg.dist_le_mul u.1 v.1
      have hLg : (Lg : ℝ) ≤ L₁ := le_trans (le_max_left _ _) (le_max_right _ _)
      calc
        ‖gDag u.1 - gDag v.1‖ ≤ (Lg : ℝ) * ‖u.1 - v.1‖ := hg_d
        _ ≤ (Lg : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_left hnorm_u1 Lg.coe_nonneg
        _ ≤ L₁ * ‖u - v‖ := mul_le_mul_of_nonneg_right hLg (norm_nonneg _)
    have h3 : ‖errorTimeDerivField f₀ m_ε gDag u.1 - errorTimeDerivField f₀ m_ε gDag v.1‖ ≤
        L₁ * ‖u - v‖ := by
      have hLh_le : Lh_nn ≤ L₁ := le_trans (le_max_right _ _) (le_max_right _ _)
      calc
        ‖errorTimeDerivField f₀ m_ε gDag u.1 - errorTimeDerivField f₀ m_ε gDag v.1‖
            ≤ Lh_nn * ‖u.1 - v.1‖ := hh_lip u.1 hu1 v.1 hv1
        _ ≤ Lh_nn * ‖u - v‖ := mul_le_mul_of_nonneg_left hnorm_u1 hLh_nn
        _ ≤ L₁ * ‖u - v‖ := mul_le_mul_of_nonneg_right hLh_le (norm_nonneg _)
    exact max_le (max_le h1 h2) h3
  let η : ℝ := min (δ / 2) 1 / (2 * T * Real.exp (L₁ * T))
  have hη : 0 < η := by positivity
  have hsmall_min : η * T * Real.exp (L₁ * T) < min (δ / 2) 1 := by
    have hpos : 0 < T * Real.exp (L₁ * T) := by positivity
    have hmin_pos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) zero_lt_one
    have heq : η * T * Real.exp (L₁ * T) = min (δ / 2) 1 / 2 := by
      dsimp [η]; field_simp
    linarith
  obtain ⟨Ng, Cg, Bg, Ag, cg, _, hCg_surj, hCg_approx⟩ :=
    exists_surjective_twoLayerNN_approx hσ.contDiff hσ.bounded hσ_nc hK_aug_xy hg.continuous hη
  obtain ⟨Nh, Ch, Bh, Ah, ch, _, hCh_surj, hCh_approx⟩ :=
    exists_surjective_twoLayerNN_approx hσ.contDiff hσ.bounded hσ_nc hK_aug_xy hh_cont hη
  let P := linearCouplingRNNOfTwoLayer Cg Bg Ag cg Ch Bh Ah ch
  obtain ⟨K_P, hLip_P⟩ := exists_lipschitzWith_linearCouplingRNN_rhs hf₀ hσ P
  refine ⟨Ng + Nh, P, K_P, hLip_P, by omega, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨zδ₀, hzδ₀⟩ := hCg_surj z₀.2
  obtain ⟨nδ₀, hnδ₀⟩ := hCh_surj (m_ε z₀)
  let r₀ : EuclideanSpace ℝ (Fin (Ng + Nh)) := WithLp.toLp 2 (Fin.append zδ₀.ofLp nδ₀.ofLp)
  refine ⟨(z₀.1, r₀), fun t ht ↦ ?_⟩
  let Fapprox : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
      EuclideanSpace ℝ (Fin dx) →
      (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
      EuclideanSpace ℝ (Fin dx) :=
    fun q ↦ ((f₀ q.1.1 + q.2,
              Cg.toEuclideanLin (entrywiseActivation σ₀
                (Bg.toEuclideanLin q.1.1 + Ag.toEuclideanLin q.1.2 + cg))),
             Ch.toEuclideanLin (entrywiseActivation σ₀
                (Bh.toEuclideanLin q.1.1 + Ah.toEuclideanLin q.1.2 + ch)))
  obtain ⟨Lσ_raw, hLσ_raw⟩ := hσ.bounded_deriv
  let Lσ : ℝ≥0 := ⟨max Lσ_raw 0, le_max_right _ _⟩
  have hσ_lip_g : LipschitzWith Lσ (entrywiseActivation σ₀ :
      EuclideanSpace ℝ (Fin Ng) → EuclideanSpace ℝ (Fin Ng)) :=
    lipschitzWith_entrywiseActivation hσ.contDiff fun s ↦ (hLσ_raw s).trans (le_max_left _ _)
  have hσ_lip_h : LipschitzWith Lσ (entrywiseActivation σ₀ :
      EuclideanSpace ℝ (Fin Nh) → EuclideanSpace ℝ (Fin Nh)) :=
    lipschitzWith_entrywiseActivation hσ.contDiff fun s ↦ (hLσ_raw s).trans (le_max_left _ _)
  have hFapprox_lip : ∃ K₂ : ℝ≥0, LipschitzWith K₂ Fapprox := by
    have hp2 : LipschitzWith 1 (Prod.snd : ((EuclideanSpace ℝ (Fin dx) ×
        EuclideanSpace ℝ (Fin dy)) × EuclideanSpace ℝ (Fin dx)) →
        EuclideanSpace ℝ (Fin dx)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Prod.dist_eq]
    have hp11 : LipschitzWith 1 (fun q : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
        EuclideanSpace ℝ (Fin dx) ↦ q.1.1) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hp12 : LipschitzWith 1 (fun q : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
        EuclideanSpace ℝ (Fin dx) ↦ q.1.2) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hcomp1 : LipschitzWith (Lf₀ + 1) (fun q : (EuclideanSpace ℝ (Fin dx) ×
        EuclideanSpace ℝ (Fin dy)) × EuclideanSpace ℝ (Fin dx) ↦ f₀ q.1.1 + q.2) := by
      have ha : LipschitzWith Lf₀ (fun q : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
          EuclideanSpace ℝ (Fin dx) ↦ f₀ q.1.1) := by
        have h := hf₀.comp hp11
        simpa [Function.comp_def, mul_one] using h
      exact ha.add hp2
    have hcomp2 :=
      Cg.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp <|
        hσ_lip_g.comp <|
          (((Bg.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp hp11).add
            (Ag.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp hp12)).add
            (LipschitzWith.const cg))
    have hcomp3 :=
      Ch.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp <|
        hσ_lip_h.comp <|
          (((Bh.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp hp11).add
            (Ah.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp hp12)).add
            (LipschitzWith.const ch))
    exact ⟨_, (hcomp1.prodMk hcomp2).prodMk hcomp3⟩
  obtain ⟨K₂, hK₂⟩ := hFapprox_lip
  let projZ : EuclideanSpace ℝ (Fin (Ng + Nh)) →L[ℝ] EuclideanSpace ℝ (Fin Ng) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ WithLp.toLp 2 fun i ↦ r.ofLp (Fin.castAdd Nh i)
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
  let projN : EuclideanSpace ℝ (Fin (Ng + Nh)) →L[ℝ] EuclideanSpace ℝ (Fin Nh) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ WithLp.toLp 2 fun i ↦ r.ofLp (Fin.natAdd Ng i)
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
  let w_proj : ℝ → (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
      EuclideanSpace ℝ (Fin dx) :=
    fun s ↦ (((P.sol f₀ σ₀ hLip_P (z₀.1, r₀) s).1,
              Cg.toEuclideanLin (projZ (P.sol f₀ σ₀ hLip_P (z₀.1, r₀) s).2)),
             Ch.toEuclideanLin (projN (P.sol f₀ σ₀ hLip_P (z₀.1, r₀) s).2))
  have hw_proj_deriv : ∀ s, HasDerivAt w_proj (Fapprox (w_proj s)) s := fun s ↦
    linearCouplingRNNOfTwoLayer_projects_to_approx Cg Bg Ag cg Ch Bh Ah ch hLip_P (z₀.1, r₀) s
  have hw_proj_0 : w_proj 0 = (z₀, m_ε z₀) := by
    have h0 : P.sol f₀ σ₀ hLip_P (z₀.1, r₀) 0 = (z₀.1, r₀) := P.sol_zero f₀ σ₀ hLip_P (z₀.1, r₀)
    have hZ0 : projZ r₀ = zδ₀ := by ext i; simp [projZ, r₀, Fin.append_left]
    have hN0 : projN r₀ = nδ₀ := by ext i; simp [projN, r₀, Fin.append_right]
    simp [w_proj, h0, hZ0, hN0, hzδ₀, hnδ₀]
  have hw_proj_eq : w_proj = ODE.globalSolution Fapprox hK₂ (z₀, m_ε z₀) := by
    have h := ODE.eq_globalSolution Fapprox hK₂ hw_proj_deriv
    rwa [hw_proj_0] at h
  let w_true : ℝ → (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
      EuclideanSpace ℝ (Fin dx) :=
    fun s ↦ (coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ s,
             m_ε (coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ s))
  have hw_true_0 : w_true 0 = (z₀, m_ε z₀) := by simp [w_true]
  have hw_true_deriv : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt w_true (augmentedInvariantRHS f₀ m_ε gDag (w_true s)) s := fun s _ ↦
    coupledSol_lifted_solves_augmented (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1)
      (hm_ε_cd.differentiable (by norm_num)) z₀ s
  have hw_true_stay : ∀ s ∈ Icc (0 : ℝ) T, ‖w_true s‖ ≤ R := fun s hs ↦ by
    have hmem : coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ s ∈
        Metric.ball 0 ρT := hball z₀ hz₀ s hs
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hdiff := hm_close z₀ s hs
    have h1 : ‖coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ s‖ ≤
        Rxy + δ / 4 := by
      have htri : ‖coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ s‖ ≤
          ‖coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ s‖ +
            ‖coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ s -
              coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ s‖ := by
        rw [norm_sub_rev]
        exact norm_le_norm_add_norm_sub' _ _
      have hRxy : ρT ≤ Rxy := le_max_left ρT 0
      linarith
    have h2 : ‖m_ε (coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ s)‖ ≤
        Mm :=
      hMm _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact h1)
    rw [Prod.norm_def]
    exact max_le (h1.trans (le_max_left _ _))
      (h2.trans (le_trans (le_max_left Mm 0) (le_max_right _ _)))
  have happrox_aug : ∀ q ∈ Metric.closedBall
      (0 : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × EuclideanSpace ℝ (Fin dx))
      (R + 1),
      ‖augmentedInvariantRHS f₀ m_ε gDag q - Fapprox q‖ ≤ η := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hq
    have hq1 : q.1 ∈ K_aug_xy := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_left _ _).trans hq
    rw [augmentedInvariantRHS_def, Prod.norm_def, Prod.norm_def]
    simp only [Fapprox, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    exact max_le (max_le hη.le (hCg_approx q.1 hq1)) (hCh_approx q.1 hq1)
  have hboot := norm_sub_le_of_local_lipschitz_bootstrap hK₂ hL₁_nn hT hη hv₁_lip happrox_aug
    (hsmall_min.trans_le (min_le_right (δ / 2) 1)) hw_true_0 hw_true_deriv hw_true_stay t ht
  have hproj_x :
      ‖(coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ t).1 -
        (P.sol f₀ σ₀ hLip_P (z₀.1, r₀) t).1‖ ≤ ‖w_true t - w_proj t‖ := by
    have h1 : ‖(w_true t).1.1 - (w_proj t).1.1‖ ≤ ‖(w_true t).1 - (w_proj t).1‖ := by
      simp [Prod.norm_def]
    have h2 : ‖(w_true t).1 - (w_proj t).1‖ ≤ ‖w_true t - w_proj t‖ := by
      simp [Prod.norm_def]
    exact h1.trans h2
  rw [hw_proj_eq] at hproj_x
  have hexp_le : η * T * Real.exp (L₁ * t) ≤ η * T * Real.exp (L₁ * T) := by
    gcongr
    exact ht.2
  have hε_rnn :
      ‖(coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ t).1 -
        (P.sol f₀ σ₀ hLip_P (z₀.1, r₀) t).1‖ ≤ δ / 2 :=
    hproj_x.trans (hboot.trans (hexp_le.trans (hsmall_min.le.trans (min_le_left (δ / 2) 1))))
  have hm_close_x :
      ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t).1 -
        (coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ t).1‖ ≤
        δ / 4 := by
    have h1 : ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t).1 -
        (coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ t).1‖ ≤
        ‖coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t -
          coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ t‖ := by
      simp [Prod.norm_def]
    exact h1.trans (hm_close z₀ t ht)
  have htri :
      ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t).1 -
        (P.sol f₀ σ₀ hLip_P (z₀.1, r₀) t).1‖ ≤
      ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t).1 -
        (coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ t).1‖ +
      ‖(coupledSol f₀ m_ε gDag (lipschitzWith_coupledRHS hf₀ hm_ε_lip hg 1) z₀ t).1 -
        (P.sol f₀ σ₀ hLip_P (z₀.1, r₀) t).1‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-- **Counterexample showing Assumption A8 (`\label{Asigma}`) requires `σ₀` to be non-constant**
(`main.tex`, line 1848):
`σ₀(t) = 0` satisfies every stated clause of Assumption A8 (`\label{Asigma}`, `C¹`, bounded,
monotone, bounded derivative). For `d_x = d_y = 1`, `f₀(x) = 0`, `m†(x, y) = y`, `g†(x, y) = 1`
(so the true system is `ẋ = y`, `ẏ = 1`, with solution `x(t) = x₀ + y₀ t + t²/2`), every
linear-coupling RNN with `σ₀ ≡ 0` has `ṙ_δ = 0` (`r_δ(t) = r_δ(0)`), hence `ẋ_δ = C r_δ(0)`
is constant in time (`x_δ(t) = x_δ(0) + t • C r_δ(0)` is affine!). An affine function cannot
approximate the quadratic `t ↦ t² / 2` on `[0, 1]` to error `< 1/16` (its second difference at
`t = 0, 1/2, 1` is `1/4`, forcing `max_{t ∈ {0, 1/2, 1}} |t²/2 - (a + b t)| ≥ 1/16`). -/
theorem counterexample_Asigma_constant_activation :
    let σ₀ : ℝ → ℝ := fun _ ↦ 0
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let mDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ p.2
    let gDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ e1
    have hf₀ : LipschitzWith 0 f₀ := LipschitzWith.const 0
    have hm : LipschitzWith 1 mDag := LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp [mDag, Prod.dist_eq]
    have hg : LipschitzWith 0 gDag := LipschitzWith.const e1
    IsBoundedMonotoneC1 σ₀ ∧
    HasBallBound (coupledRHS f₀ mDag gDag 1) (lipschitzWith_coupledRHS hf₀ hm hg 1) 1 1 4 ∧
    ∀ (dr : ℕ) (P : LinearCouplingRNN 1 dr) (K : ℝ≥0) (hLip : LipschitzWith K (P.rhs f₀ σ₀))
      (u₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin dr)),
      ¬ ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) (0, 0) t).1 -
          (P.sol f₀ σ₀ hLip u₀ t).1‖ ≤ 1 / 32 := by
  intro σ₀ e1 f₀ mDag gDag hf₀ hm hg
  have hσ : IsBoundedMonotoneC1 σ₀ :=
    ⟨contDiff_const, ⟨0, fun _ ↦ by simp [σ₀]⟩, fun _ _ _ ↦ le_rfl,
      ⟨0, fun _ ↦ by simp [σ₀]⟩⟩
  have he1_norm : ‖e1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e1]
  have hsol_true (z₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
      coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ =
        fun t ↦ (z₀.1 + t • z₀.2 + (t ^ 2 / 2) • e1, z₀.2 + t • e1) := by
    symm
    have hderiv : ∀ t, HasDerivAt
        (fun s : ℝ ↦ (z₀.1 + s • z₀.2 + (s ^ 2 / 2) • e1, z₀.2 + s • e1))
        (coupledRHS f₀ mDag gDag 1 (z₀.1 + t • z₀.2 + (t ^ 2 / 2) • e1, z₀.2 + t • e1)) t := by
      intro t
      have h1a : HasDerivAt (fun s : ℝ ↦ z₀.1 + s • z₀.2) z₀.2 t := by
        simpa using ((hasDerivAt_id t).smul_const z₀.2).const_add z₀.1
      have h1b : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • e1) (t • e1) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          have := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
          convert this using 1; ring
        exact hsq.smul_const e1
      have h1 : HasDerivAt (fun s : ℝ ↦ z₀.1 + s • z₀.2 + (s ^ 2 / 2) • e1) (z₀.2 + t • e1) t :=
        h1a.add h1b
      have h2 : HasDerivAt (fun s : ℝ ↦ z₀.2 + s • e1) e1 t := by
        simpa using ((hasDerivAt_id t).smul_const e1).const_add z₀.2
      have hp : HasDerivAt (fun s : ℝ ↦ (z₀.1 + s • z₀.2 + (s ^ 2 / 2) • e1, z₀.2 + s • e1))
          (z₀.2 + t • e1, e1) t := h1.prodMk h2
      simpa [coupledRHS_def, f₀, mDag, gDag] using hp
    have heq := ODE.eq_globalSolution (coupledRHS f₀ mDag gDag 1)
      (lipschitzWith_coupledRHS hf₀ hm hg 1) hderiv
    simpa [coupledSol_def] using heq
  refine ⟨hσ, ?_, ?_⟩
  · intro z₀ hz₀ t ht
    rw [Metric.mem_ball, dist_zero_right] at hz₀ ⊢
    change ‖coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t‖ < 4
    rw [hsol_true z₀, Prod.norm_def]
    rw [Prod.norm_def] at hz₀
    have hz1 : ‖z₀.1‖ < 1 := lt_of_le_of_lt (le_max_left _ _) hz₀
    have hz2 : ‖z₀.2‖ < 1 := lt_of_le_of_lt (le_max_right _ _) hz₀
    have h1 : ‖z₀.1 + t • z₀.2 + (t ^ 2 / 2) • e1‖ < 4 := by
      have ht2 : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith [ht.1, ht.2]
      calc
        ‖z₀.1 + t • z₀.2 + (t ^ 2 / 2) • e1‖
            ≤ ‖z₀.1 + t • z₀.2‖ + ‖(t ^ 2 / 2) • e1‖ := norm_add_le _ _
        _ ≤ ‖z₀.1‖ + ‖t • z₀.2‖ + ‖(t ^ 2 / 2) • e1‖ := by gcongr; exact norm_add_le _ _
        _ = ‖z₀.1‖ + t * ‖z₀.2‖ + (t ^ 2 / 2) * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
            abs_of_nonneg (by positivity), he1_norm]
        _ < 1 + 1 * 1 + 1 / 2 := by nlinarith [ht.1, ht.2, norm_nonneg z₀.2]
        _ < 4 := by norm_num
    have h2 : ‖z₀.2 + t • e1‖ < 4 := by
      calc
        ‖z₀.2 + t • e1‖ ≤ ‖z₀.2‖ + ‖t • e1‖ := norm_add_le _ _
        _ = ‖z₀.2‖ + t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, he1_norm, mul_one]
        _ < 1 + 1 := by linarith [ht.2]
        _ < 4 := by norm_num
    exact max_lt h1 h2
  · intro dr P K hLip u₀ hle
    have hsol_rnn : P.sol f₀ σ₀ hLip u₀ =
        fun t ↦ (u₀.1 + t • P.C.toEuclideanLin u₀.2, u₀.2) := by
      symm
      have hderiv : ∀ t, HasDerivAt (fun s : ℝ ↦ (u₀.1 + s • P.C.toEuclideanLin u₀.2, u₀.2))
          (P.rhs f₀ σ₀ (u₀.1 + t • P.C.toEuclideanLin u₀.2, u₀.2)) t := fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ u₀.1 + s • P.C.toEuclideanLin u₀.2)
            (P.C.toEuclideanLin u₀.2) t := by
          simpa using ((hasDerivAt_id t).smul_const (P.C.toEuclideanLin u₀.2)).const_add u₀.1
        have h2 : HasDerivAt (fun _ : ℝ ↦ u₀.2) 0 t := hasDerivAt_const t u₀.2
        have hp : HasDerivAt (fun s : ℝ ↦ (u₀.1 + s • P.C.toEuclideanLin u₀.2, u₀.2))
            (P.C.toEuclideanLin u₀.2, 0) t := h1.prodMk h2
        have hact0 : entrywiseActivation σ₀
            (P.A.toEuclideanLin u₀.2 + P.B.toEuclideanLin (u₀.1 + t • P.C.toEuclideanLin u₀.2) +
              P.c) = 0 := by ext i; simp [entrywiseActivation_apply, σ₀]
        rw [LinearCouplingRNN.rhs_def, hact0]
        change HasDerivAt (fun s ↦ (u₀.1 + s • P.C.toEuclideanLin u₀.2, u₀.2))
          ((0 : EuclideanSpace ℝ (Fin 1)) + P.C.toEuclideanLin u₀.2, 0) t
        rwa [zero_add]
      have heq := ODE.eq_globalSolution (P.rhs f₀ σ₀) hLip hderiv
      simpa [LinearCouplingRNN.sol_def] using heq
    have h0 := hle 0 ⟨le_rfl, zero_le_one⟩
    have hhalf := hle (1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 := hle 1 ⟨zero_le_one, le_rfl⟩
    rw [hsol_true (0, 0), hsol_rnn] at h0 hhalf h1
    let a := u₀.1.ofLp 0
    let b := (P.C.toEuclideanLin u₀.2).ofLp 0
    have hcoord_le {v : EuclideanSpace ℝ (Fin 1)} {c : ℝ} (hv : ‖v‖ ≤ c) : |v.ofLp 0| ≤ c := by
      have hsq : |v.ofLp 0| = ‖v‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
      exact hsq.le.trans hv
    have ha0 : |-a| ≤ 1 / 32 := by
      have := hcoord_le h0; simpa [a, e1] using this
    have ha_half : |1 / 8 - (a + 1 / 2 * b)| ≤ 1 / 32 := by
      have hsub := hcoord_le hhalf
      have heq : ((((0 : EuclideanSpace ℝ (Fin 1)) +
            (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) +
            ((1 / 2 : ℝ) ^ 2 / 2) • e1) -
          (u₀.1 + (1 / 2 : ℝ) • P.C.toEuclideanLin u₀.2)).ofLp 0) =
          1 / 8 - (a + 1 / 2 * b) := by
        simp [a, b, e1]; norm_num
      rwa [heq] at hsub
    have ha1 : |1 / 2 - (a + b)| ≤ 1 / 32 := by
      have := hcoord_le h1; simpa [a, b, e1] using this
    rw [abs_le] at ha0 ha_half ha1
    linarith

/-- **Intended-domain non-vacuity witness for Theorem 5.6 (`linearCoupling_rnn_universal_approx`)**:
`Real.tanh` satisfies `IsBoundedMonotoneC1` and is non-constant, and the coupled `2D` damped system
`ẋ = -x + y`, `ẏ = -x - y` satisfies all hypotheses of `linearCoupling_rnn_universal_approx`,
yielding an explicit continuous-time linear-coupling `tanh` RNN approximating `x(t)` on `[0, 1]`
to tolerance `1/10` uniformly over `(x₀, y₀) ∈ B(0, 1)`. -/
theorem witness_linearCoupling_rnn :
    let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let mDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ p.2
    let gDag : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ -p.1 - p.2
    have hf₀ : LipschitzWith 1 f₀ := LipschitzWith.of_dist_le_mul fun a b ↦ by simp [f₀]
    have hm : LipschitzWith 1 mDag := LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp [mDag, Prod.dist_eq]
    have hg : LipschitzWith 2 gDag := LipschitzWith.of_dist_le_mul fun a b ↦ by
      have h1 : dist (-a.1 - a.2) (-b.1 - b.2) ≤ dist a.1 b.1 + dist a.2 b.2 := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
        have heq : -a.1 - a.2 - (-b.1 - b.2) = -(a.1 - b.1) + -(a.2 - b.2) := by abel
        rw [heq]
        exact (norm_add_le _ _).trans (by rw [norm_neg, norm_neg])
      rw [Prod.dist_eq, NNReal.coe_ofNat]
      linarith [le_max_left (dist a.1 b.1) (dist a.2 b.2),
        le_max_right (dist a.1 b.1) (dist a.2 b.2)]
    ∃ (dr : ℕ) (P : LinearCouplingRNN 1 dr) (K : ℝ≥0)
      (hLip : LipschitzWith K (P.rhs f₀ Real.tanh)),
      0 < dr ∧
      ∀ z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) 1,
        ∃ u₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin dr),
          ∀ t ∈ Icc (0 : ℝ) 1,
            ‖(coupledSol f₀ mDag gDag (lipschitzWith_coupledRHS hf₀ hm hg 1) z₀ t).1 -
              (P.sol f₀ Real.tanh hLip u₀ t).1‖ ≤ 1 / 10 := by
  intro f₀ mDag gDag hf₀ hm hg
  have htanh : IsBoundedMonotoneC1 Real.tanh := by
    refine ⟨ShallowNetwork.contDiff_tanh.of_le (by simp), ⟨1, ShallowNetwork.abs_tanh_le_one⟩,
      Real.tanh_strictMono.monotone, ⟨1, fun t ↦ ?_⟩⟩
    rw [Real.deriv_tanh, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ Real.cosh t := Real.one_le_cosh t
    nlinarith
  have hball := witness_general_ode_approx.1
  exact linearCoupling_rnn_universal_approx hf₀ hm hg htanh
    ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩ zero_lt_one hball (by norm_num)

end LinearCouplingTheorem

end Papers.arxiv_2107_06658
