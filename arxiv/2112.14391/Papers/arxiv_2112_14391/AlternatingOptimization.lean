module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Peilan Wang, S. H. Song, Khaled B.
   Letaief, "Perceptive Mobile Network with Distributed Target Monitoring Terminals: Leaking
   Communication Energy for Sensing", arXiv:2112.14391 (v2), https://arxiv.org/abs/2112.14391.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.QuadraticTransformExt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2112_14391.SystemModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Optimization for Joint Communication and Sensing Design

This module formalizes Section III (Eqs. (10)–(16), Proposition 1) and Appendix A (Eqs. (55)–(57))
of `arXiv:2112.14391v2` on the unified transmit precoder
$\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R] \in \mathbb{C}^{N_t \times (K + N_{s,R})}$ under
standard Lean axioms.

## Main declarations

* `IsUnitNormVec`, `IsPowerConstrained`, `IsUnitModulusMatrix`, `minUeSINR`, `jointObjective`:
  feasibility constraints and joint objective (Eq. 10).
* `radarAuxVec`, `surrogateRadarObj`, `commAuxScalar`, `surrogateCommObj`, `minSurrogateCommObj`,
  `surrogateJointObj`, `optimalRadarAux`, `optimalCommAux`, `commThreshold`,
  `surrogateCommObj_eq_quadTransformTerm`, `surrogateRadarObj_eq_quadTransformTerm`:
  quadratic-transform surrogates, canonical `Optimization.FractionalProgramming.quadTransformTerm`
  bridges, and closed-form auxiliary updates (Eqs. 11–14, 15d–15f).
* `surrogateRadarObj_optimal_sub_eq`, `surrogateCommObj_optimal_sub_eq`,
  `surrogateJointObj_optimal_eq_jointObjective`: Appendix A completion-of-squares identities and
  exact surrogate matching $\mathcal{F}^{(t)} = \mathcal{L}^{(t)}$.
* `AOIterate`, `IsFeasibleIterate`, `IsAOStep`, `IsAOStep.of_argmax`, `IsAOSequence`,
  `ao_scnr_monotone`, `ao_minUeSINR_monotone`, `ao_jointObjective_monotone`,
  `radarSCNR_le_of_isPowerConstrained`, `ueSINR_le_of_isPowerConstrained`,
  `ao_jointObjective_bddAbove_of_feasible`, `ao_jointObjective_tendsto`,
  `ao_feasible_exists_subseq_tendsto`, `continuousAt_jointObjective`,
  `ao_jointObjective_tendsto_limit_iterate`, `exists_nondegenerate_ao_sequence`,
  `exists_strictly_improving_ao_sequence`: AO step, argmax bridge, unconditional boundedness,
  Proposition 1 monotone convergence and limit-iterate attainment, and non-degenerate /
  strictly-improving active-clutter witnesses.

## Source correspondence

* Section III, Eqs. (10)–(16) (`\label{Problem0}`, `\label{cont04}`–`\label{cont06}`,
  `\label{probwt1}`–`\label{zetat1}`), Proposition 1, and Appendix A,
  Eqs. (55)–(57) of
  `ISAC_PMN_test2.tex` (`arXiv:2112.14391v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_14391

open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Section III — Feasibility Constraints (Eqs. 10a–10c) -/

/-- Digital receive combiner norm constraint $\|\mathbf{w}\|^2 \le 1$. -/
def IsUnitNormVec {Nrf : ℕ} (w : Fin Nrf → ℂ) : Prop := vecNormSq w ≤ 1

theorem isUnitNormVec_iff {Nrf : ℕ} {w : Fin Nrf → ℂ} :
    IsUnitNormVec w ↔ vecNormSq w ≤ 1 := by rfl
theorem IsUnitNormVec.vecNormSq_le_one {Nrf : ℕ} {w : Fin Nrf → ℂ} (hw : IsUnitNormVec w) :
    vecNormSq w ≤ 1 := hw
theorem isUnitNormVec_zero {Nrf : ℕ} : IsUnitNormVec (0 : Fin Nrf → ℂ) := by
  rw [isUnitNormVec_iff, vecNormSq_zero]; exact zero_le_one
theorem IsUnitSteering.isUnitNormVec {Nrf : ℕ} {w : Fin Nrf → ℂ} (hw : IsUnitSteering w) :
    IsUnitNormVec w := by rw [isUnitNormVec_iff, hw.vecNormSq_eq_one]

/-- Transmit precoder total power constraint $\|\mathbf{F}\|_F^2 \le P$, polymorphic in `Ns`. -/
def IsPowerConstrained {Nt : ℕ} {Ns : Type*} [Fintype Ns] (P : ℝ) (F : Matrix (Fin Nt) Ns ℂ) :
    Prop := frobNormSq F ≤ P

section PowerConstraintAPI
variable {Nt : ℕ} {Ns : Type*} [Fintype Ns] {P : ℝ} {F : Matrix (Fin Nt) Ns ℂ}

theorem isPowerConstrained_iff : IsPowerConstrained P F ↔ frobNormSq F ≤ P := by rfl
theorem IsPowerConstrained.frobNormSq_le (hF : IsPowerConstrained P F) : frobNormSq F ≤ P := hF
theorem isPowerConstrained_zero (hP : 0 ≤ P) :
    IsPowerConstrained P (0 : Matrix (Fin Nt) Ns ℂ) := by
  rw [isPowerConstrained_iff, frobNormSq_zero]; exact hP
theorem IsPowerConstrained.vecNormSq_precoderCol_le (hF : IsPowerConstrained P F) (j : Ns) :
    vecNormSq (precoderCol F j) ≤ P := by
  have hle : vecNormSq (precoderCol F j) ≤ ∑ k : Ns, vecNormSq (precoderCol F k) :=
    Finset.single_le_sum (fun k _ ↦ vecNormSq_nonneg (precoderCol F k)) (Finset.mem_univ j)
  rw [← frobNormSq_eq_sum_vecNormSq_col] at hle; exact hle.trans hF.frobNormSq_le

end PowerConstraintAPI

theorem isPowerConstrained_commBlock {Nt K NsR : ℕ} {P : ℝ}
    {F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ} (hF : IsPowerConstrained P F) :
    IsPowerConstrained P (commBlock F) := by
  rw [isPowerConstrained_iff]
  linarith [hF.frobNormSq_le, frobNormSq_eq_commBlock_add_radarBlock F,
    frobNormSq_nonneg (radarBlock F)]

theorem isPowerConstrained_radarBlock {Nt K NsR : ℕ} {P : ℝ}
    {F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ} (hF : IsPowerConstrained P F) :
    IsPowerConstrained P (radarBlock F) := by
  rw [isPowerConstrained_iff]
  linarith [hF.frobNormSq_le, frobNormSq_eq_commBlock_add_radarBlock F,
    frobNormSq_nonneg (commBlock F)]

/-- Unit-modulus constraint $\mathbf{W}_{RF} \in \mathcal{M}^{N_r \times N_{RF}^r}$. -/
def IsUnitModulusMatrix {Nr Nrf : ℕ} (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) : Prop :=
  ∀ i : Fin Nr, ∀ j : Fin Nrf, Complex.normSq (WRF i j) = 1

section UnitModulusAPI
variable {Nr Nrf : ℕ} {WRF : Matrix (Fin Nr) (Fin Nrf) ℂ}

theorem isUnitModulusMatrix_iff :
    IsUnitModulusMatrix WRF ↔ ∀ i : Fin Nr, ∀ j : Fin Nrf, Complex.normSq (WRF i j) = 1 := by rfl
theorem IsUnitModulusMatrix.normSq_apply (hW : IsUnitModulusMatrix WRF) (i : Fin Nr)
    (j : Fin Nrf) : Complex.normSq (WRF i j) = 1 := hW i j
theorem IsUnitModulusMatrix.entry_ne_zero (hW : IsUnitModulusMatrix WRF) (i : Fin Nr)
    (j : Fin Nrf) : WRF i j ≠ 0 := by
  intro h0; have h1 := hW.normSq_apply i j; rw [h0, Complex.normSq_zero] at h1
  exact zero_ne_one h1
theorem IsUnitModulusMatrix.frobNormSq_eq (hW : IsUnitModulusMatrix WRF) :
    frobNormSq WRF = (Nr : ℝ) * (Nrf : ℝ) := by rw [frobNormSq_def]; simp [hW.normSq_apply]
theorem isUnitModulusMatrix_of_one :
    IsUnitModulusMatrix (Matrix.of fun (_ : Fin Nr) (_ : Fin Nrf) ↦ (1 : ℂ)) := by
  intro i j; simp

end UnitModulusAPI

/-! ### Section III — Communication SINR, Surrogates, and Appendix A Identities -/

section CommObjectiveAndSurrogates
variable {Nt K NsR : ℕ} (hK : 0 < K) (κc : ℝ) (hc : Fin K → Fin Nt → ℂ) (σcSq : ℝ)
  (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ)

/-- Worst-case user SINR $\min_{k \in [1, K]} \gamma_k(\mathbf{F})$ on the unified precoder
$\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$. -/
noncomputable def minUeSINR : ℝ :=
  Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun k ↦ ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k)

theorem minUeSINR_def :
    minUeSINR hK hc σcSq F = Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun k ↦ ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k) := by rfl
theorem minUeSINR_le (k : Fin K) :
    minUeSINR hK hc σcSq F ≤ ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k :=
  Finset.inf'_le (fun i ↦ ueSINR (hc i) (commBlock F) (radarBlock F) σcSq i) (Finset.mem_univ k)
theorem le_minUeSINR {c : ℝ}
    (h : ∀ k : Fin K, c ≤ ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k) :
    c ≤ minUeSINR hK hc σcSq F :=
  (Finset.le_inf'_iff ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _).mpr fun k _ ↦ h k
theorem minUeSINR_nonneg (hσc : 0 ≤ σcSq) : 0 ≤ minUeSINR hK hc σcSq F :=
  le_minUeSINR hK hc σcSq F fun k ↦ ueSINR_nonneg (hc k) (commBlock F) (radarBlock F) hσc k
theorem exists_minUeSINR_attained :
    ∃ k : Fin K, minUeSINR hK hc σcSq F = ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun i ↦ ueSINR (hc i) (commBlock F) (radarBlock F) σcSq i)
  exact ⟨k, hk⟩

/-- Auxiliary communication numerator scalar $a_{u_k} = \mathbf{f}_{c,k}^\mathrm{H}
\mathbf{h}_{c,k}$. -/
def commAuxScalar (k : Fin K) : ℂ := vecInner (precoderCol (commBlock F) k) (hc k)

theorem commAuxScalar_def (k : Fin K) :
    commAuxScalar hc F k = vecInner (precoderCol (commBlock F) k) (hc k) := by rfl
@[simp] theorem star_commAuxScalar (k : Fin K) :
    star (commAuxScalar hc F k) = vecInner (hc k) (precoderCol (commBlock F) k) :=
  star_vecInner (precoderCol (commBlock F) k) (hc k)
theorem normSq_commAuxScalar (k : Fin K) :
    Complex.normSq (commAuxScalar hc F k) = desiredCommPower (hc k) (commBlock F) k := by
  rw [desiredCommPower_def, ← star_commAuxScalar, Complex.star_def, Complex.normSq_conj]

/-- Quadratic-transform communication surrogate objective $\mathcal{F}_k(\mathbf{F}, u_k)$. -/
def surrogateCommObj (k : Fin K) (uk : ℂ) : ℝ :=
  2 * κc * (uk * vecInner (hc k) (precoderCol (commBlock F) k)).re -
    κc * Complex.normSq uk * commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k

theorem surrogateCommObj_def (k : Fin K) (uk : ℂ) :
    surrogateCommObj κc hc σcSq F k uk =
      2 * κc * (uk * vecInner (hc k) (precoderCol (commBlock F) k)).re -
        κc * Complex.normSq uk *
          commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k := by rfl

/-- Bridge expressing the communication quadratic-transform surrogate $\mathcal{F}_k$
in terms of `Optimization.FractionalProgramming.quadTransformTerm`. -/
theorem surrogateCommObj_eq_quadTransformTerm (k : Fin K) (uk : ℂ) :
    surrogateCommObj κc hc σcSq F k uk =
      κc * PaperLib.Optimization.FractionalProgramming.quadTransformTerm
        (vecInner (hc k) (precoderCol (commBlock F) k))
        (commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k) (star uk) := by
  rw [surrogateCommObj_def, PaperLib.Optimization.FractionalProgramming.quadTransformTerm_def,
    star_star, norm_star, ← Complex.normSq_eq_norm_sq, RCLike.re_to_complex]
  ring

/-- Worst-case communication surrogate $\min_{k \in [1, K]} \mathcal{F}_k(\mathbf{F}, u_k)$. -/
noncomputable def minSurrogateCommObj (uk : Fin K → ℂ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ surrogateCommObj κc hc σcSq F k (uk k))

theorem minSurrogateCommObj_def (uk : Fin K → ℂ) :
    minSurrogateCommObj hK κc hc σcSq F uk =
      Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun k ↦ surrogateCommObj κc hc σcSq F k (uk k)) := by rfl

/-- Closed-form auxiliary communication scalar update $u_k^\star = B_{u_k}^{-1} a_{u_k}$. -/
noncomputable def optimalCommAux (k : Fin K) : ℂ :=
  ((commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k : ℂ)⁻¹) *
    commAuxScalar hc F k

theorem optimalCommAux_def (k : Fin K) :
    optimalCommAux hc σcSq F k =
      ((commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k : ℂ)⁻¹) *
        commAuxScalar hc F k := by rfl

/-- Communication SINR threshold $\zeta = \kappa_c \min_{k \in [1, K]} \gamma_k(\mathbf{F})$. -/
noncomputable def commThreshold : ℝ := κc * minUeSINR hK hc σcSq F

theorem commThreshold_def : commThreshold hK κc hc σcSq F = κc * minUeSINR hK hc σcSq F := by rfl

private theorem normSq_sub_real_mul (a u : ℂ) (B : ℝ) :
    Complex.normSq (a - (B : ℂ) * u) =
      Complex.normSq a - 2 * B * (u * star a).re + B ^ 2 * Complex.normSq u := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Evaluating $\mathcal{F}_k$ at $u_k^\star$ recovers $\kappa_c \gamma_k(\mathbf{F})$. -/
theorem surrogateCommObj_optimalCommAux (k : Fin K)
    (hB : commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k ≠ 0) :
    surrogateCommObj κc hc σcSq F k (optimalCommAux hc σcSq F k) =
      κc * ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k := by
  let B : ℝ := commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k
  have hB' : B ≠ 0 := hB
  have hre : (((B : ℂ)⁻¹ * commAuxScalar hc F k) * star (commAuxScalar hc F k)).re =
      B⁻¹ * Complex.normSq (commAuxScalar hc F k) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [surrogateCommObj_def, optimalCommAux_def, ← star_commAuxScalar]
  change 2 * κc * (((B : ℂ)⁻¹ * commAuxScalar hc F k) * star (commAuxScalar hc F k)).re -
    κc * Complex.normSq ((B : ℂ)⁻¹ * commAuxScalar hc F k) * B =
    κc * ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k
  rw [hre, map_mul, ← Complex.ofReal_inv, Complex.normSq_ofReal, normSq_commAuxScalar, ueSINR_def]
  change 2 * κc * (B⁻¹ * desiredCommPower (hc k) (commBlock F) k) -
    κc * (B⁻¹ * B⁻¹ * desiredCommPower (hc k) (commBlock F) k) * B =
    κc * (desiredCommPower (hc k) (commBlock F) k / B)
  field_simp [hB']; ring

/-- Appendix A completion-of-squares identity for $\mathcal{F}_k$. -/
theorem surrogateCommObj_optimal_sub_eq (k : Fin K) (uk : ℂ)
    (hB : commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k ≠ 0) :
    surrogateCommObj κc hc σcSq F k (optimalCommAux hc σcSq F k) -
      surrogateCommObj κc hc σcSq F k uk =
      (κc / commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k) *
        Complex.normSq (commAuxScalar hc F k -
          (commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k : ℂ) * uk) := by
  rw [surrogateCommObj_optimalCommAux κc hc σcSq F k hB, ueSINR_def, ← normSq_commAuxScalar,
    surrogateCommObj_def, ← star_commAuxScalar, normSq_sub_real_mul]
  field_simp [hB]; ring

/-- Updating $u_k$ to $u_k^\star$ non-decreasingly improves $\mathcal{F}_k$. -/
theorem surrogateCommObj_le_optimal (hκc : 0 ≤ κc) (k : Fin K) (uk : ℂ)
    (hB : 0 < commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k) :
    surrogateCommObj κc hc σcSq F k uk ≤
      surrogateCommObj κc hc σcSq F k (optimalCommAux hc σcSq F k) := by
  rw [← sub_nonneg, surrogateCommObj_optimal_sub_eq κc hc σcSq F k uk hB.ne']
  exact mul_nonneg (div_nonneg hκc hB.le) (Complex.normSq_nonneg _)

end CommObjectiveAndSurrogates

/-! ### Section III — Radar Quadratic-Transform Surrogate and Appendix A Identities -/

/-- Auxiliary radar numerator vector $\mathbf{a}_{\mathbf{u}_r} = \sigma_t \mathbf{F}^\mathrm{H}
\mathbf{A}_R^\mathrm{H} \mathbf{W}_{RF}\mathbf{w}$. -/
def radarAuxVec {Nr Nrf Nt : ℕ} {Ns : Type*} (σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ)
    (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) : Ns → ℂ :=
  (σt : ℂ) • (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w)))

theorem radarAuxVec_def {Nr Nrf Nt : ℕ} {Ns : Type*} (σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ)
    (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    radarAuxVec σt AR w WRF F = (σt : ℂ) • (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w))) := by rfl

section RadarSurrogates
variable {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
  (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
  (σnSq : ℝ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ)

theorem vecNormSq_radarAuxVec :
    vecNormSq (radarAuxVec σt AR w WRF F) = radarSignalPower (σt ^ 2) AR w WRF F := by
  rw [radarAuxVec_def, vecNormSq_real_smul, radarSignalPower_def]

theorem vecInner_mulVec_eq_vecInner_radarAuxVec (ur : Ns → ℂ) :
    vecInner (WRF *ᵥ w) (((σt : ℂ) • (AR * F)) *ᵥ ur) =
      vecInner (radarAuxVec σt AR w WRF F) ur := by
  rw [Matrix.smul_mulVec, vecInner_smul_right, ← Matrix.mulVec_mulVec, vecInner_mulVec,
    vecInner_mulVec, radarAuxVec_def, vecInner_smul_left, Complex.star_def, Complex.conj_ofReal]

theorem vecInner_radarAuxVec (ur : Ns → ℂ) :
    vecInner (radarAuxVec σt AR w WRF F) ur =
      (σt : ℂ) * vecInner w (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ ur))) := by
  rw [radarAuxVec_def, vecInner_smul_left, Complex.star_def, Complex.conj_ofReal,
    vecInner_conjTranspose_mulVec, vecInner_mulVec, vecInner_mulVec]

/-- Quadratic-transform radar surrogate objective $\mathcal{F}_R(\mathbf{w}, \mathbf{W}_{RF},
\mathbf{F}, \mathbf{u}_r)$. -/
def surrogateRadarObj (ur : Ns → ℂ) : ℝ :=
  2 * κr * (vecInner (WRF *ᵥ w) (((σt : ℂ) • (AR * F)) *ᵥ ur)).re -
    κr * vecNormSq ur * radarClutterPlusNoisePower σclSq Ac σnSq w WRF F

theorem surrogateRadarObj_def (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      2 * κr * (vecInner (WRF *ᵥ w) (((σt : ℂ) • (AR * F)) *ᵥ ur)).re -
        κr * vecNormSq ur * radarClutterPlusNoisePower σclSq Ac σnSq w WRF F := by rfl

theorem surrogateRadarObj_eq_radarAuxVec (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      2 * κr * (vecInner (radarAuxVec σt AR w WRF F) ur).re -
        κr * vecNormSq ur * radarClutterPlusNoisePower σclSq Ac σnSq w WRF F := by
  rw [surrogateRadarObj_def, vecInner_mulVec_eq_vecInner_radarAuxVec]

theorem surrogateRadarObj_eq_paper_form (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      2 * κr * ((σt : ℂ) * vecInner w (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ ur)))).re -
        κr * vecNormSq ur * radarClutterPlusNoisePower σclSq Ac σnSq w WRF F := by
  rw [surrogateRadarObj_eq_radarAuxVec, vecInner_radarAuxVec]

/-- Bridge expressing the radar quadratic-transform surrogate $\mathcal{F}_R$ in terms of
`Optimization.FractionalProgramming.quadTransformTerm`. -/
theorem surrogateRadarObj_eq_quadTransformTerm (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      κr * ∑ j : Ns, PaperLib.Optimization.FractionalProgramming.quadTransformTerm
        (radarAuxVec σt AR w WRF F j)
        (radarClutterPlusNoisePower σclSq Ac σnSq w WRF F) (ur j) := by
  rw [surrogateRadarObj_eq_radarAuxVec, vecInner_apply, vecNormSq_def]
  simp_rw [PaperLib.Optimization.FractionalProgramming.quadTransformTerm_def, RCLike.re_to_complex,
    ← Complex.normSq_eq_norm_sq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hre : (∑ j : Ns, star (radarAuxVec σt AR w WRF F j) * ur j).re =
      ∑ j : Ns, (star (ur j) * radarAuxVec σt AR w WRF F j).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : star (star (ur j) * radarAuxVec σt AR w WRF F j) =
        star (radarAuxVec σt AR w WRF F j) * ur j := by
      rw [star_mul, star_star]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [hre]
  ring

/-- Closed-form auxiliary radar vector update $\mathbf{u}_r^\star = \mathcal{P}_Q^{-1}
\mathbf{a}_{\mathbf{u}_r}$. -/
noncomputable def optimalRadarAux : Ns → ℂ :=
  ((radarClutterPlusNoisePower σclSq Ac σnSq w WRF F : ℂ)⁻¹) • radarAuxVec σt AR w WRF F

theorem optimalRadarAux_def :
    optimalRadarAux σt AR σclSq Ac σnSq w WRF F =
      ((radarClutterPlusNoisePower σclSq Ac σnSq w WRF F : ℂ)⁻¹) • radarAuxVec σt AR w WRF F := by
  rfl

/-- Evaluating $\mathcal{F}_R$ at $\mathbf{u}_r^\star$ recovers $\kappa_r \mathrm{SCNR}$. -/
theorem surrogateRadarObj_optimalRadarAux
    (hPQ : radarClutterPlusNoisePower σclSq Ac σnSq w WRF F ≠ 0) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F
        (optimalRadarAux σt AR σclSq Ac σnSq w WRF F) =
      κr * radarSCNR (σt ^ 2) AR σclSq Ac σnSq w WRF F := by
  rw [surrogateRadarObj_eq_radarAuxVec, optimalRadarAux_def, ← Complex.ofReal_inv,
    vecInner_smul_right, vecInner_self_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
    vecNormSq_real_smul, vecNormSq_radarAuxVec, radarSCNR_def]
  field_simp [hPQ]; ring

/-- Appendix A completion-of-squares identity for $\mathcal{F}_R$. -/
theorem surrogateRadarObj_optimal_sub_eq (ur : Ns → ℂ)
    (hPQ : radarClutterPlusNoisePower σclSq Ac σnSq w WRF F ≠ 0) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F
        (optimalRadarAux σt AR σclSq Ac σnSq w WRF F) -
      surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      (κr / radarClutterPlusNoisePower σclSq Ac σnSq w WRF F) *
        vecNormSq (radarAuxVec σt AR w WRF F -
          (radarClutterPlusNoisePower σclSq Ac σnSq w WRF F : ℂ) • ur) := by
  rw [surrogateRadarObj_optimalRadarAux κr σt AR σclSq Ac σnSq w WRF F hPQ,
    radarSCNR_def, ← vecNormSq_radarAuxVec, surrogateRadarObj_eq_radarAuxVec, vecNormSq_sub,
    vecInner_smul_right, vecNormSq_real_smul]
  have hre : ((radarClutterPlusNoisePower σclSq Ac σnSq w WRF F : ℂ) *
      vecInner (radarAuxVec σt AR w WRF F) ur).re =
      radarClutterPlusNoisePower σclSq Ac σnSq w WRF F *
        (vecInner (radarAuxVec σt AR w WRF F) ur).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]; field_simp [hPQ]; ring

/-- Updating $\mathbf{u}_r$ to $\mathbf{u}_r^\star$ non-decreasingly improves $\mathcal{F}_R$. -/
theorem surrogateRadarObj_le_optimal (hκr : 0 ≤ κr) (ur : Ns → ℂ)
    (hPQ : 0 < radarClutterPlusNoisePower σclSq Ac σnSq w WRF F) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur ≤
      surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F
        (optimalRadarAux σt AR σclSq Ac σnSq w WRF F) := by
  rw [← sub_nonneg, surrogateRadarObj_optimal_sub_eq κr σt AR σclSq Ac σnSq w WRF F ur hPQ.ne']
  exact mul_nonneg (div_nonneg hκr hPQ.le) (vecNormSq_nonneg _)

end RadarSurrogates

/-! ### Section III — Joint Objective, Surrogate Matching, AO Iteration, and Proposition 1 -/

section JointObjectiveAndSurrogate
variable {Nr Nrf Nt K NsR L : ℕ} (hK : 0 < K) (κr σtSq σt : ℝ)
  (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
  (σnSq : ℝ) (hc : Fin K → Fin Nt → ℂ) (σcSq : ℝ) (w : Fin Nrf → ℂ)
  (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ)

/-- Joint communication and sensing objective
$\mathcal{L}(\mathbf{w}, \mathbf{W}_{RF}, \mathbf{F}) = \kappa_r \mathrm{SCNR} + (1 - \kappa_r)
\min_{k \in [1, K]} \gamma_k(\mathbf{F})$. -/
noncomputable def jointObjective : ℝ :=
  κr * radarSCNR σtSq AR σclSq Ac σnSq w WRF F + (1 - κr) * minUeSINR hK hc σcSq F

theorem jointObjective_def :
    jointObjective hK κr σtSq AR σclSq Ac σnSq hc σcSq w WRF F =
      κr * radarSCNR σtSq AR σclSq Ac σnSq w WRF F + (1 - κr) * minUeSINR hK hc σcSq F := by rfl

theorem jointObjective_nonneg (hκr : 0 ≤ κr) (hκr_le : κr ≤ 1) (hσt : 0 ≤ σtSq)
    (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (hσn : 0 ≤ σnSq) (hσc : 0 ≤ σcSq) :
    0 ≤ jointObjective hK κr σtSq AR σclSq Ac σnSq hc σcSq w WRF F :=
  add_nonneg (mul_nonneg hκr (radarSCNR_nonneg hσt AR hσcl Ac hσn w WRF F))
    (mul_nonneg (sub_nonneg.mpr hκr_le) (minUeSINR_nonneg hK hc σcSq F hσc))

/-- Joint quadratic-transform surrogate $\mathcal{F} = \mathcal{F}_R + \min_k \mathcal{F}_k$. -/
noncomputable def surrogateJointObj (ur : Fin K ⊕ Fin NsR → ℂ) (uk : Fin K → ℂ) : ℝ :=
  surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur +
    minSurrogateCommObj hK (1 - κr) hc σcSq F uk

theorem surrogateJointObj_def (ur : Fin K ⊕ Fin NsR → ℂ) (uk : Fin K → ℂ) :
    surrogateJointObj hK κr σt AR σclSq Ac σnSq hc σcSq w WRF F ur uk =
      surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur +
        minSurrogateCommObj hK (1 - κr) hc σcSq F uk := by rfl

private theorem finset_inf'_const_mul_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : s.inf' hs (fun i ↦ c * f i) = c * s.inf' hs f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hfi]; exact Finset.inf'_le (fun j ↦ c * f j) hi
  · rw [Finset.le_inf'_iff]; intro i hi
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le f hi) hc

/-- Proposition 1 objective identity: at optimal auxiliaries $\mathbf{u}_r^{(t)}, u_k^{(t)}$,
the surrogate $\mathcal{F}^{(t)}$ coincides with the original objective $\mathcal{L}^{(t)}$. -/
theorem surrogateJointObj_optimal_eq_jointObjective (hκr_le : κr ≤ 1) (hσc : 0 < σcSq)
    (hPQ : 0 < radarClutterPlusNoisePower σclSq Ac σnSq w WRF F) :
    surrogateJointObj hK κr σt AR σclSq Ac σnSq hc σcSq w WRF F
        (optimalRadarAux σt AR σclSq Ac σnSq w WRF F) (fun k ↦ optimalCommAux hc σcSq F k) =
      jointObjective hK κr (σt ^ 2) AR σclSq Ac σnSq hc σcSq w WRF F := by
  rw [surrogateJointObj_def,
    surrogateRadarObj_optimalRadarAux κr σt AR σclSq Ac σnSq w WRF F hPQ.ne',
    minSurrogateCommObj_def, jointObjective_def, minUeSINR_def]
  refine congrArg (κr * radarSCNR (σt ^ 2) AR σclSq Ac σnSq w WRF F + ·) ?_
  have hcomm : (fun k : Fin K ↦
      surrogateCommObj (1 - κr) hc σcSq F k (optimalCommAux hc σcSq F k)) =
      (fun k : Fin K ↦ (1 - κr) * ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k) := by
    ext k
    exact surrogateCommObj_optimalCommAux (1 - κr) hc σcSq F k
      (commInterferencePlusNoise_pos (hc k) (commBlock F) (radarBlock F) hσc k).ne'
  rw [hcomm, finset_inf'_const_mul_of_nonneg Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (sub_nonneg.mpr hκr_le)]

end JointObjectiveAndSurrogate

/-- Primal variable tuple $(\mathbf{w}^{(t)}, \mathbf{W}_{RF}^{(t)}, \mathbf{F}^{(t)})$ at
iteration $t$ on the unified precoder $\mathbf{F} = [\mathbf{F}_c, \mathbf{F}_R]$. -/
structure AOIterate (Nr Nrf Nt K NsR : ℕ) where
  /-- Digital baseband receive combiner $\mathbf{w}^{(t)} \in \mathbb{C}^{N_{RF}^r}$. -/
  w : Fin Nrf → ℂ
  /-- Analog RF receive combiner $\mathbf{W}_{RF}^{(t)} \in \mathbb{C}^{N_r \times N_{RF}^r}$. -/
  WRF : Matrix (Fin Nr) (Fin Nrf) ℂ
  /-- Unified transmit precoder $\mathbf{F}^{(t)} \in \mathbb{C}^{N_t \times (K + N_{s,R})}$. -/
  F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ

/-- Feasibility of an AO iterate under Eqs. (10a)–(10c). -/
def IsFeasibleIterate {Nr Nrf Nt K NsR : ℕ} (P : ℝ) (it : AOIterate Nr Nrf Nt K NsR) : Prop :=
  IsUnitNormVec it.w ∧ IsPowerConstrained P it.F ∧ IsUnitModulusMatrix it.WRF

theorem isFeasibleIterate_iff {Nr Nrf Nt K NsR : ℕ} {P : ℝ} {it : AOIterate Nr Nrf Nt K NsR} :
    IsFeasibleIterate P it ↔
      IsUnitNormVec it.w ∧ IsPowerConstrained P it.F ∧ IsUnitModulusMatrix it.WRF := by rfl
theorem IsFeasibleIterate.hw {Nr Nrf Nt K NsR : ℕ} {P : ℝ} {it : AOIterate Nr Nrf Nt K NsR}
    (h : IsFeasibleIterate P it) : IsUnitNormVec it.w := h.1
theorem IsFeasibleIterate.hF {Nr Nrf Nt K NsR : ℕ} {P : ℝ} {it : AOIterate Nr Nrf Nt K NsR}
    (h : IsFeasibleIterate P it) : IsPowerConstrained P it.F := h.2.1
theorem IsFeasibleIterate.hWRF {Nr Nrf Nt K NsR : ℕ} {P : ℝ} {it : AOIterate Nr Nrf Nt K NsR}
    (h : IsFeasibleIterate P it) : IsUnitModulusMatrix it.WRF := h.2.2

/-- One alternating optimization step from `cur` to `next` capturing the three block ascent
conditions (Eqs. 15a–15c) on $\mathcal{F}_R$ and $\mathcal{F}_k \ge \zeta^{(t)}$. -/
structure IsAOStep {Nr Nrf Nt K NsR L : ℕ} (hK : 0 < K) (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (hc : Fin K → Fin Nt → ℂ) (σcSq : ℝ)
    (cur next : AOIterate Nr Nrf Nt K NsR) : Prop where
  /-- Digital combiner update $\mathbf{w}^{(t+1)}$ non-decreasingly improves $\mathcal{F}_R$. -/
  hw_step :
    surrogateRadarObj κr σt AR σclSq Ac σnSq cur.w cur.WRF cur.F
        (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F) ≤
      surrogateRadarObj κr σt AR σclSq Ac σnSq next.w cur.WRF cur.F
        (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F)
  /-- Analog combiner update $\mathbf{W}_{RF}^{(t+1)}$ non-decreasingly improves $\mathcal{F}_R$. -/
  hWRF_step :
    surrogateRadarObj κr σt AR σclSq Ac σnSq next.w cur.WRF cur.F
        (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F) ≤
      surrogateRadarObj κr σt AR σclSq Ac σnSq next.w next.WRF cur.F
        (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F)
  /-- Transmit precoder update $\mathbf{F}^{(t+1)}$ non-decreasingly improves $\mathcal{F}_R$. -/
  hF_step :
    surrogateRadarObj κr σt AR σclSq Ac σnSq next.w next.WRF cur.F
        (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F) ≤
      surrogateRadarObj κr σt AR σclSq Ac σnSq next.w next.WRF next.F
        (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F)
  /-- Communication surrogate constraints $\mathcal{F}_k(\mathbf{F}^{(t+1)} \mid u_k^{(t)}) \ge
  \zeta^{(t)}$. -/
  hComm_step : ∀ k : Fin K, commThreshold hK (1 - κr) hc σcSq cur.F ≤
    surrogateCommObj (1 - κr) hc σcSq next.F k (optimalCommAux hc σcSq cur.F k)

/-- An infinite sequence of iterates satisfying `IsAOStep` at every iteration $t \in \mathbb{N}$. -/
def IsAOSequence {Nr Nrf Nt K NsR L : ℕ} (hK : 0 < K) (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (hc : Fin K → Fin Nt → ℂ) (σcSq : ℝ)
    (seq : ℕ → AOIterate Nr Nrf Nt K NsR) : Prop :=
  ∀ t : ℕ, IsAOStep hK κr σt AR σclSq Ac σnSq hc σcSq (seq t) (seq (t + 1))

/-! ### Unconditional Boundedness on the Power-Constrained Set -/

/-- Unconditional upper bound on radar SCNR under $\|\mathbf{F}\|_F^2 \le P$ with no lower floor
on $\mathcal{P}_Q$: $\mathrm{SCNR} \le \sigma_t^2 P \|\mathbf{A}_R\|_F^2 / \sigma_n^2$. -/
theorem radarSCNR_le_of_isPowerConstrained {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    {σtSq σnSq P : ℝ} (hσt : 0 ≤ σtSq) (hσn : 0 < σnSq) (AR : Matrix (Fin Nr) (Fin Nt) ℂ)
    {σclSq : Fin L → ℝ} (hσcl : ∀ l : Fin L, 0 ≤ σclSq l)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) {F : Matrix (Fin Nt) Ns ℂ}
    (hF : IsPowerConstrained P F) :
    radarSCNR σtSq AR σclSq Ac σnSq w WRF F ≤ σtSq * P * frobNormSq AR / σnSq := by
  have hP : 0 ≤ P := (frobNormSq_nonneg F).trans hF.frobNormSq_le
  have hAR : 0 ≤ frobNormSq AR := frobNormSq_nonneg AR
  by_cases hweff : WRF *ᵥ w = 0
  · rw [radarSCNR_def, radarSignalPower_def, hweff, Matrix.mulVec_zero, Matrix.mulVec_zero,
      vecNormSq_zero, mul_zero, zero_div]; positivity
  · have hwn : 0 < vecNormSq (WRF *ᵥ w) := (vecNormSq_pos_iff (WRF *ᵥ w)).mpr hweff
    have hnum : radarSignalPower σtSq AR w WRF F ≤
        (σtSq * P * frobNormSq AR) * vecNormSq (WRF *ᵥ w) := by
      rw [radarSignalPower_def]
      have h1 := vecNormSq_mulVec_le Fᴴ (ARᴴ *ᵥ (WRF *ᵥ w)); rw [frobNormSq_conjTranspose] at h1
      have h2 := vecNormSq_mulVec_le ARᴴ (WRF *ᵥ w); rw [frobNormSq_conjTranspose] at h2
      have h12 : vecNormSq (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w))) ≤
          P * (frobNormSq AR * vecNormSq (WRF *ᵥ w)) :=
        h1.trans (mul_le_mul hF.frobNormSq_le h2 (vecNormSq_nonneg _) hP)
      calc σtSq * vecNormSq (Fᴴ *ᵥ (ARᴴ *ᵥ (WRF *ᵥ w)))
          ≤ σtSq * (P * (frobNormSq AR * vecNormSq (WRF *ᵥ w))) :=
            mul_le_mul_of_nonneg_left h12 hσt
        _ = (σtSq * P * frobNormSq AR) * vecNormSq (WRF *ᵥ w) := by ring
    have hden_pos : 0 < σnSq * vecNormSq (WRF *ᵥ w) := mul_pos hσn hwn
    have hden : σnSq * vecNormSq (WRF *ᵥ w) ≤
        radarClutterPlusNoisePower σclSq Ac σnSq w WRF F := by
      rw [radarClutterPlusNoisePower_def, radarNoisePower_def]
      linarith [radarClutterPower_nonneg hσcl Ac w WRF F]
    rw [radarSCNR_def]
    calc radarSignalPower σtSq AR w WRF F / radarClutterPlusNoisePower σclSq Ac σnSq w WRF F
        ≤ ((σtSq * P * frobNormSq AR) * vecNormSq (WRF *ᵥ w)) /
            radarClutterPlusNoisePower σclSq Ac σnSq w WRF F :=
          div_le_div_of_nonneg_right hnum (hden_pos.le.trans hden)
      _ ≤ ((σtSq * P * frobNormSq AR) * vecNormSq (WRF *ᵥ w)) / (σnSq * vecNormSq (WRF *ᵥ w)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = σtSq * P * frobNormSq AR / σnSq := mul_div_mul_right _ _ hwn.ne'

/-- Under $\|\mathbf{F}\|_F^2 \le P$ and $\sigma_c^2 > 0$, each user's SINR satisfies
$\gamma_k(\mathbf{F}) \le P \|\mathbf{h}_{c,k}\|^2 / \sigma_c^2$. -/
theorem ueSINR_le_of_isPowerConstrained {Nt K NsR : ℕ} {P σcSq : ℝ} (hc : Fin K → Fin Nt → ℂ)
    (hσc : 0 < σcSq) {F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ} (hF : IsPowerConstrained P F)
    (k : Fin K) :
    ueSINR (hc k) (commBlock F) (radarBlock F) σcSq k ≤ P * vecNormSq (hc k) / σcSq := by
  have hP : 0 ≤ P := (frobNormSq_nonneg F).trans hF.frobNormSq_le
  have hnum : desiredCommPower (hc k) (commBlock F) k ≤ P * vecNormSq (hc k) := by
    calc desiredCommPower (hc k) (commBlock F) k
        = Complex.normSq (vecInner (hc k) (precoderCol (commBlock F) k)) :=
          desiredCommPower_def (hc k) (commBlock F) k
      _ ≤ vecNormSq (hc k) * vecNormSq (precoderCol (commBlock F) k) :=
          normSq_vecInner_le (hc k) (precoderCol (commBlock F) k)
      _ ≤ vecNormSq (hc k) * P :=
          mul_le_mul_of_nonneg_left ((isPowerConstrained_commBlock hF).vecNormSq_precoderCol_le k)
            (vecNormSq_nonneg (hc k))
      _ = P * vecNormSq (hc k) := mul_comm _ _
  have hden : σcSq ≤ commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k := by
    rw [commInterferencePlusNoise_def]
    linarith [multiUserInterference_nonneg (hc k) (commBlock F) k,
      sensingInterference_nonneg (hc k) (radarBlock F)]
  rw [ueSINR_def]
  calc desiredCommPower (hc k) (commBlock F) k /
        commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k
      ≤ (P * vecNormSq (hc k)) /
          commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k :=
        div_le_div_of_nonneg_right hnum (hσc.le.trans hden)
    _ ≤ P * vecNormSq (hc k) / σcSq :=
        div_le_div_of_nonneg_left (mul_nonneg hP (vecNormSq_nonneg (hc k))) hσc hden

theorem minUeSINR_le_of_isPowerConstrained {Nt K NsR : ℕ} (hK : 0 < K) {P σcSq : ℝ}
    (hc : Fin K → Fin Nt → ℂ) (hσc : 0 < σcSq) {F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ}
    (hF : IsPowerConstrained P F) (k : Fin K) :
    minUeSINR hK hc σcSq F ≤ P * vecNormSq (hc k) / σcSq :=
  (minUeSINR_le hK hc σcSq F k).trans (ueSINR_le_of_isPowerConstrained hc hσc hF k)

/-! ### Argmax Bridge, Monotonicity, and Proposition 1 Convergence -/

section AOAnalysis
variable {Nr Nrf Nt K NsR L : ℕ} {hK : 0 < K} {P κr σtSq σt : ℝ}
  {AR : Matrix (Fin Nr) (Fin Nt) ℂ} {σclSq : Fin L → ℝ}
  {Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ} {σnSq : ℝ} {hc : Fin K → Fin Nt → ℂ} {σcSq : ℝ}

theorem isAOSequence_iff (hK : 0 < K) {seq : ℕ → AOIterate Nr Nrf Nt K NsR} :
    IsAOSequence hK κr σt AR σclSq Ac σnSq hc σcSq seq ↔
      ∀ t : ℕ, IsAOStep hK κr σt AR σclSq Ac σnSq hc σcSq (seq t) (seq (t + 1)) := by rfl

/-- Exact argmax bridge: any literal feasible argmax solution to Eqs. (15a)–(15c) satisfies
`IsAOStep`, using automatic feasibility of $\mathbf{F}^{(t)}$ at threshold $\zeta^{(t)}$. -/
theorem IsAOStep.of_argmax (hK : 0 < K) (hκr_le : κr ≤ 1) (hσc : 0 < σcSq)
    {cur next : AOIterate Nr Nrf Nt K NsR} (hcur : IsFeasibleIterate P cur)
    (hw_max : ∀ w : Fin Nrf → ℂ, IsUnitNormVec w →
      surrogateRadarObj κr σt AR σclSq Ac σnSq w cur.WRF cur.F
          (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F) ≤
        surrogateRadarObj κr σt AR σclSq Ac σnSq next.w cur.WRF cur.F
          (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F))
    (hWRF_max : ∀ WRF : Matrix (Fin Nr) (Fin Nrf) ℂ, IsUnitModulusMatrix WRF →
      surrogateRadarObj κr σt AR σclSq Ac σnSq next.w WRF cur.F
          (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F) ≤
        surrogateRadarObj κr σt AR σclSq Ac σnSq next.w next.WRF cur.F
          (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F))
    (hF_comm : ∀ k : Fin K, commThreshold hK (1 - κr) hc σcSq cur.F ≤
      surrogateCommObj (1 - κr) hc σcSq next.F k (optimalCommAux hc σcSq cur.F k))
    (hF_max : ∀ F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ, IsPowerConstrained P F →
      (∀ k : Fin K, commThreshold hK (1 - κr) hc σcSq cur.F ≤
        surrogateCommObj (1 - κr) hc σcSq F k (optimalCommAux hc σcSq cur.F k)) →
      surrogateRadarObj κr σt AR σclSq Ac σnSq next.w next.WRF F
          (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F) ≤
        surrogateRadarObj κr σt AR σclSq Ac σnSq next.w next.WRF next.F
          (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F)) :
    IsAOStep hK κr σt AR σclSq Ac σnSq hc σcSq cur next := by
  refine ⟨hw_max cur.w hcur.hw, hWRF_max cur.WRF hcur.hWRF, hF_max cur.F hcur.hF ?_, hF_comm⟩
  intro k
  have hB : commInterferencePlusNoise (hc k) (commBlock cur.F) (radarBlock cur.F) σcSq k ≠ 0 :=
    (commInterferencePlusNoise_pos (hc k) (commBlock cur.F) (radarBlock cur.F) hσc k).ne'
  rw [surrogateCommObj_optimalCommAux (1 - κr) hc σcSq cur.F k hB, commThreshold_def]
  exact mul_le_mul_of_nonneg_left (minUeSINR_le hK hc σcSq cur.F k) (sub_nonneg.mpr hκr_le)

theorem IsAOStep.weighted_scnr_le (hκr : 0 ≤ κr) {cur next : AOIterate Nr Nrf Nt K NsR}
    (hPQ_cur : 0 < radarClutterPlusNoisePower σclSq Ac σnSq cur.w cur.WRF cur.F)
    (hPQ_next : 0 < radarClutterPlusNoisePower σclSq Ac σnSq next.w next.WRF next.F)
    (hstep : IsAOStep hK κr σt AR σclSq Ac σnSq hc σcSq cur next) :
    κr * radarSCNR (σt ^ 2) AR σclSq Ac σnSq cur.w cur.WRF cur.F ≤
      κr * radarSCNR (σt ^ 2) AR σclSq Ac σnSq next.w next.WRF next.F := by
  rw [← surrogateRadarObj_optimalRadarAux κr σt AR σclSq Ac σnSq cur.w cur.WRF cur.F hPQ_cur.ne',
    ← surrogateRadarObj_optimalRadarAux κr σt AR σclSq Ac σnSq next.w next.WRF next.F hPQ_next.ne']
  exact ((hstep.hw_step.trans hstep.hWRF_step).trans hstep.hF_step).trans
    (surrogateRadarObj_le_optimal κr σt AR σclSq Ac σnSq next.w next.WRF next.F hκr
      (optimalRadarAux σt AR σclSq Ac σnSq cur.w cur.WRF cur.F) hPQ_next)

theorem IsAOStep.scnr_le (hκr : 0 < κr) {cur next : AOIterate Nr Nrf Nt K NsR}
    (hPQ_cur : 0 < radarClutterPlusNoisePower σclSq Ac σnSq cur.w cur.WRF cur.F)
    (hPQ_next : 0 < radarClutterPlusNoisePower σclSq Ac σnSq next.w next.WRF next.F)
    (hstep : IsAOStep hK κr σt AR σclSq Ac σnSq hc σcSq cur next) :
    radarSCNR (σt ^ 2) AR σclSq Ac σnSq cur.w cur.WRF cur.F ≤
      radarSCNR (σt ^ 2) AR σclSq Ac σnSq next.w next.WRF next.F :=
  le_of_mul_le_mul_left (hstep.weighted_scnr_le hκr.le hPQ_cur hPQ_next) hκr

theorem IsAOStep.weighted_minUeSINR_le (hκr_le : κr ≤ 1) (hσc : 0 < σcSq)
    {cur next : AOIterate Nr Nrf Nt K NsR}
    (hstep : IsAOStep hK κr σt AR σclSq Ac σnSq hc σcSq cur next) :
    (1 - κr) * minUeSINR hK hc σcSq cur.F ≤ (1 - κr) * minUeSINR hK hc σcSq next.F := by
  obtain ⟨kDag, hkDag⟩ := exists_minUeSINR_attained hK hc σcSq next.F
  rw [hkDag]
  have hBnext := commInterferencePlusNoise_pos (hc kDag) (commBlock next.F) (radarBlock next.F)
    hσc kDag
  rw [← surrogateCommObj_optimalCommAux (1 - κr) hc σcSq next.F kDag hBnext.ne']
  exact (hstep.hComm_step kDag).trans
    (surrogateCommObj_le_optimal (1 - κr) hc σcSq next.F (sub_nonneg.mpr hκr_le) kDag
      (optimalCommAux hc σcSq cur.F kDag) hBnext)

theorem IsAOStep.minUeSINR_le (hκr_lt : κr < 1) (hσc : 0 < σcSq)
    {cur next : AOIterate Nr Nrf Nt K NsR}
    (hstep : IsAOStep hK κr σt AR σclSq Ac σnSq hc σcSq cur next) :
    minUeSINR hK hc σcSq cur.F ≤ minUeSINR hK hc σcSq next.F :=
  le_of_mul_le_mul_left (hstep.weighted_minUeSINR_le hκr_lt.le hσc) (sub_pos.mpr hκr_lt)

theorem IsAOStep.jointObjective_le (hκr : 0 ≤ κr) (hκr_le : κr ≤ 1) (hσc : 0 < σcSq)
    {cur next : AOIterate Nr Nrf Nt K NsR}
    (hPQ_cur : 0 < radarClutterPlusNoisePower σclSq Ac σnSq cur.w cur.WRF cur.F)
    (hPQ_next : 0 < radarClutterPlusNoisePower σclSq Ac σnSq next.w next.WRF next.F)
    (hstep : IsAOStep hK κr σt AR σclSq Ac σnSq hc σcSq cur next) :
    jointObjective hK κr (σt ^ 2) AR σclSq Ac σnSq hc σcSq cur.w cur.WRF cur.F ≤
      jointObjective hK κr (σt ^ 2) AR σclSq Ac σnSq hc σcSq next.w next.WRF next.F :=
  add_le_add (hstep.weighted_scnr_le hκr hPQ_cur hPQ_next)
    (hstep.weighted_minUeSINR_le hκr_le hσc)

theorem ao_scnr_monotone (hK : 0 < K) (hκr : 0 < κr) {seq : ℕ → AOIterate Nr Nrf Nt K NsR}
    (hPQ : ∀ t : ℕ, 0 < radarClutterPlusNoisePower σclSq Ac σnSq (seq t).w (seq t).WRF (seq t).F)
    (hseq : IsAOSequence hK κr σt AR σclSq Ac σnSq hc σcSq seq) :
    Monotone (fun t ↦ radarSCNR (σt ^ 2) AR σclSq Ac σnSq (seq t).w (seq t).WRF (seq t).F) :=
  monotone_nat_of_le_succ fun t ↦ (hseq t).scnr_le hκr (hPQ t) (hPQ (t + 1))

theorem ao_minUeSINR_monotone (hK : 0 < K) (hκr_lt : κr < 1) (hσc : 0 < σcSq)
    {seq : ℕ → AOIterate Nr Nrf Nt K NsR}
    (hseq : IsAOSequence hK κr σt AR σclSq Ac σnSq hc σcSq seq) :
    Monotone (fun t ↦ minUeSINR hK hc σcSq (seq t).F) :=
  monotone_nat_of_le_succ fun t ↦ (hseq t).minUeSINR_le hκr_lt hσc

/-- Proposition 1 (Monotonicity): the AO objective sequence $\mathcal{L}^{(t)}$ is monotone. -/
theorem ao_jointObjective_monotone (hK : 0 < K) (hκr : 0 ≤ κr) (hκr_le : κr ≤ 1) (hσc : 0 < σcSq)
    {seq : ℕ → AOIterate Nr Nrf Nt K NsR}
    (hPQ : ∀ t : ℕ, 0 < radarClutterPlusNoisePower σclSq Ac σnSq (seq t).w (seq t).WRF (seq t).F)
    (hseq : IsAOSequence hK κr σt AR σclSq Ac σnSq hc σcSq seq) :
    Monotone (fun t ↦ jointObjective hK κr (σt ^ 2) AR σclSq Ac σnSq hc σcSq
      (seq t).w (seq t).WRF (seq t).F) :=
  monotone_nat_of_le_succ fun t ↦
    (hseq t).jointObjective_le hκr hκr_le hσc (hPQ t) (hPQ (t + 1))

/-- Unconditional upper boundedness of the joint objective along any feasible iterate sequence. -/
theorem ao_jointObjective_bddAbove_of_feasible (hK : 0 < K) (hκr : 0 ≤ κr) (hκr_le : κr ≤ 1)
    (hσt : 0 ≤ σtSq) (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (hσn : 0 < σnSq) (hσc : 0 < σcSq)
    {seq : ℕ → AOIterate Nr Nrf Nt K NsR} (hfeas : ∀ t : ℕ, IsFeasibleIterate P (seq t)) :
    BddAbove (Set.range fun t ↦ jointObjective hK κr σtSq AR σclSq Ac σnSq hc σcSq
      (seq t).w (seq t).WRF (seq t).F) := by
  let k0 : Fin K := ⟨0, hK⟩
  refine ⟨κr * (σtSq * P * frobNormSq AR / σnSq) +
    (1 - κr) * (P * vecNormSq (hc k0) / σcSq), ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only; rw [jointObjective_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (radarSCNR_le_of_isPowerConstrained hσt hσn AR hσcl Ac (seq t).w (seq t).WRF (hfeas t).hF)
      hκr)
    (mul_le_mul_of_nonneg_left
      (minUeSINR_le_of_isPowerConstrained hK hc hσc (hfeas t).hF k0) (sub_nonneg.mpr hκr_le))

/-- Proposition 1 (Monotone Convergence): every feasible AO sequence with positive radar
clutter-plus-noise power converges to a finite limit $\mathcal{L}^\star$. -/
theorem ao_jointObjective_tendsto (hK : 0 < K) (hκr : 0 ≤ κr) (hκr_le : κr ≤ 1)
    (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (hσn : 0 < σnSq) (hσc : 0 < σcSq)
    {seq : ℕ → AOIterate Nr Nrf Nt K NsR} (hfeas : ∀ t : ℕ, IsFeasibleIterate P (seq t))
    (hPQ : ∀ t : ℕ, 0 < radarClutterPlusNoisePower σclSq Ac σnSq (seq t).w (seq t).WRF (seq t).F)
    (hseq : IsAOSequence hK κr σt AR σclSq Ac σnSq hc σcSq seq) :
    ∃ Lstar : ℝ, Filter.Tendsto
      (fun t ↦ jointObjective hK κr (σt ^ 2) AR σclSq Ac σnSq hc σcSq
        (seq t).w (seq t).WRF (seq t).F)
      Filter.atTop (nhds Lstar) :=
  ⟨_, tendsto_atTop_ciSup
    (ao_jointObjective_monotone hK hκr hκr_le hσc hPQ hseq)
    (ao_jointObjective_bddAbove_of_feasible hK hκr hκr_le (sq_nonneg σt) hσcl hσn hσc hfeas)⟩

end AOAnalysis

/-! ### Proposition 1 — Compactness, Continuity, and Limit-Iterate Attainment -/

private theorem continuous_finsetSum {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_vecNormSq_comp {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {v : α → ι → ℂ} (hv : Continuous v) : Continuous (fun x ↦ vecNormSq (v x)) := by
  simp only [vecNormSq_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    Complex.continuous_normSq.comp ((continuous_apply i).comp hv)

private theorem continuous_vecInner_comp {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {u v : α → ι → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ vecInner (u x) (v x)) := by
  simp only [vecInner_apply]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (((continuous_apply i).comp hu).star).mul ((continuous_apply i).comp hv)

private theorem continuous_frobNormSq {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (frobNormSq : Matrix m n ℂ → ℝ) := by
  rw [show (frobNormSq : Matrix m n ℂ → ℝ) = fun A ↦ ∑ i, ∑ j, Complex.normSq (A i j) from
    funext frobNormSq_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))

private theorem continuous_finsetInf' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · rw [show (fun x ↦ (insert a s).inf' hs (fun i ↦ f i x)) =
          (fun x ↦ f a x ⊓ s.inf' hs' (fun i ↦ f i x)) from funext fun x ↦ Finset.inf'_insert hs' _]
      exact (hf a (Finset.mem_insert_self a s)).inf
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'; subst hs'
      have heq : (fun x ↦ Finset.inf' (insert a ∅) hs (fun i ↦ f i x)) = f a := by
        ext x; exact Finset.inf'_singleton (f := fun i ↦ f i x)
      rw [heq]; exact hf a (Finset.mem_insert_self a ∅)

private theorem continuous_minUeSINR {Nt K NsR : ℕ} (hK : 0 < K) (hc : Fin K → Fin Nt → ℂ)
    {σcSq : ℝ} (hσc : 0 < σcSq) :
    Continuous (fun F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ ↦ minUeSINR hK hc σcSq F) := by
  simp only [minUeSINR_def]
  refine continuous_finsetInf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ ?_
  have hFc : Continuous (fun F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ ↦ commBlock F) :=
    continuous_matrix fun m j ↦ by simp only [commBlock_apply]; exact
      (continuous_apply (Sum.inl j)).comp ((continuous_apply m).comp continuous_id)
  have hFR : Continuous (fun F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ ↦ radarBlock F) :=
    continuous_matrix fun m r ↦ by simp only [radarBlock_apply]; exact
      (continuous_apply (Sum.inr r)).comp ((continuous_apply m).comp continuous_id)
  have hcol : ∀ j : Fin K, Continuous (fun F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ ↦
      precoderCol (commBlock F) j) := fun j ↦ continuous_pi fun m ↦ by
    simp only [precoderCol_apply]; exact (continuous_apply j).comp ((continuous_apply m).comp hFc)
  have hnum : Continuous (fun F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ ↦
      desiredCommPower (hc k) (commBlock F) k) := by
    simp only [desiredCommPower_def]; exact Complex.continuous_normSq.comp
      (continuous_vecInner_comp (continuous_const (y := hc k)) (hcol k))
  have hden : Continuous (fun F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ ↦
      commInterferencePlusNoise (hc k) (commBlock F) (radarBlock F) σcSq k) := by
    simp only [commInterferencePlusNoise_def, multiUserInterference_def, sensingInterference_def]
    exact ((continuous_finsetSum (Finset.univ.erase k) fun i _ ↦ Complex.continuous_normSq.comp
      (continuous_vecInner_comp (continuous_const (y := hc k)) (hcol i))).add
      (continuous_vecNormSq_comp (hFR.matrix_conjTranspose.matrix_mulVec continuous_const))).add
      continuous_const
  simp only [ueSINR_def]
  exact hnum.div hden fun F ↦
    (commInterferencePlusNoise_pos (hc k) (commBlock F) (radarBlock F) hσc k).ne'

/-- Proposition 1 (Compactness): every feasible AO sequence admits a subsequence converging to a
feasible limit iterate $(\mathbf{w}^\star, \mathbf{W}_{RF}^\star, \mathbf{F}^\star)$. -/
theorem ao_feasible_exists_subseq_tendsto {Nr Nrf Nt K NsR : ℕ} {P : ℝ}
    {seq : ℕ → AOIterate Nr Nrf Nt K NsR} (hfeas : ∀ t : ℕ, IsFeasibleIterate P (seq t)) :
    ∃ (itStar : AOIterate Nr Nrf Nt K NsR) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsFeasibleIterate P itStar ∧
      Filter.Tendsto (fun n ↦ (seq (φ n)).w) Filter.atTop (nhds itStar.w) ∧
      Filter.Tendsto (fun n ↦ (seq (φ n)).WRF) Filter.atTop (nhds itStar.WRF) ∧
      Filter.Tendsto (fun n ↦ (seq (φ n)).F) Filter.atTop (nhds itStar.F) := by
  have hSw : IsCompact ({w : Fin Nrf → ℂ | IsUnitNormVec w}) :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_vecNormSq_comp continuous_id) continuous_const)
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun w hw ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
          have hle : Complex.normSq (w i) ≤ vecNormSq w := by
            rw [vecNormSq_def]
            exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (w j)) (Finset.mem_univ i)
          have hns : ‖w i‖ ^ 2 ≤ 1 := by rw [Complex.sq_norm]; exact hle.trans hw.vecNormSq_le_one
          nlinarith [norm_nonneg (w i)]⟩)
  have hSWRF : IsCompact ({WRF : Fin Nr → Fin Nrf → ℂ | IsUnitModulusMatrix WRF}) := by
    have hEq : {WRF : Fin Nr → Fin Nrf → ℂ | IsUnitModulusMatrix WRF} =
        ⋂ (i : Fin Nr) (j : Fin Nrf), {WRF | Complex.normSq (WRF i j) = 1} := by
      ext WRF; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; rfl
    exact Metric.isCompact_of_isClosed_isBounded (hEq ▸ isClosed_iInter fun i ↦
      isClosed_iInter fun j ↦ isClosed_eq
        (Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i)))
        continuous_const)
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun WRF hWRF ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
            have hns : ‖WRF i j‖ ^ 2 = 1 := by rw [Complex.sq_norm]; exact hWRF i j
            nlinarith [norm_nonneg (WRF i j)]⟩)
  have hSF : IsCompact ({F : Fin Nt → Fin K ⊕ Fin NsR → ℂ | IsPowerConstrained P F}) := by
    have hR : 0 ≤ max (1 : ℝ) P := le_trans zero_le_one (le_max_left 1 P)
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le continuous_frobNormSq continuous_const)
      (isBounded_iff_forall_norm_le.mpr ⟨max 1 P, fun F hF ↦
        (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hR).mpr fun j ↦ by
          have h1 := Finset.single_le_sum (fun j' _ ↦ Complex.normSq_nonneg (F i j'))
            (Finset.mem_univ j)
          have h2 : (∑ j', Complex.normSq (F i j')) ≤ frobNormSq (Matrix.of F) := by
            rw [frobNormSq_def]; exact Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg
              fun j' _ ↦ Complex.normSq_nonneg (F i' j')) (Finset.mem_univ i)
          have hns : ‖F i j‖ ^ 2 ≤ P := by rw [Complex.sq_norm]; exact (h1.trans h2).trans hF
          by_cases hle : ‖F i j‖ ≤ 1
          · exact hle.trans (le_max_left 1 P)
          · nlinarith [le_max_right (1 : ℝ) P]⟩)
  let x : ℕ → (Fin Nrf → ℂ) × (Fin Nr → Fin Nrf → ℂ) × (Fin Nt → Fin K ⊕ Fin NsR → ℂ) :=
    fun t ↦ ((seq t).w, (seq t).WRF, (seq t).F)
  obtain ⟨⟨wStar, WRFStar, FStar⟩, ⟨hwStar, hWRFStar, hFStar⟩, φ, hφ, hlim⟩ :=
    (hSw.prod (hSWRF.prod hSF)).tendsto_subseq (x := x)
      fun t ↦ ⟨(hfeas t).hw, (hfeas t).hWRF, (hfeas t).hF⟩
  exact ⟨⟨wStar, WRFStar, FStar⟩, φ, hφ, ⟨hwStar, hFStar, hWRFStar⟩,
    (continuous_fst.tendsto _).comp hlim, ((continuous_fst.comp continuous_snd).tendsto _).comp
      hlim, ((continuous_snd.comp continuous_snd).tendsto _).comp hlim⟩

/-- Continuity of $\mathcal{L}(\mathbf{w}, \mathbf{W}_{RF}, \mathbf{F})$ at any iterate with
positive radar clutter-plus-noise power $\mathcal{P}_Q > 0$ and $\sigma_c^2 > 0$. -/
theorem continuousAt_jointObjective {Nr Nrf Nt K NsR L : ℕ} (hK : 0 < K) (κr σtSq : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (hc : Fin K → Fin Nt → ℂ)
    {σcSq : ℝ} (hσc : 0 < σcSq)
    {w : Fin Nrf → ℂ} {WRF : Matrix (Fin Nr) (Fin Nrf) ℂ}
    {F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ}
    (hPQ : 0 < radarClutterPlusNoisePower σclSq Ac σnSq w WRF F) :
    ContinuousAt
      (fun p : (Fin Nrf → ℂ) × Matrix (Fin Nr) (Fin Nrf) ℂ ×
          Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ ↦
        jointObjective hK κr σtSq AR σclSq Ac σnSq hc σcSq p.1 p.2.1 p.2.2)
      (w, WRF, F) := by
  let P3 := (Fin Nrf → ℂ) × Matrix (Fin Nr) (Fin Nrf) ℂ × Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ
  have hF : Continuous fun p : P3 ↦ p.2.2 := continuous_snd.comp continuous_snd
  have hweff := (continuous_fst.comp continuous_snd : Continuous fun p : P3 ↦ p.2.1).matrix_mulVec
    (continuous_fst : Continuous fun p : P3 ↦ p.1)
  have hPS : Continuous fun p : P3 ↦ radarSignalPower σtSq AR p.1 p.2.1 p.2.2 := by
    simp only [radarSignalPower_def]; exact (continuous_vecNormSq_comp
      (hF.matrix_conjTranspose.matrix_mulVec (continuous_const.matrix_mulVec hweff))).const_mul _
  have hPQ_cont : Continuous fun p : P3 ↦
      radarClutterPlusNoisePower σclSq Ac σnSq p.1 p.2.1 p.2.2 := by
    simp only [radarClutterPlusNoisePower_def, radarClutterPower_def, radarNoisePower_def]
    exact (continuous_finsetSum Finset.univ fun l _ ↦ (continuous_vecNormSq_comp
      (hF.matrix_conjTranspose.matrix_mulVec (continuous_const.matrix_mulVec hweff))).const_mul
      _).add ((continuous_vecNormSq_comp hweff).const_mul σnSq)
  have hSCNR : ContinuousAt (fun p : P3 ↦ radarSCNR σtSq AR σclSq Ac σnSq p.1 p.2.1 p.2.2)
      (w, WRF, F) := by
    simp only [radarSCNR_def]; exact hPS.continuousAt.div hPQ_cont.continuousAt hPQ.ne'
  simp only [jointObjective_def]
  exact (hSCNR.const_mul κr).add
    (((continuous_minUeSINR hK hc hσc).comp hF).continuousAt.const_mul (1 - κr))

/-- Proposition 1 (Limit-Iterate Attainment): every feasible AO sequence admits a convergent
subsequence to a feasible limit iterate $(\mathbf{w}^\star, \mathbf{W}_{RF}^\star,
\mathbf{F}^\star)$, and whenever $\mathbf{W}_{RF}^\star\mathbf{w}^\star \neq \mathbf{0}$,
the objective limit satisfies $\mathcal{L}^\star = \mathcal{L}(\mathbf{w}^\star,
\mathbf{W}_{RF}^\star, \mathbf{F}^\star)$. -/
theorem ao_jointObjective_tendsto_limit_iterate {Nr Nrf Nt K NsR L : ℕ} (hK : 0 < K)
    {P κr σt : ℝ} (hκr : 0 ≤ κr) (hκr_le : κr ≤ 1)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) {σclSq : Fin L → ℝ} (hσcl : ∀ l : Fin L, 0 ≤ σclSq l)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) {σnSq : ℝ} (hσn : 0 < σnSq)
    (hc : Fin K → Fin Nt → ℂ) {σcSq : ℝ} (hσc : 0 < σcSq)
    {seq : ℕ → AOIterate Nr Nrf Nt K NsR} (hfeas : ∀ t : ℕ, IsFeasibleIterate P (seq t))
    (hPQ : ∀ t : ℕ,
      0 < radarClutterPlusNoisePower σclSq Ac σnSq (seq t).w (seq t).WRF (seq t).F)
    (hseq : IsAOSequence hK κr σt AR σclSq Ac σnSq hc σcSq seq) :
    ∃ (Lstar : ℝ) (itStar : AOIterate Nr Nrf Nt K NsR) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsFeasibleIterate P itStar ∧
      Filter.Tendsto (fun t ↦ jointObjective hK κr (σt ^ 2) AR σclSq Ac σnSq hc σcSq
        (seq t).w (seq t).WRF (seq t).F) Filter.atTop (nhds Lstar) ∧
      Filter.Tendsto (fun n ↦ (seq (φ n)).w) Filter.atTop (nhds itStar.w) ∧
      Filter.Tendsto (fun n ↦ (seq (φ n)).WRF) Filter.atTop (nhds itStar.WRF) ∧
      Filter.Tendsto (fun n ↦ (seq (φ n)).F) Filter.atTop (nhds itStar.F) ∧
      (itStar.WRF *ᵥ itStar.w ≠ 0 →
        jointObjective hK κr (σt ^ 2) AR σclSq Ac σnSq hc σcSq
          itStar.w itStar.WRF itStar.F = Lstar) := by
  obtain ⟨Lstar, hL⟩ := ao_jointObjective_tendsto hK hκr hκr_le hσcl hσn hσc hfeas hPQ hseq
  obtain ⟨itStar, φ, hφ, hitStar, hw, hWRF, hF⟩ := ao_feasible_exists_subseq_tendsto hfeas
  refine ⟨Lstar, itStar, φ, hφ, hitStar, hL, hw, hWRF, hF, fun hweff ↦ tendsto_nhds_unique
    ((continuousAt_jointObjective hK κr (σt ^ 2) AR σclSq Ac σnSq hc hσc
      (radarClutterPlusNoisePower_pos hσcl Ac hσn hweff itStar.F)).tendsto.comp
        (hw.prodMk_nhds (hWRF.prodMk_nhds hF)))
    (hL.comp hφ.tendsto_atTop)⟩

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate multi-antenna PMN-TMT witness ($N_r = 2, N_{RF}^r = 2, N_t = 2, K = 2,
N_{s,R} = 1, L = 1$) with unit steering response matrices for both target and active clutter
($\sigma_{c,0}^2 = 1$), nonzero channels, feasible AO iterates, strictly positive
clutter-plus-noise power, radar SCNR, and worst-case user SINR. -/
theorem exists_nondegenerate_ao_sequence :
    ∃ (aRt aTt aRc aTc : Fin 2 → ℂ) (hc : Fin 2 → Fin 2 → ℂ) (seq : ℕ → AOIterate 2 2 2 2 1),
      IsUnitSteering aRt ∧ IsUnitSteering aTt ∧ IsUnitSteering aRc ∧ IsUnitSteering aTc ∧
      (∀ k : Fin 2, hc k ≠ 0) ∧
      IsAOSequence (by decide : 0 < 2) (1 / 2) 1 (responseMatrix aRt aTt)
        (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ responseMatrix aRc aTc) 1 hc 1 seq ∧
      (∀ t : ℕ, IsFeasibleIterate 2 (seq t)) ∧
      (∀ t : ℕ, 0 < radarClutterPlusNoisePower (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ responseMatrix aRc aTc) 1 (seq t).w (seq t).WRF (seq t).F) ∧
      0 < radarSCNR (1 ^ 2) (responseMatrix aRt aTt) (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ responseMatrix aRc aTc) 1 (seq 0).w (seq 0).WRF (seq 0).F ∧
      0 < minUeSINR (by decide : 0 < 2) hc 1 (seq 0).F := by
  let e0 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  let hc0 : Fin 2 → Fin 2 → ℂ := fun k i ↦ if i = k then 1 else 0
  let WRF0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let F0 : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℂ :=
    precoderMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin 2) (Fin 1) ℂ)
  have he0 : IsUnitSteering e0 := by rw [isUnitSteering_iff, vecNormSq_def]; simp [e0]
  have he1 : IsUnitSteering e1 := by rw [isUnitSteering_iff, vecNormSq_def]; simp [e1]
  have hWRF_ne : WRF0 *ᵥ e0 ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [WRF0, e0, Matrix.mulVec, dotProduct] at h0
  have hPQ0 : 0 < radarClutterPlusNoisePower (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ responseMatrix e1 e1) 1 e0 WRF0 F0 :=
    radarClutterPlusNoisePower_pos (fun _ ↦ zero_le_one) _ zero_lt_one hWRF_ne F0
  have hF0_pow : IsPowerConstrained 2 F0 := by
    rw [isPowerConstrained_iff, frobNormSq_precoderMatrix, frobNormSq_zero, add_zero,
      frobNormSq_def]
    simp [Matrix.one_apply]
  refine ⟨e0, e0, e1, e1, hc0, fun _ ↦ ⟨e0, WRF0, F0⟩, he0, he0, he1, he1,
    ?_, ?_, fun _ ↦ ⟨he0.isUnitNormVec, hF0_pow, isUnitModulusMatrix_of_one⟩, fun _ ↦ hPQ0, ?_, ?_⟩
  · intro k h; have hkk : hc0 k k = 0 := congrFun h k; simp [hc0] at hkk
  · intro _
    refine ⟨le_rfl, le_rfl, le_rfl, fun k ↦ ?_⟩
    have hB := (commInterferencePlusNoise_pos (hc0 k) (commBlock F0) (radarBlock F0)
      zero_lt_one k).ne'
    rw [surrogateCommObj_optimalCommAux (1 - 1 / 2) hc0 1 F0 k hB, commThreshold_def]
    exact mul_le_mul_of_nonneg_left (minUeSINR_le (by decide : 0 < 2) hc0 1 F0 k) (by norm_num)
  · rw [radarSCNR_def]
    refine div_pos ?_ hPQ0
    rw [radarSignalPower_responseMatrix_eq, one_pow, one_mul]
    have hrx : 0 < receiveBeamPattern e0 WRF0 e0 := by
      rw [receiveBeamPattern_def]
      have hin : vecInner (WRF0 *ᵥ e0) e0 = 1 := by
        simp [vecInner_apply, WRF0, e0, Matrix.mulVec, dotProduct]
      rw [hin, Complex.normSq_one]; exact zero_lt_one
    have htx : 0 < overallBeamPattern e0 F0 := by
      rw [overallBeamPattern_def, vecNormSq_pos_iff]
      intro h0; have h00 := congrFun h0 (Sum.inl 0); rw [conjTranspose_mulVec_apply] at h00
      have hval : vecInner (precoderCol F0 (Sum.inl 0)) e0 = 1 := by
        simp [vecInner_apply, precoderCol_apply, F0, precoderMatrix_apply_inl, e0,
          Matrix.one_apply]
      rw [hval] at h00; exact one_ne_zero h00
    exact mul_pos hrx htx
  · refine lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (le_minUeSINR (by decide : 0 < 2) hc0 1 F0 ?_)
    intro k
    rw [ueSINR_def, commBlock_precoderMatrix, radarBlock_precoderMatrix]
    have hdes : desiredCommPower (hc0 k) (1 : Matrix (Fin 2) (Fin 2) ℂ) k = 1 := by
      rw [desiredCommPower_def]
      have hin : vecInner (hc0 k) (precoderCol (1 : Matrix (Fin 2) (Fin 2) ℂ) k) = 1 := by
        fin_cases k <;> simp [vecInner_apply, hc0, precoderCol_apply, Matrix.one_apply]
      rw [hin, Complex.normSq_one]
    have hmui : multiUserInterference (hc0 k) (1 : Matrix (Fin 2) (Fin 2) ℂ) k = 0 := by
      rw [multiUserInterference_def]
      fin_cases k <;> simp [vecInner_apply, hc0, precoderCol_apply, Matrix.one_apply]
    rw [hdes, commInterferencePlusNoise_def, hmui, sensingInterference_zero]; norm_num

/-- Non-constant strictly improving multi-antenna PMN-TMT witness ($N_r = 2, N_{RF}^r = 2,
N_t = 2, K = 2, N_{s,R} = 1, L = 1$) with unit steering vectors, active clutter
($\sigma_{c,0}^2 = 1$), feasible AO iterates, strictly positive clutter-plus-noise power,
and strict objective improvement $\mathcal{L}^{(0)} < \mathcal{L}^{(1)}$. -/
theorem exists_strictly_improving_ao_sequence :
    ∃ (aRt aTt aRc aTc : Fin 2 → ℂ) (hc : Fin 2 → Fin 2 → ℂ) (seq : ℕ → AOIterate 2 2 2 2 1),
      IsUnitSteering aRt ∧ IsUnitSteering aTt ∧ IsUnitSteering aRc ∧ IsUnitSteering aTc ∧
      (∀ k : Fin 2, hc k ≠ 0) ∧
      IsAOSequence (by decide : 0 < 2) (1 / 2) 1 (responseMatrix aRt aTt)
        (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ responseMatrix aRc aTc) 1 hc 1 seq ∧
      (∀ t : ℕ, IsFeasibleIterate 2 (seq t)) ∧
      (∀ t : ℕ, 0 < radarClutterPlusNoisePower (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ responseMatrix aRc aTc) 1 (seq t).w (seq t).WRF (seq t).F) ∧
      0 < radarSCNR (1 ^ 2) (responseMatrix aRt aTt) (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ responseMatrix aRc aTc) 1 (seq 0).w (seq 0).WRF (seq 0).F ∧
      0 < minUeSINR (by decide : 0 < 2) hc 1 (seq 0).F ∧
      jointObjective (by decide : 0 < 2) (1 / 2) (1 ^ 2) (responseMatrix aRt aTt)
        (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ responseMatrix aRc aTc) 1 hc 1
        (seq 0).w (seq 0).WRF (seq 0).F <
      jointObjective (by decide : 0 < 2) (1 / 2) (1 ^ 2) (responseMatrix aRt aTt)
        (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ responseMatrix aRc aTc) 1 hc 1
        (seq 1).w (seq 1).WRF (seq 1).F := by
  let e0 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  let hc0 : Fin 2 → Fin 2 → ℂ := fun k i ↦ if i = k then 1 else 0
  let WRF0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let F1 : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℂ := precoderMatrix 1 0
  let Fc : ℝ → Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℂ := fun c ↦ (c : ℂ) • F1
  let seq0 : ℕ → AOIterate 2 2 2 2 1 | 0 => ⟨e0, WRF0, Fc (1 / 2)⟩ | _ + 1 => ⟨e0, WRF0, F1⟩
  let AR0 := responseMatrix e0 e0
  let Ac0 : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ responseMatrix e1 e1
  let σcl0 : Fin 1 → ℝ := fun _ ↦ 1
  have he0 : IsUnitSteering e0 := by rw [isUnitSteering_iff, vecNormSq_def]; simp [e0]
  have he1 : IsUnitSteering e1 := by rw [isUnitSteering_iff, vecNormSq_def]; simp [e1]
  have hWe0 : WRF0 *ᵥ e0 = fun _ ↦ 1 := by ext i; simp [WRF0, e0, Matrix.mulVec, dotProduct]
  have hARe0 : AR0ᴴ *ᵥ (WRF0 *ᵥ e0) = e0 := by
    rw [hWe0, responseMatrix_conjTranspose_mulVec,
      show vecInner e0 (fun _ ↦ (1 : ℂ)) = 1 by simp [vecInner_apply, e0], one_smul]
  have hAce0 : (Ac0 0)ᴴ *ᵥ (WRF0 *ᵥ e0) = e1 := by
    rw [hWe0, responseMatrix_conjTranspose_mulVec,
      show vecInner e1 (fun _ ↦ (1 : ℂ)) = 1 by simp [vecInner_apply, e1], one_smul]
  have hF1_e : vecNormSq (F1ᴴ *ᵥ e0) = 1 ∧ vecNormSq (F1ᴴ *ᵥ e1) = 1 := by simp
    [vecNormSq_conjTranspose_mulVec, Fintype.sum_sum_type, vecInner_apply, precoderCol_apply, F1,
      e0, e1, Matrix.one_apply]
  have hFc_conj : ∀ (c : ℝ) (v : Fin 2 → ℂ), (Fc c)ᴴ *ᵥ v = (c : ℂ) • (F1ᴴ *ᵥ v) := fun c v ↦
    by simp only [Fc, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mulVec]
  have hPQc : ∀ c : ℝ, radarClutterPlusNoisePower σcl0 Ac0 1 e0 WRF0 (Fc c) = c ^ 2 + 2 :=
    fun c ↦ by
      rw [radarClutterPlusNoisePower_def, radarClutterPower_def, radarNoisePower_def,
        Fin.sum_univ_one, hAce0, hWe0, hFc_conj, vecNormSq_real_smul, hF1_e.2, vecNormSq_def]
      simp [σcl0]
  have hPSc : ∀ c : ℝ, radarSignalPower (1 ^ 2) AR0 e0 WRF0 (Fc c) = c ^ 2 := fun c ↦ by
    rw [radarSignalPower_def, hARe0, hFc_conj, vecNormSq_real_smul, hF1_e.1]; ring
  have hFc1 : F1 = Fc 1 := by simp [Fc]
  have hfrob1 : frobNormSq F1 = 2 := by
    rw [frobNormSq_precoderMatrix, frobNormSq_zero, add_zero, frobNormSq_def]
    simp [Matrix.one_apply]
  have hF0_pow : IsPowerConstrained 2 (Fc (1 / 2)) := by
    rw [isPowerConstrained_iff, frobNormSq_real_smul, hfrob1]; norm_num
  have hcomm_c : ∀ (c : ℝ) (k : Fin 2),
      commInterferencePlusNoise (hc0 k) (commBlock (Fc c)) (radarBlock (Fc c)) 1 k = 1 ∧
      vecInner (hc0 k) (precoderCol (commBlock (Fc c)) k) = (c : ℂ) := fun c k ↦ by
    have hcB : commBlock (Fc c) = (c : ℂ) • 1 := by ext m j; simp [Fc, F1]
    have hrB : radarBlock (Fc c) = 0 := by ext m r; simp [Fc, F1]
    have hmui : multiUserInterference (hc0 k) (commBlock (Fc c)) k = 0 := by
      rw [multiUserInterference_def, hcB]
      fin_cases k <;> simp [vecInner_apply, hc0, precoderCol_apply, Matrix.one_apply]
    refine ⟨by rw [commInterferencePlusNoise_def, hmui, hrB, sensingInterference_zero]; norm_num,
      ?_⟩
    rw [hcB]; fin_cases k <;> simp [vecInner_apply, hc0, precoderCol_apply, Matrix.one_apply]
  have hmin_c : ∀ c : ℝ, minUeSINR (by decide : 0 < 2) hc0 1 (Fc c) = c ^ 2 := fun c ↦ by
    have hu : ∀ k : Fin 2, ueSINR (hc0 k) (commBlock (Fc c)) (radarBlock (Fc c)) 1 k = c ^ 2 :=
      fun k ↦ by rw [ueSINR_def, (hcomm_c c k).1, desiredCommPower_def, (hcomm_c c k).2,
        Complex.normSq_ofReal, div_one, sq]
    exact le_antisymm (by simpa [hu 0] using minUeSINR_le (by decide : 0 < 2) hc0 1 (Fc c) 0)
      (le_minUeSINR (by decide : 0 < 2) hc0 1 (Fc c) fun k ↦ (hu k).symm.le)
  refine ⟨e0, e0, e1, e1, hc0, seq0, he0, he0, he1, he1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h; have hkk : hc0 k k = 0 := congrFun h k; simp [hc0] at hkk
  · rintro (_ | t)
    · refine ⟨le_rfl, le_rfl, ?_, fun k ↦ ?_⟩
      · dsimp only [seq0]
        rw [surrogateRadarObj_optimalRadarAux (1 / 2) 1 AR0 σcl0 Ac0 1 e0 WRF0 (Fc (1 / 2))
            (by rw [hPQc (1 / 2)]; norm_num),
          radarSCNR_def, hPSc, hPQc, surrogateRadarObj_eq_radarAuxVec, optimalRadarAux_def,
          radarAuxVec_def, radarAuxVec_def, hARe0, hPQc (1 / 2), hFc1, hPQc 1]
        simp only [Complex.ofReal_one, one_smul, ← Complex.ofReal_inv]
        rw [show ((1 / 2 : ℝ) ^ 2 + 2)⁻¹ = 4 / 9 by norm_num, hFc_conj 1, hFc_conj (1 / 2),
          Complex.ofReal_one, one_smul, vecInner_smul_right, vecInner_smul_right,
          vecInner_self_eq_ofReal, hF1_e.1, Complex.ofReal_one, mul_one,
          vecNormSq_real_smul, vecNormSq_real_smul, hF1_e.1]
        norm_num
      · dsimp only [seq0]
        rw [commThreshold_def, hmin_c, surrogateCommObj_def, optimalCommAux_def,
          (hcomm_c (1 / 2) k).1, commAuxScalar_def, ← star_vecInner (hc0 k),
          (hcomm_c (1 / 2) k).2, Complex.star_def, Complex.conj_ofReal, hFc1, (hcomm_c 1 k).2,
          (hcomm_c 1 k).1]; norm_num
    · refine ⟨le_rfl, le_rfl, le_rfl, fun k ↦ ?_⟩
      have hB := (commInterferencePlusNoise_pos (hc0 k) (commBlock F1) (radarBlock F1)
        zero_lt_one k).ne'
      dsimp only [seq0]; rw [surrogateCommObj_optimalCommAux (1 - 1 / 2) hc0 1 F1 k hB,
        commThreshold_def]
      exact mul_le_mul_of_nonneg_left (minUeSINR_le (by decide : 0 < 2) hc0 1 F1 k) (by norm_num)
  · rintro (_ | t) <;> exact ⟨he0.isUnitNormVec,
      by first | exact hF0_pow | rw [isPowerConstrained_iff, hfrob1], isUnitModulusMatrix_of_one⟩
  · rintro (_ | t) <;> (dsimp only [seq0]; (try rw [hFc1]); rw [hPQc]; norm_num)
  · dsimp only [seq0]; rw [radarSCNR_def, hPSc, hPQc]; norm_num
  · dsimp only [seq0]; rw [hmin_c]; norm_num
  · dsimp only [seq0]; rw [jointObjective_def, jointObjective_def, radarSCNR_def, radarSCNR_def,
      hFc1, hPSc, hPQc, hPSc, hPQc, hmin_c, hmin_c]; norm_num

end Papers.arxiv_2112_14391
