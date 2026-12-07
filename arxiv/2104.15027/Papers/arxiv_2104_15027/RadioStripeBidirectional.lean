module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2104_15027.CellFreeMIMO
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.LinearAlgebra
public import Papers.arxiv_2104_15027.QuadraticTeams
public import Papers.arxiv_2104_15027.QuadraticTeamsBounds
public import Papers.arxiv_2104_15027.QuadraticTeamsOpt
public import Papers.arxiv_2104_15027.RadioStripe

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Radio Stripe: Bidirectional TMMSE Precoding, Centralized Equivalence, and Non-Vacuity

Formalizes Corollary 1 (`cor:bidirectional_TMMSE`, `ms.tex:362-370`) of `arXiv:2104.15027v2`
under standard Lean axioms: full-CSIT distributed TMMSE precoding via the bidirectional backward
recursion `P̄_l(ω)`, its pointwise equivalence with centralized MMSE precoding, uniform `√P / 2`
norm bounds, global team optimality, and a genuine complex Gaussian joint non-vacuity witness
(`radioStripe_nonvacuous`).

## Main declarations

* `Papers.arxiv_2104_15027.fullCSIT`,
  `Papers.arxiv_2104_15027.bidirectionalPBar`,
  `Papers.arxiv_2104_15027.bidirectionalV`,
  `Papers.arxiv_2104_15027.bidirectionalVBar`,
  `Papers.arxiv_2104_15027.bidirectionalTMMSEPrecoder`,
  `Papers.arxiv_2104_15027.blockDiagErrorCov`,
  `Papers.arxiv_2104_15027.centralizedMMSEPrecoder`,
  `Papers.arxiv_2104_15027.bidirectionalTMMSEPrecoder_eq_centralizedMMSE`,
  `Papers.arxiv_2104_15027.norm_bidirectionalTMMSEPrecoder_le`,
  `Papers.arxiv_2104_15027.bidirectional_TMMSE_isTeamOptimal`
* `Papers.arxiv_2104_15027.radioStripe_nonvacuous`

## Source correspondence

* `ms.tex` (`arXiv:2104.15027v2`):
  * Corollary 1 (`ms.tex:362-370`): `fullCSIT`,
    `bidirectionalPBar`, `bidirectionalV`, `bidirectionalVBar`, `bidirectionalTMMSEPrecoder`,
    `blockDiagErrorCov`, `centralizedMMSEPrecoder`,
    `bidirectionalTMMSEPrecoder_eq_centralizedMMSE`, `bidirectional_TMMSE_isTeamOptimal`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2104_15027

section Helpers

private lemma split_erase_lt_gt {L : ℕ} (l : Fin L) :
    Finset.univ.erase l =
      (Finset.univ.filter fun j : Fin L ↦ j.1 < l.1) ∪
        (Finset.univ.filter fun j : Fin L ↦ l.1 < j.1) ∧
      Disjoint (Finset.univ.filter fun j : Fin L ↦ j.1 < l.1)
        (Finset.univ.filter fun j : Fin L ↦ l.1 < j.1) :=
  ⟨by ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]; omega,
   Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩

private lemma ae_ball_of_forall_ae {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {s : Finset ι} {P : ι → Ω → Prop}
    (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, P i ω) : ∀ᵐ ω ∂μ, ∀ i ∈ s, P i ω := by
  classical
  exact ae_all_iff.mpr fun i ↦ if hi : i ∈ s then (h i hi).mono fun _ hω _ ↦ hω
    else Eventually.of_forall fun _ h' ↦ (hi h').elim

private lemma measurable_step_V {Ω : Type*} {m : MeasurableSpace Ω} {K : ℕ}
    {Pi P_mat : Ω → Matrix (Fin K) (Fin K) ℂ} (hPi : Measurable[m] Pi)
    (hP : Measurable[m] P_mat) :
    Measurable[m] (fun ω ↦ (1 - Pi ω * P_mat ω)⁻¹ * (1 - Pi ω)) :=
  measurable_matrix_mul (measurable_matrix_inv.comp (measurable_matrix_sub measurable_const
    (measurable_matrix_mul hPi hP))) (measurable_matrix_sub measurable_const hPi)

end Helpers

/-! ### 1. Corollary 1: Bidirectional / Full-CSIT TMMSE and Centralized MMSE (`ms.tex:362-370`) -/

section Corollary1Bidirectional

variable {Ω : Type*} {L N K : ℕ}

/-- Full CSIT sharing `S_l = (Ĥ_0, …, Ĥ_{L-1})` (`ms.tex:363`). -/
def fullCSIT (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (_l : Fin L) (ω : Ω) :
    Fin L → Matrix (Fin K) (Fin N) ℂ :=
  fun i ↦ H_hat i ω

theorem fullCSIT_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω) :
    fullCSIT H_hat l ω = fun i ↦ H_hat i ω := by rfl

@[simp]
theorem fullCSIT_apply (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω)
    (i : Fin L) : fullCSIT H_hat l ω i = H_hat i ω := by rfl

theorem measurable_fullCSIT [MeasurableSpace Ω]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    (l : Fin L) : Measurable (fullCSIT H_hat l) :=
  Measurable.of_eval fun i ↦ hH_hat i

theorem infoSubfield_le_fullCSIT
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (j l : Fin L) :
    infoSubfield (H_hat j) ≤ infoSubfield (fullCSIT H_hat l) := by
  rw [infoSubfield_def]
  have heval : Measurable[infoSubfield (fullCSIT H_hat l)] (H_hat j) := by
    rw [show H_hat j = fun ω ↦ fullCSIT H_hat l ω j from by ext ω r c; simp]
    exact (measurable_pi_apply j).comp (measurable_of_infoSubfield (fullCSIT H_hat l))
  exact heval.comap_le

theorem hasMarkovCSITSharing_fullCSIT [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hest : HasLocalEstimationError μ H H_hat Sigma) :
    HasMarkovCSITSharing μ H H_hat (fullCSIT H_hat)
      (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
      (measurable_fullCSIT (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1) :=
  hasMarkovCSITSharing_of_measurable_Hhat hest
    (measurable_fullCSIT (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1)
    (fun l ↦ infoSubfield_le_fullCSIT H_hat l l)
    (fun _ ↦ @Measurable.of_eval _ _ _ (⨆ j : Fin L, infoSubfield (H_hat j)) _ _ fun i ↦
      (measurable_of_infoSubfield (H_hat i)).mono (le_iSup (fun j ↦ infoSubfield (H_hat j)) i)
        le_rfl)

/-- Auxiliary pointwise backward recursion for `P̄_l(ω)` indexed by step count `d = L - 1 - l`. -/
noncomputable def bidirectionalPBarAux (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (ω : Ω) : ℕ → Matrix (Fin K) (Fin K) ℂ
  | 0 => 0
  | d + 1 =>
      if h : d + 1 < L then
        let PBar_next := bidirectionalPBarAux H_hat Sigma P ω d
        let idx : Fin L := ⟨L - 1 - d, by omega⟩
        let V_next := (1 - PBar_next * localMMSEProj H_hat Sigma P idx ω)⁻¹ * (1 - PBar_next)
        let VBar_next := 1 - localMMSEProj H_hat Sigma P idx ω * V_next
        localMMSEProj H_hat Sigma P idx ω * V_next + PBar_next * VBar_next
      else 0

/-- Pointwise bidirectional backward recursion matrix `P̄_l(ω)` (`ms.tex:364-365`). -/
noncomputable def bidirectionalPBar (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    Matrix (Fin K) (Fin K) ℂ :=
  bidirectionalPBarAux H_hat Sigma P ω (L - 1 - l.1)

theorem bidirectionalPBar_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    bidirectionalPBar H_hat Sigma P l ω =
      bidirectionalPBarAux H_hat Sigma P ω (L - 1 - l.1) := by rfl

/-- Bidirectional combining matrix `V_l(ω) := (I - P̄_l(ω) P_l(ω))⁻¹ (I - P̄_l(ω))`
(`ms.tex:363`). -/
noncomputable def bidirectionalV (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    Matrix (Fin K) (Fin K) ℂ :=
  let PBar_l := bidirectionalPBar H_hat Sigma P l ω
  (1 - PBar_l * localMMSEProj H_hat Sigma P l ω)⁻¹ * (1 - PBar_l)

theorem bidirectionalV_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    bidirectionalV H_hat Sigma P l ω =
      (1 - bidirectionalPBar H_hat Sigma P l ω * localMMSEProj H_hat Sigma P l ω)⁻¹ *
        (1 - bidirectionalPBar H_hat Sigma P l ω) := by rfl

/-- Bidirectional complement matrix `V̄_l(ω) := I - P_l(ω) V_l(ω)` (`ms.tex:363`). -/
noncomputable def bidirectionalVBar (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    Matrix (Fin K) (Fin K) ℂ :=
  1 - localMMSEProj H_hat Sigma P l ω * bidirectionalV H_hat Sigma P l ω

theorem bidirectionalVBar_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    bidirectionalVBar H_hat Sigma P l ω =
      1 - localMMSEProj H_hat Sigma P l ω * bidirectionalV H_hat Sigma P l ω := by rfl

/-- Bidirectional distributed TMMSE precoder (`ms.tex:363`, Corollary 1). -/
noncomputable def bidirectionalTMMSEPrecoder (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    EuclideanSpace ℂ (Fin N) :=
  matVec (localMMSEStage H_hat Sigma P l ω * bidirectionalV H_hat Sigma P l ω *
    prefixLeftProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) l.1) (stdBasisVec K k)

theorem bidirectionalTMMSEPrecoder_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    bidirectionalTMMSEPrecoder H_hat Sigma P k l ω =
      matVec (localMMSEStage H_hat Sigma P l ω * bidirectionalV H_hat Sigma P l ω *
        prefixLeftProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) l.1)
        (stdBasisVec K k) := by rfl

theorem bidirectionalPBar_last (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) {l : Fin L} (hl : l.1 + 1 = L) (ω : Ω) :
    bidirectionalPBar H_hat Sigma P l ω = 0 := by
  have hsub : L - 1 - l.1 = 0 := by omega
  rw [bidirectionalPBar_def, hsub]; rfl

theorem bidirectionalPBar_succ (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) {l : Fin L} (hl : l.1 + 1 < L) (ω : Ω) :
    bidirectionalPBar H_hat Sigma P l ω =
      localMMSEProj H_hat Sigma P ⟨l.1 + 1, hl⟩ ω *
        bidirectionalV H_hat Sigma P ⟨l.1 + 1, hl⟩ ω +
      bidirectionalPBar H_hat Sigma P ⟨l.1 + 1, hl⟩ ω *
        bidirectionalVBar H_hat Sigma P ⟨l.1 + 1, hl⟩ ω := by
  let d := L - 1 - (l.1 + 1)
  have hd_eq : L - 1 - l.1 = d + 1 := by omega
  have hd_lt : d + 1 < L := by omega
  have hidx : (⟨L - 1 - d, by omega⟩ : Fin L) = ⟨l.1 + 1, hl⟩ := by ext; simp [d]; omega
  rw [bidirectionalPBar_def, hd_eq]; simp only [bidirectionalPBarAux, hd_lt, ↓reduceDIte]
  rw [hidx]; rfl

private lemma posSemidef_bidirectionalPBarAux (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (ω : Ω) (d : ℕ) (hd : d < L) :
    (bidirectionalPBarAux H_hat Sigma P ω d).PosSemidef ∧
      ((1 : Matrix (Fin K) (Fin K) ℂ) - bidirectionalPBarAux H_hat Sigma P ω d).PosDef := by
  induction d with
  | zero =>
      simp only [bidirectionalPBarAux, sub_zero]; exact ⟨Matrix.PosSemidef.zero, Matrix.PosDef.one⟩
  | succ d ih =>
      obtain ⟨hP0, hP1⟩ := ih (Nat.lt_of_succ_lt hd)
      simp only [bidirectionalPBarAux, hd, ↓reduceDIte]
      simpa only [localMMSEProj_def, localMMSEStage_def, ← Matrix.mul_assoc] using
        unidirectionalStep_nextPi_posSemidef hP0 hP1 (hSigma ⟨L - 1 - d, by omega⟩) hP
          (H_hat ⟨L - 1 - d, by omega⟩ ω)

/-- Pointwise spectral bounds `0 ⪯ P̄_l(ω) ≺ I` everywhere (`ms.tex:364-368`). -/
theorem posSemidef_bidirectionalPBar (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    (bidirectionalPBar H_hat Sigma P l ω).PosSemidef ∧
      ((1 : Matrix (Fin K) (Fin K) ℂ) - bidirectionalPBar H_hat Sigma P l ω).PosDef :=
  posSemidef_bidirectionalPBarAux H_hat hSigma hP ω (L - 1 - l.1) (by omega)

theorem isUnit_one_sub_bidirectionalPBar_mul_proj
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    IsUnit ((1 : Matrix (Fin K) (Fin K) ℂ) -
      bidirectionalPBar H_hat Sigma P l ω * localMMSEProj H_hat Sigma P l ω) := by
  have hP1 := (posSemidef_bidirectionalPBar H_hat hSigma hP l ω).2
  simpa only [localMMSEProj_def, localMMSEStage_def, ← Matrix.mul_assoc] using
    (unidirectionalStep_isUnit hP1 (hSigma l) hP (H_hat l ω)).2

theorem bidirectionalV_add_pbar_mul_vbar (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    bidirectionalV H_hat Sigma P l ω +
      bidirectionalPBar H_hat Sigma P l ω * bidirectionalVBar H_hat Sigma P l ω = 1 :=
  unidirectionalStep_V_add_mul_VBar
    (isUnit_one_sub_bidirectionalPBar_mul_proj H_hat hSigma hP l ω)

theorem bidirectionalPBar_eq_sum_gt (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ l.1 < j.1),
      localMMSEProj H_hat Sigma P j ω * bidirectionalV H_hat Sigma P j ω *
        leftMatrixProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) (l.1 + 1) (j.1 - 1) =
      bidirectionalPBar H_hat Sigma P l ω :=
  backwardRec_eq_sum_gt (fun i ↦ bidirectionalPBar H_hat Sigma P i ω)
    (fun j ↦ localMMSEProj H_hat Sigma P j ω * bidirectionalV H_hat Sigma P j ω)
    (fun i ↦ bidirectionalVBar H_hat Sigma P i ω)
    (fun _ hl' ↦ bidirectionalPBar_last H_hat Sigma P hl' ω)
    (fun _ hl' ↦ bidirectionalPBar_succ H_hat Sigma P hl' ω) l

/-- Pointwise stationarity fixed-point equation satisfied by `bidirectionalTMMSEPrecoder` at
every realization `ω` (`ms.tex:367-369`). -/
theorem bidirectionalTMMSEPrecoder_fixedPoint
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (l : Fin L) (ω : Ω) :
    bidirectionalTMMSEPrecoder H_hat Sigma P k l ω =
      matVec (localMMSEStage H_hat Sigma P l ω)
        (stdBasisVec K k - ∑ j ∈ Finset.univ.erase l,
          matVec (H_hat j ω) (bidirectionalTMMSEPrecoder H_hat Sigma P k j ω)) := by
  obtain ⟨hsplit_set, hdisj⟩ := split_erase_lt_gt l
  have hterm_lt : ∀ j ∈ Finset.univ.filter fun j : Fin L ↦ j.1 < l.1,
      matVec (H_hat j ω) (bidirectionalTMMSEPrecoder H_hat Sigma P k j ω) =
        matVec (localMMSEProj H_hat Sigma P j ω * bidirectionalV H_hat Sigma P j ω *
          prefixLeftProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) j.1)
          (stdBasisVec K k) := fun j _ ↦ by
    rw [bidirectionalTMMSEPrecoder_def, localMMSEProj_def]; simp only [matVec_mul, Matrix.mul_assoc]
  have hterm_gt : ∀ j ∈ Finset.univ.filter fun j : Fin L ↦ l.1 < j.1,
      matVec (H_hat j ω) (bidirectionalTMMSEPrecoder H_hat Sigma P k j ω) =
        matVec (localMMSEProj H_hat Sigma P j ω * bidirectionalV H_hat Sigma P j ω *
          leftMatrixProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) (l.1 + 1) (j.1 - 1) *
          (bidirectionalVBar H_hat Sigma P l ω *
            prefixLeftProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) l.1))
          (stdBasisVec K k) := fun j hj ↦ by
    have hlj : l.1 < j.1 := (Finset.mem_filter.mp hj).2
    rw [bidirectionalTMMSEPrecoder_def, matVec_mul,
      prefixLeftProd_split (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) hlj j.2.le,
      localMMSEProj_def]; simp only [matVec_mul, Matrix.mul_assoc]
  rw [hsplit_set, Finset.sum_union hdisj, Finset.sum_congr rfl hterm_lt,
    Finset.sum_congr rfl hterm_gt,
    show ∑ j ∈ Finset.univ.filter fun j : Fin L ↦ l.1 < j.1,
        matVec (localMMSEProj H_hat Sigma P j ω * bidirectionalV H_hat Sigma P j ω *
          leftMatrixProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) (l.1 + 1) (j.1 - 1) *
          (bidirectionalVBar H_hat Sigma P l ω *
            prefixLeftProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) l.1))
          (stdBasisVec K k) =
      matVec (bidirectionalPBar H_hat Sigma P l ω * (bidirectionalVBar H_hat Sigma P l ω *
        prefixLeftProd (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) l.1))
        (stdBasisVec K k) from by
      rw [← matVec_sum_left, ← Finset.sum_mul, bidirectionalPBar_eq_sum_gt]]
  rw [bidirectionalTMMSEPrecoder_def]
  exact unidirectional_stationarity_eq (localMMSEStage H_hat Sigma P l ω)
    (fun i ↦ localMMSEProj H_hat Sigma P i ω) (fun i ↦ bidirectionalV H_hat Sigma P i ω)
    (fun i ↦ bidirectionalVBar H_hat Sigma P i ω) (fun i ↦ bidirectionalPBar H_hat Sigma P i ω)
    (fun _ ↦ rfl) (fun i ↦ bidirectionalV_add_pbar_mul_vbar H_hat hSigma hP i ω) l k

/-- Block-diagonal error covariance matrix `diag(Σ_0, …, Σ_{L-1}) ∈ ℂ^{LN × LN}`
(`ms.tex:363`). -/
def blockDiagErrorCov (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Sigma p.1 p.2 q.2 else 0

theorem blockDiagErrorCov_def (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    blockDiagErrorCov Sigma =
      Matrix.of fun p q ↦ if p.1 = q.1 then Sigma p.1 p.2 q.2 else 0 := by rfl

@[simp]
theorem blockDiagErrorCov_apply (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (p q : Fin L × Fin N) :
    blockDiagErrorCov Sigma p q = if p.1 = q.1 then Sigma p.1 p.2 q.2 else 0 := by rfl

theorem posSemidef_blockDiagErrorCov {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hSigma : ∀ l, (Sigma l).PosSemidef) : (blockDiagErrorCov Sigma).PosSemidef := by
  have hHerm : (blockDiagErrorCov Sigma).IsHermitian := by
    ext p q; by_cases hpq : p.1 = q.1
    · simpa [hpq] using (hSigma q.1).isHermitian.apply p.2 q.2
    · simp [hpq, Ne.symm hpq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hsum : star x ⬝ᵥ (blockDiagErrorCov Sigma *ᵥ x) =
      ∑ l : Fin L, star (fun n ↦ x (l, n)) ⬝ᵥ (Sigma l *ᵥ (fun n ↦ x (l, n))) := by
    simp only [dotProduct, Matrix.mulVec, blockDiagErrorCov_apply, _root_.Pi.star_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n' _ ↦ by simp [ite_mul]
  rw [hsum]; exact Finset.sum_nonneg fun l _ ↦ (hSigma l).dotProduct_mulVec_nonneg _

/-- Centralized MMSE precoder `(Ĥᴴ Ĥ + blkdiag(Σ) + P⁻¹ I)⁻¹ Ĥᴴ e_k` (`ms.tex:363`). -/
noncomputable def centralizedMMSEPrecoder (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    EuclideanSpace ℂ (Fin N) :=
  unflattenPrecoder
    (matVec ((fullChannelMatrix H_hat ω)ᴴ * fullChannelMatrix H_hat ω +
      blockDiagErrorCov Sigma +
      ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ))⁻¹
      (matVec (fullChannelMatrix H_hat ω)ᴴ (stdBasisVec K k))) l

theorem centralizedMMSEPrecoder_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    centralizedMMSEPrecoder H_hat Sigma P k l ω =
      unflattenPrecoder
        (matVec ((fullChannelMatrix H_hat ω)ᴴ * fullChannelMatrix H_hat ω +
          blockDiagErrorCov Sigma +
          ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ))⁻¹
          (matVec (fullChannelMatrix H_hat ω)ᴴ (stdBasisVec K k))) l := by rfl

private lemma posDef_centralizedGram (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (ω : Ω) :
    ((fullChannelMatrix H_hat ω)ᴴ * fullChannelMatrix H_hat ω + blockDiagErrorCov Sigma +
      ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add
    ((Matrix.posSemidef_conjTranspose_mul_self _).add (posSemidef_blockDiagErrorCov hSigma))
    ((Matrix.PosDef.one).smul (Complex.pos_iff.mpr ⟨inv_pos.mpr hP, rfl⟩))

/-- Pointwise equivalence between the distributed bidirectional TMMSE recursion and centralized
MMSE precoding (`ms.tex:362-366`, Corollary 1). -/
theorem bidirectionalTMMSEPrecoder_eq_centralizedMMSE
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (l : Fin L) (ω : Ω) :
    bidirectionalTMMSEPrecoder H_hat Sigma P k l ω =
      centralizedMMSEPrecoder H_hat Sigma P k l ω := by
  let G := (fullChannelMatrix H_hat ω)ᴴ * fullChannelMatrix H_hat ω + blockDiagErrorCov Sigma +
    ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ)
  have hG : G.PosDef := posDef_centralizedGram H_hat hSigma hP ω
  let t : Fin L → EuclideanSpace ℂ (Fin N) := fun j ↦ bidirectionalTMMSEPrecoder H_hat Sigma P k j ω
  let rhs := matVec (fullChannelMatrix H_hat ω)ᴴ (stdBasisVec K k)
  have hsys : matVec G (flattenPrecoder t) = rhs := by
    ext ⟨j, n⟩
    let Qj := (H_hat j ω)ᴴ * H_hat j ω + Sigma j +
      ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    have hQj : Qj.PosDef := posDef_regGram (H_hat j ω) (hSigma j) (inv_pos.mpr hP)
    have hQeq := congrArg (matVec Qj) (bidirectionalTMMSEPrecoder_fixedPoint H_hat hSigma hP k j ω)
    rw [localMMSEStage_def, matVec_mul, ← matVec_mul Qj,
      Matrix.mul_nonsing_inv Qj ((Matrix.isUnit_iff_isUnit_det _).mp hQj.isUnit), matVec_one,
      matVec_sub] at hQeq
    have hbd_apply : matVec (blockDiagErrorCov Sigma) (flattenPrecoder t) (j, n) =
        matVec (Sigma j) (t j) n := by
      simp only [matVec_apply, blockDiagErrorCov_apply, Fintype.sum_prod_type,
        flattenPrecoder_apply, ite_mul, zero_mul]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Ne.symm hij]) (by simp)]; simp
    have hid_apply : matVec (((P⁻¹ : ℝ) : ℂ) •
          (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ)) (flattenPrecoder t) (j, n) =
        matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) (t j) n := by
      simp only [matVec_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fintype.sum_prod_type, flattenPrecoder_apply, Prod.ext_iff, ite_and]
      simp
    have htarget := congrFun (congrArg WithLp.ofLp hQeq) n
    rw [show matVec G (flattenPrecoder t) =
        matVec (fullChannelMatrix H_hat ω)ᴴ (∑ i : Fin L, matVec (H_hat i ω) (t i)) +
        matVec (blockDiagErrorCov Sigma) (flattenPrecoder t) +
        matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L × Fin N) (Fin L × Fin N) ℂ))
          (flattenPrecoder t) from by
      simp only [G, matVec_add_left, matVec_mul, matVec_fullChannelMatrix_flattenPrecoder]]
    simp only [WithLp.ofLp_add, Pi.add_apply, matVec_fullChannelMatrix_conjTranspose,
      flattenPrecoder_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), matVec_add,
      hbd_apply, hid_apply]
    have hQj_apply : matVec Qj (t j) n = matVec (H_hat j ω)ᴴ (matVec (H_hat j ω) (t j)) n +
        matVec (Sigma j) (t j) n +
        matVec (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) (t j) n := by
      simp only [Qj, matVec_add_left, WithLp.ofLp_add, Pi.add_apply, matVec_mul]
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at htarget
    rw [show rhs (j, n) = matVec (H_hat j ω)ᴴ (stdBasisVec K k) n from by
      simp only [rhs, matVec_fullChannelMatrix_conjTranspose, flattenPrecoder_apply]]
    linear_combination htarget - hQj_apply
  have hsol := congrArg (matVec G⁻¹) hsys
  rw [← matVec_mul, Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit),
    matVec_one] at hsol
  change t l = unflattenPrecoder (matVec G⁻¹ rhs) l
  rw [← hsol, unflattenPrecoder_flattenPrecoder]

/-- Uniform pointwise norm bound `‖t_bidir l ω‖ ≤ √P / 2` (`ms.tex:363`). -/
theorem norm_bidirectionalTMMSEPrecoder_le (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (l : Fin L) (ω : Ω) :
    ‖bidirectionalTMMSEPrecoder H_hat Sigma P k l ω‖ ≤ Real.sqrt P / 2 := by
  have hsum := pointwiseCentralized_norm_sq_le (fun j ↦ H_hat j ω) Sigma hSigma (inv_pos.mpr hP)
    (stdBasisVec K k) (fun j ↦ bidirectionalTMMSEPrecoder H_hat Sigma P k j ω)
    (fun j ↦ by
      simpa only [localMMSEStage_def, matVec_mul] using
        bidirectionalTMMSEPrecoder_fixedPoint H_hat hSigma hP k j ω)
  have hsq : ‖bidirectionalTMMSEPrecoder H_hat Sigma P k l ω‖ ^ 2 ≤ (Real.sqrt P / 2) ^ 2 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖bidirectionalTMMSEPrecoder H_hat Sigma P k j ω‖)
      (Finset.mem_univ l)).trans (hsum.trans_eq (by
        rw [norm_stdBasisVec, one_pow, mul_one, div_pow, Real.sq_sqrt hP.le]; field_simp; ring))
  exact le_of_sq_le_sq hsq (div_nonneg (Real.sqrt_nonneg _) zero_le_two)

/-- Uniform pointwise norm bound `‖t_cent l ω‖ ≤ √P / 2` for centralized MMSE precoding. -/
theorem norm_centralizedMMSEPrecoder_le (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (l : Fin L) (ω : Ω) :
    ‖centralizedMMSEPrecoder H_hat Sigma P k l ω‖ ≤ Real.sqrt P / 2 := by
  rw [← bidirectionalTMMSEPrecoder_eq_centralizedMMSE H_hat hSigma hP k l ω]
  exact norm_bidirectionalTMMSEPrecoder_le H_hat hSigma hP k l ω

theorem measurable_bidirectionalPBar_comap
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l m : Fin L) :
    Measurable[infoSubfield (fullCSIT H_hat m)] (bidirectionalPBar H_hat Sigma P l) := by
  suffices h : ∀ d : ℕ, Measurable[infoSubfield (fullCSIT H_hat m)]
      (fun ω ↦ bidirectionalPBarAux H_hat Sigma P ω d) from h (L - 1 - l.1)
  intro d; induction d with
  | zero => exact measurable_const
  | succ d ih =>
      by_cases hd : d + 1 < L
      · simp only [bidirectionalPBarAux, hd, ↓reduceDIte]
        have hPidx := (measurable_localMMSEProj_comap H_hat Sigma P ⟨L - 1 - d, by omega⟩).mono
          (infoSubfield_le_fullCSIT H_hat ⟨L - 1 - d, by omega⟩ m) le_rfl
        have hV := measurable_step_V ih hPidx
        exact measurable_matrix_add (measurable_matrix_mul hPidx hV)
          (measurable_matrix_mul ih (measurable_matrix_sub measurable_const
            (measurable_matrix_mul hPidx hV)))
      · simp only [bidirectionalPBarAux, hd, ↓reduceDIte]; exact measurable_const

theorem measurable_bidirectionalV_comap
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l m : Fin L) :
    Measurable[infoSubfield (fullCSIT H_hat m)] (bidirectionalV H_hat Sigma P l) :=
  measurable_step_V (measurable_bidirectionalPBar_comap H_hat Sigma P l m)
    ((measurable_localMMSEProj_comap H_hat Sigma P l).mono
      (infoSubfield_le_fullCSIT H_hat l m) le_rfl)

theorem measurable_bidirectionalVBar_comap
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l m : Fin L) :
    Measurable[infoSubfield (fullCSIT H_hat m)] (bidirectionalVBar H_hat Sigma P l) :=
  measurable_matrix_sub measurable_const (measurable_matrix_mul
    ((measurable_localMMSEProj_comap H_hat Sigma P l).mono
      (infoSubfield_le_fullCSIT H_hat l m) le_rfl)
    (measurable_bidirectionalV_comap H_hat Sigma P l m))

theorem measurable_bidirectionalTMMSEPrecoder_comap
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (k : Fin K) (l m : Fin L) :
    StronglyMeasurable[infoSubfield (fullCSIT H_hat m)]
      (bidirectionalTMMSEPrecoder H_hat Sigma P k l) :=
  stronglyMeasurable_matVec (measurable_matrix_mul (measurable_matrix_mul
    ((measurable_localMMSEStage_comap H_hat Sigma P l).mono
      (infoSubfield_le_fullCSIT H_hat l m) le_rfl)
    (measurable_bidirectionalV_comap H_hat Sigma P l m))
    (measurable_prefixLeftProd_of (fun i ↦ measurable_bidirectionalVBar_comap H_hat Sigma P i m)
      l.1)) stronglyMeasurable_const

/-- **Corollary 1** (`ms.tex:362-370`):
Under full CSIT sharing `S_l = (Ĥ_0, …, Ĥ_{L-1})`, `bidirectionalTMMSEPrecoder` is the
almost-surely unique optimal TMMSE precoder and coincides everywhere with centralized MMSE
precoding `centralizedMMSEPrecoder`. -/
theorem bidirectional_TMMSE_isTeamOptimal [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (k : Fin K) :
    let t_star := bidirectionalTMMSEPrecoder H_hat Sigma P k
    IsTeamPrecoder μ (fullCSIT H_hat) t_star ∧
      HasBlockGramL2 μ H t_star ∧
      IsStationaryLinear μ (fullCSIT H_hat) H P k t_star ∧
      IsTeamOptimal μ (fullCSIT H_hat) (unitWeights K) H P k t_star ∧
      (∀ t, IsTeamOptimal μ (fullCSIT H_hat) (unitWeights K) H P k t →
        ∀ l, t l =ᵐ[μ] t_star l) ∧
      (∀ l ω, t_star l ω = centralizedMMSEPrecoder H_hat Sigma P k l ω) := by
  intro t_star
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  have hH := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.1
  have hSigma := posSemidef_sigma_of_hasLocalEstimationError hest
  have hS := measurable_fullCSIT hH_hat
  have hbd : ∀ l, ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖t_star l ω‖ ≤ B := fun l ↦
    ⟨Real.sqrt P / 2, Eventually.of_forall fun ω ↦
      norm_bidirectionalTMMSEPrecoder_le H_hat hSigma hP k l ω⟩
  have htp : IsTeamPrecoder μ (fullCSIT H_hat) t_star := by
    rw [isTeamPrecoder_iff]; intro l; rw [isLocalPrecoder_iff]
    have hsm := measurable_bidirectionalTMMSEPrecoder_comap H_hat Sigma P k l l
    obtain ⟨B, hBl⟩ := hbd l
    exact ⟨hsm, MemLp.of_bound (hsm.mono (infoSubfield_le (hS l))).aestronglyMeasurable B hBl⟩
  have hL2 := hasBlockGramL2_of_uniform_bound hS hQ htp hbd
  have hfin := hasFiniteMSE_of_hasBlockGramL2 hS hH hP k htp hL2
  have hstat : IsStationaryLinear μ (fullCSIT H_hat) H P k t_star := by
    rw [stationarity_imperfect_iff hest hS (hasMarkovCSITSharing_fullCSIT hest) hQ hP k htp hfin]
    intro l
    have hce_j : ∀ j ∈ Finset.univ.erase l,
        μ[fun ω' ↦ matVec (H_hat j ω') (t_star j ω') | infoSubfield (fullCSIT H_hat l)] =ᵐ[μ]
          fun ω ↦ matVec (H_hat j ω) (t_star j ω) := fun j _ ↦
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (infoSubfield_le (hS l))
        (stronglyMeasurable_matVec ((measurable_of_infoSubfield (H_hat j)).mono
          (infoSubfield_le_fullCSIT H_hat j l) le_rfl)
          (measurable_bidirectionalTMMSEPrecoder_comap H_hat Sigma P k j l))
        (integrable_matVec_Hhat_of_bound hest hQ hP ((tp_sm htp j).mono (infoSubfield_le (hS j)))
          (norm_bidirectionalTMMSEPrecoder_le H_hat hSigma hP k j) j))
    filter_upwards [ae_ball_of_forall_ae hce_j] with ω hω
    rw [Finset.sum_congr rfl hω]
    exact bidirectionalTMMSEPrecoder_fixedPoint H_hat hSigma hP k l ω
  have hopt := isTeamOptimal_of_isStationaryLinear hS hQ hP hstat hL2
  exact ⟨htp, hL2, hstat, hopt, fun t ht l ↦ ae_eq_of_isTeamOptimal hS hH hP ht hopt l,
    fun l ω ↦ bidirectionalTMMSEPrecoder_eq_centralizedMMSE H_hat hSigma hP k l ω⟩

end Corollary1Bidirectional

/-! ### 2. Joint Non-Vacuity Witness on a Genuine Complex Gaussian Channel -/

section NonVacuity

private abbrev StripeΩ := Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ)

private lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  change MemLp (f * g) 2 μ
  rw [memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  have hsq : ∀ {h : Ω → ℂ}, MemLp h 4 μ → MemLp (fun ω ↦ ‖h ω‖ ^ 2) 2 μ := fun {h} hh ↦ by
    change MemLp ((fun ω ↦ ‖h ω‖) ^ 2) 2 μ
    rw [memLp_two_iff_integrable_sq_norm (hh.aestronglyMeasurable.norm.pow 2)]
    simpa [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul] using
      hh.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  exact ((hsq hf).integrable_mul (hsq hg)).congr (Eventually.of_forall fun ω ↦ by simp [mul_pow])

/-- Joint non-vacuity of Theorem 5 (`teamMMSE_unidirectional_isTeamOptimal`) and Corollary 1
(`bidirectional_TMMSE_isTeamOptimal`) on a genuine `L = 2, K = 2, N = 1` proper complex Gaussian
fading channel with non-zero estimation error covariance `Σ_l = 2 I` and non-zero channel
estimates. -/
theorem radioStripe_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (H H_hat : Fin 2 → Ω → Matrix (Fin 2) (Fin 1) ℂ)
      (hH_hat : ∀ l, Measurable (H_hat l)) (Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (P : ℝ),
      0 < P ∧ (∀ l, Sigma l ≠ 0) ∧ (∀ l, ∃ ω, H_hat l ω ≠ 0) ∧
        HasLocalEstimationError μ H H_hat Sigma ∧ HasFiniteGramSecondMoment μ H P ∧
        HasMarkovCSITSharing μ H H_hat (unidirectionalCSIT H_hat) hH_hat
          (measurable_unidirectionalCSIT hH_hat) ∧
        HasMarkovCSITSharing μ H H_hat (fullCSIT H_hat) hH_hat (measurable_fullCSIT hH_hat) ∧
        (∀ k, IsTeamOptimal μ (unidirectionalCSIT H_hat) (unitWeights 2) H P k
          (unidirectionalTMMSEPrecoder μ H_hat Sigma P k)) ∧
        (∀ k, IsTeamOptimal μ (fullCSIT H_hat) (unitWeights 2) H P k
          (bidirectionalTMMSEPrecoder H_hat Sigma P k)) ∧
        (∀ k l ω, bidirectionalTMMSEPrecoder H_hat Sigma P k l ω =
          centralizedMMSEPrecoder H_hat Sigma P k l ω) := by
  let ν : Measure (Fin 2 → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let μ : Measure StripeΩ := Measure.pi fun _ : Fin 2 ↦ ν.prod ν
  let H_hat : Fin 2 → StripeΩ → Matrix (Fin 2) (Fin 1) ℂ := fun l ω k _ ↦ (ω l).1 k
  let E : Fin 2 → StripeΩ → Matrix (Fin 2) (Fin 1) ℂ := fun l ω k _ ↦ (ω l).2 k
  let H : Fin 2 → StripeΩ → Matrix (Fin 2) (Fin 1) ℂ := fun l ω ↦ H_hat l ω + E l ω
  let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
    fun l ↦ matrixExpectation μ (fun ω ↦ (E l ω)ᴴ * E l ω)
  have hE_eq : ∀ l, localEstError H H_hat l = E l := fun l ↦ by ext ω k n; simp [H]
  have hH_hat_meas : ∀ l, Measurable (H_hat l) := fun l ↦ Matrix.measurable_iff.mpr fun k _ ↦
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply l))
  have hE_meas : ∀ l, Measurable (E l) := fun l ↦ Matrix.measurable_iff.mpr fun k _ ↦
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply l))
  have hH_meas : ∀ l, Measurable (H l) := fun l ↦ measurable_matrix_add (hH_hat_meas l) (hE_meas l)
  have hmp_fst : ∀ l, MeasurePreserving (fun ω : StripeΩ ↦ (ω l).1) μ ν := fun l ↦
    measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin 2 ↦ ν.prod ν) l)
  have hmp_snd : ∀ l, MeasurePreserving (fun ω : StripeΩ ↦ (ω l).2) μ ν := fun l ↦
    measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin 2 ↦ ν.prod ν) l)
  have hSigma_ne : ∀ l, Sigma l ≠ 0 := fun l h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    have hint_k : ∀ k : Fin 2, Integrable (fun z : Fin 2 → ℂ ↦ star (z k) * z k) ν := fun k ↦
      ((memLp_apply_properComplexGaussianMeasure 0 1 k 2 (by simp)).star).integrable_mul
        (memLp_apply_properComplexGaussianMeasure 0 1 k 2 (by simp))
    have heval_k : ∀ k : Fin 2, ∫ z : Fin 2 → ℂ, star (z k) * z k ∂ν = 1 := fun k ↦ by
      simpa [mul_comm] using integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
        (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).posSemidef k k
    have hval : Sigma l 0 0 = 2 := by
      simp only [Sigma, matrixExpectation_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      dsimp only [E]
      have hm_sum : Measurable (fun z : Fin 2 → ℂ ↦ ∑ k : Fin 2, star (z k) * z k) :=
        Finset.measurable_sum _ fun k _ ↦
          (Complex.continuous_conj.measurable.comp (measurable_pi_apply k)).mul
            (measurable_pi_apply k)
      rw [show ∫ ω : StripeΩ, ∑ k : Fin 2, star ((ω l).2 k) * (ω l).2 k ∂μ =
          ∫ z : Fin 2 → ℂ, ∑ k : Fin 2, star (z k) * z k ∂ν from by
        rw [← (hmp_snd l).map_eq, integral_map (hmp_snd l).measurable.aemeasurable
          hm_sum.aestronglyMeasurable],
        integral_finsetSum _ fun k _ ↦ hint_k k, Fin.sum_univ_two, heval_k 0, heval_k 1]
      norm_num
    rw [hval, Matrix.zero_apply] at h00; norm_num at h00
  have hest : HasLocalEstimationError μ H H_hat Sigma := by
    rw [hasLocalEstimationError_def]
    refine ⟨hH_hat_meas, hH_meas, fun l ↦ ?_, fun l ↦ ?_, fun l k _ ↦ ?_, fun l ↦ ?_, ?_⟩
    · rw [hE_eq l]
      have hind_p : IndepFun (fun ω : StripeΩ ↦ (ω l).1) (fun ω ↦ (ω l).2) μ := by
        rw [indepFun_iff_map_prod_eq_prod_map_map (hmp_fst l).measurable.aemeasurable
          (hmp_snd l).measurable.aemeasurable]
        exact (measurePreserving_eval (fun _ : Fin 2 ↦ ν.prod ν) l).map_eq.trans
          (by rw [(hmp_fst l).map_eq, (hmp_snd l).map_eq])
      exact hind_p.comp (Matrix.measurable_iff.mpr fun k _ ↦ measurable_pi_apply k)
        (Matrix.measurable_iff.mpr fun k _ ↦ measurable_pi_apply k)
    · rw [hE_eq l]; ext k _; rw [matrixExpectation_apply]; simp only [Matrix.zero_apply, E]
      rw [show ∫ ω : StripeΩ, (ω l).2 k ∂μ = ∫ z : Fin 2 → ℂ, z k ∂ν from by
        rw [← (hmp_snd l).map_eq, integral_map (hmp_snd l).measurable.aemeasurable
          (measurable_pi_apply k).aestronglyMeasurable],
        ← eval_integral (fun i ↦ (memLp_apply_properComplexGaussianMeasure 0 1 i 1
          (by simp)).integrable le_rfl) k]
      exact congrFun (integral_id_properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)) k
    · rw [hE_eq l]
      exact (memLp_apply_properComplexGaussianMeasure 0 1 k 2 (by simp)).comp_measurePreserving
        (hmp_snd l)
    · simp only [hE_eq l, Sigma]
    · have hpi : iIndepFun (fun l (ω : StripeΩ) ↦ ω l) μ := iIndepFun_pi fun _ ↦ aemeasurable_id
      rw [show (fun l ω ↦ (H_hat l ω, localEstError H H_hat l ω)) =
          fun l ω ↦ (Matrix.of (fun k (_ : Fin 1) ↦ (ω l).1 k),
            Matrix.of (fun k (_ : Fin 1) ↦ (ω l).2 k)) from by ext l ω : 2; rw [hE_eq l]; rfl]
      exact hpi.comp _ fun _ ↦ (Matrix.measurable_iff.mpr fun k _ ↦
        (measurable_pi_apply k).comp measurable_fst).prodMk
        (Matrix.measurable_iff.mpr fun k _ ↦ (measurable_pi_apply k).comp measurable_snd)
  have hQ : HasFiniteGramSecondMoment μ H 1 := by
    rw [hasFiniteGramSecondMoment_def]; refine ⟨hH_meas, ?_⟩
    have hH_l4 : ∀ l k n, MemLp (fun ω ↦ H l ω k n) 4 μ := fun l k _ ↦
      ((memLp_apply_properComplexGaussianMeasure 0 1 k 4 (by simp)).comp_measurePreserving
        (hmp_fst l)).add ((memLp_apply_properComplexGaussianMeasure 0 1 k 4
        (by simp)).comp_measurePreserving (hmp_snd l))
    have hM_meas := measurable_fullGramMatrix H hH_meas 1
    rw [lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable (by
        simp only [frobeniusNormSq_def]
        exact (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
          (hM_meas.eval_matrix.norm).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ frobeniusNormSq_nonneg _)]
    simp only [frobeniusNormSq_def]
    refine integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ MemLp.integrable_sq ?_
    have hprod : MemLp (fun ω ↦ ((H p.1 ω)ᴴ * H q.1 ω) p.2 q.2) 2 μ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact memLp_finsetSum _ fun k _ ↦
        memLp_two_mul_of_memLp_four (hH_l4 p.1 k p.2).star (hH_l4 q.1 k q.2)
    by_cases hpq : p.1 = q.1
    · refine ((hprod.add (memLp_const
          ((((1⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) p.2 q.2))).norm).ae_eq
        (Eventually.of_forall fun ω ↦ (congrArg norm ?_).symm)
      rw [fullGramMatrix_apply, hpq, gramBlock_diag]; simp
    · refine hprod.norm.ae_eq (Eventually.of_forall fun ω ↦ (congrArg norm ?_).symm)
      rw [fullGramMatrix_apply, gramBlock_offDiag _ _ hpq]
  have : StandardBorelSpace (Fin 2 → ℂ) := inferInstance
  have : StandardBorelSpace ((Fin 2 → ℂ) × (Fin 2 → ℂ)) := StandardBorelSpace.prod
  have : StandardBorelSpace StripeΩ := StandardBorelSpace.pi_countable
  exact ⟨StripeΩ, inferInstance, inferInstance, μ, inferInstance, H, H_hat, hH_hat_meas,
    Sigma, 1, zero_lt_one, hSigma_ne,
    fun l ↦ ⟨fun _ ↦ (fun _ ↦ 1, fun _ ↦ 0), fun h0 ↦ by
      have := congrFun (congrFun h0 0) 0; simp [H_hat] at this⟩,
    hest, hQ, hasMarkovCSITSharing_unidirectionalCSIT hest, hasMarkovCSITSharing_fullCSIT hest,
    fun k ↦ (teamMMSE_unidirectional_isTeamOptimal hest hQ zero_lt_one k).2.2.2.1,
    fun k ↦ (bidirectional_TMMSE_isTeamOptimal hest hQ zero_lt_one k).2.2.2.1,
    fun k l ω ↦ (bidirectional_TMMSE_isTeamOptimal hest hQ zero_lt_one k).2.2.2.2.2 l ω⟩

end NonVacuity

end Papers.arxiv_2104_15027
