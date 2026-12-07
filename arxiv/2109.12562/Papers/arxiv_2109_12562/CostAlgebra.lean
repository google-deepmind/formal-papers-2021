module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.PlantDefs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# AoI State Transitions, Cost Covariance Algebra, and Literal Formula Disproofs

AoI states, literal vs. repaired transitions, Proposition 1–2 covariance algebra (`repairedDotE`,
`repairedDotF`, `repairedVHat`), and literal counterexamples (`arXiv:2109.12562v5`,
Sections IV-A–IV-B, Eqs. (17)–(23)) under standard Lean axioms.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### AoI state vectors, extension shifts, and index differences -/

/-- Length-`(2v + 2)` AoI state `(\tau^0, ..., \tau^v, \eta^0, ..., \eta^v)` (Eq. (19)). -/
@[ext] structure AoiState (v : ℕ) where
  /-- Sensor-to-controller AoI tuple $(\tau^0, \dots, \tau^v)$. -/
  tau : Fin (v + 1) → ℕ
  /-- Controller-to-actuator AoI tuple $(\eta^0, \dots, \eta^v)$. -/
  eta : Fin (v + 1) → ℕ
  deriving DecidableEq

/-- Extended `(2v + 4)` AoI state carrying `(\tau^{v+1}, \eta^{v+1})` for pre-decision shifts. -/
@[ext] structure ExtendedAoiState (v : ℕ) where
  /-- Extended sensor-to-controller AoI tuple $(\tau^0, \dots, \tau^{v+1})$. -/
  tau : Fin (v + 2) → ℕ
  /-- Extended controller-to-actuator AoI tuple $(\eta^0, \dots, \eta^{v+1})$. -/
  eta : Fin (v + 2) → ℕ
  deriving DecidableEq

section AoiBasics
variable {v : ℕ}

namespace ExtendedAoiState
/-- Truncate an `ExtendedAoiState v` to its first `v + 1` sensor and actuator age entries. -/
def toAoiState (s : ExtendedAoiState v) : AoiState v :=
  ⟨fun j ↦ s.tau j.castSucc, fun j ↦ s.eta j.castSucc⟩
lemma toAoiState_def (s : ExtendedAoiState v) : s.toAoiState =
    ⟨fun j ↦ s.tau j.castSucc, fun j ↦ s.eta j.castSucc⟩ := by rfl
@[simp, grind =] lemma toAoiState_tau (s : ExtendedAoiState v) (j : Fin (v + 1)) :
    s.toAoiState.tau j = s.tau j.castSucc := by rw [toAoiState_def]
@[simp, grind =] lemma toAoiState_eta (s : ExtendedAoiState v) (j : Fin (v + 1)) :
    s.toAoiState.eta j = s.eta j.castSucc := by rw [toAoiState_def]
end ExtendedAoiState

/-- Shift an extended pre-decision AoI state by one downlink reception (`j ↦ j + 1`). -/
def shiftPreState (s : ExtendedAoiState v) : AoiState v :=
  ⟨fun j ↦ s.tau j.succ, fun j ↦ s.eta j.succ⟩
lemma shiftPreState_def (s : ExtendedAoiState v) : shiftPreState s =
    ⟨fun j ↦ s.tau j.succ, fun j ↦ s.eta j.succ⟩ := by rfl
@[simp, grind =] lemma shiftPreState_tau (s : ExtendedAoiState v) (j : Fin (v + 1)) :
    (shiftPreState s).tau j = s.tau j.succ := by rw [shiftPreState_def]
@[simp, grind =] lemma shiftPreState_eta (s : ExtendedAoiState v) (j : Fin (v + 1)) :
    (shiftPreState s).eta j = s.eta j.succ := by rw [shiftPreState_def]

namespace AoiState
/-- Totalized natural-number indexing into `s.tau`, returning `0` out of bounds. -/
def tauAt (s : AoiState v) (m : ℕ) : ℕ := if hm : m < v + 1 then s.tau ⟨m, hm⟩ else 0
/-- Totalized natural-number indexing into `s.eta`, returning `0` out of bounds. -/
def etaAt (s : AoiState v) (m : ℕ) : ℕ := if hm : m < v + 1 then s.eta ⟨m, hm⟩ else 0
lemma tauAt_def (s : AoiState v) (m : ℕ) :
    s.tauAt m = if hm : m < v + 1 then s.tau ⟨m, hm⟩ else 0 := by unfold tauAt; rfl
lemma etaAt_def (s : AoiState v) (m : ℕ) :
    s.etaAt m = if hm : m < v + 1 then s.eta ⟨m, hm⟩ else 0 := by unfold etaAt; rfl
@[simp, grind =] lemma tauAt_of_lt (s : AoiState v) {m : ℕ} (hm : m < v + 1) :
    s.tauAt m = s.tau ⟨m, hm⟩ := by unfold tauAt; split_ifs; rfl
@[simp, grind =] lemma etaAt_of_lt (s : AoiState v) {m : ℕ} (hm : m < v + 1) :
    s.etaAt m = s.eta ⟨m, hm⟩ := by unfold etaAt; split_ifs; rfl
@[simp, grind =] lemma tauAt_coe (s : AoiState v) (j : Fin (v + 1)) :
    s.tauAt j = s.tau j := by rw [tauAt_of_lt s j.isLt, Fin.eta]
@[simp, grind =] lemma etaAt_coe (s : AoiState v) (j : Fin (v + 1)) :
    s.etaAt j = s.eta j := by rw [etaAt_of_lt s j.isLt, Fin.eta]
end AoiState

/-- Partial sum $\sum_{m=a}^{b-1} \eta^m$ over an `AoiState`. -/
def etaSum (s : AoiState v) (a b : ℕ) : ℕ := ∑ m ∈ Finset.Ico a b, s.etaAt m
lemma etaSum_def (s : AoiState v) (a b : ℕ) :
    etaSum s a b = ∑ m ∈ Finset.Ico a b, s.etaAt m := by unfold etaSum; rfl
@[simp, grind =] lemma etaSum_self (s : AoiState v) (a : ℕ) :
    etaSum s a a = 0 := by rw [etaSum_def, Finset.Ico_self, Finset.sum_empty]

/-- Sensor-packet gap $\Delta(i, j) = \sum_{n=i}^{j-1} \eta^n + \tau^j - \tau^i$
(Proposition 1, `Manuscript.tex:571–573`). -/
def deltaIdx (s : AoiState v) (i j : ℕ) : ℕ := etaSum s i j + s.tauAt j - s.tauAt i
lemma deltaIdx_def (s : AoiState v) (i j : ℕ) :
    deltaIdx s i j = etaSum s i j + s.tauAt j - s.tauAt i := by rfl
@[simp, grind =] lemma deltaIdx_self (s : AoiState v) (i : ℕ) :
    deltaIdx s i i = 0 := by rw [deltaIdx_def, etaSum_self, zero_add, Nat.sub_self]
lemma deltaIdx_apply (s : AoiState v) {i j : ℕ} (_hij : i ≤ j) (hj : j ≤ v) : deltaIdx s i j =
    (∑ m ∈ Finset.Ico i j, s.etaAt m) + s.tau ⟨j, by omega⟩ - s.tau ⟨i, by omega⟩ := by
  rw [deltaIdx_def, etaSum_def, s.tauAt_of_lt (by omega), s.tauAt_of_lt (by omega)]

/-! ### Literal compiled vs. repaired pre-decision AoI transition rules -/

/-- Literal update of `\tau_{k+1}^j` (Eq. (17)) from `(\beta_k, \gamma_{k+1})`. -/
def paperTauUpdate (tau : Fin (v + 1) → ℕ) (βCur γNext : Bool) : Fin (v + 1) → ℕ :=
  Fin.cases (if βCur then 1 else tau 0 + 1) (fun j ↦ if γNext then tau j.castSucc else tau j.succ)
lemma paperTauUpdate_def (tau : Fin (v + 1) → ℕ) (βCur γNext : Bool) :
    paperTauUpdate tau βCur γNext = Fin.cases (if βCur then 1 else tau 0 + 1)
      (fun j ↦ if γNext then tau j.castSucc else tau j.succ) := by unfold paperTauUpdate; rfl
@[simp, grind =] lemma paperTauUpdate_zero (tau : Fin (v + 1) → ℕ) (βCur γNext : Bool) :
    paperTauUpdate tau βCur γNext 0 = if βCur then 1 else tau 0 + 1 := by simp [paperTauUpdate]
@[simp, grind =] lemma paperTauUpdate_succ (tau : Fin (v + 1) → ℕ) (b g : Bool) (j : Fin v) :
    paperTauUpdate tau b g j.succ = if g then tau j.castSucc else tau j.succ := by
  simp [paperTauUpdate]

/-- Literal compiled update of `\eta_k^j` (Eq. (18)) using `\gamma_k`. -/
def paperEtaUpdate (eta : Fin (v + 1) → ℕ) (γCur : Bool) : Fin (v + 1) → ℕ :=
  Fin.cases (if γCur then 1 else eta 0 + 1) (fun j ↦ if γCur then eta j.castSucc else eta j.succ)
lemma paperEtaUpdate_def (eta : Fin (v + 1) → ℕ) (γCur : Bool) : paperEtaUpdate eta γCur =
    Fin.cases (if γCur then 1 else eta 0 + 1)
      (fun j ↦ if γCur then eta j.castSucc else eta j.succ) := by unfold paperEtaUpdate; rfl
@[simp, grind =] lemma paperEtaUpdate_zero (eta : Fin (v + 1) → ℕ) (γCur : Bool) :
    paperEtaUpdate eta γCur 0 = if γCur then 1 else eta 0 + 1 := by simp [paperEtaUpdate]
@[simp, grind =] lemma paperEtaUpdate_succ (eta : Fin (v + 1) → ℕ) (γCur : Bool) (j : Fin v) :
    paperEtaUpdate eta γCur j.succ = if γCur then eta j.castSucc else eta j.succ := by
  simp [paperEtaUpdate]

/-- One-step literal AoI state transition `s_k ↦ s_{k+1}` using `(\beta_k, \gamma_{k+1})`. -/
def paperStateStep (s : AoiState v) (βCur γNext : Bool) : AoiState v :=
  ⟨paperTauUpdate s.tau βCur γNext, paperEtaUpdate s.eta γNext⟩
lemma paperStateStep_def (s : AoiState v) (b g : Bool) : paperStateStep s b g =
    ⟨paperTauUpdate s.tau b g, paperEtaUpdate s.eta g⟩ := by rfl
@[simp, grind =] lemma paperStateStep_tau (s : AoiState v) (b g : Bool) :
    (paperStateStep s b g).tau = paperTauUpdate s.tau b g := by rw [paperStateStep_def]
@[simp, grind =] lemma paperStateStep_eta (s : AoiState v) (b g : Bool) :
    (paperStateStep s b g).eta = paperEtaUpdate s.eta g := by rw [paperStateStep_def]

/-- Trajectory of `paperStateStep` along schedules `β, γ : ℕ → Bool`. -/
def paperStateTraj (s₀ : AoiState v) (β γ : ℕ → Bool) : ℕ → AoiState v
  | 0 => s₀ | k + 1 => paperStateStep (paperStateTraj s₀ β γ k) (β k) (γ (k + 1))
@[simp, grind =] lemma paperStateTraj_zero (s₀ : AoiState v) (β γ : ℕ → Bool) :
    paperStateTraj s₀ β γ 0 = s₀ := by unfold paperStateTraj; rfl
@[simp, grind =] lemma paperStateTraj_succ (s : AoiState v) (β γ : ℕ → Bool) (k : ℕ) :
    paperStateTraj s β γ (k + 1) = paperStateStep (paperStateTraj s β γ k) (β k) (γ (k + 1)) := by
  conv_lhs => unfold paperStateTraj

/-- Repaired pre-decision update of `\tau_{k+1}^j` at `k ↦ k + 1` using `(\beta_k, \gamma_k)`. -/
def preTauUpdate (tau : Fin (v + 1) → ℕ) (β γ : Bool) : Fin (v + 1) → ℕ :=
  Fin.cases (if β then 1 else tau 0 + 1) (fun j ↦ if γ then tau j.castSucc else tau j.succ)
lemma preTauUpdate_def (tau : Fin (v + 1) → ℕ) (β γ : Bool) : preTauUpdate tau β γ =
    Fin.cases (if β then 1 else tau 0 + 1)
      (fun j ↦ if γ then tau j.castSucc else tau j.succ) := by unfold preTauUpdate; rfl
@[simp, grind =] lemma preTauUpdate_zero (tau : Fin (v + 1) → ℕ) (β γ : Bool) :
    preTauUpdate tau β γ 0 = if β then 1 else tau 0 + 1 := by simp [preTauUpdate]
@[simp, grind =] lemma preTauUpdate_succ (tau : Fin (v + 1) → ℕ) (β γ : Bool) (j : Fin v) :
    preTauUpdate tau β γ j.succ = if γ then tau j.castSucc else tau j.succ := by
  simp [preTauUpdate]

/-- Repaired pre-decision update of `\eta_{k+1}^j` at `k ↦ k + 1` using `\gamma_k`. -/
def preEtaUpdate (eta : Fin (v + 1) → ℕ) (γ : Bool) : Fin (v + 1) → ℕ :=
  Fin.cases (if γ then 1 else eta 0 + 1) (fun j ↦ if γ then eta j.castSucc else eta j.succ)
lemma preEtaUpdate_def (eta : Fin (v + 1) → ℕ) (γ : Bool) : preEtaUpdate eta γ =
    Fin.cases (if γ then 1 else eta 0 + 1)
      (fun j ↦ if γ then eta j.castSucc else eta j.succ) := by unfold preEtaUpdate; rfl
@[simp, grind =] lemma preEtaUpdate_zero (eta : Fin (v + 1) → ℕ) (γ : Bool) :
    preEtaUpdate eta γ 0 = if γ then 1 else eta 0 + 1 := by simp [preEtaUpdate]
@[simp, grind =] lemma preEtaUpdate_succ (eta : Fin (v + 1) → ℕ) (γ : Bool) (j : Fin v) :
    preEtaUpdate eta γ j.succ = if γ then eta j.castSucc else eta j.succ := by simp [preEtaUpdate]

/-- Repaired one-step pre-decision transition on `AoiState v` using `(\beta_k, \gamma_k)`. -/
def preStateStep (s : AoiState v) (β γ : Bool) : AoiState v :=
  ⟨preTauUpdate s.tau β γ, preEtaUpdate s.eta γ⟩
lemma preStateStep_def (s : AoiState v) (β γ : Bool) : preStateStep s β γ =
    ⟨preTauUpdate s.tau β γ, preEtaUpdate s.eta γ⟩ := by rfl
@[simp, grind =] lemma preStateStep_tau (s : AoiState v) (β γ : Bool) :
    (preStateStep s β γ).tau = preTauUpdate s.tau β γ := by rw [preStateStep_def]
@[simp, grind =] lemma preStateStep_eta (s : AoiState v) (β γ : Bool) :
    (preStateStep s β γ).eta = preEtaUpdate s.eta γ := by rw [preStateStep_def]

/-- Repaired one-step pre-decision transition on `ExtendedAoiState v`. -/
def preExtStateStep (s : ExtendedAoiState v) (β γ : Bool) : ExtendedAoiState v :=
  ⟨preTauUpdate s.tau β γ, preEtaUpdate s.eta γ⟩
lemma preExtStateStep_def (s : ExtendedAoiState v) (β γ : Bool) : preExtStateStep s β γ =
    ⟨preTauUpdate s.tau β γ, preEtaUpdate s.eta γ⟩ := by rfl
@[simp, grind =] lemma preExtStateStep_tau (s : ExtendedAoiState v) (β γ : Bool) :
    (preExtStateStep s β γ).tau = preTauUpdate s.tau β γ := by rw [preExtStateStep_def]
@[simp, grind =] lemma preExtStateStep_eta (s : ExtendedAoiState v) (β γ : Bool) :
    (preExtStateStep s β γ).eta = preEtaUpdate s.eta γ := by rw [preExtStateStep_def]
@[simp, grind =] lemma toAoiState_preExtStateStep (s : ExtendedAoiState v) (β γ : Bool) :
    (preExtStateStep s β γ).toAoiState = preStateStep s.toAoiState β γ := by
  ext j <;> refine Fin.cases (by simp) (fun i ↦ ?_) j <;> simp

/-- Trajectory of `preStateStep` along schedules `β, γ : ℕ → Bool`. -/
def preStateTraj (s₀ : AoiState v) (β γ : ℕ → Bool) : ℕ → AoiState v
  | 0 => s₀ | k + 1 => preStateStep (preStateTraj s₀ β γ k) (β k) (γ k)
@[simp, grind =] lemma preStateTraj_zero (s₀ : AoiState v) (β γ : ℕ → Bool) :
    preStateTraj s₀ β γ 0 = s₀ := by unfold preStateTraj; rfl
@[simp, grind =] lemma preStateTraj_succ (s₀ : AoiState v) (β γ : ℕ → Bool) (k : ℕ) :
    preStateTraj s₀ β γ (k + 1) = preStateStep (preStateTraj s₀ β γ k) (β k) (γ k) := by
  conv_lhs => unfold preStateTraj

/-- Trajectory of `preExtStateStep` along schedules `β, γ : ℕ → Bool`. -/
def preExtStateTraj (s₀ : ExtendedAoiState v) (β γ : ℕ → Bool) : ℕ → ExtendedAoiState v
  | 0 => s₀ | k + 1 => preExtStateStep (preExtStateTraj s₀ β γ k) (β k) (γ k)
@[simp, grind =] lemma preExtStateTraj_zero (s₀ : ExtendedAoiState v) (β γ : ℕ → Bool) :
    preExtStateTraj s₀ β γ 0 = s₀ := by unfold preExtStateTraj; rfl
@[simp, grind =] lemma preExtStateTraj_succ (s₀ : ExtendedAoiState v) (β γ : ℕ → Bool) (k : ℕ) :
    preExtStateTraj s₀ β γ (k + 1) = preExtStateStep (preExtStateTraj s₀ β γ k) (β k) (γ k) := by
  conv_lhs => unfold preExtStateTraj
@[simp, grind =] lemma toAoiState_preExtStateTraj (s₀ : ExtendedAoiState v) (β γ : ℕ → Bool)
    (k : ℕ) : (preExtStateTraj s₀ β γ k).toAoiState = preStateTraj s₀.toAoiState β γ k := by
  induction k with | zero => simp | succ k ih => simp [ih]

end AoiBasics

/-! ### Covariance coefficient matrices and state/control cost functions -/

/-- Coefficient matrix $\mathbf{D}_k$ of $\mathbf{e}^s_{s_k^v}$ (Eq. (21)). -/
noncomputable def matrixD (P : LinearPlant) (s : AoiState P.v) : Matrix (Fin P.n) (Fin P.n) ℝ :=
  ∑ j ∈ Finset.Icc 1 P.v, P.phi ^ etaSum s 0 (j - 1) * (P.A ^ s.etaAt (j - 1) -
    P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j * P.errProp ^ deltaIdx s j P.v
lemma matrixD_def (P : LinearPlant) (s : AoiState P.v) : matrixD P s = ∑ j ∈ Finset.Icc 1 P.v,
    P.phi ^ etaSum s 0 (j - 1) * (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) *
      P.A ^ s.tauAt j * P.errProp ^ deltaIdx s j P.v := by rfl

/-- Process-noise coefficient $\check{\mathbf{E}}_{(k,n)}^i$ (Eq. (21)). -/
noncomputable def checkE (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) :
    Matrix (Fin P.n) (Fin P.n) ℝ := P.phi ^ etaSum s 0 n * P.A ^ (s.tauAt n + i) +
  ∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum s 0 (j - 1) * (P.A ^ s.etaAt (j - 1) -
    P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j * P.errProp ^ (i + deltaIdx s j n) *
    (1 - P.steadyGain * P.C)
lemma checkE_def (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) : checkE P s n i =
    P.phi ^ etaSum s 0 n * P.A ^ (s.tauAt n + i) + ∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum s 0
      (j - 1) * (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j *
      P.errProp ^ (i + deltaIdx s j n) * (1 - P.steadyGain * P.C) := by rfl

/-- Measurement-noise coefficient $\check{\mathbf{F}}_{(k,n)}^i$ (Eq. (21)). -/
noncomputable def checkF (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) :
    Matrix (Fin P.n) (Fin P.p) ℝ := ∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum s 0 (j - 1) *
  (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j *
  P.errProp ^ (deltaIdx s j n + i) * P.steadyGain
lemma checkF_def (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) : checkF P s n i =
    ∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum s 0 (j - 1) * (P.A ^ s.etaAt (j - 1) -
      P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j * P.errProp ^ (deltaIdx s j n + i) *
      P.steadyGain := by rfl

/-- Plant state covariance matrix $V(\mathbf{s}_k)$ (Eq. (21)). -/
noncomputable def paperV (P : LinearPlant) (s : AoiState P.v) : Matrix (Fin P.n) (Fin P.n) ℝ :=
  matrixD P s * P.steadyErrCov * (matrixD P s)ᵀ + (∑ n ∈ Finset.Ico 1 P.v,
    ∑ i ∈ Finset.range (deltaIdx s n (n + 1)), checkE P s n i * P.Qw * (checkE P s n i)ᵀ) +
    (∑ i ∈ Finset.range (s.etaAt 0 + s.tauAt 1), P.A ^ i * P.Qw * (P.A ^ i)ᵀ) +
    (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈ Finset.range (deltaIdx s n (n + 1)),
      checkF P s n i * P.Qv * (checkF P s n i)ᵀ)
lemma paperV_def (P : LinearPlant) (s : AoiState P.v) : paperV P s =
    matrixD P s * P.steadyErrCov * (matrixD P s)ᵀ + (∑ n ∈ Finset.Ico 1 P.v,
      ∑ i ∈ Finset.range (deltaIdx s n (n + 1)), checkE P s n i * P.Qw * (checkE P s n i)ᵀ) +
      (∑ i ∈ Finset.range (s.etaAt 0 + s.tauAt 1), P.A ^ i * P.Qw * (P.A ^ i)ᵀ) +
      (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈ Finset.range (deltaIdx s n (n + 1)),
        checkF P s n i * P.Qv * (checkF P s n i)ᵀ) := by rfl

/-- Per-step state quadratic cost $J^x(\mathbf{s}) = \mathrm{Tr}(\mathbf{S}^x V(\mathbf{s}))$. -/
noncomputable def stateCost (P : LinearPlant) (Sx : Matrix (Fin P.n) (Fin P.n) ℝ)
    (s : AoiState P.v) : ℝ := (Sx * paperV P s).trace
lemma stateCost_def (P : LinearPlant) (Sx : Matrix (Fin P.n) (Fin P.n) ℝ) (s : AoiState P.v) :
    stateCost P Sx s = (Sx * paperV P s).trace := by rfl
@[simp, grind =] lemma stateCost_apply (P : LinearPlant) (Sx : Matrix (Fin P.n) (Fin P.n) ℝ)
    (s : AoiState P.v) : stateCost P Sx s = (Sx * paperV P s).trace := by rw [stateCost_def]

/-- Remote-estimate error coefficient $\tilde{\mathbf{D}}_k$ (`Manuscript.tex:604`). -/
noncomputable def tildeD (P : LinearPlant) (s : AoiState P.v) : Matrix (Fin P.n) (Fin P.n) ℝ :=
  matrixD P s - P.A ^ s.tauAt 0 * P.errProp ^ deltaIdx s 0 P.v
lemma tildeD_def (P : LinearPlant) (s : AoiState P.v) : tildeD P s =
    matrixD P s - P.A ^ s.tauAt 0 * P.errProp ^ deltaIdx s 0 P.v := by rfl

/-- Literal $\dot{\mathbf{E}}_{(k,n)}^i$ (Proposition 2, `Manuscript.tex:605`) with $-\tau_k^n$. -/
noncomputable def paperDotE (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) :
    Matrix (Fin P.n) (Fin P.n) ℝ := checkE P s n i -
  P.A ^ s.tauAt 0 * P.errProp ^ (deltaIdx s 0 n - s.tauAt n + i) * (1 - P.steadyGain * P.C)
lemma paperDotE_def (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) : paperDotE P s n i =
    checkE P s n i - P.A ^ s.tauAt 0 * P.errProp ^ (deltaIdx s 0 n - s.tauAt n + i) *
      (1 - P.steadyGain * P.C) := by rfl

/-- Repaired $\dot{\mathbf{E}}_{(k,n)}^i$ with exact exponent $\Delta_k(0,n) + i$. -/
noncomputable def repairedDotE (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) :
    Matrix (Fin P.n) (Fin P.n) ℝ := checkE P s n i -
  P.A ^ s.tauAt 0 * P.errProp ^ (deltaIdx s 0 n + i) * (1 - P.steadyGain * P.C)
lemma repairedDotE_def (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) : repairedDotE P s n i =
    checkE P s n i - P.A ^ s.tauAt 0 * P.errProp ^ (deltaIdx s 0 n + i) *
      (1 - P.steadyGain * P.C) := by rfl

/-- Literal compiled remote-estimate measurement-noise coefficient $\dot{\mathbf{F}}_{(k,n)}^i$
(Proposition 2, `Manuscript.tex:606`), with `+\check{\mathbf{F}}`. -/
noncomputable def dotF (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) :
    Matrix (Fin P.n) (Fin P.p) ℝ :=
  checkF P s n i + P.A ^ s.tauAt 0 * P.errProp ^ (deltaIdx s 0 n + i) * P.steadyGain
lemma dotF_def (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) : dotF P s n i = checkF P s n i +
    P.A ^ s.tauAt 0 * P.errProp ^ (deltaIdx s 0 n + i) * P.steadyGain := by rfl

/-- Repaired remote-estimate measurement-noise coefficient $\dot{\mathbf{F}}_{(k,n)}^i$ with the
negated $\check{\mathbf{F}}$ sign matching `sensorError_sub` (Section II-B,
`Manuscript.tex:234–240`). -/
noncomputable def repairedDotF (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) :
    Matrix (Fin P.n) (Fin P.p) ℝ :=
  P.A ^ s.tauAt 0 * P.errProp ^ (deltaIdx s 0 n + i) * P.steadyGain - checkF P s n i
lemma repairedDotF_def (P : LinearPlant) (s : AoiState P.v) (n i : ℕ) : repairedDotF P s n i =
    P.A ^ s.tauAt 0 * P.errProp ^ (deltaIdx s 0 n + i) * P.steadyGain - checkF P s n i := by rfl

private noncomputable def vHatWith (P : LinearPlant) (s : AoiState P.v)
    (dE : ℕ → ℕ → Matrix (Fin P.n) (Fin P.n) ℝ)
    (dF : ℕ → ℕ → Matrix (Fin P.n) (Fin P.p) ℝ) (Rv : Matrix (Fin P.p) (Fin P.p) ℝ) :
    Matrix (Fin P.n) (Fin P.n) ℝ :=
  let cW i := P.A ^ (s.tauAt 0 + i) - P.A ^ s.tauAt 0 * P.errProp ^ i * (1 - P.steadyGain * P.C)
  let cV i := P.A ^ s.tauAt 0 * P.errProp ^ i * P.steadyGain
  tildeD P s * P.steadyErrCov * (tildeD P s)ᵀ + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈ Finset.range
    (deltaIdx s n (n + 1)), dE n i * P.Qw * (dE n i)ᵀ) + (∑ i ∈ Finset.range (deltaIdx s 0 1),
    cW i * P.Qw * (cW i)ᵀ) + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈ Finset.range (deltaIdx s n (n + 1)),
    dF n i * Rv * (dF n i)ᵀ) + (∑ i ∈ Finset.range (deltaIdx s 0 1),
    cV i * Rv * (cV i)ᵀ)

/-- Literal compiled remote-estimate covariance $\hat{V}(\mathbf{s}_k)$ (Eq. (23)),
requiring `P.n = P.p` because the last two sums use $\mathbf{Q}_w$ instead of $\mathbf{Q}_v$. -/
noncomputable def paperVHat (P : LinearPlant) (hnp : P.n = P.p) (s : AoiState P.v) :
    Matrix (Fin P.n) (Fin P.n) ℝ :=
  vHatWith P s (paperDotE P s) (dotF P s) (P.Qw.reindex (finCongr hnp) (finCongr hnp))
lemma paperVHat_def (P : LinearPlant) (hnp : P.n = P.p) (s : AoiState P.v) : paperVHat P hnp s =
    let Q := P.Qw.reindex (finCongr hnp) (finCongr hnp)
    let W i := P.A ^ (s.tauAt 0 + i) - P.A ^ s.tauAt 0 * P.errProp ^ i * (1 - P.steadyGain * P.C)
    let V i := P.A ^ s.tauAt 0 * P.errProp ^ i * P.steadyGain
    tildeD P s * P.steadyErrCov * (tildeD P s)ᵀ + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈ Finset.range
      (deltaIdx s n (n + 1)), paperDotE P s n i * P.Qw * (paperDotE P s n i)ᵀ) + (∑ i ∈
      Finset.range (deltaIdx s 0 1), W i * P.Qw * (W i)ᵀ) + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈
      Finset.range (deltaIdx s n (n + 1)), dotF P s n i * Q * (dotF P s n i)ᵀ) +
      (∑ i ∈ Finset.range (deltaIdx s 0 1), V i * Q * (V i)ᵀ) := by
  unfold paperVHat vHatWith; rfl

/-- Repaired remote-estimate covariance $\hat{V}_{\mathrm{rep}}(\mathbf{s}_k)$ using
`repairedDotE`, `repairedDotF`, and $\mathbf{Q}_v$. -/
noncomputable def repairedVHat (P : LinearPlant) (s : AoiState P.v) :
    Matrix (Fin P.n) (Fin P.n) ℝ := vHatWith P s (repairedDotE P s) (repairedDotF P s) P.Qv
lemma repairedVHat_def (P : LinearPlant) (s : AoiState P.v) : repairedVHat P s =
    let W i := P.A ^ (s.tauAt 0 + i) - P.A ^ s.tauAt 0 * P.errProp ^ i * (1 - P.steadyGain * P.C)
    let V i := P.A ^ s.tauAt 0 * P.errProp ^ i * P.steadyGain
    tildeD P s * P.steadyErrCov * (tildeD P s)ᵀ + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈ Finset.range
      (deltaIdx s n (n + 1)), repairedDotE P s n i * P.Qw * (repairedDotE P s n i)ᵀ) + (∑ i ∈
      Finset.range (deltaIdx s 0 1), W i * P.Qw * (W i)ᵀ) + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈
      Finset.range (deltaIdx s n (n + 1)), repairedDotF P s n i * P.Qv * (repairedDotF P s n i)ᵀ)
      + (∑ i ∈ Finset.range (deltaIdx s 0 1), V i * P.Qv * (V i)ᵀ) := by
  unfold repairedVHat vHatWith; rfl

/-- Repaired per-step control cost $J^u(\mathbf{s}_k^{\mathrm{pre}}, \gamma_k)$ conditioned on
the extended pre-decision AoI state and current downlink outcome `γ`. -/
noncomputable def repairedCtrlCost (P : LinearPlant) (Su : Matrix (Fin P.m) (Fin P.m) ℝ)
    (s : ExtendedAoiState P.v) (γ : Bool) : ℝ :=
  let G := P.Ktilde * P.phi ^ (if γ then 0 else s.eta 0)
  (Gᵀ * Su * G * repairedVHat P (if γ then s.toAoiState else shiftPreState s)).trace
lemma repairedCtrlCost_def (P : LinearPlant) (Su : Matrix (Fin P.m) (Fin P.m) ℝ)
    (s : ExtendedAoiState P.v) (γ : Bool) : repairedCtrlCost P Su s γ =
      let G := P.Ktilde * P.phi ^ (if γ then 0 else s.eta 0)
      (Gᵀ * Su * G * repairedVHat P (if γ then s.toAoiState else shiftPreState s)).trace := by
  unfold repairedCtrlCost; rfl
@[simp, grind =] lemma repairedCtrlCost_apply (P : LinearPlant)
    (Su : Matrix (Fin P.m) (Fin P.m) ℝ) (s : ExtendedAoiState P.v) (γ : Bool) :
    repairedCtrlCost P Su s γ = ((P.Ktilde * P.phi ^ (if γ then 0 else s.eta 0))ᵀ * Su *
      (P.Ktilde * P.phi ^ (if γ then 0 else s.eta 0)) *
      repairedVHat P (if γ then s.toAoiState else shiftPreState s)).trace := by
  rw [repairedCtrlCost_def]

/-! ### Expected outer product, closed-loop trajectories, and stochastic realizations -/

/-- Matrix second moment $\mathbb{E}[X X^\top]$ with `(i, j)`-entry $\int X_i X_j\,d\mu$. -/
noncomputable def expectedOuterProduct {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, X ω i * X ω j ∂μ
lemma expectedOuterProduct_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Fin n → ℝ) : expectedOuterProduct μ X =
      Matrix.of fun i j ↦ ∫ ω, X ω i * X ω j ∂μ := by unfold expectedOuterProduct; rfl
@[simp, grind =] lemma expectedOuterProduct_apply {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Fin n → ℝ) (i j : Fin n) :
    expectedOuterProduct μ X i j = ∫ ω, X ω i * X ω j ∂μ := by
  rw [expectedOuterProduct_def, Matrix.of_apply]

/-- For a zero-mean square-integrable random vector, `expectedOuterProduct μ X = vecCov μ X`. -/
lemma expectedOuterProduct_eq_vecCov_of_vecMean_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Fin n → ℝ}
    (hL2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hmean : vecMean μ X = 0) :
    expectedOuterProduct μ X = vecCov μ X := by
  ext i j; rw [expectedOuterProduct_apply, vecCov_apply, covariance_eq_sub (hL2 i) (hL2 j)]
  have hi : ∫ ω, X ω i ∂μ = 0 := by simpa [vecMean_apply] using congr_fun hmean i
  have hj : ∫ ω, X ω j ∂μ = 0 := by simpa [vecMean_apply] using congr_fun hmean j
  simp [hi, hj]

private noncomputable def closedLoopTuple (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) :
    ℕ → (Fin P.n → ℝ) × (Fin P.n → ℝ) × (Fin P.n → ℝ) × (Fin P.v → Fin P.m → ℝ) :=
  Nat.rec (x₀, xs₀, xhat₀, if γ 0 then predictiveCmd P xhat₀ else shiftBuffer P buf₀)
    fun k c ↦ let uk := c.2.2.2 ⟨0, P.hv⟩; let xk1 := P.A *ᵥ c.1 + P.B *ᵥ uk + w k
      let xP := P.A *ᵥ c.2.1 + P.B *ᵥ uk; let xh := if β k then xP else P.A *ᵥ c.2.2.1 + P.B *ᵥ uk
      (xk1, xP + P.steadyGain *ᵥ (P.C *ᵥ xk1 + v (k + 1) - P.C *ᵥ xP), xh,
        if γ (k + 1) then predictiveCmd P xh else shiftBuffer P c.2.2.2)

private lemma closedLoopTuple_zero (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) :
    closedLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ 0 =
      (x₀, xs₀, xhat₀, if γ 0 then predictiveCmd P xhat₀ else shiftBuffer P buf₀) := rfl

private lemma closedLoopTuple_succ (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) (k : ℕ) :
    closedLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ (k + 1) =
      let c := closedLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ k
      let uk := c.2.2.2 ⟨0, P.hv⟩
      let xk1 := P.A *ᵥ c.1 + P.B *ᵥ uk + w k
      let xP := P.A *ᵥ c.2.1 + P.B *ᵥ uk
      let xh := if β k then xP else P.A *ᵥ c.2.2.1 + P.B *ᵥ uk
      (xk1, xP + P.steadyGain *ᵥ (P.C *ᵥ xk1 + v (k + 1) - P.C *ᵥ xP), xh,
        if γ (k + 1) then predictiveCmd P xh else shiftBuffer P c.2.2.2) := rfl

private lemma closedLoop_eq (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β γ : ℕ → Bool) :
    let tup := closedLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ; let u k := (tup k).2.2.2 ⟨0, P.hv⟩
    (∀ k, (tup k).1 = plantState P x₀ u w k) ∧
      (∀ k, (tup k).2.1 = sensorEstimate P x₀ xs₀ u w v k) ∧
      (∀ k, (tup k).2.2.1 = remoteEstimate P x₀ xs₀ xhat₀ u w v β k) ∧
      (∀ k, u k = appliedControl P buf₀ (fun m ↦ (tup m).2.2.1) γ k) := by
  intro tup u
  have hm : ∀ k, (tup k).1 = plantState P x₀ u w k ∧ (tup k).2.1 = sensorEstimate P x₀ xs₀ u w v k
      ∧ (tup k).2.2.1 = remoteEstimate P x₀ xs₀ xhat₀ u w v β k ∧
      (tup k).2.2.2 = controlBuffer P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ k := by
    intro k; induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [tup]; rw [closedLoopTuple_zero, plantState_zero]
      · dsimp only [tup]; rw [closedLoopTuple_zero, sensorEstimate_zero]
      · dsimp only [tup]; rw [closedLoopTuple_zero, remoteEstimate_zero]
      · dsimp only [tup]; rw [closedLoopTuple_zero, controlBuffer_zero, remoteEstimate_zero]
    | succ k ih =>
      dsimp only [tup] at ih
      have ht := closedLoopTuple_succ P x₀ xs₀ xhat₀ buf₀ w v β γ k
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [tup]; rw [ht]; dsimp only
        rw [plantState_succ, ih.1]
      · dsimp only [tup]; rw [ht]; dsimp only
        rw [sensorEstimate_succ, plantState_succ, ih.2.1, ih.1]
      · dsimp only [tup]; rw [ht]; dsimp only
        rw [remoteEstimate_succ, ih.2.1, ih.2.2.1]
      · dsimp only [tup]; rw [ht]; dsimp only
        have hu_eq : controlBuffer P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ k ⟨0, P.hv⟩ =
            u k := (congr_fun ih.2.2.2 ⟨0, P.hv⟩).symm
        rw [controlBuffer_succ, remoteEstimate_succ, ih.2.1, ih.2.2.1, ih.2.2.2, hu_eq]
  exact ⟨fun k ↦ (hm k).1, fun k ↦ (hm k).2.1, fun k ↦ (hm k).2.2.1, fun k ↦ by
    rw [show (fun m ↦ (tup m).2.2.1) = remoteEstimate P x₀ xs₀ xhat₀ u w v β from
      funext fun m ↦ (hm m).2.2.1, appliedControl_apply, ← (hm k).2.2.2]⟩

private noncomputable abbrev scalarPlant (qv : ℝ) (hqv : 0 < qv) : LinearPlant where
  n := 1; m := 1; p := 1; hn := one_pos; hm := one_pos; hp := one_pos
  A := 1; B := 1; C := 1; Qw := 1; Qv := qv • 1; v := 1; hv := one_pos; Ktilde := -1
  hQw := Matrix.PosDef.one.posSemidef; hQv := Matrix.PosDef.one.smul hqv; hDeadbeat := by simp
  hObs := by rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx; simpa using hx 0
  hCtrlW := by rw [Matrix.isControllable_iff, eq_top_iff]; intro x _; simpa using
    Matrix.pow_mul_mulVec_mem_reachableSubmodule (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 x

private noncomputable abbrev singlePlantNet (P : LinearPlant) : WncsNetwork where
  N := 1; M := 1; plants := fun _ ↦ P; xiS := fun _ _ ↦ 1 / 2; xiC := fun _ _ ↦ 1 / 2
  hN := one_pos; hM := one_pos; hMN := by omega
  hxiS := fun _ _ ↦ ⟨by norm_num, by norm_num⟩; hxiC := fun _ _ ↦ ⟨by norm_num, by norm_num⟩

private lemma moments_gaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian 0 S) μ) :
    (∀ j, MemLp (fun ω ↦ X ω j) 2 μ) ∧ vecMean μ X = 0 ∧ vecCov μ X = S := by
  have : IsProbabilityMeasure μ := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hC : ∀ j, HasLaw (fun ω ↦ X ω j) (gaussianReal 0 (S j j).toNNReal) μ := fun j ↦
    (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n))) hS
      (i := j)).hasLaw.comp hLaw
  refine ⟨fun j ↦ (hC j).hasGaussianLaw.memLp_two,
    funext fun j ↦ by simp [vecMean_apply, (hC j).integral_eq, integral_id_gaussianReal], ?_⟩
  ext a b; rw [vecCov_apply]
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using
    (covariance_map (μ := μ) (X := fun z : EuclideanSpace ℝ (Fin n) ↦ z a)
      (Y := fun z : EuclideanSpace ℝ (Fin n) ↦ z b) (Z := fun ω ↦ WithLp.toLp 2 (X ω))
      (by fun_prop) (by fun_prop) hLaw.aemeasurable).symm

private abbrev SingleSpace (P : LinearPlant) : WncsShockIdx 1 1 → Type
  | Sum.inl () => EuclideanSpace ℝ (Fin P.n) | Sum.inr (Sum.inl _) => EuclideanSpace ℝ (Fin P.n)
  | Sum.inr (Sum.inr (Sum.inl _)) => EuclideanSpace ℝ (Fin P.p) | _ => Bool

private instance instMeasurableSpaceSingleSpace (P : LinearPlant) :
    ∀ s, MeasurableSpace (SingleSpace P s)
  | Sum.inl () | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr (Sum.inl _)) => inferInstance
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
    inferInstance

private lemma vecMoments_add_three {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y Z : Ω → Fin n → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ) (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ)
    (hmX : vecMean μ X = 0) (hmY : vecMean μ Y = 0) (hmZ : vecMean μ Z = 0)
    (hXY : IsVecUncorrelated μ X Y) (hXZ : IsVecUncorrelated μ X Z)
    (hYZ : IsVecUncorrelated μ Y Z) : (∀ i, MemLp (fun ω ↦ (X ω + Y ω + Z ω) i) 2 μ) ∧
      vecMean μ (fun ω ↦ X ω + Y ω + Z ω) = 0 ∧
      vecCov μ (fun ω ↦ X ω + Y ω + Z ω) = vecCov μ X + vecCov μ Y + vecCov μ Z := by
  have hXY2 : ∀ i, MemLp (fun ω ↦ (X ω + Y ω) i) 2 μ := fun i ↦ (hX i).add (hY i)
  refine ⟨fun i ↦ (hXY2 i).add (hZ i), ?_, ?_⟩
  · rw [vecMean_add (X := fun ω ↦ X ω + Y ω) (fun i ↦ (hXY2 i).integrable one_le_two)
      (fun i ↦ (hZ i).integrable one_le_two), vecMean_add (fun i ↦ (hX i).integrable one_le_two)
      (fun i ↦ (hY i).integrable one_le_two), hmX, hmY, hmZ, add_zero, add_zero]
  · rw [vecCov_add_of_isVecUncorrelated hXY2 hZ (isVecUncorrelated_add_left hX hY hZ hXZ hYZ),
      vecCov_add_of_isVecUncorrelated hX hY hXY]

private lemma exists_singlePlant_realization (P : LinearPlant) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (R : WncsRealization (singlePlantNet P) Ω μ),
      let i₀ : Fin (singlePlantNet P).N := ⟨0, (singlePlantNet P).hN⟩
      let es0 := R.es0 i₀; let w := R.w i₀; let v := R.v i₀
      HasBoundedInitEnergy R ∧ (∀ j, MemLp (fun ω ↦ es0 ω j) 2 μ) ∧ vecMean μ es0 = 0 ∧
      vecCov μ es0 = P.steadyErrCov ∧
      (∀ k, (∀ j, MemLp (fun ω ↦ w k ω j) 2 μ) ∧ vecMean μ (w k) = 0 ∧ vecCov μ (w k) = P.Qw) ∧
      (∀ k, (∀ j, MemLp (fun ω ↦ v k ω j) 2 μ) ∧ vecMean μ (v k) = 0 ∧ vecCov μ (v k) = P.Qv) ∧
      (∀ k, IsVecUncorrelated μ es0 (w k)) ∧ (∀ {j k}, j ≠ k → IsVecUncorrelated μ (w j) (w k)) ∧
      (∀ k, IsVecUncorrelated μ es0 (v (k + 1))) ∧
      (∀ j k, IsVecUncorrelated μ (w j) (v (k + 1))) := by
  let net := singlePlantNet P
  let μBool : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hBool : IsProbabilityMeasure μBool := ⟨by
    simp only [μBool, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num, one_div]
    exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)⟩
  let μFam : ∀ s, Measure (SingleSpace P s)
    | Sum.inl () => multivariateGaussian 0 P.steadyErrCov
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 P.Qw
    | Sum.inr (Sum.inr (Sum.inl _)) => multivariateGaussian 0 P.Qv
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => μBool
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => μBool
  have hμProb : ∀ s, IsProbabilityMeasure (μFam s) := by
    rintro (⟨⟨⟩⟩ | _ | _ | ⟨_ | _⟩) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, μ, X, hX_meas, hX_law, hX_ind, hμ⟩ := exists_hasLaw_indepFun (SingleSpace P) μFam
  have hEs0 := moments_gaussian P.posSemidef_steadyErrCov (by simpa using hX_law (Sum.inl ()) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (X (Sum.inl ()) ω).ofLp)
      (multivariateGaussian 0 P.steadyErrCov) μ)
  have hBoolP : ∀ {f : Ω → Bool}, HasLaw f μBool μ → Measurable f →
      μ {ω | f ω = true} = ENNReal.ofReal (1 / 2) := fun {f} hl hm ↦ by
    change μ (f ⁻¹' {true}) = _
    rw [← Measure.map_apply hm (measurableSet_singleton true), hl.map_eq]; simp [μBool]
  let shiftIdx : WncsShockIdx net.N net.M → WncsShockIdx net.N net.M
    | Sum.inr (Sum.inr (Sum.inl (i, k))) => Sum.inr (Sum.inr (Sum.inl (i, k + 1))) | s => s
  have hShift_inj : Function.Injective shiftIdx := fun a b hab ↦ by
    rcases a with ⟨⟨⟩⟩ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;>
      rcases b with ⟨⟨⟩⟩ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;> simp_all [shiftIdx]
  let gMap : ∀ s : WncsShockIdx net.N net.M, SingleSpace P (shiftIdx s) → WncsShockType net s
    | Sum.inl () => fun z _ ↦ (0, z.ofLp) | Sum.inr (Sum.inl _) => fun z ↦ z.ofLp
    | Sum.inr (Sum.inr (Sum.inl _)) => fun z ↦ z.ofLp
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => id
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => id
  have hgMap_meas : ∀ s, Measurable (gMap s) := by
    rintro (⟨⟨⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_ | _⟩) <;> dsimp only [shiftIdx, gMap] <;>
      first | exact measurable_id | exact (PiLp.continuous_ofLp 2 _).measurable |
        exact measurable_pi_iff.mpr fun _ ↦
          measurable_const.prodMk (PiLp.continuous_ofLp 2 _).measurable
  let R : WncsRealization net Ω μ :=
    { x0 := fun _ _ ↦ 0, es0 := fun _ ω ↦ (X (Sum.inl ()) ω).ofLp,
      w := fun i k ω ↦ (X (Sum.inr (Sum.inl (i, k))) ω).ofLp,
      v := fun i k ω ↦ (X (Sum.inr (Sum.inr (Sum.inl (i, k)))) ω).ofLp,
      chS := fun m i k ↦ X (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k))))),
      chC := fun m i k ↦ X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k))))), hProb := hμ,
      hx0_meas := fun _ ↦ measurable_const,
      hes0_meas := fun _ ↦ (PiLp.continuous_ofLp 2 _).measurable.comp (hX_meas _),
      hes0_L2 := fun i ↦ by rw [Fin.eq_zero i]; exact hEs0.1,
      hes0_mean := fun i ↦ by rw [Fin.eq_zero i]; exact hEs0.2.1,
      hes0_cov := fun i ↦ by rw [Fin.eq_zero i]; exact hEs0.2.2,
      hw_gauss := fun i k ↦ by simpa [WithLp.toLp_ofLp] using hX_law (Sum.inr (Sum.inl (i, k))),
      hv_gauss := fun i k ↦ by
        simpa [WithLp.toLp_ofLp] using hX_law (Sum.inr (Sum.inr (Sum.inl (i, k)))),
      hchS_meas := fun _ _ _ ↦ hX_meas _, hchC_meas := fun _ _ _ ↦ hX_meas _,
      hchS_prob := fun m i k ↦ hBoolP
        (by simpa [μFam] using hX_law (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k))))))
        (hX_meas _),
      hchC_prob := fun m i k ↦ hBoolP
        (by simpa [μFam] using hX_law (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k))))))
        (hX_meas _),
      hIndep := by
        convert (hX_ind.precomp hShift_inj).comp gMap hgMap_meas using 1; funext s
        rcases s with ⟨⟨⟩⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩ <;> rfl }
  have hNontriv : Nontrivial Ω := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h; obtain ⟨ω₀⟩ := μ.nonempty_of_neZero
    have hp := R.hchS_prob 0 0 0; rw [show net.xiS 0 0 = 1 / 2 from rfl] at hp
    by_cases h0 : R.chS 0 0 0 ω₀ = true
    · rw [show {ω | R.chS 0 0 0 ω = true} = Set.univ from
        Set.eq_univ_of_forall fun ω ↦ Subsingleton.elim ω ω₀ ▸ h0, measure_univ] at hp
      simpa using congr_arg ENNReal.toReal hp
    · rw [show {ω | R.chS 0 0 0 ω = true} = ∅ from
        Set.eq_empty_of_forall_notMem fun ω ↦ Subsingleton.elim ω ω₀ ▸ h0, measure_empty] at hp
      simpa using congr_arg ENNReal.toReal hp
  let i₀ : Fin net.N := ⟨0, net.hN⟩
  have hw := fun k ↦ moments_gaussian P.hQw (R.hw_gauss i₀ k)
  have hv := fun k ↦ moments_gaussian P.hQv.posSemidef (R.hv_gauss i₀ k)
  refine ⟨Ω, mΩ, hNontriv, μ, R,
    (hasBoundedInitEnergy_iff_integrable_dotProduct R).mpr fun _ ↦ by simp [R], R.hes0_L2 i₀,
    R.hes0_mean i₀, R.hes0_cov i₀, hw, hv,
    fun k ↦ ((R.hIndep.indepFun (i := Sum.inl ()) (j := Sum.inr (Sum.inl (i₀, k)))
      (by simp)).comp (measurable_snd.comp (measurable_pi_apply i₀))
      measurable_id).isVecUncorrelated (R.hes0_L2 i₀) (hw k).1,
    fun {j k} hjk ↦ (R.hIndep.indepFun (i := Sum.inr (Sum.inl (i₀, j)))
      (j := Sum.inr (Sum.inl (i₀, k))) (by simp [hjk])).isVecUncorrelated (hw j).1 (hw k).1,
    fun k ↦ ((R.hIndep.indepFun (i := Sum.inl ()) (j := Sum.inr (Sum.inr (Sum.inl (i₀, k))))
      (by simp)).comp (measurable_snd.comp (measurable_pi_apply i₀))
      measurable_id).isVecUncorrelated (R.hes0_L2 i₀) (hv (k + 1)).1,
    fun j k ↦ (R.hIndep.indepFun (i := Sum.inr (Sum.inl (i₀, j)))
      (j := Sum.inr (Sum.inr (Sum.inl (i₀, k)))) (by simp)).isVecUncorrelated
      (hw j).1 (hv (k + 1)).1⟩

/-! ### Literal-statement disproofs -/

private lemma delta01_ones {v : ℕ} (hv : 1 ≤ v) (s : AoiState v)
    (ht0 : s.tau ⟨0, by omega⟩ = 1) (ht1 : s.tau ⟨1, by omega⟩ = 1)
    (he0 : s.eta ⟨0, by omega⟩ = 1) :
    s.tauAt 0 = 1 ∧ s.tauAt 1 = 1 ∧ s.etaAt 0 = 1 ∧ deltaIdx s 0 1 = 1 := by
  have a0 : s.tauAt 0 = 1 := by rw [AoiState.tauAt_of_lt _ (by omega), ht0]
  have a1 : s.tauAt 1 = 1 := by rw [AoiState.tauAt_of_lt _ (by omega), ht1]
  have b0 : s.etaAt 0 = 1 := by rw [AoiState.etaAt_of_lt _ (by omega), he0]
  exact ⟨a0, a1, b0, by rw [deltaIdx_def, etaSum_def, show Finset.Ico 0 1 = {0} from rfl,
    Finset.sum_singleton, b0, a1, a0]⟩

private lemma scalar_tup1 {qv : ℝ} (hqv : 0 < qv) (x₀ es₀ : Fin 1 → ℝ) (w v : ℕ → Fin 1 → ℝ)
    {β γ : ℕ → Bool} (hβ0 : β 0 = true) (hγ1 : γ 1 = true) :
    let P := scalarPlant qv hqv; let t := closedLoopTuple P x₀ (x₀ - es₀) 0 0 w v β γ 1
    t.1 = x₀ + w 0 ∧ t.2.1 = (x₀ - es₀) + P.steadyGain *ᵥ (es₀ + w 0 + v 1) ∧
      t.2.2.2 ⟨0, P.hv⟩ = -(x₀ - es₀) := by
  intro P t
  have hu0 : (closedLoopTuple P x₀ (x₀ - es₀) 0 0 w v β γ 0).2.2.2 ⟨0, P.hv⟩ = 0 := by
    rw [closedLoopTuple_zero]; cases γ 0 <;> simp
  have ht := closedLoopTuple_succ P x₀ (x₀ - es₀) 0 0 w v β γ 0
  have hcur1 : (closedLoopTuple P x₀ (x₀ - es₀) 0 0 w v β γ 0).1 = x₀ :=
    congrArg Prod.fst (closedLoopTuple_zero P x₀ (x₀ - es₀) 0 0 w v β γ)
  have hcur2 : (closedLoopTuple P x₀ (x₀ - es₀) 0 0 w v β γ 0).2.1 = x₀ - es₀ :=
    congrArg (fun p ↦ p.2.1) (closedLoopTuple_zero P x₀ (x₀ - es₀) 0 0 w v β γ)
  have hK : P.Ktilde = -1 := rfl
  dsimp only at ht; change t = _ at ht
  rw [hu0, hcur1, hcur2, show P.A = 1 from rfl, show P.B = 1 from rfl,
    show P.C = 1 from rfl, hβ0, hγ1] at ht
  simp only [one_mulVec, mulVec_zero, add_zero, ↓reduceIte] at ht
  have hd : x₀ + w 0 + v 1 - (x₀ - es₀) = es₀ + w 0 + v 1 := by ext i; simp; ring
  refine ⟨by rw [ht], by rw [ht, hd], ?_⟩
  rw [ht]; simp only [predictiveCmd_apply, hK, pow_zero, Matrix.mul_one, Matrix.neg_mulVec,
    Matrix.one_mulVec]

private lemma paperStateTraj_pos {v : ℕ} {s₀ : AoiState v}
    (hs₀ : ∀ j, 1 ≤ s₀.tau j ∧ 1 ≤ s₀.eta j) (β γ : ℕ → Bool) (m : ℕ) :
    ∀ j, 1 ≤ (paperStateTraj s₀ β γ m).tau j ∧ 1 ≤ (paperStateTraj s₀ β γ m).eta j := by
  induction m with
  | zero => exact hs₀
  | succ m ih =>
    intro j
    refine Fin.cases ⟨?_, ?_⟩ (fun i ↦ ⟨?_, ?_⟩) j
    · simp only [paperStateTraj_succ, paperStateStep_tau, paperTauUpdate_zero]
      split_ifs <;> have := (ih 0).1 <;> omega
    · simp only [paperStateTraj_succ, paperStateStep_eta, paperEtaUpdate_zero]
      split_ifs <;> have := (ih 0).2 <;> omega
    · simp only [paperStateTraj_succ, paperStateStep_tau, paperTauUpdate_succ]
      split_ifs <;> [exact (ih i.castSucc).1; exact (ih i.succ).1]
    · simp only [paperStateTraj_succ, paperStateStep_eta, paperEtaUpdate_succ]
      split_ifs <;> [exact (ih i.castSucc).2; exact (ih i.succ).2]

/-- **Disproof 1 (Proposition 1)**: For literal AoI updates (`paperTauUpdate`, `paperEtaUpdate`)
on a genuine 1-dim deadbeat plant (`A = B = C = Qw = Qv = Sx = Su = 1`, `Ktilde = -1`), `paperV`
yields `steadyErrCov + 2 ≠ steadyErrCov + 3 = expectedOuterProduct (x_3)`, and `stateCost`
disagrees with $\mathbb{E}[\mathbf{x}_3^\top \mathbf{S}^x \mathbf{x}_3]$. -/
theorem proposition_one_literal_false :
    ∃ (net : WncsNetwork) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (R : WncsRealization net Ω μ) (_ : net.N = 1) (_ : net.M = 1),
      let i₀ : Fin net.N := ⟨0, net.hN⟩; let P := net.plants i₀
      ∃ (Sx : Matrix (Fin P.n) (Fin P.n) ℝ) (Su : Matrix (Fin P.m) (Fin P.m) ℝ)
        (β γ : ℕ → Bool) (s₀ : AoiState P.v)
        (x xs xhat : Ω → ℕ → Fin P.n → ℝ) (u : Ω → ℕ → Fin P.m → ℝ),
        Sx.PosDef ∧ Su.PosDef ∧ HasBoundedInitEnergy R ∧
        (∀ j, 1 ≤ s₀.tau j ∧ 1 ≤ s₀.eta j) ∧
        (∀ m j, 1 ≤ (paperStateTraj s₀ β γ m).tau j ∧
          1 ≤ (paperStateTraj s₀ β γ m).eta j) ∧
        (∀ ω k, x ω k = plantState P (R.x0 i₀ ω) (u ω) (fun t ↦ R.w i₀ t ω) k) ∧
        (∀ ω k, xs ω k = sensorEstimate P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω)
          (u ω) (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) k) ∧
        (∀ ω k, xhat ω k = remoteEstimate P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω)
          0 (u ω) (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) β k) ∧
        (∀ ω k, u ω k = appliedControl P 0 (xhat ω) γ k) ∧
        (∀ i, MemLp (fun ω ↦ x ω 3 i) 2 μ) ∧ Integrable (fun ω ↦ x ω 3 ⬝ᵥ (Sx *ᵥ x ω 3)) μ ∧
        paperV P (paperStateTraj s₀ β γ 3) = P.steadyErrCov + (2 : ℝ) • 1 ∧
        expectedOuterProduct μ (fun ω ↦ x ω 3) = P.steadyErrCov + (3 : ℝ) • 1 ∧
        paperV P (paperStateTraj s₀ β γ 3) ≠ expectedOuterProduct μ (fun ω ↦ x ω 3) ∧
        stateCost P Sx (paperStateTraj s₀ β γ 3) ≠ ∫ ω, x ω 3 ⬝ᵥ (Sx *ᵥ x ω 3) ∂μ := by
  let P := scalarPlant 1 one_pos
  obtain ⟨Ω, mΩ, hNontriv, μ, R, hInit, hes_L2, hes_m, hes_c, hw, _, hesW, hwW, _, _⟩ :=
    exists_singlePlant_realization P
  have : IsProbabilityMeasure μ := R.hProb
  let i₀ : Fin (singlePlantNet P).N := ⟨0, (singlePlantNet P).hN⟩
  let β : ℕ → Bool := fun k ↦ decide (k < 2); let γ : ℕ → Bool := fun k ↦ decide (k = 1 ∨ k = 3)
  let s₀ : AoiState P.v := ⟨![1, 1], ![1, 1]⟩
  have hs₀_pos : ∀ j, 1 ≤ s₀.tau j ∧ 1 ≤ s₀.eta j := fun ⟨j, hj⟩ ↦ by
    have hv1 : P.v = 1 := rfl
    rw [hv1] at hj; interval_cases j <;> simp [s₀]
  let tup ω k := closedLoopTuple P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
    (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) β γ k
  let x ω k := (tup ω k).1; let xs ω k := (tup ω k).2.1
  let xhat ω k := (tup ω k).2.2.1; let u ω k := (tup ω k).2.2.2 ⟨0, P.hv⟩
  let es0 := R.es0 i₀; let w0 := R.w i₀ 0; let w1 := R.w i₀ 1; let w2 := R.w i₀ 2
  have hA : P.A = 1 := rfl; have hB : P.B = 1 := rfl; have hQw : P.Qw = 1 := rfl
  have hx3 : ∀ ω, x ω 3 = es0 ω + w0 ω + w1 ω + w2 ω := fun ω ↦ by
    obtain ⟨hx1, _, hu1⟩ := scalar_tup1 one_pos (R.x0 i₀ ω) (es0 ω) (fun t ↦ R.w i₀ t ω)
      (fun t ↦ R.v i₀ t ω) (β := β) (γ := γ) (by decide) (by decide)
    have hx2 : (tup ω 2).1 = es0 ω + w0 ω + w1 ω := by
      dsimp only [tup]; rw [closedLoopTuple_succ]
      dsimp only; rw [hx1, hu1, hA, hB]; ext i; simp [w0, w1]; ring
    have hu2 : (tup ω 2).2.2.2 ⟨0, P.hv⟩ = 0 := by
      dsimp only [tup]; rw [closedLoopTuple_succ]
      dsimp only; rw [show γ 2 = false from rfl]
      simp [shiftBuffer_apply, show ¬(1 < P.v) by simp [P]]
    dsimp only [x, tup]; rw [closedLoopTuple_succ]
    dsimp only; change P.A *ᵥ (tup ω 2).1 + P.B *ᵥ (tup ω 2).2.2.2 _ + w2 ω = _
    rw [hx2, hu2, hA, hB]; simp [w2]
  have h3 := vecMoments_add_three hes_L2 (hw 0).1 (hw 1).1 hes_m (hw 0).2.1 (hw 1).2.1
    (hesW 0) (hesW 1) (hwW (by omega))
  have hx3_L2 : ∀ i, MemLp (fun ω ↦ x ω 3 i) 2 μ := fun i ↦ by
    simp_rw [hx3]; exact (h3.1 i).add ((hw 2).1 i)
  have hx3_mean : vecMean μ (fun ω ↦ x ω 3) = 0 := by
    simp_rw [hx3]; rw [vecMean_add (fun i ↦ (h3.1 i).integrable one_le_two)
      (fun i ↦ ((hw 2).1 i).integrable one_le_two), h3.2.1, (hw 2).2.1, add_zero]
  have hx3_cov : vecCov μ (fun ω ↦ x ω 3) = P.steadyErrCov + (3 : ℝ) • 1 := by
    simp_rw [hx3]; rw [vecCov_add_of_isVecUncorrelated h3.1 (hw 2).1
      (isVecUncorrelated_add_left (fun i ↦ (hes_L2 i).add ((hw 0).1 i)) (hw 1).1 (hw 2).1
        (isVecUncorrelated_add_left hes_L2 (hw 0).1 (hw 2).1 (hesW 2) (hwW (by omega)))
        (hwW (by omega))), h3.2.2, hes_c, (hw 0).2.2, (hw 1).2.2, (hw 2).2.2, hQw]
    ext i j; simp; ring
  have hOuter : expectedOuterProduct μ (fun ω ↦ x ω 3) = P.steadyErrCov + (3 : ℝ) • 1 := by
    rw [expectedOuterProduct_eq_vecCov_of_vecMean_zero hx3_L2 hx3_mean, hx3_cov]
  let s3 : AoiState P.v := ⟨![2, 1], ![1, 2]⟩
  have hsLit3 : paperStateTraj s₀ β γ 3 = s3 := by
    ext j <;> fin_cases j <;>
      simp [paperStateTraj, paperStateStep, paperTauUpdate, paperEtaUpdate, s₀, s3, β, γ] <;> rfl
  have hPaperV : paperV P (paperStateTraj s₀ β γ 3) = P.steadyErrCov + (2 : ℝ) • 1 := by
    have hphi : P.phi = 0 := by
      ext i j; simp [LinearPlant.phi_apply, hA, hB, show P.Ktilde = -1 from rfl]
    have he0 : s3.etaAt 0 = 1 := by rw [AoiState.etaAt_of_lt _ (by simp [P])]; rfl
    have ht1 : s3.tauAt 1 = 1 := by rw [AoiState.tauAt_of_lt _ (by simp [P])]; rfl
    have hD : matrixD P s3 = 1 := by
      rw [matrixD_def, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, hphi, hA,
        show (1 : ℕ) - 1 = 0 from rfl, etaSum_self, deltaIdx_self, he0, ht1]; simp
    rw [hsLit3, paperV_def, hD, show Finset.Ico 1 1 = ∅ from rfl, Finset.sum_empty, he0, ht1,
      hA, hQw]; simp [two_smul]
  have hne : paperV P (paperStateTraj s₀ β γ 3) ≠ expectedOuterProduct μ (fun ω ↦ x ω 3) := by
    rw [hPaperV, hOuter]; intro h; have h00 := congr_fun (congr_fun h 0) 0; simp at h00
  have hInt : Integrable (fun ω ↦ x ω 3 ⬝ᵥ (1 *ᵥ x ω 3)) μ := by
    simp only [dotProduct, one_mulVec]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hx3_L2 i).integrable_mul (hx3_L2 i)
  have hCostNe : stateCost P 1 (paperStateTraj s₀ β γ 3) ≠ ∫ ω, x ω 3 ⬝ᵥ (1 *ᵥ x ω 3) ∂μ := by
    have hint := integral_sub_vecMean_dotProduct_mulVec (1 : Matrix (Fin P.n) (Fin P.n) ℝ) hx3_L2
    simp only [hx3_mean, sub_zero, one_mul] at hint
    rw [stateCost_apply, one_mul, hint, hPaperV, hx3_cov]; intro h
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin] at h; simp at h
  have hcl := fun ω ↦ closedLoop_eq P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
    (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) β γ
  exact ⟨singlePlantNet P, Ω, mΩ, hNontriv, μ, R, rfl, rfl, 1, 1, β, γ, s₀, x, xs, xhat, u,
    Matrix.PosDef.one, Matrix.PosDef.one, hInit, hs₀_pos, paperStateTraj_pos hs₀_pos β γ,
    fun ω ↦ (hcl ω).1, fun ω ↦ (hcl ω).2.1, fun ω ↦ (hcl ω).2.2.1, fun ω ↦ (hcl ω).2.2.2,
    hx3_L2, hInt, hPaperV, hOuter, hne, hCostNe⟩

private lemma scalarPlant_two_kalman :
    let P := scalarPlant 2 (by norm_num)
    P.priorSteadyCov = (2 : ℝ) • 1 ∧ P.steadyGain = (1 / 2 : ℝ) • 1 ∧
      P.steadyErrCov = 1 ∧ P.errProp = (1 / 2 : ℝ) • 1 := by
  intro P; let S₀ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hA : P.A = 1 := rfl; have hC : P.C = 1 := rfl
  have hQw : P.Qw = 1 := rfl; have hQv : P.Qv = (2 : ℝ) • 1 := rfl
  have hInv4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 4 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by ext i j; simp)
  have hS0 : Matrix.kalmanInnovationCov P.C S₀ P.Qv = (4 : ℝ) • 1 := by
    rw [Matrix.kalmanInnovationCov_def, hC, hQv]; ext i j; simp [S₀]; ring
  have hDARE : Matrix.IsStabilizingKalmanDARE P.A P.C P.Qw P.Qv S₀ := by
    refine ⟨(Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef, ?_, ?_⟩
    · rw [Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_def, Matrix.kalmanGain_def, hS0, hInv4,
        hA, hC, hQw]; ext i j; simp [S₀]; ring
    · have hcl : P.A - P.A * Matrix.kalmanGain P.C S₀ P.Qv * P.C = (1 / 2 : ℝ) • 1 := by
        rw [Matrix.kalmanGain_def, hS0, hInv4, hA, hC]; ext i j; simp [S₀]; ring
      rw [hcl, Matrix.isSchurStable_iff, show (fun k : ℕ ↦ ((1 / 2 : ℝ) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k) = fun k ↦ (1 / 2 : ℝ) ^ k • 1 by
          ext k i j; simp [smul_pow]]
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hPrior : P.priorSteadyCov = S₀ := Matrix.eq_of_isStabilizingKalmanDARE P.hQw P.hQv
    P.isStabilizingKalmanDARE_priorSteadyCov hDARE
  have hGain : P.steadyGain = (1 / 2 : ℝ) • 1 := by
    rw [LinearPlant.steadyGain_def, Matrix.kalmanGain_def, hPrior, hS0, hInv4, hC]
    ext i j; simp [S₀]; ring
  refine ⟨hPrior, hGain, ?_, ?_⟩
  · rw [LinearPlant.steadyErrCov_def, Matrix.kalmanCovUpdate_def, ← LinearPlant.steadyGain_def,
      hGain, hPrior, hC]; ext i j; simp [S₀]; ring
  · rw [LinearPlant.errProp_def, hGain, hA, hC]; ext i j; simp; ring

private noncomputable abbrev deadbeatTwoPlant : LinearPlant where
  n := 2; m := 1; p := 2; hn := two_pos; hm := one_pos; hp := two_pos
  A := !![1, 1; 0, 1]; B := !![0; 1]; C := 1; Qw := 1; Qv := 1
  v := 2; hv := two_pos; Ktilde := !![-1, -2]
  hQw := Matrix.PosDef.one.posSemidef; hQv := Matrix.PosDef.one
  hDeadbeat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply] <;> norm_num
  hObs := by rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx; simpa using hx 0
  hCtrlW := by rw [Matrix.isControllable_iff, eq_top_iff]; intro x _; simpa using
    Matrix.pow_mul_mulVec_mem_reachableSubmodule (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 x

/-- **Disproof 2 (Proposition 2, Eq. (23), `Manuscript.tex:605, 615`)**:
(1) On a genuine 1-dim plant (`Qw = 1 ≠ 2 = Qv`), even under `β = γ = true`, `paperVHat` gives
`3/4 ≠ 1 = expectedOuterProduct (xhat_2)` while `repairedVHat` matches. (2) On a genuine 2-step
deadbeat plant (`v = 2`, `Phi ≠ 0`) with valid AoI bounds and `tauAt 1 ≤ deltaIdx 0 1`,
`paperDotE` disagrees with `repairedDotE`. -/
theorem proposition_two_literal_false :
    (∃ (net : WncsNetwork) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (R : WncsRealization net Ω μ) (_ : net.N = 1) (_ : net.M = 1),
      let i₀ : Fin net.N := ⟨0, net.hN⟩; let P := net.plants i₀
      ∃ (hnp : P.n = P.p) (Sx : Matrix (Fin P.n) (Fin P.n) ℝ)
        (Su : Matrix (Fin P.m) (Fin P.m) ℝ) (β γ : ℕ → Bool) (s₀ : AoiState P.v)
        (x xs xhat : Ω → ℕ → Fin P.n → ℝ) (u : Ω → ℕ → Fin P.m → ℝ),
        Sx.PosDef ∧ Su.PosDef ∧ HasBoundedInitEnergy R ∧
        (∀ j, 1 ≤ s₀.tau j ∧ 1 ≤ s₀.eta j) ∧
        (∀ m j, 1 ≤ (paperStateTraj s₀ β γ m).tau j ∧
          1 ≤ (paperStateTraj s₀ β γ m).eta j) ∧
        (∀ ω k, x ω k = plantState P (R.x0 i₀ ω) (u ω) (fun t ↦ R.w i₀ t ω) k) ∧
        (∀ ω k, xs ω k = sensorEstimate P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω)
          (u ω) (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) k) ∧
        (∀ ω k, xhat ω k = remoteEstimate P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω)
          0 (u ω) (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) β k) ∧
        (∀ ω k, u ω k = appliedControl P 0 (xhat ω) γ k) ∧
        (∀ i, MemLp (fun ω ↦ xhat ω 2 i) 2 μ) ∧
        P.Qw ≠ P.Qv.reindex (finCongr hnp.symm) (finCongr hnp.symm) ∧
        paperVHat P hnp (paperStateTraj s₀ β γ 2) ≠ expectedOuterProduct μ (fun ω ↦ xhat ω 2) ∧
        repairedVHat P (paperStateTraj s₀ β γ 2) = expectedOuterProduct μ (fun ω ↦ xhat ω 2)) ∧
    (∃ (P2 : LinearPlant) (s2 : AoiState P2.v),
      P2.v = 2 ∧ P2.phi ≠ 0 ∧ (∀ j, 1 ≤ s2.tau j ∧ 1 ≤ s2.eta j) ∧
      1 ≤ s2.tauAt 1 ∧ s2.tauAt 1 ≤ deltaIdx s2 0 1 ∧
      repairedDotE P2 s2 1 0 ≠ paperDotE P2 s2 1 0) := by
  refine ⟨?_, ?_⟩
  · let P := scalarPlant 2 (by norm_num); have hnp : P.n = P.p := rfl
    obtain ⟨Ω, mΩ, hNontriv, μ, R, hInit, hes_L2, hes_m, hes_c, hw, hv, hesW, _, hesV, hwV⟩ :=
      exists_singlePlant_realization P
    have : IsProbabilityMeasure μ := R.hProb
    obtain ⟨_, hGain, hErr, hZ⟩ := scalarPlant_two_kalman
    let i₀ : Fin (singlePlantNet P).N := ⟨0, (singlePlantNet P).hN⟩
    let β : ℕ → Bool := fun _ ↦ true; let γ : ℕ → Bool := fun _ ↦ true
    let s₀ : AoiState P.v := ⟨![1, 1], ![1, 1]⟩
    have hs₀_pos : ∀ j, 1 ≤ s₀.tau j ∧ 1 ≤ s₀.eta j := fun ⟨j, hj⟩ ↦ by
      have hv1 : P.v = 1 := rfl
      rw [hv1] at hj; interval_cases j <;> simp [s₀]
    let tup ω k := closedLoopTuple P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
      (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) β γ k
    let x ω k := (tup ω k).1; let xs ω k := (tup ω k).2.1
    let xhat ω k := (tup ω k).2.2.1; let u ω k := (tup ω k).2.2.2 ⟨0, P.hv⟩
    let H : Matrix (Fin ((singlePlantNet P).plants i₀).n)
      (Fin ((singlePlantNet P).plants i₀).n) ℝ := (1 / 2 : ℝ) • 1
    let es0 := R.es0 i₀; let w0 := R.w i₀ 0; let v1 := R.v i₀ 1
    have hA : P.A = 1 := rfl; have hC : P.C = 1 := rfl
    have hQw : P.Qw = 1 := rfl; have hQv : P.Qv = (2 : ℝ) • 1 := rfl
    have hxhat2 : ∀ ω, xhat ω 2 = H *ᵥ (es0 ω + w0 ω + v1 ω) := fun ω ↦ by
      obtain ⟨_, hxs1, hu1⟩ := scalar_tup1 (qv := 2) (by norm_num) (R.x0 i₀ ω) (es0 ω)
        (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) (β := β) (γ := γ) rfl rfl
      dsimp only [xhat, tup]; rw [closedLoopTuple_succ]
      dsimp only; rw [hxs1, hu1, hA, show P.B = 1 from rfl, show β 1 = true from rfl]
      ext i; simp [H, hGain, es0, w0, v1, Matrix.mulVec, dotProduct]; ring
    have h3 := vecMoments_add_three hes_L2 (hw 0).1 (hv 1).1 hes_m (hw 0).2.1 (hv 1).2.1
      (hesW 0) (hesV 0) (hwV 0 0)
    have hxhat2_L2 : ∀ i, MemLp (fun ω ↦ xhat ω 2 i) 2 μ := fun i ↦ by
      simp_rw [hxhat2]; exact memLp_mulVec H h3.1 i
    have hxhat2_mean : vecMean μ (fun ω ↦ xhat ω 2) = 0 := by
      rw [show (fun ω ↦ xhat ω 2) = fun ω ↦ H *ᵥ (es0 ω + w0 ω + v1 ω) from funext hxhat2,
        vecMean_mulVec H (fun i ↦ (h3.1 i).integrable one_le_two), h3.2.1, mulVec_zero]
    have hxhat2_cov : vecCov μ (fun ω ↦ xhat ω 2) = 1 := by
      have hsum : vecCov μ (fun ω ↦ es0 ω + w0 ω + v1 ω) = (4 : ℝ) • 1 := by
        rw [h3.2.2, hes_c, (hw 0).2.2, (hv 1).2.2, hErr, hQw, hQv]; ext i j; simp; ring
      rw [show (fun ω ↦ xhat ω 2) = fun ω ↦ H *ᵥ (es0 ω + w0 ω + v1 ω) from funext hxhat2,
        vecCov_mulVec H h3.1, hsum]; ext i j; simp [H]; ring
    have hOuter : expectedOuterProduct μ (fun ω ↦ xhat ω 2) = 1 := by
      rw [expectedOuterProduct_eq_vecCov_of_vecMean_zero hxhat2_L2 hxhat2_mean, hxhat2_cov]
    have hs2 : paperStateTraj s₀ β γ 2 = s₀ := by
      ext j <;> fin_cases j <;>
        simp [paperStateTraj, paperStateStep, paperTauUpdate, paperEtaUpdate, s₀, β, γ] <;> rfl
    have hphi : P.phi = 0 := by ext i j; simp [LinearPlant.phi_apply, hA, show P.B = 1 from rfl,
      show P.Ktilde = -1 from rfl]
    obtain ⟨ht0, ht1, he0, hDel⟩ := delta01_ones (by simp [P]) s₀ rfl rfl rfl
    have hD : tildeD P s₀ = (1 / 2 : ℝ) • 1 := by
      rw [tildeD_def, matrixD_def, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
        hphi, hA, hZ, show (1 : ℕ) - 1 = 0 from rfl, etaSum_self, deltaIdx_self, hDel, he0, ht1,
        ht0]; ext i j; simp; ring
    have hPaper : paperVHat P hnp (paperStateTraj s₀ β γ 2) = (3 / 4 : ℝ) • 1 := by
      rw [hs2, paperVHat_def P hnp s₀, show Finset.Ico 1 1 = ∅ from rfl, hD, hDel, ht0, hA, hC,
        hQw, hErr, hZ, hGain]; ext i j; simp [Matrix.reindex_apply]; ring
    have hRep : repairedVHat P (paperStateTraj s₀ β γ 2) = 1 := by
      rw [hs2, repairedVHat_def P s₀, show Finset.Ico 1 1 = ∅ from rfl, hD, hDel, ht0, hA, hC,
        hQw, hQv, hErr, hZ, hGain]; ext i j; simp; ring
    have hQne : P.Qw ≠ P.Qv.reindex (finCongr hnp.symm) (finCongr hnp.symm) := fun h ↦ by
      have h00 := congr_fun (congr_fun h 0) 0; rw [hQw, hQv] at h00
      simp [Matrix.reindex_apply] at h00
    have hVne : paperVHat P hnp (paperStateTraj s₀ β γ 2) ≠
        expectedOuterProduct μ (fun ω ↦ xhat ω 2) := by
      rw [hPaper, hOuter]; intro h; have h00 := congr_fun (congr_fun h 0) 0
      simp at h00; norm_num at h00
    have hcl := fun ω ↦ closedLoop_eq P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
      (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) β γ
    exact ⟨singlePlantNet P, Ω, mΩ, hNontriv, μ, R, rfl, rfl, hnp, 1, 1, β, γ, s₀, x, xs, xhat,
      u, Matrix.PosDef.one, Matrix.PosDef.one, hInit, hs₀_pos, paperStateTraj_pos hs₀_pos β γ,
      fun ω ↦ (hcl ω).1, fun ω ↦ (hcl ω).2.1, fun ω ↦ (hcl ω).2.2.1, fun ω ↦ (hcl ω).2.2.2,
      hxhat2_L2, hQne, hVne, hRep.trans hOuter.symm⟩
  · let P2 := deadbeatTwoPlant; let s2 : AoiState P2.v := ⟨![1, 1, 1], ![1, 1, 1]⟩
    have hs2_pos : ∀ j, 1 ≤ s2.tau j ∧ 1 ≤ s2.eta j := fun ⟨j, hj⟩ ↦ by
      have hv2 : P2.v = 2 := rfl
      rw [hv2] at hj; interval_cases j <;> simp [s2]
    obtain ⟨ht0, ht1, _, hDel⟩ := delta01_ones (by simp [P2]) s2 rfl rfl rfl
    refine ⟨P2, s2, rfl, fun h ↦ by
        simpa [LinearPlant.phi_apply, P2] using congr_fun (congr_fun h 0) 0,
      hs2_pos, ht1 ▸ le_rfl, by rw [ht1, hDel], fun heq ↦ ?_⟩
    rw [repairedDotE_def, paperDotE_def, hDel, ht0, ht1] at heq
    simp only [add_zero, Nat.sub_self, pow_zero, pow_one, mul_one] at heq
    have hSub : P2.A * (P2.errProp * (1 - P2.steadyGain * P2.C)) =
        P2.A * (1 - P2.steadyGain * P2.C) := by simpa [Matrix.mul_assoc] using sub_right_inj.mp heq
    have hA_det : IsUnit P2.A.det := by
      rw [show P2.A = !![1, 1; 0, 1] from rfl, Matrix.det_fin_two_of]; norm_num
    have h1 := ((Matrix.isUnit_iff_isUnit_det P2.A).mpr hA_det).mul_left_cancel hSub
    let S := Matrix.kalmanInnovationCov P2.C P2.priorSteadyCov P2.Qv
    have hS_pd : S.PosDef :=
      Matrix.posDef_kalmanInnovationCov P2.C P2.posSemidef_priorSteadyCov P2.hQv
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
    have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
    have hIKC : 1 - P2.steadyGain * P2.C = S⁻¹ := by
      have hC1 : P2.C = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
      have hQv1 : P2.Qv = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
      have hS_eq : S = P2.priorSteadyCov + 1 := by
        simp [S, Matrix.kalmanInnovationCov_def, hC1, hQv1]
      rw [LinearPlant.steadyGain_def, Matrix.kalmanGain_def,
        show P2.priorSteadyCov * P2.Cᵀ * S⁻¹ * P2.C = P2.priorSteadyCov * S⁻¹ by
          rw [hC1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]]
      calc (1 : Matrix (Fin 2) (Fin 2) ℝ) - P2.priorSteadyCov * S⁻¹
          = S * S⁻¹ - P2.priorSteadyCov * S⁻¹ := by rw [hS_inv]
        _ = (S - P2.priorSteadyCov) * S⁻¹ := by rw [Matrix.sub_mul]
        _ = 1 * S⁻¹ := by rw [hS_eq, add_sub_cancel_left]
        _ = S⁻¹ := Matrix.one_mul S⁻¹
    rw [hIKC] at h1
    have hZ_one : P2.errProp = 1 :=
      (isUnit_nonsing_inv_iff.mpr hS_pd.isUnit).mul_right_cancel (by simpa using h1)
    have hSchur := Matrix.isSchurStable_iff.mp P2.isSchurStable_errProp
    rw [hZ_one] at hSchur; simp only [one_pow] at hSchur
    exact one_ne_zero (tendsto_const_nhds_iff.mp hSchur)

/-- **Disproof 3 (delayed AoI shift check)**: Under the literal AoI update rules
from any positive initial AoI state `s₀`, `\tau_{k+1-\eta_k}^0 = \tau_{k+1-\eta_k}^1` fails at
`k = 2` on `β = γ = (false, true, false, ...)` without `ℕ`-subtraction clamping. -/
theorem control_variables_shift_false :
    ∃ (β γ : ℕ → Bool), ∀ (s₀ : AoiState 1), (∀ j, 1 ≤ s₀.tau j ∧ 1 ≤ s₀.eta j) →
      let sLit := paperStateTraj s₀ β γ; let k := 2; let t := k + 1 - (sLit k).eta 0
      (∀ m j, 1 ≤ (sLit m).tau j ∧ 1 ≤ (sLit m).eta j) ∧
      (sLit k).eta 0 ≤ k + 1 ∧ actuatorAoi 1 γ k ≤ k + 1 ∧
      (sLit t).tau 0 ≠ (sLit t).tau 1 ∧
      (sLit (k + 1 - actuatorAoi 1 γ k)).tau 0 ≠
        (sLit (k + 1 - actuatorAoi 1 γ k)).tau 1 := by
  refine ⟨fun k ↦ decide (k = 1), fun k ↦ decide (k = 1), fun s₀ hs₀ ↦ ?_⟩
  have hs1 : paperStateTraj s₀ (fun k ↦ decide (k = 1)) (fun k ↦ decide (k = 1)) 1 =
      paperStateStep s₀ false true := rfl
  have heta2 : (paperStateTraj s₀ (fun k ↦ decide (k = 1)) (fun k ↦ decide (k = 1)) 2).eta 0 =
      2 := by rw [paperStateTraj_succ, hs1]; simp
  have hact2 : actuatorAoi 1 (fun k ↦ decide (k = 1)) 2 = 2 := by simp [actuatorAoi_succ]
  refine ⟨paperStateTraj_pos hs₀ _ _, by rw [heta2]; omega, by rw [hact2]; omega, ?_, ?_⟩
  · rw [heta2, show 2 + 1 - 2 = 1 by omega, hs1]
    simp only [paperStateStep_tau, paperTauUpdate_zero, Bool.false_eq_true, ↓reduceIte]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, paperTauUpdate_succ]; simp
  · rw [hact2, show 2 + 1 - 2 = 1 by omega, hs1]
    simp only [paperStateStep_tau, paperTauUpdate_zero, Bool.false_eq_true, ↓reduceIte]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, paperTauUpdate_succ]; simp

/-- **Disproof 4 (Proposition 2, `Manuscript.tex:606`)**:
For `v ≥ 2` on a genuine 2-step deadbeat plant, the literal `dotF` sign `+ checkF` disagrees with
`repairedDotF` (`- checkF`), because `sensorError_sub` (`Manuscript.tex:234–240`) enters with `-`.
-/
theorem dotF_literal_sign_false :
    ∃ (P2 : LinearPlant) (s2 : AoiState P2.v),
      P2.v = 2 ∧ P2.phi ≠ 0 ∧ (∀ j, 1 ≤ s2.tau j ∧ 1 ≤ s2.eta j) ∧
      deltaIdx s2 1 2 = 1 ∧ repairedDotF P2 s2 1 0 ≠ dotF P2 s2 1 0 := by
  let P2 := deadbeatTwoPlant
  let s2 : AoiState P2.v := ⟨![1, 1, 1], ![1, 1, 1]⟩
  have hs2_pos : ∀ j, 1 ≤ s2.tau j ∧ 1 ≤ s2.eta j := fun ⟨j, hj⟩ ↦ by
    have hv2 : P2.v = 2 := rfl
    rw [hv2] at hj; interval_cases j <;> simp [s2]
  have hDel : deltaIdx s2 1 2 = 1 := by
    rw [deltaIdx_apply s2 (by norm_num) (by simp [P2]), show Finset.Ico 1 2 = {1} from rfl,
      Finset.sum_singleton, AoiState.etaAt_of_lt _ (by simp [P2])]
    rfl
  refine ⟨P2, s2, rfl, fun h ↦ by
      simpa [LinearPlant.phi_apply, P2] using congr_fun (congr_fun h 0) 0, hs2_pos, hDel,
    fun heq ↦ ?_⟩
  have hdiff : dotF P2 s2 1 0 - repairedDotF P2 s2 1 0 = (2 : ℝ) • checkF P2 s2 1 0 := by
    rw [dotF_def, repairedDotF_def]; ext i j; simp; ring
  have hzero : (2 : ℝ) • checkF P2 s2 1 0 = 0 := by rw [← hdiff, heq, sub_self]
  have hcf0 : checkF P2 s2 1 0 = 0 := by
    simpa using congrArg ((2 : ℝ)⁻¹ • ·) hzero
  have hprior_pd : P2.priorSteadyCov.PosDef := by
    rw [P2.priorSteadyCov_eq, add_comm, show P2.Qw = 1 from rfl]
    exact Matrix.PosDef.one.add_posSemidef
      (by simpa using P2.posSemidef_steadyErrCov.mul_mul_conjTranspose_same P2.A)
  have hS_pd : (Matrix.kalmanInnovationCov P2.C P2.priorSteadyCov P2.Qv).PosDef :=
    Matrix.posDef_kalmanInnovationCov P2.C P2.posSemidef_priorSteadyCov P2.hQv
  have hGain_unit : IsUnit P2.steadyGain := by
    rw [LinearPlant.steadyGain_def, Matrix.kalmanGain_def,
      show P2.C = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.transpose_one, Matrix.mul_one]
    exact hprior_pd.isUnit.mul (isUnit_nonsing_inv_iff.mpr hS_pd.isUnit)
  have hcf_eq : checkF P2 s2 1 0 = ((P2.A - P2.phi) * P2.A) * P2.steadyGain := by
    rw [checkF_def, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
      show (1 : ℕ) - 1 = 0 from rfl, etaSum_self, deltaIdx_self, add_zero, pow_zero,
      AoiState.etaAt_of_lt _ (by simp [P2]), AoiState.tauAt_of_lt _ (by simp [P2])]
    change (1 : Matrix _ _ _) * (P2.A ^ 1 - P2.phi ^ 1) * P2.A ^ 1 * (1 : Matrix _ _ _) *
      P2.steadyGain = _
    simp [Matrix.mul_assoc]
  rw [hcf_eq] at hcf0
  have hM0 : (P2.A - P2.phi) * P2.A = 0 := hGain_unit.mul_left_eq_zero.mp hcf0
  have h10 := congr_fun (congr_fun hM0 1) 0
  simp [P2, LinearPlant.phi_apply, Matrix.mul_apply] at h10

end Papers.arxiv_2109_12562
