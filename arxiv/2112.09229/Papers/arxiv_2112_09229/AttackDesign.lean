module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Hafiz Malik, Masoud
   Abbaszadeh, "Generation of Wheel Lockup Attacks on Nonlinear Dynamics of Vehicle Traction",
   arXiv:2112.09229 (v1), https://arxiv.org/abs/2112.09229. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Nonautonomous.PredefinedTimeStability.DomainStability
public import PaperLib.Dynamics.Nonautonomous.PredefinedTimeStability.Lyapunov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2112_09229.TractionModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predefined-Time Wheel Lockup Attack Policies and Stability Proofs

Formalization of Step 1 of Section 5 of Mohammadi, Malik, and
Abbaszadeh, *Generation of Wheel Lockup Attacks on Nonlinear Dynamics of Vehicle Traction*
(`arXiv:2112.09229v2`):

1. **Canonical Euclidean state space and set-distance bridge**:
   Embeds `SlipState` `(v, λ)` canonically into `EuclideanSpace ℝ (Fin 2)` (`slipStateToVec`,
   `vecToSlipState`), defines the speed-bounded braking domain `vecBrakingDomain` and lockup
   manifold `vecLockupManifold`, and proves the exact point-to-set distance identity
   `Metric.infDist x (vecLockupManifold vMin vMax) = |x 1 - 1| = |lockupError (x 1)|`
   whenever `x 0 ∈ Set.Icc vMin vMax`.
2. **Predefined-time feedback laws and attack policies**:
   Formalizes the predefined-time feedback laws `unpVanishing`, `unpNonvanishing`,
   `un1Nonvanishing`, the feedforward-compensated attack torque `attackTorqueNoDob`, and the sharp
   gain bounds `kStarPrime` and `kStar` using `frictionAbsMax` (`sup_{[0,1]} |μ|`,
   `sup_{[0,1]} |μ̂|`) and `|nuHat|` to repair the sign assumption omitted in Remark `\ref{rem:mu}`
   and Proposition 2.
3. **Closed-loop dynamics and Propositions 1–3**:
   Derives the exact closed-loop slip derivatives (`prop1SlipDeriv_eq`, `prop2SlipDeriv_eq`,
   `prop3SlipDeriv_eq`) from `\eqref{eq:tractionDyn2}` and
   `\eqref{eq:attPolicyNoDob}`/`\eqref{eq:attPolicyNoDob3}`, and proves lockup-manifold reaching,
   Lyapunov monotonicity, local Lyapunov stability, `Dynamics.IsGloballyFixedTimeStableDomain`,
   and `Dynamics.IsPredefinedTimeStableOn` on `EuclideanSpace ℝ (Fin 2)` for Propositions 1, 2
   (for arbitrary $T_c > 0$ and $p > 0$), and 3, plus the nonnegative-parameter specializations
   (`prop1_of_nonneg`, `prop2_of_nonneg`, `prop3_of_nonneg`).
4. **Genuine counterexamples for Section 5 sign discrepancies**:
   Exhibits `prop1_naive_kStarPrime_counterexample` (where negative $\mu \equiv -1$ makes
   `kStarPrimeNonneg < 0`, violating $|\Delta_e| \le k^{*\prime}|e_L|$ and allowing $k < 0$ with
   $\dot{\lambda} < 0$ on $[3/4, 1)$) and `prop2_naive_kStar_counterexample` (where negative
   $\hat{\mu} \equiv -15$ makes `kStarNonneg < 0`, allowing $k_a = 0$ with $\dot{\lambda} \le -4$
   on $[1/2, 1)$).

## Main declarations

- `slipStateToVec`, `vecToSlipState`, `brakingDomainBounded`, `vecBrakingDomain`,
  `vecLockupManifold`, `setDist_vecLockupManifold_eq`.
- `unpVanishing`, `unpNonvanishing`, `un1Nonvanishing`, `attackTorqueNoDob`, `kStarPrime`,
  `kStar`, `kStarPrimeNonneg`, `kStarNonneg`.
- `prop1SlipDeriv`, `prop2SlipDeriv`, `prop3SlipDeriv`, `prop1VecField`, `prop2VecField`,
  `prop3VecField`.
- `prop1_trajectory_reaching`, `prop1`, `prop1_predefinedTime`, `prop1_of_nonneg`,
  `prop2_trajectory_reaching`, `prop2`, `prop2_predefinedTime`, `prop2_of_nonneg`,
  `prop3_trajectory_reaching`, `prop3`, `prop3_predefinedTime`, `prop3_of_nonneg`.
- `prop1_naive_kStarPrime_counterexample`, `prop2_naive_kStar_counterexample`.

## Source correspondence

From `arXiv:2112.09229v2`, `section/AttackDesign.tex`:
- `\eqref{eq:phip}`–`\eqref{eq:phi1}`: `Dynamics.phiP`, `Dynamics.phiOne`.
- `\eqref{eq:speedBound}`: `brakingDomainBounded`, `vecBrakingDomain`.
- `\eqref{eq:attPolicyNoDob}`, `\eqref{eq:errorDyn0}`:
  `unpVanishing`, `attackTorqueNoDob`, `kStarPrime`, `prop1`, `prop1_predefinedTime`.
- `\label{prop:prop2}`, `\eqref{eq:kBound}`, `\eqref{eq:errorDyn2}`, `\eqref{eq:kbound2}`:
  `unpNonvanishing`, `kStar`, `prop2`, `prop2_predefinedTime`.
- `\eqref{eq:attPolicyNoDob3}`, `\label{prop:prop3}`:
  `un1Nonvanishing`, `prop3`, `prop3_predefinedTime`.

## Formalization Notes

Propositions 1 and 2 (`\label{prop:prop1}`, `\eqref{eq:kBound}`) assume only
continuity of `mu, muHat : [0, 1] → ℝ` and arbitrary `nuHat : ℝ`, yet write `mu_max`,
`muHat_max`, and `nuHat` instead of `frictionAbsMax mu`, `frictionAbsMax muHat`, and `|nuHat|`.
`prop1_naive_kStarPrime_counterexample` and `prop2_naive_kStar_counterexample` exhibit genuine
counterexamples when `mu` or `muHat` is negative; `kStarPrime` and `kStar` repair the bounds
unconditionally and match `kStarPrimeNonneg`/`kStarNonneg` when `mu, muHat, nuHat ≥ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2112_09229

open PaperLib
open PaperLib.Dynamics Filter Metric Set
open scoped Topology

/-! ### 1. Euclidean State Space and Lockup Manifold Distance Bridge -/

/-- Canonical embedding of a `(v, λ)` traction slip state into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def slipStateToVec (s : SlipState) : EuclideanSpace ℝ (Fin 2) :=
  !₂[s.v, s.slip]

@[simp]
lemma slipStateToVec_zero (s : SlipState) : (slipStateToVec s) 0 = s.v :=
  rfl

@[simp]
lemma slipStateToVec_one (s : SlipState) : (slipStateToVec s) 1 = s.slip :=
  rfl

/-- Canonical projection from `EuclideanSpace ℝ (Fin 2)` to `SlipState`. -/
def vecToSlipState (x : EuclideanSpace ℝ (Fin 2)) : SlipState :=
  ⟨x 0, x 1⟩

@[simp]
lemma vecToSlipState_v (x : EuclideanSpace ℝ (Fin 2)) : (vecToSlipState x).v = x 0 :=
  rfl

@[simp]
lemma vecToSlipState_slip (x : EuclideanSpace ℝ (Fin 2)) : (vecToSlipState x).slip = x 1 :=
  rfl

@[simp]
lemma vecToSlipState_slipStateToVec (s : SlipState) :
    vecToSlipState (slipStateToVec s) = s := by
  ext <;> rfl

@[simp]
lemma slipStateToVec_vecToSlipState (x : EuclideanSpace ℝ (Fin 2)) :
    slipStateToVec (vecToSlipState x) = x := by
  ext i
  fin_cases i <;> rfl

/-- Speed-bounded braking domain
$\mathcal{D}_b(v_{\min}, v_{\max}) = \{(v, \lambda) \mid v \in [v_{\min}, v_{\max}],\;
\lambda \in [0, 1]\}$. -/
def brakingDomainBounded (vMin vMax : ℝ) : Set SlipState :=
  {s | s.v ∈ Set.Icc vMin vMax ∧ s.slip ∈ Set.Icc 0 1}

@[simp]
lemma mem_brakingDomainBounded_iff (vMin vMax : ℝ) (s : SlipState) :
    s ∈ brakingDomainBounded vMin vMax ↔ s.v ∈ Set.Icc vMin vMax ∧ s.slip ∈ Set.Icc 0 1 :=
  Iff.rfl

lemma brakingDomainBounded_subset_brakingDomain {vMin vMax : ℝ} (hvMin : 0 < vMin) :
    brakingDomainBounded vMin vMax ⊆ brakingDomain := fun _ hs ↦
  ⟨lt_of_lt_of_le hvMin hs.1.1, hs.2⟩

/-- Speed-bounded braking domain in `EuclideanSpace ℝ (Fin 2)`. -/
def vecBrakingDomain (vMin vMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc vMin vMax ∧ x 1 ∈ Set.Icc 0 1}

@[simp]
lemma mem_vecBrakingDomain_iff (vMin vMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ vecBrakingDomain vMin vMax ↔ x 0 ∈ Set.Icc vMin vMax ∧ x 1 ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Speed-bounded wheel lockup manifold
$\mathcal{W}_b^L(v_{\min}, v_{\max}) = \{(v, \lambda) \in \mathcal{D}_b \mid
v \in [v_{\min}, v_{\max}],\; \lambda = 1\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
def vecLockupManifold (vMin vMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc vMin vMax ∧ x 1 = 1}

@[simp]
lemma mem_vecLockupManifold_iff (vMin vMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ vecLockupManifold vMin vMax ↔ x 0 ∈ Set.Icc vMin vMax ∧ x 1 = 1 :=
  Iff.rfl

lemma vecLockupManifold_nonempty {vMin vMax : ℝ} (hv : vMin ≤ vMax) :
    (vecLockupManifold vMin vMax).Nonempty :=
  ⟨!₂[vMin, 1], ⟨left_mem_Icc.mpr hv, rfl⟩⟩

lemma isClosed_vecLockupManifold (vMin vMax : ℝ) :
    IsClosed (vecLockupManifold vMin vMax) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma dist_euclideanTwo_eq (x z : EuclideanSpace ℝ (Fin 2)) :
    dist x z = √((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma abs_sub_one_le_dist_mem_vecLockupManifold
    {vMin vMax : ℝ} {x z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ vecLockupManifold vMin vMax) :
    |x 1 - 1| ≤ dist x z := by
  rw [dist_euclideanTwo_eq, hz.2]
  calc
    |x 1 - 1| = √((x 1 - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((x 0 - z 0) ^ 2 + (x 1 - 1) ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Exact Euclidean point-to-set distance to `vecLockupManifold vMin vMax` when
`x 0 ∈ Set.Icc vMin vMax`: $\mathrm{dist}(x, \mathcal{W}_b^L) = |x_1 - 1| = |e_L(x_1)|$. -/
theorem setDist_vecLockupManifold_eq {vMin vMax : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Icc vMin vMax) :
    Metric.infDist x (vecLockupManifold vMin vMax) = |x 1 - 1| := by
  have hv : vMin ≤ vMax := hx.1.trans hx.2
  refine le_antisymm ?_ ?_
  · let z : EuclideanSpace ℝ (Fin 2) := !₂[x 0, 1]
    have hz : z ∈ vecLockupManifold vMin vMax := ⟨hx, rfl⟩
    have hle : Metric.infDist x (vecLockupManifold vMin vMax) ≤ dist x z :=
      Metric.infDist_le_dist_of_mem hz
    have hdz : dist x z = |x 1 - 1| := by
      rw [dist_euclideanTwo_eq]
      change √((x 0 - x 0) ^ 2 + (x 1 - 1) ^ 2) = |x 1 - 1|
      rw [sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    exact hdz ▸ hle
  · exact (Metric.le_infDist (vecLockupManifold_nonempty hv)).2 fun z hz ↦
      abs_sub_one_le_dist_mem_vecLockupManifold hz

/-- On `vecBrakingDomain`, `Metric.infDist` to `vecLockupManifold` equals `|lockupError (x 1)|`. -/
lemma setDist_vecLockupManifold_of_mem {vMin vMax : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ vecBrakingDomain vMin vMax) :
    Metric.infDist x (vecLockupManifold vMin vMax) = |lockupError (x 1)| :=
  setDist_vecLockupManifold_eq hx.1

/-- For any state `(v, λ)` with `v ∈ [vMin, vMax]`, membership in `vecLockupManifold` is
equivalent to `|x 1 - 1| = 0`. -/
lemma mem_vecLockupManifold_of_v_mem {vMin vMax : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Icc vMin vMax) :
    x ∈ vecLockupManifold vMin vMax ↔ x 1 = 1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-! ### 2. Attack Feedback Laws and Gain Bounds -/

/-- Predefined-time continuous feedback law for Proposition 1:
$u_{np}^a(e_L) = -(1/T_c + k p) \Phi_p(e_L)$. -/
noncomputable def unpVanishing (Tc k p eL : ℝ) : ℝ :=
  -(1 / Tc + k * p) * Dynamics.phiP p eL

@[simp]
lemma unpVanishing_def (Tc k p eL : ℝ) :
    unpVanishing Tc k p eL = -(1 / Tc + k * p) * Dynamics.phiP p eL :=
  rfl

/-- Predefined-time discontinuous feedback law for Proposition 2:
$u_{np}^a(e_L) = -k_a\,\mathrm{sign}(e_L) - (1/T_c)\Phi_p(e_L)$. -/
noncomputable def unpNonvanishing (Tc ka p eL : ℝ) : ℝ :=
  -ka * Real.sign eL - (1 / Tc) * Dynamics.phiP p eL

@[simp]
lemma unpNonvanishing_def (Tc ka p eL : ℝ) :
    unpNonvanishing Tc ka p eL = -ka * Real.sign eL - (1 / Tc) * Dynamics.phiP p eL :=
  rfl

lemma unpNonvanishing_eq_standard (Tc ka p eL : ℝ) :
    unpNonvanishing Tc ka p eL = -(1 / Tc) * Dynamics.phiP p eL - ka * Real.sign eL := by
  rw [unpNonvanishing_def]
  ring

/-- Predefined-time single-term sliding-mode feedback law for Proposition 3: $u_{n1}^a(e_L) =
-(1/T_c + k_a)\Phi_1(e_L)$. -/
noncomputable def un1Nonvanishing (Tc ka eL : ℝ) : ℝ :=
  -(1 / Tc + ka) * Dynamics.phiOne eL

@[simp]
lemma un1Nonvanishing_def (Tc ka eL : ℝ) :
    un1Nonvanishing Tc ka eL = -(1 / Tc + ka) * Dynamics.phiOne eL :=
  rfl

/-- Static brake attack policy `\eqref{eq:attPolicyNoDob}` / `\eqref{eq:attPolicyNoDob3}` without
NDOB compensation: $\hat{\Upsilon}_a = \frac{v}{g_\alpha} u + \hat{\nu} \hat{\mu}(\lambda)$. -/
noncomputable def attackTorqueNoDob (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ)
    (u v slip : ℝ) : ℝ :=
  (v / gAlpha) * u + nuHat * muHat slip

@[simp]
lemma attackTorqueNoDob_def (gAlpha nuHat : ℝ) (muHat : ℝ → ℝ) (u v slip : ℝ) :
    attackTorqueNoDob gAlpha nuHat muHat u v slip =
      (v / gAlpha) * u + nuHat * muHat slip :=
  rfl

/-- Sharp vanishing-perturbation gain threshold (repaired with `frictionAbsMax`):
$k^{*\prime} = \frac{M g_\alpha \|\mu\|_\infty + \bar{\Delta}_v}{M v_{\min}}$. -/
noncomputable def kStarPrime (p : QuarterCarParams) (mu : ℝ → ℝ) (dvBar vMin : ℝ) : ℝ :=
  (p.M * p.gAlpha * frictionAbsMax mu + dvBar) / (p.M * vMin)

@[simp]
lemma kStarPrime_def (p : QuarterCarParams) (mu : ℝ → ℝ) (dvBar vMin : ℝ) :
    kStarPrime p mu dvBar vMin =
      (p.M * p.gAlpha * frictionAbsMax mu + dvBar) / (p.M * vMin) :=
  rfl

/-- Paper's literal gain threshold `k^{*\prime}` using `frictionMax` (coinciding with `kStarPrime`
whenever $\mu \ge 0$ on $[0, 1]$). -/
noncomputable def kStarPrimeNonneg (p : QuarterCarParams) (mu : ℝ → ℝ) (dvBar vMin : ℝ) : ℝ :=
  (p.M * p.gAlpha * frictionMax mu + dvBar) / (p.M * vMin)

@[simp]
lemma kStarPrimeNonneg_def (p : QuarterCarParams) (mu : ℝ → ℝ) (dvBar vMin : ℝ) :
    kStarPrimeNonneg p mu dvBar vMin =
      (p.M * p.gAlpha * frictionMax mu + dvBar) / (p.M * vMin) :=
  rfl

lemma kStarPrime_eq_nonneg {p : QuarterCarParams} {mu : ℝ → ℝ} (dvBar vMin : ℝ)
    (hmu_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mu x) :
    kStarPrime p mu dvBar vMin = kStarPrimeNonneg p mu dvBar vMin := by
  simp [frictionAbsMax_eq_frictionMax_of_nonneg hmu_nonneg]

lemma kStarPrime_nonneg {p : QuarterCarParams} {mu : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) {dvBar vMin : ℝ}
    (hdv : 0 ≤ dvBar) (hvMin : 0 < vMin) :
    0 ≤ kStarPrime p mu dvBar vMin := by
  have h1 : 0 ≤ p.M * p.gAlpha * frictionAbsMax mu :=
    mul_nonneg (mul_pos p.hM p.hgAlpha).le (frictionAbsMax_nonneg hmu)
  exact div_nonneg (add_nonneg h1 hdv) (mul_pos p.hM hvMin).le

/-- Sharp non-vanishing-perturbation gain threshold (`\eqref{eq:kBound}` repaired with absolute
values): $k^* = \frac{M g_\alpha \|\mu\|_\infty + \bar{\Delta}_v}{M v_{\min}} +
\frac{g_\alpha}{v_{\min}}\!\left(|\hat{\nu}| \|\hat{\mu}\|_\infty + \nu \|\mu\|_\infty +
\frac{r \bar{\Delta}_w}{J g_\alpha}\right)$. -/
noncomputable def kStar (p : QuarterCarParams) (mu muHat : ℝ → ℝ)
    (nuHat dvBar dwBar vMin : ℝ) : ℝ :=
  kStarPrime p mu dvBar vMin +
    (p.gAlpha / vMin) *
      (|nuHat| * frictionAbsMax muHat + p.inertiaRatio * frictionAbsMax mu +
        p.r * dwBar / (p.J * p.gAlpha))

@[simp]
lemma kStar_def (p : QuarterCarParams) (mu muHat : ℝ → ℝ)
    (nuHat dvBar dwBar vMin : ℝ) :
    kStar p mu muHat nuHat dvBar dwBar vMin =
      kStarPrime p mu dvBar vMin +
        (p.gAlpha / vMin) *
          (|nuHat| * frictionAbsMax muHat + p.inertiaRatio * frictionAbsMax mu +
            p.r * dwBar / (p.J * p.gAlpha)) :=
  rfl

/-- Paper's literal gain threshold `\eqref{eq:kBound}` using `frictionMax` and `nuHat`
(coinciding with `kStar` whenever $\mu \ge 0$, $\hat{\mu} \ge 0$, and $\hat{\nu} \ge 0$). -/
noncomputable def kStarNonneg (p : QuarterCarParams) (mu muHat : ℝ → ℝ)
    (nuHat dvBar dwBar vMin : ℝ) : ℝ :=
  kStarPrimeNonneg p mu dvBar vMin +
    (p.gAlpha / vMin) *
      (nuHat * frictionMax muHat + p.inertiaRatio * frictionMax mu +
        p.r * dwBar / (p.J * p.gAlpha))

@[simp]
lemma kStarNonneg_def (p : QuarterCarParams) (mu muHat : ℝ → ℝ)
    (nuHat dvBar dwBar vMin : ℝ) :
    kStarNonneg p mu muHat nuHat dvBar dwBar vMin =
      kStarPrimeNonneg p mu dvBar vMin +
        (p.gAlpha / vMin) *
          (nuHat * frictionMax muHat + p.inertiaRatio * frictionMax mu +
            p.r * dwBar / (p.J * p.gAlpha)) :=
  rfl

lemma kStar_eq_nonneg {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    {nuHat : ℝ} (dvBar dwBar vMin : ℝ)
    (hmu_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mu x)
    (hmuHat_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ muHat x)
    (hnuHat : 0 ≤ nuHat) :
    kStar p mu muHat nuHat dvBar dwBar vMin =
      kStarNonneg p mu muHat nuHat dvBar dwBar vMin := by
  simp [frictionAbsMax_eq_frictionMax_of_nonneg hmu_nonneg,
    frictionAbsMax_eq_frictionMax_of_nonneg hmuHat_nonneg, abs_of_nonneg hnuHat]

lemma kStar_nonneg {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    {nuHat dvBar dwBar vMin : ℝ} (hdv : 0 ≤ dvBar) (hdw : 0 ≤ dwBar) (hvMin : 0 < vMin) :
    0 ≤ kStar p mu muHat nuHat dvBar dwBar vMin := by
  have hk0 : 0 ≤ kStarPrime p mu dvBar vMin := kStarPrime_nonneg hmu hdv hvMin
  have h1 : 0 ≤ |nuHat| * frictionAbsMax muHat :=
    mul_nonneg (abs_nonneg _) (frictionAbsMax_nonneg hmuHat)
  have h2 : 0 ≤ p.inertiaRatio * frictionAbsMax mu :=
    mul_nonneg p.inertiaRatio_pos.le (frictionAbsMax_nonneg hmu)
  have h3 : 0 ≤ p.r * dwBar / (p.J * p.gAlpha) :=
    div_nonneg (mul_nonneg p.hr.le hdw) (mul_pos p.hJ p.hgAlpha).le
  have h4 : 0 ≤ (p.gAlpha / vMin) *
      (|nuHat| * frictionAbsMax muHat + p.inertiaRatio * frictionAbsMax mu +
        p.r * dwBar / (p.J * p.gAlpha)) :=
    mul_nonneg (div_pos p.hgAlpha hvMin).le (add_nonneg (add_nonneg h1 h2) h3)
  exact add_nonneg hk0 h4

/-! ### 3. Closed-Loop Perturbation Expressions and Bounds -/

/-- Vanishing perturbation `\eqref{eq:errorDyn0}` acting on the lockup error dynamics in
Proposition 1: $\Delta_e = \frac{g_\alpha}{v} e_L \{\mu(\lambda) + \Upsilon_{\Delta, v}\}$. -/
noncomputable def prop1ErrorPert (p : QuarterCarParams) (mu : ℝ → ℝ) (dv : ℝ → ℝ → ℝ)
    (t v slip : ℝ) : ℝ :=
  (p.gAlpha / v) * lockupError slip * (mu slip + dimlessForceDist p (dv t v))

@[simp]
lemma prop1ErrorPert_def (p : QuarterCarParams) (mu : ℝ → ℝ) (dv : ℝ → ℝ → ℝ)
    (t v slip : ℝ) :
    prop1ErrorPert p mu dv t v slip =
      (p.gAlpha / v) * lockupError slip * (mu slip + dimlessForceDist p (dv t v)) :=
  rfl

/-- Non-vanishing perturbation `\eqref{eq:kbound2}` acting on the lockup error dynamics in
Propositions 2 and 3:
$\Delta_e' = \frac{g_\alpha}{v} e_L \{\mu(\lambda) + \Upsilon_{\Delta, v}\} +
\frac{g_\alpha}{v}\{\hat{\nu}\hat{\mu}(\lambda) - \nu\mu(\lambda)\} +
\frac{g_\alpha}{v}\Upsilon_{\Delta, w}$. -/
noncomputable def prop2ErrorPert (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (t v slip : ℝ) : ℝ :=
  prop1ErrorPert p mu dv t v slip +
    (p.gAlpha / v) * (nuHat * muHat slip - p.inertiaRatio * mu slip) +
    (p.gAlpha / v) * dimlessTorqueDist p (dw t (v * (1 - slip) / p.r))

@[simp]
lemma prop2ErrorPert_def (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (t v slip : ℝ) :
    prop2ErrorPert p mu muHat nuHat dv dw t v slip =
      prop1ErrorPert p mu dv t v slip +
        (p.gAlpha / v) * (nuHat * muHat slip - p.inertiaRatio * mu slip) +
        (p.gAlpha / v) * dimlessTorqueDist p (dw t (v * (1 - slip) / p.r)) :=
  rfl

lemma abs_prop1ErrorPert_le
    {p : QuarterCarParams} {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1))
    {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin : ℝ} (hvMin : 0 < vMin)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {t v slip : ℝ} (hv : vMin ≤ v) (hslip : slip ∈ Set.Icc (0 : ℝ) 1) :
    |prop1ErrorPert p mu dv t v slip| ≤
      kStarPrime p mu dvBar vMin * |lockupError slip| := by
  have hv_pos : 0 < v := lt_of_lt_of_le hvMin hv
  have hmem_s : (⟨v, slip⟩ : SlipState) ∈ brakingDomain := ⟨hv_pos, hslip⟩
  have hmem_om : slipToOmega p.r ⟨v, slip⟩ ∈ brakingDomainOmega p.r :=
    slipToOmega_mem_brakingDomainOmega p.hr hmem_s
  have hdv_bound : |dv t v| ≤ dvBar := (hd t v (slipToOmega p.r ⟨v, slip⟩).omega hmem_om).1
  have hmu_bound : |mu slip| ≤ frictionAbsMax mu := abs_le_frictionAbsMax_of_mem_Icc hmu hslip
  have hMg_pos : 0 < p.M * p.gAlpha := mul_pos p.hM p.hgAlpha
  have hsum : (p.gAlpha / v) * |mu slip + dimlessForceDist p (dv t v)| ≤
      kStarPrime p mu dvBar vMin := by
    have hinv_le : 1 / v ≤ 1 / vMin := one_div_le_one_div_of_le hvMin hv
    have htri : |mu slip + dimlessForceDist p (dv t v)| ≤
        frictionAbsMax mu + dvBar / (p.M * p.gAlpha) := by
      have hfd : |dimlessForceDist p (dv t v)| ≤ dvBar / (p.M * p.gAlpha) := by
        rw [dimlessForceDist_def, abs_div, abs_of_pos hMg_pos]
        exact div_le_div_of_nonneg_right hdv_bound hMg_pos.le
      exact (abs_add_le _ _).trans (add_le_add hmu_bound hfd)
    have hcoeff_le : p.gAlpha / v ≤ p.gAlpha / vMin := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_le) p.hgAlpha.le
    have hterm_nonneg : 0 ≤ frictionAbsMax mu + dvBar / (p.M * p.gAlpha) :=
      add_nonneg (frictionAbsMax_nonneg hmu)
        (div_nonneg ((abs_nonneg _).trans hdv_bound) hMg_pos.le)
    calc
      (p.gAlpha / v) * |mu slip + dimlessForceDist p (dv t v)|
        ≤ (p.gAlpha / v) * (frictionAbsMax mu + dvBar / (p.M * p.gAlpha)) :=
            mul_le_mul_of_nonneg_left htri (div_pos p.hgAlpha hv_pos).le
      _ ≤ (p.gAlpha / vMin) * (frictionAbsMax mu + dvBar / (p.M * p.gAlpha)) :=
            mul_le_mul_of_nonneg_right hcoeff_le hterm_nonneg
      _ = kStarPrime p mu dvBar vMin := by
            rw [kStarPrime_def]
            field_simp [p.M_ne_zero, p.gAlpha_ne_zero, hvMin.ne']
  rw [prop1ErrorPert_def, abs_mul, abs_mul, abs_of_pos (div_pos p.hgAlpha hv_pos), mul_right_comm]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

lemma abs_prop2ErrorPert_le
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    {nuHat : ℝ} {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin : ℝ} (hvMin : 0 < vMin)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {t v slip : ℝ} (hv : vMin ≤ v) (hslip : slip ∈ Set.Icc (0 : ℝ) 1) :
    |prop2ErrorPert p mu muHat nuHat dv dw t v slip| ≤
      kStar p mu muHat nuHat dvBar dwBar vMin := by
  have hv_pos : 0 < v := lt_of_lt_of_le hvMin hv
  have hmem_s : (⟨v, slip⟩ : SlipState) ∈ brakingDomain := ⟨hv_pos, hslip⟩
  have hmem_om : slipToOmega p.r ⟨v, slip⟩ ∈ brakingDomainOmega p.r :=
    slipToOmega_mem_brakingDomainOmega p.hr hmem_s
  have hdw_bound : |dw t (v * (1 - slip) / p.r)| ≤ dwBar :=
    (hd t v (v * (1 - slip) / p.r) hmem_om).2
  have h1 : |prop1ErrorPert p mu dv t v slip| ≤ kStarPrime p mu dvBar vMin := by
    have h := abs_prop1ErrorPert_le hmu hvMin hd (t := t) hv hslip
    have heL : |lockupError slip| ≤ 1 := abs_lockupError_le_one_of_mem_Icc hslip
    have hk_nonneg : 0 ≤ kStarPrime p mu dvBar vMin :=
      kStarPrime_nonneg hmu ((abs_nonneg _).trans
        (hd t v (v * (1 - slip) / p.r) hmem_om).1) hvMin
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left heL hk_nonneg)
  have hinv_le : p.gAlpha / v ≤ p.gAlpha / vMin := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (by simpa [one_div] using one_div_le_one_div_of_le hvMin hv) p.hgAlpha.le
  have h2 : |(p.gAlpha / v) * (nuHat * muHat slip - p.inertiaRatio * mu slip)| ≤
      (p.gAlpha / vMin) *
        (|nuHat| * frictionAbsMax muHat + p.inertiaRatio * frictionAbsMax mu) := by
    rw [abs_mul, abs_of_pos (div_pos p.hgAlpha hv_pos)]
    have hdiff : |nuHat * muHat slip - p.inertiaRatio * mu slip| ≤
        |nuHat| * frictionAbsMax muHat + p.inertiaRatio * frictionAbsMax mu := by
      have hA : |nuHat * muHat slip| ≤ |nuHat| * frictionAbsMax muHat := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_frictionAbsMax_of_mem_Icc hmuHat hslip)
          (abs_nonneg _)
      have hB : |p.inertiaRatio * mu slip| ≤ p.inertiaRatio * frictionAbsMax mu := by
        rw [abs_mul, abs_of_pos p.inertiaRatio_pos]
        exact mul_le_mul_of_nonneg_left (abs_le_frictionAbsMax_of_mem_Icc hmu hslip)
          p.inertiaRatio_pos.le
      exact (abs_sub _ _).trans (add_le_add hA hB)
    have hnonneg : 0 ≤ |nuHat| * frictionAbsMax muHat + p.inertiaRatio * frictionAbsMax mu :=
      add_nonneg (mul_nonneg (abs_nonneg _) (frictionAbsMax_nonneg hmuHat))
        (mul_nonneg p.inertiaRatio_pos.le (frictionAbsMax_nonneg hmu))
    exact (mul_le_mul_of_nonneg_left hdiff (div_pos p.hgAlpha hv_pos).le).trans
      (mul_le_mul_of_nonneg_right hinv_le hnonneg)
  have h3 : |(p.gAlpha / v) * dimlessTorqueDist p (dw t (v * (1 - slip) / p.r))| ≤
      (p.gAlpha / vMin) * (p.r * dwBar / (p.J * p.gAlpha)) := by
    have hJg_pos : 0 < p.J * p.gAlpha := mul_pos p.hJ p.hgAlpha
    have htd : |dimlessTorqueDist p (dw t (v * (1 - slip) / p.r))| ≤
        p.r * dwBar / (p.J * p.gAlpha) := by
      rw [dimlessTorqueDist_def, abs_mul, abs_of_nonneg (div_nonneg p.hr.le hJg_pos.le),
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdw_bound p.hr.le) hJg_pos.le
    rw [abs_mul, abs_of_pos (div_pos p.hgAlpha hv_pos)]
    have hnonneg : 0 ≤ p.r * dwBar / (p.J * p.gAlpha) :=
      div_nonneg (mul_nonneg p.hr.le ((abs_nonneg _).trans hdw_bound)) hJg_pos.le
    exact (mul_le_mul_of_nonneg_left htd (div_pos p.hgAlpha hv_pos).le).trans
      (mul_le_mul_of_nonneg_right hinv_le hnonneg)
  rw [prop2ErrorPert_def, kStar_def]
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  linarith

/-! ### 4. Closed-Loop Slip Dynamics and Exact Error-ODE Identities -/

/-- Closed-loop slip derivative under the Proposition 1 attack policy `\eqref{eq:attPolicyNoDob}`
with vanishing feedback `unpVanishing`, exact parameter knowledge, and zero torque disturbance. -/
noncomputable def prop1SlipDeriv (p : QuarterCarParams) (mu : ℝ → ℝ) (dv : ℝ → ℝ → ℝ)
    (Tc k pExp t v slip : ℝ) : ℝ :=
  slipDeriv p mu dv (fun _ _ ↦ 0)
    (attackTorqueNoDob p.gAlpha p.inertiaRatio mu
      (unpVanishing Tc k pExp (lockupError slip)) v slip) t v slip

lemma prop1SlipDeriv_eq (p : QuarterCarParams) (mu : ℝ → ℝ) (dv : ℝ → ℝ → ℝ)
    (Tc k pExp t : ℝ) {v : ℝ} (hv : v ≠ 0) (slip : ℝ) :
    prop1SlipDeriv p mu dv Tc k pExp t v slip =
      -(1 / Tc + k * pExp) * Dynamics.phiP pExp (lockupError slip) +
        prop1ErrorPert p mu dv t v slip := by
  rw [prop1SlipDeriv, slipDeriv_def, attackTorqueNoDob_def, unpVanishing_def,
    prop1ErrorPert_def, dimlessTorqueDist_def, lockupError_def]
  simp only [mul_zero, add_zero]
  field_simp [hv, p.gAlpha_ne_zero]
  ring

/-- Closed-loop slip derivative under the Proposition 2 attack policy `\eqref{eq:attPolicyNoDob}`
with non-vanishing feedback `unpNonvanishing`. -/
noncomputable def prop2SlipDeriv (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (Tc ka pExp t v slip : ℝ) : ℝ :=
  slipDeriv p mu dv dw
    (attackTorqueNoDob p.gAlpha nuHat muHat
      (unpNonvanishing Tc ka pExp (lockupError slip)) v slip) t v slip

lemma prop2SlipDeriv_eq (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (Tc ka pExp t : ℝ) {v : ℝ} (hv : v ≠ 0) (slip : ℝ) :
    prop2SlipDeriv p mu muHat nuHat dv dw Tc ka pExp t v slip =
      -(1 / Tc) * Dynamics.phiP pExp (lockupError slip) - ka * Real.sign (lockupError slip) +
        prop2ErrorPert p mu muHat nuHat dv dw t v slip := by
  rw [prop2SlipDeriv, slipDeriv_def, attackTorqueNoDob_def, unpNonvanishing_def,
    prop2ErrorPert_def, prop1ErrorPert_def, lockupError_def]
  field_simp [hv, p.gAlpha_ne_zero]
  ring

/-- Closed-loop slip derivative under the Proposition 3 attack policy `\eqref{eq:attPolicyNoDob3}`
with single-term sliding-mode feedback `un1Nonvanishing`. -/
noncomputable def prop3SlipDeriv (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (Tc ka t v slip : ℝ) : ℝ :=
  slipDeriv p mu dv dw
    (attackTorqueNoDob p.gAlpha nuHat muHat
      (un1Nonvanishing Tc ka (lockupError slip)) v slip) t v slip

lemma prop3SlipDeriv_eq (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (Tc ka t : ℝ) {v : ℝ} (hv : v ≠ 0) (slip : ℝ) :
    prop3SlipDeriv p mu muHat nuHat dv dw Tc ka t v slip =
      -(1 / Tc + ka) * Dynamics.phiOne (lockupError slip) +
        prop2ErrorPert p mu muHat nuHat dv dw t v slip := by
  rw [prop3SlipDeriv, slipDeriv_def, attackTorqueNoDob_def, un1Nonvanishing_def,
    prop2ErrorPert_def, prop1ErrorPert_def, lockupError_def]
  field_simp [hv, p.gAlpha_ne_zero]
  ring

/-- Closed-loop 2D vector field on `EuclideanSpace ℝ (Fin 2)` for Proposition 1 (`(v, λ)`). -/
noncomputable def prop1VecField (p : QuarterCarParams) (mu : ℝ → ℝ) (dv : ℝ → ℝ → ℝ)
    (Tc k pExp t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[speedDeriv p mu dv t (x 0) (x 1), prop1SlipDeriv p mu dv Tc k pExp t (x 0) (x 1)]

/-- Closed-loop 2D vector field on `EuclideanSpace ℝ (Fin 2)` for Proposition 2 (`(v, λ)`). -/
noncomputable def prop2VecField (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (Tc ka pExp t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[speedDeriv p mu dv t (x 0) (x 1),
     prop2SlipDeriv p mu muHat nuHat dv dw Tc ka pExp t (x 0) (x 1)]

/-- Closed-loop 2D vector field on `EuclideanSpace ℝ (Fin 2)` for Proposition 3 (`(v, λ)`). -/
noncomputable def prop3VecField (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat : ℝ)
    (dv dw : ℝ → ℝ → ℝ) (Tc ka t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[speedDeriv p mu dv t (x 0) (x 1),
     prop3SlipDeriv p mu muHat nuHat dv dw Tc ka t (x 0) (x 1)]

private lemma hasDerivAt_coord_of_euclidean {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hy : HasDerivAt y v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ y s i) (v i) t := by
  simpa [HasDerivAt, HasDerivAtFilter, Function.comp_def] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hy)

private lemma continuousOn_coord_of_euclidean {y : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hy : ContinuousOn y s) (i : Fin 2) : ContinuousOn (fun t ↦ y t i) s :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp_continuousOn hy

/-! ### 5. Private Bridge from Euclidean Sliding Solutions to Predefined-Time Stability -/

private lemma local_lyapunov_from_radial_mono
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vMin vMax t₀ : ℝ} (hv : vMin ≤ vMax)
    (hmono : ∀ y, IsSlidingSolution f (vecLockupManifold vMin vMax) t₀ y →
      (∀ t ≥ t₀, y t ∈ vecBrakingDomain vMin vMax) →
      ∀ t ≥ t₀, |y t 1 - 1| ≤ |y t₀ 1 - 1|) :
    IsLocallyLyapunovStableOn f
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ := by
  refine ⟨vecLockupManifold_nonempty hv, fun ε hε ↦ ?_⟩
  refine ⟨ε, hε, fun y hy hyD hy0 t ht ↦ ?_⟩
  rw [setDist_vecLockupManifold_eq (hyD t₀ le_rfl).1] at hy0
  rw [setDist_vecLockupManifold_eq (hyD t ht).1]
  exact (hmono y hy hyD t ht).trans_lt hy0

private lemma global_fixed_time_domain_of_error_reaching
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vMin vMax t₀ Tc : ℝ} (hTc : 0 < Tc) (hv : vMin ≤ vMax)
    (hreach : ∀ y, IsSlidingSolution f (vecLockupManifold vMin vMax) t₀ y →
      (∀ t ≥ t₀, y t ∈ vecBrakingDomain vMin vMax) →
      (∀ t ≥ t₀, |y t 1 - 1| ≤ |y t₀ 1 - 1|) ∧
      (∀ t ≥ t₀ + Tc, y t 1 - 1 = 0)) :
    IsGloballyFixedTimeStableDomain f
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ Tc := by
  refine ⟨hTc, vecLockupManifold_nonempty hv, ?_, fun y hy hyD ↦ ?_⟩
  · exact local_lyapunov_from_radial_mono hv fun y hy hyD ↦ (hreach y hy hyD).1
  · refine ⟨t₀ + Tc, ⟨le_add_of_nonneg_right hTc.le, le_rfl⟩, fun t ht ↦ ?_⟩
    exact ⟨(hyD t (le_trans (le_add_of_nonneg_right hTc.le) ht)).1,
      sub_eq_zero.mp ((hreach y hy hyD).2 t ht)⟩

/-! ### 6. Proposition 1, Proposition 2, and Proposition 3 -/

/-- Continuity of the Proposition 1 feedback `unpVanishing Tc k pExp` on `ℝ` when `0 < pExp < 1`. -/
theorem continuous_unpVanishing {Tc k pExp : ℝ} (hp₀ : 0 < pExp) (hp₁ : pExp < 1) :
    Continuous (unpVanishing Tc k pExp) := by
  have hfun : unpVanishing Tc k pExp = fun eL ↦ -(1 / Tc + k * pExp) * Dynamics.phiP pExp eL :=
    funext fun eL ↦ unpVanishing_def Tc k pExp eL
  rw [hfun]
  exact continuous_const.mul (Dynamics.continuous_phiP hp₀ hp₁)

private lemma hasDerivAt_lockupError_of_sliding
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vMin vMax t₀ : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsSlidingSolution f (vecLockupManifold vMin vMax) t₀ y)
    {t : ℝ} (ht : t₀ < t) (het : lockupError (y t 1) ≠ 0) :
    HasDerivAt (fun s ↦ lockupError (y s 1)) ((f t (y t)) 1) t := by
  have hnot : y t ∉ vecLockupManifold vMin vMax := fun hmem ↦
    het ((lockupError_eq_zero_iff _).mpr hmem.2)
  exact (hasDerivAt_coord_of_euclidean (hy.2 t ht hnot) 1).sub_const 1

private lemma sliding_speed_pos {vMin vMax t₀ t : ℝ} (hvMin : 0 < vMin)
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hyD : ∀ s ≥ t₀, y s ∈ vecBrakingDomain vMin vMax)
    (ht : t₀ ≤ t) : 0 < y t 0 :=
  lt_of_lt_of_le hvMin (hyD t ht).1.1

/-- Trajectory-wise lockup stabilization for Proposition 1: under exact
*a priori* inertia and friction knowledge ($\hat{\nu} = \nu$, $\hat{\mu} = \mu$), ideal actuation,
zero torque disturbance ($\Upsilon_{\Delta, w} = 0$), and uniform speed disturbance bound
$|\Delta_v| \le \bar{\Delta}_v$, the attack policy `\eqref{eq:attPolicyNoDob}` with
$u_{np}^a(e_L) = -(1/T_c + k p)\Phi_p(e_L)$ ($p > 0$, in particular $0 < p < 1$,
$k \ge k^{*\prime}$) preserves lockup error monotonically and reaches $\lambda(t) = 1$ within
$T_c V_p(e_L(t_0)) < T_c$ along any sliding-mode trajectory in `vecBrakingDomain`. -/
theorem prop1_trajectory_reaching
    {p : QuarterCarParams} {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1))
    {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc pExp k t₀ : ℝ} (hTc : 0 < Tc) (hp₀ : 0 < pExp)
    (hk : kStarPrime p mu dvBar vMin ≤ k)
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsSlidingSolution (prop1VecField p mu dv Tc k pExp)
      (vecLockupManifold vMin vMax) t₀ y)
    (hyD : ∀ t ≥ t₀, y t ∈ vecBrakingDomain vMin vMax) :
    (∀ t ≥ t₀, |lockupError (y t 1)| ≤ |lockupError (y t₀ 1)|) ∧
    (∀ t ≥ t₀ + Tc * Dynamics.lyapV pExp (lockupError (y t₀ 1)), y t 1 = 1) ∧
    (∀ t ≥ t₀ + Tc, y t 1 = 1) := by
  let e : ℝ → ℝ := fun t ↦ lockupError (y t 1)
  have he_cont : ContinuousOn e (Set.Ici t₀) :=
    (continuousOn_coord_of_euclidean hy.1 1).sub continuousOn_const
  have he_deriv : ∀ t > t₀, e t ≠ 0 → HasDerivAt e
      (-(1 / Tc + k * pExp) * Dynamics.phiP pExp (e t) +
        prop1ErrorPert p mu dv t (y t 0) (y t 1)) t := by
    intro t ht het
    have h1 := hasDerivAt_lockupError_of_sliding hy ht het
    have hpos : (y t 0) ≠ 0 := (sliding_speed_pos hvMin hyD ht.le).ne'
    change HasDerivAt e (prop1SlipDeriv p mu dv Tc k pExp t (y t 0) (y t 1)) t at h1
    rwa [prop1SlipDeriv_eq p mu dv Tc k pExp t hpos (y t 1)] at h1
  have hd_bound : ∀ t > t₀, e t ≠ 0 →
      |prop1ErrorPert p mu dv t (y t 0) (y t 1)| ≤
        kStarPrime p mu dvBar vMin * |e t| := fun t ht _ ↦
    abs_prop1ErrorPert_le hmu hvMin hd (hyD t ht.le).1.1 (hyD t ht.le).2
  have hk0 : 0 ≤ kStarPrime p mu dvBar vMin := by
    have hy0 := hyD t₀ le_rfl
    have hmem_s : (⟨y t₀ 0, y t₀ 1⟩ : SlipState) ∈ brakingDomain :=
      ⟨lt_of_lt_of_le hvMin hy0.1.1, hy0.2⟩
    have hmem0 := slipToOmega_mem_brakingDomainOmega p.hr hmem_s
    exact kStarPrime_nonneg hmu ((abs_nonneg _).trans
      (hd t₀ (y t₀ 0) (slipToOmega p.r ⟨y t₀ 0, y t₀ 1⟩).omega hmem0).1) hvMin
  have hgain : (pExp / Real.exp 1) * kStarPrime p mu dvBar vMin ≤ k * pExp := by
    have hexp : 1 / Real.exp 1 ≤ 1 := by
      rw [div_le_one (Real.exp_pos 1)]
      exact (Real.one_lt_exp_iff.mpr zero_lt_one).le
    calc
      (pExp / Real.exp 1) * kStarPrime p mu dvBar vMin
        = kStarPrime p mu dvBar vMin * (1 / Real.exp 1) * pExp := by ring
      _ ≤ kStarPrime p mu dvBar vMin * 1 * pExp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hk0) hp₀.le
      _ = kStarPrime p mu dvBar vMin * pExp := by ring
      _ ≤ k * pExp := mul_le_mul_of_nonneg_right hk hp₀.le
  have hres := Dynamics.predefinedTime_stabilization_vanishing_trajectory
    hp₀ hTc hk0 hgain he_cont he_deriv hd_bound
  refine ⟨hres.1, ?_, ?_⟩
  · intro t ht
    exact (lockupError_eq_zero_iff _).mp (hres.2.1 t ht)
  · intro t ht
    exact (lockupError_eq_zero_iff _).mp (hres.2.2 t ht)

/-- **Proposition 1** (`\label{prop:prop1}`, global fixed-time stability form on
$\mathcal{D}_b(v_{\min}, v_{\max})$): under exact *a priori* knowledge $\hat{\nu} = \nu$,
$\hat{\mu} = \mu$, ideal actuation, $\Upsilon_{\Delta, w} = 0$, and `\eqref{eq:distBound}`, the
attack policy `\eqref{eq:attPolicyNoDob}` with $p > 0$ (in particular $0 < p < 1$), $T_c > 0$, and
$k \ge k^{*\prime}$ makes `vecLockupManifold vMin vMax` globally fixed-time stable on
`vecBrakingDomain vMin vMax` with settling-time bound `Tc`. -/
theorem prop1
    {p : QuarterCarParams} {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1))
    {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ} (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc pExp k t₀ : ℝ} (hTc : 0 < Tc) (hp₀ : 0 < pExp)
    (hk : kStarPrime p mu dvBar vMin ≤ k) :
    IsGloballyFixedTimeStableDomain (prop1VecField p mu dv Tc k pExp)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ Tc := by
  refine global_fixed_time_domain_of_error_reaching hTc hv fun y hy hyD ↦ ?_
  have hreach := prop1_trajectory_reaching hmu hvMin hd hTc hp₀ hk hy hyD
  exact ⟨fun t ht ↦ by simpa [lockupError_def] using hreach.1 t ht,
    fun t ht ↦ sub_eq_zero.mpr (hreach.2.2 t ht)⟩

/-- **Proposition 1** (`\label{prop:prop1}`, strongly predefined-time stability across all
$T_c > 0$): `prop1VecField` is strongly predefined-time stable on `vecBrakingDomain vMin vMax`
relative to `vecLockupManifold vMin vMax`. -/
theorem prop1_predefinedTime
    {p : QuarterCarParams} {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1))
    {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ} (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {pExp k t₀ : ℝ} (hp₀ : 0 < pExp)
    (hk : kStarPrime p mu dvBar vMin ≤ k) :
    IsPredefinedTimeStableOn (fun Tc t x ↦ prop1VecField p mu dv Tc k pExp t x)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ :=
  fun _ hTc ↦ prop1 hmu hvMin hv hd hTc hp₀ hk

/-- Nonnegative-friction specialization of Proposition 1 using the paper's
literal threshold `kStarPrimeNonneg` when $\mu \ge 0$ on $[0, 1]$. -/
theorem prop1_of_nonneg
    {p : QuarterCarParams} {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Icc 0 1))
    (hmu_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mu x)
    {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ} (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc pExp k t₀ : ℝ} (hTc : 0 < Tc) (hp₀ : 0 < pExp)
    (hk : kStarPrimeNonneg p mu dvBar vMin ≤ k) :
    IsGloballyFixedTimeStableDomain (prop1VecField p mu dv Tc k pExp)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ Tc :=
  prop1 hmu hvMin hv hd hTc hp₀ ((kStarPrime_eq_nonneg dvBar vMin hmu_nonneg).symm ▸ hk)

/-- Trajectory-wise lockup stabilization for Proposition 2: for arbitrary
$\hat{\nu}$, continuous $\mu, \hat{\mu}$ on $[0, 1]$, uniform bounds `\eqref{eq:distBound}`, and
$k_a \ge k^*$ (generalized to all $T_c > 0$ and $p > 0$), the discontinuous policy `unpNonvanishing`
keeps $|e_L(t)|$ nonincreasing and reaches lockup within $T_c V_p(e_L(t_0)) < T_c$. -/
theorem prop2_trajectory_reaching
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    {nuHat : ℝ} {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc pExp ka t₀ : ℝ} (hTc : 0 < Tc) (hp₀ : 0 < pExp)
    (hk : kStar p mu muHat nuHat dvBar dwBar vMin ≤ ka)
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsSlidingSolution (prop2VecField p mu muHat nuHat dv dw Tc ka pExp)
      (vecLockupManifold vMin vMax) t₀ y)
    (hyD : ∀ t ≥ t₀, y t ∈ vecBrakingDomain vMin vMax) :
    (∀ t ≥ t₀, |lockupError (y t 1)| ≤ |lockupError (y t₀ 1)|) ∧
    (∀ t ≥ t₀ + Tc * Dynamics.lyapV pExp (lockupError (y t₀ 1)), y t 1 = 1) ∧
    (∀ t ≥ t₀ + Tc, y t 1 = 1) := by
  let e : ℝ → ℝ := fun t ↦ lockupError (y t 1)
  have he_cont : ContinuousOn e (Set.Ici t₀) :=
    (continuousOn_coord_of_euclidean hy.1 1).sub continuousOn_const
  have he_deriv : ∀ t > t₀, e t ≠ 0 → HasDerivAt e
      (-(1 / Tc) * Dynamics.phiP pExp (e t) - ka * Real.sign (e t) +
        prop2ErrorPert p mu muHat nuHat dv dw t (y t 0) (y t 1)) t := by
    intro t ht het
    have h1 := hasDerivAt_lockupError_of_sliding hy ht het
    have hpos : (y t 0) ≠ 0 := (sliding_speed_pos hvMin hyD ht.le).ne'
    change HasDerivAt e (prop2SlipDeriv p mu muHat nuHat dv dw Tc ka pExp t (y t 0) (y t 1)) t at h1
    rwa [prop2SlipDeriv_eq p mu muHat nuHat dv dw Tc ka pExp t hpos (y t 1)] at h1
  have hd_bound : ∀ t > t₀, e t ≠ 0 →
      |prop2ErrorPert p mu muHat nuHat dv dw t (y t 0) (y t 1)| ≤
        kStar p mu muHat nuHat dvBar dwBar vMin := fun t ht _ ↦
    abs_prop2ErrorPert_le hmu hmuHat hvMin hd (hyD t ht.le).1.1 (hyD t ht.le).2
  have hres := Dynamics.predefinedTime_stabilization_nonvanishing_trajectory
    hp₀ hTc hk he_cont he_deriv hd_bound
  exact ⟨hres.1, fun t ht ↦ (lockupError_eq_zero_iff _).mp (hres.2.1 t ht),
    fun t ht ↦ (lockupError_eq_zero_iff _).mp (hres.2.2 t ht)⟩

/-- **Proposition 2** (`\label{prop:prop2}`, generalized to all $T_c > 0$ and $p > 0$ with repaired
gain threshold `kStar`): under arbitrary $\hat{\nu}$, continuous $\mu, \hat{\mu}$ on $[0, 1]$,
uniform bounds `\eqref{eq:distBound}`, and $k_a \ge k^*$, `vecLockupManifold vMin vMax` is
globally fixed-time stable on `vecBrakingDomain vMin vMax` with settling time `Tc`. -/
theorem prop2
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    {nuHat : ℝ} {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ}
    (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc pExp ka t₀ : ℝ} (hTc : 0 < Tc) (hp₀ : 0 < pExp)
    (hk : kStar p mu muHat nuHat dvBar dwBar vMin ≤ ka) :
    IsGloballyFixedTimeStableDomain (prop2VecField p mu muHat nuHat dv dw Tc ka pExp)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ Tc := by
  refine global_fixed_time_domain_of_error_reaching hTc hv fun y hy hyD ↦ ?_
  have hreach := prop2_trajectory_reaching hmu hmuHat hvMin hd hTc hp₀ hk hy hyD
  exact ⟨fun t ht ↦ by simpa [lockupError_def] using hreach.1 t ht,
    fun t ht ↦ sub_eq_zero.mpr (hreach.2.2 t ht)⟩

/-- **Proposition 2** (`\label{prop:prop2}`, strongly predefined-time stability across all
$T_c > 0$): `prop2VecField` is strongly predefined-time stable on `vecBrakingDomain vMin vMax`
relative to `vecLockupManifold vMin vMax`. -/
theorem prop2_predefinedTime
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    {nuHat : ℝ} {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ}
    (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {pExp ka t₀ : ℝ} (hp₀ : 0 < pExp)
    (hk : kStar p mu muHat nuHat dvBar dwBar vMin ≤ ka) :
    IsPredefinedTimeStableOn
      (fun Tc t x ↦ prop2VecField p mu muHat nuHat dv dw Tc ka pExp t x)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ :=
  fun _ hTc ↦ prop2 hmu hmuHat hvMin hv hd hTc hp₀ hk

/-- Nonnegative-parameter specialization of Proposition 2 using the paper's
literal formula `kStarNonneg` (`\eqref{eq:kBound}`) when $\mu \ge 0$, $\hat{\mu} \ge 0$, and
$\hat{\nu} \ge 0$. -/
theorem prop2_of_nonneg
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    (hmu_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mu x)
    (hmuHat_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ muHat x)
    {nuHat : ℝ} (hnuHat : 0 ≤ nuHat)
    {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ} (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc pExp ka t₀ : ℝ} (hTc : 0 < Tc) (hp₀ : 0 < pExp)
    (hk : kStarNonneg p mu muHat nuHat dvBar dwBar vMin ≤ ka) :
    IsGloballyFixedTimeStableDomain (prop2VecField p mu muHat nuHat dv dw Tc ka pExp)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ Tc :=
  prop2 hmu hmuHat hvMin hv hd hTc hp₀
    ((kStar_eq_nonneg dvBar dwBar vMin hmu_nonneg hmuHat_nonneg hnuHat).symm ▸ hk)

/-- Trajectory-wise lockup stabilization for Proposition 3: under the
assumptions of Proposition 2 and any positive $T_c > 0$, the single-term sliding-mode attack policy
`\eqref{eq:attPolicyNoDob3}` with $k_a \ge k^*$ keeps $|e_L(t)|$ nonincreasing and achieves lockup
within $T_c V_1(e_L(t_0)) < T_c$. -/
theorem prop3_trajectory_reaching
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    {nuHat : ℝ} {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc ka t₀ : ℝ} (hTc : 0 < Tc)
    (hk : kStar p mu muHat nuHat dvBar dwBar vMin ≤ ka)
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsSlidingSolution (prop3VecField p mu muHat nuHat dv dw Tc ka)
      (vecLockupManifold vMin vMax) t₀ y)
    (hyD : ∀ t ≥ t₀, y t ∈ vecBrakingDomain vMin vMax) :
    (∀ t ≥ t₀, |lockupError (y t 1)| ≤ |lockupError (y t₀ 1)|) ∧
    (∀ t ≥ t₀ + Tc * Dynamics.lyapV 1 (lockupError (y t₀ 1)), y t 1 = 1) ∧
    (∀ t ≥ t₀ + Tc, y t 1 = 1) := by
  let e : ℝ → ℝ := fun t ↦ lockupError (y t 1)
  have he_cont : ContinuousOn e (Set.Ici t₀) :=
    (continuousOn_coord_of_euclidean hy.1 1).sub continuousOn_const
  have he_deriv : ∀ t > t₀, e t ≠ 0 → HasDerivAt e
      (-(1 / Tc + ka) * Dynamics.phiOne (e t) +
        prop2ErrorPert p mu muHat nuHat dv dw t (y t 0) (y t 1)) t := by
    intro t ht het
    have h1 := hasDerivAt_lockupError_of_sliding hy ht het
    have hpos : (y t 0) ≠ 0 := (sliding_speed_pos hvMin hyD ht.le).ne'
    change HasDerivAt e (prop3SlipDeriv p mu muHat nuHat dv dw Tc ka t (y t 0) (y t 1)) t at h1
    rwa [prop3SlipDeriv_eq p mu muHat nuHat dv dw Tc ka t hpos (y t 1)] at h1
  have hd_bound : ∀ t > t₀, e t ≠ 0 →
      |prop2ErrorPert p mu muHat nuHat dv dw t (y t 0) (y t 1)| ≤
        kStar p mu muHat nuHat dvBar dwBar vMin := fun t ht _ ↦
    abs_prop2ErrorPert_le hmu hmuHat hvMin hd (hyD t ht.le).1.1 (hyD t ht.le).2
  have hres := Dynamics.predefinedTime_stabilization_nonvanishing_one_trajectory
    hTc hk he_cont he_deriv hd_bound
  exact ⟨hres.1, fun t ht ↦ (lockupError_eq_zero_iff _).mp (hres.2.1 t ht),
    fun t ht ↦ (lockupError_eq_zero_iff _).mp (hres.2.2 t ht)⟩

/-- **Proposition 3** (`\label{prop:prop3}`, global fixed-time stability form on
$\mathcal{D}_b(v_{\min}, v_{\max})$ for arbitrary $T_c > 0$). -/
theorem prop3
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    {nuHat : ℝ} {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ}
    (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc ka t₀ : ℝ} (hTc : 0 < Tc)
    (hk : kStar p mu muHat nuHat dvBar dwBar vMin ≤ ka) :
    IsGloballyFixedTimeStableDomain (prop3VecField p mu muHat nuHat dv dw Tc ka)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ Tc := by
  refine global_fixed_time_domain_of_error_reaching hTc hv fun y hy hyD ↦ ?_
  have hreach := prop3_trajectory_reaching hmu hmuHat hvMin hd hTc hk hy hyD
  exact ⟨fun t ht ↦ by simpa [lockupError_def] using hreach.1 t ht,
    fun t ht ↦ sub_eq_zero.mpr (hreach.2.2 t ht)⟩

/-- **Proposition 3** (`\label{prop:prop3}`, strongly predefined-time stability across all
$T_c > 0$). -/
theorem prop3_predefinedTime
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    {nuHat : ℝ} {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ}
    (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {ka t₀ : ℝ} (hk : kStar p mu muHat nuHat dvBar dwBar vMin ≤ ka) :
    IsPredefinedTimeStableOn (fun Tc t x ↦ prop3VecField p mu muHat nuHat dv dw Tc ka t x)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ :=
  fun _ hTc ↦ prop3 hmu hmuHat hvMin hv hd hTc hk

/-- Nonnegative-parameter specialization of Proposition 3 using
`kStarNonneg`. -/
theorem prop3_of_nonneg
    {p : QuarterCarParams} {mu muHat : ℝ → ℝ}
    (hmu : ContinuousOn mu (Set.Icc 0 1)) (hmuHat : ContinuousOn muHat (Set.Icc 0 1))
    (hmu_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mu x)
    (hmuHat_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ muHat x)
    {nuHat : ℝ} (hnuHat : 0 ≤ nuHat)
    {dv dw : ℝ → ℝ → ℝ} {dvBar dwBar vMin vMax : ℝ} (hvMin : 0 < vMin) (hv : vMin ≤ vMax)
    (hd : HasUniformDistBounds dv dw dvBar dwBar p.r)
    {Tc ka t₀ : ℝ} (hTc : 0 < Tc)
    (hk : kStarNonneg p mu muHat nuHat dvBar dwBar vMin ≤ ka) :
    IsGloballyFixedTimeStableDomain (prop3VecField p mu muHat nuHat dv dw Tc ka)
      (vecBrakingDomain vMin vMax) (vecLockupManifold vMin vMax) t₀ Tc :=
  prop3 hmu hmuHat hvMin hv hd hTc
    ((kStar_eq_nonneg dvBar dwBar vMin hmu_nonneg hmuHat_nonneg hnuHat).symm ▸ hk)

/-! ### 7. Counterexamples Witnessing the Section 5 Sign/Abs Discrepancies -/

/-- Counterexample demonstrating that under the literal hypotheses of Proposition 1
(`\label{prop:prop1}` and Remark `\ref{rem:mu}` — assuming only continuous $\mu : [0, 1] \to
\mathbb{R}$ without nonnegativity and choosing $k \ge k^{*\prime}$), a negative friction curve
$\mu \equiv -1$ makes the un-absoluted threshold `kStarPrimeNonneg` negative ($-1$), violating
the proof's vanishing-perturbation inequality $|\Delta_e| \le k^{*\prime} |e_L|$ on $[0, 1)$ and
allowing $k = k^{*\prime} = -1 < 0$ (with $T_c = 4$, $p = 1/2$), for which the closed-loop slip
derivative is strictly negative on $[3/4, 1)$, preventing convergence to lockup ($\lambda = 1$). -/
theorem prop1_naive_kStarPrime_counterexample :
    ∃ (p : QuarterCarParams) (mu : ℝ → ℝ) (dvBar vMin Tc pExp k : ℝ),
      ContinuousOn mu (Set.Icc 0 1) ∧
      HasUniformDistBounds (fun _ _ ↦ 0) (fun _ _ ↦ 0) dvBar 0 p.r ∧
      0 < vMin ∧ 0 < Tc ∧ 0 < pExp ∧ pExp < 1 ∧
      kStarPrimeNonneg p mu dvBar vMin ≤ k ∧
      (∀ t v slip, v = vMin → slip ∈ Set.Ico (0 : ℝ) 1 →
        kStarPrimeNonneg p mu dvBar vMin * |lockupError slip| <
          |prop1ErrorPert p mu (fun _ _ ↦ 0) t v slip|) ∧
      (∀ t v slip, v = vMin → slip ∈ Set.Ico (3 / 4 : ℝ) 1 →
        prop1SlipDeriv p mu (fun _ _ ↦ 0) Tc k pExp t v slip < 0) := by
  let p : QuarterCarParams :=
    { M := 1, r := 1, J := 1, gAlpha := 10
      hM := one_pos, hr := one_pos, hJ := one_pos, hgAlpha := by norm_num }
  refine ⟨p, (fun _ ↦ -1), 0, 10, 4, 1 / 2, -1, continuousOn_const, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro _ _ _ _
    simp
  · have hmuMax : frictionMax (fun _ : ℝ ↦ (-1 : ℝ)) = -1 := by
      rw [frictionMax_def, Set.Nonempty.image_const (Set.nonempty_Icc.mpr zero_le_one),
        csSup_singleton]
    rw [kStarPrimeNonneg_def, hmuMax]
    simp only [p]
    norm_num
  · intro t v slip hv hslip
    subst hv
    have hmuMax : frictionMax (fun _ : ℝ ↦ (-1 : ℝ)) = -1 := by
      rw [frictionMax_def, Set.Nonempty.image_const (Set.nonempty_Icc.mpr zero_le_one),
        csSup_singleton]
    have he_neg : lockupError slip < 0 := by
      rw [lockupError_def]
      linarith [hslip.2]
    have habs_pos : 0 < |lockupError slip| := abs_pos.mpr he_neg.ne
    have hk_val : kStarPrimeNonneg p (fun _ ↦ -1) 0 10 = -1 := by
      rw [kStarPrimeNonneg_def, hmuMax]
      simp only [p]
      norm_num
    rw [hk_val]
    have hneg : (-1 : ℝ) * |lockupError slip| < 0 := by linarith
    exact hneg.trans_le (abs_nonneg _)
  · intro t v slip hv hslip
    subst hv
    have he_neg : lockupError slip < 0 := by
      rw [lockupError_def]
      linarith [hslip.2]
    have habs_pos : 0 < |lockupError slip| := abs_pos.mpr he_neg.ne
    have habs_le : |lockupError slip| ≤ 1 / 4 := by
      rw [abs_of_neg he_neg, lockupError_def]
      linarith [hslip.1]
    have hrpow_pos : 0 < |lockupError slip| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos habs_pos _
    have hexp_gt_one : 1 < Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) :=
      Real.one_lt_exp_iff.mpr hrpow_pos
    have hrpow_le_half : |lockupError slip| ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
      have hquarter : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [hsq, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc |lockupError slip| ^ (1 / 2 : ℝ)
          ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow habs_pos.le habs_le (by norm_num)
        _ = 1 / 2 := hquarter
    have habs_split : |lockupError slip| =
        |lockupError slip| ^ (1 / 2 : ℝ) * |lockupError slip| ^ (1 - (1 / 2 : ℝ)) := by
      rw [← Real.rpow_add habs_pos, add_sub_cancel, Real.rpow_one]
    have hrpow1m_pos : 0 < |lockupError slip| ^ (1 - (1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos habs_pos _
    have habs_le_half_rpow :
        |lockupError slip| ≤ (1 / 2 : ℝ) * |lockupError slip| ^ (1 - (1 / 2 : ℝ)) :=
      habs_split.trans_le (mul_le_mul_of_nonneg_right hrpow_le_half hrpow1m_pos.le)
    have hphi_val : -(1 / (4 : ℝ) + (-1 : ℝ) * (1 / 2)) *
        Dynamics.phiP (1 / 2) (lockupError slip) =
        -(1 / 2 : ℝ) * Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) *
          |lockupError slip| ^ (1 - (1 / 2 : ℝ)) := by
      rw [Dynamics.phiP_def, Real.sign_of_neg he_neg]
      ring
    have hpert_val : prop1ErrorPert p (fun _ ↦ -1) (fun _ _ ↦ 0) t 10 slip =
        |lockupError slip| := by
      rw [prop1ErrorPert_def, dimlessForceDist_def, abs_of_neg he_neg]
      simp only [p, zero_div, add_zero]
      ring
    rw [prop1SlipDeriv_eq p (fun _ ↦ -1) (fun _ _ ↦ 0) 4 (-1) (1 / 2) t (by norm_num) slip,
      hphi_val, hpert_val]
    have hgt : (1 / 2 : ℝ) * |lockupError slip| ^ (1 - (1 / 2 : ℝ)) <
        (1 / 2 : ℝ) * Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) *
          |lockupError slip| ^ (1 - (1 / 2 : ℝ)) := by
      have h1 : (1 / 2 : ℝ) < (1 / 2 : ℝ) * Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) := by
        linarith
      exact mul_lt_mul_of_pos_right h1 hrpow1m_pos
    linarith

/-- Counterexample demonstrating that under the literal hypotheses of Proposition 2
(`\label{prop:prop2}` and Remark `\ref{rem:mu}` — assuming only continuous $\mu, \hat{\mu} :
[0, 1] \to \mathbb{R}$ without nonnegativity and arbitrary $\hat{\nu} \in \mathbb{R}$), the
un-absoluted gain `kStarNonneg` is nonpositive (indeed negative) at a parameter tuple with
$\mu \equiv 1$, $\hat{\mu} \equiv -15$, $\hat{\nu} = 1$, $\nu = 1$, allowing $k_a = 0$, whereas
the closed-loop slip derivative is strictly negative ($\le -4$) on $[1/2, 1)$, driving
trajectories strictly away from the lockup manifold. -/
theorem prop2_naive_kStar_counterexample :
    ∃ (p : QuarterCarParams) (mu muHat : ℝ → ℝ) (nuHat dvBar dwBar vMin Tc pExp ka : ℝ),
      ContinuousOn mu (Set.Icc 0 1) ∧ ContinuousOn muHat (Set.Icc 0 1) ∧
      HasUniformDistBounds (fun _ _ ↦ 0) (fun _ _ ↦ 0) dvBar dwBar p.r ∧
      0 < vMin ∧ 0 < Tc ∧ Tc < 1 ∧ 0 < pExp ∧ pExp < 1 ∧
      0 ≤ ka ∧ kStarNonneg p mu muHat nuHat dvBar dwBar vMin ≤ ka ∧
      (∀ t v slip, v = vMin → slip ∈ Set.Ico (1 / 2 : ℝ) 1 →
        prop2SlipDeriv p mu muHat nuHat (fun _ _ ↦ 0) (fun _ _ ↦ 0) Tc ka pExp t v slip ≤
          -4) := by
  let p : QuarterCarParams :=
    { M := 1, r := 1, J := 1, gAlpha := 10
      hM := one_pos, hr := one_pos, hJ := one_pos, hgAlpha := by norm_num }
  refine ⟨p, (fun _ ↦ 1), (fun _ ↦ -15), 1, 0, 0, 10, 1 / 2, 1 / 2, 0,
    continuousOn_const, continuousOn_const, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, le_rfl, ?_, ?_⟩
  · intro _ _ _ _
    simp
  · have hnu : p.inertiaRatio = 1 := by simp [p]
    have hmuMax : frictionMax (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
      rw [frictionMax_def, Set.Nonempty.image_const (Set.nonempty_Icc.mpr zero_le_one),
        csSup_singleton]
    have hmuHatMax : frictionMax (fun _ : ℝ ↦ (-15 : ℝ)) = -15 := by
      rw [frictionMax_def, Set.Nonempty.image_const (Set.nonempty_Icc.mpr zero_le_one),
        csSup_singleton]
    rw [kStarNonneg_def, kStarPrimeNonneg_def, hnu, hmuMax, hmuHatMax]
    simp only [p]
    norm_num
  · intro t v slip hv hslip
    subst hv
    have hnu : p.inertiaRatio = 1 := by simp [p]
    have he_neg : lockupError slip < 0 := by
      rw [lockupError_def]
      linarith [hslip.2]
    have habs_le : |lockupError slip| ≤ 1 / 2 := by
      rw [abs_of_neg he_neg, lockupError_def]
      linarith [hslip.1]
    have hrpow_le : |lockupError slip| ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (habs_le.trans (by norm_num)) (by norm_num)
    have hexp_le : Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) < 3 := by
      have h1 : Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr hrpow_le
      have h2 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    have hphi_bound : -Dynamics.phiP (1 / 2) (lockupError slip) ≤ 6 := by
      have hneg_val : Dynamics.phiP (1 / 2) (lockupError slip) =
          -(Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) / (1 / 2)) *
            |lockupError slip| ^ (1 - (1 / 2 : ℝ)) := by
        rw [Dynamics.phiP_def, Real.sign_of_neg he_neg]
        ring
      have hrpow_1m : |lockupError slip| ^ (1 - (1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (habs_le.trans (by norm_num)) (by norm_num)
      rw [hneg_val]
      have hexp_pos : 0 < Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) := Real.exp_pos _
      calc
        -(-(Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) / (1 / 2)) *
            |lockupError slip| ^ (1 - (1 / 2 : ℝ)))
          = 2 * Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) *
              |lockupError slip| ^ (1 - (1 / 2 : ℝ)) := by ring
        _ ≤ 2 * Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hrpow_1m (by positivity)
        _ = 2 * Real.exp (|lockupError slip| ^ (1 / 2 : ℝ)) := mul_one _
        _ ≤ 2 * 3 := by linarith
        _ = 6 := by norm_num
    rw [prop2SlipDeriv_eq p (fun _ ↦ 1) (fun _ ↦ -15) 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (1 / 2) 0 (1 / 2) t (by norm_num) slip, prop2ErrorPert_def, prop1ErrorPert_def, hnu]
    simp only [dimlessForceDist_def, dimlessTorqueDist_def, zero_div, mul_zero, add_zero]
    have hga : (p.gAlpha / 10 : ℝ) = 1 := by simp [p]
    rw [hga, zero_mul, sub_zero, one_mul, one_mul]
    linarith [hphi_bound, he_neg]

end Papers.arxiv_2112_09229
