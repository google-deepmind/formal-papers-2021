module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian A. Nugroho, Suyash C. Vishnoi,
   Ahmad F. Taha, Christian G. Claudel, and Taposh Banerjee, "Where Should Traffic Sensors Be
   Placed on Highways?", arXiv:2110.00912 (v1), https://arxiv.org/abs/2110.00912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2110_00912.ActmFlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stretched Highway Network Carrier and Nonlinear ACTM State Evolution

Formalization of the stretched highway network topology with repeating `(no-ramp, on-ramp,
off-ramp)` mainline blocks, Euclidean state and boundary-input spaces, physical operating regions,
five-category nonlinear discrete-time ACTM state-evolution equations, and concrete benchmark
highways under standard Lean axioms.

## Main declarations

- **Stretched highway network carrier and well-posedness**:
  `ActmHighway`, `ActmHighway.barBeta`, `ActmHighway.IsWellPosed`.
- **Mainline, state, and boundary-input indexing and operating regions**:
  `ActmMainlineIdx`, `noRampMainlineIdx`, `onRampMainlineIdx`, `offRampMainlineIdx`,
  `eq_noRamp_or_onRamp_or_offRamp`, `ActmStateIdx`, `card_actmStateIdx`, `ActmInputIdx`,
  `card_actmInputIdx`, `ActmState`, `ActmInput`, `actmStateRegion`, `zero_mem_actmStateRegion`,
  `actmInputRegion`, `zero_mem_actmInputRegion`.
- **Segment demand/supply and five-category nonlinear state evolution**:
  `actmSegDemand`, `actmSegSupply`, `actmUpstreamDemand`, `actmDownstreamSupply`, `actmNextState`,
  `actmNextState_noRamp`, `actmNextState_onRamp`, `actmNextState_offRamp`,
  `actmNextState_onRampCell`, `actmNextState_offRampCell`.
- **Concrete highway benchmarks**:
  `benchmarkHighway4`, `benchmarkHighway7`, `highwayA`, `highwayB`,
  `isWellPosed_benchmarkHighway4`, `isWellPosed_benchmarkHighway7`, `isWellPosed_highwayA`,
  `isWellPosed_highwayB`.

## Source correspondence

In `arXiv:2110.00912v4`:
- Section `\ref{sec:nonlinearmodel}`:
  - Stretched highway structure (Figs. `\ref{fig:Highway_Piece}`–`\ref{fig:Highway_Full}`) and
    five-category nonlinear state evolution `\eqref{eq:non_linear_state_evolution}`:
    `ActmHighway`, `ActmMainlineIdx`, `noRampMainlineIdx`, `onRampMainlineIdx`,
    `offRampMainlineIdx`, `eq_noRamp_or_onRamp_or_offRamp`, `ActmStateIdx`, `ActmInputIdx`,
    `ActmState`, `ActmInput`, `actmSegDemand`, `actmSegSupply`, `actmUpstreamDemand`,
    `actmDownstreamSupply`, `actmNextState`, `actmNextState_noRamp`, `actmNextState_onRamp`,
    `actmNextState_offRamp`, `actmNextState_onRampCell`, `actmNextState_offRampCell`.
- Section `\ref{sec:traffic_ssp}`: operating regions $\mathcal{X} = [0, \rho_m]^n$ and
  $\mathcal{U} = [0, v_f \rho_c]^{m_{\mathrm{in}}}$: `actmStateRegion`, `actmInputRegion`.
- Section `\ref{sec:cases_tudy}` (`\ref{ssec:obs_sensor_allocation}`,
  `\ref{ssec:optimal_vs_random}`): `benchmarkHighway4`, `benchmarkHighway7`, `highwayA`,
  `highwayB`, `isWellPosed_benchmarkHighway4`, `isWellPosed_benchmarkHighway7`,
  `isWellPosed_highwayA`, `isWellPosed_highwayB`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00912

/-! ### 1. Stretched Highway Network Carrier and Well-Posedness -/

/-- Parameters of a stretched highway with `m` repeating `(no-ramp, on-ramp, off-ramp)` blocks
followed by a terminal ramp-free segment (`N = 3 * m + 1` mainline segments, `m` on-ramps, and
`m` off-ramps). -/
@[ext]
structure ActmHighway (m : ℕ) where
  /-- Free-flow speed $v_f$. -/
  vf : ℝ
  /-- Congestion wave speed $w_c$. -/
  wc : ℝ
  /-- Critical density $\rho_c$. -/
  rhoc : ℝ
  /-- Maximum (jam) density $\rho_m$. -/
  rhom : ℝ
  /-- Uniform cell length $l$ of every mainline segment, on-ramp, and off-ramp. -/
  segLen : ℝ
  /-- Discrete-time simulation step duration $T$. -/
  timeStep : ℝ
  /-- On-ramp occupancy parameters $\xi_q \in [0, w_c]$ for each on-ramp $q$. -/
  xi : Fin m → ℝ
  /-- Off-ramp split ratios $\beta_q \in (0, 1)$ for each off-ramp $q$. -/
  beta : Fin m → ℝ

/-- Complementary mainline retention ratio $\bar{\beta}_q = 1 - \beta_q$ at off-ramp `q`. -/
def ActmHighway.barBeta {m : ℕ} (H : ActmHighway m) (q : Fin m) : ℝ := 1 - H.beta q

theorem ActmHighway.barBeta_def {m : ℕ} (H : ActmHighway m) :
    H.barBeta = fun q ↦ 1 - H.beta q := rfl

@[simp, grind =]
theorem ActmHighway.barBeta_apply {m : ℕ} (H : ActmHighway m) (q : Fin m) :
    H.barBeta q = 1 - H.beta q := rfl

/-- Physical and numerical well-posedness conditions on an `ActmHighway m`, including nonempty
ramp blocks (`1 ≤ m`), positive speeds and lengths, fundamental-diagram continuity at `rhoc`,
the CFL condition `vf * timeStep / segLen ≤ 1`, `xi q ∈ [0, wc]`, and `beta q ∈ (0, 1)`. -/
def ActmHighway.IsWellPosed {m : ℕ} (H : ActmHighway m) : Prop :=
  1 ≤ m ∧ 0 < H.vf ∧ 0 < H.wc ∧ 0 < H.rhoc ∧ H.rhoc < H.rhom ∧
    H.vf * H.rhoc = H.wc * (H.rhom - H.rhoc) ∧ 0 < H.segLen ∧ 0 < H.timeStep ∧
    H.vf * H.timeStep / H.segLen ≤ 1 ∧ (∀ q, H.xi q ∈ Set.Icc 0 H.wc) ∧
    (∀ q, H.beta q ∈ Set.Ioo 0 1)

@[simp, grind =]
theorem ActmHighway.isWellPosed_iff {m : ℕ} (H : ActmHighway m) :
    H.IsWellPosed ↔
      1 ≤ m ∧ 0 < H.vf ∧ 0 < H.wc ∧ 0 < H.rhoc ∧ H.rhoc < H.rhom ∧
        H.vf * H.rhoc = H.wc * (H.rhom - H.rhoc) ∧ 0 < H.segLen ∧ 0 < H.timeStep ∧
        H.vf * H.timeStep / H.segLen ≤ 1 ∧ (∀ q, H.xi q ∈ Set.Icc 0 H.wc) ∧
        (∀ q, H.beta q ∈ Set.Ioo 0 1) := Iff.rfl

theorem ActmHighway.IsWellPosed.hm {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) : 1 ≤ m := hH.1
theorem ActmHighway.IsWellPosed.vf_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    0 < H.vf := hH.2.1
theorem ActmHighway.IsWellPosed.vf_ne_zero {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    H.vf ≠ 0 := ne_of_gt hH.vf_pos
theorem ActmHighway.IsWellPosed.wc_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    0 < H.wc := hH.2.2.1
theorem ActmHighway.IsWellPosed.wc_ne_zero {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    H.wc ≠ 0 := ne_of_gt hH.wc_pos
theorem ActmHighway.IsWellPosed.rhoc_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    0 < H.rhoc := hH.2.2.2.1
theorem ActmHighway.IsWellPosed.rhoc_lt_rhom {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    H.rhoc < H.rhom := hH.2.2.2.2.1
theorem ActmHighway.IsWellPosed.fd_eq {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    H.vf * H.rhoc = H.wc * (H.rhom - H.rhoc) := hH.2.2.2.2.2.1
theorem ActmHighway.IsWellPosed.segLen_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    0 < H.segLen := hH.2.2.2.2.2.2.1
theorem ActmHighway.IsWellPosed.segLen_ne_zero {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    H.segLen ≠ 0 := ne_of_gt hH.segLen_pos
theorem ActmHighway.IsWellPosed.timeStep_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    0 < H.timeStep := hH.2.2.2.2.2.2.2.1
theorem ActmHighway.IsWellPosed.timeStep_ne_zero {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) : H.timeStep ≠ 0 := ne_of_gt hH.timeStep_pos
theorem ActmHighway.IsWellPosed.cfl {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    H.vf * H.timeStep / H.segLen ≤ 1 := hH.2.2.2.2.2.2.2.2.1
theorem ActmHighway.IsWellPosed.xi_mem {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (q : Fin m) : H.xi q ∈ Set.Icc 0 H.wc := hH.2.2.2.2.2.2.2.2.2.1 q
theorem ActmHighway.IsWellPosed.xi_nonneg {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (q : Fin m) : 0 ≤ H.xi q := (hH.xi_mem q).1
theorem ActmHighway.IsWellPosed.beta_mem {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (q : Fin m) : H.beta q ∈ Set.Ioo 0 1 := hH.2.2.2.2.2.2.2.2.2.2 q
theorem ActmHighway.IsWellPosed.beta_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (q : Fin m) : 0 < H.beta q := (hH.beta_mem q).1
theorem ActmHighway.IsWellPosed.beta_ne_zero {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (q : Fin m) : H.beta q ≠ 0 := ne_of_gt (hH.beta_pos q)
theorem ActmHighway.IsWellPosed.rhom_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    0 < H.rhom := lt_trans hH.rhoc_pos hH.rhoc_lt_rhom
theorem ActmHighway.IsWellPosed.peak_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    0 < H.vf * H.rhoc := mul_pos hH.vf_pos hH.rhoc_pos
theorem ActmHighway.IsWellPosed.barBeta_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (q : Fin m) : 0 < H.barBeta q := sub_pos.mpr (hH.beta_mem q).2
theorem ActmHighway.IsWellPosed.barBeta_ne_zero {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (q : Fin m) : H.barBeta q ≠ 0 := ne_of_gt (hH.barBeta_pos q)

/-! ### 2. Mainline, State, and Boundary-Input Indexing and Operating Regions -/

/-- Index type `Fin (3 * m + 1)` of mainline segments on a stretched highway with `m` ramp pairs. -/
abbrev ActmMainlineIdx (m : ℕ) := Fin (3 * m + 1)

/-- Mainline index `3 * q` of the `q`-th ramp-free mainline segment (`q : Fin (m + 1)`). -/
def noRampMainlineIdx {m : ℕ} (q : Fin (m + 1)) : ActmMainlineIdx m := ⟨3 * q.val, by omega⟩

/-- Mainline index `3 * q + 1` of the `q`-th on-ramp mainline segment (`q : Fin m`). -/
def onRampMainlineIdx {m : ℕ} (q : Fin m) : ActmMainlineIdx m := ⟨3 * q.val + 1, by omega⟩

/-- Mainline index `3 * q + 2` of the `q`-th off-ramp mainline segment (`q : Fin m`). -/
def offRampMainlineIdx {m : ℕ} (q : Fin m) : ActmMainlineIdx m := ⟨3 * q.val + 2, by omega⟩

@[simp, grind =] theorem val_noRampMainlineIdx {m : ℕ} (q : Fin (m + 1)) :
    (noRampMainlineIdx q).val = 3 * q.val := rfl
@[simp, grind =] theorem val_onRampMainlineIdx {m : ℕ} (q : Fin m) :
    (onRampMainlineIdx q).val = 3 * q.val + 1 := rfl
@[simp, grind =] theorem val_offRampMainlineIdx {m : ℕ} (q : Fin m) :
    (offRampMainlineIdx q).val = 3 * q.val + 2 := rfl

/-- Ramp-free mainline indices have residue `0` modulo `3`. -/
theorem noRampMainlineIdx_mod_three {m : ℕ} (q : Fin (m + 1)) :
    (noRampMainlineIdx q).val % 3 = 0 := by rw [val_noRampMainlineIdx]; omega

/-- On-ramp mainline indices have residue `1` modulo `3`. -/
theorem onRampMainlineIdx_mod_three {m : ℕ} (q : Fin m) :
    (onRampMainlineIdx q).val % 3 = 1 := by rw [val_onRampMainlineIdx]; omega

/-- Off-ramp mainline indices have residue `2` modulo `3`. -/
theorem offRampMainlineIdx_mod_three {m : ℕ} (q : Fin m) :
    (offRampMainlineIdx q).val % 3 = 2 := by rw [val_offRampMainlineIdx]; omega

theorem noRampMainlineIdx_injective {m : ℕ} : Function.Injective (noRampMainlineIdx (m := m)) := by
  intro q₁ q₂ h; have hv := congrArg Fin.val h; simp only [val_noRampMainlineIdx] at hv
  exact Fin.ext (by omega)

theorem onRampMainlineIdx_injective {m : ℕ} : Function.Injective (onRampMainlineIdx (m := m)) := by
  intro q₁ q₂ h; have hv := congrArg Fin.val h; simp only [val_onRampMainlineIdx] at hv
  exact Fin.ext (by omega)

theorem offRampMainlineIdx_injective {m : ℕ} :
    Function.Injective (offRampMainlineIdx (m := m)) := by
  intro q₁ q₂ h; have hv := congrArg Fin.val h; simp only [val_offRampMainlineIdx] at hv
  exact Fin.ext (by omega)

@[simp] theorem noRampMainlineIdx_inj {m : ℕ} {q₁ q₂ : Fin (m + 1)} :
    noRampMainlineIdx q₁ = noRampMainlineIdx q₂ ↔ q₁ = q₂ := noRampMainlineIdx_injective.eq_iff
@[simp] theorem onRampMainlineIdx_inj {m : ℕ} {q₁ q₂ : Fin m} :
    onRampMainlineIdx q₁ = onRampMainlineIdx q₂ ↔ q₁ = q₂ := onRampMainlineIdx_injective.eq_iff
@[simp] theorem offRampMainlineIdx_inj {m : ℕ} {q₁ q₂ : Fin m} :
    offRampMainlineIdx q₁ = offRampMainlineIdx q₂ ↔ q₁ = q₂ := offRampMainlineIdx_injective.eq_iff

@[simp] theorem noRampMainlineIdx_ne_onRampMainlineIdx {m : ℕ} (q₁ : Fin (m + 1)) (q₂ : Fin m) :
    noRampMainlineIdx q₁ ≠ onRampMainlineIdx q₂ := by
  intro h; have hv := congrArg Fin.val h; rw [val_noRampMainlineIdx, val_onRampMainlineIdx] at hv
  omega
@[simp] theorem onRampMainlineIdx_ne_noRampMainlineIdx {m : ℕ} (q₁ : Fin m) (q₂ : Fin (m + 1)) :
    onRampMainlineIdx q₁ ≠ noRampMainlineIdx q₂ :=
  (noRampMainlineIdx_ne_onRampMainlineIdx q₂ q₁).symm
@[simp] theorem noRampMainlineIdx_ne_offRampMainlineIdx {m : ℕ} (q₁ : Fin (m + 1)) (q₂ : Fin m) :
    noRampMainlineIdx q₁ ≠ offRampMainlineIdx q₂ := by
  intro h; have hv := congrArg Fin.val h; rw [val_noRampMainlineIdx, val_offRampMainlineIdx] at hv
  omega
@[simp] theorem offRampMainlineIdx_ne_noRampMainlineIdx {m : ℕ} (q₁ : Fin m) (q₂ : Fin (m + 1)) :
    offRampMainlineIdx q₁ ≠ noRampMainlineIdx q₂ :=
  (noRampMainlineIdx_ne_offRampMainlineIdx q₂ q₁).symm
@[simp] theorem onRampMainlineIdx_ne_offRampMainlineIdx {m : ℕ} (q₁ q₂ : Fin m) :
    onRampMainlineIdx q₁ ≠ offRampMainlineIdx q₂ := by
  intro h; have hv := congrArg Fin.val h; rw [val_onRampMainlineIdx, val_offRampMainlineIdx] at hv
  omega
@[simp] theorem offRampMainlineIdx_ne_onRampMainlineIdx {m : ℕ} (q₁ q₂ : Fin m) :
    offRampMainlineIdx q₁ ≠ onRampMainlineIdx q₂ :=
  (onRampMainlineIdx_ne_offRampMainlineIdx q₂ q₁).symm

/-- Exhaustive partition of `ActmMainlineIdx m`: every mainline segment is uniquely either a
ramp-free segment `noRampMainlineIdx q`, an on-ramp segment `onRampMainlineIdx q`, or an off-ramp
segment `offRampMainlineIdx q`. -/
theorem eq_noRamp_or_onRamp_or_offRamp {m : ℕ} (i : ActmMainlineIdx m) :
    (∃! q : Fin (m + 1), i = noRampMainlineIdx q) ∨
      (∃! q : Fin m, i = onRampMainlineIdx q) ∨
      (∃! q : Fin m, i = offRampMainlineIdx q) := by
  have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left
    let q0 : Fin (m + 1) := ⟨i.val / 3, by omega⟩
    have hq0 : i = noRampMainlineIdx q0 := Fin.ext (by dsimp [q0]; omega)
    exact ⟨q0, hq0, fun q hq ↦ noRampMainlineIdx_injective (hq.symm.trans hq0)⟩
  · right; left
    let q1 : Fin m := ⟨i.val / 3, by omega⟩
    have hq1 : i = onRampMainlineIdx q1 := Fin.ext (by dsimp [q1]; omega)
    exact ⟨q1, hq1, fun q hq ↦ onRampMainlineIdx_injective (hq.symm.trans hq1)⟩
  · right; right
    let q2 : Fin m := ⟨i.val / 3, by omega⟩
    have hq2 : i = offRampMainlineIdx q2 := Fin.ext (by dsimp [q2]; omega)
    exact ⟨q2, hq2, fun q hq ↦ offRampMainlineIdx_injective (hq.symm.trans hq2)⟩

/-- State coordinate index type `ActmMainlineIdx m ⊕ Fin m ⊕ Fin m`, ordering the `3 * m + 1`
mainline densities $\rho_i$, the `m` on-ramp densities $\hat{\rho}_q$, and the `m` off-ramp
densities $\check{\rho}_q$. -/
abbrev ActmStateIdx (m : ℕ) := ActmMainlineIdx m ⊕ Fin m ⊕ Fin m

/-- Total state dimension `N + N_I + N_O = (3 * m + 1) + m + m`. -/
theorem card_actmStateIdx (m : ℕ) :
    Fintype.card (ActmStateIdx m) = (3 * m + 1) + m + m := by
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- External boundary-input index type `Fin 2 ⊕ Fin m ⊕ Fin m`, ordering upstream mainline demand
$f_{\mathrm{in}}$ (`Sum.inl 0`), downstream mainline supply $f_{\mathrm{out}}$ (`Sum.inl 1`),
on-ramp demands $\hat{f}_q$, and off-ramp supplies $\check{f}_q$. -/
abbrev ActmInputIdx (m : ℕ) := Fin 2 ⊕ Fin m ⊕ Fin m

/-- Total external input dimension `2 + N_I + N_O = 2 + m + m`. -/
theorem card_actmInputIdx (m : ℕ) :
    Fintype.card (ActmInputIdx m) = 2 + m + m := by
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- Euclidean state space $\mathbb{R}^{N + N_I + N_O}$ of traffic densities across all mainline
and ramp cells. -/
abbrev ActmState (m : ℕ) := EuclideanSpace ℝ (ActmStateIdx m)

/-- Euclidean input space $\mathbb{R}^{2 + N_I + N_O}$ of boundary traffic demands and supplies. -/
abbrev ActmInput (m : ℕ) := EuclideanSpace ℝ (ActmInputIdx m)

/-- Physical state operating region $\mathcal{X} = [0, \rho_m]^n$ of admissible cell densities. -/
def actmStateRegion {m : ℕ} (H : ActmHighway m) : Set (ActmState m) :=
  {x | ∀ idx, x idx ∈ Set.Icc 0 H.rhom}

theorem actmStateRegion_def {m : ℕ} (H : ActmHighway m) :
    actmStateRegion H = {x | ∀ idx, x idx ∈ Set.Icc 0 H.rhom} := rfl

@[simp, grind =]
theorem mem_actmStateRegion_iff {m : ℕ} {H : ActmHighway m} {x : ActmState m} :
    x ∈ actmStateRegion H ↔ ∀ idx, x idx ∈ Set.Icc 0 H.rhom := Iff.rfl

/-- Zero-density state belongs to `actmStateRegion H` whenever `0 ≤ H.rhom`. -/
theorem zero_mem_actmStateRegion {m : ℕ} {H : ActmHighway m} (h : 0 ≤ H.rhom) :
    (0 : ActmState m) ∈ actmStateRegion H := fun _ ↦ ⟨le_rfl, h⟩

/-- Physical input operating region $\mathcal{U} = [0, v_f \rho_c]^{m_{\mathrm{in}}}$ of admissible
boundary demands and supplies. -/
def actmInputRegion {m : ℕ} (H : ActmHighway m) : Set (ActmInput m) :=
  {u | ∀ idx, u idx ∈ Set.Icc 0 (H.vf * H.rhoc)}

theorem actmInputRegion_def {m : ℕ} (H : ActmHighway m) :
    actmInputRegion H = {u | ∀ idx, u idx ∈ Set.Icc 0 (H.vf * H.rhoc)} := rfl

@[simp, grind =]
theorem mem_actmInputRegion_iff {m : ℕ} {H : ActmHighway m} {u : ActmInput m} :
    u ∈ actmInputRegion H ↔ ∀ idx, u idx ∈ Set.Icc 0 (H.vf * H.rhoc) := Iff.rfl

/-- Zero boundary input belongs to `actmInputRegion H` whenever `0 ≤ H.vf * H.rhoc`. -/
theorem zero_mem_actmInputRegion {m : ℕ} {H : ActmHighway m} (h : 0 ≤ H.vf * H.rhoc) :
    (0 : ActmInput m) ∈ actmInputRegion H := fun _ ↦ ⟨le_rfl, h⟩

/-! ### 3. Segment Demand/Supply and Five-Category Nonlinear State Evolution -/

/-- Demand $\delta_i$ of mainline segment `i` at state `x`, branching between off-ramp segments
(`i.val % 3 = 2`) and segments without an off-ramp. -/
noncomputable def actmSegDemand {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (i : ActmMainlineIdx m) : ℝ :=
  if _ : i.val % 3 = 2 then
    let q : Fin m := ⟨i.val / 3, by omega⟩
    mainlineDemandOffRamp H.vf H.wc H.rhoc H.rhom (H.beta q)
      (x (Sum.inl i)) (x (Sum.inr (Sum.inr q)))
  else
    mainlineDemandNoRamp H.vf H.rhoc (x (Sum.inl i))

theorem actmSegDemand_def {m : ℕ} (H : ActmHighway m) (x : ActmState m) (i : ActmMainlineIdx m) :
    actmSegDemand H x i =
      if _ : i.val % 3 = 2 then
        let q : Fin m := ⟨i.val / 3, by omega⟩
        mainlineDemandOffRamp H.vf H.wc H.rhoc H.rhom (H.beta q)
          (x (Sum.inl i)) (x (Sum.inr (Sum.inr q)))
      else
        mainlineDemandNoRamp H.vf H.rhoc (x (Sum.inl i)) := rfl

@[simp, grind =]
theorem actmSegDemand_noRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (q : Fin (m + 1)) :
    actmSegDemand H x (noRampMainlineIdx q) =
      mainlineDemandNoRamp H.vf H.rhoc (x (Sum.inl (noRampMainlineIdx q))) := by
  have hne : (noRampMainlineIdx q).val % 3 ≠ 2 := by rw [noRampMainlineIdx_mod_three]; decide
  rw [actmSegDemand_def, dite_eq_right_of_eq_false (eq_false hne)]

@[simp, grind =]
theorem actmSegDemand_onRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (q : Fin m) :
    actmSegDemand H x (onRampMainlineIdx q) =
      mainlineDemandNoRamp H.vf H.rhoc (x (Sum.inl (onRampMainlineIdx q))) := by
  have hne : (onRampMainlineIdx q).val % 3 ≠ 2 := by rw [onRampMainlineIdx_mod_three]; decide
  rw [actmSegDemand_def, dite_eq_right_of_eq_false (eq_false hne)]

@[simp, grind =]
theorem actmSegDemand_offRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (q : Fin m) :
    actmSegDemand H x (offRampMainlineIdx q) =
      mainlineDemandOffRamp H.vf H.wc H.rhoc H.rhom (H.beta q)
        (x (Sum.inl (offRampMainlineIdx q))) (x (Sum.inr (Sum.inr q))) := by
  have hmod : (offRampMainlineIdx q).val % 3 = 2 := offRampMainlineIdx_mod_three q
  have hdiv : (⟨(offRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
    Fin.ext (by simp only [val_offRampMainlineIdx]; omega)
  rw [actmSegDemand_def, dite_eq_left_of_eq_true (eq_true hmod), hdiv]

/-- Supply $\sigma_i$ of mainline segment `i` at state `x`, branching between on-ramp segments
(`i.val % 3 = 1`) and segments without an on-ramp. -/
noncomputable def actmSegSupply {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (i : ActmMainlineIdx m) : ℝ :=
  if _ : i.val % 3 = 1 then
    let q : Fin m := ⟨i.val / 3, by omega⟩
    mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
      (x (Sum.inl i)) (x (Sum.inr (Sum.inl q)))
  else
    mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x (Sum.inl i))

theorem actmSegSupply_def {m : ℕ} (H : ActmHighway m) (x : ActmState m) (i : ActmMainlineIdx m) :
    actmSegSupply H x i =
      if _ : i.val % 3 = 1 then
        let q : Fin m := ⟨i.val / 3, by omega⟩
        mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
          (x (Sum.inl i)) (x (Sum.inr (Sum.inl q)))
      else
        mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x (Sum.inl i)) := rfl

@[simp, grind =]
theorem actmSegSupply_noRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (q : Fin (m + 1)) :
    actmSegSupply H x (noRampMainlineIdx q) =
      mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x (Sum.inl (noRampMainlineIdx q))) := by
  have hne : (noRampMainlineIdx q).val % 3 ≠ 1 := by rw [noRampMainlineIdx_mod_three]; decide
  rw [actmSegSupply_def, dite_eq_right_of_eq_false (eq_false hne)]

@[simp, grind =]
theorem actmSegSupply_onRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (q : Fin m) :
    actmSegSupply H x (onRampMainlineIdx q) =
      mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
        (x (Sum.inl (onRampMainlineIdx q))) (x (Sum.inr (Sum.inl q))) := by
  have hmod : (onRampMainlineIdx q).val % 3 = 1 := onRampMainlineIdx_mod_three q
  have hdiv : (⟨(onRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
    Fin.ext (by simp only [val_onRampMainlineIdx]; omega)
  rw [actmSegSupply_def, dite_eq_left_of_eq_true (eq_true hmod), hdiv]

@[simp, grind =]
theorem actmSegSupply_offRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (q : Fin m) :
    actmSegSupply H x (offRampMainlineIdx q) =
      mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x (Sum.inl (offRampMainlineIdx q))) := by
  have hne : (offRampMainlineIdx q).val % 3 ≠ 1 := by rw [offRampMainlineIdx_mod_three]; decide
  rw [actmSegSupply_def, dite_eq_right_of_eq_false (eq_false hne)]

/-- Boundary-extended upstream demand $\delta_{i-1}$ entering mainline segment `i`: equals external
upstream demand $f_{\mathrm{in}} = u(\mathrm{inl}\,0)$ at the first segment `i = 0`, and
`actmSegDemand` of the preceding mainline segment otherwise. -/
noncomputable def actmUpstreamDemand {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (i : ActmMainlineIdx m) : ℝ :=
  if _ : i.val = 0 then u (Sum.inl 0) else actmSegDemand H x ⟨i.val - 1, by omega⟩

theorem actmUpstreamDemand_def {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (i : ActmMainlineIdx m) :
    actmUpstreamDemand H x u i =
      if _ : i.val = 0 then u (Sum.inl 0) else actmSegDemand H x ⟨i.val - 1, by omega⟩ := rfl

@[simp, grind =]
theorem actmUpstreamDemand_zero {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m) :
    actmUpstreamDemand H x u 0 = u (Sum.inl 0) := rfl

@[simp]
theorem actmUpstreamDemand_noRamp_zero {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) :
    actmUpstreamDemand H x u (noRampMainlineIdx 0) = u (Sum.inl 0) := rfl

@[simp]
theorem actmUpstreamDemand_noRamp_succ {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (q : Fin m) :
    actmUpstreamDemand H x u (noRampMainlineIdx q.succ) =
      actmSegDemand H x (offRampMainlineIdx q) := by
  have hne : (noRampMainlineIdx q.succ).val ≠ 0 := by
    rw [val_noRampMainlineIdx, Fin.val_succ]; omega
  have hpred : (⟨(noRampMainlineIdx q.succ).val - 1, by omega⟩ : ActmMainlineIdx m) =
      offRampMainlineIdx q := by
    apply Fin.ext; simp only [val_noRampMainlineIdx, Fin.val_succ, val_offRampMainlineIdx]; omega
  rw [actmUpstreamDemand_def, dite_eq_right_of_eq_false (eq_false hne), hpred]

@[simp, grind =]
theorem actmUpstreamDemand_onRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin m) :
    actmUpstreamDemand H x u (onRampMainlineIdx q) =
      actmSegDemand H x (noRampMainlineIdx q.castSucc) := by
  have hne : (onRampMainlineIdx q).val ≠ 0 := by rw [val_onRampMainlineIdx]; omega
  have hpred : (⟨(onRampMainlineIdx q).val - 1, by omega⟩ : ActmMainlineIdx m) =
      noRampMainlineIdx q.castSucc :=
    Fin.ext (by simp only [val_onRampMainlineIdx, val_noRampMainlineIdx, Fin.val_castSucc]; omega)
  rw [actmUpstreamDemand_def, dite_eq_right_of_eq_false (eq_false hne), hpred]

@[simp, grind =]
theorem actmUpstreamDemand_offRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin m) :
    actmUpstreamDemand H x u (offRampMainlineIdx q) =
      actmSegDemand H x (onRampMainlineIdx q) := by
  have hne : (offRampMainlineIdx q).val ≠ 0 := by rw [val_offRampMainlineIdx]; omega
  have hpred : (⟨(offRampMainlineIdx q).val - 1, by omega⟩ : ActmMainlineIdx m) =
      onRampMainlineIdx q :=
    Fin.ext (by simp only [val_offRampMainlineIdx, val_onRampMainlineIdx]; omega)
  rw [actmUpstreamDemand_def, dite_eq_right_of_eq_false (eq_false hne), hpred]

/-- Boundary-extended downstream supply $\sigma_{i+1}$ facing mainline segment `i`: equals external
downstream supply $f_{\mathrm{out}} = u(\mathrm{inl}\,1)$ at the terminal segment `i.val = 3 * m`,
and `actmSegSupply` of the succeeding mainline segment otherwise. -/
noncomputable def actmDownstreamSupply {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (i : ActmMainlineIdx m) : ℝ :=
  if _ : i.val = 3 * m then u (Sum.inl 1) else actmSegSupply H x ⟨i.val + 1, by omega⟩

theorem actmDownstreamSupply_def {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (i : ActmMainlineIdx m) :
    actmDownstreamSupply H x u i =
      if _ : i.val = 3 * m then u (Sum.inl 1) else actmSegSupply H x ⟨i.val + 1, by omega⟩ := rfl

@[simp, grind =]
theorem actmDownstreamSupply_last {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m) :
    actmDownstreamSupply H x u (Fin.last (3 * m)) = u (Sum.inl 1) :=
  dite_eq_left_of_eq_true (eq_true rfl)

@[simp]
theorem actmDownstreamSupply_noRamp_last {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) :
    actmDownstreamSupply H x u (noRampMainlineIdx (Fin.last m)) = u (Sum.inl 1) :=
  dite_eq_left_of_eq_true (eq_true rfl)

@[simp]
theorem actmDownstreamSupply_noRamp_castSucc {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (q : Fin m) :
    actmDownstreamSupply H x u (noRampMainlineIdx q.castSucc) =
      actmSegSupply H x (onRampMainlineIdx q) := by
  have hne : (noRampMainlineIdx q.castSucc).val ≠ 3 * m := by
    rw [val_noRampMainlineIdx, Fin.val_castSucc]; omega
  have hsucc : (⟨(noRampMainlineIdx q.castSucc).val + 1, by omega⟩ : ActmMainlineIdx m) =
      onRampMainlineIdx q :=
    Fin.ext (by simp only [val_noRampMainlineIdx, Fin.val_castSucc, val_onRampMainlineIdx])
  rw [actmDownstreamSupply_def, dite_eq_right_of_eq_false (eq_false hne), hsucc]

@[simp, grind =]
theorem actmDownstreamSupply_onRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin m) :
    actmDownstreamSupply H x u (onRampMainlineIdx q) =
      actmSegSupply H x (offRampMainlineIdx q) := by
  have hne : (onRampMainlineIdx q).val ≠ 3 * m := by rw [val_onRampMainlineIdx]; omega
  have hsucc : (⟨(onRampMainlineIdx q).val + 1, by omega⟩ : ActmMainlineIdx m) =
      offRampMainlineIdx q := Fin.ext (by simp only [val_onRampMainlineIdx, val_offRampMainlineIdx])
  rw [actmDownstreamSupply_def, dite_eq_right_of_eq_false (eq_false hne), hsucc]

@[simp, grind =]
theorem actmDownstreamSupply_offRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin m) :
    actmDownstreamSupply H x u (offRampMainlineIdx q) =
      actmSegSupply H x (noRampMainlineIdx q.succ) := by
  have hne : (offRampMainlineIdx q).val ≠ 3 * m := by rw [val_offRampMainlineIdx]; omega
  have hsucc : (⟨(offRampMainlineIdx q).val + 1, by omega⟩ : ActmMainlineIdx m) =
      noRampMainlineIdx q.succ :=
    Fin.ext (by simp only [val_offRampMainlineIdx, val_noRampMainlineIdx, Fin.val_succ]; omega)
  rw [actmDownstreamSupply_def, dite_eq_right_of_eq_false (eq_false hne), hsucc]

/-- One-step nonlinear ACTM state-evolution operator mapping current densities `x` and boundary
inputs `u` to the next-step densities `x[k + 1]` across all mainline, on-ramp, and off-ramp
segments. -/
noncomputable def actmNextState {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) : ActmState m :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl i =>
      let qIn := min (actmUpstreamDemand H x u i) (actmSegSupply H x i)
      let qOut := min (actmSegDemand H x i) (actmDownstreamSupply H x u i)
      if _ : i.val % 3 = 1 then
        let q : Fin m := ⟨i.val / 3, by omega⟩
        x (Sum.inl i) + (H.timeStep / H.segLen) *
          (qIn - qOut + onRampMergeFlow H.vf H.wc H.rhoc H.rhom (H.xi q)
            (x (Sum.inl i)) (x (Sum.inr (Sum.inl q))))
      else if _ : i.val % 3 = 2 then
        let q : Fin m := ⟨i.val / 3, by omega⟩
        x (Sum.inl i) + (H.timeStep / H.segLen) * (qIn - (1 / H.barBeta q) * qOut)
      else
        x (Sum.inl i) + (H.timeStep / H.segLen) * (qIn - qOut)
    | Sum.inr (Sum.inl q) =>
      let i := onRampMainlineIdx q
      x (Sum.inr (Sum.inl q)) + (H.timeStep / H.segLen) *
        (onRampInflow H.wc H.vf H.rhom H.rhoc (x (Sum.inr (Sum.inl q))) (u (Sum.inr (Sum.inl q))) -
          onRampMergeFlow H.vf H.wc H.rhoc H.rhom (H.xi q)
            (x (Sum.inl i)) (x (Sum.inr (Sum.inl q))))
    | Sum.inr (Sum.inr q) =>
      let j := offRampMainlineIdx q
      x (Sum.inr (Sum.inr q)) + (H.timeStep / H.segLen) *
        ((H.beta q / H.barBeta q) * min (actmSegDemand H x j) (actmDownstreamSupply H x u j) -
          offRampOutflow H.vf H.rhoc (x (Sum.inr (Sum.inr q))) (u (Sum.inr (Sum.inr q))))

theorem actmNextState_def {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (idx : ActmStateIdx m) :
    actmNextState H x u idx =
      match idx with
      | Sum.inl i =>
        let qIn := min (actmUpstreamDemand H x u i) (actmSegSupply H x i)
        let qOut := min (actmSegDemand H x i) (actmDownstreamSupply H x u i)
        if _ : i.val % 3 = 1 then
          let q : Fin m := ⟨i.val / 3, by omega⟩
          x (Sum.inl i) + (H.timeStep / H.segLen) *
            (qIn - qOut + onRampMergeFlow H.vf H.wc H.rhoc H.rhom (H.xi q)
              (x (Sum.inl i)) (x (Sum.inr (Sum.inl q))))
        else if _ : i.val % 3 = 2 then
          let q : Fin m := ⟨i.val / 3, by omega⟩
          x (Sum.inl i) + (H.timeStep / H.segLen) * (qIn - (1 / H.barBeta q) * qOut)
        else
          x (Sum.inl i) + (H.timeStep / H.segLen) * (qIn - qOut)
      | Sum.inr (Sum.inl q) =>
        let i := onRampMainlineIdx q
        x (Sum.inr (Sum.inl q)) + (H.timeStep / H.segLen) *
          (onRampInflow H.wc H.vf H.rhom H.rhoc
              (x (Sum.inr (Sum.inl q))) (u (Sum.inr (Sum.inl q))) -
            onRampMergeFlow H.vf H.wc H.rhoc H.rhom (H.xi q)
              (x (Sum.inl i)) (x (Sum.inr (Sum.inl q))))
      | Sum.inr (Sum.inr q) =>
        let j := offRampMainlineIdx q
        x (Sum.inr (Sum.inr q)) + (H.timeStep / H.segLen) *
          ((H.beta q / H.barBeta q) * min (actmSegDemand H x j) (actmDownstreamSupply H x u j) -
            offRampOutflow H.vf H.rhoc (x (Sum.inr (Sum.inr q))) (u (Sum.inr (Sum.inr q)))) := rfl

/-- State-evolution equation on a ramp-free mainline segment `i = noRampMainlineIdx q`. -/
@[simp, grind =]
theorem actmNextState_noRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin (m + 1)) :
    actmNextState H x u (Sum.inl (noRampMainlineIdx q)) =
      x (Sum.inl (noRampMainlineIdx q)) + (H.timeStep / H.segLen) *
        (min (actmUpstreamDemand H x u (noRampMainlineIdx q))
            (actmSegSupply H x (noRampMainlineIdx q)) -
          min (actmSegDemand H x (noRampMainlineIdx q))
            (actmDownstreamSupply H x u (noRampMainlineIdx q))) := by
  have h1 : (noRampMainlineIdx q).val % 3 ≠ 1 := by rw [noRampMainlineIdx_mod_three]; decide
  have h2 : (noRampMainlineIdx q).val % 3 ≠ 2 := by rw [noRampMainlineIdx_mod_three]; decide
  rw [actmNextState_def]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- State-evolution equation on an on-ramp mainline segment `i = onRampMainlineIdx q`. -/
@[simp, grind =]
theorem actmNextState_onRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin m) :
    actmNextState H x u (Sum.inl (onRampMainlineIdx q)) =
      x (Sum.inl (onRampMainlineIdx q)) + (H.timeStep / H.segLen) *
        (min (actmUpstreamDemand H x u (onRampMainlineIdx q))
            (actmSegSupply H x (onRampMainlineIdx q)) -
          min (actmSegDemand H x (onRampMainlineIdx q))
            (actmDownstreamSupply H x u (onRampMainlineIdx q)) +
          onRampMergeFlow H.vf H.wc H.rhoc H.rhom (H.xi q)
            (x (Sum.inl (onRampMainlineIdx q))) (x (Sum.inr (Sum.inl q)))) := by
  have h1 : (onRampMainlineIdx q).val % 3 = 1 := onRampMainlineIdx_mod_three q
  have hdiv : (⟨(onRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
    Fin.ext (by simp only [val_onRampMainlineIdx]; omega)
  rw [actmNextState_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true h1), hdiv]

/-- State-evolution equation on an off-ramp mainline segment `i = offRampMainlineIdx q`. -/
@[simp, grind =]
theorem actmNextState_offRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin m) :
    actmNextState H x u (Sum.inl (offRampMainlineIdx q)) =
      x (Sum.inl (offRampMainlineIdx q)) + (H.timeStep / H.segLen) *
        (min (actmUpstreamDemand H x u (offRampMainlineIdx q))
            (actmSegSupply H x (offRampMainlineIdx q)) -
          (1 / H.barBeta q) *
            min (actmSegDemand H x (offRampMainlineIdx q))
              (actmDownstreamSupply H x u (offRampMainlineIdx q))) := by
  have h1 : (offRampMainlineIdx q).val % 3 ≠ 1 := by rw [offRampMainlineIdx_mod_three]; decide
  have h2 : (offRampMainlineIdx q).val % 3 = 2 := offRampMainlineIdx_mod_three q
  have hdiv : (⟨(offRampMainlineIdx q).val / 3, by omega⟩ : Fin m) = q :=
    Fin.ext (by simp only [val_offRampMainlineIdx]; omega)
  rw [actmNextState_def]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2), hdiv]

/-- State-evolution equation on an on-ramp cell `Sum.inr (Sum.inl q)` attached to mainline segment
`onRampMainlineIdx q`. -/
@[simp, grind =]
theorem actmNextState_onRampCell {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin m) :
    actmNextState H x u (Sum.inr (Sum.inl q)) =
      x (Sum.inr (Sum.inl q)) + (H.timeStep / H.segLen) *
        (onRampInflow H.wc H.vf H.rhom H.rhoc (x (Sum.inr (Sum.inl q))) (u (Sum.inr (Sum.inl q))) -
          onRampMergeFlow H.vf H.wc H.rhoc H.rhom (H.xi q)
            (x (Sum.inl (onRampMainlineIdx q))) (x (Sum.inr (Sum.inl q)))) := rfl

/-- State-evolution equation on an off-ramp cell `Sum.inr (Sum.inr q)` attached to mainline segment
`offRampMainlineIdx q`. -/
@[simp, grind =]
theorem actmNextState_offRampCell {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (q : Fin m) :
    actmNextState H x u (Sum.inr (Sum.inr q)) =
      x (Sum.inr (Sum.inr q)) + (H.timeStep / H.segLen) *
        ((H.beta q / H.barBeta q) *
            min (actmSegDemand H x (offRampMainlineIdx q))
              (actmDownstreamSupply H x u (offRampMainlineIdx q)) -
          offRampOutflow H.vf H.rhoc (x (Sum.inr (Sum.inr q))) (u (Sum.inr (Sum.inr q)))) := rfl

/-! ### 4. Concrete Instantiated Highway Benchmarks -/

/-- Four-segment stretched highway (`m = 1`, `N = 4` mainline segments, `1` on-ramp on segment 2,
`1` off-ramp on segment 3, `n = 6` total cells) with standard highway parameters `vf = 260 / 9` m/s,
`wc = 20 / 3` m/s, `rhoc = 249 / 10000` veh/m, exact fundamental-diagram jam density `rhom`,
`segLen = 400` m, and time step `T`. -/
noncomputable def benchmarkHighway4 (T : ℝ := 1) : ActmHighway 1 where
  vf := 260 / 9
  wc := 20 / 3
  rhoc := 249 / 10000
  rhom := 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3)
  segLen := 400
  timeStep := T
  xi := fun _ ↦ 2
  beta := fun _ ↦ 1 / 5

@[simp] theorem benchmarkHighway4_vf (T : ℝ) : (benchmarkHighway4 T).vf = 260 / 9 := rfl
@[simp] theorem benchmarkHighway4_wc (T : ℝ) : (benchmarkHighway4 T).wc = 20 / 3 := rfl
@[simp] theorem benchmarkHighway4_rhoc (T : ℝ) : (benchmarkHighway4 T).rhoc = 249 / 10000 := rfl
@[simp] theorem benchmarkHighway4_rhom (T : ℝ) :
    (benchmarkHighway4 T).rhom = 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3) := rfl
@[simp] theorem benchmarkHighway4_segLen (T : ℝ) : (benchmarkHighway4 T).segLen = 400 := rfl
@[simp] theorem benchmarkHighway4_timeStep (T : ℝ) : (benchmarkHighway4 T).timeStep = T := rfl
@[simp] theorem benchmarkHighway4_xi (T : ℝ) (q : Fin 1) : (benchmarkHighway4 T).xi q = 2 := rfl
@[simp] theorem benchmarkHighway4_beta (T : ℝ) (q : Fin 1) :
    (benchmarkHighway4 T).beta q = 1 / 5 := rfl

/-- Seven-segment stretched highway (`m = 2`, `N = 7` mainline segments, `2` on-ramps on segments
2 and 5, `2` off-ramps on segments 3 and 6, `n = 11` total cells) with standard highway parameters
`vf = 260 / 9` m/s, `wc = 20 / 3` m/s, `rhoc = 249 / 10000` veh/m, exact fundamental-diagram jam
density `rhom`, `segLen = 400` m, and time step `T`. -/
noncomputable def benchmarkHighway7 (T : ℝ := 1) : ActmHighway 2 where
  vf := 260 / 9
  wc := 20 / 3
  rhoc := 249 / 10000
  rhom := 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3)
  segLen := 400
  timeStep := T
  xi := fun _ ↦ 2
  beta := fun _ ↦ 1 / 5

@[simp] theorem benchmarkHighway7_vf (T : ℝ) : (benchmarkHighway7 T).vf = 260 / 9 := rfl
@[simp] theorem benchmarkHighway7_wc (T : ℝ) : (benchmarkHighway7 T).wc = 20 / 3 := rfl
@[simp] theorem benchmarkHighway7_rhoc (T : ℝ) : (benchmarkHighway7 T).rhoc = 249 / 10000 := rfl
@[simp] theorem benchmarkHighway7_rhom (T : ℝ) :
    (benchmarkHighway7 T).rhom = 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3) := rfl
@[simp] theorem benchmarkHighway7_segLen (T : ℝ) : (benchmarkHighway7 T).segLen = 400 := rfl
@[simp] theorem benchmarkHighway7_timeStep (T : ℝ) : (benchmarkHighway7 T).timeStep = T := rfl
@[simp] theorem benchmarkHighway7_xi (T : ℝ) (q : Fin 2) : (benchmarkHighway7 T).xi q = 2 := rfl
@[simp] theorem benchmarkHighway7_beta (T : ℝ) (q : Fin 2) :
    (benchmarkHighway7 T).beta q = 1 / 5 := rfl

/-- Highway A (`m = 4`, `N = 13` mainline segments, `4` on-ramps, `4` off-ramps, `n = 21` total
cells, approximately `3.2` miles) configured with standard case-study parameters and `T = 1` s. -/
noncomputable def highwayA : ActmHighway 4 where
  vf := 260 / 9
  wc := 20 / 3
  rhoc := 249 / 10000
  rhom := 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3)
  segLen := 400
  timeStep := 1
  xi := fun _ ↦ 2
  beta := fun _ ↦ 1 / 5

@[simp] theorem highwayA_vf : highwayA.vf = 260 / 9 := rfl
@[simp] theorem highwayA_wc : highwayA.wc = 20 / 3 := rfl
@[simp] theorem highwayA_rhoc : highwayA.rhoc = 249 / 10000 := rfl
@[simp] theorem highwayA_rhom :
    highwayA.rhom = 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3) := rfl
@[simp] theorem highwayA_segLen : highwayA.segLen = 400 := rfl
@[simp] theorem highwayA_timeStep : highwayA.timeStep = 1 := rfl
@[simp] theorem highwayA_xi (q : Fin 4) : highwayA.xi q = 2 := rfl
@[simp] theorem highwayA_beta (q : Fin 4) : highwayA.beta q = 1 / 5 := rfl

/-- Highway B (`m = 13`, `N = 40` mainline segments, `13` on-ramps, `13` off-ramps, `n = 66` total
cells, approximately `9.9` miles) configured with standard case-study parameters and `T = 1` s. -/
noncomputable def highwayB : ActmHighway 13 where
  vf := 260 / 9
  wc := 20 / 3
  rhoc := 249 / 10000
  rhom := 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3)
  segLen := 400
  timeStep := 1
  xi := fun _ ↦ 2
  beta := fun _ ↦ 1 / 5

@[simp] theorem highwayB_vf : highwayB.vf = 260 / 9 := rfl
@[simp] theorem highwayB_wc : highwayB.wc = 20 / 3 := rfl
@[simp] theorem highwayB_rhoc : highwayB.rhoc = 249 / 10000 := rfl
@[simp] theorem highwayB_rhom :
    highwayB.rhom = 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3) := rfl
@[simp] theorem highwayB_segLen : highwayB.segLen = 400 := rfl
@[simp] theorem highwayB_timeStep : highwayB.timeStep = 1 := rfl
@[simp] theorem highwayB_xi (q : Fin 13) : highwayB.xi q = 2 := rfl
@[simp] theorem highwayB_beta (q : Fin 13) : highwayB.beta q = 1 / 5 := rfl

private lemma standardParams_wellPosed {T : ℝ} (hT : T ∈ Set.Ioc 0 1) :
    0 < (260 / 9 : ℝ) ∧ 0 < (20 / 3 : ℝ) ∧ 0 < (249 / 10000 : ℝ) ∧
      (249 / 10000 : ℝ) < 249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3) ∧
      (260 / 9 : ℝ) * (249 / 10000) =
        (20 / 3) * (249 / 10000 + (260 / 9) * (249 / 10000) / (20 / 3) - 249 / 10000) ∧
      0 < (400 : ℝ) ∧ 0 < T ∧ (260 / 9 : ℝ) * T / 400 ≤ 1 ∧
      (2 : ℝ) ∈ Set.Icc 0 (20 / 3) ∧ (1 / 5 : ℝ) ∈ Set.Ioo 0 1 := by
  rcases hT with ⟨hT0, hT1⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hT0, ?_,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  linarith

/-- Well-posedness of `benchmarkHighway4 T` for every step duration `T ∈ (0, 1]`. -/
theorem isWellPosed_benchmarkHighway4 {T : ℝ} (hT : T ∈ Set.Ioc 0 1) :
    (benchmarkHighway4 T).IsWellPosed := by
  obtain ⟨hvf, hwc, hrhoc, hrhom, hfd, hl, hT0, hcfl, hxi, hbeta⟩ := standardParams_wellPosed hT
  exact ⟨by omega, hvf, hwc, hrhoc, hrhom, hfd, hl, hT0, hcfl, fun _ ↦ hxi, fun _ ↦ hbeta⟩

/-- Well-posedness of `benchmarkHighway7 T` for every step duration `T ∈ (0, 1]`. -/
theorem isWellPosed_benchmarkHighway7 {T : ℝ} (hT : T ∈ Set.Ioc 0 1) :
    (benchmarkHighway7 T).IsWellPosed := by
  obtain ⟨hvf, hwc, hrhoc, hrhom, hfd, hl, hT0, hcfl, hxi, hbeta⟩ := standardParams_wellPosed hT
  exact ⟨by omega, hvf, hwc, hrhoc, hrhom, hfd, hl, hT0, hcfl, fun _ ↦ hxi, fun _ ↦ hbeta⟩

/-- Well-posedness of the 21-cell benchmark `highwayA`. -/
theorem isWellPosed_highwayA : highwayA.IsWellPosed := by
  obtain ⟨hvf, hwc, hrhoc, hrhom, hfd, hl, hT0, hcfl, hxi, hbeta⟩ :=
    standardParams_wellPosed (T := 1) ⟨by norm_num, le_rfl⟩
  exact ⟨by omega, hvf, hwc, hrhoc, hrhom, hfd, hl, hT0, hcfl, fun _ ↦ hxi, fun _ ↦ hbeta⟩

/-- Well-posedness of the 66-cell benchmark `highwayB`. -/
theorem isWellPosed_highwayB : highwayB.IsWellPosed := by
  obtain ⟨hvf, hwc, hrhoc, hrhom, hfd, hl, hT0, hcfl, hxi, hbeta⟩ :=
    standardParams_wellPosed (T := 1) ⟨by norm_num, le_rfl⟩
  exact ⟨by omega, hvf, hwc, hrhoc, hrhom, hfd, hl, hT0, hcfl, fun _ ↦ hxi, fun _ ↦ hbeta⟩

end Papers.arxiv_2110_00912
