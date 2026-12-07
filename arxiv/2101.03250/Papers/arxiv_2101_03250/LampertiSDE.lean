module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_03250.LampertiTransform
public import Papers.arxiv_2101_03250.RegimeSwitchingIto

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Independence.Sup

/-!
# Lamperti Transformation for Regime-Switching SDEs and Wong--Zakai ODEs

Algebraic drift/diffusion/Stratonovich cancellation identities for `lampertiH`, left-limit and
jump-term rewrite identities along continuous paths `X` and càdlàg jump paths `J`, Theorem 3.1
(Eq. (3.2)) showing that `L_t := h_{J_t}(t, X_t)` solves the unit-diffusion regime-switching SDE
with jumps, Remark 3.2 on injectivity and inverse recovery `X_t = h^{-1}_{J_t}(t, L_t)`, and the
Section 4.1 Wong--Zakai Lamperti equation (Eq. (4.3)), formalizing lines 447--530 and 638--645 of
`On_Wong_Zakai_approximations_for_MMSDE.tex` (`arXiv:2101.03250v2`).

## Main declarations

* `lamperti_drift_identity`, `lamperti_diff_identity`, `lamperti_wongZakai_identity`:
  algebraic drift, unit-diffusion, and Stratonovich-ODE cancellation identities.
* `tendsto_lampertiTransform_nhdsLT`, `leftLim_lampertiTransform`, `lamperti_jump_identity`,
  `isCadlag_lampertiTransform`: left-limit behavior, jump rewrite, and càdlàg regularity of
  `t ↦ lampertiH σ x₀ (J t) t (X t)`.
* `IsRegimeSwitchingSDESol`, `isRegimeSwitchingSDESol_of_isItoProcess`,
  `IsRegimeSwitchingSDESol.eq_indist_drift`,
  `exists_isRegimeSwitchingSDESol_naturalJointFiltration`,
  `isFilteredPreBrownianReal_lampertiTransform_sde`, `lampertiTransform_sde`: regime-switching SDE
  solution predicate (Eq. (1.1)), natural joint filtration witness, and Theorem 3.1 (Eq. (3.2)).
* `lampertiTransform_injective`, `recover_from_lampertiTransform`, `lampertiTransform_recover`:
  Remark 3.2.
* `lampertiTransform_wongZakai_bv`, `lampertiTransform_wongZakai_ode`: Section 4.1 Wong--Zakai
  Lamperti equation (Eq. (4.3)) for continuous bounded-variation and `C¹` drivers.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2101_03250

/-! ### 1. Lamperti Algebraic Identities, Left Limits, and Jump Cancellation -/

section AlgebraicAndJumpIdentities

private lemma continuous_sigma_snd {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (i : E) {t : ℝ} (ht : 0 ≤ t) : Continuous (fun y ↦ σ i t y) :=
  (h₁.sigma_c11 i).isC00HalfPlane.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨ht, trivial⟩

/-- **Lamperti drift cancellation identity (Theorem 3.1, Eq. (3.3))**: for every regime
`i : E`, `0 ≤ t`, and `x : ℝ`,
`∂₁^+ h_i(t, x) + ∂₂ h_i(t, x) μ_i(t, x) + (1/2) ∂₂₂ h_i(t, x) σ_i(t, x)² = μ_i^*(t, h_i(t, x))`. -/
theorem lamperti_drift_identity {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    partial1Within (lampertiH σ x₀ i) t x + partial2 (lampertiH σ x₀ i) t x * μ i t x +
      (1 / 2) * partial22 (lampertiH σ x₀ i) t x * (σ i t x) ^ 2 =
    lampertiDrift μ σ x₀ i t (lampertiH σ x₀ i t x) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  have hcont := continuous_sigma_snd h₁ i ht
  have hne : σ i t x ≠ 0 := hb.sigma_ne_zero i ht x
  rw [lampertiDrift_apply, lampertiHInv_lampertiH hb ht hcont x₀ x,
    partial2_lampertiH hb ht hcont x₀ x, partial22_lampertiH h₁ h₂ x₀ i ht x]
  field_simp; ring

/-- **Lamperti unit-diffusion identity (Theorem 3.1, line 503)**:
`∂₂ h_i(t, x) * σ_i(t, x) = 1` for `0 ≤ t`. -/
theorem lamperti_diff_identity {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    partial2 (lampertiH σ x₀ i) t x * σ i t x = 1 := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  rw [partial2_lampertiH hb ht (continuous_sigma_snd h₁ i ht) x₀ x,
    inv_mul_cancel₀ (hb.sigma_ne_zero i ht x)]

/-- **Wong--Zakai / Stratonovich drift-diffusion cancellation identity (Eq. (4.3))**:
for `0 ≤ t`, applying `∂₁^+ h_i + ∂₂ h_i * ((μ_i - (1/2) σ_i ∂₂ σ_i) + σ_i f')` yields
`μ_i^*(t, h_i(t, x)) + f'`. -/
theorem lamperti_wongZakai_identity {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x f' : ℝ) :
    partial1Within (lampertiH σ x₀ i) t x +
      partial2 (lampertiH σ x₀ i) t x *
        ((μ i t x - (1 / 2) * σ i t x * partial2 (σ i) t x) + σ i t x * f') =
    lampertiDrift μ σ x₀ i t (lampertiH σ x₀ i t x) + f' := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  have hcont := continuous_sigma_snd h₁ i ht
  have hne : σ i t x ≠ 0 := hb.sigma_ne_zero i ht x
  rw [lampertiDrift_apply, lampertiHInv_lampertiH hb ht hcont x₀ x,
    partial2_lampertiH hb ht hcont x₀ x]
  field_simp; ring

/-- Left limit along `𝓝[<] s` (`s > 0`) of `L t := lampertiH σ x₀ (J t) t (X t)` for a
continuous path `X : ℝ≥0 → ℝ` and càdlàg jump path `J : ℝ≥0 → E`. -/
theorem tendsto_lampertiTransform_nhdsLT {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X : ℝ≥0 → ℝ} (hX : Continuous X)
    {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X u)) (𝓝[<] s)
      (𝓝 (lampertiH σ x₀ (jumpLeftLimit J s) (s : ℝ) (X s))) := by
  obtain ⟨δ, hδ, hJ_left⟩ := jumpLeftLimit_spec hJ hs
  have hcont : Continuous
      (fun u : ℝ≥0 ↦ lampertiHExtended σ x₀ (jumpLeftLimit J s) (u : ℝ) (X u)) :=
    (isC12_lampertiHExtended h₁ h₂ x₀ (jumpLeftLimit J s)).isC00.comp
      (NNReal.continuous_coe.prodMk hX)
  have hcont' : Continuous (fun u : ℝ≥0 ↦ lampertiH σ x₀ (jumpLeftLimit J s) (u : ℝ) (X u)) := by
    simpa only [lampertiHExtended_of_nonneg σ x₀ _ (NNReal.coe_nonneg _)] using hcont
  refine (hcont'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (tsub_lt_self hs hδ)] with u hu
  have hlt : s < u + δ := by
    by_cases hle : δ ≤ s
    · exact (tsub_add_cancel_of_le hle).symm.trans_lt (by gcongr; exact hu.1)
    · exact (not_le.mp hle).trans (lt_add_of_pos_left δ (lt_of_le_of_lt zero_le hu.1))
  rw [hJ_left u hu.2 hlt]

private lemma nhdsLT_neBot_rs {s : ℝ≥0} (hs : 0 < s) : (𝓝[<] s).NeBot :=
  Filter.neBot_iff.mpr fun hbot ↦ by
    obtain ⟨l, hlt, hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).mp
      (Filter.empty_mem_iff_bot.mpr hbot)
    obtain ⟨m, hm1, hm2⟩ := exists_between (α := ℝ≥0) hlt
    exact hl ⟨hm1, hm2⟩

/-- Explicit left limit `Function.leftLim L s = h_{J_{s-}}(s, X_s)` at `s > 0`
(Theorem 3.1, line 510). -/
theorem leftLim_lampertiTransform {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X : ℝ≥0 → ℝ} (hX : Continuous X)
    {s : ℝ≥0} (hs : 0 < s) :
    Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X u)) s =
      lampertiH σ x₀ (jumpLeftLimit J s) (s : ℝ) (X s) := by
  have := nhdsLT_neBot_rs hs
  exact leftLim_eq_of_tendsto (tendsto_lampertiTransform_nhdsLT h₁ h₂ x₀ hJ hX hs)

/-- **Lamperti jump-term rewrite identity (Theorem 3.1, lines 508--511)**: at `s > 0`,
`h_{J_s}(s, X_s) - h_{J_{s-}}(s, X_s) = h_{J_s}(s, h^{-1}_{J_{s-}}(s, L_{s-})) - L_{s-}`. -/
theorem lamperti_jump_identity {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X : ℝ≥0 → ℝ} (hX : Continuous X)
    {s : ℝ≥0} (hs : 0 < s) :
    lampertiH σ x₀ (J s) (s : ℝ) (X s) -
        lampertiH σ x₀ (jumpLeftLimit J s) (s : ℝ) (X s) =
      lampertiH σ x₀ (J s) (s : ℝ)
        (lampertiHInv σ x₀ (jumpLeftLimit J s) (s : ℝ)
          (Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X u)) s)) -
      Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X u)) s := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  have hcont := continuous_sigma_snd h₁ (jumpLeftLimit J s) (NNReal.coe_nonneg s)
  rw [leftLim_lampertiTransform h₁ h₂ x₀ hJ hX hs,
    lampertiHInv_lampertiH hb (NNReal.coe_nonneg s) hcont x₀ (X s)]

/-- For a continuous path `X` and càdlàg jump path `J`, the transformed path
`L t := lampertiH σ x₀ (J t) t (X t)` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_lampertiTransform {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X : ℝ≥0 → ℝ} (hX : Continuous X) :
    IsCadlag (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X u)) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨δ, hδ, hR⟩ := hJ.1 t
    have hcont : Continuous (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J t) (u : ℝ) (X u)) := by
      refine ((isC12_lampertiHExtended h₁ h₂ x₀ (J t)).isC00.comp
        (NNReal.continuous_coe.prodMk hX)).congr fun u ↦ ?_
      exact lampertiHExtended_of_nonneg σ x₀ (J t) u.2 (X u)
    exact hcont.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ)) fun u hu ↦ by
        rw [hR u hu.1.le hu.2]) rfl
  · by_cases ht0 : t = 0
    · subst ht0; exact ⟨0, (by simp [nhdsWithin] : (𝓝[<] (0 : ℝ≥0)) = ⊥) ▸ tendsto_bot⟩
    · exact ⟨_, tendsto_lampertiTransform_nhdsLT h₁ h₂ x₀ hJ hX (pos_iff_ne_zero.mpr ht0)⟩

/-- `L u := lampertiH σ x₀ (J u) u (X u)` is continuous on each half-open inter-jump interval
`[t_k, t_{k+1})`. -/
theorem continuousOn_lampertiTransform_Ico_jumpEpoch {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X : ℝ≥0 → ℝ} (hX : Continuous X)
    (T : ℝ≥0) (k : Fin (jumpCount J T)) :
    ContinuousOn (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X u))
      (Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) := by
  have hcont : Continuous
      (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J (jumpEpoch J T k.castSucc)) (u : ℝ) (X u)) := by
    refine ((isC12_lampertiHExtended h₁ h₂ x₀ (J (jumpEpoch J T k.castSucc))).isC00.comp
      (NNReal.continuous_coe.prodMk hX)).congr fun u ↦ ?_
    exact lampertiHExtended_of_nonneg σ x₀ _ u.2 (X u)
  exact hcont.continuousOn.congr fun _ hu ↦ by rw [hJ.eq_on_Ico_jumpEpoch k hu]

/-- `L u := lampertiH σ x₀ (J u) u (X u)` is continuous on `[t_{N_T}, T]`. -/
theorem continuousOn_lampertiTransform_Icc_last_jumpEpoch {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X : ℝ≥0 → ℝ} (hX : Continuous X) (T : ℝ≥0) :
    ContinuousOn (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X u))
      (Icc (jumpEpoch J T (Fin.last (jumpCount J T))) T) := by
  have hcont : Continuous (fun u : ℝ≥0 ↦
      lampertiH σ x₀ (J (jumpEpoch J T (Fin.last (jumpCount J T)))) (u : ℝ) (X u)) := by
    refine ((isC12_lampertiHExtended h₁ h₂ x₀
      (J (jumpEpoch J T (Fin.last (jumpCount J T))))).isC00.comp
        (NNReal.continuous_coe.prodMk hX)).congr fun u ↦ ?_
    exact lampertiHExtended_of_nonneg σ x₀ _ u.2 (X u)
  exact hcont.continuousOn.congr fun _ hu ↦ by rw [hJ.eq_on_Icc_last_jumpEpoch hu]

end AlgebraicAndJumpIdentities

/-! ### 2. Theorem 3.1 (Eq. (3.2)) -/

section LampertiSDETheorem

private lemma integral_Iic_eq_Ioc_lamp {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, g s ∂nnvolume = ∫ s in Ioc 0 t, g s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integrableOn_Iic_mu_jumpPath {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {X : ℝ≥0 → ℝ} (hX : Continuous X) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ μ (J s) (s : ℝ) (X s)) (Iic T) nnvolume := by
  let d (s : ℝ≥0) : ℝ := μ (J s) (s : ℝ) (X s)
  have h_ico : ∀ k : Fin (jumpCount J T),
      IntegrableOn d (Ioc (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) nnvolume := by
    intro k
    let i := J (jumpEpoch J T k.castSucc)
    have hint : IntegrableOn (fun s : ℝ≥0 ↦ μ i (s : ℝ) (X s))
        (Ioc (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) nnvolume :=
      ((h₁.mu_c00 i).comp_continuous (NNReal.continuous_coe.prodMk hX)
        fun s ↦ ⟨s.2, trivial⟩).integrableOn_Ioc
    have hae : ∀ᵐ s ∂nnvolume, s ∈ Ioc (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ) →
        d s = μ i (s : ℝ) (X s) :=
      ((ae_iff.mpr (by simp)) : ∀ᵐ s ∂nnvolume, s ∉ ({jumpEpoch J T k.succ} : Set ℝ≥0)).mono
        fun s hne hs ↦ by
          dsimp only [d, i]
          rw [hJ.eq_on_Ico_jumpEpoch k ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩]
    refine Integrable.congr hint ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact hae.mono fun _ h hm ↦ (h hm).symm
  have h_last : IntegrableOn d
      (Ioc (jumpEpoch J T (Fin.last (jumpCount J T))) T) nnvolume := by
    let i := J (jumpEpoch J T (Fin.last (jumpCount J T)))
    refine (((h₁.mu_c00 i).comp_continuous (NNReal.continuous_coe.prodMk hX)
      fun s ↦ ⟨s.2, trivial⟩).integrableOn_Ioc).congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun s hs ↦ by
      dsimp only [d, i, Function.comp_def, Function.uncurry_apply_pair]
      rw [hJ.eq_on_Icc_last_jumpEpoch ⟨hs.1.le, hs.2⟩]
  have hp : ∀ (m : ℕ) (hm : m ≤ jumpCount J T),
      IntegrableOn d (Ioc 0 (jumpEpoch J T ⟨m, Nat.lt_succ_of_le hm⟩)) nnvolume := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hle : jumpEpoch J T ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ ≤
          jumpEpoch J T ⟨m + 1, Nat.lt_succ_of_le hm⟩ :=
        (strictMono_jumpEpoch hJ).monotone (Fin.castSucc_le_succ ⟨m, hm⟩)
      rw [← Ioc_union_Ioc_eq_Ioc zero_le hle]
      exact (ih (Nat.le_of_succ_le hm)).union (h_ico ⟨m, hm⟩)
  have hfull : IntegrableOn d (Ioc 0 T) nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le (jumpEpoch_le hJ (Fin.last (jumpCount J T)))]
    exact (hp (jumpCount J T) le_rfl).union h_last
  unfold IntegrableOn; rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; exact hfull

/-- A continuous adapted process `X : ℝ≥0 → Ω → ℝ` solves the regime-switching SDE (1.1),
`dX_t = μ_{J_t}(t, X_t) dt + σ_{J_t}(t, X_t) dW_t`, `X_0 = x₀`, with respect to `(ℱ, W, P)` and
regime process `J`. On a general raw filtration `ℱ` (including the natural joint filtration
`σ(W_s, J_s : s ≤ t)` where `J` is adapted and càdlàg rather than predictable), coefficients are
evaluated at the canonical predictable left-limit `predictableJumpLeftLimit J` (`J_{s-}`), which
agrees `nnvolume`-a.e. with `J_s` on every càdlàg jump path. -/
@[expose] def IsRegimeSwitchingSDESol {Ω E : Type*} {mΩ : MeasurableSpace Ω} [Nonempty E]
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ) (J : ℝ≥0 → Ω → E) : Prop :=
  ProbabilityTheory.IsItoProcess ℱ W P X
    (fun s ω ↦ μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω))
    (fun s ω ↦ σ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)) ∧
  ∀ᵐ ω ∂P, X 0 ω = x₀

theorem isRegimeSwitchingSDESol_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [Nonempty E]
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ) (J : ℝ≥0 → Ω → E) :
    IsRegimeSwitchingSDESol ℱ W P μ σ x₀ X J ↔
      ProbabilityTheory.IsItoProcess ℱ W P X
        (fun s ω ↦ μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω))
        (fun s ω ↦ σ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)) ∧
      ∀ᵐ ω ∂P, X 0 ω = x₀ := Iff.rfl

private lemma ae_predictableJumpLeftLimit_eq_nnvolume {Ω E : Type*} [Nonempty E]
    {J : ℝ≥0 → Ω → E} {ω : Ω} (hJω : IsCadlagJumpPath (fun s ↦ J s ω)) (T : ℝ≥0) :
    ∀ᵐ s ∂(nnvolume.restrict (Iic T)), predictableJumpLeftLimit J s ω = J s ω := by
  have hnull : nnvolume (jumpTimesFinset (fun u ↦ J u ω) T : Set ℝ≥0) = 0 :=
    (Finset.finite_toSet _).measure_zero nnvolume
  have hae_not : ∀ᵐ s ∂nnvolume, s ∉ (jumpTimesFinset (fun u ↦ J u ω) T : Set ℝ≥0) := by
    rw [ae_iff]; simpa [compl_compl] using hnull
  rw [ae_restrict_iff' measurableSet_Iic]
  refine hae_not.mono fun s hs_not hs_iic ↦ ?_
  rw [predictableJumpLeftLimit_eq_jumpLeftLimit hJω s]
  by_cases hs0 : s = 0
  · subst hs0; exact jumpLeftLimit_zero _
  · by_contra hne
    exact hs_not ((mem_jumpTimesFinset_iff hJω).mpr ⟨pos_iff_ne_zero.mpr hs0, hs_iic, hne⟩)

private lemma ae_predictableJumpLeftLimit_eq_Ioc {Ω E : Type*} [Nonempty E]
    {J : ℝ≥0 → Ω → E} {ω : Ω} (hJω : IsCadlagJumpPath (fun s ↦ J s ω)) (T : ℝ≥0) :
    ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), predictableJumpLeftLimit J s ω = J s ω :=
  ae_restrict_of_ae_restrict_of_subset Ioc_subset_Iic_self
    (ae_predictableJumpLeftLimit_eq_nnvolume hJω T)

/-- Compatibility of `IsRegimeSwitchingSDESol` with filtrations on which `J_s` itself is
predictable (such as the initially enlarged filtration `σ(W_s : s ≤ t) ∨ σ(J_u : u ≥ 0)`):
any `IsItoProcess` driven by `(μ(J_s, s, X_s), σ(J_s, s, X_s))` yields
`IsRegimeSwitchingSDESol`. -/
theorem isRegimeSwitchingSDESol_of_isItoProcess {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ σ : E → ℝ → ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    (h₁ : RegimeSDEAssump1 μ σ)
    (hX : ProbabilityTheory.IsItoProcess ℱ W P X
      (fun s ω ↦ μ (J s ω) (s : ℝ) (X s ω)) (fun s ω ↦ σ (J s ω) (s : ℝ) (X s ω)))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω)) :
    IsRegimeSwitchingSDESol ℱ W P μ σ x₀ X J := by
  have hμ_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)) :=
    isStronglyPredictable_predictableJumpLeftLimit_comp (fun i ↦ h₁.mu_c00 i)
      hJ_ad hX.isStronglyPredictable_X
  have hσ_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ σ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)) :=
    isStronglyPredictable_predictableJumpLeftLimit_comp
      (fun i ↦ (h₁.sigma_c11 i).isC00HalfPlane) hJ_ad hX.isStronglyPredictable_X
  have hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω))
        (Ioc 0 T) nnvolume := by
    filter_upwards [hX.ae_integrableOn_drift, hJ_path] with ω hω hJω T
    refine (hω T).congr_fun_ae ?_
    exact (ae_predictableJumpLeftLimit_eq_Ioc hJω T).mono fun s hs ↦ by dsimp only; rw [hs]
  have hσ_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ σ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)) := by
    refine ⟨hσ_pred, ?_⟩
    filter_upwards [hX.locallyBrownianIntegrable_diff.ae_memLp, hJ_path] with ω hω hJω T
    have hμT_eq : Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ))) =
        nnvolume.restrict (Ioc 0 T) := by
      rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    refine (hω T).ae_eq ?_
    rw [hμT_eq]
    exact (ae_predictableJumpLeftLimit_eq_Ioc hJω T).mono fun s hs ↦ by dsimp only; rw [hs]
  have hito_eq : hX.isFilteredPreBrownian.localItoIntegral
        (fun s ω ↦ σ (J s ω) (s : ℝ) (X s ω)) ≡ᵐ[P]
      hX.isFilteredPreBrownian.localItoIntegral
        (fun s ω ↦ σ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)) := by
    refine hX.isFilteredPreBrownian.localItoIntegral_congr_indist hX.ae_continuous_W
      hX.locallyBrownianIntegrable_diff hσ_pred fun T ↦ ?_
    filter_upwards [hJ_path] with ω hJω
    exact (ae_predictableJumpLeftLimit_eq_Ioc hJω T).mono fun s hs ↦ by rw [hs]
  have heq_indist : X ≡ᵐ[P] fun t ω ↦
      X 0 ω + (∫ s in Ioc 0 t, μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω) ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ σ (predictableJumpLeftLimit J s ω') (s : ℝ) (X s ω')) t ω := by
    filter_upwards [hX.eq_indist, hJ_path, hito_eq] with ω hω hJω hito t
    have hdrift : ∫ s in Ioc 0 t, μ (J s ω) (s : ℝ) (X s ω) ∂nnvolume =
        ∫ s in Ioc 0 t, μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω) ∂nnvolume :=
      setIntegral_congr_ae measurableSet_Ioc
        (((ae_restrict_iff' measurableSet_Ioc).mp (ae_predictableJumpLeftLimit_eq_Ioc hJω t)).mono
          fun s hs hmem ↦ by rw [hs hmem])
    rw [hω t, hdrift, hito t]
  exact ⟨⟨hX.isFilteredPreBrownian, hX.ae_continuous_W, hX.isStronglyPredictable_X,
    hX.ae_continuous_X, hμ_pred, hμ_int, hσ_loc, heq_indist⟩, hX0⟩

/-- On any càdlàg jump path, the drift integral in `IsRegimeSwitchingSDESol` coincides with
`∫ s in Ioc 0 t, μ (J s ω) (s : ℝ) (X s ω) ∂nnvolume`. -/
theorem IsRegimeSwitchingSDESol.eq_indist_drift {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [Nonempty E] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {μ σ : E → ℝ → ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    (hX : IsRegimeSwitchingSDESol ℱ W P μ σ x₀ X J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω)) :
    X ≡ᵐ[P] fun t ω ↦
      X 0 ω + (∫ s in Ioc 0 t, μ (J s ω) (s : ℝ) (X s ω) ∂nnvolume) +
        hX.1.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ σ (predictableJumpLeftLimit J s ω') (s : ℝ) (X s ω')) t ω := by
  filter_upwards [hX.1.eq_indist, hJ_path] with ω hω hJω t
  have hdrift : ∫ s in Ioc 0 t, μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω) ∂nnvolume =
      ∫ s in Ioc 0 t, μ (J s ω) (s : ℝ) (X s ω) ∂nnvolume :=
    setIntegral_congr_ae measurableSet_Ioc
      (((ae_restrict_iff' measurableSet_Ioc).mp (ae_predictableJumpLeftLimit_eq_Ioc hJω t)).mono
        fun s hs hmem ↦ by rw [hs hmem])
  rw [hω t, hdrift]

/-- Non-predictable natural joint filtration witness for `IsRegimeSwitchingSDESol`: there exist a
probability space, the natural joint filtration `ℱ_t = σ(W_s, J_s : s ≤ t)`, a filtered
pre-Brownian motion `W`, an adapted càdlàg jump process `J : ℝ≥0 → Ω → Bool` that is NOT strongly
predictable on `ℱ`, bounded smooth coefficients `μ, σ` satisfying `RegimeSDEAssump1` and
`RegimeSDEAssump2`, and a continuous adapted process `X` solving `IsRegimeSwitchingSDESol ℱ W P μ σ
0 X J`, whereas the literal `IsItoProcess` condition with unshifted `σ(J_s, s, X_s)` fails. -/
theorem exists_isRegimeSwitchingSDESol_naturalJointFiltration :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W X : ℝ≥0 → Ω → ℝ) (J : ℝ≥0 → Ω → Bool)
      (μ σ : Bool → ℝ → ℝ → ℝ),
      RegimeSDEAssump1 μ σ ∧ RegimeSDEAssump2 σ ∧
      IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      Adapted ℱ J ∧ (∀ ω, IsCadlagJumpPath (fun s ↦ J s ω)) ∧
      ¬ IsStronglyPredictable ℱ (fun s ω ↦ if J s ω then (1 : ℝ) else 0) ∧
      ¬ ProbabilityTheory.IsItoProcess ℱ W P X
          (fun s ω ↦ μ (J s ω) (s : ℝ) (X s ω)) (fun s ω ↦ σ (J s ω) (s : ℝ) (X s ω)) ∧
      IsRegimeSwitchingSDESol ℱ W P μ σ 0 X J := by
  classical
  obtain ⟨Ω₀, m₀, P₀, hP₀, ℱ₀, W₀, hW₀, hNontriv₀, hW₀_cont, _, _⟩ :=
    ProbabilityTheory.exists_locallyBrownianIntegrable_localItoIntegral_self
  let _ : MeasurableSpace Ω₀ := m₀
  have _ : IsProbabilityMeasure P₀ := hP₀
  let Q : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  let Ω : Type := Ω₀ × ℝ
  let mΩ : MeasurableSpace Ω := @Prod.instMeasurableSpace Ω₀ ℝ m₀ inferInstance
  let P : @Measure Ω mΩ := @Measure.prod Ω₀ ℝ m₀ inferInstance P₀ Q
  have hP : @IsProbabilityMeasure Ω mΩ P :=
    @Measure.prod.instIsProbabilityMeasure Ω₀ ℝ m₀ inferInstance P₀ Q hP₀ ‹_›
  let W : ℝ≥0 → Ω → ℝ := fun t p ↦ W₀ t p.1
  let J : ℝ≥0 → Ω → Bool := fun t p ↦ decide (p.2 ≤ (t : ℝ))
  let 𝒢_seq : ℝ≥0 → MeasurableSpace ℝ := fun t ↦
    ⨆ (r : ℝ≥0) (_ : r ≤ t),
      MeasurableSpace.comap (fun u : ℝ ↦ decide (u ≤ (r : ℝ))) inferInstance
  have h𝒢_mono : Monotone 𝒢_seq := fun _ _ hst ↦ iSup₂_mono' fun r hr ↦ ⟨r, hr.trans hst, le_rfl⟩
  have h𝒢_le : ∀ t, 𝒢_seq t ≤ (inferInstance : MeasurableSpace ℝ) := fun t ↦
    iSup₂_le fun r _ ↦ measurable_iff_comap_le.mp <| by
      have heq : (fun u : ℝ ↦ decide (u ≤ (r : ℝ))) =
          fun u ↦ if u ≤ (r : ℝ) then true else false := by
        ext u; by_cases h : u ≤ (r : ℝ) <;> simp [h]
      rw [heq]; exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  let ℱ : Filtration ℝ≥0 mΩ :=
    { seq := fun t ↦ (ℱ₀ t).comap Prod.fst ⊔ (𝒢_seq t).comap Prod.snd
      mono' := fun _ _ hst ↦
        sup_le_sup (MeasurableSpace.comap_mono (ℱ₀.mono hst))
          (MeasurableSpace.comap_mono (h𝒢_mono hst))
      le' := fun t ↦ sup_le
        ((MeasurableSpace.comap_mono (ℱ₀.le t)).trans le_sup_left)
        ((MeasurableSpace.comap_mono (h𝒢_le t)).trans le_sup_right) }
  have hW_ad : Adapted ℱ W := fun t ↦ (hW₀.adapted t).comp measurable_fst
  have hJ_ad : Adapted ℱ J := fun t ↦ by
    have hm : Measurable[𝒢_seq t] (fun u : ℝ ↦ decide (u ≤ (t : ℝ))) :=
      measurable_iff_comap_le.mpr
        (le_iSup_of_le t (le_iSup (fun _ : t ≤ t ↦
          MeasurableSpace.comap (fun u : ℝ ↦ decide (u ≤ (t : ℝ))) inferInstance) le_rfl))
    exact hm.comp measurable_snd
  have hJ_path : ∀ p, IsCadlagJumpPath (fun s ↦ J s p) := fun p ↦ by
    by_cases hp0 : p.2 ≤ 0
    · rw [show (fun s ↦ J s p) = fun _ ↦ true from
        funext fun s ↦ by simp [J, hp0.trans s.coe_nonneg]]
      exact isCadlagJumpPath_const true
    · rw [show (fun s ↦ J s p) = fun s ↦ if s < p.2.toNNReal then false else true from
        funext fun s ↦ by
          by_cases hs : p.2 ≤ (s : ℝ)
          · simp [J, hs, not_lt.mpr (Real.toNNReal_le_iff_le_coe.mpr hs)]
          · simp [J, hs, (Real.lt_toNNReal_iff_coe_lt).mpr (lt_of_not_ge hs)]]
      exact isCadlagJumpPath_singleJump p.2.toNNReal false true
  have hmp : MeasurePreserving Prod.fst P P₀ := MeasureTheory.measurePreserving_fst
  have hW : IsFilteredPreBrownianReal ℱ W P := by
    refine MeasureTheory.Adapted.isFilteredPreBrownianReal hW_ad
      (hmp.quasiMeasurePreserving.ae hW₀.eval_zero_ae_eq_zero)
      (fun s t hst ↦ (hW₀.hasLaw_sub_of_le hst).fun_comp hmp.hasLaw) fun s t hst ↦ ?_
    have hinc_meas₀ : Measurable[m₀] (W₀ t - W₀ s) :=
      ((hW₀.adapted t).mono (ℱ₀.le t) le_rfl).sub ((hW₀.adapted s).mono (ℱ₀.le s) le_rfl)
    have hinc_comap : MeasurableSpace.comap (W t - W s) inferInstance =
        (MeasurableSpace.comap (W₀ t - W₀ s) inferInstance).comap Prod.fst := by
      rw [show W t - W s = (W₀ t - W₀ s) ∘ Prod.fst from rfl, ← MeasurableSpace.comap_comp]
    rw [hinc_comap]
    refine (ProbabilityTheory.Indep.sup_left
      (m₁ := (ℱ₀ s).comap Prod.fst) (m₂ := (𝒢_seq s).comap Prod.snd)
      (m := (MeasurableSpace.comap (W₀ t - W₀ s) inferInstance).comap Prod.fst) ?_ ?_
      ((MeasurableSpace.comap_mono (ℱ₀.le s)).trans le_sup_left)
      ((MeasurableSpace.comap_mono (h𝒢_le s)).trans le_sup_right)
      ((MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hinc_meas₀)).trans
        le_sup_left)).symm
    · rw [ProbabilityTheory.indep_iff_forall_indepSet]
      rintro A B ⟨A', hA', rfl⟩ ⟨B', hB', rfl⟩
      have hA'₀ : MeasurableSet[m₀] A' := ℱ₀.le s A' hA'
      have hB'₀ : MeasurableSet[m₀] B' := measurable_iff_comap_le.mp hinc_meas₀ B' hB'
      have hI := ((hW₀.indep_sub hst).symm.indepSet_of_measurableSet hA' hB').measure_inter_eq_mul
      rw [ProbabilityTheory.indepSet_iff_measure_inter_eq_mul
        (measurable_fst hA'₀) (measurable_fst hB'₀) P, ← Set.preimage_inter,
        hmp.measure_preimage (hA'₀.inter hB'₀).nullMeasurableSet,
        hmp.measure_preimage hA'₀.nullMeasurableSet,
        hmp.measure_preimage hB'₀.nullMeasurableSet, hI]
    · have hle : (ℱ₀ s).comap (@Prod.fst Ω₀ ℝ) ⊔
          (MeasurableSpace.comap (W₀ t - W₀ s) inferInstance).comap (@Prod.fst Ω₀ ℝ) ≤
          MeasurableSpace.comap (@Prod.fst Ω₀ ℝ) m₀ :=
        sup_le (MeasurableSpace.comap_mono (ℱ₀.le s))
          (MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hinc_meas₀))
      exact ProbabilityTheory.indep_of_indep_of_le
        (ProbabilityTheory.indepFun_prod (μ := P₀) (ν := Q)
          (@measurable_id Ω₀ m₀) measurable_id).symm
        (MeasurableSpace.comap_mono (h𝒢_le s)) hle
  have hW_cont : ∀ p, Continuous (fun t ↦ W t p) := fun p ↦ hW₀_cont p.1
  have hnot_pred : ¬ IsStronglyPredictable ℱ (fun s p ↦ if J s p then (1 : ℝ) else 0) := by
    obtain ⟨ω₀⟩ := (inferInstance : Nonempty Ω₀)
    let q_f : Ω := (ω₀, (3 / 4 : ℝ))
    let q_t : Ω := (ω₀, (1 / 2 : ℝ))
    let ψ : Ω → Ω := fun q ↦ if q = q_f then q_t else q
    let φ : ℝ≥0 × Ω → ℝ≥0 × Ω :=
      fun p ↦ if p = ((1 / 2 : ℝ≥0), q_f) then ((1 / 2 : ℝ≥0), q_t) else p
    have hℱ_le_ψ : ∀ i : ℝ≥0, i < 1 / 2 → ℱ i ≤ MeasurableSpace.comap ψ ⊤ := fun i hi ↦ by
      refine sup_le ((MeasurableSpace.comap_mono le_top).trans ?_) ?_
      · rw [show (Prod.fst : Ω → Ω₀) = Prod.fst ∘ ψ from by
          ext q; dsimp [ψ]; split_ifs with h <;> simp [h, q_f, q_t], ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
      · simp only [𝒢_seq, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        refine iSup₂_le fun r hr ↦ ?_
        have hrt : (r : ℝ) < 1 / 2 := calc
          (r : ℝ) ≤ (i : ℝ) := NNReal.coe_le_coe.mpr hr
          _ < ((1 / 2 : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hi
          _ = 1 / 2 := by norm_num
        rw [show ((fun u : ℝ ↦ decide (u ≤ (r : ℝ))) ∘ Prod.snd) =
            ((fun u : ℝ ↦ decide (u ≤ (r : ℝ))) ∘ Prod.snd) ∘ ψ from by
          ext q; dsimp [ψ]; split_ifs with h
          · subst h; simp only [q_f, q_t, decide_eq_decide]
            constructor <;> intro hle <;> exfalso <;> norm_num at hrt hle <;> linarith
          · rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
    have hψf : ψ q_f = q_t := by simp [ψ]
    have hψt : ψ q_t = q_t := by simp [ψ, q_f, q_t]
    have hpred_le : ℱ.predictable ≤ MeasurableSpace.comap φ ⊤ :=
      measurableSpace_le_predictable_of_measurableSet
        (fun A _ ↦ ⟨{(0 : ℝ≥0)} ×ˢ A, trivial, by
          ext ⟨t, q⟩; simp only [Set.mem_preimage, Set.mem_prod, φ]
          split_ifs with hp
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
            simp only [Set.mem_singleton_iff]; norm_num
          · rfl⟩)
        (fun i A hA ↦ ⟨(Ioi i) ×ˢ A, trivial, by
          ext ⟨t, q⟩; simp only [Set.mem_preimage, Set.mem_prod, φ]
          split_ifs with hp
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
            by_cases hi : i < 1 / 2
            · obtain ⟨B, _, hB⟩ := (hℱ_le_ψ i hi) A hA
              have hmem : q_t ∈ A ↔ q_f ∈ A := by
                rw [← hB, Set.mem_preimage, Set.mem_preimage, hψf, hψt]
              simp [hmem]
            · simp only [Set.mem_Ioi]; exact ⟨fun ⟨h, _⟩ ↦ (hi h).elim, fun ⟨h, _⟩ ↦ (hi h).elim⟩
          · rfl⟩)
    intro hpred
    let target : Set (ℝ≥0 × Ω) :=
      (fun p : ℝ≥0 × Ω ↦ if J p.1 p.2 then (1 : ℝ) else 0) ⁻¹' {1}
    have hS : MeasurableSet[ℱ.predictable] target := hpred.measurable (measurableSet_singleton 1)
    obtain ⟨T, _, hT⟩ := hpred_le _ hS
    have hφf : φ ((1 / 2 : ℝ≥0), q_f) = ((1 / 2 : ℝ≥0), q_t) := by simp [φ]
    have hφt : φ ((1 / 2 : ℝ≥0), q_t) = ((1 / 2 : ℝ≥0), q_t) := by simp [φ, q_f, q_t]
    have hne : ((1 / 2 : ℝ≥0), q_f) ∈ target ↔ ((1 / 2 : ℝ≥0), q_t) ∈ target := by
      rw [← hT, Set.mem_preimage, Set.mem_preimage, hφf, hφt]
    have hJf : J (1 / 2 : ℝ≥0) q_f = false := by
      simp only [J, q_f, decide_eq_false_iff_not]; norm_num
    have hJt : J (1 / 2 : ℝ≥0) q_t = true := by simp [J, q_t]
    simp only [target, Set.mem_preimage, Set.mem_singleton_iff, hJf, hJt] at hne
    norm_num at hne
  let μ₀ : Bool → ℝ := fun _ ↦ 0
  let σ₀ : Bool → ℝ := fun b ↦ if b then 2 else 1
  let μ : Bool → ℝ → ℝ → ℝ := fun b _ _ ↦ μ₀ b
  let σ : Bool → ℝ → ℝ → ℝ := fun b _ _ ↦ σ₀ b
  have h₁ : RegimeSDEAssump1 μ σ := regimeSDEAssump1_const μ₀ σ₀
  have h₂ : RegimeSDEAssump2 σ :=
    regimeSDEAssump2_const (σ₀ := σ₀) (v := 1 / 2) (V := 3) (by norm_num) (by norm_num)
      fun b ↦ by cases b <;> simp [σ₀] <;> norm_num
  let H : ℝ≥0 → Ω → ℝ := fun s p ↦ σ (predictableJumpLeftLimit J s p) (s : ℝ) 0
  have hH_pred : IsStronglyPredictable ℱ H :=
    isStronglyPredictable_predictableJumpLeftLimit_comp
      (fun i ↦ (h₁.sigma_c11 i).isC00HalfPlane) hJ_ad
      (Measurable.stronglyMeasurable measurable_const)
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hH_loc : LocallyBrownianIntegrable ℱ P H := by
    have hbd : ∀ s p, ‖H s p‖ ≤ 3 := fun s p ↦ by
      simp only [H, σ, σ₀, Real.norm_eq_abs]; cases predictableJumpLeftLimit J s p <;> norm_num
    simpa only [Pi.one_apply, one_mul] using
      (h1_bi.mul_of_bound hH_pred 3 hbd).locallyBrownianIntegrable
  let X : ℝ≥0 → Ω → ℝ := fun t p ↦ hW.localItoIntegral H t p
  have hX_pred : IsStronglyPredictable ℱ X := hW.isStronglyPredictable_localItoIntegral H
  have hX_cont : ∀ᵐ p ∂P, Continuous (fun t ↦ X t p) :=
    hW.ae_continuous_localItoIntegral (Eventually.of_forall hW_cont) hH_loc
  have heq_indist : X ≡ᵐ[P] fun t p ↦
      X 0 p + (∫ s in Ioc 0 t, μ (predictableJumpLeftLimit J s p) (s : ℝ) (X s p) ∂nnvolume) +
        hW.localItoIntegral (fun s p' ↦ σ (predictableJumpLeftLimit J s p') (s : ℝ) (X s p'))
          t p := by
    filter_upwards [hW.localItoIntegral_zero_time_ae_eq (Eventually.of_forall hW_cont) hH_loc]
      with p hp0 t
    have hσ_def : (fun s p' ↦ σ (predictableJumpLeftLimit J s p') (s : ℝ) (X s p')) = H := rfl
    have hμ0 : (fun s ↦ μ (predictableJumpLeftLimit J s p) (s : ℝ) (X s p)) = 0 := rfl
    simp [X, hp0, hμ0, hσ_def]
  have hX0_ae : ∀ᵐ p ∂P, X 0 p = 0 :=
    hW.localItoIntegral_zero_time_ae_eq (Eventually.of_forall hW_cont) hH_loc
  have hsol : IsRegimeSwitchingSDESol ℱ W P μ σ 0 X J :=
    ⟨⟨hW, Eventually.of_forall hW_cont, hX_pred, hX_cont,
      Measurable.stronglyMeasurable measurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero, hH_loc, heq_indist⟩, hX0_ae⟩
  have hnot_ito : ¬ ProbabilityTheory.IsItoProcess ℱ W P X
      (fun s ω ↦ μ (J s ω) (s : ℝ) (X s ω)) (fun s ω ↦ σ (J s ω) (s : ℝ) (X s ω)) := by
    intro hito
    have h1_pred : IsStronglyPredictable ℱ (fun _ _ ↦ (1 : ℝ)) :=
      Measurable.stronglyMeasurable measurable_const
    have hsp : IsStronglyPredictable ℱ (fun s p ↦ if J s p then (1 : ℝ) else 0) := by
      have hsub : (fun s p ↦ if J s p then (1 : ℝ) else 0) =
          fun s p ↦ σ (J s p) (s : ℝ) (X s p) - (1 : ℝ) := by
        ext s p; cases J s p <;> simp [σ, σ₀]; norm_num
      rw [hsub]
      exact hito.locallyBrownianIntegrable_diff.isStronglyPredictable.sub h1_pred
    exact hnot_pred hsp
  exact ⟨Ω, mΩ, P, hP, ℱ, W, X, J, μ, σ, h₁, h₂, hW, hW_cont, hJ_ad, hJ_path, hnot_pred,
    hnot_ito, hsol⟩

/-- **Theorem 3.1 (Eq. (3.2), filtered pre-Brownian version)**: under `RegimeSDEAssump1 μ σ` and
`RegimeSDEAssump2 σ`, if `X` is a continuous adapted
regime-switching Brownian Itô process starting at `x₀` and `J` is an adapted process whose sample
paths are `P`-a.s. càdlàg jump paths in a countable state space `E`, then
`L t ω := lampertiH σ x₀ (J t ω) t (X t ω)` satisfies `P`-almost surely for all `t ≥ 0`:
`L_t = h_{J_0}(0, x₀) + ∫_0^t μ^*_{J_s}(s, L_s) ds + (W_t - W_0) + ∑_{s ≤ t} Δ L_s`. -/
theorem isFilteredPreBrownianReal_lampertiTransform_sde {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {μ σ : E → ℝ → ℝ → ℝ} (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_init : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hσ_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ σ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)))
    (hX_eq : X ≡ᵐ[P] fun t ω ↦ X 0 ω +
      hW.localItoIntegral
        (fun s ω' ↦ σ (predictableJumpLeftLimit J s ω') (s : ℝ) (X s ω')) t ω +
      ∫ s in Iic t, μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω) ∂nnvolume)
    (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      lampertiH σ x₀ (J t ω) (t : ℝ) (X t ω) =
        lampertiH σ x₀ (J 0 ω) 0 x₀ +
          (∫ s in Iic t, lampertiDrift μ σ x₀ (J s ω) (s : ℝ)
            (lampertiH σ x₀ (J s ω) (s : ℝ) (X s ω)) ∂nnvolume) +
          (W t ω - W 0 ω) +
          ∑ s ∈ jumpTimesFinset (fun u ↦ J u ω) t,
            (lampertiH σ x₀ (J s ω) (s : ℝ)
                (lampertiHInv σ x₀ (jumpLeftLimit (fun u ↦ J u ω) s) (s : ℝ)
                  (Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u ω) (u : ℝ) (X u ω)) s)) -
              Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u ω) (u : ℝ) (X u ω)) s) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    partial2 (lampertiHExtended σ x₀ (predictableJumpLeftLimit J s ω)) (s : ℝ)
      (predictableLeftSample X s ω) *
      σ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)
  have hH₁_loc : LocallyBrownianIntegrable ℱ P H₁ :=
    locallyBrownianIntegrable_jumpLeftLimit_comp hJ_ad hJ_path fun i ↦
      isC12_locallyBrownianIntegrable_partial2_comp_mul (isC12_lampertiHExtended h₁ h₂ x₀ i)
        hX_ad hX_cont hσ_loc
  have hH₁_eq_1 : hW.localItoIntegral H₁ ≡ᵐ[P] hW.localItoIntegral 1 := by
    refine hW.localItoIntegral_congr_indist hc hH₁_loc
      h1_bi.locallyBrownianIntegrable.isStronglyPredictable fun T ↦ ?_
    filter_upwards [hJ_path, hX_cont] with ω hJω hcX
    have hnull : nnvolume (jumpTimesFinset (fun u ↦ J u ω) T : Set ℝ≥0) = 0 :=
      (Finset.finite_toSet _).measure_zero nnvolume
    have hae_not : ∀ᵐ s ∂nnvolume, s ∉ (jumpTimesFinset (fun u ↦ J u ω) T : Set ℝ≥0) := by
      rw [ae_iff]; simpa [compl_compl] using hnull
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine hae_not.mono fun s hs_not hs_ioc ↦ ?_
    have hnojump : jumpLeftLimit (fun u ↦ J u ω) s = J s ω := by
      by_contra hne
      exact hs_not ((mem_jumpTimesFinset_iff hJω).mpr ⟨hs_ioc.1, hs_ioc.2, hne⟩)
    dsimp only [H₁, Pi.one_apply]
    rw [predictableJumpLeftLimit_eq_jumpLeftLimit hJω s, hnojump,
      predictableLeftSample_eq_of_continuous hcX s,
      partial2_lampertiHExtended_of_nonneg σ x₀ (J s ω) (NNReal.coe_nonneg s),
      lamperti_diff_identity h₁ h₂ x₀ (J s ω) (NNReal.coe_nonneg s) (X s ω)]
  have hb_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω))
        (Iic T) nnvolume := by
    filter_upwards [hJ_path, hX_cont] with ω hJω hcX T
    refine (integrableOn_Iic_mu_jumpPath h₁ hJω hcX T).congr_fun_ae ?_
    exact (ae_predictableJumpLeftLimit_eq_nnvolume hJω T).mono fun s hs ↦ by dsimp only; rw [hs]
  have hIto := isFilteredPreBrownianReal_regimeSwitching_ito_formula hW hc
    (fun i ↦ isC12_lampertiHExtended h₁ h₂ x₀ i) hX_ad hX_cont hσ_loc hb_int hX_eq hJ_ad hJ_path
  filter_upwards [hIto, hX_init, hJ_path, hX_cont, hH₁_eq_1,
    hW.localItoIntegral_one_indist hc, hW.eval_zero_ae_eq_zero]
    with ω hItoω hX0 hJω hcX hH1 hW1 hW0 t
  have h_at_t := hItoω t
  rw [hX0, hH1 t, lampertiHExtended_of_nonneg σ x₀ (J t ω) (NNReal.coe_nonneg t) (X t ω),
    lampertiHExtended_of_nonneg σ x₀ (J 0 ω) le_rfl x₀] at h_at_t
  have hdrift : ∫ s in Iic t,
      (partial1 (lampertiHExtended σ x₀ (J s ω)) (s : ℝ) (X s ω) +
        partial2 (lampertiHExtended σ x₀ (J s ω)) (s : ℝ) (X s ω) *
          μ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω) +
        (1 / 2) * partial22 (lampertiHExtended σ x₀ (J s ω)) (s : ℝ) (X s ω) *
          (σ (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)) ^ 2) ∂nnvolume =
      ∫ s in Iic t, lampertiDrift μ σ x₀ (J s ω) (s : ℝ)
        (lampertiH σ x₀ (J s ω) (s : ℝ) (X s ω)) ∂nnvolume :=
    setIntegral_congr_ae measurableSet_Iic
      (((ae_restrict_iff' measurableSet_Iic).mp
        (ae_predictableJumpLeftLimit_eq_nnvolume hJω t)).mono fun s hs hmem ↦ by
          rw [hs hmem, partial1_lampertiHExtended_of_nonneg h₁ h₂ x₀ (J s ω) (NNReal.coe_nonneg s),
            partial2_lampertiHExtended_of_nonneg σ x₀ (J s ω) (NNReal.coe_nonneg s),
            partial22_lampertiHExtended_of_nonneg σ x₀ (J s ω) (NNReal.coe_nonneg s)]
          exact lamperti_drift_identity h₁ h₂ x₀ (J s ω) (NNReal.coe_nonneg s) (X s ω))
  have hjump : ∑ s ∈ jumpTimesFinset (fun u ↦ J u ω) t,
      (lampertiHExtended σ x₀ (J s ω) (s : ℝ) (X s ω) -
        lampertiHExtended σ x₀ (jumpLeftLimit (fun u ↦ J u ω) s) (s : ℝ) (X s ω)) =
      ∑ s ∈ jumpTimesFinset (fun u ↦ J u ω) t,
        (lampertiH σ x₀ (J s ω) (s : ℝ)
            (lampertiHInv σ x₀ (jumpLeftLimit (fun u ↦ J u ω) s) (s : ℝ)
              (Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u ω) (u : ℝ) (X u ω)) s)) -
          Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u ω) (u : ℝ) (X u ω)) s) :=
    Finset.sum_congr rfl fun s hs ↦ by
      rw [lampertiHExtended_of_nonneg σ x₀ (J s ω) (NNReal.coe_nonneg s) (X s ω),
        lampertiHExtended_of_nonneg σ x₀ _ (NNReal.coe_nonneg s) (X s ω)]
      exact lamperti_jump_identity h₁ h₂ x₀ hJω hcX ((mem_jumpTimesFinset_iff hJω).mp hs).1
  have hW1t : hW.localItoIntegral 1 t ω = W t ω - W 0 ω := by
    have := hW1 t; linarith
  linarith [h_at_t, hdrift, hjump, hW1t]

/-- **Theorem 3.1 (Eq. (3.2), `IsRegimeSwitchingSDESol` version)**: if `X` solves the
regime-switching SDE (1.1) with drift `μ(J_{s-}, s, X_s)` and diffusion `σ(J_{s-}, s, X_s)`
starting at `x₀`, and `J` is an adapted càdlàg jump process, then
`L t ω := lampertiH σ x₀ (J t ω) t (X t ω)` satisfies Eq. (3.2) `P`-almost surely
for all `t ≥ 0`. -/
theorem lampertiTransform_sde {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {J : ℝ≥0 → Ω → E}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {μ σ : E → ℝ → ℝ → ℝ} (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    (hX : IsRegimeSwitchingSDESol ℱ W P μ σ x₀ X J)
    (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      lampertiH σ x₀ (J t ω) (t : ℝ) (X t ω) =
        lampertiH σ x₀ (J 0 ω) 0 x₀ +
          (∫ s in Iic t, lampertiDrift μ σ x₀ (J s ω) (s : ℝ)
            (lampertiH σ x₀ (J s ω) (s : ℝ) (X s ω)) ∂nnvolume) +
          (W t ω - W 0 ω) +
          ∑ s ∈ jumpTimesFinset (fun u ↦ J u ω) t,
            (lampertiH σ x₀ (J s ω) (s : ℝ)
                (lampertiHInv σ x₀ (jumpLeftLimit (fun u ↦ J u ω) s) (s : ℝ)
                  (Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u ω) (u : ℝ) (X u ω)) s)) -
              Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u ω) (u : ℝ) (X u ω)) s) :=
  isFilteredPreBrownianReal_lampertiTransform_sde h₁ h₂ x₀ hX.1.isFilteredPreBrownian
    hX.1.ae_continuous_W (fun t ↦ (hX.1.isStronglyPredictable_X.stronglyAdapted t).measurable)
    hX.1.ae_continuous_X hX.2 hX.1.locallyBrownianIntegrable_diff
    (hX.1.eq_indist.mono fun _ h t ↦ by
      rw [h t]; dsimp only; rw [← integral_Iic_eq_Ioc_lamp]; ring)
    hJ_ad hJ_path

end LampertiSDETheorem

/-! ### 3. Remark 3.2: Injectivity and Inverse Recovery -/

section Remark31

/-- **Remark 3.2 (injectivity)**: for any regime path `J : ℝ≥0 → E`,
if `h_{J_t}(t, X₁(t)) = h_{J_t}(t, X₂(t))` for all `t ≥ 0`, then `X₁ = X₂`. -/
theorem lampertiTransform_injective {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    (J : ℝ≥0 → E) {X₁ X₂ : ℝ≥0 → ℝ}
    (heq : ∀ t : ℝ≥0, lampertiH σ x₀ (J t) (t : ℝ) (X₁ t) =
      lampertiH σ x₀ (J t) (t : ℝ) (X₂ t)) :
    X₁ = X₂ := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  ext t
  exact (strictMono_lampertiH hb (NNReal.coe_nonneg t)
    (continuous_sigma_snd h₁ (J t) (NNReal.coe_nonneg t)) x₀).injective (heq t)

/-- **Remark 3.2 (recovery of `X` from `L`)**: if
`L t = h_{J_t}(t, X_t)` for all `t ≥ 0`, then `X t = h^{-1}_{J_t}(t, L_t)` for all `t ≥ 0`. -/
theorem recover_from_lampertiTransform {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    (J : ℝ≥0 → E) {X L : ℝ≥0 → ℝ}
    (hL : ∀ t : ℝ≥0, L t = lampertiH σ x₀ (J t) (t : ℝ) (X t)) (t : ℝ≥0) :
    X t = lampertiHInv σ x₀ (J t) (t : ℝ) (L t) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  rw [hL t, lampertiHInv_lampertiH hb (NNReal.coe_nonneg t)
    (continuous_sigma_snd h₁ (J t) (NNReal.coe_nonneg t)) x₀ (X t)]

/-- Right-inverse recovery: if `X t = h^{-1}_{J_t}(t, L_t)` for all `t ≥ 0`, then
`h_{J_t}(t, X_t) = L_t` for all `t ≥ 0`. -/
theorem lampertiTransform_recover {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    (J : ℝ≥0 → E) {X L : ℝ≥0 → ℝ}
    (hX : ∀ t : ℝ≥0, X t = lampertiHInv σ x₀ (J t) (t : ℝ) (L t)) (t : ℝ≥0) :
    lampertiH σ x₀ (J t) (t : ℝ) (X t) = L t := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  rw [hX t, lampertiH_lampertiHInv hb (NNReal.coe_nonneg t)
    (continuous_sigma_snd h₁ (J t) (NNReal.coe_nonneg t)) x₀ (L t)]

end Remark31

/-! ### 4. Section 4.1 Wong--Zakai Lamperti Equation (Eq. (4.3), lines 638--645) -/

section WongZakaiLampertiODE

private lemma stieltjes_measure_singleton_zero {V : StieltjesFunction ℝ}
    (hV : Continuous V) (x : ℝ) : V.measure {x} = 0 := by
  rw [StieltjesFunction.measure_singleton, hV.continuousWithinAt.leftLim_eq,
    sub_self, ENNReal.ofReal_zero]

private lemma intervalIntegrable_piecewise_jumpPath_wz {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (T : ℝ≥0) (f : E → ℝ → ℝ)
    (hf_cont : ∀ i : E, ContinuousOn (f i) (Icc (0 : ℝ) (T : ℝ))) {a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) :
    IntervalIntegrable (fun s : ℝ ↦ f (J (Real.toNNReal s)) s) volume (a : ℝ) (b : ℝ) := by
  have hconst : ∀ (i : E) {u v : ℝ≥0}, u ≤ v → v ≤ T → (∀ z ∈ Ico u v, J z = i) →
      IntervalIntegrable (fun s : ℝ ↦ f (J (Real.toNNReal s)) s) volume (u : ℝ) (v : ℝ) := by
    intro i u v huv hvT hJi
    have hc := (hf_cont i).mono (Icc_subset_Icc u.2 (NNReal.coe_le_coe.mpr hvT))
    refine ((uIcc_of_le (NNReal.coe_le_coe.mpr huv)).symm ▸ hc).intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc,
      uIoc_of_le (NNReal.coe_le_coe.mpr huv)]
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ s ∂volume, s ∉ ({(v : ℝ)} : Set ℝ))]
      with s hne hs
    have hs0 : 0 ≤ s := u.2.trans hs.1.le
    rw [hJi _ ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]; exact hs.1.le,
      (Real.toNNReal_lt_iff_lt_coe hs0).mpr (lt_of_le_of_ne hs.2 hne)⟩]
  have hind : ∀ (m : ℕ) (hm : m < jumpCount J T + 1),
      IntervalIntegrable (fun s : ℝ ↦ f (J (Real.toNNReal s)) s)
        volume 0 (jumpEpoch J T ⟨m, hm⟩ : ℝ) := by
    intro m; induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin _) = 0 from rfl, jumpEpoch_zero]
              exact IntervalIntegrable.refl
    | succ m ih =>
      intro hm; let k : Fin (jumpCount J T) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hk_eq : (⟨m + 1, hm⟩ : Fin (jumpCount J T + 1)) = k.succ := Fin.ext rfl
      have hcast : (⟨m, Nat.lt_succ_of_lt k.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc :=
        Fin.ext rfl
      rw [hk_eq]
      have hprev := ih (Nat.lt_succ_of_lt k.2); rw [hcast] at hprev
      exact hprev.trans (hconst (J (jumpEpoch J T k.castSucc))
        (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le (jumpEpoch_le hJ k.succ)
        (fun z hz ↦ hJ.eq_on_Ico_jumpEpoch k hz))
  have h0T := (hind _ (Fin.last (jumpCount J T)).2).trans
    (hconst (J (jumpEpoch J T (Fin.last (jumpCount J T))))
      (jumpEpoch_le hJ (Fin.last (jumpCount J T))) le_rfl
      (fun z hz ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hz.1, hz.2.le⟩))
  refine h0T.mono_set ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.mpr hab), uIcc_of_le (NNReal.coe_nonneg T)]
  exact Icc_subset_Icc a.2 (NNReal.coe_le_coe.mpr hbT)

private lemma integrableOn_piecewise_jumpPath_stieltjes {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (T : ℝ≥0) {V : StieltjesFunction ℝ} (hV : Continuous V)
    (B : E → ℝ → ℝ) (hB_cont : ∀ i : E, ContinuousOn (B i) (Icc (0 : ℝ) (T : ℝ)))
    {a b : ℝ≥0} (hbT : b ≤ T) :
    IntegrableOn (fun s : ℝ ↦ B (J (Real.toNNReal s)) s)
      (Ioc (a : ℝ) (b : ℝ)) V.measure := by
  have hconst : ∀ (i : E) {u v : ℝ≥0}, u ≤ v → v ≤ T → (∀ z ∈ Ico u v, J z = i) →
      IntegrableOn (fun s : ℝ ↦ B (J (Real.toNNReal s)) s)
        (Ioc (u : ℝ) (v : ℝ)) V.measure := by
    intro i u v huv hvT hJi
    have hc := (((hB_cont i).mono (Icc_subset_Icc u.2 (NNReal.coe_le_coe.mpr hvT))).integrableOn_Icc
      (μ := V.measure)).mono_set Ioc_subset_Icc_self
    refine hc.congr_fun_ae ?_
    have hae_ne : ∀ᵐ s ∂V.measure, s ≠ (v : ℝ) := by
      rw [ae_iff]; simpa using stieltjes_measure_singleton_zero hV (v : ℝ)
    filter_upwards [ae_restrict_of_ae hae_ne, ae_restrict_mem measurableSet_Ioc] with s hne hs
    have hs0 : 0 ≤ s := u.2.trans hs.1.le
    rw [hJi _ ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]; exact hs.1.le,
      (Real.toNNReal_lt_iff_lt_coe hs0).mpr (lt_of_le_of_ne hs.2 hne)⟩]
  have hind : ∀ (m : ℕ) (hm : m < jumpCount J T + 1),
      IntegrableOn (fun s : ℝ ↦ B (J (Real.toNNReal s)) s)
        (Ioc (0 : ℝ) (jumpEpoch J T ⟨m, hm⟩ : ℝ)) V.measure := by
    intro m; induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin _) = 0 from rfl, jumpEpoch_zero]; simp
    | succ m ih =>
      intro hm; let k : Fin (jumpCount J T) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hk_eq : (⟨m + 1, hm⟩ : Fin (jumpCount J T + 1)) = k.succ := Fin.ext rfl
      have hcast : (⟨m, Nat.lt_succ_of_lt k.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc :=
        Fin.ext rfl
      rw [hk_eq]
      have hprev := ih (Nat.lt_succ_of_lt k.2); rw [hcast] at hprev
      have hle : (jumpEpoch J T k.castSucc : ℝ) ≤ (jumpEpoch J T k.succ : ℝ) :=
        NNReal.coe_le_coe.mpr (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le
      rw [← Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg _) hle]
      exact hprev.union (hconst (J (jumpEpoch J T k.castSucc))
        (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le (jumpEpoch_le hJ k.succ)
        (fun z hz ↦ hJ.eq_on_Ico_jumpEpoch k hz))
  have h0T : IntegrableOn (fun s : ℝ ↦ B (J (Real.toNNReal s)) s)
      (Ioc (0 : ℝ) (T : ℝ)) V.measure := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (a := (0 : ℝ))
      (b := (jumpEpoch J T (Fin.last (jumpCount J T)) : ℝ)) (c := (T : ℝ))
      (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.mpr (jumpEpoch_le hJ (Fin.last (jumpCount J T))))]
    exact (hind _ (Fin.last (jumpCount J T)).2).union
      (hconst (J (jumpEpoch J T (Fin.last (jumpCount J T))))
        (jumpEpoch_le hJ (Fin.last (jumpCount J T))) le_rfl
        (fun z hz ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hz.1, hz.2.le⟩))
  exact h0T.mono_set (Ioc_subset_Ioc a.2 (NNReal.coe_le_coe.mpr hbT))

private lemma riemannStieltjesBVIntegral_piecewise_jumpPath_add {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (T : ℝ≥0) (B : E → ℝ → ℝ)
    (hB_cont : ∀ i : E, ContinuousOn (B i) (Icc (0 : ℝ) (T : ℝ)))
    {Fr : ℝ → ℝ} (hFr_cont : ContinuousOn Fr (Icc (0 : ℝ) (T : ℝ)))
    (hFr_bv : BoundedVariationOn Fr (Icc (0 : ℝ) (T : ℝ)))
    {u w v : ℝ≥0} (huw : u ≤ w) (hwv : w ≤ v) (hvT : v ≤ T) :
    riemannStieltjesBVIntegral (fun r ↦ B (J r.toNNReal) r) Fr (u : ℝ) (w : ℝ) +
      riemannStieltjesBVIntegral (fun r ↦ B (J r.toNNReal) r) Fr (w : ℝ) (v : ℝ) =
    riemannStieltjesBVIntegral (fun r ↦ B (J r.toNNReal) r) Fr (u : ℝ) (v : ℝ) := by
  have huw_r : (u : ℝ) ≤ (w : ℝ) := NNReal.coe_le_coe.mpr huw
  have hwv_r : (w : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr hwv
  have hvT_r : (v : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hvT
  let Vp := jordanPosStieltjes Fr 0 (T : ℝ) T.coe_nonneg hFr_cont hFr_bv
  let Vn := jordanNegStieltjes Fr 0 (T : ℝ) T.coe_nonneg hFr_cont hFr_bv
  have hsplit (V : StieltjesFunction ℝ) (hV : Continuous V) :
      (∫ r in Ioc (u : ℝ) (w : ℝ), B (J r.toNNReal) r ∂V.measure) +
        (∫ r in Ioc (w : ℝ) (v : ℝ), B (J r.toNNReal) r ∂V.measure) =
      ∫ r in Ioc (u : ℝ) (v : ℝ), B (J r.toNNReal) r ∂V.measure := by
    have hdisj : Disjoint (Ioc (u : ℝ) (w : ℝ)) (Ioc (w : ℝ) (v : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [← setIntegral_union hdisj measurableSet_Ioc
      (integrableOn_piecewise_jumpPath_stieltjes hJ T hV B hB_cont (hwv.trans hvT))
      (integrableOn_piecewise_jumpPath_stieltjes hJ T hV B hB_cont hvT),
      Ioc_union_Ioc_eq_Ioc huw_r hwv_r]
  rw [riemannStieltjesBVIntegral_eq_setIntegral_sub T.coe_nonneg huw_r u.coe_nonneg
        (hwv_r.trans hvT_r) hFr_cont hFr_bv,
      riemannStieltjesBVIntegral_eq_setIntegral_sub T.coe_nonneg hwv_r
        (u.coe_nonneg.trans huw_r) hvT_r hFr_cont hFr_bv,
      riemannStieltjesBVIntegral_eq_setIntegral_sub T.coe_nonneg (huw_r.trans hwv_r)
        u.coe_nonneg hvT_r hFr_cont hFr_bv]
  linarith [hsplit Vp (continuous_jordanPosStieltjes T.coe_nonneg hFr_cont hFr_bv),
    hsplit Vn (continuous_jordanNegStieltjes T.coe_nonneg hFr_cont hFr_bv)]

private lemma lampertiH_sub_wongZakai_bv_on_const_regime {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X_lam F_lam : ℝ≥0 → ℝ}
    (hX_cont : Continuous X_lam) {t a b : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t) (i : E)
    (hconst : ∀ s ∈ Ico a b, J s = i)
    (hF_cont : ContinuousOn (fun v : ℝ ↦ F_lam v.toNNReal) (Icc (0 : ℝ) (t : ℝ)))
    (hF_bv : BoundedVariationOn (fun v : ℝ ↦ F_lam v.toNNReal) (Icc (0 : ℝ) (t : ℝ)))
    (hX_bv : ∀ u ≤ t, X_lam u = x₀ +
      (∫ r in (0 : ℝ)..(u : ℝ),
        (μ (J r.toNNReal) r (X_lam r.toNNReal) -
          (1 / 2) * σ (J r.toNNReal) r (X_lam r.toNNReal) *
            partial2 (σ (J r.toNNReal)) r (X_lam r.toNNReal))) +
      riemannStieltjesBVIntegral (fun r ↦ σ (J r.toNNReal) r (X_lam r.toNNReal))
        (fun r ↦ F_lam r.toNNReal) 0 (u : ℝ)) :
    lampertiH σ x₀ (J a) (b : ℝ) (X_lam b) - lampertiH σ x₀ (J a) (a : ℝ) (X_lam a) =
      (∫ r in (a : ℝ)..(b : ℝ),
        lampertiDrift μ σ x₀ (J r.toNNReal) r
          (lampertiH σ x₀ (J r.toNNReal) r (X_lam r.toNNReal))) +
      (F_lam b - F_lam a) := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq; simp
  have hab_r : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
  have hbt_r : (b : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hbt
  have hsub_ab : Icc (a : ℝ) (b : ℝ) ⊆ Icc (0 : ℝ) (t : ℝ) := Icc_subset_Icc a.2 hbt_r
  have hJa : J a = i := hconst a ⟨le_rfl, hlt⟩
  let Fr (v : ℝ) : ℝ := F_lam v.toNNReal
  let Vp := jordanPosStieltjes Fr 0 (t : ℝ) t.coe_nonneg hF_cont hF_bv
  let Vn := jordanNegStieltjes Fr 0 (t : ℝ) t.coe_nonneg hF_cont hF_bv
  have hXr_cont : Continuous (fun r : ℝ ↦ X_lam r.toNNReal) := hX_cont.comp continuous_real_toNNReal
  have hp_cont : Continuous (fun r : ℝ ↦ (r, X_lam r.toNNReal)) := continuous_id.prodMk hXr_cont
  let A_fn (j : E) (r : ℝ) : ℝ :=
    μ j r (X_lam r.toNNReal) -
      (1 / 2) * σ j r (X_lam r.toNNReal) * partial2 (σ j) r (X_lam r.toNNReal)
  let B_fn (j : E) (r : ℝ) : ℝ := σ j r (X_lam r.toNNReal)
  have hA_cont (j : E) : ContinuousOn (A_fn j) (Icc (0 : ℝ) (t : ℝ)) := by
    have hc := (h₁.mu_sub_half_sigma_partial2_c00 j).comp hp_cont.continuousOn
      (fun (_ : ℝ) (hr : _ ∈ Icc (0 : ℝ) (t : ℝ)) ↦ ⟨hr.1, trivial⟩)
    simpa only [A_fn, Function.comp_def, Function.uncurry_apply_pair, mul_assoc] using hc
  have hB_cont (j : E) : ContinuousOn (B_fn j) (Icc (0 : ℝ) (t : ℝ)) := by
    have hc := (h₁.sigma_c11 j).isC00HalfPlane.comp hp_cont.continuousOn
      (fun (_ : ℝ) (hr : _ ∈ Icc (0 : ℝ) (t : ℝ)) ↦ ⟨hr.1, trivial⟩)
    simpa only [B_fn, Function.comp_def, Function.uncurry_apply_pair] using hc
  let Zi (r : ℝ) : ℝ :=
    X_lam a + (∫ v in (a : ℝ)..r, A_fn i v) + riemannStieltjesBVIntegral (B_fn i) Fr (a : ℝ) r
  have hZi_eq : ∀ r ∈ Icc (a : ℝ) (b : ℝ), Zi r = X_lam r.toNNReal := by
    intro r hr
    have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1
    have hrt : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hbt
    have hadj_A : (∫ v in (0 : ℝ)..(a : ℝ), A_fn (J v.toNNReal) v) +
        (∫ v in (a : ℝ)..r, A_fn (J v.toNNReal) v) =
        ∫ v in (0 : ℝ)..r, A_fn (J v.toNNReal) v :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_piecewise_jumpPath_wz hJ t A_fn hA_cont zero_le (hab.trans hbt))
        (by
          have h1 := intervalIntegrable_piecewise_jumpPath_wz hJ t A_fn hA_cont zero_le hrt
          rw [NNReal.coe_zero, Real.coe_toNNReal r hr0] at h1
          exact h1.mono_set (uIcc_subset_uIcc
            (by rw [uIcc_of_le hr0]; exact ⟨NNReal.coe_nonneg a, hr.1⟩)
            (by rw [uIcc_of_le hr0]; exact ⟨hr0, le_rfl⟩)))
    have hadj_B := riemannStieltjesBVIntegral_piecewise_jumpPath_add hJ t B_fn hB_cont
      hF_cont hF_bv zero_le ((Real.le_toNNReal_iff_coe_le hr0).mpr hr.1) hrt
    rw [NNReal.coe_zero, Real.coe_toNNReal r hr0] at hadj_B
    have hcongr_A : (∫ v in (a : ℝ)..r, A_fn i v) =
        ∫ v in (a : ℝ)..r, A_fn (J v.toNNReal) v := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hr.1]
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ v ∂volume, v ∉ ({r} : Set ℝ))] with v hne hv
      have hv0 : 0 ≤ v := a.coe_nonneg.trans hv.1.le
      rw [hconst v.toNNReal ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal v hv0]; exact hv.1.le,
        (Real.toNNReal_lt_iff_lt_coe hv0).mpr (lt_of_lt_of_le (lt_of_le_of_ne hv.2 hne) hr.2)⟩]
    have hcongr_B : riemannStieltjesBVIntegral (B_fn i) Fr (a : ℝ) r =
        riemannStieltjesBVIntegral (fun v ↦ B_fn (J v.toNNReal) v) Fr (a : ℝ) r := by
      have hV_eq (V : StieltjesFunction ℝ) (hV : Continuous V) :
          (∫ v in Ioc (a : ℝ) r, B_fn i v ∂V.measure) =
          ∫ v in Ioc (a : ℝ) r, B_fn (J v.toNNReal) v ∂V.measure := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae_ne : ∀ᵐ v ∂V.measure, v ∉ ({r} : Set ℝ) := by
          rw [ae_iff]; simpa [compl_compl] using stieltjes_measure_singleton_zero hV r
        refine hae_ne.mono fun v hne hv ↦ ?_
        have hv0 : 0 ≤ v := a.coe_nonneg.trans hv.1.le
        rw [hconst v.toNNReal ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal v hv0]; exact hv.1.le,
          (Real.toNNReal_lt_iff_lt_coe hv0).mpr (lt_of_lt_of_le (lt_of_le_of_ne hv.2 hne) hr.2)⟩]
      rw [riemannStieltjesBVIntegral_eq_setIntegral_sub t.coe_nonneg hr.1 a.coe_nonneg
            (hr.2.trans hbt_r) hF_cont hF_bv,
          riemannStieltjesBVIntegral_eq_setIntegral_sub t.coe_nonneg hr.1 a.coe_nonneg
            (hr.2.trans hbt_r) hF_cont hF_bv]
      congr 1
      · exact hV_eq Vp (continuous_jordanPosStieltjes t.coe_nonneg hF_cont hF_bv)
      · exact hV_eq Vn (continuous_jordanNegStieltjes t.coe_nonneg hF_cont hF_bv)
    have hXa := hX_bv a (hab.trans hbt)
    have hXr := hX_bv r.toNNReal hrt
    rw [Real.coe_toNNReal r hr0] at hXr
    dsimp only [Zi]; linarith [hadj_A, hadj_B, hcongr_A, hcongr_B, hXa, hXr]
  obtain ⟨hZi_cont, hZi_bv⟩ := continuousOn_and_bv_integral_add_stieltjes hab_r (X_lam a)
    ((hA_cont i).mono hsub_ab) ((hB_cont i).mono hsub_ab)
    (hF_cont.mono hsub_ab) (hF_bv.mono hsub_ab)
  have hf := isC12_lampertiHExtended h₁ h₂ x₀ i
  have hcont2 : ContinuousOn (fun r ↦ partial2 (lampertiHExtended σ x₀ i) r (Zi r))
      (Icc (a : ℝ) (b : ℝ)) :=
    hf.isC11.continuous_partial2.comp_continuousOn (continuousOn_id.prodMk hZi_cont)
  have hbv_i := tendsto_spacetime_bv_isC12 hab_r hZi_cont hZi_bv
    (uniformGridIcc_mono hab_r) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
    (fun m k ↦ (uniformGridIcc_step a b m k).le) (tendsto_uniformGridIcc_mesh a b) hf
  have hrs_i := tendsto_riemannStieltjesBVIntegral_of_continuousOn hab_r hcont2
    hZi_cont hZi_bv (uniformGridIcc_mono hab_r) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
    (fun m k ↦ (uniformGridIcc_step a b m k).le) (tendsto_uniformGridIcc_mesh a b)
  have hval := tendsto_nhds_unique hbv_i hrs_i
  have hchain := riemannStieltjesBVIntegral_chain_integral_add le_rfl hab_r le_rfl (X_lam a)
    ((hA_cont i).mono hsub_ab) ((hB_cont i).mono hsub_ab)
    (hF_cont.mono hsub_ab) (hF_bv.mono hsub_ab) hcont2 (fun _ _ ↦ rfl)
  have hdiff_one : riemannStieltjesBVIntegral
      (fun r ↦ partial2 (lampertiHExtended σ x₀ i) r (Zi r) * B_fn i r) Fr (a : ℝ) (b : ℝ) =
      F_lam b - F_lam a := by
    have h1 := riemannStieltjesBVIntegral_congr_Ioc hab_r
      (f₁ := fun r ↦ partial2 (lampertiHExtended σ x₀ i) r (Zi r) * B_fn i r)
      (f₂ := fun _ ↦ 1) (Z := Fr) fun r hr ↦ by
        have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1.le
        rw [hZi_eq r (Ioc_subset_Icc_self hr),
          partial2_lampertiHExtended_of_nonneg σ x₀ i hr0]
        exact lamperti_diff_identity h₁ h₂ x₀ i hr0 (X_lam r.toNNReal)
    rw [h1, riemannStieltjesBVIntegral_const_one hab_r (hF_cont.mono hsub_ab) (hF_bv.mono hsub_ab)]
    simp only [Real.toNNReal_coe]
  have hdrift_eq : (∫ r in (a : ℝ)..(b : ℝ), partial1 (lampertiHExtended σ x₀ i) r (Zi r)) +
      (∫ r in (a : ℝ)..(b : ℝ), partial2 (lampertiHExtended σ x₀ i) r (Zi r) * A_fn i r) =
      ∫ r in (a : ℝ)..(b : ℝ),
        lampertiDrift μ σ x₀ (J r.toNNReal) r
          (lampertiH σ x₀ (J r.toNNReal) r (X_lam r.toNNReal)) := by
    have hint1 : IntervalIntegrable (fun r ↦ partial1 (lampertiHExtended σ x₀ i) r (Zi r))
        volume (a : ℝ) (b : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_r).mpr
        ((hf.isC11.continuous_partial1.comp_continuousOn
          (continuousOn_id.prodMk hZi_cont)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hint2 :
        IntervalIntegrable (fun r ↦ partial2 (lampertiHExtended σ x₀ i) r (Zi r) * A_fn i r)
          volume (a : ℝ) (b : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_r).mpr
        ((hcont2.mul ((hA_cont i).mono hsub_ab)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab_r]
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ r ∂volume, r ∉ ({(b : ℝ)} : Set ℝ))] with r hne hr
    have hr_mem : r ∈ Icc (a : ℝ) (b : ℝ) := Ioc_subset_Icc_self hr
    have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1.le
    have hJr : J r.toNNReal = i :=
      hconst r.toNNReal ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1.le,
        (Real.toNNReal_lt_iff_lt_coe hr0).mpr (lt_of_le_of_ne hr.2 hne)⟩
    rw [hZi_eq r hr_mem, hJr, partial1_lampertiHExtended_of_nonneg h₁ h₂ x₀ i hr0,
      partial2_lampertiHExtended_of_nonneg σ x₀ i hr0]
    simpa only [A_fn, mul_zero, add_zero] using
      lamperti_wongZakai_identity h₁ h₂ x₀ i hr0 (X_lam r.toNNReal) 0
  have hZib : Zi (b : ℝ) = X_lam b := by
    have h := hZi_eq (b : ℝ) (right_mem_Icc.mpr hab_r); rwa [Real.toNNReal_coe] at h
  have hZia : Zi (a : ℝ) = X_lam a := by
    have h := hZi_eq (a : ℝ) (left_mem_Icc.mpr hab_r); rwa [Real.toNNReal_coe] at h
  rw [hJa, ← lampertiHExtended_of_nonneg σ x₀ i b.coe_nonneg,
    ← lampertiHExtended_of_nonneg σ x₀ i a.coe_nonneg, ← hZib, ← hZia]
  linarith [hval, hchain, hdiff_one, hdrift_eq]

/-- **Section 4.1 Wong--Zakai Lamperti equation (Eq. (4.3)) for continuous
bounded-variation drivers `F_lam`**: if `X_lam` is a continuous path solving the regime-switching
Stratonovich--Stieltjes equation driven by `F_lam` on `[0, t]`, then
`S^λ_u := lampertiH σ x₀ (J u) u (X_lam u)` satisfies
`S^λ_t = h_{J_0}(0, x₀) + ∫_0^t μ^*_{J_s}(s, S^λ_s) ds + (F^λ_t - F^λ_0) + ∑_{s ≤ t} Δ S^λ_s`. -/
theorem lampertiTransform_wongZakai_bv {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X_lam F_lam : ℝ≥0 → ℝ}
    (hX_cont : Continuous X_lam) (t : ℝ≥0)
    (hF_cont : ContinuousOn (fun v : ℝ ↦ F_lam v.toNNReal) (Icc (0 : ℝ) (t : ℝ)))
    (hF_bv : BoundedVariationOn (fun v : ℝ ↦ F_lam v.toNNReal) (Icc (0 : ℝ) (t : ℝ)))
    (hX_bv : ∀ u ≤ t, X_lam u = x₀ +
      (∫ r in (0 : ℝ)..(u : ℝ),
        (μ (J r.toNNReal) r (X_lam r.toNNReal) -
          (1 / 2) * σ (J r.toNNReal) r (X_lam r.toNNReal) *
            partial2 (σ (J r.toNNReal)) r (X_lam r.toNNReal))) +
      riemannStieltjesBVIntegral (fun r ↦ σ (J r.toNNReal) r (X_lam r.toNNReal))
        (fun r ↦ F_lam r.toNNReal) 0 (u : ℝ)) :
    lampertiH σ x₀ (J t) (t : ℝ) (X_lam t) =
      lampertiH σ x₀ (J 0) 0 x₀ +
        (∫ r in (0 : ℝ)..(t : ℝ),
          lampertiDrift μ σ x₀ (J r.toNNReal) r
            (lampertiH σ x₀ (J r.toNNReal) r (X_lam r.toNNReal))) +
        (F_lam t - F_lam 0) +
        ∑ s ∈ jumpTimesFinset J t,
          (lampertiH σ x₀ (J s) (s : ℝ)
              (lampertiHInv σ x₀ (jumpLeftLimit J s) (s : ℝ)
                (Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_lam u)) s)) -
            Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_lam u)) s) := by
  let g : ℝ → ℝ := fun r ↦
    lampertiDrift μ σ x₀ (J r.toNNReal) r (lampertiH σ x₀ (J r.toNNReal) r (X_lam r.toNNReal))
  have hg_cont (i : E) : ContinuousOn
      (fun r : ℝ ↦ lampertiDrift μ σ x₀ i r (lampertiH σ x₀ i r (X_lam r.toNNReal)))
      (Icc (0 : ℝ) (t : ℝ)) := by
    have hL_cont : ContinuousOn (fun r : ℝ ↦ lampertiH σ x₀ i r (X_lam r.toNNReal))
        (Icc (0 : ℝ) (t : ℝ)) := by
      refine ((isC12_lampertiHExtended h₁ h₂ x₀ i).isC00.comp
        (continuous_id.prodMk (hX_cont.comp continuous_real_toNNReal))).continuousOn.congr ?_
      intro r hr
      exact (lampertiHExtended_of_nonneg σ x₀ i hr.1 _).symm
    have hc := (isLocallyLipschitzHalfPlane_lampertiDrift h₁ h₂ x₀ i).continuousOn.comp
      ((continuousOn_id (s := Icc (0 : ℝ) (t : ℝ))).prodMk hL_cont)
      (fun _ hr ↦ ⟨hr.1, trivial⟩)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hc
  have h_sub : ∀ k : Fin (jumpCount J t),
      lampertiH σ x₀ (J (jumpEpoch J t k.castSucc)) (jumpEpoch J t k.succ : ℝ)
          (X_lam (jumpEpoch J t k.succ)) -
        lampertiH σ x₀ (J (jumpEpoch J t k.castSucc)) (jumpEpoch J t k.castSucc : ℝ)
          (X_lam (jumpEpoch J t k.castSucc)) =
        (∫ r in (jumpEpoch J t k.castSucc : ℝ)..(jumpEpoch J t k.succ : ℝ), g r) +
        (F_lam (jumpEpoch J t k.succ) - F_lam (jumpEpoch J t k.castSucc)) := fun k ↦
    lampertiH_sub_wongZakai_bv_on_const_regime h₁ h₂ x₀ hJ hX_cont
      (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le (jumpEpoch_le hJ k.succ)
      (J (jumpEpoch J t k.castSucc)) (fun s hs ↦ hJ.eq_on_Ico_jumpEpoch k hs)
      hF_cont hF_bv hX_bv
  have h_last :
      lampertiH σ x₀ (J (jumpEpoch J t (Fin.last (jumpCount J t)))) (t : ℝ) (X_lam t) -
        lampertiH σ x₀ (J (jumpEpoch J t (Fin.last (jumpCount J t))))
          (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ)
          (X_lam (jumpEpoch J t (Fin.last (jumpCount J t)))) =
        (∫ r in (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ)..(t : ℝ), g r) +
        (F_lam t - F_lam (jumpEpoch J t (Fin.last (jumpCount J t)))) :=
    lampertiH_sub_wongZakai_bv_on_const_regime h₁ h₂ x₀ hJ hX_cont
      (jumpEpoch_le hJ (Fin.last (jumpCount J t))) le_rfl
      (J (jumpEpoch J t (Fin.last (jumpCount J t))))
      (fun s hs ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hs.1, hs.2.le⟩)
      hF_cont hF_bv hX_bv
  have hsum_g :
      (∑ k : Fin (jumpCount J t),
        ∫ r in (jumpEpoch J t k.castSucc : ℝ)..(jumpEpoch J t k.succ : ℝ), g r) +
      (∫ r in (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ)..(t : ℝ), g r) =
      ∫ r in (0 : ℝ)..(t : ℝ), g r := by
    have hind : ∀ (m : ℕ) (hm : m < jumpCount J t + 1),
        (∑ k : Fin m,
          ∫ r in
            (jumpEpoch J t
              ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 (Nat.le_of_lt_succ hm))⟩ : ℝ)..
            (jumpEpoch J t
              ⟨k.1 + 1,
                Nat.add_lt_add_right (Nat.lt_of_lt_of_le k.2 (Nat.le_of_lt_succ hm)) 1⟩ : ℝ),
            g r) =
        ∫ r in (0 : ℝ)..(jumpEpoch J t ⟨m, hm⟩ : ℝ), g r := by
      intro m; induction m with
      | zero => intro hm; rw [show (⟨0, hm⟩ : Fin _) = 0 from rfl, jumpEpoch_zero]; simp
      | succ m ih =>
        intro hm
        have hm' : m < jumpCount J t := Nat.lt_of_succ_lt_succ hm
        have hih := ih (Nat.lt_succ_of_lt hm')
        rw [Fin.sum_univ_castSucc]
        have hstep := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_piecewise_jumpPath_wz hJ t _ hg_cont zero_le
            (jumpEpoch_le hJ ⟨m, Nat.lt_succ_of_lt hm'⟩))
          (intervalIntegrable_piecewise_jumpPath_wz hJ t _ hg_cont
            (strictMono_jumpEpoch hJ (Fin.castSucc_lt_succ (i := ⟨m, hm'⟩))).le
            (jumpEpoch_le hJ ⟨m + 1, hm⟩))
        exact (congrArg (· + _) hih).trans hstep
    have h0 := hind (jumpCount J t) (Fin.last (jumpCount J t)).2
    have hlast_eq : (⟨jumpCount J t, (Fin.last (jumpCount J t)).2⟩ :
        Fin (jumpCount J t + 1)) = Fin.last (jumpCount J t) := rfl
    rw [hlast_eq] at h0
    have hcast_eq : ∀ k : Fin (jumpCount J t),
        (⟨k.1,
            Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2
              (Nat.le_of_lt_succ (Fin.last (jumpCount J t)).2))⟩ :
          Fin (jumpCount J t + 1)) = k.castSucc := fun _ ↦ rfl
    have hsucc_eq : ∀ k : Fin (jumpCount J t),
        (⟨k.1 + 1,
            Nat.add_lt_add_right (Nat.lt_of_lt_of_le k.2
              (Nat.le_of_lt_succ (Fin.last (jumpCount J t)).2)) 1⟩ :
          Fin (jumpCount J t + 1)) = k.succ := fun _ ↦ rfl
    simp_rw [hcast_eq, hsucc_eq] at h0
    rw [h0]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_piecewise_jumpPath_wz hJ t _ hg_cont zero_le
        (jumpEpoch_le hJ (Fin.last (jumpCount J t))))
      (intervalIntegrable_piecewise_jumpPath_wz hJ t _ hg_cont
        (jumpEpoch_le hJ (Fin.last (jumpCount J t))) le_rfl)
  have htel_F : ∀ (m : ℕ) (hm : m < jumpCount J t + 1),
      (∑ k : Fin m,
        (F_lam (jumpEpoch J t
          ⟨k.1 + 1,
            Nat.add_lt_add_right (Nat.lt_of_lt_of_le k.2 (Nat.le_of_lt_succ hm)) 1⟩) -
          F_lam (jumpEpoch J t
            ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 (Nat.le_of_lt_succ hm))⟩))) =
      F_lam (jumpEpoch J t ⟨m, hm⟩) - F_lam 0 := by
    intro m; induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin _) = 0 from rfl, jumpEpoch_zero]; simp
    | succ m ih =>
      intro hm
      have hih := ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hm))
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith [hih]
  have hsum_F :
      (∑ k : Fin (jumpCount J t),
        (F_lam (jumpEpoch J t k.succ) - F_lam (jumpEpoch J t k.castSucc))) +
      (F_lam t - F_lam (jumpEpoch J t (Fin.last (jumpCount J t)))) =
      F_lam t - F_lam 0 := by
    have h0 := htel_F (jumpCount J t) (Fin.last (jumpCount J t)).2
    have hcast_eq : ∀ k : Fin (jumpCount J t),
        (⟨k.1,
            Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2
              (Nat.le_of_lt_succ (Fin.last (jumpCount J t)).2))⟩ :
          Fin (jumpCount J t + 1)) = k.castSucc := fun _ ↦ rfl
    have hsucc_eq : ∀ k : Fin (jumpCount J t),
        (⟨k.1 + 1,
            Nat.add_lt_add_right (Nat.lt_of_lt_of_le k.2
              (Nat.le_of_lt_succ (Fin.last (jumpCount J t)).2)) 1⟩ :
          Fin (jumpCount J t + 1)) = k.succ := fun _ ↦ rfl
    simp_rw [hcast_eq, hsucc_eq] at h0
    have hlast_eq : (⟨jumpCount J t, (Fin.last (jumpCount J t)).2⟩ :
        Fin (jumpCount J t + 1)) = Fin.last (jumpCount J t) := rfl
    rw [hlast_eq] at h0
    linarith [h0]
  have hjump : ∑ s ∈ jumpTimesFinset J t,
      (lampertiH σ x₀ (J s) (s : ℝ) (X_lam s) -
        lampertiH σ x₀ (jumpLeftLimit J s) (s : ℝ) (X_lam s)) =
      ∑ s ∈ jumpTimesFinset J t,
        (lampertiH σ x₀ (J s) (s : ℝ)
            (lampertiHInv σ x₀ (jumpLeftLimit J s) (s : ℝ)
              (Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_lam u)) s)) -
          Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_lam u)) s) :=
    Finset.sum_congr rfl fun s hs ↦
      lamperti_jump_identity h₁ h₂ x₀ hJ hX_cont ((mem_jumpTimesFinset_iff hJ).mp hs).1
  have hX0 : X_lam 0 = x₀ := by simpa using hX_bv 0 zero_le
  have htel := regimeSwitching_telescoping hJ X_lam (fun j r x ↦ lampertiH σ x₀ j r x) t
  rw [Finset.sum_congr rfl fun k _ ↦ h_sub k, h_last, Finset.sum_add_distrib, hX0] at htel
  dsimp only [g] at hsum_g
  linarith [htel, hsum_g, hsum_F, hjump]

/-- A function on `[a, b]` with continuous right/within derivative on `[0, ∞)` is continuous and of
bounded variation on `[a, b]`. -/
lemma continuousOn_and_bv_of_hasDerivWithinAt_Ici {Z Z' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hZ : ∀ r ∈ Icc a b, HasDerivWithinAt Z (Z' r) (Ici 0) r)
    (hZ' : ContinuousOn Z' (Icc a b)) :
    ContinuousOn Z (Icc a b) ∧ BoundedVariationOn Z (Icc a b) := by
  have hZ_cont : ContinuousOn Z (Icc a b) := fun r hr ↦
    (hZ r hr).continuousWithinAt.mono fun x hx ↦ ha.trans hx.1
  refine ⟨hZ_cont, ?_⟩
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq; simp [BoundedVariationOn]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ'
  let L : ℝ := max B 0
  have hZ_mvt : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b →
      ∃ ξ ∈ Icc u v, Z v - Z u = Z' ξ * (v - u) := by
    intro u v hau huv hvb
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Z Z' huv
      (hZ_cont.mono (Icc_subset_Icc hau hvb)) fun x hx ↦
        (hZ x ⟨hau.trans hx.1.le, hx.2.le.trans hvb⟩).hasDerivAt
          (Ici_mem_nhds ((ha.trans hau).trans_lt hx.1))
    exact ⟨ξ, Ioo_subset_Icc_self hξ, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]⟩
  have hZL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |Z y - Z x| ≤ L * |y - x| := by
    intro x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · obtain ⟨ξ, hξ, hval⟩ := hZ_mvt hx.1 hxy hy.2
      rw [hval, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
      exact mul_le_mul_of_nonneg_right
        (((Real.norm_eq_abs _).symm.trans_le
          (hB ξ ⟨hx.1.trans hξ.1, hξ.2.trans hy.2⟩)).trans (le_max_left _ _))
        (sub_nonneg.mpr hxy.le)
    · simp
    · obtain ⟨ξ, hξ, hval⟩ := hZ_mvt hy.1 hyx hx.2
      rw [abs_sub_comm (Z y), abs_sub_comm y, hval, abs_mul, abs_of_nonneg (sub_nonneg.mpr hyx.le)]
      exact mul_le_mul_of_nonneg_right
        (((Real.norm_eq_abs _).symm.trans_le
          (hB ξ ⟨hy.1.trans hξ.1, hξ.2.trans hx.2⟩)).trans (le_max_left _ _))
        (sub_nonneg.mpr hyx.le)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (L * (b - a))) ENNReal.ofReal_ne_top (iSup_le ?_)
  rintro ⟨n, u, hu, hmem⟩
  calc
    ∑ i ∈ Finset.range n, edist (Z (u (i + 1))) (Z (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L * (u (i + 1) - u i)) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal ((hZL (u i) (hmem i) (u (i + 1)) (hmem (i + 1))).trans_eq
          (by rw [abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))]))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, L * (u (i + 1) - u i)) := by
        symm; refine ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ?_
        exact mul_nonneg (le_max_right B 0) (sub_nonneg.mpr (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (L * (u n - u 0)) := by
        congr 1; rw [← mul_sum, Finset.sum_range_sub (fun i ↦ u i)]
    _ ≤ ENNReal.ofReal (L * (b - a)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (by linarith [(hmem n).2, (hmem 0).1]) (le_max_right B 0))

/-- For any càdlàg jump path `J`, regime-continuous integrand family `B`, and `C¹` driver `Fr`
with continuous derivative `f'` on `[0, t]`, the piecewise Riemann--Stieltjes integral over
`[0, u]` (`u ≤ t`) equals the Riemann integral `∫ r in 0..u, B (J r.toNNReal) r * f' r`. -/
theorem riemannStieltjesBVIntegral_jumpPath_eq_integral_mul_of_hasDerivWithinAt
    {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) (t : ℝ≥0)
    (B : E → ℝ → ℝ) (hB_cont : ∀ j : E, ContinuousOn (B j) (Icc (0 : ℝ) (t : ℝ)))
    {Fr f' : ℝ → ℝ}
    (hF_deriv : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), HasDerivWithinAt Fr (f' r) (Ici 0) r)
    (hf_cont : ContinuousOn f' (Icc (0 : ℝ) (t : ℝ))) {u : ℝ≥0} (hut : u ≤ t) :
    riemannStieltjesBVIntegral (fun r ↦ B (J r.toNNReal) r) Fr 0 (u : ℝ) =
      ∫ r in (0 : ℝ)..(u : ℝ), B (J r.toNNReal) r * f' r := by
  obtain ⟨hFr_cont, hFr_bv⟩ := continuousOn_and_bv_of_hasDerivWithinAt_Ici le_rfl t.coe_nonneg
    hF_deriv hf_cont
  have hBf_cont (j : E) : ContinuousOn (fun r ↦ B j r * f' r) (Icc (0 : ℝ) (t : ℝ)) :=
    (hB_cont j).mul hf_cont
  have hconst_eq : ∀ (j : E) {a b : ℝ≥0}, a ≤ b → b ≤ u → (∀ s ∈ Ico a b, J s = j) →
      riemannStieltjesBVIntegral (fun r ↦ B (J r.toNNReal) r) Fr (a : ℝ) (b : ℝ) =
      ∫ r in (a : ℝ)..(b : ℝ), B (J r.toNNReal) r * f' r := by
    intro j a b hab hbu hJi
    have hab_r : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
    have hbt_r : (b : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (hbu.trans hut)
    have hsub := Icc_subset_Icc a.coe_nonneg hbt_r
    have hV_eq (V : StieltjesFunction ℝ) (hV : Continuous V) :
        (∫ r in Ioc (a : ℝ) (b : ℝ), B (J r.toNNReal) r ∂V.measure) =
        ∫ r in Ioc (a : ℝ) (b : ℝ), B j r ∂V.measure := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae_ne : ∀ᵐ r ∂V.measure, r ∉ ({(b : ℝ)} : Set ℝ) := by
        rw [ae_iff]; simpa [compl_compl] using stieltjes_measure_singleton_zero hV (b : ℝ)
      refine hae_ne.mono fun r hne hr ↦ ?_
      have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1.le
      rw [hJi r.toNNReal ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1.le,
        (Real.toNNReal_lt_iff_lt_coe hr0).mpr (lt_of_le_of_ne hr.2 hne)⟩]
    have h1 : riemannStieltjesBVIntegral (fun r ↦ B (J r.toNNReal) r) Fr (a : ℝ) (b : ℝ) =
        riemannStieltjesBVIntegral (B j) Fr (a : ℝ) (b : ℝ) := by
      rw [riemannStieltjesBVIntegral_eq_setIntegral_sub t.coe_nonneg hab_r a.coe_nonneg
            hbt_r hFr_cont hFr_bv,
          riemannStieltjesBVIntegral_eq_setIntegral_sub t.coe_nonneg hab_r a.coe_nonneg
            hbt_r hFr_cont hFr_bv]
      congr 1
      · exact hV_eq _ (continuous_jordanPosStieltjes t.coe_nonneg hFr_cont hFr_bv)
      · exact hV_eq _ (continuous_jordanNegStieltjes t.coe_nonneg hFr_cont hFr_bv)
    have h2 := riemannStieltjesBVIntegral_eq_integral_mul_of_hasDerivWithinAt
      a.coe_nonneg hab_r ((hB_cont j).mono hsub)
      (fun r hr ↦ hF_deriv r (hsub hr)) (hf_cont.mono hsub)
    have h3 : (∫ r in (a : ℝ)..(b : ℝ), B j r * f' r) =
        ∫ r in (a : ℝ)..(b : ℝ), B (J r.toNNReal) r * f' r := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hab_r]
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ r ∂volume, r ∉ ({(b : ℝ)} : Set ℝ))]
        with r hne hr
      have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1.le
      rw [hJi r.toNNReal ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1.le,
        (Real.toNNReal_lt_iff_lt_coe hr0).mpr (lt_of_le_of_ne hr.2 hne)⟩]
    rw [h1, h2, h3]
  have hind : ∀ (m : ℕ) (hm : m < jumpCount J u + 1),
      riemannStieltjesBVIntegral (fun r ↦ B (J r.toNNReal) r) Fr 0
        (jumpEpoch J u ⟨m, hm⟩ : ℝ) =
      ∫ r in (0 : ℝ)..(jumpEpoch J u ⟨m, hm⟩ : ℝ), B (J r.toNNReal) r * f' r := by
    intro m; induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin _) = 0 from rfl, jumpEpoch_zero]; simp
    | succ m ih =>
      intro hm; have hm' : m < jumpCount J u := Nat.lt_of_succ_lt_succ hm
      let k : Fin (jumpCount J u) := ⟨m, hm'⟩
      have hcast : (⟨m, Nat.lt_succ_of_lt hm'⟩ : Fin (jumpCount J u + 1)) = k.castSucc := rfl
      have hsucc : (⟨m + 1, hm⟩ : Fin (jumpCount J u + 1)) = k.succ := rfl
      rw [hsucc]
      have hprev := ih (Nat.lt_succ_of_lt hm'); rw [hcast] at hprev
      have hadj1 := riemannStieltjesBVIntegral_piecewise_jumpPath_add hJ t B hB_cont
        hFr_cont hFr_bv zero_le ((strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le)
        ((jumpEpoch_le hJ k.succ).trans hut)
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_piecewise_jumpPath_wz hJ t _ hBf_cont zero_le
          ((jumpEpoch_le hJ k.castSucc).trans hut))
        (intervalIntegrable_piecewise_jumpPath_wz hJ t _ hBf_cont
          ((strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le)
          ((jumpEpoch_le hJ k.succ).trans hut))
      have hstep := hconst_eq (J (jumpEpoch J u k.castSucc))
        (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le (jumpEpoch_le hJ k.succ)
        (fun s hs ↦ hJ.eq_on_Ico_jumpEpoch k hs)
      rw [NNReal.coe_zero] at hadj1 hadj2
      linarith [hprev, hadj1, hadj2, hstep]
  have h0 := hind (jumpCount J u) (Fin.last (jumpCount J u)).2
  have hlast_eq : (⟨jumpCount J u, (Fin.last (jumpCount J u)).2⟩ :
      Fin (jumpCount J u + 1)) = Fin.last (jumpCount J u) := rfl
  rw [hlast_eq] at h0
  have hadj1 := riemannStieltjesBVIntegral_piecewise_jumpPath_add hJ t B hB_cont
    hFr_cont hFr_bv zero_le (jumpEpoch_le hJ (Fin.last (jumpCount J u))) hut
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_piecewise_jumpPath_wz hJ t _ hBf_cont zero_le
      ((jumpEpoch_le hJ (Fin.last (jumpCount J u))).trans hut))
    (intervalIntegrable_piecewise_jumpPath_wz hJ t _ hBf_cont
      (jumpEpoch_le hJ (Fin.last (jumpCount J u))) hut)
  have hlast := hconst_eq (J (jumpEpoch J u (Fin.last (jumpCount J u))))
    (jumpEpoch_le hJ (Fin.last (jumpCount J u))) le_rfl
    (fun s hs ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hs.1, hs.2.le⟩)
  rw [NNReal.coe_zero] at hadj1 hadj2
  linarith [h0, hadj1, hadj2, hlast]

/-- **Section 4.1 Wong--Zakai Lamperti equation (Eq. (4.3)) for `C¹` drivers**:
if `F_lam` has continuous derivative on `[0, t]` and `X_lam` is a continuous solution of the
Wong--Zakai ODE on `[0, t]`, then `S^λ_u := lampertiH σ x₀ (J u) u (X_lam u)` satisfies
`S^λ_t = h_{J_0}(0, x₀) + ∫_0^t μ^*_{J_s}(s, S^λ_s) ds + (F^λ_t - F^λ_0) + ∑_{s ≤ t} Δ S^λ_s`. -/
theorem lampertiTransform_wongZakai_ode {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X_lam F_lam : ℝ≥0 → ℝ}
    (hX_cont : Continuous X_lam) (t : ℝ≥0) {f' : ℝ → ℝ}
    (hF_deriv : ∀ r ∈ Icc (0 : ℝ) (t : ℝ),
      HasDerivWithinAt (fun v : ℝ ↦ F_lam v.toNNReal) (f' r) (Ici 0) r)
    (hf_cont : ContinuousOn f' (Icc (0 : ℝ) (t : ℝ)))
    (hX_ode : ∀ u ≤ t, X_lam u = x₀ +
      ∫ r in (0 : ℝ)..(u : ℝ),
        ((μ (J r.toNNReal) r (X_lam r.toNNReal) -
          (1 / 2) * σ (J r.toNNReal) r (X_lam r.toNNReal) *
            partial2 (σ (J r.toNNReal)) r (X_lam r.toNNReal)) +
        σ (J r.toNNReal) r (X_lam r.toNNReal) * f' r)) :
    lampertiH σ x₀ (J t) (t : ℝ) (X_lam t) =
      lampertiH σ x₀ (J 0) 0 x₀ +
        (∫ r in (0 : ℝ)..(t : ℝ),
          lampertiDrift μ σ x₀ (J r.toNNReal) r
            (lampertiH σ x₀ (J r.toNNReal) r (X_lam r.toNNReal))) +
        (F_lam t - F_lam 0) +
        ∑ s ∈ jumpTimesFinset J t,
          (lampertiH σ x₀ (J s) (s : ℝ)
              (lampertiHInv σ x₀ (jumpLeftLimit J s) (s : ℝ)
                (Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_lam u)) s)) -
            Function.leftLim (fun u : ℝ≥0 ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_lam u)) s) := by
  let Fr (v : ℝ) : ℝ := F_lam v.toNNReal
  obtain ⟨hFr_cont, hFr_bv⟩ := continuousOn_and_bv_of_hasDerivWithinAt_Ici le_rfl t.coe_nonneg
    hF_deriv hf_cont
  have hXr_cont : Continuous (fun r : ℝ ↦ X_lam r.toNNReal) := hX_cont.comp continuous_real_toNNReal
  have hp_cont : Continuous (fun r : ℝ ↦ (r, X_lam r.toNNReal)) := continuous_id.prodMk hXr_cont
  let A_fn (j : E) (r : ℝ) : ℝ :=
    μ j r (X_lam r.toNNReal) -
      (1 / 2) * σ j r (X_lam r.toNNReal) * partial2 (σ j) r (X_lam r.toNNReal)
  let B_fn (j : E) (r : ℝ) : ℝ := σ j r (X_lam r.toNNReal)
  have hA_cont (j : E) : ContinuousOn (A_fn j) (Icc (0 : ℝ) (t : ℝ)) := by
    have hc := (h₁.mu_sub_half_sigma_partial2_c00 j).comp hp_cont.continuousOn
      (fun (_ : ℝ) (hr : _ ∈ Icc (0 : ℝ) (t : ℝ)) ↦ ⟨hr.1, trivial⟩)
    simpa only [A_fn, Function.comp_def, Function.uncurry_apply_pair, mul_assoc] using hc
  have hB_cont (j : E) : ContinuousOn (B_fn j) (Icc (0 : ℝ) (t : ℝ)) := by
    have hc := (h₁.sigma_c11 j).isC00HalfPlane.comp hp_cont.continuousOn
      (fun (_ : ℝ) (hr : _ ∈ Icc (0 : ℝ) (t : ℝ)) ↦ ⟨hr.1, trivial⟩)
    simpa only [B_fn, Function.comp_def, Function.uncurry_apply_pair] using hc
  have hBf_cont (j : E) : ContinuousOn (fun r ↦ B_fn j r * f' r) (Icc (0 : ℝ) (t : ℝ)) :=
    (hB_cont j).mul hf_cont
  have hbv_eq : ∀ u ≤ t,
      riemannStieltjesBVIntegral (fun r ↦ B_fn (J r.toNNReal) r) Fr 0 (u : ℝ) =
      ∫ r in (0 : ℝ)..(u : ℝ), B_fn (J r.toNNReal) r * f' r :=
    fun u hut ↦ riemannStieltjesBVIntegral_jumpPath_eq_integral_mul_of_hasDerivWithinAt
      hJ t B_fn hB_cont hF_deriv hf_cont hut
  refine lampertiTransform_wongZakai_bv h₁ h₂ x₀ hJ hX_cont t hFr_cont hFr_bv fun u hut ↦ ?_
  rw [hX_ode u hut, hbv_eq u hut]
  have hAi := intervalIntegrable_piecewise_jumpPath_wz hJ t A_fn hA_cont zero_le hut
  have hBi := intervalIntegrable_piecewise_jumpPath_wz hJ t _ hBf_cont zero_le hut
  rw [NNReal.coe_zero] at hAi hBi
  change x₀ + ∫ r in (0 : ℝ)..(u : ℝ), (A_fn (J r.toNNReal) r + B_fn (J r.toNNReal) r * f' r) = _
  rw [intervalIntegral.integral_add hAi hBi]
  ring

end WongZakaiLampertiODE

end Papers.arxiv_2101_03250
