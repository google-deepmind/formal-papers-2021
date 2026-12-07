module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Guadalupe Romero, Bowen Yi, "Immersion
   and invariance orbital stabilization of underactuated mechanical systems with collocated
   pre-feedback", arXiv:2109.06724 (v2), https://arxiv.org/abs/2109.06724. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2109_06724.ConservativePeriodicOrbits
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.EnergyDecayComparison
public import Papers.arxiv_2109_06724.ImmersionDesign
public import Papers.arxiv_2109_06724.MainOrbitalStabilization
public import Papers.arxiv_2109_06724.MultiplePotentialWells
public import Papers.arxiv_2109_06724.TargetPotentialWell

/-!
# Scalar Shaping Integral, Non-Isolated Orbit Continuum, and Unconditional `𝕊 × ℝ` Stabilization

This module completes three analytical components of Section 3 and the Appendix of Romero and Yi
(`arXiv:2109.06724v2`):

1. **Remark 1** (Section 3, lines 533–535): scalar quadrature existence and matching identity for
   `𝒦(x₁) = ∫₀^{x₁} (𝔰(τ) - m_{uu}(τ)) / m_{au}(τ) dτ` on open and closed intervals when
   `m_{au} ≠ 0` (**A2**).
2. **Continuum of non-isolated periodic orbits on `ℳ`** (Proposition 1, line 1333, and
   Proposition 2): every energy level `c ∈ (U(ξ₁*), min(U(a_min), U(b_min)))` generates a
   pairwise-disjoint lifted closed-loop periodic orbit `π ∘ X_c` on `ℳ` that is topologically
   non-isolated among periodic orbits of distinct energy levels.
3. **Unconditional `𝕊 × ℝ` (`AddCircle (2 * Real.pi) × ℝ`) Proposition 2** (line 388, **A2–A3**):
   when `dom = Set.univ` and the mechanical and shaping functions are `2π`-periodic in `x₁`,
   every closed-loop trajectory `x` (without any compact-domain hypothesis on `x₁(t) ∈ ℝ`)
   converges to `ℳ`, has uniformly bounded `(x₂, x₃, x₄)` in `ℝ³`, is compactly trapped on
   `AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ`, and approaches `design.circleManifold`.

## Main declarations

- `exists_shapingK_of_m_au_ne_zero`, `exists_shapingK_on_Icc_of_m_au_ne_zero`: scalar ODE
  existence and boundedness of `𝒦` under **A2** (Remark 1).
- `IIOrbitalDesign.continuum_nonisolated_periodic_orbits_on_manifold`: continuum, pairwise
  disjointness, and topological non-isolatedness of lifted closed-loop periodic orbits on `ℳ`.
- `circleConfigState`, `IIOrbitalDesign.circleManifold`,
  `IIOrbitalDesign.periodic_dK_of_periodic_K`,
  `IIOrbitalDesign.proposition2_circle_orbital_stabilization`: unconditional `𝕊 × ℝ` Proposition 2.
- `circleRotarySys`, `circleRotarySys_eulerLagrange_consistent`, `circleRotaryDesign`,
  `circleRotaryDesign_satisfies_unconditional_stabilization`: concrete `2π`-periodic
  Euler-Lagrange-consistent rotary instantiation satisfying **A1–A3** globally.
- `IIOrbitalDesign.no_convergence_to_particular_orbit`, `remark2_not_coordinate_invariant`:
  Section 3 **Remark 2** (no convergence to a single prescribed orbit; non-coordinate-invariance
  of **A1** and the Section 3 assumptions).

## Source correspondence

- Section 2 (line 388, `q ∈ 𝕊 × ℝ`), Section 3 (`\label{sec4}`, **A2–A3**, Remark 1 lines 533–535,
  Proposition 2 `\label{pro2}`, Remark 2 lines 876–879), and Appendix (Proposition 1 `\label{pro1}`,
  line 1333) of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology
open scoped Matrix

/-! ### 1. Remark 1: Scalar Integral Existence of Shaping Function `𝒦` -/

section ShapingExistence

/-- **Remark 1** (open-interval form, lines 533–535): if `0 ∈ (a, b)` and `s_fn, m_uu, m_au` are
continuous on `(a, b)` with `m_au(x) ≠ 0`, the scalar integral
`K_fn(x) = ∫₀^x (s_fn(τ) - m_uu(τ)) / m_au(τ) dτ` satisfies `K_fn(0) = 0`,
`K_fn'(x) = (s_fn(x) - m_uu(x)) / m_au(x)`, and `m_uu(x) + m_au(x) K_fn'(x) = s_fn(x)` on `(a, b)`.
-/
theorem exists_shapingK_of_m_au_ne_zero {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    {s_fn m_uu m_au : ℝ → ℝ} (hs : ContinuousOn s_fn (Set.Ioo a b))
    (hmu : ContinuousOn m_uu (Set.Ioo a b)) (hma : ContinuousOn m_au (Set.Ioo a b))
    (hma_ne : ∀ x ∈ Set.Ioo a b, m_au x ≠ 0) :
    let K_fn : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..x, (s_fn τ - m_uu τ) / m_au τ
    K_fn 0 = 0 ∧ ∀ x ∈ Set.Ioo a b,
      HasDerivAt K_fn ((s_fn x - m_uu x) / m_au x) x ∧
        m_uu x + m_au x * ((s_fn x - m_uu x) / m_au x) = s_fn x := by
  intro K_fn
  let g : ℝ → ℝ := fun τ ↦ (s_fn τ - m_uu τ) / m_au τ
  have hg_cont : ContinuousOn g (Set.Ioo a b) := (hs.sub hmu).div hma hma_ne
  refine ⟨intervalIntegral.integral_same, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Ioo a b := fun y hy ↦
      ⟨lt_of_lt_of_le (lt_min h0.1 hx.1) hy.1, lt_of_le_of_lt hy.2 (max_lt h0.2 hx.2)⟩
    exact intervalIntegral.integral_hasDerivAt_right (hg_cont.mono hsub).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg_cont x hx)
      ((hg_cont x hx).continuousAt (isOpen_Ioo.mem_nhds hx))
  · have hne := hma_ne x hx; field_simp [hne]; ring

/-- **Remark 1** (closed-interval form, lines 533–535): on a closed interval `[a, b]` (`a < b`)
containing `0`, continuity of `s_fn, m_uu, m_au` and `m_au ≠ 0` on `[a, b]` guarantee uniform
boundedness of `(s_fn - m_uu) / m_au` on `[a, b]`, within-interval differentiability of `K_fn` at
every point of `[a, b]`, and full differentiability on `(a, b)`. -/
theorem exists_shapingK_on_Icc_of_m_au_ne_zero {a b : ℝ} (hab : a < b)
    (h0 : (0 : ℝ) ∈ Set.Icc a b) {s_fn m_uu m_au : ℝ → ℝ}
    (hs : ContinuousOn s_fn (Set.Icc a b)) (hmu : ContinuousOn m_uu (Set.Icc a b))
    (hma : ContinuousOn m_au (Set.Icc a b)) (hma_ne : ∀ x ∈ Set.Icc a b, m_au x ≠ 0) :
    let K_fn : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..x, (s_fn τ - m_uu τ) / m_au τ
    K_fn 0 = 0 ∧
      (∃ M : ℝ, ∀ x ∈ Set.Icc a b, |(s_fn x - m_uu x) / m_au x| ≤ M) ∧
      (∀ x ∈ Set.Icc a b,
        HasDerivWithinAt K_fn ((s_fn x - m_uu x) / m_au x) (Set.Icc a b) x ∧
          m_uu x + m_au x * ((s_fn x - m_uu x) / m_au x) = s_fn x) ∧
      (∀ x ∈ Set.Ioo a b, HasDerivAt K_fn ((s_fn x - m_uu x) / m_au x) x) := by
  intro K_fn
  let g : ℝ → ℝ := fun τ ↦ (s_fn τ - m_uu τ) / m_au τ
  have hg_cont : ContinuousOn g (Set.Icc a b) := (hs.sub hmu).div hma hma_ne
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg_cont.abs).bddAbove
  let clamp : ℝ → ℝ := fun τ ↦ max a (min b τ)
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Set.Icc a b := fun τ ↦
    ⟨le_max_left a _, max_le hab.le (min_le_left b τ)⟩
  have hclamp_eq : ∀ τ ∈ Set.Icc a b, clamp τ = τ := fun τ hτ ↦ by
    dsimp [clamp]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let g_ext : ℝ → ℝ := fun τ ↦ g (clamp τ)
  have hg_ext_cont : Continuous g_ext :=
    hg_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  let F_ext : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..x, g_ext τ
  have hF_deriv : ∀ x : ℝ, HasDerivAt F_ext (g_ext x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable 0 x)
      (hg_ext_cont.stronglyMeasurableAtFilter _ _) hg_ext_cont.continuousAt
  have hFK : ∀ x ∈ Set.Icc a b, F_ext x = K_fn x := fun x hx ↦ by
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Icc a b := fun y hy ↦
      ⟨le_trans (le_min h0.1 hx.1) hy.1, le_trans hy.2 (max_le h0.2 hx.2)⟩
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      dsimp [g_ext]; rw [hclamp_eq τ (hsub hτ)]
  have hwithin : ∀ x ∈ Set.Icc a b, HasDerivWithinAt K_fn (g x) (Set.Icc a b) x := fun x hx ↦ by
    have hd := (hF_deriv x).hasDerivWithinAt (s := Set.Icc a b)
    dsimp [g_ext] at hd
    rw [hclamp_eq x hx] at hd
    exact hd.congr (fun y hy ↦ (hFK y hy).symm) (hFK x hx).symm
  refine ⟨intervalIntegral.integral_same, ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩,
    fun x hx ↦ ⟨hwithin x hx, by have hne := hma_ne x hx; field_simp [hne]; ring⟩,
    fun x hx ↦ (hwithin x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)⟩

end ShapingExistence

/-! ### 2. Continuum and Non-Isolatedness of Closed-Loop Periodic Orbits on `ℳ` -/

namespace IIOrbitalDesign

section OrbitContinuum

variable {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)

/-- Continuum, pairwise disjointness, and topological non-isolatedness of lifted closed-loop
periodic orbits on `ℳ = {y | φ(y) = 0}` parameterized by energy
`c ∈ (U(ξ₁*), min(U(a_min), U(b_min)))` (Proposition 1, line 1333, and Proposition 2). -/
theorem continuum_nonisolated_periodic_orbits_on_manifold (γ₁ γ₂ : ℝ) :
    let c_min := design.U_fn design.ξ₁_star
    let c_max := min (design.U_fn design.a_min) (design.U_fn design.b_min)
    c_min < c_max ∧
      ∃ (X : ℝ → ℝ → StateVec 2) (T : ℝ → ℝ),
        (∀ c ∈ Set.Ioo c_min c_max,
          IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂)
            (design.immersionMap ∘ X c) (T c) ∧
          (∀ t : ℝ, X c t 0 ∈ Set.Ioo design.a_min design.b_min) ∧
          (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X c) t) = 0) ∧
          (∀ t : ℝ, design.targetHamiltonian (X c t) = c)) ∧
        (∀ c₁ ∈ Set.Ioo c_min c_max, ∀ c₂ ∈ Set.Ioo c_min c_max, c₁ ≠ c₂ →
          Disjoint (Set.range (design.immersionMap ∘ X c₁))
            (Set.range (design.immersionMap ∘ X c₂))) ∧
        (∀ c ∈ Set.Ioo c_min c_max, ∀ t : ℝ, ∀ ε > 0,
          ∃ c' ∈ Set.Ioo c_min c_max, c' ≠ c ∧
            ∃ s : ℝ,
              dist ((design.immersionMap ∘ X c') s) ((design.immersionMap ∘ X c) t) < ε) := by
  classical
  dsimp only
  set c_min := design.U_fn design.ξ₁_star
  set c_max := min (design.U_fn design.a_min) (design.U_fn design.b_min)
  have hbar : c_min < c_max := by
    simpa only [c_min, c_max, IIOrbitalDesign.canonicalWell_a_min,
      IIOrbitalDesign.canonicalWell_b_min, IIOrbitalDesign.canonicalWell_ξ₁_star] using
      design.canonicalWell.strictAnti_strictMono.2.2.1
  have hex : ∀ c : {c : ℝ // c ∈ Set.Ioo c_min c_max},
      ∃ (Xc : ℝ → StateVec 2) (Tc : ℝ),
        IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂)
          (design.immersionMap ∘ Xc) Tc ∧
        (∀ t : ℝ, Xc t 0 ∈ Set.Ioo design.a_min design.b_min) ∧
        (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ Xc) t) = 0) ∧
        (∀ t : ℝ, design.targetHamiltonian (Xc t) = c.1) ∧
        (∀ ξ₀ : StateVec 2, ξ₀ 0 ∈ Set.Icc design.a_min design.b_min →
          design.targetHamiltonian ξ₀ = c.1 → ∃ s : ℝ, Xc s = ξ₀) := fun ⟨c, hc⟩ ↦ by
    obtain ⟨Xc, Tc, hX_per, hX_Ioo, _, _, hX_H, hthrough⟩ :=
      conservative_1dof_periodic_orbit_at_level
        (m := design.m_fn) (U := design.U_fn) (rho := design.rho) (beta := design.beta)
        design.dom_open design.Icc_sub_dom design.a_min_lt design.lt_b_min design.m_pos
        (fun x hx ↦ by rw [design.beta_def]; exact design.hasDerivAt_m x hx)
        (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact design.hasDerivAt_U x hx)
        (by rw [show design.rho = _ by ext x₁; exact design.rho_def x₁]; exact design.contDiff_rho)
        (by rw [show design.beta = _ by ext x₁; exact design.beta_def x₁]
            exact design.contDiff_beta)
        (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact design.U_deriv_neg_left x hx)
        (fun x hx ↦ by rw [design.rho_def, neg_neg]; exact design.U_deriv_pos_right x hx) hc
    rw [← design.targetVectorField_eq_conservativeTargetVF] at hX_per
    obtain ⟨hlift, hman⟩ := design.lift_target_periodic_orbit γ₁ γ₂
      (fun t ↦ design.Icc_sub_dom ⟨(hX_Ioo t).1.le, (hX_Ioo t).2.le⟩) hX_per
    refine ⟨Xc, Tc, hlift, hX_Ioo, hman, fun t ↦ ?_, fun ξ₀ hξ₀ hH₀ ↦ ?_⟩
    · rw [design.targetHamiltonian_eq_val]; exact hX_H t
    · rw [design.targetHamiltonian_eq_val] at hH₀
      obtain ⟨s, _, hs⟩ := hthrough ξ₀ hξ₀ hH₀
      exact ⟨s, hs⟩
  choose X_sub T_sub hXT_sub using hex
  let X : ℝ → ℝ → StateVec 2 := fun c ↦
    if hc : c ∈ Set.Ioo c_min c_max then X_sub ⟨c, hc⟩ else fun _ ↦ 0
  let T : ℝ → ℝ := fun c ↦ if hc : c ∈ Set.Ioo c_min c_max then T_sub ⟨c, hc⟩ else 1
  have hX_prop : ∀ {c : ℝ} (hc : c ∈ Set.Ioo c_min c_max),
      IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂)
        (design.immersionMap ∘ X c) (T c) ∧
      (∀ t : ℝ, X c t 0 ∈ Set.Ioo design.a_min design.b_min) ∧
      (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X c) t) = 0) ∧
      (∀ t : ℝ, design.targetHamiltonian (X c t) = c) ∧
      (∀ ξ₀ : StateVec 2, ξ₀ 0 ∈ Set.Icc design.a_min design.b_min →
        design.targetHamiltonian ξ₀ = c → ∃ s : ℝ, X c s = ξ₀) := by
    intro c hc
    simpa only [X, T, dite_eq_left_of_eq_true (eq_true hc)] using hXT_sub ⟨c, hc⟩
  refine ⟨hbar, X, T, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨h1, h2, h3, h4, _⟩ := hX_prop hc
    exact ⟨h1, h2, h3, h4⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, heq⟩
    have hξ : X c₁ t₁ = X c₂ t₂ := design.immersionMap_injective heq.symm
    have hH₁ := (hX_prop hc₁).2.2.2.1 t₁
    have hH₂ := (hX_prop hc₂).2.2.2.1 t₂
    exact hne (hH₁.symm.trans ((congrArg design.targetHamiltonian hξ).trans hH₂))
  · intro c hc t ε hε
    set ξ := X c t
    set q := ξ 0
    set v := ξ 1
    have hq_Ioo : q ∈ Set.Ioo design.a_min design.b_min := (hX_prop hc).2.1 t
    have hq_Icc : q ∈ Set.Icc design.a_min design.b_min := ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩
    have hm_pos : 0 < design.m_fn q := design.m_pos q (design.Icc_sub_dom hq_Icc)
    have hHc : design.targetHamiltonian ξ = c := (hX_prop hc).2.2.2.1 t
    let M_E : ℝ := (1 / 2) * design.m_fn q * (2 * |v| + 1) + 1
    let M_D : ℝ := 1 + |design.dK_fn q|
    have hME_pos : 0 < M_E := by dsimp [M_E]; positivity
    have hMD_pos : 0 < M_D := by dsimp [M_D]; positivity
    let δ : ℝ := min 1 (min ((c_max - c) / (2 * M_E)) (ε / (2 * M_D)))
    have hδ_pos : 0 < δ :=
      lt_min zero_lt_one (lt_min (div_pos (sub_pos.mpr hc.2) (by positivity))
        (div_pos hε (by positivity)))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_leE : δ ≤ (c_max - c) / (2 * M_E) := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_leD : δ ≤ ε / (2 * M_D) := (min_le_right _ _).trans (min_le_right _ _)
    let v_δ : ℝ := if 0 ≤ v then v + δ else v - δ
    let ξ_δ : StateVec 2 := statePt2 q v_δ
    have hv_abs : |v_δ - v| = δ := by
      by_cases hv : 0 ≤ v
      · simp [v_δ, hv, abs_of_pos hδ_pos]
      · simp [v_δ, hv, abs_of_pos hδ_pos]
    have hv_sq : v_δ ^ 2 - v ^ 2 = 2 * |v| * δ + δ ^ 2 := by
      by_cases hv : 0 ≤ v
      · simp [v_δ, hv, abs_of_nonneg hv]; ring
      · have hv' : v < 0 := lt_of_not_ge hv
        simp [v_δ, hv, abs_of_neg hv']; ring
    set c' := design.targetHamiltonian ξ_δ
    have hc'_diff : c' - c = (1 / 2) * design.m_fn q * (2 * |v| * δ + δ ^ 2) := by
      calc c' - c = design.targetHamiltonian ξ_δ - design.targetHamiltonian ξ := by rw [hHc]
        _ = (1 / 2) * design.m_fn q * (v_δ ^ 2 - v ^ 2) := by
            rw [design.targetHamiltonian_def, design.targetHamiltonian_def]
            simp only [ξ_δ, statePt2_apply_0, statePt2_apply_1, q, v]; ring
        _ = (1 / 2) * design.m_fn q * (2 * |v| * δ + δ ^ 2) := by rw [hv_sq]
    have hc_lt_c' : c < c' := by
      have : 0 < 2 * |v| * δ + δ ^ 2 := by positivity
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hm_pos) this]
    have hc'_lt_max : c' < c_max := by
      have h1 : 2 * |v| * δ + δ ^ 2 ≤ (2 * |v| + 1) * δ := by nlinarith
      have h2 : c' - c < M_E * δ := by
        rw [hc'_diff]; dsimp [M_E]; nlinarith
      have h3 : M_E * δ ≤ (c_max - c) / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * M_E)).mp hδ_leE
        linarith
      linarith [hc.2]
    have hc'_mem : c' ∈ Set.Ioo c_min c_max := ⟨hc.1.trans hc_lt_c', hc'_lt_max⟩
    obtain ⟨s, hs⟩ := (hX_prop hc'_mem).2.2.2.2 ξ_δ (by simp [ξ_δ, hq_Icc]) rfl
    refine ⟨c', hc'_mem, hc_lt_c'.ne', s, ?_⟩
    simp only [Function.comp_apply, hs]
    rw [dist_eq_norm]
    have hnorm := norm_stateVec4_le (design.immersionMap ξ_δ - design.immersionMap ξ)
    have h0 : (design.immersionMap ξ_δ - design.immersionMap ξ) 0 = 0 := by simp [ξ_δ, q]
    have h1 : (design.immersionMap ξ_δ - design.immersionMap ξ) 1 = 0 := by simp [ξ_δ, q]
    have h2 : |(design.immersionMap ξ_δ - design.immersionMap ξ) 2| = δ := by
      simpa [ξ_δ, v] using hv_abs
    have h3 : |(design.immersionMap ξ_δ - design.immersionMap ξ) 3| = |design.dK_fn q| * δ := by
      have heq : (design.immersionMap ξ_δ - design.immersionMap ξ) 3 =
          design.dK_fn q * (v_δ - v) := by simp [ξ_δ, q, v]; ring
      rw [heq, abs_mul, hv_abs]
    have hle_MD : ‖design.immersionMap ξ_δ - design.immersionMap ξ‖ ≤ M_D * δ := by
      rw [h0, h1, abs_zero, h2, h3] at hnorm
      dsimp [M_D]; linarith
    have hMD_lt : M_D * δ ≤ ε / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * M_D)).mp hδ_leD
      linarith
    linarith

end OrbitContinuum

end IIOrbitalDesign

/-! ### 3. Unconditional `𝕊 × ℝ` (`AddCircle (2 * Real.pi) × ℝ`) Proposition 2 -/

section CircleStabilization

/-- Projection of a 4D state `(x₁, x₂, x₃, x₄) ∈ ℝ⁴` onto the cylindrical phase space
`𝕊 × ℝ × ℝ × ℝ = AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ` for mechanical systems with `q ∈ 𝕊 × ℝ`. -/
noncomputable def circleConfigState (y : StateVec 4) :
    AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ :=
  ((y 0 : AddCircle (2 * Real.pi)), y 1, y 2, y 3)

theorem circleConfigState_def (y : StateVec 4) :
    circleConfigState y = ((y 0 : AddCircle (2 * Real.pi)), y 1, y 2, y 3) := by rfl

@[simp]
theorem circleConfigState_fst (y : StateVec 4) :
    (circleConfigState y).1 = (y 0 : AddCircle (2 * Real.pi)) := by rfl

@[simp]
theorem circleConfigState_snd (y : StateVec 4) :
    (circleConfigState y).2 = (y 1, y 2, y 3) := by rfl

/-- Continuity of the cylindrical phase-space projection `circleConfigState`. -/
theorem continuous_circleConfigState : Continuous circleConfigState := by
  have hp : ∀ i : Fin 4, Continuous (fun y : StateVec 4 ↦ y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (QuotientAddGroup.continuous_mk.comp (hp 0)).prodMk
    ((hp 1).prodMk ((hp 2).prodMk (hp 3)))

/-- Immersed target manifold `ℳ_𝕊 ⊆ AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ` in cylindrical
coordinates `((ξ₁ mod 2π), 𝒦(ξ₁), ξ₂, 𝒦'(ξ₁) ξ₂)`. -/
def IIOrbitalDesign.circleManifold {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) : Set (AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ) :=
  {p | ∃ ξ₁ ξ₂ : ℝ,
    p = ((ξ₁ : AddCircle (2 * Real.pi)), design.K_fn ξ₁, ξ₂, design.dK_fn ξ₁ * ξ₂)}

theorem IIOrbitalDesign.circleManifold_def {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) :
    design.circleManifold = {p | ∃ ξ₁ ξ₂ : ℝ,
      p = ((ξ₁ : AddCircle (2 * Real.pi)), design.K_fn ξ₁, ξ₂, design.dK_fn ξ₁ * ξ₂)} := by rfl

@[simp]
theorem IIOrbitalDesign.mem_circleManifold_iff {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) (p : AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ) :
    p ∈ design.circleManifold ↔
      ∃ ξ₁ ξ₂ : ℝ,
        p = ((ξ₁ : AddCircle (2 * Real.pi)), design.K_fn ξ₁, ξ₂, design.dK_fn ξ₁ * ξ₂) :=
  Iff.rfl

namespace IIOrbitalDesign

variable {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)

/-- Differentiating a `2π`-periodic shaping function `K_fn` on `dom = Set.univ` yields a
`2π`-periodic derivative `dK_fn`. -/
theorem periodic_dK_of_periodic_K (hdom_univ : design.dom = Set.univ)
    (hper_K : Function.Periodic design.K_fn (2 * Real.pi)) :
    Function.Periodic design.dK_fn (2 * Real.pi) := by
  intro x₁
  have hadd : HasDerivAt (fun u : ℝ ↦ u + 2 * Real.pi) 1 x₁ := by
    simpa using (hasDerivAt_id x₁).add_const (2 * Real.pi)
  have h1 : HasDerivAt (fun u ↦ design.K_fn (u + 2 * Real.pi))
      (design.dK_fn (x₁ + 2 * Real.pi)) x₁ := by
    have hc := (design.hasDerivAt_K (x₁ + 2 * Real.pi) (by rw [hdom_univ]; trivial)).comp x₁ hadd
    rw [mul_one] at hc
    exact hc
  rw [show (fun u ↦ design.K_fn (u + 2 * Real.pi)) = design.K_fn from funext hper_K] at h1
  exact h1.unique (design.hasDerivAt_K x₁ (by rw [hdom_univ]; trivial))

private lemma liftIco_periodic_coe_eq {p : ℝ} [Fact (0 < p)] {g : ℝ → ℝ}
    (hper : Function.Periodic g p) (r : ℝ) :
    AddCircle.liftIco p 0 g (r : AddCircle p) = g r := by
  obtain ⟨b, hb_mem, hb_eq⟩ := AddCircle.eq_coe_Ico (p := p) (r : AddCircle p)
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff p).mp
    (by rw [AddCircle.coe_sub, hb_eq, sub_self] : ((r - b : ℝ) : AddCircle p) = 0)
  rw [← hb_eq, AddCircle.liftIco_zero_coe_apply (f := g) hb_mem,
    show r = b + k • p by linarith, zsmul_eq_mul]
  exact (hper.int_mul k b).symm

/-- **Unconditional `𝕊 × ℝ` Proposition 2** (`q ∈ 𝕊 × ℝ`, line 388, and **A2–A3**): when
`dom = Set.univ` and the mechanical and shaping functions are `2π`-periodic in `x₁`, **every**
closed-loop trajectory `x` (`IsTrajectoryOf`, with no `x₁(t) ∈ K_dom` hypothesis) converges to
`ℳ`, has uniformly bounded `(x₂, x₃, x₄)`, stays in a compact subset of
`AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ`, and has nonempty compact cylindrical `ω`-limit set inside
`design.circleManifold` with `infDist(circleConfigState(x(t)), circleManifold) → 0`. -/
theorem proposition2_circle_orbital_stabilization {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hdom_univ : design.dom = Set.univ)
    (hper_m : Function.Periodic design.m_fn (2 * Real.pi))
    (hper_s : Function.Periodic design.s_fn (2 * Real.pi))
    (hper_cbar : Function.Periodic sys.c_bar_u (2 * Real.pi))
    (hper_mau : Function.Periodic sys.m_au (2 * Real.pi))
    (hper_K : Function.Periodic design.K_fn (2 * Real.pi))
    (hper_gradA : ∀ x₁ y : ℝ, design.gradA_gradU_V (x₁ + 2 * Real.pi) y = design.gradA_gradU_V x₁ y)
    {x : ℝ → StateVec 4} (hx : IsTrajectoryOf (design.closedLoopField γ₁ γ₂) x) :
    Tendsto (fun t ↦ design.manifoldMap (x t)) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ t ≥ 0, |x t 1| ≤ B ∧ |x t 2| ≤ B ∧ |x t 3| ≤ B) ∧
      (∃ K : Set (AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ),
        IsCompact K ∧ ∀ t ≥ 0, circleConfigState (x t) ∈ K) ∧
      ((ODE.omegaLimitSet (circleConfigState ∘ x)).Nonempty ∧
        IsCompact (ODE.omegaLimitSet (circleConfigState ∘ x)) ∧
        ODE.omegaLimitSet (circleConfigState ∘ x) ⊆ design.circleManifold ∧
        Tendsto (fun t ↦ Metric.infDist (circleConfigState (x t)) design.circleManifold)
          atTop (𝓝 0)) := by
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hfact : Fact (0 < 2 * Real.pi) := ⟨hpi2⟩
  have hx_deriv : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t :=
    (isTrajectoryOf_iff _ _).mp hx
  have hper_dK : Function.Periodic design.dK_fn (2 * Real.pi) :=
    design.periodic_dK_of_periodic_K hdom_univ hper_K
  obtain ⟨hφ_lim, B_v, hBv, _⟩ := design.proposition2_of_periodic_domain hγ₁ hγ₂ hdom_univ
    hper_m hper_s hper_cbar hper_mau hper_dK
    (fun x₁ y ↦ by rw [hper_K x₁, hper_gradA]) hx_deriv
  have hK_cont : Continuous design.K_fn := continuous_iff_continuousAt.mpr fun u ↦
    (design.hasDerivAt_K u (by rw [hdom_univ]; trivial)).continuousAt
  have hdK_cont : Continuous design.dK_fn := continuous_iff_continuousAt.mpr fun u ↦
    (design.hasDerivAt_dK u (by rw [hdom_univ]; trivial)).continuousAt
  let K_circ : AddCircle (2 * Real.pi) → ℝ := AddCircle.liftIco (2 * Real.pi) 0 design.K_fn
  let dK_circ : AddCircle (2 * Real.pi) → ℝ := AddCircle.liftIco (2 * Real.pi) 0 design.dK_fn
  have hKc_cont : Continuous K_circ :=
    AddCircle.liftIco_zero_continuous (by simpa using (hper_K 0).symm) hK_cont.continuousOn
  have hdKc_cont : Continuous dK_circ :=
    AddCircle.liftIco_zero_continuous (by simpa using (hper_dK 0).symm) hdK_cont.continuousOn
  obtain ⟨M_K, hM_K⟩ :=
    ((isCompact_univ : IsCompact (Set.univ : Set (AddCircle (2 * Real.pi)))).image
      hKc_cont.abs).bddAbove
  have hK_bd : ∀ u : ℝ, |design.K_fn u| ≤ M_K := fun u ↦ by
    rw [← liftIco_periodic_coe_eq hper_K u]
    exact hM_K ⟨(u : AddCircle (2 * Real.pi)), trivial, rfl⟩
  set Z₀ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
    ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2))
  have hz1_bd : ∀ t ≥ 0, |design.manifoldMap (x t) 0| ≤ Z₀ := fun t ht ↦ by
    have hz_dyn : ∀ s ∈ Set.Icc 0 t,
        HasDerivAt (fun r ↦ design.manifoldMap (x r) 0) (design.manifoldMap (x s) 1) s ∧
        HasDerivAt (fun r ↦ design.manifoldMap (x r) 1)
          (-γ₁ * design.manifoldMap (x s) 0 - γ₂ * design.manifoldMap (x s) 1) s :=
      fun s hs ↦ design.closedLoop_z_dynamics γ₁ γ₂ (by rw [hdom_univ]; trivial)
        (hx_deriv s hs.1)
    have hsq := damped_oscillator_exp_decay_Icc hγ₁ hγ₂
      (fun s hs ↦ (hz_dyn s hs).1) (fun s hs ↦ (hz_dyn s hs).2) t ⟨ht, le_rfl⟩
    have hCz := dampedOscillatorBoundC_pos hγ₁ γ₂
    have hlam := dampedOscillatorDecayRate_pos hγ₁ hγ₂
    have hexp : Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : (design.manifoldMap (x t) 0) ^ 2 ≤ Z₀ ^ 2 := by
      calc (design.manifoldMap (x t) 0) ^ 2
          ≤ (design.manifoldMap (x t) 0) ^ 2 + (design.manifoldMap (x t) 1) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ _ := hsq
        _ ≤ dampedOscillatorBoundC γ₁ γ₂ *
              ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = Z₀ ^ 2 := by rw [Real.sq_sqrt (by positivity), mul_one]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (Real.sqrt_nonneg _))
  set B := max (M_K + Z₀) B_v
  have hB_all : ∀ t ≥ 0, |x t 1| ≤ B ∧ |x t 2| ≤ B ∧ |x t 3| ≤ B := fun t ht ↦ by
    have hx1_eq : x t 1 = design.K_fn (x t 0) + design.manifoldMap (x t) 0 := by simp
    have hx1_le : |x t 1| ≤ M_K + Z₀ :=
      hx1_eq ▸ (abs_add_le _ _).trans (add_le_add (hK_bd (x t 0)) (hz1_bd t ht))
    exact ⟨hx1_le.trans (le_max_left _ _), (hBv t ht).1.trans (le_max_right _ _),
      (hBv t ht).2.trans (le_max_right _ _)⟩
  let K : Set (AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ) :=
    Set.univ ×ˢ Set.Icc (-B) B ×ˢ Set.Icc (-B) B ×ˢ Set.Icc (-B) B
  have hK_comp : IsCompact K :=
    isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hxK : ∀ t ≥ 0, circleConfigState (x t) ∈ K := fun t ht ↦
    ⟨trivial, abs_le.mp (hB_all t ht).1, abs_le.mp (hB_all t ht).2.1,
      abs_le.mp (hB_all t ht).2.2⟩
  have hcl_comp : IsCompact (closure ((circleConfigState ∘ x) '' Set.Ici 0)) :=
    hK_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hxK t ht) hK_comp.isClosed)
  have hne : (ODE.omegaLimitSet (circleConfigState ∘ x)).Nonempty :=
    ODE.nonempty_omegaLimitSet_of_isCompact_closure hcl_comp
  have hcomp_om : IsCompact (ODE.omegaLimitSet (circleConfigState ∘ x)) :=
    ODE.isCompact_omegaLimitSet_of_isCompact_closure hcl_comp
  let φ_circ : AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ → StateVec 2 :=
    fun p ↦ statePt2 (p.2.1 - K_circ p.1) (p.2.2.2 - dK_circ p.1 * p.2.2.1)
  have hφc_cont : Continuous φ_circ := by
    have hc0 : Continuous (fun p : AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ ↦ p.2.1 - K_circ p.1) :=
      (continuous_fst.comp continuous_snd).sub (hKc_cont.comp continuous_fst)
    have hc1 : Continuous
        (fun p : AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ ↦ p.2.2.2 - dK_circ p.1 * p.2.2.1) :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        ((hdKc_cont.comp continuous_fst).mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have hrew : φ_circ = fun p ↦ (p.2.1 - K_circ p.1) • statePt2 1 0 +
        (p.2.2.2 - dK_circ p.1 * p.2.2.1) • statePt2 0 1 := by
      ext p i; fin_cases i <;> simp [φ_circ]
    rw [hrew]
    exact (hc0.smul continuous_const).add (hc1.smul continuous_const)
  have hφc_eq : ∀ y : StateVec 4, φ_circ (circleConfigState y) = design.manifoldMap y := by
    intro y; ext i; fin_cases i
    · simp [φ_circ, K_circ, liftIco_periodic_coe_eq hper_K]
    · simp [φ_circ, dK_circ, liftIco_periodic_coe_eq hper_dK]
  have hsub_om : ODE.omegaLimitSet (circleConfigState ∘ x) ⊆ design.circleManifold := by
    intro p hp
    obtain ⟨tseq, _, htseq_top, htseq_lim⟩ :=
      (ODE.mem_omegaLimitSet_iff_exists_seq_ge (γ := circleConfigState ∘ x) (x := p) 0).mp hp
    have hφp_lim1 : Tendsto (fun k ↦ φ_circ ((circleConfigState ∘ x) (tseq k))) atTop
        (𝓝 (φ_circ p)) := (hφc_cont.tendsto p).comp htseq_lim
    have hφp_lim2 : Tendsto (fun k ↦ φ_circ ((circleConfigState ∘ x) (tseq k))) atTop (𝓝 0) :=
      (hφ_lim.comp htseq_top).congr fun k ↦ (hφc_eq (x (tseq k))).symm
    have hφp0 : φ_circ p = 0 := tendsto_nhds_unique hφp_lim1 hφp_lim2
    have hp0 : p.2.1 - K_circ p.1 = 0 := by
      simpa [φ_circ] using congrArg (fun z : StateVec 2 ↦ z 0) hφp0
    have hp1 : p.2.2.2 - dK_circ p.1 * p.2.2.1 = 0 := by
      simpa [φ_circ] using congrArg (fun z : StateVec 2 ↦ z 1) hφp0
    rcases p with ⟨θ, y₁, y₂, y₃⟩
    obtain ⟨ξ₁, hξ₁⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨ξ₁, y₂, ?_⟩
    have hKξ : K_circ θ = design.K_fn ξ₁ := by
      rw [← hξ₁]; exact liftIco_periodic_coe_eq hper_K ξ₁
    have hdKξ : dK_circ θ = design.dK_fn ξ₁ := by
      rw [← hξ₁]; exact liftIco_periodic_coe_eq hper_dK ξ₁
    simp only at hp0 hp1
    have hy1 : design.K_fn ξ₁ = y₁ := by rw [← hKξ]; linarith
    have hy3 : design.dK_fn ξ₁ * y₂ = y₃ := by rw [← hdKξ]; linarith
    simp only [hξ₁, hy1, hy3]
  have hinf_om :
      Tendsto (fun t ↦ Metric.infDist (circleConfigState (x t))
        (ODE.omegaLimitSet (circleConfigState ∘ x))) atTop (𝓝 0) :=
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcl_comp
  have hinf_man :
      Tendsto (fun t ↦ Metric.infDist (circleConfigState (x t)) design.circleManifold)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinf_om
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
      (Eventually.of_forall fun t ↦ Metric.infDist_le_infDist_of_subset hsub_om hne)
  exact ⟨hφ_lim, ⟨B, hB_all⟩, ⟨K, hK_comp, hxK⟩, hne, hcomp_om, hsub_om, hinf_man⟩

end IIOrbitalDesign

/-! ### 4. Concrete `2π`-Periodic Non-Separable Euler-Lagrange Rotary Instantiation -/

/-- Genuine `2π`-periodic Euler-Lagrange 2-DOF rotary system (`q ∈ 𝕊 × ℝ`) with inertia
`M(q_u) = [[4 - 2 cos q_u, 1], [1, 2]]`, Christoffel Coriolis coefficients `c_a(q_u) = ½ m'_{uu} =
sin q_u` and `c̄_u = c_{act,uu} = c_p = c_s = 0`, and non-separable potential
`V_u(q_u, q_a) = -4 cos q_u + ½ cos² q_u + ½ (q_a - sin q_u)²`. -/
noncomputable def circleRotarySys : Underactuated2DOFSystem :=
  { m_uu := fun q_u ↦ 4 - 2 * Real.cos q_u
    m_au := fun _ ↦ 1
    m_aa := fun _ ↦ 2
    c_a := fun q_u ↦ Real.sin q_u
    c_bar_u := fun _ ↦ 0
    c_act_uu := fun _ ↦ 0
    c_p := fun _ ↦ 0
    c_s := fun _ ↦ 0
    V_u := fun q_u q_a ↦
      -4 * Real.cos q_u + (1 / 2) * (Real.cos q_u) ^ 2 + (1 / 2) * (q_a - Real.sin q_u) ^ 2
    gradU_V := fun q_u q_a ↦
      (4 - Real.cos q_u) * Real.sin q_u - (q_a - Real.sin q_u) * Real.cos q_u
    gradA_V := fun q_u q_a ↦ q_a - Real.sin q_u
    m_uu_pos := fun q_u ↦ by linarith [Real.cos_le_one q_u]
    m_aa_pos := fun _ ↦ by norm_num
    det_inertia_pos := fun q_u ↦ by linarith [Real.cos_le_one q_u]
    hasDerivAt_V_u := fun q_u q_a ↦ by
      have hcos : HasDerivAt (fun u ↦ -4 * Real.cos u) (4 * Real.sin q_u) q_u := by
        convert (Real.hasDerivAt_cos q_u).const_mul (-4) using 1; ring
      have hcos2 : HasDerivAt (fun u ↦ (1 / 2) * (Real.cos u) ^ 2)
          (-(Real.cos q_u * Real.sin q_u)) q_u := by
        have hsq := (Real.hasDerivAt_cos q_u).fun_mul (Real.hasDerivAt_cos q_u)
        convert hsq.const_mul (1 / 2 : ℝ) using 1
        · ext u; ring
        · ring
      have hdiff : HasDerivAt (fun u ↦ q_a - Real.sin u) (-Real.cos q_u) q_u :=
        (Real.hasDerivAt_sin q_u).const_sub q_a
      have hpen : HasDerivAt (fun u ↦ (1 / 2) * (q_a - Real.sin u) ^ 2)
          (-(q_a - Real.sin q_u) * Real.cos q_u) q_u := by
        convert (hdiff.fun_mul hdiff).const_mul (1 / 2 : ℝ) using 1
        · ext u; ring
        · ring
      convert (hcos.fun_add hcos2).fun_add hpen using 1
      ring
    hasDerivAt_V_a := fun q_u q_a ↦ by
      have hdiff : HasDerivAt (fun a ↦ a - Real.sin q_u) 1 q_a := by
        simpa using (hasDerivAt_id q_a).sub_const (Real.sin q_u)
      convert (hdiff.fun_mul hdiff).const_mul (1 / 2 : ℝ) |>.const_add
          (-4 * Real.cos q_u + (1 / 2) * (Real.cos q_u) ^ 2) using 1
      · ext a; ring
      · ring }

/-- Exact Euler-Lagrange Christoffel consistency, potential derivatives, and potential
non-separability for `circleRotarySys`. -/
theorem circleRotarySys_eulerLagrange_consistent (q_u q_a : ℝ) :
    HasDerivAt circleRotarySys.m_uu (2 * circleRotarySys.c_a q_u) q_u ∧
      HasDerivAt circleRotarySys.m_aa (-2 * circleRotarySys.c_bar_u q_u) q_u ∧
      HasDerivAt circleRotarySys.m_au (circleRotarySys.c_act_uu q_u) q_u ∧
      HasDerivAt circleRotarySys.m_aa (circleRotarySys.c_p q_u) q_u ∧
      circleRotarySys.c_s q_u = 0 ∧
      HasDerivAt (fun u ↦ circleRotarySys.V_u u q_a) (circleRotarySys.gradU_V q_u q_a) q_u ∧
      HasDerivAt (fun a ↦ circleRotarySys.V_u q_u a) (circleRotarySys.gradA_V q_u q_a) q_a ∧
      ¬ ∃ (V_x V_y : ℝ → ℝ), ∀ u a : ℝ, circleRotarySys.V_u u a = V_x a + V_y u := by
  refine ⟨?_, ?_, ?_, ?_, rfl,
    circleRotarySys.hasDerivAt_V_u q_u q_a,
    circleRotarySys.hasDerivAt_V_a q_u q_a,
    non_separable_potential_criterion circleRotarySys (q_u := 0) (q_a₁ := 0) (q_a₂ := 1)
      (by simp [circleRotarySys])⟩
  · convert ((Real.hasDerivAt_cos q_u).const_mul 2).const_sub (4 : ℝ) using 1
    · rfl
    · change 2 * Real.sin q_u = -(2 * -Real.sin q_u); ring
  · simpa [circleRotarySys] using hasDerivAt_const q_u (2 : ℝ)
  · simpa [circleRotarySys] using hasDerivAt_const q_u (1 : ℝ)
  · simpa [circleRotarySys] using hasDerivAt_const q_u (2 : ℝ)

/-- Global `2π`-periodic `IIOrbitalDesign` on `circleRotarySys` with `𝒦(x₁) = sin x₁`,
`𝔰(x₁) = 4 - cos x₁`, `β(x₁) = 0`, `m(x₁) = 1`, `ρ(x₁) = -sin x₁`, and `U(x₁) = 1 - cos x₁`
around the isolated minimum `ξ₁* = 0 ∈ (-π/2, π/2)`. -/
noncomputable def circleRotaryDesign : IIOrbitalDesign circleRotarySys :=
  have hs_pos : ∀ x : ℝ, 0 < 4 - Real.cos x := fun x ↦ by linarith [Real.cos_le_one x]
  have hs_c1 : ContDiff ℝ 1 (fun x : ℝ ↦ 4 - Real.cos x) :=
    contDiff_const.sub Real.contDiff_cos
  { dom := Set.univ
    dom_open := isOpen_univ
    s_fn := fun x ↦ 4 - Real.cos x
    K_fn := Real.sin
    dK_fn := Real.cos
    d2K_fn := fun x ↦ -Real.sin x
    m_fn := fun _ ↦ 1
    U_fn := fun x ↦ 1 - Real.cos x
    gradA_gradU_V := fun x₁ _ ↦ -Real.cos x₁
    m_au_ne_zero := fun _ _ ↦ one_ne_zero
    s_ne_zero := fun x _ ↦ (hs_pos x).ne'
    cont_m_uu := (continuous_const.sub (continuous_const.mul Real.continuous_cos)).continuousOn
    cont_m_au := continuous_const.continuousOn
    cont_c_a := Real.continuous_sin.continuousOn
    cont_c_bar_u := continuous_const.continuousOn
    cont_s := hs_c1.continuous.continuousOn
    cont_d2K := Real.continuous_sin.neg.continuousOn
    contDiff_rho := by
      dsimp [circleRotarySys]
      exact (((hs_c1.mul Real.contDiff_sin).sub
        ((Real.contDiff_sin.sub Real.contDiff_sin).mul Real.contDiff_cos)).div hs_c1
          fun x ↦ (hs_pos x).ne').neg.contDiffOn
    contDiff_beta := by
      dsimp [circleRotarySys]
      exact (((contDiff_const.mul (Real.contDiff_cos.pow 2)).add Real.contDiff_sin |>.add
        (contDiff_const.mul Real.contDiff_sin.neg)).div hs_c1
          fun x ↦ (hs_pos x).ne').neg.contDiffOn
    hasDerivAt_K := fun x _ ↦ Real.hasDerivAt_sin x
    hasDerivAt_dK := fun x _ ↦ Real.hasDerivAt_cos x
    dK_eq := fun x _ ↦ by dsimp [circleRotarySys]; ring
    m_pos := fun _ _ ↦ zero_lt_one
    hasDerivAt_m := fun x _ ↦ by
      dsimp [circleRotarySys]
      convert hasDerivAt_const x (1 : ℝ) using 1
      have hs_ne := (hs_pos x).ne'; field_simp [hs_ne]; ring
    hasDerivAt_U := fun x _ ↦ by
      dsimp [circleRotarySys]
      convert (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x) using 1
      have hs_ne := (hs_pos x).ne'; field_simp [hs_ne]; ring
    hasDerivAt_gradU_V := fun x₁ _ x₂ ↦ by
      dsimp [circleRotarySys]
      convert (hasDerivAt_const x₂ ((4 - Real.cos x₁) * Real.sin x₁)).fun_sub
        (((hasDerivAt_id x₂).sub_const (Real.sin x₁)).mul_const (Real.cos x₁)) using 1
      · ext q_a; simp
      · ring
    cont_gradA_gradU_V := (Real.continuous_cos.neg.comp continuous_fst).continuousOn
    ξ₁_star := 0
    a_min := -(Real.pi / 2)
    b_min := Real.pi / 2
    Icc_sub_dom := fun _ _ ↦ trivial
    a_min_lt := by linarith [Real.pi_pos]
    lt_b_min := by linarith [Real.pi_pos]
    U_min_le := fun x _ ↦ by rw [Real.cos_zero]; linarith [Real.cos_le_one x]
    U_deriv_neg_left := fun x hx ↦ by
      dsimp [circleRotarySys]
      have hs_ne := (hs_pos x).ne'
      have hrew : (((4 - Real.cos x) * Real.sin x -
          (Real.sin x - Real.sin x) * Real.cos x) / (4 - Real.cos x)) * 1 = Real.sin x := by
        field_simp [hs_ne]; ring
      rw [hrew]
      exact Real.sin_neg_of_neg_of_neg_pi_lt hx.2 (by linarith [Real.pi_pos, hx.1])
    U_deriv_pos_right := fun x hx ↦ by
      dsimp [circleRotarySys]
      have hs_ne := (hs_pos x).ne'
      have hrew : (((4 - Real.cos x) * Real.sin x -
          (Real.sin x - Real.sin x) * Real.cos x) / (4 - Real.cos x)) * 1 = Real.sin x := by
        field_simp [hs_ne]; ring
      rw [hrew]
      exact Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2]) }

private lemma contDiff_circleRotary_closedLoop :
    ContDiff ℝ 1 (circleRotaryDesign.closedLoopField 1 1) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ 1 (fun y : StateVec 4 ↦ y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hsin0 : ContDiff ℝ 1 (fun y : StateVec 4 ↦ Real.sin (y 0)) :=
    Real.contDiff_sin.comp (hp 0)
  have hcos0 : ContDiff ℝ 1 (fun y : StateVec 4 ↦ Real.cos (y 0)) :=
    Real.contDiff_cos.comp (hp 0)
  have hmu0 : ContDiff ℝ 1 (fun y : StateVec 4 ↦ 4 - 2 * Real.cos (y 0)) :=
    contDiff_const.sub (contDiff_const.mul hcos0)
  have hmu0_ne : ∀ y : StateVec 4, 4 - 2 * Real.cos (y 0) ≠ 0 :=
    fun y ↦ (by linarith [Real.cos_le_one (y 0)] : 0 < 4 - 2 * Real.cos (y 0)).ne'
  have hs0 : ContDiff ℝ 1 (fun y : StateVec 4 ↦ 4 - Real.cos (y 0)) :=
    contDiff_const.sub hcos0
  have hs0_ne : ∀ y : StateVec 4, 4 - Real.cos (y 0) ≠ 0 :=
    fun y ↦ (by linarith [Real.cos_le_one (y 0)] : 0 < 4 - Real.cos (y 0)).ne'
  have hgU : ContDiff ℝ 1 (fun y : StateVec 4 ↦
      (4 - Real.cos (y 0)) * Real.sin (y 0) - (y 1 - Real.sin (y 0)) * Real.cos (y 0)) :=
    (hs0.mul hsin0).sub (((hp 1).sub hsin0).mul hcos0)
  have hu : ContDiff ℝ 1 (circleRotaryDesign.orbitalController 1 1) := by
    have h1 : ContDiff ℝ 1 (fun y : StateVec 4 ↦
        -((Real.cos (y 0) * ((y 3) ^ 2 * 0 + (y 2) ^ 2 * Real.sin (y 0)) -
          (4 - 2 * Real.cos (y 0)) * (-Real.sin (y 0)) * (y 2) ^ 2) /
          (4 - Real.cos (y 0)))) :=
      (((hcos0.mul ((((hp 3).pow 2).mul contDiff_const).add
        (((hp 2).pow 2).mul hsin0))).sub
          ((hmu0.mul hsin0.neg).mul ((hp 2).pow 2))).div hs0 hs0_ne).neg
    have h2 : ContDiff ℝ 1 (fun y : StateVec 4 ↦
        (Real.cos (y 0) *
          ((4 - Real.cos (y 0)) * Real.sin (y 0) - (y 1 - Real.sin (y 0)) * Real.cos (y 0)) +
          (4 - 2 * Real.cos (y 0)) *
            (1 * (y 1 - Real.sin (y 0)) + 1 * (y 3 - Real.cos (y 0) * y 2))) /
          (4 - Real.cos (y 0))) :=
      ((hcos0.mul hgU).add (hmu0.mul
        ((contDiff_const.mul ((hp 1).sub hsin0)).add
          (contDiff_const.mul ((hp 3).sub (hcos0.mul (hp 2))))))).div hs0 hs0_ne
    convert h1.sub h2 using 1
    ext y
    rw [IIOrbitalDesign.orbitalController_def]
    simp only [IIOrbitalDesign.manifoldMap_apply_0, IIOrbitalDesign.manifoldMap_apply_1,
      circleRotaryDesign, circleRotarySys]
  have hpi : ContDiff ℝ 1
      (fun y : StateVec 4 ↦ fun i : Fin 4 ↦ circleRotaryDesign.closedLoopField 1 1 y i) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · simpa [IIOrbitalDesign.closedLoopField_def] using hp 2
    · simpa [IIOrbitalDesign.closedLoopField_def] using hp 3
    · have hdrift2 : ContDiff ℝ 1 (fun y : StateVec 4 ↦
          -(1 / (4 - 2 * Real.cos (y 0))) * (0 * (y 3) ^ 2 +
            Real.sin (y 0) * (y 2) ^ 2 +
            ((4 - Real.cos (y 0)) * Real.sin (y 0) - (y 1 - Real.sin (y 0)) * Real.cos (y 0))) +
          circleRotaryDesign.orbitalController 1 1 y *
            -((1 : ℝ) / (4 - 2 * Real.cos (y 0)))) :=
        ((contDiff_const.div hmu0 hmu0_ne).neg.mul
          ((((contDiff_const.mul ((hp 3).pow 2)).add
            (hsin0.mul ((hp 2).pow 2))).add hgU))).add
          (hu.mul (contDiff_const.div hmu0 hmu0_ne).neg)
      convert hdrift2 using 1
      ext y; rw [IIOrbitalDesign.closedLoopField_def]; simp [circleRotarySys]
    · simpa [IIOrbitalDesign.closedLoopField_def] using hu
  have heq : circleRotaryDesign.closedLoopField 1 1 =
      fun y : StateVec 4 ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm
          (fun i ↦ circleRotaryDesign.closedLoopField 1 1 y i) := by
    ext y i; rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm :
    (Fin 4 → ℝ) →L[ℝ] StateVec 4).contDiff.comp hpi

/-- Verification of unconditional `𝕊 × ℝ` orbital stabilization, continuum of non-isolated periodic
orbits on `ℳ`, and existence of an active off-manifold global trajectory on `circleRotaryDesign`. -/
theorem circleRotaryDesign_satisfies_unconditional_stabilization :
    (∀ {γ₁ γ₂ : ℝ}, 0 < γ₁ → 0 < γ₂ → ∀ {x : ℝ → StateVec 4},
      IsTrajectoryOf (circleRotaryDesign.closedLoopField γ₁ γ₂) x →
      Tendsto (fun t ↦ circleRotaryDesign.manifoldMap (x t)) atTop (𝓝 0) ∧
        (∃ B : ℝ, ∀ t ≥ 0, |x t 1| ≤ B ∧ |x t 2| ≤ B ∧ |x t 3| ≤ B) ∧
        (∃ K : Set (AddCircle (2 * Real.pi) × ℝ × ℝ × ℝ),
          IsCompact K ∧ ∀ t ≥ 0, circleConfigState (x t) ∈ K) ∧
        ((ODE.omegaLimitSet (circleConfigState ∘ x)).Nonempty ∧
          IsCompact (ODE.omegaLimitSet (circleConfigState ∘ x)) ∧
          ODE.omegaLimitSet (circleConfigState ∘ x) ⊆ circleRotaryDesign.circleManifold ∧
          Tendsto (fun t ↦ Metric.infDist (circleConfigState (x t))
            circleRotaryDesign.circleManifold) atTop (𝓝 0))) ∧
    (∃ (X : ℝ → ℝ → StateVec 2) (T : ℝ → ℝ),
      (∀ c ∈ Set.Ioo (0 : ℝ) 1,
        IsNonTrivialPeriodicOrbit (circleRotaryDesign.closedLoopField 1 1)
          (circleRotaryDesign.immersionMap ∘ X c) (T c) ∧
        (∀ t : ℝ, circleRotaryDesign.targetHamiltonian (X c t) = c)) ∧
      (∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, ∀ ε > 0,
        ∃ c' ∈ Set.Ioo (0 : ℝ) 1, c' ≠ c ∧
          ∃ s : ℝ,
            dist ((circleRotaryDesign.immersionMap ∘ X c') s)
              ((circleRotaryDesign.immersionMap ∘ X c) t) < ε)) ∧
    (∃ x : ℝ → StateVec 4,
      circleRotaryDesign.manifoldMap (x 0) ≠ 0 ∧
      IsTrajectoryOf (circleRotaryDesign.closedLoopField 1 1) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ₁ γ₂ hγ₁ hγ₂ x hx
    exact circleRotaryDesign.proposition2_circle_orbital_stabilization hγ₁ hγ₂ rfl
      (fun _ ↦ rfl)
      (fun u ↦ by dsimp [circleRotaryDesign]; rw [Real.cos_add_two_pi])
      (fun _ ↦ rfl) (fun _ ↦ rfl) Real.sin_periodic
      (fun u _ ↦ by dsimp [circleRotaryDesign]; rw [Real.cos_add_two_pi]) hx
  · obtain ⟨_, X, T, hper, _, hnoniso⟩ :=
      circleRotaryDesign.continuum_nonisolated_periodic_orbits_on_manifold 1 1
    have hmin : circleRotaryDesign.U_fn circleRotaryDesign.ξ₁_star = 0 := by
      simp [circleRotaryDesign]
    have hmax : min (circleRotaryDesign.U_fn circleRotaryDesign.a_min)
        (circleRotaryDesign.U_fn circleRotaryDesign.b_min) = 1 := by
      simp [circleRotaryDesign, Real.cos_pi_div_two]
    rw [hmin, hmax] at hper hnoniso
    exact ⟨X, T, fun c hc ↦ ⟨(hper c hc).1, (hper c hc).2.2.2⟩, hnoniso⟩
  · let δ : ℝ := 1 / 10000
    let x₀ : StateVec 4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i ↦
      match i with
      | 0 => 0
      | 1 => δ
      | 2 => 0
      | 3 => 0
    have hx0_0 : x₀ 0 = 0 := rfl
    have hx0_1 : x₀ 1 = δ := rfl
    have hx0_2 : x₀ 2 = 0 := rfl
    have hx0_3 : x₀ 3 = 0 := rfl
    have hφ0_0 : circleRotaryDesign.manifoldMap x₀ 0 = δ := by
      simp [circleRotaryDesign, hx0_0, hx0_1]
    have hφ0_1 : circleRotaryDesign.manifoldMap x₀ 1 = 0 := by
      simp [circleRotaryDesign, hx0_0, hx0_2, hx0_3]
    have hφ_ne : circleRotaryDesign.manifoldMap x₀ ≠ 0 := by
      intro h0
      have := congrArg (fun z : StateVec 2 ↦ z 0) h0
      rw [hφ0_0] at this; norm_num [δ] at this
    have hC_eq : dampedOscillatorBoundC 1 1 = 8 := by
      rw [dampedOscillatorBoundC_def]; norm_num
    have hlam_eq : dampedOscillatorDecayRate 1 1 = 1 / 4 := by
      rw [dampedOscillatorDecayRate_def]; norm_num
    have hR_well : circleRotaryDesign.wellEnergyBound 1 1 x₀ 1 1 1 1 (1 / 100) <
        min (circleRotaryDesign.U_fn (-(Real.pi / 2)))
          (circleRotaryDesign.U_fn (Real.pi / 2)) -
          circleRotaryDesign.U_fn 0 := by
      have hbar : min (circleRotaryDesign.U_fn (-(Real.pi / 2)))
          (circleRotaryDesign.U_fn (Real.pi / 2)) -
          circleRotaryDesign.U_fn 0 = 1 := by
        simp [circleRotaryDesign, Real.cos_pi_div_two]
      rw [hbar, IIOrbitalDesign.wellEnergyBound_def]
      dsimp only
      rw [hC_eq, hlam_eq, hφ0_0, hφ0_1]
      set Z₀ := Real.sqrt (8 * (δ ^ 2 + 0 ^ 2))
      have hZ₀_nonneg : 0 ≤ Z₀ := Real.sqrt_nonneg _
      have hZ₀_le : Z₀ ≤ 3 / 10000 := by
        have hsq : 8 * (δ ^ 2 + 0 ^ 2) ≤ (3 / 10000 : ℝ) ^ 2 := by norm_num [δ]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
      have hsqrt_m : Real.sqrt (2 / (1 : ℝ)) ≤ 2 := by
        have hsq : (2 / (1 : ℝ)) ≤ (2 : ℝ) ^ 2 := by norm_num
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
      have hsqrt_r : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
        rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      set u_exp := 2 / (1 : ℝ) * (2 * max (1 : ℝ) 0 ^ 2 * max (1 : ℝ) 0 * Z₀) /
        (2 * ((1 / 4 : ℝ) / 2))
      have hu_le : u_exp ≤ 1 / 20 := by
        have h1 : u_exp = 16 * Z₀ := by dsimp [u_exp]; norm_num; ring
        linarith
      have hexp_le : Real.exp u_exp ≤ 20 / 19 := by
        have h1 := Real.add_one_le_exp (-u_exp)
        have h2 : (19 / 20 : ℝ) * Real.exp u_exp ≤ 1 := by
          calc (19 / 20 : ℝ) * Real.exp u_exp ≤ (-u_exp + 1) * Real.exp u_exp :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
            _ ≤ Real.exp (-u_exp) * Real.exp u_exp :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linarith
      set a₂ := max (1 : ℝ) 0 *
        (max (1 : ℝ) 0 * Z₀ + max (1 : ℝ) 0 * Z₀ ^ 2 + max (1 : ℝ) 0 * (1 + 1) * Z₀)
      have ha₂_nonneg : 0 ≤ a₂ := by dsimp [a₂]; positivity
      have ha₂_le : a₂ ≤ 1 / 500 := by
        have h1 : a₂ = 3 * Z₀ + Z₀ ^ 2 := by dsimp [a₂]; norm_num; ring
        nlinarith
      have hterm_le : Real.sqrt (1 / 100 : ℝ) +
          Real.sqrt (2 / (1 : ℝ)) * a₂ / (2 * ((1 / 4 : ℝ) / 2)) ≤ 1 / 5 := by
        rw [hsqrt_r]
        have hmul : Real.sqrt (2 / (1 : ℝ)) * a₂ ≤ 2 * a₂ :=
          mul_le_mul_of_nonneg_right hsqrt_m ha₂_nonneg
        rw [show (2 * ((1 / 4 : ℝ) / 2)) = 1 / 4 by norm_num]
        linarith
      have hprod_le : (Real.sqrt (1 / 100 : ℝ) +
          Real.sqrt (2 / (1 : ℝ)) * a₂ / (2 * ((1 / 4 : ℝ) / 2))) *
            Real.exp u_exp ≤ 4 / 19 := by
        calc _ ≤ (1 / 5 : ℝ) * (20 / 19 : ℝ) :=
              mul_le_mul hterm_le hexp_le (Real.exp_nonneg _) (by norm_num)
          _ = 4 / 19 := by norm_num
      have hsq_le : ((Real.sqrt (1 / 100 : ℝ) +
          Real.sqrt (2 / (1 : ℝ)) * a₂ / (2 * ((1 / 4 : ℝ) / 2))) *
            Real.exp u_exp) ^ 2 ≤ (4 / 19 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod_le 2
      linarith [show (4 / 19 : ℝ) ^ 2 < 1 by norm_num]
    obtain ⟨x, hx0_eq, hx_sol, _⟩ :=
      circleRotaryDesign.canonicalWell.existsUnique_well_trapped_trajectory
        zero_lt_one zero_lt_one contDiff_circleRotary_closedLoop.contDiffOn
        (x₀ := x₀) (m_min := 1) (M_ratio := 1) (M_gradU := 1) (M_dK := 1) (r₀ := 1 / 100)
        ⟨by simp only [IIOrbitalDesign.canonicalWell_a_min, circleRotaryDesign, hx0_0]
            linarith [Real.pi_pos],
         by simp only [IIOrbitalDesign.canonicalWell_b_min, circleRotaryDesign, hx0_0]
            linarith [Real.pi_pos]⟩
        zero_lt_one (fun _ _ ↦ by simp [circleRotaryDesign])
        (fun u _ ↦ by
          dsimp [circleRotaryDesign, circleRotarySys]
          have hs_ge : 1 ≤ 4 - Real.cos u := by linarith [Real.cos_le_one u]
          refine ⟨?_, by norm_num, by norm_num⟩
          rw [abs_of_pos (div_pos zero_lt_one (by linarith))]
          exact div_le_one_of_le₀ hs_ge (by linarith))
        (fun u _ z₁ _ ↦
          circleRotaryDesign.gradU_V_lipschitz_of_bound (M := 1) trivial fun _ _ ↦ by
            dsimp [circleRotaryDesign]; rw [abs_neg]; exact Real.abs_cos_le_one u)
        (fun u _ ↦ Real.abs_cos_le_one u) (by norm_num)
        (by simp [targetHamiltonianVal_def, hx0_0, hx0_2, circleRotaryDesign])
        (by simpa [circleRotaryDesign] using hR_well)
    exact ⟨x, hx0_eq.symm ▸ hφ_ne, (isTrajectoryOf_iff _ _).mpr fun t ht ↦ (hx_sol t ht).2⟩

end CircleStabilization

/-! ### 5. Section 3, Remark 2: Non-Prescribed Orbit and Non-Coordinate-Invariance -/

section Remark2

/-- **Remark 2** (Part 1, Section 3): Proposition 2 does not guarantee convergence to any single
prescribed periodic orbit on `ℳ` (only to one of the periodic orbits of the target dynamics). For
every admissible energy level `c₀ ∈ (U(ξ₁*), min(U(a_min), U(b_min)))` and every orbit
`X₀ : ℝ → StateVec 2` staying in `[a_min, b_min]` at energy `c₀`, there exists a closed-loop
trajectory `x` satisfying Proposition 2 (`x(t)₁ ∈ [a_min, b_min]`, `φ(x(t)) → 0`) that remains
uniformly separated from `Set.range (π ∘ X₀)` and does not converge to it. -/
theorem IIOrbitalDesign.no_convergence_to_particular_orbit {sys : Underactuated2DOFSystem}
    (design : IIOrbitalDesign sys) (γ₁ γ₂ : ℝ) {c₀ : ℝ}
    (hc₀ : c₀ ∈ Set.Ioo (design.U_fn design.ξ₁_star)
      (min (design.U_fn design.a_min) (design.U_fn design.b_min))) :
    ∀ (X₀ : ℝ → StateVec 2),
      (∀ t : ℝ, X₀ t 0 ∈ Set.Icc design.a_min design.b_min) →
      (∀ t : ℝ, design.targetHamiltonian (X₀ t) = c₀) →
      ∃ (x : ℝ → StateVec 4) (δ : ℝ),
        0 < δ ∧
        IsTrajectoryOf (design.closedLoopField γ₁ γ₂) x ∧
        (∀ t : ℝ, x t 0 ∈ Set.Icc design.a_min design.b_min) ∧
        Tendsto (fun t ↦ design.manifoldMap (x t)) atTop (𝓝 0) ∧
        (∀ t ≥ 0, δ ≤ Metric.infDist (x t) (Set.range (design.immersionMap ∘ X₀))) ∧
        ¬ Tendsto (fun t ↦ Metric.infDist (x t) (Set.range (design.immersionMap ∘ X₀)))
            atTop (𝓝 0) := by
  intro X₀ hX₀_dom hX₀_H
  obtain ⟨_, X, _, hper, _, _⟩ := design.continuum_nonisolated_periodic_orbits_on_manifold γ₁ γ₂
  let c_max := min (design.U_fn design.a_min) (design.U_fn design.b_min)
  let c : ℝ := (c₀ + c_max) / 2
  have hc_mem : c ∈ Set.Ioo (design.U_fn design.ξ₁_star) c_max := by
    dsimp [c, c_max]
    exact ⟨by linarith [hc₀.1, hc₀.2], by linarith [hc₀.2]⟩
  have hc_gt : c₀ < c := by dsimp [c, c_max]; linarith [hc₀.2]
  have hIcc_comp : IsCompact (Set.Icc design.a_min design.b_min) := isCompact_Icc
  have hm_cont : ContinuousOn design.m_fn (Set.Icc design.a_min design.b_min) := fun q hq ↦
    (design.hasDerivAt_m q (design.Icc_sub_dom hq)).continuousAt.continuousWithinAt
  have hU_cont : ContinuousOn design.U_fn (Set.Icc design.a_min design.b_min) := fun q hq ↦
    (design.hasDerivAt_U q (design.Icc_sub_dom hq)).continuousAt.continuousWithinAt
  have hIcc_ne : (Set.Icc design.a_min design.b_min).Nonempty :=
    ⟨design.ξ₁_star, design.a_min_lt.le, design.lt_b_min.le⟩
  obtain ⟨q_m, hq_m_mem, hq_m_min⟩ := hIcc_comp.exists_isMinOn hIcc_ne hm_cont
  set m_min := design.m_fn q_m
  have hm_min_pos : 0 < m_min := design.m_pos q_m (design.Icc_sub_dom hq_m_mem)
  let B_v : ℝ := Real.sqrt (2 * (c - design.U_fn design.ξ₁_star) / m_min)
  have h_vel_bd : ∀ ξ : StateVec 2, ξ 0 ∈ Set.Icc design.a_min design.b_min →
      design.targetHamiltonian ξ ≤ c → ξ 1 ∈ Set.Icc (-B_v) B_v := by
    intro ξ hξ0 hH
    have hm_le : m_min ≤ design.m_fn (ξ 0) := hq_m_min hξ0
    have hU_le : design.U_fn design.ξ₁_star ≤ design.U_fn (ξ 0) :=
      design.U_min_le (ξ 0) (design.Icc_sub_dom hξ0)
    have hkin : (1 / 2) * m_min * (ξ 1) ^ 2 ≤ (1 / 2) * design.m_fn (ξ 0) * (ξ 1) ^ 2 := by
      gcongr
    have hH_eq : design.targetHamiltonian ξ =
        (1 / 2) * design.m_fn (ξ 0) * (ξ 1) ^ 2 + design.U_fn (ξ 0) :=
      design.targetHamiltonian_def ξ
    have hsq_le : (ξ 1) ^ 2 ≤ 2 * (c - design.U_fn design.ξ₁_star) / m_min := by
      have h1 : (1 / 2) * m_min * (ξ 1) ^ 2 ≤ c - design.U_fn design.ξ₁_star := by linarith
      calc (ξ 1) ^ 2 = (2 / m_min) * ((1 / 2) * m_min * (ξ 1) ^ 2) := by
            field_simp [hm_min_pos.ne']
        _ ≤ (2 / m_min) * (c - design.U_fn design.ξ₁_star) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * (c - design.U_fn design.ξ₁_star) / m_min := by ring
    have habs : |ξ 1| ≤ B_v := by
      have hrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq_eq_abs] at hrt
    exact abs_le.mp habs
  let K_box : Set (ℝ × ℝ) := Set.Icc design.a_min design.b_min ×ˢ Set.Icc (-B_v) B_v
  have hK_box_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  let H_pair : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * design.m_fn p.1 * p.2 ^ 2 + design.U_fn p.1
  have hHp_cont : ContinuousOn H_pair K_box :=
    ((continuousOn_const.mul
      (hm_cont.comp (continuous_fst.continuousOn (s := K_box))
        fun (p : ℝ × ℝ) (hp : p ∈ K_box) ↦ hp.1)).mul
      (continuous_snd.continuousOn.pow 2)).add
      (hU_cont.comp (continuous_fst.continuousOn (s := K_box))
        fun (p : ℝ × ℝ) (hp : p ∈ K_box) ↦ hp.1)
  have hHp_uc := Metric.uniformContinuousOn_iff.mp
    (hK_box_comp.uniformContinuousOn_of_continuous hHp_cont)
  obtain ⟨δ, hδ_pos, hδ⟩ := hHp_uc (c - c₀) (sub_pos.mpr hc_gt)
  have hsep : ∀ t ≥ 0,
      δ ≤ Metric.infDist ((design.immersionMap ∘ X c) t)
        (Set.range (design.immersionMap ∘ X₀)) := by
    intro t _
    refine (Metric.le_infDist (Set.range_nonempty (design.immersionMap ∘ X₀))).mpr ?_
    rintro _ ⟨s, rfl⟩
    by_contra hlt
    push Not at hlt
    have hmem_t : (X c t 0, X c t 1) ∈ K_box :=
      ⟨⟨((hper c hc_mem).2.1 t).1.le, ((hper c hc_mem).2.1 t).2.le⟩,
        h_vel_bd (X c t) ⟨((hper c hc_mem).2.1 t).1.le, ((hper c hc_mem).2.1 t).2.le⟩
          ((hper c hc_mem).2.2.2 t).le⟩
    have hmem_s : (X₀ s 0, X₀ s 1) ∈ K_box :=
      ⟨hX₀_dom s, h_vel_bd (X₀ s) (hX₀_dom s) ((hX₀_H s).trans_lt hc_gt).le⟩
    have h0_lt : dist (X c t 0) (X₀ s 0) < δ := by
      have hcoord : |(design.immersionMap (X c t) - design.immersionMap (X₀ s)) 0| ≤
          ‖design.immersionMap (X c t) - design.immersionMap (X₀ s)‖ := by
        simpa using PiLp.norm_apply_le
          (design.immersionMap (X c t) - design.immersionMap (X₀ s)) (0 : Fin 4)
      have hdiff : |(design.immersionMap (X c t) - design.immersionMap (X₀ s)) 0| =
          dist (X c t 0) (X₀ s 0) := by
        simp [IIOrbitalDesign.immersionMap_apply_0, Real.dist_eq]
      rw [← hdiff]; exact hcoord.trans_lt (by simpa [dist_eq_norm] using hlt)
    have h1_lt : dist (X c t 1) (X₀ s 1) < δ := by
      have hcoord : |(design.immersionMap (X c t) - design.immersionMap (X₀ s)) 2| ≤
          ‖design.immersionMap (X c t) - design.immersionMap (X₀ s)‖ := by
        simpa using PiLp.norm_apply_le
          (design.immersionMap (X c t) - design.immersionMap (X₀ s)) (2 : Fin 4)
      have hdiff : |(design.immersionMap (X c t) - design.immersionMap (X₀ s)) 2| =
          dist (X c t 1) (X₀ s 1) := by
        simp [IIOrbitalDesign.immersionMap_apply_2, Real.dist_eq]
      rw [← hdiff]; exact hcoord.trans_lt (by simpa [dist_eq_norm] using hlt)
    have hpair_lt : dist (X c t 0, X c t 1) (X₀ s 0, X₀ s 1) < δ := by
      rw [Prod.dist_eq]; exact max_lt h0_lt h1_lt
    have hH_lt := hδ (X c t 0, X c t 1) hmem_t (X₀ s 0, X₀ s 1) hmem_s hpair_lt
    have hHc : H_pair (X c t 0, X c t 1) = c := by
      simpa [H_pair] using (design.targetHamiltonian_def (X c t)).symm.trans
        ((hper c hc_mem).2.2.2 t)
    have hHc0 : H_pair (X₀ s 0, X₀ s 1) = c₀ := by
      simpa [H_pair] using (design.targetHamiltonian_def (X₀ s)).symm.trans (hX₀_H s)
    rw [Real.dist_eq, hHc, hHc0, abs_of_pos (sub_pos.mpr hc_gt)] at hH_lt
    exact lt_irrefl (c - c₀) hH_lt
  refine ⟨design.immersionMap ∘ X c, δ, hδ_pos,
    ((isNonTrivialPeriodicOrbit_iff _ _ _).mp (hper c hc_mem).1).2.2.1,
    fun t ↦ by
      rw [Function.comp_apply, IIOrbitalDesign.immersionMap_apply_0]
      exact ⟨((hper c hc_mem).2.1 t).1.le, ((hper c hc_mem).2.1 t).2.le⟩,
    Tendsto.congr (fun t ↦ ((hper c hc_mem).2.2.1 t).symm) tendsto_const_nhds,
    hsep, fun htend ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htend (δ / 2) (half_pos hδ_pos))
  have hle : Metric.infDist ((design.immersionMap ∘ X c) (max N 0))
      (Set.range (design.immersionMap ∘ X₀)) < δ / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hN (max N 0) (le_max_left _ _)
  have hge := hsep (max N 0) (le_max_right _ _)
  linarith

/-- **Remark 2** (Part 2, `arxiv_v6.tex` line 878): Assumption **A1** (that `M` depends only on
the unactuated coordinate `q_u`) — and hence the Section 3 pre-feedback/I&I framework — is not
coordinate invariant. Under the global invertible linear change of coordinates
`Φ(q_u, q_a) = (q_u + q_a, q_a)` (`Φ⁻¹(q̃₁, q̃₂) = (q̃₁ - q̃₂, q̃₂)` with Jacobian
`J_inv = !![1, -1; 0, 1]`, `det J_inv = 1`, which preserves the unactuated/actuated input split
`J_invᵀ [0, τ_a]ᵀ = [0, τ_a]ᵀ`), the transformed inertia matrix `J_invᵀ M(q̃₁ - q̃₂) J_inv` of
`circleRotarySys` depends non-trivially on `q̃₂` and admits no `Underactuated2DOFSystem`
representation `sys'.inertiaMatrix q̃₁`. -/
theorem remark2_not_coordinate_invariant :
    let J_inv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    J_inv.det = 1 ∧
      (∀ τ_a : ℝ, mulVecState J_invᵀ (statePt2 0 τ_a) = statePt2 0 τ_a) ∧
      (¬ ∃ sys' : Underactuated2DOFSystem, ∀ q1 q2 : ℝ,
        sys'.inertiaMatrix q1 =
          J_invᵀ * circleRotarySys.inertiaMatrix (q1 - q2) * J_inv) := by
  intro J_inv
  refine ⟨by simp [J_inv, Matrix.det_fin_two], fun τ_a ↦ ?_, fun ⟨sys', hsys⟩ ↦ ?_⟩
  · ext i; fin_cases i <;> simp [J_inv, mulVecState_apply, Matrix.mulVec, dotProduct]
  · have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hsys 0 0)
    have hpi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hsys 0 Real.pi)
    simp only [J_inv, sub_zero, zero_sub, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Underactuated2DOFSystem.inertiaMatrix_apply_00,
      Underactuated2DOFSystem.inertiaMatrix_apply_01,
      Underactuated2DOFSystem.inertiaMatrix_apply_10,
      Underactuated2DOFSystem.inertiaMatrix_apply_11,
      circleRotarySys, Real.cos_zero, Real.cos_neg, Real.cos_pi] at h0 hpi
    norm_num at h0 hpi
    linarith

end Remark2

end Papers.arxiv_2109_06724
