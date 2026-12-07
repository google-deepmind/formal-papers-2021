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
public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2109_06724.ConservativePeriodicOrbits
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.EnergyDecayComparison
public import Papers.arxiv_2109_06724.ImmersionDesign
public import Papers.arxiv_2109_06724.MainOrbitalStabilization
public import Papers.arxiv_2109_06724.TargetPotentialWell

/-!
# Limiting Energy Convergence and Periodic-Orbit Attractivity for Proposition 2

Formalizes limiting target-energy convergence and periodic-orbit attractivity for the Problem
Formulation and **Proposition 2** of Romero and Yi (`arXiv:2109.06724v2`) on
`IIOrbitalDesign`:

- Target energy convergence `ℋ(x₁(t), x₃(t)) → c_∞ ≤ U(ξ₁*) + R_max` with exponential tail bound
  (`closedLoop_energy_tendsto_of_bounds`, `closedLoop_energy_tendsto_of_compact`).
- Localization `ω(x) ⊆ {y ∈ ℳ | y₁ ∈ [a_min, b_min], ℋ(y₁, y₃) = c_∞}`
  (`omegaLimit_subset_level_set`).
- Periodic-orbit attractivity for `c_∞ ∈ (U(ξ₁*), min (U(a_min)) (U(b_min)))`
  (`omegaLimit_attracts_periodic_orbit_of_well`) and equilibrium convergence for `c_∞ = U(ξ₁*)`
  (`omegaLimit_eq_equilibrium_of_min_energy`).
- End-to-end well-trapped orbital attractivity (`proposition2_well_trapped_orbital_attractivity`).

## Source correspondence

- Problem Formulation (`arxiv_v6.tex`, lines 468–472) and Section 3 (`\label{sec4}`, Proposition 2
  `\label{pro2}`, lines 548–868) of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology

namespace IIOrbitalDesign

variable {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)

section EnergyConvergence

private lemma abs_sub_le_exp_of_abs_deriv_le {f f' : ℝ → ℝ} {C k : ℝ} (hk : 0 < k)
    (hf : ∀ s ≥ 0, HasDerivAt f (f' s) s) (hf' : ∀ s ≥ 0, |f' s| ≤ C * Real.exp (-k * s))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |f t - f s| ≤ (C / k) * (Real.exp (-k * s) - Real.exp (-k * t)) := by
  let g : ℝ → ℝ := fun u ↦ f u + (C / k) * Real.exp (-k * u)
  let h : ℝ → ℝ := fun u ↦ f u - (C / k) * Real.exp (-k * u)
  have hexp_d : ∀ u : ℝ,
      HasDerivAt (fun v ↦ (C / k) * Real.exp (-k * v)) (-C * Real.exp (-k * u)) u := fun u ↦ by
    have hlin : HasDerivAt (fun v ↦ -k * v) (-k) u := by
      simpa using (hasDerivAt_id u).const_mul (-k)
    convert (hlin.exp).const_mul (C / k) using 1
    field_simp [hk.ne']
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u ↦ f' u + -C * Real.exp (-k * u))
      (convex_Ici 0) (fun u hu ↦ ((hf u hu).add (hexp_d u)).continuousAt.continuousWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; exact ((hf u hu.le).add (hexp_d u)).hasDerivWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; linarith [(abs_le.mp (hf' u hu.le)).2])
  have hh_mono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u ↦ f' u - -C * Real.exp (-k * u))
      (convex_Ici 0) (fun u hu ↦ ((hf u hu).sub (hexp_d u)).continuousAt.continuousWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; exact ((hf u hu.le).sub (hexp_d u)).hasDerivWithinAt)
      (fun u hu ↦ by rw [interior_Ici] at hu; linarith [(abs_le.mp (hf' u hu.le)).1])
  exact abs_le.mpr ⟨by have := hh_mono hs (hs.trans hst) hst; dsimp [h] at this; linarith,
    by have := hg_anti hs (hs.trans hst) hst; dsimp [g] at this; linarith⟩

private lemma exists_tendsto_of_abs_deriv_le_exp {f f' : ℝ → ℝ} {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 < k)
    (hf : ∀ s ≥ 0, HasDerivAt f (f' s) s) (hf' : ∀ s ≥ 0, |f' s| ≤ C * Real.exp (-k * s)) :
    ∃ c_inf : ℝ, Tendsto f atTop (𝓝 c_inf) ∧
      ∀ t ≥ 0, |f t - c_inf| ≤ (C / k) * Real.exp (-k * t) := by
  have hbound : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |f t - f s| ≤ (C / k) * Real.exp (-k * s) :=
    fun s t hs hst ↦ by
      have h1 := abs_sub_le_exp_of_abs_deriv_le hk hf hf' hs hst
      have h2 : 0 ≤ (C / k) * Real.exp (-k * t) :=
        mul_nonneg (div_nonneg hC hk.le) (Real.exp_nonneg _)
      linarith
  have hCauchy : Cauchy (Filter.map f atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have h_exp : Tendsto (fun t : ℝ ↦ (C / k) * Real.exp (-k * t)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) tendsto_id))
    obtain ⟨T₀, hT₀_ge, hT₀_lt⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_order.1 h_exp).2 (ε / 2) (half_pos hε))).exists
    refine ⟨f '' Set.Ici T₀, Filter.image_mem_map (Ici_mem_atTop T₀), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [Real.dist_eq]
    calc |f s - f t| ≤ |f s - f T₀| + |f T₀ - f t| := abs_sub_le _ _ _
      _ = |f s - f T₀| + |f t - f T₀| := by rw [abs_sub_comm (f T₀) (f t)]
      _ ≤ (C / k) * Real.exp (-k * T₀) + (C / k) * Real.exp (-k * T₀) :=
          add_le_add (hbound T₀ s hT₀_ge hs) (hbound T₀ t hT₀_ge ht)
      _ < ε / 2 + ε / 2 := add_lt_add hT₀_lt hT₀_lt
      _ = ε := add_halves ε
  obtain ⟨c_inf, hc_le⟩ := CompleteSpace.complete hCauchy
  refine ⟨c_inf, hc_le, fun t ht ↦ le_of_tendsto (tendsto_const_nhds.sub hc_le).abs ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hts
  rw [abs_sub_comm]
  exact hbound t s ht hts

private lemma closedLoop_z1_abs_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hdom : ∀ t ≥ 0, x t 0 ∈ design.dom)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) {t : ℝ} (ht : 0 ≤ t) :
    |design.manifoldMap (x t) 0| ≤ Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
      ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2)) := by
  have hz := fun s hs ↦ design.closedLoop_z_dynamics γ₁ γ₂ (hdom s hs) (hx s hs)
  have hCz := dampedOscillatorBoundC_pos hγ₁ γ₂
  have hlam := dampedOscillatorDecayRate_pos hγ₁ hγ₂
  have hsq := damped_oscillator_exp_decay_Icc hγ₁ hγ₂
    (fun s hs ↦ (hz s hs.1).1) (fun s hs ↦ (hz s hs.1).2) t ⟨ht, le_rfl⟩
  set Z₀ : ℝ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
    ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2))
  have hexp : Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht)
  have h1 : (design.manifoldMap (x t) 0) ^ 2 ≤ Z₀ ^ 2 := calc
    (design.manifoldMap (x t) 0) ^ 2
        ≤ (design.manifoldMap (x t) 0) ^ 2 + (design.manifoldMap (x t) 1) ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ * Real.exp (-dampedOscillatorDecayRate γ₁ γ₂ * t) := hsq
    _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Z₀ ^ 2 := by rw [Real.sq_sqrt (by positivity), mul_one]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (Real.sqrt_nonneg _))

private lemma abs_energyPerturb_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {y : StateVec 4} {M_ratio M_gradU M_dK Z₀ k₁ t : ℝ} (ht : 0 ≤ t)
    (hrat : |design.m_fn (y 0) / design.s_fn (y 0)| ≤ M_ratio ∧
      |sys.c_bar_u (y 0)| ≤ M_ratio ∧ |sys.m_au (y 0)| ≤ M_ratio)
    (hgradU : |sys.gradU_V (y 0) (design.K_fn (y 0)) -
      sys.gradU_V (y 0) (design.K_fn (y 0) + design.manifoldMap y 0)| ≤
      M_gradU * |design.manifoldMap y 0|)
    (hdK : |design.dK_fn (y 0)| ≤ M_dK)
    (hz1 : |design.manifoldMap y 0| ≤ Z₀ * Real.exp (-k₁ * t))
    (hz2 : |design.manifoldMap y 1| ≤ Z₀ * Real.exp (-k₁ * t)) (hk₁ : 0 < k₁) :
    let M_r := max M_ratio 0; let M_g := max M_gradU 0; let M_k := max M_dK 0
    |design.energyPerturbEps1 y (design.manifoldMap y)| ≤
      (2 * M_r ^ 2 * M_k * Z₀) * Real.exp (-k₁ * t) ∧
    |design.energyPerturbEps2 γ₁ γ₂ y (design.manifoldMap y)| ≤
      (M_r * (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)) * Real.exp (-k₁ * t) := by
  dsimp only
  set z₁ := design.manifoldMap y 0; set z₂ := design.manifoldMap y 1
  set M_r := max M_ratio 0; set M_g := max M_gradU 0; set M_k := max M_dK 0
  have hr1 := hrat.1.trans (le_max_left M_ratio 0)
  have hr2 := hrat.2.1.trans (le_max_left M_ratio 0)
  have hr3 := hrat.2.2.trans (le_max_left M_ratio 0)
  have hdK' := hdK.trans (le_max_left M_dK 0)
  have hg' := hgradU.trans (mul_le_mul_of_nonneg_right (le_max_left M_gradU 0) (abs_nonneg _))
  have hZ₀ : 0 ≤ Z₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hz1) (Real.exp_pos _)
  have hexp1 : Real.exp (-k₁ * t) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [ht, hk₁]
  refine ⟨?_, ?_⟩
  · rw [energyPerturbEps1_def, show -2 * (sys.c_bar_u (y 0) * design.dK_fn (y 0) * z₂ *
        design.m_fn (y 0)) / design.s_fn (y 0) =
      -2 * (design.m_fn (y 0) / design.s_fn (y 0)) * sys.c_bar_u (y 0) *
        design.dK_fn (y 0) * z₂ by ring, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (by gcongr : 2 * |design.m_fn (y 0) / design.s_fn (y 0)| * |sys.c_bar_u (y 0)| *
      |design.dK_fn (y 0)| * |z₂| ≤ 2 * M_r * M_r * M_k * (Z₀ * Real.exp (-k₁ * t))).trans_eq
      (by ring)
  · rw [energyPerturbEps2_def]
    have h1 : |((sys.gradU_V (y 0) (design.K_fn (y 0)) -
          sys.gradU_V (y 0) (design.K_fn (y 0) + z₁)) / design.s_fn (y 0)) * design.m_fn (y 0)| ≤
        M_r * M_g * Z₀ * Real.exp (-k₁ * t) := by
      rw [show ((sys.gradU_V (y 0) (design.K_fn (y 0)) -
            sys.gradU_V (y 0) (design.K_fn (y 0) + z₁)) / design.s_fn (y 0)) * design.m_fn (y 0) =
          (design.m_fn (y 0) / design.s_fn (y 0)) * (sys.gradU_V (y 0) (design.K_fn (y 0)) -
            sys.gradU_V (y 0) (design.K_fn (y 0) + z₁)) by ring, abs_mul]
      exact (by gcongr; exact hg'.trans (by gcongr) : |design.m_fn (y 0) / design.s_fn (y 0)| *
        |sys.gradU_V (y 0) (design.K_fn (y 0)) - sys.gradU_V (y 0) (design.K_fn (y 0) + z₁)| ≤
        M_r * (M_g * (Z₀ * Real.exp (-k₁ * t)))).trans_eq (by ring)
    have h2 : |(sys.c_bar_u (y 0) * z₂ ^ 2 * design.m_fn (y 0)) / design.s_fn (y 0)| ≤
        M_r * (M_r * Z₀ ^ 2) * Real.exp (-k₁ * t) := by
      rw [show (sys.c_bar_u (y 0) * z₂ ^ 2 * design.m_fn (y 0)) / design.s_fn (y 0) =
          (design.m_fn (y 0) / design.s_fn (y 0)) * sys.c_bar_u (y 0) * z₂ ^ 2 by ring,
        abs_mul, abs_mul, abs_pow]
      have hz2_sq : |z₂| ^ 2 ≤ Z₀ ^ 2 * Real.exp (-k₁ * t) :=
        (by gcongr : |z₂| ^ 2 ≤ (Z₀ * Real.exp (-k₁ * t)) ^ 2).trans <|
          (by ring : (Z₀ * Real.exp (-k₁ * t)) ^ 2 =
            Z₀ ^ 2 * Real.exp (-k₁ * t) * Real.exp (-k₁ * t)).symm ▸
            (by gcongr : Z₀ ^ 2 * Real.exp (-k₁ * t) * Real.exp (-k₁ * t) ≤
              Z₀ ^ 2 * Real.exp (-k₁ * t) * 1).trans_eq (by ring)
      exact (by gcongr : |design.m_fn (y 0) / design.s_fn (y 0)| * |sys.c_bar_u (y 0)| *
        |z₂| ^ 2 ≤ M_r * M_r * (Z₀ ^ 2 * Real.exp (-k₁ * t))).trans_eq (by ring)
    have h3 : |(design.m_fn (y 0) / design.s_fn (y 0)) * sys.m_au (y 0) * (γ₁ * z₁ + γ₂ * z₂)| ≤
        M_r * (M_r * (γ₁ + γ₂) * Z₀) * Real.exp (-k₁ * t) := by
      rw [abs_mul, abs_mul]
      have hlin : |γ₁ * z₁ + γ₂ * z₂| ≤ (γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * t) :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul, abs_mul, abs_of_pos hγ₁, abs_of_pos hγ₂]
          exact (by gcongr : γ₁ * |z₁| + γ₂ * |z₂| ≤
            γ₁ * (Z₀ * Real.exp (-k₁ * t)) + γ₂ * (Z₀ * Real.exp (-k₁ * t))).trans_eq (by ring)
      exact (by gcongr : |design.m_fn (y 0) / design.s_fn (y 0)| * |sys.m_au (y 0)| *
        |γ₁ * z₁ + γ₂ * z₂| ≤ M_r * M_r * ((γ₁ + γ₂) * Z₀ * Real.exp (-k₁ * t))).trans_eq (by ring)
    exact (abs_add_le _ _).trans <| (add_le_add (abs_sub _ _) le_rfl).trans <|
      (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

/-- Along any closed-loop trajectory staying in `dom` under uniform coefficient and gradient
bounds, the target energy `ℋ(x₁(t), x₃(t))` converges to a finite limit `c_∞ ≤ U(ξ₁*) + R_max`
with an explicit exponential tail bound `|ℋ_x(t) - c_∞| ≤ (C_H / k₁) e^{-k₁ t}`. -/
theorem closedLoop_energy_tendsto_of_bounds {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hdom : ∀ t ≥ 0, x t 0 ∈ design.dom)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t)
    {m_min M_ratio M_gradU M_dK r₀ : ℝ} (hm_min_pos : 0 < m_min)
    (hm_min_le : ∀ t ≥ 0, m_min ≤ design.m_fn (x t 0))
    (hM_ratio : ∀ t ≥ 0,
      |design.m_fn (x t 0) / design.s_fn (x t 0)| ≤ M_ratio ∧
      |sys.c_bar_u (x t 0)| ≤ M_ratio ∧ |sys.m_au (x t 0)| ≤ M_ratio)
    (hM_gradU : ∀ t ≥ 0,
      |sys.gradU_V (x t 0) (design.K_fn (x t 0)) -
        sys.gradU_V (x t 0) (design.K_fn (x t 0) + design.manifoldMap (x t) 0)| ≤
        M_gradU * |design.manifoldMap (x t) 0|)
    (hM_dK : ∀ t ≥ 0, |design.dK_fn (x t 0)| ≤ M_dK) (hr₀_pos : 0 < r₀)
    (hH₀ : targetHamiltonianVal design.m_fn design.U_fn (x 0 0) (x 0 2) -
      design.U_fn design.ξ₁_star ≤ r₀) :
    let C_z := dampedOscillatorBoundC γ₁ γ₂
    let lam := dampedOscillatorDecayRate γ₁ γ₂
    let Z₀ := Real.sqrt (C_z * ((design.manifoldMap (x 0) 0) ^ 2 +
      (design.manifoldMap (x 0) 1) ^ 2))
    let M_r := max M_ratio 0
    let M_g := max M_gradU 0
    let M_k := max M_dK 0
    let a₁ := 2 * M_r ^ 2 * M_k * Z₀
    let a₂ := M_r * (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
    let tilde_a₁ := (2 / m_min) * a₁
    let tilde_a₂ := Real.sqrt (2 / m_min) * a₂
    let k₁ := lam / 2
    let R_max := ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
    let V_max := Real.sqrt ((2 / m_min) * R_max)
    let C_H := a₁ * V_max ^ 2 + a₂ * V_max
    ∃ c_inf : ℝ,
      Tendsto (fun t ↦ targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2))
        atTop (𝓝 c_inf) ∧
      (∀ t ≥ 0, |targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2) - c_inf| ≤
        (C_H / k₁) * Real.exp (-k₁ * t)) ∧
      c_inf ≤ design.U_fn design.ξ₁_star + R_max := by
  intro C_z lam Z₀ M_r M_g M_k a₁ a₂ tilde_a₁ tilde_a₂ k₁ R_max V_max C_H
  have hk₁_pos : 0 < k₁ := half_pos (dampedOscillatorDecayRate_pos hγ₁ hγ₂)
  have hZ₀ : 0 ≤ Z₀ := Real.sqrt_nonneg _
  have hMr : 0 ≤ M_r := le_max_right _ _; have hMg : 0 ≤ M_g := le_max_right _ _
  have hMk : 0 ≤ M_k := le_max_right _ _; have hV_max_nn : 0 ≤ V_max := Real.sqrt_nonneg _
  have hCH_nn : 0 ≤ C_H := by positivity
  have hbound : ∀ t ≥ 0,
      (|design.manifoldMap (x t) 0| ≤ Z₀ * Real.exp (-k₁ * t) ∧
        |design.manifoldMap (x t) 1| ≤ Z₀ * Real.exp (-k₁ * t)) ∧
      (targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2) -
        design.U_fn design.ξ₁_star ≤ R_max) ∧ (|x t 2| ≤ V_max) := fun t ht ↦ by
    have hb := design.closedLoop_energy_bound_Icc hγ₁ hγ₂ (fun s hs ↦ hdom s hs.1)
      (fun s hs ↦ hx s hs.1) hm_min_pos (fun s hs ↦ hm_min_le s hs.1)
      (fun s hs ↦ hM_ratio s hs.1) (fun s hs ↦ hM_gradU s hs.1) (fun s hs ↦ hM_dK s hs.1)
      hr₀_pos hH₀ t ⟨ht, le_rfl⟩
    exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  have hH'_bound : ∀ t ≥ 0, |design.energyPerturbEps1 (x t) (design.manifoldMap (x t)) *
      (x t 2) ^ 2 + design.energyPerturbEps2 γ₁ γ₂ (x t) (design.manifoldMap (x t)) * x t 2| ≤
      C_H * Real.exp (-k₁ * t) := fun t ht ↦ by
    obtain ⟨⟨hz1, hz2⟩, _, hv⟩ := hbound t ht
    obtain ⟨he1, he2⟩ := design.abs_energyPerturb_le hγ₁ hγ₂ ht (hM_ratio t ht)
      (hM_gradU t ht) (hM_dK t ht) hz1 hz2 hk₁_pos
    have hv_sq : (x t 2) ^ 2 ≤ V_max ^ 2 := (sq_abs (x t 2)).symm ▸
      sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hV_max_nn]; exact hv)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sq]
    exact (by gcongr : |design.energyPerturbEps1 (x t) (design.manifoldMap (x t))| * (x t 2) ^ 2 +
      |design.energyPerturbEps2 γ₁ γ₂ (x t) (design.manifoldMap (x t))| * |x t 2| ≤
      (a₁ * Real.exp (-k₁ * t)) * V_max ^ 2 + (a₂ * Real.exp (-k₁ * t)) * V_max).trans_eq
      (by dsimp [C_H]; ring)
  obtain ⟨c_inf, hlim, htail⟩ := exists_tendsto_of_abs_deriv_le_exp hCH_nn hk₁_pos
    (fun t ht ↦ design.closedLoop_energy_deriv_eq γ₁ γ₂ (hdom t ht) (hx t ht)) hH'_bound
  refine ⟨c_inf, hlim, htail, le_of_tendsto hlim ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  linarith [(hbound t ht).2.1]

/-- On any compact subset `K_dom ⊆ dom`, the target energy `ℋ(x₁(t), x₃(t))` along any
closed-loop trajectory with `x₁(t) ∈ K_dom` converges to a finite limit `c_∞` as `t → ∞`. -/
theorem closedLoop_energy_tendsto_of_compact {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {K_dom : Set ℝ} (hK_comp : IsCompact K_dom) (hK_sub : K_dom ⊆ design.dom)
    {x : ℝ → StateVec 4} (hx_K : ∀ t ≥ 0, x t 0 ∈ K_dom)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) :
    ∃ c_inf : ℝ,
      Tendsto (fun t ↦ targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2))
        atTop (𝓝 c_inf) := by
  have hdom : ∀ t ≥ 0, x t 0 ∈ design.dom := fun t ht ↦ hK_sub (hx_K t ht)
  have hm_cont : ContinuousOn design.m_fn design.dom := fun y hy ↦
    (design.hasDerivAt_m y hy).continuousAt.continuousWithinAt
  obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
    hK_comp.exists_isMinOn ⟨x 0 0, hx_K 0 le_rfl⟩ (hm_cont.mono hK_sub)
  obtain ⟨M_ms, hM_ms⟩ := (hK_comp.image_of_continuousOn
    (((hm_cont.mono hK_sub).div (design.cont_s.mono hK_sub)
      (fun y hy ↦ design.s_ne_zero y (hK_sub hy))).abs)).bddAbove
  obtain ⟨M_cb, hM_cb⟩ :=
    (hK_comp.image_of_continuousOn (design.cont_c_bar_u.mono hK_sub).abs).bddAbove
  obtain ⟨M_ma, hM_ma⟩ :=
    (hK_comp.image_of_continuousOn (design.cont_m_au.mono hK_sub).abs).bddAbove
  have hK_cont : ContinuousOn design.K_fn design.dom :=
    fun y hy ↦ (design.hasDerivAt_K y hy).continuousAt.continuousWithinAt
  have hdK_cont : ContinuousOn design.dK_fn design.dom :=
    fun y hy ↦ (design.hasDerivAt_dK y hy).continuousAt.continuousWithinAt
  obtain ⟨M_K, hM_K⟩ := (hK_comp.image_of_continuousOn (hK_cont.mono hK_sub).abs).bddAbove
  obtain ⟨M_dK, hM_dK⟩ := (hK_comp.image_of_continuousOn (hdK_cont.mono hK_sub).abs).bddAbove
  set Z₀ : ℝ := Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
    ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2))
  have hK_box : IsCompact (K_dom ×ˢ Set.Icc (-(M_K + Z₀)) (M_K + Z₀)) :=
    hK_comp.prod isCompact_Icc
  obtain ⟨M_gradU, hM_gradU_bd⟩ := (hK_box.image_of_continuousOn
    (design.cont_gradA_gradU_V.mono (Set.prod_mono hK_sub (Set.subset_univ _))).abs).bddAbove
  obtain ⟨c_inf, hlim, _, _⟩ := design.closedLoop_energy_tendsto_of_bounds hγ₁ hγ₂ hdom hx
    (design.m_pos y_min (hK_sub hy_min_mem)) (fun t ht ↦ hy_min (hx_K t ht))
    (M_ratio := max M_ms (max M_cb M_ma))
    (fun t ht ↦ ⟨(hM_ms ⟨x t 0, hx_K t ht, rfl⟩).trans (le_max_left _ _),
      (hM_cb ⟨x t 0, hx_K t ht, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM_ma ⟨x t 0, hx_K t ht, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
    (fun t ht ↦ design.gradU_V_lipschitz_of_bound (hdom t ht) fun s hs ↦ by
      have hsz : |design.K_fn (x t 0) + s * design.manifoldMap (x t) 0| ≤ M_K + Z₀ :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul]
          exact (add_le_add (hM_K ⟨x t 0, hx_K t ht, rfl⟩) (mul_le_mul
            (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (design.closedLoop_z1_abs_le hγ₁ hγ₂ hdom hx ht)
            (abs_nonneg _) zero_le_one)).trans_eq (by ring)
      exact hM_gradU_bd ⟨(x t 0, design.K_fn (x t 0) + s * design.manifoldMap (x t) 0),
        ⟨hx_K t ht, abs_le.mp hsz⟩, rfl⟩)
    (fun t ht ↦ hM_dK ⟨x t 0, hx_K t ht, rfl⟩)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
  exact ⟨c_inf, hlim⟩

end EnergyConvergence

section PeriodicOrbitAttractivity

/-- Every point on the implicit manifold `ℳ = {y | φ(y) = 0}` is reconstructed explicitly as
`π(y₁, y₃)`. -/
theorem eq_immersionMap_of_manifoldMap_eq_zero {y : StateVec 4}
    (hy : design.manifoldMap y = 0) :
    y = design.immersionMap (statePt2 (y 0) (y 2)) := by
  have h0 : y 1 - design.K_fn (y 0) = 0 := by
    simpa [manifoldMap_apply_0] using congrArg (fun w : StateVec 2 ↦ w 0) hy
  have h1 : y 3 - design.dK_fn (y 0) * y 2 = 0 := by
    simpa [manifoldMap_apply_1] using congrArg (fun w : StateVec 2 ↦ w 1) hy
  ext i; fin_cases i <;> simp [sub_eq_zero.mp h0, sub_eq_zero.mp h1]

private lemma isCompact_closure_of_Icc {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hx_Icc : ∀ t ≥ 0, x t 0 ∈ Set.Icc design.a_min design.b_min)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) :
    IsCompact (closure (x '' Set.Ici (0 : ℝ))) := by
  obtain ⟨_, B, hB⟩ := design.proposition2_of_compact_domain hγ₁ hγ₂ isCompact_Icc
    design.Icc_sub_dom hx_Icc hx
  have hbdd : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : StateVec 4)]
    refine ⟨B, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hB t ht
  exact hbdd.isCompact_closure

/-- For any closed-loop trajectory `x` staying in the potential well `[a_min, b_min]` whose target
energy converges to `c_∞`, the ω-limit set `ω(x)` lies inside
`{y ∈ ℳ | y₁ ∈ [a_min, b_min] ∧ ℋ(y₁, y₃) = c_∞}`, and every such `y` equals `π(y₁, y₃)`. -/
theorem omegaLimit_subset_level_set {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hx_Icc : ∀ t ≥ 0, x t 0 ∈ Set.Icc design.a_min design.b_min)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) {c_inf : ℝ}
    (hH_lim : Tendsto (fun t ↦ targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2))
      atTop (𝓝 c_inf)) :
    ODE.omegaLimitSet x ⊆
        {y : StateVec 4 | design.manifoldMap y = 0 ∧
          y 0 ∈ Set.Icc design.a_min design.b_min ∧
          targetHamiltonianVal design.m_fn design.U_fn (y 0) (y 2) = c_inf} ∧
      ∀ y ∈ {y : StateVec 4 | design.manifoldMap y = 0 ∧
          y 0 ∈ Set.Icc design.a_min design.b_min ∧
          targetHamiltonianVal design.m_fn design.U_fn (y 0) (y 2) = c_inf},
        y = design.immersionMap (statePt2 (y 0) (y 2)) := by
  obtain ⟨hφ, _, _⟩ := design.proposition2_of_compact_domain hγ₁ hγ₂ isCompact_Icc
    design.Icc_sub_dom hx_Icc hx
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ design.eq_immersionMap_of_manifoldMap_eq_zero hy.1⟩
  rw [ODE.mem_omegaLimitSet_iff_exists_seq_ge 0] at hy
  obtain ⟨t, ht_ge, ht_top, hlim⟩ := hy
  have hp0 : Tendsto (fun k ↦ x (t k) 0) atTop (𝓝 (y 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.tendsto y).comp hlim
  have hy_Icc : y 0 ∈ Set.Icc design.a_min design.b_min :=
    isClosed_Icc.mem_of_tendsto hp0 (Eventually.of_forall fun k ↦ hx_Icc (t k) (ht_ge k))
  have hy_dom : y 0 ∈ design.dom := design.Icc_sub_dom hy_Icc
  have hy_φ : design.manifoldMap y = 0 := tendsto_nhds_unique
    ((design.differentiableAt_manifoldMap hy_dom).continuousAt.tendsto.comp hlim) (hφ.comp ht_top)
  have hy_H : targetHamiltonianVal design.m_fn design.U_fn (y 0) (y 2) = c_inf := by
    have hp0_at : ContinuousAt (fun w : StateVec 4 ↦ w 0) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt
    have hp2_at : ContinuousAt (fun w : StateVec 4 ↦ w 2) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.continuousAt
    have hm_at : ContinuousAt (fun w : StateVec 4 ↦ design.m_fn (w 0)) y :=
      (design.hasDerivAt_m (y 0) hy_dom).continuousAt.comp (f := fun w : StateVec 4 ↦ w 0) hp0_at
    have hU_at : ContinuousAt (fun w : StateVec 4 ↦ design.U_fn (w 0)) y :=
      (design.hasDerivAt_U (y 0) hy_dom).continuousAt.comp (f := fun w : StateVec 4 ↦ w 0) hp0_at
    have hH_at : ContinuousAt
        (fun w : StateVec 4 ↦ targetHamiltonianVal design.m_fn design.U_fn (w 0) (w 2)) y := by
      simpa only [targetHamiltonianVal_def] using
        ((continuousAt_const.fun_mul hm_at).fun_mul (hp2_at.fun_pow 2)).fun_add hU_at
    exact tendsto_nhds_unique (hH_at.tendsto.comp hlim) (hH_lim.comp ht_top)
  exact ⟨hy_φ, hy_Icc, hy_H⟩

/-- **Periodic-orbit attractivity in the potential well**: if `x` is a closed-loop trajectory
staying in `[a_min, b_min]` whose target energy converges to
`c_∞ ∈ (U(ξ₁*), min (U(a_min)) (U(b_min)))`, then there exists a non-trivial periodic orbit
`π ∘ X` of `closedLoopField γ₁ γ₂` on `ℳ` at energy level `c_∞` attracting `x(t)` in distance
with `ω(x) ⊆ range (π ∘ X)`. -/
theorem omegaLimit_attracts_periodic_orbit_of_well {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hx_Icc : ∀ t ≥ 0, x t 0 ∈ Set.Icc design.a_min design.b_min)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) {c_inf : ℝ}
    (hH_lim : Tendsto (fun t ↦ targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2))
      atTop (𝓝 c_inf))
    (hc : c_inf ∈ Set.Ioo (design.U_fn design.ξ₁_star)
      (min (design.U_fn design.a_min) (design.U_fn design.b_min))) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ),
      IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂) (design.immersionMap ∘ X) T ∧
      (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X) t) = 0) ∧
      (∀ t : ℝ, design.targetHamiltonian (X t) = c_inf) ∧
      ODE.omegaLimitSet x ⊆ Set.range (design.immersionMap ∘ X) ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (Set.range (design.immersionMap ∘ X)))
        atTop (𝓝 0) := by
  obtain ⟨X, T, hX_per, hX_Ioo, _, _, hX_H, hthrough⟩ := conservative_1dof_periodic_orbit_at_level
    design.dom_open design.Icc_sub_dom design.a_min_lt design.lt_b_min design.m_pos
    (fun u hu ↦ by rw [beta_def]; exact design.hasDerivAt_m u hu)
    (fun u hu ↦ by rw [rho_def, neg_neg]; exact design.hasDerivAt_U u hu)
    ((funext design.rho_def : design.rho = _) ▸ design.contDiff_rho)
    ((funext design.beta_def : design.beta = _) ▸ design.contDiff_beta)
    (fun u hu ↦ by rw [rho_def, neg_neg]; exact design.U_deriv_neg_left u hu)
    (fun u hu ↦ by rw [rho_def, neg_neg]; exact design.U_deriv_pos_right u hu) hc
  have hX_dom : ∀ t : ℝ, X t 0 ∈ design.dom := fun t ↦
    design.Icc_sub_dom ⟨(hX_Ioo t).1.le, (hX_Ioo t).2.le⟩
  obtain ⟨hlift_per, hlift_man⟩ := design.lift_target_periodic_orbit γ₁ γ₂ hX_dom
    (targetVectorField_eq_conservativeTargetVF design ▸ hX_per)
  obtain ⟨hω_sub, hω_imm⟩ := design.omegaLimit_subset_level_set hγ₁ hγ₂ hx_Icc hx hH_lim
  have hω_range : ODE.omegaLimitSet x ⊆ Set.range (design.immersionMap ∘ X) := by
    intro y hy
    have hy_mem := hω_sub hy
    obtain ⟨t₀, _, ht₀⟩ := hthrough (statePt2 (y 0) (y 2))
      (by simpa only [statePt2_apply_0] using hy_mem.2.1)
      (by simpa only [statePt2_apply_0, statePt2_apply_1] using hy_mem.2.2)
    refine ⟨t₀, ?_⟩
    simp only [Function.comp_apply, ht₀]
    exact (hω_imm y hy_mem).symm
  have hcomp_cl := design.isCompact_closure_of_Icc hγ₁ hγ₂ hx_Icc hx
  have hinf_orbit :
      Tendsto (fun t ↦ Metric.infDist (x t) (Set.range (design.immersionMap ∘ X))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp_cl)
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
      (Eventually.of_forall fun t ↦ Metric.infDist_le_infDist_of_subset hω_range
        (ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp_cl))
  exact ⟨X, T, hlift_per, hlift_man, fun t ↦ (design.targetHamiltonian_eq_val (X t)).trans (hX_H t),
    hω_range, hinf_orbit⟩

/-- When the limiting energy equals the well minimum `U(ξ₁*)`, the ω-limit set collapses to the
singleton `{π(ξ₁*, 0)}` and the trajectory converges to `π(ξ₁*, 0)`. -/
theorem omegaLimit_eq_equilibrium_of_min_energy {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hx_Icc : ∀ t ≥ 0, x t 0 ∈ Set.Icc design.a_min design.b_min)
    (hx : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) {c_inf : ℝ}
    (hH_lim : Tendsto (fun t ↦ targetHamiltonianVal design.m_fn design.U_fn (x t 0) (x t 2))
      atTop (𝓝 c_inf))
    (hc_min : c_inf = design.U_fn design.ξ₁_star) :
    ODE.omegaLimitSet x = {design.immersionMap (statePt2 design.ξ₁_star 0)} ∧
      Tendsto x atTop (𝓝 (design.immersionMap (statePt2 design.ξ₁_star 0))) := by
  let x_eq := design.immersionMap (statePt2 design.ξ₁_star 0)
  obtain ⟨hL_anti, hR_mono, _⟩ := potential_well_strictAnti_strictMono (m := design.m_fn)
    (U := design.U_fn) (rho := design.rho) design.Icc_sub_dom design.a_min_lt design.lt_b_min
    (fun u hu ↦ by rw [rho_def, neg_neg]; exact design.hasDerivAt_U u hu)
    (fun u hu ↦ by rw [rho_def, neg_neg]; exact design.U_deriv_neg_left u hu)
    (fun u hu ↦ by rw [rho_def, neg_neg]; exact design.U_deriv_pos_right u hu)
  obtain ⟨hω_sub, hω_imm⟩ := design.omegaLimit_subset_level_set hγ₁ hγ₂ hx_Icc hx hH_lim
  have hω_sub_eq : ODE.omegaLimitSet x ⊆ {x_eq} := by
    intro y hy
    have hy_mem := hω_sub hy
    have hy_dom : y 0 ∈ design.dom := design.Icc_sub_dom hy_mem.2.1
    have hm_pos : 0 < design.m_fn (y 0) := design.m_pos (y 0) hy_dom
    have hU_min : design.U_fn design.ξ₁_star ≤ design.U_fn (y 0) := design.U_min_le (y 0) hy_dom
    have hH_eq : (1 / 2) * design.m_fn (y 0) * (y 2) ^ 2 + design.U_fn (y 0) =
        design.U_fn design.ξ₁_star := by rw [← targetHamiltonianVal_def, hy_mem.2.2, hc_min]
    have hkin_nonneg : 0 ≤ (1 / 2) * design.m_fn (y 0) * (y 2) ^ 2 := by positivity
    have hkin_zero : (1 / 2) * design.m_fn (y 0) * (y 2) ^ 2 = 0 := by linarith
    have hy2 : y 2 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hkin_zero).resolve_left (by positivity))
    have hUy : design.U_fn (y 0) = design.U_fn design.ξ₁_star := by linarith
    have hy0 : y 0 = design.ξ₁_star := by
      rcases lt_trichotomy (y 0) design.ξ₁_star with hlt | heq | hgt
      · linarith [hL_anti ⟨hy_mem.2.1.1, hlt.le⟩ ⟨design.a_min_lt.le, le_rfl⟩ hlt]
      · exact heq
      · linarith [hR_mono ⟨le_rfl, design.lt_b_min.le⟩ ⟨hgt.le, hy_mem.2.1.2⟩ hgt]
    rw [Set.mem_singleton_iff, hω_imm y hy_mem]
    congr 1; ext i; fin_cases i <;> simp [hy0, hy2]
  have hcomp_cl := design.isCompact_closure_of_Icc hγ₁ hγ₂ hx_Icc hx
  obtain ⟨y₀, hy₀⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp_cl
  have hω_eq : ODE.omegaLimitSet x = {x_eq} :=
    Set.Subset.antisymm hω_sub_eq (Set.singleton_subset_iff.mpr
      ((Set.mem_singleton_iff.mp (hω_sub_eq hy₀)) ▸ hy₀))
  refine ⟨hω_eq, ?_⟩
  have hinf := ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp_cl
  rw [hω_eq] at hinf
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Metric.infDist_singleton] using hinf)

/-- **End-to-end Proposition 2 well-trapped periodic-orbit attractivity**: under the potential-well
trapping bound `R_max < min (U(a_min)) (U(b_min)) - U(ξ₁*)` and the explicit non-equilibrium
margin `U(ξ₁*) + C_H / k₁ < ℋ_x(0)`, every closed-loop trajectory starting in `(a_min, b_min)`
remains trapped in `(a_min, b_min)`, is uniformly bounded, satisfies `φ(x(t)) → 0`, and converges
in distance to a non-trivial periodic orbit `π ∘ X` of `closedLoopField γ₁ γ₂` on `ℳ` with
`ω(x) ⊆ range (π ∘ X)`. -/
theorem proposition2_well_trapped_orbital_attractivity {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {x : ℝ → StateVec 4} (hx0_Ioo : x 0 0 ∈ Set.Ioo design.a_min design.b_min)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx : ∀ t ≥ 0, x t 0 ∈ design.dom → HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t)
    {m_min M_ratio M_gradU M_dK r₀ : ℝ} (hm_min_pos : 0 < m_min)
    (hm_min_Icc : ∀ u ∈ Set.Icc design.a_min design.b_min, m_min ≤ design.m_fn u)
    (hM_ratio_Icc : ∀ u ∈ Set.Icc design.a_min design.b_min,
      |design.m_fn u / design.s_fn u| ≤ M_ratio ∧
      |sys.c_bar_u u| ≤ M_ratio ∧ |sys.m_au u| ≤ M_ratio)
    (hM_gradU_Icc : ∀ u ∈ Set.Icc design.a_min design.b_min, ∀ z₁ : ℝ,
      |z₁| ≤ Real.sqrt (dampedOscillatorBoundC γ₁ γ₂ *
        ((design.manifoldMap (x 0) 0) ^ 2 + (design.manifoldMap (x 0) 1) ^ 2)) →
        |sys.gradU_V u (design.K_fn u) - sys.gradU_V u (design.K_fn u + z₁)| ≤ M_gradU * |z₁|)
    (hM_dK_Icc : ∀ u ∈ Set.Icc design.a_min design.b_min, |design.dK_fn u| ≤ M_dK)
    (hr₀_pos : 0 < r₀)
    (hH₀ : targetHamiltonianVal design.m_fn design.U_fn (x 0 0) (x 0 2) -
      design.U_fn design.ξ₁_star ≤ r₀)
    (hR_well :
      let C_z := dampedOscillatorBoundC γ₁ γ₂
      let lam := dampedOscillatorDecayRate γ₁ γ₂
      let Z₀ := Real.sqrt (C_z * ((design.manifoldMap (x 0) 0) ^ 2 +
        (design.manifoldMap (x 0) 1) ^ 2))
      let M_r := max M_ratio 0
      let M_g := max M_gradU 0
      let M_k := max M_dK 0
      let a₁ := 2 * M_r ^ 2 * M_k * Z₀
      let a₂ := M_r * (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
      let tilde_a₁ := (2 / m_min) * a₁
      let tilde_a₂ := Real.sqrt (2 / m_min) * a₂
      let k₁ := lam / 2
      ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2 <
        min (design.U_fn design.a_min) (design.U_fn design.b_min) - design.U_fn design.ξ₁_star)
    (hH_margin :
      let C_z := dampedOscillatorBoundC γ₁ γ₂
      let lam := dampedOscillatorDecayRate γ₁ γ₂
      let Z₀ := Real.sqrt (C_z * ((design.manifoldMap (x 0) 0) ^ 2 +
        (design.manifoldMap (x 0) 1) ^ 2))
      let M_r := max M_ratio 0
      let M_g := max M_gradU 0
      let M_k := max M_dK 0
      let a₁ := 2 * M_r ^ 2 * M_k * Z₀
      let a₂ := M_r * (M_g * Z₀ + M_r * Z₀ ^ 2 + M_r * (γ₁ + γ₂) * Z₀)
      let tilde_a₁ := (2 / m_min) * a₁
      let tilde_a₂ := Real.sqrt (2 / m_min) * a₂
      let k₁ := lam / 2
      let R_max := ((Real.sqrt r₀ + tilde_a₂ / (2 * k₁)) * Real.exp (tilde_a₁ / (2 * k₁))) ^ 2
      let V_max := Real.sqrt ((2 / m_min) * R_max)
      let C_H := a₁ * V_max ^ 2 + a₂ * V_max
      design.U_fn design.ξ₁_star + C_H / k₁ <
        targetHamiltonianVal design.m_fn design.U_fn (x 0 0) (x 0 2)) :
    (∀ t ≥ 0, x t 0 ∈ Set.Ioo design.a_min design.b_min) ∧
      Tendsto (fun t ↦ design.manifoldMap (x t)) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ B) ∧
      ∃ (X : ℝ → StateVec 2) (T : ℝ),
        IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂) (design.immersionMap ∘ X) T ∧
        (∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X) t) = 0) ∧
        ODE.omegaLimitSet x ⊆ Set.range (design.immersionMap ∘ X) ∧
        Tendsto (fun t ↦ Metric.infDist (x t) (Set.range (design.immersionMap ∘ X)))
          atTop (𝓝 0) := by
  obtain ⟨hx_Ioo, hφ, ⟨B, hB⟩⟩ := design.proposition2_well_trapped hγ₁ hγ₂ hx0_Ioo hx_cont hx
    hm_min_pos hm_min_Icc hM_ratio_Icc hM_gradU_Icc hM_dK_Icc hr₀_pos hH₀ hR_well
  have hx_Icc : ∀ t ≥ 0, x t 0 ∈ Set.Icc design.a_min design.b_min := fun t ht ↦
    ⟨(hx_Ioo t ht).1.le, (hx_Ioo t ht).2.le⟩
  have hdom : ∀ t ≥ 0, x t 0 ∈ design.dom := fun t ht ↦ design.Icc_sub_dom (hx_Icc t ht)
  have hx_full : ∀ t ≥ 0, HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t := fun t ht ↦
    hx t ht (hdom t ht)
  obtain ⟨c_inf, hH_lim, hH_tail, hc_ub⟩ := design.closedLoop_energy_tendsto_of_bounds hγ₁ hγ₂
    hdom hx_full hm_min_pos (fun t ht ↦ hm_min_Icc _ (hx_Icc t ht))
    (fun t ht ↦ hM_ratio_Icc _ (hx_Icc t ht))
    (fun t ht ↦ hM_gradU_Icc _ (hx_Icc t ht) _
      (design.closedLoop_z1_abs_le hγ₁ hγ₂ hdom hx_full ht))
    (fun t ht ↦ hM_dK_Icc _ (hx_Icc t ht)) hr₀_pos hH₀
  have htail0 := hH_tail 0 le_rfl
  simp only [mul_zero, Real.exp_zero, mul_one] at htail0
  obtain ⟨X, T, hper, hman, _, hω, hinf⟩ := design.omegaLimit_attracts_periodic_orbit_of_well
    hγ₁ hγ₂ hx_Icc hx_full hH_lim
    ⟨by linarith [(abs_le.mp htail0).2, hH_margin], by linarith [hc_ub, hR_well]⟩
  exact ⟨hx_Ioo, hφ, ⟨B, hB⟩, X, T, hper, hman, hω, hinf⟩

end PeriodicOrbitAttractivity

end IIOrbitalDesign

end Papers.arxiv_2109_06724
